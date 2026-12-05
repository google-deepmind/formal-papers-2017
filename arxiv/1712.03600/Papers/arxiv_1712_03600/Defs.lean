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

public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Cayley
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Linear Pfaffian Representations of Homogeneous Polynomials

Core definitions, algebraic properties, universal ternary homogeneous forms, nice global
representations, and sparse sub-Pfaffian expansion lemmas supporting the formalization of
David Oscari's preprint *"Explicit linear pfaffian representations of plane curves up to degree 5"*
(`arXiv:1712.03600v1`).

## Main declarations

* `Papers.arxiv_1712_03600.pfaffian_eq_of_laplace_rec`: uniqueness of the recursive first-row
  Laplace expansion characterizing `Matrix.pfaffian` (Definition 2.1).
* `Papers.arxiv_1712_03600.vec4`, `Papers.arxiv_1712_03600.vec6`, `Papers.arxiv_1712_03600.vec8`,
  `Papers.arxiv_1712_03600.skewOfUpper`, `Papers.arxiv_1712_03600.pfaffian_submatrix_fin4`,
  `Papers.arxiv_1712_03600.pfaffian_submatrix_fin6`,
  `Papers.arxiv_1712_03600.pfaffian_submatrix_fin8`, `Papers.arxiv_1712_03600.pfaffian_fin10`:
  sparse principal sub-Pfaffian expansions and strict-upper alternating matrix constructors.
* `Papers.arxiv_1712_03600.linearPencil`, `Papers.arxiv_1712_03600.ternaryPencil`,
  `Papers.arxiv_1712_03600.isAlternating_linearPencil`,
  `Papers.arxiv_1712_03600.IsLinearPfaffianRepr`,
  `Papers.arxiv_1712_03600.AdmitsLinearPfaffianRepr`: linear matrix pencils and linear Pfaffian
  `R`-representations (Definition 2.3, Problem `(*)`), together with
  `IsLinearPfaffianRepr.det_eq_sq`, `IsLinearPfaffianRepr.congr_of_det_eq_one`,
  `IsLinearPfaffianRepr.map`, `isLinearPfaffianRepr_iff_transpose_eq_neg`, and
  `admitsLinearPfaffianRepr_zero_iff`.
* `Papers.arxiv_1712_03600.monom3`, `Papers.arxiv_1712_03600.monomial_monom3_one`,
  `Papers.arxiv_1712_03600.TernaryMonom`, `Papers.arxiv_1712_03600.genericTernaryForm`,
  `Papers.arxiv_1712_03600.genericTernaryForm_eq_sum_equiv`,
  `Papers.arxiv_1712_03600.coeffEvalHom`,
  `Papers.arxiv_1712_03600.map_genericTernaryForm_of_isHomogeneous`:
  universal ternary homogeneous forms over `ℤ[Θ_α]` and their ring-homomorphism specialization.
* `Papers.arxiv_1712_03600.IsNiceGlobalPfaffianRepr`,
  `Papers.arxiv_1712_03600.IsStrictNiceLinearPfaffianRepr`,
  `Papers.arxiv_1712_03600.IsNiceLinearPfaffianRepr`: formalization of nice linear Pfaffian
  representations (Definition 3.1) and their specialization to arbitrary commutative rings.

## Source correspondence

* Problem `(*)` (Section 1): `Papers.arxiv_1712_03600.AdmitsLinearPfaffianRepr`,
  `Papers.arxiv_1712_03600.IsLinearPfaffianRepr.det_eq_sq`,
  `Papers.arxiv_1712_03600.IsLinearPfaffianRepr.congr_of_det_eq_one`.
* Definition 2.1: `Matrix.pfaffian`, `Matrix.pfaffian_fin_two`, `Matrix.pfaffian_succ`,
  `Papers.arxiv_1712_03600.pfaffian_eq_of_laplace_rec`.
* Definition 2.3: `Papers.arxiv_1712_03600.linearPencil`,
  `Papers.arxiv_1712_03600.IsLinearPfaffianRepr`,
  `Papers.arxiv_1712_03600.AdmitsLinearPfaffianRepr`.
* Definition 3.1: `Papers.arxiv_1712_03600.IsNiceGlobalPfaffianRepr`,
  `Papers.arxiv_1712_03600.IsStrictNiceLinearPfaffianRepr`,
  `Papers.arxiv_1712_03600.IsNiceLinearPfaffianRepr`.

## Formalization Notes

None in the definitions of this module; see `README.md` (`## Formalization Notes`) for the sign
adjustment on the degree-4 explicit matrix in Section 3, equation (3).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_1712_03600

/-! ### 1. Recursive Pfaffian Uniqueness and Sparse Submatrix Expansions -/

section RecursiveAndSparse

variable {R : Type*} [CommRing R]

/-- **Uniqueness of the recursive first-row Pfaffian expansion.** Any family of functions `P m` on
`(2m + 2) × (2m + 2)` matrices satisfying the `2 × 2` base case `A 0 1` and the first-row
Laplace-type recurrence agrees with `Matrix.pfaffian` for all `m : ℕ`. -/
theorem pfaffian_eq_of_laplace_rec
    (P : ∀ m : ℕ, Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R → R)
    (h1 : ∀ A, P 0 A = A 0 1)
    (hsucc : ∀ m A, P (m + 1) A =
      ∑ j : Fin (2 * m + 3), (-1 : R) ^ (j : ℕ) * A 0 j.succ *
        P m (A.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove))) :
    ∀ (m : ℕ) (A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R), P m A = A.pfaffian
  | 0, A => (h1 A).trans (Matrix.pfaffian_fin_two A).symm
  | m + 1, A => by
    rw [hsucc m A, Matrix.pfaffian_succ (m + 1) A]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pfaffian_eq_of_laplace_rec P h1 hsucc m
      (A.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove))]

/-- Tuple of `4 = 2 * 2` elements indexed by `Fin (2 * 2)`. -/
def vec4 {α : Type*} (a₀ a₁ a₂ a₃ : α) : Fin (2 * 2) → α :=
  ![a₀, a₁, a₂, a₃]

@[simp] theorem vec4_zero {α : Type*} (a₀ a₁ a₂ a₃ : α) : vec4 a₀ a₁ a₂ a₃ 0 = a₀ := rfl
@[simp] theorem vec4_one {α : Type*} (a₀ a₁ a₂ a₃ : α) : vec4 a₀ a₁ a₂ a₃ 1 = a₁ := rfl
@[simp] theorem vec4_two {α : Type*} (a₀ a₁ a₂ a₃ : α) : vec4 a₀ a₁ a₂ a₃ 2 = a₂ := rfl
@[simp] theorem vec4_three {α : Type*} (a₀ a₁ a₂ a₃ : α) : vec4 a₀ a₁ a₂ a₃ 3 = a₃ := rfl

/-- Tuple of `6 = 2 * 3` elements indexed by `Fin (2 * 3)`. -/
def vec6 {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) : Fin (2 * 3) → α :=
  ![a₀, a₁, a₂, a₃, a₄, a₅]

@[simp] theorem vec6_zero {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    vec6 a₀ a₁ a₂ a₃ a₄ a₅ 0 = a₀ := rfl
@[simp] theorem vec6_one {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    vec6 a₀ a₁ a₂ a₃ a₄ a₅ 1 = a₁ := rfl
@[simp] theorem vec6_two {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    vec6 a₀ a₁ a₂ a₃ a₄ a₅ 2 = a₂ := rfl
@[simp] theorem vec6_three {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    vec6 a₀ a₁ a₂ a₃ a₄ a₅ 3 = a₃ := rfl
@[simp] theorem vec6_four {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    vec6 a₀ a₁ a₂ a₃ a₄ a₅ 4 = a₄ := rfl
@[simp] theorem vec6_five {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    vec6 a₀ a₁ a₂ a₃ a₄ a₅ 5 = a₅ := rfl

/-- Tuple of `8 = 2 * 4` elements indexed by `Fin (2 * 4)`. -/
def vec8 {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : α) : Fin (2 * 4) → α :=
  ![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇]

@[simp] theorem vec8_zero {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : α) :
    vec8 a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ 0 = a₀ := rfl
@[simp] theorem vec8_one {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : α) :
    vec8 a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ 1 = a₁ := rfl
@[simp] theorem vec8_two {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : α) :
    vec8 a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ 2 = a₂ := rfl
@[simp] theorem vec8_three {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : α) :
    vec8 a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ 3 = a₃ := rfl
@[simp] theorem vec8_four {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : α) :
    vec8 a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ 4 = a₄ := rfl
@[simp] theorem vec8_five {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : α) :
    vec8 a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ 5 = a₅ := rfl
@[simp] theorem vec8_six {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : α) :
    vec8 a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ 6 = a₆ := rfl
@[simp] theorem vec8_seven {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : α) :
    vec8 a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ 7 = a₇ := rfl

/-- Builds an alternating `m × m` matrix from an upper-triangular entry rule `u i j` (`i < j`).
-/
def skewOfUpper {R₀ : Type*} [AddGroup R₀] {m : ℕ} (u : Fin m → Fin m → R₀) :
    Matrix (Fin m) (Fin m) R₀ :=
  Matrix.ofStrictUpper fun p ↦ u p.1.1 p.1.2

/-- Definitional unfolding of `skewOfUpper`. -/
theorem skewOfUpper_def {R₀ : Type*} [AddGroup R₀] {m : ℕ} (u : Fin m → Fin m → R₀) :
    skewOfUpper u = Matrix.ofStrictUpper fun p ↦ u p.1.1 p.1.2 :=
  rfl

/-- Entrywise evaluation of `skewOfUpper` strictly above the diagonal. -/
@[simp, grind =]
theorem skewOfUpper_apply_of_lt {R₀ : Type*} [AddGroup R₀] {m : ℕ} (u : Fin m → Fin m → R₀)
    {i j : Fin m} (hij : i < j) :
    skewOfUpper u i j = u i j :=
  Matrix.ofStrictUpper_apply_of_lt _ ⟨(i, j), hij⟩

/-- Entrywise evaluation of `skewOfUpper` strictly below the diagonal. -/
@[simp, grind =]
theorem skewOfUpper_apply_of_gt {R₀ : Type*} [AddGroup R₀] {m : ℕ} (u : Fin m → Fin m → R₀)
    {i j : Fin m} (hji : j < i) :
    skewOfUpper u i j = -u j i :=
  Matrix.ofStrictUpper_apply_of_gt _ ⟨(j, i), hji⟩

/-- Diagonal entries of `skewOfUpper` vanish. -/
@[simp, grind =]
theorem skewOfUpper_apply_diag {R₀ : Type*} [AddGroup R₀] {m : ℕ} (u : Fin m → Fin m → R₀)
    (i : Fin m) :
    skewOfUpper u i i = 0 :=
  Matrix.ofStrictUpper_apply_diag _ i

/-- Every matrix constructed via `skewOfUpper` is alternating. -/
theorem isAlternating_skewOfUpper {R₀ : Type*} [AddGroup R₀] {m : ℕ} (u : Fin m → Fin m → R₀) :
    (skewOfUpper u).IsAlternating :=
  Matrix.isAlternating_ofStrictUpper _

/-- Mapping an additive group homomorphism across `skewOfUpper`. -/
@[simp]
theorem map_skewOfUpper {R₀ S₀ : Type*} [AddGroup R₀] [AddGroup S₀] {F : Type*}
    [FunLike F R₀ S₀] [AddMonoidHomClass F R₀ S₀] (f : F) {m : ℕ} (u : Fin m → Fin m → R₀) :
    (skewOfUpper u).map f = skewOfUpper (fun i j ↦ f (u i j)) := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij]
  · simp
  · simp [hji]

private theorem submatrix_submatrix_pfaffian {N k l : ℕ} (M : Matrix (Fin N) (Fin N) R)
    (f : Fin k → Fin N) (g : Fin (2 * l) → Fin k) (h : Fin (2 * l) → Fin N)
    (hgh : f ∘ g = h) :
    ((M.submatrix f f).submatrix g g).pfaffian = (M.submatrix h h).pfaffian := by
  rw [Matrix.submatrix_submatrix, hgh]

/-- Exact expansion of the Pfaffian of a `4 × 4` principal submatrix along
`f : Fin (2 * 2) → Fin N`. -/
theorem pfaffian_submatrix_fin4 {N : ℕ} (M : Matrix (Fin N) (Fin N) R)
    (f : Fin (2 * 2) → Fin N) :
    (M.submatrix f f).pfaffian =
      M (f 0) (f 1) * M (f 2) (f 3) - M (f 0) (f 2) * M (f 1) (f 3) +
        M (f 0) (f 3) * M (f 1) (f 2) := by
  rw [Matrix.pfaffian_fin_four]
  rfl

/-- First-row expansion of the Pfaffian of a `6 × 6` principal submatrix along
`f : Fin (2 * 3) → Fin N` into explicit `4 × 4` principal submatrices. -/
theorem pfaffian_submatrix_fin6 {N : ℕ} (M : Matrix (Fin N) (Fin N) R)
    (f : Fin (2 * 3) → Fin N) :
    (M.submatrix f f).pfaffian =
      M (f 0) (f 1) * (M.submatrix (vec4 (f 2) (f 3) (f 4) (f 5))
          (vec4 (f 2) (f 3) (f 4) (f 5))).pfaffian
      - M (f 0) (f 2) * (M.submatrix (vec4 (f 1) (f 3) (f 4) (f 5))
          (vec4 (f 1) (f 3) (f 4) (f 5))).pfaffian
      + M (f 0) (f 3) * (M.submatrix (vec4 (f 1) (f 2) (f 4) (f 5))
          (vec4 (f 1) (f 2) (f 4) (f 5))).pfaffian
      - M (f 0) (f 4) * (M.submatrix (vec4 (f 1) (f 2) (f 3) (f 5))
          (vec4 (f 1) (f 2) (f 3) (f 5))).pfaffian
      + M (f 0) (f 5) * (M.submatrix (vec4 (f 1) (f 2) (f 3) (f 4))
          (vec4 (f 1) (f 2) (f 3) (f 4))).pfaffian := by
  rw [Matrix.pfaffian_succ 2, Fin.sum_univ_five]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul,
    Fin.val_two, Fin.isValue, neg_one_sq, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Matrix.submatrix_apply]
  have h0 := submatrix_submatrix_pfaffian M f (Fin.succ ∘ (0 : Fin 5).succAbove)
    (vec4 (f 2) (f 3) (f 4) (f 5)) (funext fun k ↦ by fin_cases k <;> rfl)
  have h1 := submatrix_submatrix_pfaffian M f (Fin.succ ∘ (1 : Fin 5).succAbove)
    (vec4 (f 1) (f 3) (f 4) (f 5)) (funext fun k ↦ by fin_cases k <;> rfl)
  have h2 := submatrix_submatrix_pfaffian M f (Fin.succ ∘ (2 : Fin 5).succAbove)
    (vec4 (f 1) (f 2) (f 4) (f 5)) (funext fun k ↦ by fin_cases k <;> rfl)
  have h3 := submatrix_submatrix_pfaffian M f (Fin.succ ∘ (3 : Fin 5).succAbove)
    (vec4 (f 1) (f 2) (f 3) (f 5)) (funext fun k ↦ by fin_cases k <;> rfl)
  have h4 := submatrix_submatrix_pfaffian M f (Fin.succ ∘ (4 : Fin 5).succAbove)
    (vec4 (f 1) (f 2) (f 3) (f 4)) (funext fun k ↦ by fin_cases k <;> rfl)
  rw [h0, h1, h2, h3, h4]
  norm_num
  ring

/-- First-row expansion of the Pfaffian of an `8 × 8` principal submatrix along
`f : Fin (2 * 4) → Fin N` into explicit `6 × 6` principal submatrices. -/
theorem pfaffian_submatrix_fin8 {N : ℕ} (M : Matrix (Fin N) (Fin N) R)
    (f : Fin (2 * 4) → Fin N) :
    (M.submatrix f f).pfaffian =
      M (f 0) (f 1) * (M.submatrix (vec6 (f 2) (f 3) (f 4) (f 5) (f 6) (f 7))
          (vec6 (f 2) (f 3) (f 4) (f 5) (f 6) (f 7))).pfaffian
      - M (f 0) (f 2) * (M.submatrix (vec6 (f 1) (f 3) (f 4) (f 5) (f 6) (f 7))
          (vec6 (f 1) (f 3) (f 4) (f 5) (f 6) (f 7))).pfaffian
      + M (f 0) (f 3) * (M.submatrix (vec6 (f 1) (f 2) (f 4) (f 5) (f 6) (f 7))
          (vec6 (f 1) (f 2) (f 4) (f 5) (f 6) (f 7))).pfaffian
      - M (f 0) (f 4) * (M.submatrix (vec6 (f 1) (f 2) (f 3) (f 5) (f 6) (f 7))
          (vec6 (f 1) (f 2) (f 3) (f 5) (f 6) (f 7))).pfaffian
      + M (f 0) (f 5) * (M.submatrix (vec6 (f 1) (f 2) (f 3) (f 4) (f 6) (f 7))
          (vec6 (f 1) (f 2) (f 3) (f 4) (f 6) (f 7))).pfaffian
      - M (f 0) (f 6) * (M.submatrix (vec6 (f 1) (f 2) (f 3) (f 4) (f 5) (f 7))
          (vec6 (f 1) (f 2) (f 3) (f 4) (f 5) (f 7))).pfaffian
      + M (f 0) (f 7) * (M.submatrix (vec6 (f 1) (f 2) (f 3) (f 4) (f 5) (f 6))
          (vec6 (f 1) (f 2) (f 3) (f 4) (f 5) (f 6))).pfaffian := by
  rw [Matrix.pfaffian_succ 3, Fin.sum_univ_seven]
  simp only [Matrix.submatrix_apply]
  have h0 := submatrix_submatrix_pfaffian M f (Fin.succ ∘ (0 : Fin 7).succAbove)
    (vec6 (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)) (funext fun k ↦ by fin_cases k <;> rfl)
  have h1 := submatrix_submatrix_pfaffian M f (Fin.succ ∘ (1 : Fin 7).succAbove)
    (vec6 (f 1) (f 3) (f 4) (f 5) (f 6) (f 7)) (funext fun k ↦ by fin_cases k <;> rfl)
  have h2 := submatrix_submatrix_pfaffian M f (Fin.succ ∘ (2 : Fin 7).succAbove)
    (vec6 (f 1) (f 2) (f 4) (f 5) (f 6) (f 7)) (funext fun k ↦ by fin_cases k <;> rfl)
  have h3 := submatrix_submatrix_pfaffian M f (Fin.succ ∘ (3 : Fin 7).succAbove)
    (vec6 (f 1) (f 2) (f 3) (f 5) (f 6) (f 7)) (funext fun k ↦ by fin_cases k <;> rfl)
  have h4 := submatrix_submatrix_pfaffian M f (Fin.succ ∘ (4 : Fin 7).succAbove)
    (vec6 (f 1) (f 2) (f 3) (f 4) (f 6) (f 7)) (funext fun k ↦ by fin_cases k <;> rfl)
  have h5 := submatrix_submatrix_pfaffian M f (Fin.succ ∘ (5 : Fin 7).succAbove)
    (vec6 (f 1) (f 2) (f 3) (f 4) (f 5) (f 7)) (funext fun k ↦ by fin_cases k <;> rfl)
  have h6 := submatrix_submatrix_pfaffian M f (Fin.succ ∘ (6 : Fin 7).succAbove)
    (vec6 (f 1) (f 2) (f 3) (f 4) (f 5) (f 6)) (funext fun k ↦ by fin_cases k <;> rfl)
  rw [h0, h1, h2, h3, h4, h5, h6]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

/-- First-row expansion of the Pfaffian of a `10 × 10` matrix `M` into explicit `8 × 8`
principal submatrices. -/
theorem pfaffian_fin10 (M : Matrix (Fin (2 * 5)) (Fin (2 * 5)) R) :
    M.pfaffian =
      M 0 1 * (M.submatrix (vec8 2 3 4 5 6 7 8 9) (vec8 2 3 4 5 6 7 8 9)).pfaffian
      - M 0 2 * (M.submatrix (vec8 1 3 4 5 6 7 8 9) (vec8 1 3 4 5 6 7 8 9)).pfaffian
      + M 0 3 * (M.submatrix (vec8 1 2 4 5 6 7 8 9) (vec8 1 2 4 5 6 7 8 9)).pfaffian
      - M 0 4 * (M.submatrix (vec8 1 2 3 5 6 7 8 9) (vec8 1 2 3 5 6 7 8 9)).pfaffian
      + M 0 5 * (M.submatrix (vec8 1 2 3 4 6 7 8 9) (vec8 1 2 3 4 6 7 8 9)).pfaffian
      - M 0 6 * (M.submatrix (vec8 1 2 3 4 5 7 8 9) (vec8 1 2 3 4 5 7 8 9)).pfaffian
      + M 0 7 * (M.submatrix (vec8 1 2 3 4 5 6 8 9) (vec8 1 2 3 4 5 6 8 9)).pfaffian
      - M 0 8 * (M.submatrix (vec8 1 2 3 4 5 6 7 9) (vec8 1 2 3 4 5 6 7 9)).pfaffian
      + M 0 9 * (M.submatrix (vec8 1 2 3 4 5 6 7 8) (vec8 1 2 3 4 5 6 7 8)).pfaffian := by
  have hpf_eq (g₁ g₂ : Fin (2 * 4) → Fin (2 * 5)) (h : g₁ = g₂) :
      (M.submatrix g₁ g₁).pfaffian = (M.submatrix g₂ g₂).pfaffian := by rw [h]
  rw [Matrix.pfaffian_succ 4]
  change (∑ j : Fin 9, (-1 : R) ^ (j : ℕ) * M 0 j.succ *
    (M.submatrix (Fin.succ ∘ j.succAbove : Fin (2 * 4) → Fin (2 * 5))
      (Fin.succ ∘ j.succAbove : Fin (2 * 4) → Fin (2 * 5))).pfaffian) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, Fin.val_one, Fin.val_two]
  norm_num
  rw [hpf_eq (Fin.succ ∘ Fin.succ) (vec8 2 3 4 5 6 7 8 9)
      (funext fun k ↦ by fin_cases k <;> rfl)]
  rw [hpf_eq (Fin.succ ∘ (1 : Fin 9).succAbove) (vec8 1 3 4 5 6 7 8 9)
      (funext fun k ↦ by fin_cases k <;> rfl)]
  rw [hpf_eq (Fin.succ ∘ (2 : Fin 9).succAbove) (vec8 1 2 4 5 6 7 8 9)
      (funext fun k ↦ by fin_cases k <;> rfl)]
  rw [hpf_eq (Fin.succ ∘ (3 : Fin 9).succAbove) (vec8 1 2 3 5 6 7 8 9)
      (funext fun k ↦ by fin_cases k <;> rfl)]
  rw [hpf_eq (Fin.succ ∘ (4 : Fin 9).succAbove) (vec8 1 2 3 4 6 7 8 9)
      (funext fun k ↦ by fin_cases k <;> rfl)]
  rw [hpf_eq (Fin.succ ∘ (5 : Fin 9).succAbove) (vec8 1 2 3 4 5 7 8 9)
      (funext fun k ↦ by fin_cases k <;> rfl)]
  rw [hpf_eq (Fin.succ ∘ (6 : Fin 9).succAbove) (vec8 1 2 3 4 5 6 8 9)
      (funext fun k ↦ by fin_cases k <;> rfl)]
  rw [hpf_eq (Fin.succ ∘ (7 : Fin 9).succAbove) (vec8 1 2 3 4 5 6 7 9)
      (funext fun k ↦ by fin_cases k <;> rfl)]
  rw [hpf_eq (Fin.succ ∘ (8 : Fin 9).succAbove) (vec8 1 2 3 4 5 6 7 8)
      (funext fun k ↦ by fin_cases k <;> rfl)]
  ring

end RecursiveAndSparse

/-! ### 2. Linear Matrix Pencils and Linear Pfaffian Representations -/

section LinearPfaffian

variable {R : Type*} [CommRing R]

/-- The linear matrix pencil `x₀ A₀ + ⋯ + xₙ Aₙ` over `MvPolynomial (Fin (n + 1)) R` associated
to a tuple of `m × m` matrices `A : Fin (n + 1) → Matrix (Fin m) (Fin m) R`. -/
noncomputable def linearPencil {n m : ℕ} (A : Fin (n + 1) → Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m) (Fin m) (MvPolynomial (Fin (n + 1)) R) :=
  ∑ k : Fin (n + 1),
    (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) R) • (A k).map MvPolynomial.C

/-- Definitional unfolding of `linearPencil`. -/
theorem linearPencil_def {n m : ℕ} (A : Fin (n + 1) → Matrix (Fin m) (Fin m) R) :
    linearPencil A =
      ∑ k : Fin (n + 1),
        (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) R) • (A k).map MvPolynomial.C :=
  rfl

/-- Entrywise evaluation of `linearPencil A`. -/
@[simp, grind =]
theorem linearPencil_apply {n m : ℕ} (A : Fin (n + 1) → Matrix (Fin m) (Fin m) R)
    (i j : Fin m) :
    linearPencil A i j = ∑ k : Fin (n + 1), MvPolynomial.C (A k i j) * MvPolynomial.X k := by
  rw [linearPencil_def, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_comm]

/-- Explicit ternary matrix combination `x • A + y • B + z • C`. -/
def ternaryPencil {S : Type*} [CommRing S] {m : ℕ} (x y z : S)
    (A B C : Matrix (Fin m) (Fin m) S) : Matrix (Fin m) (Fin m) S :=
  x • A + y • B + z • C

/-- Definitional unfolding of `ternaryPencil`. -/
theorem ternaryPencil_def {S : Type*} [CommRing S] {m : ℕ} (x y z : S)
    (A B C : Matrix (Fin m) (Fin m) S) :
    ternaryPencil x y z A B C = x • A + y • B + z • C :=
  rfl

/-- Entrywise evaluation of `ternaryPencil`. -/
@[simp, grind =]
theorem ternaryPencil_apply {S : Type*} [CommRing S] {m : ℕ} (x y z : S)
    (A B C : Matrix (Fin m) (Fin m) S) (i j : Fin m) :
    ternaryPencil x y z A B C i j = x * A i j + y * B i j + z * C i j :=
  rfl

/-- Relating `linearPencil` in three variables (`Fin 3`) to
`ternaryPencil`. -/
theorem linearPencil_finThree_eq_ternaryPencil {m : ℕ}
    (A : Fin 3 → Matrix (Fin m) (Fin m) R) :
    linearPencil A =
      ternaryPencil (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
        ((A 0).map MvPolynomial.C) ((A 1).map MvPolynomial.C) ((A 2).map MvPolynomial.C) := by
  rw [linearPencil_def, ternaryPencil_def, Fin.sum_univ_three, add_assoc]

/-- Transposing a linear matrix pencil transposes each coefficient matrix. -/
theorem transpose_linearPencil {n m : ℕ} (A : Fin (n + 1) → Matrix (Fin m) (Fin m) R)
    (hA : ∀ k, (A k)ᵀ = -(A k)) :
    (linearPencil A)ᵀ = -linearPencil A := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.transpose_apply, Matrix.neg_apply, linearPencil_apply, linearPencil_apply]
  trans ∑ k : Fin (n + 1), -(MvPolynomial.C (A k i j) * MvPolynomial.X k)
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hki : A k j i = -A k i j := by
      simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun (hA k) i) j
    rw [hki, map_neg, neg_mul]
  · rw [Finset.sum_neg_distrib]

/-- Every diagonal entry of `linearPencil A` vanishes when each `A k` has zero diagonal. -/
theorem linearPencil_diag_eq_zero {n m : ℕ} (A : Fin (n + 1) → Matrix (Fin m) (Fin m) R)
    (hd : ∀ k i, A k i i = 0) (i : Fin m) :
    linearPencil A i i = 0 := by
  rw [linearPencil_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [hd k i, map_zero, zero_mul]

/-- A linear matrix pencil of alternating matrices is alternating (`Matrix.IsAlternating`). -/
theorem isAlternating_linearPencil {n m : ℕ} {A : Fin (n + 1) → Matrix (Fin m) (Fin m) R}
    (hA : ∀ k, (A k).IsAlternating) :
    (linearPencil A).IsAlternating :=
  Matrix.isAlternating_iff.mpr
    ⟨transpose_linearPencil A fun k ↦ (hA k).transpose_eq_neg,
      linearPencil_diag_eq_zero A fun k ↦ (hA k).diag_eq_zero⟩

/-- Ring-homomorphism base change commutes with `linearPencil`. -/
theorem map_linearPencil {S : Type*} [CommRing S] (φ : R →+* S) {n m : ℕ}
    (A : Fin (n + 1) → Matrix (Fin m) (Fin m) R) :
    (linearPencil A).map (MvPolynomial.map φ) = linearPencil (fun k ↦ (A k).map φ) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.map_apply, linearPencil_apply, map_sum, map_mul, MvPolynomial.map_C,
    MvPolynomial.map_X]

/-- Matrix congruence `Pᵀ M P` commutes with `linearPencil`. -/
theorem congr_linearPencil {n m : ℕ} (A : Fin (n + 1) → Matrix (Fin m) (Fin m) R)
    (P : Matrix (Fin m) (Fin m) R) :
    (Pᵀ.map MvPolynomial.C) * linearPencil A * (P.map MvPolynomial.C) =
      linearPencil (fun k ↦ Pᵀ * A k * P) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, linearPencil_apply,
    Finset.sum_mul, Finset.mul_sum, map_sum, map_mul]
  calc ∑ r : Fin m, ∑ s : Fin m, ∑ k : Fin (n + 1),
          MvPolynomial.C (P s i) * (MvPolynomial.C (A k s r) * MvPolynomial.X k) *
            MvPolynomial.C (P r j)
      = ∑ r : Fin m, ∑ k : Fin (n + 1), ∑ s : Fin m,
          MvPolynomial.C (P s i) * MvPolynomial.C (A k s r) * MvPolynomial.C (P r j) *
            MvPolynomial.X k := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm.trans ?_
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          ring
    _ = ∑ k : Fin (n + 1), ∑ r : Fin m, ∑ s : Fin m,
          MvPolynomial.C (P s i) * MvPolynomial.C (A k s r) * MvPolynomial.C (P r j) *
            MvPolynomial.X k := Finset.sum_comm

/-- A tuple `A` of `2d × 2d` alternating matrices over `R` is a *linear Pfaffian `R`-representation*
of `f ∈ R[x₀, …, xₙ]` if `Pf(x₀ A₀ + ⋯ + xₙ Aₙ) = f`. -/
def IsLinearPfaffianRepr {n d : ℕ} (f : MvPolynomial (Fin (n + 1)) R)
    (A : Fin (n + 1) → Matrix (Fin (2 * d)) (Fin (2 * d)) R) : Prop :=
  (∀ k, (A k).IsAlternating) ∧ (linearPencil A).pfaffian = f

/-- Definitional unfolding of `IsLinearPfaffianRepr`. -/
theorem isLinearPfaffianRepr_def {n d : ℕ} (f : MvPolynomial (Fin (n + 1)) R)
    (A : Fin (n + 1) → Matrix (Fin (2 * d)) (Fin (2 * d)) R) :
    IsLinearPfaffianRepr f A = ((∀ k, (A k).IsAlternating) ∧ (linearPencil A).pfaffian = f) :=
  rfl

/-- Characterization of `IsLinearPfaffianRepr`. -/
@[grind =]
theorem isLinearPfaffianRepr_iff {n d : ℕ} {f : MvPolynomial (Fin (n + 1)) R}
    {A : Fin (n + 1) → Matrix (Fin (2 * d)) (Fin (2 * d)) R} :
    IsLinearPfaffianRepr f A ↔ (∀ k, (A k).IsAlternating) ∧ (linearPencil A).pfaffian = f :=
  Iff.rfl

/-- A polynomial `f ∈ R[x₀, …, xₙ]` *admits a linear Pfaffian `R`-representation* of order `d`
if there exist `2d × 2d` alternating matrices `A₀, …, Aₙ` over `R` with
`Pf(x₀ A₀ + ⋯ + xₙ Aₙ) = f`. -/
def AdmitsLinearPfaffianRepr {n : ℕ} (d : ℕ) (f : MvPolynomial (Fin (n + 1)) R) : Prop :=
  ∃ A : Fin (n + 1) → Matrix (Fin (2 * d)) (Fin (2 * d)) R, IsLinearPfaffianRepr f A

/-- Definitional unfolding of `AdmitsLinearPfaffianRepr`. -/
theorem admitsLinearPfaffianRepr_def {n : ℕ} (d : ℕ) (f : MvPolynomial (Fin (n + 1)) R) :
    AdmitsLinearPfaffianRepr d f =
      ∃ A : Fin (n + 1) → Matrix (Fin (2 * d)) (Fin (2 * d)) R, IsLinearPfaffianRepr f A :=
  rfl

/-- Characterization of `AdmitsLinearPfaffianRepr`. -/
@[grind =]
theorem admitsLinearPfaffianRepr_iff {n : ℕ} {d : ℕ} {f : MvPolynomial (Fin (n + 1)) R} :
    AdmitsLinearPfaffianRepr d f ↔
      ∃ A : Fin (n + 1) → Matrix (Fin (2 * d)) (Fin (2 * d)) R, IsLinearPfaffianRepr f A :=
  Iff.rfl

/-- If `A` is a linear Pfaffian `R`-representation of `f`, then `det(x₀ A₀ + ⋯ + xₙ Aₙ) = f ^ 2`. -/
theorem IsLinearPfaffianRepr.det_eq_sq {n d : ℕ} {f : MvPolynomial (Fin (n + 1)) R}
    {A : Fin (n + 1) → Matrix (Fin (2 * d)) (Fin (2 * d)) R} (h : IsLinearPfaffianRepr f A) :
    (linearPencil A).det = f ^ 2 := by
  have halt := isAlternating_linearPencil h.1
  rw [← Matrix.pfaffian_sq_eq_det halt.transpose_eq_neg halt.diag_eq_zero, h.2]

/-- Matrix congruence scales the Pfaffian of a linear Pfaffian representation by `P.det`. -/
theorem IsLinearPfaffianRepr.congr {n d : ℕ} {f : MvPolynomial (Fin (n + 1)) R}
    {A : Fin (n + 1) → Matrix (Fin (2 * d)) (Fin (2 * d)) R} (h : IsLinearPfaffianRepr f A)
    (P : Matrix (Fin (2 * d)) (Fin (2 * d)) R) :
    IsLinearPfaffianRepr (MvPolynomial.C P.det * f) (fun k ↦ Pᵀ * A k * P) := by
  refine ⟨fun k ↦ (h.1 k).congr P, ?_⟩
  rw [← congr_linearPencil A P]
  have halt := isAlternating_linearPencil h.1
  have hPmap : (Pᵀ.map (MvPolynomial.C : R →+* MvPolynomial (Fin (n + 1)) R)) =
      (P.map MvPolynomial.C)ᵀ := by
    ext i j; rfl
  have hdet : (P.map (MvPolynomial.C : R →+* MvPolynomial (Fin (n + 1)) R)).det =
      MvPolynomial.C P.det := by
    have hmap := ((MvPolynomial.C : R →+* MvPolynomial (Fin (n + 1)) R).map_det P).symm
    simpa [RingHom.mapMatrix_apply] using hmap
  rw [hPmap, Matrix.pfaffian_transpose_mul_mul halt.transpose_eq_neg halt.diag_eq_zero
      (P.map MvPolynomial.C),
    hdet, h.2]

/-- Congruence by a matrix `P` with `P.det = 1` preserves `IsLinearPfaffianRepr` exactly. -/
theorem IsLinearPfaffianRepr.congr_of_det_eq_one {n d : ℕ} {f : MvPolynomial (Fin (n + 1)) R}
    {A : Fin (n + 1) → Matrix (Fin (2 * d)) (Fin (2 * d)) R} (h : IsLinearPfaffianRepr f A)
    {P : Matrix (Fin (2 * d)) (Fin (2 * d)) R} (hP : P.det = 1) :
    IsLinearPfaffianRepr f (fun k ↦ Pᵀ * A k * P) := by
  simpa [hP] using h.congr P

/-- Ring-homomorphism base change preserves `IsLinearPfaffianRepr`. -/
theorem IsLinearPfaffianRepr.map {S : Type*} [CommRing S] (φ : R →+* S) {n d : ℕ}
    {f : MvPolynomial (Fin (n + 1)) R}
    {A : Fin (n + 1) → Matrix (Fin (2 * d)) (Fin (2 * d)) R} (h : IsLinearPfaffianRepr f A) :
    IsLinearPfaffianRepr (MvPolynomial.map φ f) (fun k ↦ (A k).map φ) := by
  refine ⟨fun k ↦ (h.1 k).map φ, ?_⟩
  rw [← map_linearPencil φ A, ← RingHom.map_pfaffian (MvPolynomial.map φ) (linearPencil A), h.2]

/-- Ring-homomorphism base change preserves `AdmitsLinearPfaffianRepr`. -/
theorem AdmitsLinearPfaffianRepr.map {S : Type*} [CommRing S] (φ : R →+* S) {n d : ℕ}
    {f : MvPolynomial (Fin (n + 1)) R} (h : AdmitsLinearPfaffianRepr d f) :
    AdmitsLinearPfaffianRepr d (MvPolynomial.map φ f) :=
  let ⟨A, hA⟩ := h
  ⟨fun k ↦ (A k).map φ, hA.map φ⟩

/-- When doubling has trivial kernel in `R`, `IsLinearPfaffianRepr` only needs
`(A k)ᵀ = -(A k)`. -/
theorem isLinearPfaffianRepr_iff_transpose_eq_neg (h2 : ∀ r : R, r + r = 0 → r = 0)
    {n d : ℕ} {f : MvPolynomial (Fin (n + 1)) R}
    {A : Fin (n + 1) → Matrix (Fin (2 * d)) (Fin (2 * d)) R} :
    IsLinearPfaffianRepr f A ↔ (∀ k, (A k)ᵀ = -(A k)) ∧ (linearPencil A).pfaffian = f := by
  simp only [isLinearPfaffianRepr_iff, Matrix.isAlternating_iff_transpose_eq_neg h2]

/-- In order `d = 0`, the `0 × 0` linear Pfaffian has Pfaffian `1`, so
`AdmitsLinearPfaffianRepr 0 f` holds if and only if `f = 1`, which motivates the positive-degree
restriction `1 ≤ d`. -/
theorem admitsLinearPfaffianRepr_zero_iff {n : ℕ} {f : MvPolynomial (Fin (n + 1)) R} :
    AdmitsLinearPfaffianRepr 0 f ↔ f = 1 := by
  constructor
  · rintro ⟨A, _, hpf⟩
    rw [Matrix.pfaffian_zero_dim] at hpf
    exact hpf.symm
  · rintro rfl
    refine ⟨0, fun _ ↦ Matrix.isAlternating_zero, ?_⟩
    exact Matrix.pfaffian_zero_dim _

end LinearPfaffian

/-! ### 3. Universal Ternary Forms and Nice Representations -/

section TernaryForms

/-- The ternary monomial `x^a y^b z^c` represented in `Fin 3 →₀ ℕ`. -/
noncomputable def monom3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a, b, c]

/-- Coordinate evaluation of `monom3`. -/
@[simp, grind =]
theorem monom3_apply (a b c : ℕ) (i : Fin 3) : monom3 a b c i = ![a, b, c] i :=
  rfl

/-- Total degree of `monom3 a b c` is `a + b + c`. -/
@[simp, grind =]
theorem degree_monom3 (a b c : ℕ) : (monom3 a b c).degree = a + b + c := by
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype]
  · simp [Fin.sum_univ_three, add_assoc]
  · intro _; simp

/-- Injectivity of `monom3`. -/
theorem monom3_eq_iff {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ} :
    monom3 a₁ b₁ c₁ = monom3 a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  constructor
  · intro h
    have h0 := congrFun (congrArg DFunLike.coe h) 0
    have h1 := congrFun (congrArg DFunLike.coe h) 1
    have h2 := congrFun (congrArg DFunLike.coe h) 2
    simp only [monom3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- Expressing `MvPolynomial.monomial (monom3 a b c) 1` as `X 0 ^ a * X 1 ^ b * X 2 ^ c`. -/
@[simp]
theorem monomial_monom3_one {R : Type*} [CommSemiring R] (a b c : ℕ) :
    (MvPolynomial.monomial (monom3 a b c) (1 : R) : MvPolynomial (Fin 3) R) =
      MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c := by
  have hdecomp : monom3 a b c =
      Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c := by
    ext i
    fin_cases i <;> simp
  rw [hdecomp, MvPolynomial.monomial_add_single, MvPolynomial.monomial_add_single,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, mul_one]

/-- The type of ternary monomials `x^a y^b z^c` of exact total degree `d`. -/
abbrev TernaryMonom (d : ℕ) := { α : Fin 3 →₀ ℕ // α.degree = d }

/-- `Fintype` instance on `TernaryMonom d`, obtained by bounding each exponent
below `d + 1`. -/
noncomputable instance instFintypeTernaryMonom (d : ℕ) : Fintype (TernaryMonom d) := by
  have hbound (α : TernaryMonom d) (i : Fin 3) : α.1 i < d + 1 := by
    have hdeg : α.1 0 + α.1 1 + α.1 2 = d := by
      simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype,
        Fin.sum_univ_three, add_assoc] using α.2
    fin_cases i <;> dsimp <;> omega
  have hinj : Function.Injective (fun α : TernaryMonom d ↦
      (fun i : Fin 3 ↦ (⟨α.1 i, hbound α i⟩ : Fin (d + 1)))) := by
    intro α β h
    ext i
    exact congrArg Fin.val (congrFun h i)
  have hfin : Finite (TernaryMonom d) := Finite.of_injective _ hinj
  exact Fintype.ofFinite _

/-- The universal degree-`d` homogeneous ternary polynomial
`∑_{a + b + c = d} Θ_{a,b,c} x^a y^b z^c` over the coefficient polynomial ring
`MvPolynomial (TernaryMonom d) ℤ`. -/
noncomputable def genericTernaryForm (d : ℕ) :
    MvPolynomial (Fin 3) (MvPolynomial (TernaryMonom d) ℤ) :=
  ∑ α : TernaryMonom d, MvPolynomial.C (MvPolynomial.X α) * MvPolynomial.monomial α.1 1

/-- Definitional unfolding of `genericTernaryForm`. -/
theorem genericTernaryForm_def (d : ℕ) :
    genericTernaryForm d =
      ∑ α : TernaryMonom d, MvPolynomial.C (MvPolynomial.X α) * MvPolynomial.monomial α.1 1 :=
  rfl

/-- Expressing `genericTernaryForm d` as a finite sum over `Fin N` via any equivalence
`e : Fin N ≃ TernaryMonom d`. -/
theorem genericTernaryForm_eq_sum_equiv {d N : ℕ} (e : Fin N ≃ TernaryMonom d) :
    genericTernaryForm d =
      ∑ k : Fin N, MvPolynomial.C (MvPolynomial.X (e k)) * MvPolynomial.monomial (e k).1 1 := by
  rw [genericTernaryForm_def]
  exact (Equiv.sum_comp e
    (fun α : TernaryMonom d ↦
      MvPolynomial.C (MvPolynomial.X α) * MvPolynomial.monomial α.1 1)).symm

/-- `genericTernaryForm d` is homogeneous of degree `d`. -/
theorem isHomogeneous_genericTernaryForm (d : ℕ) : (genericTernaryForm d).IsHomogeneous d := by
  rw [genericTernaryForm_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ d fun α _ ↦ ?_
  exact (MvPolynomial.isHomogeneous_monomial (1 : MvPolynomial (TernaryMonom d) ℤ) α.2).C_mul _

/-- The universal coefficient-specialization homomorphism `ℤ[Θ_α] →+* R` sending each indeterminate
`Θ_α` to `f.coeff α.1`. -/
noncomputable def coeffEvalHom {R : Type*} [CommRing R] (d : ℕ) (f : MvPolynomial (Fin 3) R) :
    MvPolynomial (TernaryMonom d) ℤ →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) (fun α ↦ f.coeff α.1)

/-- Definitional unfolding of `coeffEvalHom`. -/
theorem coeffEvalHom_def {R : Type*} [CommRing R] (d : ℕ) (f : MvPolynomial (Fin 3) R) :
    coeffEvalHom d f = MvPolynomial.eval₂Hom (Int.castRingHom R) (fun α ↦ f.coeff α.1) :=
  rfl

/-- Evaluating `coeffEvalHom d f` on `X α` recovers `f.coeff α.1`. -/
@[simp, grind =]
theorem coeffEvalHom_X {R : Type*} [CommRing R] (d : ℕ) (f : MvPolynomial (Fin 3) R)
    (α : TernaryMonom d) :
    coeffEvalHom d f (MvPolynomial.X α) = f.coeff α.1 := by
  rw [coeffEvalHom_def, MvPolynomial.eval₂Hom_X']

/-- Reconstructing any homogeneous ternary polynomial `f` of degree `d` by specializing
`genericTernaryForm d` along `coeffEvalHom d f`. -/
theorem map_genericTernaryForm_of_isHomogeneous {R : Type*} [CommRing R] {d : ℕ}
    {f : MvPolynomial (Fin 3) R} (hf : f.IsHomogeneous d) :
    MvPolynomial.map (coeffEvalHom d f) (genericTernaryForm d) = f := by
  classical
  rw [genericTernaryForm_def, map_sum]
  have hterm :
      (∑ α : TernaryMonom d, MvPolynomial.map (coeffEvalHom d f)
          (MvPolynomial.C (MvPolynomial.X α) * MvPolynomial.monomial α.1 1)) =
        ∑ α : TernaryMonom d, MvPolynomial.monomial α.1 (f.coeff α.1) := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_mul, MvPolynomial.map_C, coeffEvalHom_X, MvPolynomial.map_monomial, map_one,
      MvPolynomial.C_mul_monomial, mul_one]
  rw [hterm]
  ext m
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : m.degree = d
  · let α : TernaryMonom d := ⟨m, hm⟩
    rw [Finset.sum_eq_single α]
    · simp [α]
    · intro β _ hβα
      have hne : β.1 ≠ m := fun h ↦ hβα (Subtype.ext h)
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ α)).elim
  · rw [hf.coeff_eq_zero hm]
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    have hne : β.1 ≠ m := fun h ↦ hm (h ▸ β.2)
    simp [hne]

/-- Any linear Pfaffian representation of `genericTernaryForm d` specializes to a linear Pfaffian
representation of every degree-`d` homogeneous ternary polynomial over any commutative ring `R`. -/
theorem IsLinearPfaffianRepr.spec_of_generic {R : Type*} [CommRing R] {d : ℕ}
    {A : Fin 3 → Matrix (Fin (2 * d)) (Fin (2 * d)) (MvPolynomial (TernaryMonom d) ℤ)}
    (hA : IsLinearPfaffianRepr (genericTernaryForm d) A)
    {f : MvPolynomial (Fin 3) R} (hf : f.IsHomogeneous d) :
    IsLinearPfaffianRepr f (fun k ↦ (A k).map (coeffEvalHom d f)) := by
  have hspec := hA.map (coeffEvalHom d f)
  rwa [map_genericTernaryForm_of_isHomogeneous hf] at hspec

/-- Any global linear Pfaffian representation of `genericTernaryForm d` yields
`AdmitsLinearPfaffianRepr d f` for every degree-`d` homogeneous ternary form `f`. -/
theorem admitsLinearPfaffianRepr_of_generic {R : Type*} [CommRing R] {d : ℕ}
    {A : Fin 3 → Matrix (Fin (2 * d)) (Fin (2 * d)) (MvPolynomial (TernaryMonom d) ℤ)}
    (hA : IsLinearPfaffianRepr (genericTernaryForm d) A)
    {f : MvPolynomial (Fin 3) R} (hf : f.IsHomogeneous d) :
    AdmitsLinearPfaffianRepr d f :=
  ⟨fun k ↦ (A k).map (coeffEvalHom d f), hA.spec_of_generic hf⟩

/-- A *nice global linear Pfaffian representation* of degree `d` is a linear Pfaffian
representation `A` of `genericTernaryForm d` over `ℤ[Θ_α]` whose entries all lie in
`{-1, 0, 1} ∪ {± Θ_α}` and such that every indeterminate `Θ_α` appears in a unique strictly
upper-triangular position `(k, i, j)` (`i < j`) up to sign. -/
def IsNiceGlobalPfaffianRepr (d : ℕ)
    (A : Fin 3 → Matrix (Fin (2 * d)) (Fin (2 * d)) (MvPolynomial (TernaryMonom d) ℤ)) : Prop :=
  IsLinearPfaffianRepr (genericTernaryForm d) A ∧
    (∀ k i j, A k i j ∈ ({-1, 0, 1} : Set (MvPolynomial (TernaryMonom d) ℤ)) ∨
      ∃ α : TernaryMonom d, A k i j = MvPolynomial.X α ∨ A k i j = -MvPolynomial.X α) ∧
    (∀ α : TernaryMonom d,
      ∃! p : Fin 3 × { p : Fin (2 * d) × Fin (2 * d) // p.1 < p.2 },
        A p.1 p.2.1.1 p.2.1.2 = MvPolynomial.X α ∨
          A p.1 p.2.1.1 p.2.1.2 = -MvPolynomial.X α)

/-- Entrywise concrete-ring characterization of a *nice* linear Pfaffian representation for a
degree-`d` ternary polynomial `f` over `R`. -/
def IsStrictNiceLinearPfaffianRepr {R : Type*} [CommRing R] (d : ℕ)
    (f : MvPolynomial (Fin 3) R) (A : Fin 3 → Matrix (Fin (2 * d)) (Fin (2 * d)) R) : Prop :=
  IsLinearPfaffianRepr f A ∧
    (∀ k i j, A k i j ∈ ({-1, 0, 1} : Set R) ∨
      ∃ α : TernaryMonom d, A k i j = f.coeff α.1 ∨ A k i j = -f.coeff α.1) ∧
    (∀ α : TernaryMonom d,
      ∃! p : Fin 3 × { p : Fin (2 * d) × Fin (2 * d) // p.1 < p.2 },
        A p.1 p.2.1.1 p.2.1.2 = f.coeff α.1 ∨
          A p.1 p.2.1.1 p.2.1.2 = -f.coeff α.1)

/-- A concrete representation `A` of a degree-`d` ternary polynomial `f` is a *nice*
linear Pfaffian representation if `A` is a linear Pfaffian representation of `f` obtained by
specializing a nice global representation `A_univ` along `coeffEvalHom d f`. -/
def IsNiceLinearPfaffianRepr {R : Type*} [CommRing R] (d : ℕ)
    (f : MvPolynomial (Fin 3) R) (A : Fin 3 → Matrix (Fin (2 * d)) (Fin (2 * d)) R) : Prop :=
  IsLinearPfaffianRepr f A ∧
    ∃ A_univ, IsNiceGlobalPfaffianRepr d A_univ ∧
      ∀ k, A k = (A_univ k).map (coeffEvalHom d f)

/-- Definitional unfolding of `IsNiceGlobalPfaffianRepr`. -/
theorem isNiceGlobalPfaffianRepr_def (d : ℕ)
    (A : Fin 3 → Matrix (Fin (2 * d)) (Fin (2 * d)) (MvPolynomial (TernaryMonom d) ℤ)) :
    IsNiceGlobalPfaffianRepr d A =
      (IsLinearPfaffianRepr (genericTernaryForm d) A ∧
        (∀ k i j, A k i j ∈ ({-1, 0, 1} : Set (MvPolynomial (TernaryMonom d) ℤ)) ∨
          ∃ α : TernaryMonom d, A k i j = MvPolynomial.X α ∨ A k i j = -MvPolynomial.X α) ∧
        (∀ α : TernaryMonom d,
          ∃! p : Fin 3 × { p : Fin (2 * d) × Fin (2 * d) // p.1 < p.2 },
            A p.1 p.2.1.1 p.2.1.2 = MvPolynomial.X α ∨
              A p.1 p.2.1.1 p.2.1.2 = -MvPolynomial.X α)) :=
  rfl

/-- Characterization of `IsNiceGlobalPfaffianRepr`. -/
@[grind =]
theorem isNiceGlobalPfaffianRepr_iff (d : ℕ)
    (A : Fin 3 → Matrix (Fin (2 * d)) (Fin (2 * d)) (MvPolynomial (TernaryMonom d) ℤ)) :
    IsNiceGlobalPfaffianRepr d A ↔
      IsLinearPfaffianRepr (genericTernaryForm d) A ∧
        (∀ k i j, A k i j ∈ ({-1, 0, 1} : Set (MvPolynomial (TernaryMonom d) ℤ)) ∨
          ∃ α : TernaryMonom d, A k i j = MvPolynomial.X α ∨ A k i j = -MvPolynomial.X α) ∧
        (∀ α : TernaryMonom d,
          ∃! p : Fin 3 × { p : Fin (2 * d) × Fin (2 * d) // p.1 < p.2 },
            A p.1 p.2.1.1 p.2.1.2 = MvPolynomial.X α ∨
              A p.1 p.2.1.1 p.2.1.2 = -MvPolynomial.X α) :=
  Iff.rfl

/-- Definitional unfolding of `IsStrictNiceLinearPfaffianRepr`. -/
theorem isStrictNiceLinearPfaffianRepr_def {R : Type*} [CommRing R] (d : ℕ)
    (f : MvPolynomial (Fin 3) R) (A : Fin 3 → Matrix (Fin (2 * d)) (Fin (2 * d)) R) :
    IsStrictNiceLinearPfaffianRepr d f A =
      (IsLinearPfaffianRepr f A ∧
        (∀ k i j, A k i j ∈ ({-1, 0, 1} : Set R) ∨
          ∃ α : TernaryMonom d, A k i j = f.coeff α.1 ∨ A k i j = -f.coeff α.1) ∧
        (∀ α : TernaryMonom d,
          ∃! p : Fin 3 × { p : Fin (2 * d) × Fin (2 * d) // p.1 < p.2 },
            A p.1 p.2.1.1 p.2.1.2 = f.coeff α.1 ∨
              A p.1 p.2.1.1 p.2.1.2 = -f.coeff α.1)) :=
  rfl

/-- Definitional unfolding of `IsNiceLinearPfaffianRepr`. -/
theorem isNiceLinearPfaffianRepr_def {R : Type*} [CommRing R] (d : ℕ)
    (f : MvPolynomial (Fin 3) R) (A : Fin 3 → Matrix (Fin (2 * d)) (Fin (2 * d)) R) :
    IsNiceLinearPfaffianRepr d f A =
      (IsLinearPfaffianRepr f A ∧
        ∃ A_univ, IsNiceGlobalPfaffianRepr d A_univ ∧
          ∀ k, A k = (A_univ k).map (coeffEvalHom d f)) :=
  rfl

/-- Characterization of `IsNiceLinearPfaffianRepr`. -/
@[grind =]
theorem isNiceLinearPfaffianRepr_iff {R : Type*} [CommRing R] (d : ℕ)
    (f : MvPolynomial (Fin 3) R) (A : Fin 3 → Matrix (Fin (2 * d)) (Fin (2 * d)) R) :
    IsNiceLinearPfaffianRepr d f A ↔
      IsLinearPfaffianRepr f A ∧
        ∃ A_univ, IsNiceGlobalPfaffianRepr d A_univ ∧
          ∀ k, A k = (A_univ k).map (coeffEvalHom d f) :=
  Iff.rfl

/-- Every nice linear Pfaffian representation is in particular a linear Pfaffian representation. -/
theorem IsNiceLinearPfaffianRepr.isLinearPfaffianRepr {R : Type*} [CommRing R] {d : ℕ}
    {f : MvPolynomial (Fin 3) R} {A : Fin 3 → Matrix (Fin (2 * d)) (Fin (2 * d)) R}
    (hA : IsNiceLinearPfaffianRepr d f A) :
    IsLinearPfaffianRepr f A :=
  hA.1

/-- Coefficient of `α` in the universal ternary form `genericTernaryForm d`. -/
@[simp]
theorem coeff_genericTernaryForm (d : ℕ) (α : TernaryMonom d) :
    (genericTernaryForm d).coeff α.1 = MvPolynomial.X α := by
  classical
  rw [genericTernaryForm_def, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hβα
    have hne : β.1 ≠ α.1 := fun h ↦ hβα (Subtype.ext h)
    simp [hne]
  · intro hmem; exact (hmem (Finset.mem_univ α)).elim

/-- Over the universal coefficient ring `ℤ[Θ_α]`, `IsNiceGlobalPfaffianRepr` is equivalent to
`IsStrictNiceLinearPfaffianRepr` on `genericTernaryForm d`. -/
theorem isNiceGlobalPfaffianRepr_iff_isStrictNice {d : ℕ}
    {A : Fin 3 → Matrix (Fin (2 * d)) (Fin (2 * d)) (MvPolynomial (TernaryMonom d) ℤ)} :
    IsNiceGlobalPfaffianRepr d A ↔ IsStrictNiceLinearPfaffianRepr d (genericTernaryForm d) A := by
  simp only [isNiceGlobalPfaffianRepr_def, isStrictNiceLinearPfaffianRepr_def,
    coeff_genericTernaryForm]

/-- Specializing a nice global representation yields a representation satisfying
`IsNiceLinearPfaffianRepr`, `IsLinearPfaffianRepr`, and the entrywise `{-1, 0, 1} ∪ {± f.coeff}`
condition. -/
theorem IsNiceGlobalPfaffianRepr.spec {R : Type*} [CommRing R] {d : ℕ}
    {A_univ : Fin 3 → Matrix (Fin (2 * d)) (Fin (2 * d)) (MvPolynomial (TernaryMonom d) ℤ)}
    (hA : IsNiceGlobalPfaffianRepr d A_univ) {f : MvPolynomial (Fin 3) R} (hf : f.IsHomogeneous d) :
    IsNiceLinearPfaffianRepr d f (fun k ↦ (A_univ k).map (coeffEvalHom d f)) ∧
      IsLinearPfaffianRepr f (fun k ↦ (A_univ k).map (coeffEvalHom d f)) ∧
      (∀ k i j, (A_univ k).map (coeffEvalHom d f) i j ∈ ({-1, 0, 1} : Set R) ∨
        ∃ α : TernaryMonom d,
          (A_univ k).map (coeffEvalHom d f) i j = f.coeff α.1 ∨
            (A_univ k).map (coeffEvalHom d f) i j = -f.coeff α.1) := by
  have hrepr := hA.1.spec_of_generic hf
  refine ⟨⟨hrepr, A_univ, hA, fun _ ↦ rfl⟩, hrepr, fun k i j ↦ ?_⟩
  rw [Matrix.map_apply]
  rcases hA.2.1 k i j with hconst | ⟨α, hX | hnegX⟩
  · left
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hconst ⊢
    rcases hconst with h | h | h
    · left; rw [h, map_neg, map_one]
    · right; left; rw [h, map_zero]
    · right; right; rw [h, map_one]
  · right; exact ⟨α, Or.inl (by rw [hX, coeffEvalHom_X])⟩
  · right; exact ⟨α, Or.inr (by rw [hnegX, map_neg, coeffEvalHom_X])⟩

/-- Whenever `f : MvPolynomial (Fin 3) R` has pairwise non-opposite degree-`d` coefficients distinct
from `{-1, 0, 1}`, any `IsNiceLinearPfaffianRepr` specialization satisfies the literal
`IsStrictNiceLinearPfaffianRepr` uniqueness condition over `R`. -/
theorem IsNiceLinearPfaffianRepr.isStrictNice {R : Type*} [CommRing R] {d : ℕ}
    {f : MvPolynomial (Fin 3) R}
    {A : Fin 3 → Matrix (Fin (2 * d)) (Fin (2 * d)) R} (hA : IsNiceLinearPfaffianRepr d f A)
    (hsep1 : ∀ α : TernaryMonom d, f.coeff α.1 ∉ ({-1, 0, 1} : Set R))
    (hsep2 : ∀ α β : TernaryMonom d,
      (f.coeff α.1 = f.coeff β.1 ∨ f.coeff α.1 = -f.coeff β.1) → α = β) :
    IsStrictNiceLinearPfaffianRepr d f A := by
  rcases hA with ⟨hrepr, A_univ, hglob, hmap⟩
  have hA_eq : A = fun k ↦ (A_univ k).map (coeffEvalHom d f) := funext hmap
  rw [hA_eq] at hrepr ⊢
  refine ⟨hrepr, fun k i j ↦ ?_, fun α ↦ ?_⟩
  · dsimp only
    rw [Matrix.map_apply]
    rcases hglob.2.1 k i j with hconst | ⟨α, hX | hnegX⟩
    · left
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hconst ⊢
      rcases hconst with h | h | h
      · left; rw [h, map_neg, map_one]
      · right; left; rw [h, map_zero]
      · right; right; rw [h, map_one]
    · right; exact ⟨α, Or.inl (by rw [hX, coeffEvalHom_X])⟩
    · right; exact ⟨α, Or.inr (by rw [hnegX, map_neg, coeffEvalHom_X])⟩
  · rcases hglob.2.2 α with ⟨p₀, hp₀, hp₀_uniq⟩
    refine ⟨p₀, ?_, fun q hq ↦ ?_⟩
    · dsimp only
      rw [Matrix.map_apply]
      rcases hp₀ with hX | hnegX
      · left; rw [hX, coeffEvalHom_X]
      · right; rw [hnegX, map_neg, coeffEvalHom_X]
    · apply hp₀_uniq q
      dsimp only at hq
      rw [Matrix.map_apply] at hq
      rcases hglob.2.1 q.1 q.2.1.1 q.2.1.2 with hconst | ⟨β, hX | hnegX⟩
      · exfalso
        have hneg_mem : -f.coeff α.1 ∈ ({-1, 0, 1} : Set R) →
            f.coeff α.1 ∈ ({-1, 0, 1} : Set R) := by
          rintro (h | h | h)
          · right; right; exact (neg_eq_iff_eq_neg.mp h).trans (neg_neg 1)
          · right; left; exact neg_eq_zero.mp h
          · left; exact neg_eq_iff_eq_neg.mp h
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hconst
        rcases hconst with h | h | h
        · rw [h, map_neg, map_one] at hq
          rcases hq with hq | hq
          · exact hsep1 α (Or.inl hq.symm)
          · exact hsep1 α (hneg_mem (Or.inl hq.symm))
        · rw [h, map_zero] at hq
          rcases hq with hq | hq
          · exact hsep1 α (Or.inr (Or.inl hq.symm))
          · exact hsep1 α (hneg_mem (Or.inr (Or.inl hq.symm)))
        · rw [h, map_one] at hq
          rcases hq with hq | hq
          · exact hsep1 α (Or.inr (Or.inr hq.symm))
          · exact hsep1 α (hneg_mem (Or.inr (Or.inr hq.symm)))
      · have hceq : f.coeff β.1 = f.coeff α.1 ∨ f.coeff β.1 = -f.coeff α.1 := by
          simpa [hX, coeffEvalHom_X] using hq
        obtain rfl := hsep2 β α hceq
        exact Or.inl hX
      · rw [hnegX, map_neg, coeffEvalHom_X] at hq
        have hceq : f.coeff α.1 = -f.coeff β.1 ∨ f.coeff α.1 = f.coeff β.1 := by
          rcases hq with hq | hq
          · left; exact hq.symm
          · right; exact neg_inj.mp hq.symm
        obtain rfl := hsep2 α β hceq.symm
        exact Or.inr hnegX

end TernaryForms

end Papers.arxiv_1712_03600
