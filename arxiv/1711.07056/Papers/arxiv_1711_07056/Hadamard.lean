module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis Bright, "A New Form of Williamson's
   Product Theorem", arXiv:1711.07056v1, https://arxiv.org/abs/1711.07056v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_1711_07056.Defs

/-!
# Williamson Hadamard Matrix Construction and Four-Squares Identity (`arXiv:1711.07056v1`)

Bridge from `Matrix.IsWilliamsonCirculant` and `Matrix.IsWilliamsonSeq` to
`Matrix.IsWilliamsonType`, Williamson's order-`4n` Hadamard matrix plug-in constructions
(`Matrix.williamsonMatrix` and `Matrix.williamsonBlockMatrixFin`), the row-sum four-squares
identity, and concrete order-`20` and order-`24` Hadamard matrix witnesses for Curtis Bright,
*A New Form of Williamson's Product Theorem* (`arXiv:1711.07056v1`,
`williamson-product-theorem.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1711_07056.rowCirculant_row_sum`: constant row sum of `rowCirculant x`.
* `Papers.arxiv_1711_07056.isWilliamsonType_of_isWilliamsonCirculant` and
  `Papers.arxiv_1711_07056.isWilliamsonCirculant_iff_isWilliamsonType`: bridge between
  `Matrix.IsWilliamsonCirculant` and `Matrix.IsWilliamsonType`.
* `Papers.arxiv_1711_07056.isHadamard_williamsonArray_of_isWilliamsonCirculant`,
  `Papers.arxiv_1711_07056.isHadamard_williamsonMatrix_of_isWilliamsonCirculant`, and
  `Papers.arxiv_1711_07056.isHadamard_williamsonBlockMatrixFin_of_isWilliamsonCirculant`:
  Williamson's order-`4n` Hadamard matrix construction from `Matrix.IsWilliamsonCirculant`.
* `Papers.arxiv_1711_07056.isWilliamsonType_rowCirculant_of_isWilliamsonSeq`,
  `Papers.arxiv_1711_07056.isHadamard_williamsonArray_of_isWilliamsonSeq`, and
  `Papers.arxiv_1711_07056.isHadamard_williamsonMatrix_of_isWilliamsonSeq`:
  order-`4n` Hadamard matrix construction from `Matrix.IsWilliamsonSeq`.
* `Papers.arxiv_1711_07056.rowSum_sq_add_eq_four_mul_of_isWilliamsonSeq` and
  `Papers.arxiv_1711_07056.rowSum_sq_add_eq_four_mul_of_isWilliamsonCirculant`:
  four-squares row-sum identity.
* `Papers.arxiv_1711_07056.isHadamard_williamsonMatrix_five`,
  `Papers.arxiv_1711_07056.isHadamard_williamsonBlockMatrixFin_five`,
  `Papers.arxiv_1711_07056.isHadamard_williamsonMatrix_six`, and
  `Papers.arxiv_1711_07056.isHadamard_williamsonBlockMatrixFin_six`:
  explicit order-`20` and order-`24` Hadamard matrix witnesses.

## Source correspondence

* Williamson matrices and order-`4n` Hadamard construction
  (`williamson-product-theorem.tex` lines 62–68): `isWilliamsonType_of_isWilliamsonCirculant`,
  `isWilliamsonCirculant_iff_isWilliamsonType`,
  `isHadamard_williamsonArray_of_isWilliamsonCirculant`,
  `isHadamard_williamsonMatrix_of_isWilliamsonCirculant`,
  `isHadamard_williamsonBlockMatrixFin_of_isWilliamsonCirculant`,
  `rowSum_sq_add_eq_four_mul_of_isWilliamsonCirculant`.
* Williamson sequences (`williamson-product-theorem.tex` lines 69–74):
  `isWilliamsonType_rowCirculant_of_isWilliamsonSeq`,
  `isHadamard_williamsonArray_of_isWilliamsonSeq`,
  `isHadamard_williamsonMatrix_of_isWilliamsonSeq`,
  `rowSum_sq_add_eq_four_mul_of_isWilliamsonSeq`.
-/

public section

namespace Papers.arxiv_1711_07056

open Matrix

/-! ### Constant row sums of row-circulant matrices -/

/-- Every row of `rowCirculant x` has sum equal to the sum of `x`. -/
theorem rowCirculant_row_sum {R : Type*} [AddCommMonoid R] {n : ℕ} (x : Fin n → R) (i : Fin n) :
    ∑ j : Fin n, rowCirculant x i j = ∑ j : Fin n, x j := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    simp only [rowCirculant_apply]
    exact Fintype.sum_equiv (Equiv.subRight i) _ _ fun _ ↦ rfl

/-! ### Bridge to `Matrix.IsWilliamsonType` and Williamson's Hadamard construction -/

/-- Every circulant Williamson quadruple (`Matrix.IsWilliamsonCirculant`) is Williamson-type
(`Matrix.IsWilliamsonType`). -/
theorem isWilliamsonType_of_isWilliamsonCirculant {n : ℕ}
    {A B C D : Matrix (Fin n) (Fin n) ℤ} (hM : Matrix.IsWilliamsonCirculant A B C D) :
    Matrix.IsWilliamsonType A B C D := by
  rw [isWilliamsonCirculant_iff_symm_rowCirculant_pmOne_sum_sq] at hM
  rcases hM with ⟨hsa, hsb, hsc, hsd, ⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, ⟨d, rfl⟩,
    hpa, hpb, hpc, hpd, hsq⟩
  refine ⟨hpa, hpb, hpc, hpd, ?_,
    Matrix.AreAmicable.of_commute_of_isSymm (Matrix.rowCirculant_mul_comm a b) hsa hsb,
    Matrix.AreAmicable.of_commute_of_isSymm (Matrix.rowCirculant_mul_comm a c) hsa hsc,
    Matrix.AreAmicable.of_commute_of_isSymm (Matrix.rowCirculant_mul_comm a d) hsa hsd,
    Matrix.AreAmicable.of_commute_of_isSymm (Matrix.rowCirculant_mul_comm b c) hsb hsc,
    Matrix.AreAmicable.of_commute_of_isSymm (Matrix.rowCirculant_mul_comm b d) hsb hsd,
    Matrix.AreAmicable.of_commute_of_isSymm (Matrix.rowCirculant_mul_comm c d) hsc hsd⟩
  simpa [hsa.eq, hsb.eq, hsc.eq, hsd.eq, sq] using hsq

/-- Characterization of `Matrix.IsWilliamsonCirculant` as symmetric, row-circulant
`Matrix.IsWilliamsonType` quadruples. -/
theorem isWilliamsonCirculant_iff_isWilliamsonType {n : ℕ}
    {A B C D : Matrix (Fin n) (Fin n) ℤ} :
    Matrix.IsWilliamsonCirculant A B C D ↔
      Matrix.IsWilliamsonType A B C D ∧ A.IsSymm ∧ B.IsSymm ∧ C.IsSymm ∧ D.IsSymm ∧
        (∃ a, A = rowCirculant a) ∧ (∃ b, B = rowCirculant b) ∧
        (∃ c, C = rowCirculant c) ∧ (∃ d, D = rowCirculant d) := by
  constructor
  · intro hM
    have hW := isWilliamsonType_of_isWilliamsonCirculant hM
    rw [isWilliamsonCirculant_iff_symm_rowCirculant_pmOne_sum_sq] at hM
    rcases hM with ⟨hsa, hsb, hsc, hsd, hca, hcb, hcc, hcd, _⟩
    exact ⟨hW, hsa, hsb, hsc, hsd, hca, hcb, hcc, hcd⟩
  · rintro ⟨hW, hsa, hsb, hsc, hsd, hca, hcb, hcc, hcd⟩
    rw [isWilliamsonCirculant_iff_symm_rowCirculant_pmOne_sum_sq]
    refine ⟨hsa, hsb, hsc, hsd, hca, hcb, hcc, hcd,
      hW.isPmOne_A, hW.isPmOne_B, hW.isPmOne_C, hW.isPmOne_D, ?_⟩
    simpa [hsa.eq, hsb.eq, hsc.eq, hsd.eq, sq] using hW.gram_sum

/-- Williamson's `4 × 4` block plug-in array (`Matrix.williamsonArray`) of a circulant Williamson
quadruple is an integer Hadamard matrix of order `4 * n`. -/
theorem isHadamard_williamsonArray_of_isWilliamsonCirculant {n : ℕ}
    {A B C D : Matrix (Fin n) (Fin n) ℤ} (hM : Matrix.IsWilliamsonCirculant A B C D) :
    (Matrix.williamsonArray A B C D).IsHadamard :=
  (isWilliamsonType_of_isWilliamsonCirculant hM).isHadamard_williamsonArray

/-- Williamson's `4n × 4n` plug-in matrix (`Matrix.williamsonMatrix`) of a circulant Williamson
quadruple is an integer Hadamard matrix of order `4 * n`. -/
theorem isHadamard_williamsonMatrix_of_isWilliamsonCirculant {n : ℕ}
    {A B C D : Matrix (Fin n) (Fin n) ℤ} (hM : Matrix.IsWilliamsonCirculant A B C D) :
    (Matrix.williamsonMatrix A B C D).IsHadamard :=
  (isWilliamsonType_of_isWilliamsonCirculant hM).isHadamard_williamsonMatrix

/-- Williamson's `4n × 4n` block matrix (`Matrix.williamsonBlockMatrixFin`) of a circulant
Williamson quadruple is an integer Hadamard matrix of order `4 * n`. -/
theorem isHadamard_williamsonBlockMatrixFin_of_isWilliamsonCirculant {n : ℕ}
    {A B C D : Matrix (Fin n) (Fin n) ℤ} (hM : Matrix.IsWilliamsonCirculant A B C D) :
    (Matrix.williamsonBlockMatrixFin A B C D).IsHadamard := by
  rw [Matrix.isWilliamsonCirculant_iff] at hM
  exact hM.1.isHadamard_williamsonBlockMatrixFin

/-- The row-circulant matrices generated by a Williamson sequence form a Williamson-type
quadruple (`Matrix.IsWilliamsonType`). -/
theorem isWilliamsonType_rowCirculant_of_isWilliamsonSeq {n : ℕ} {a b c d : Fin n → ℤ}
    (hW : Matrix.IsWilliamsonSeq a b c d) :
    Matrix.IsWilliamsonType (rowCirculant a) (rowCirculant b)
      (rowCirculant c) (rowCirculant d) :=
  isWilliamsonType_of_isWilliamsonCirculant (isWilliamsonCirculant_rowCirculant_iff.mpr hW)

/-- Williamson's `4 × 4` block plug-in array of a Williamson sequence is an integer Hadamard
matrix of order `4 * n`. -/
theorem isHadamard_williamsonArray_of_isWilliamsonSeq {n : ℕ} {a b c d : Fin n → ℤ}
    (hW : Matrix.IsWilliamsonSeq a b c d) :
    (Matrix.williamsonArray (rowCirculant a) (rowCirculant b)
      (rowCirculant c) (rowCirculant d)).IsHadamard :=
  (isWilliamsonType_rowCirculant_of_isWilliamsonSeq hW).isHadamard_williamsonArray

/-- Williamson's `4n × 4n` plug-in matrix (`Matrix.williamsonMatrix`) of a Williamson sequence is
an integer Hadamard matrix of order `4 * n`. -/
theorem isHadamard_williamsonMatrix_of_isWilliamsonSeq {n : ℕ} {a b c d : Fin n → ℤ}
    (hW : Matrix.IsWilliamsonSeq a b c d) :
    (Matrix.williamsonMatrix (rowCirculant a) (rowCirculant b)
      (rowCirculant c) (rowCirculant d)).IsHadamard :=
  (isWilliamsonType_rowCirculant_of_isWilliamsonSeq hW).isHadamard_williamsonMatrix

/-! ### Row-sum four-squares identity and concrete Hadamard witnesses -/

/-- Williamson's row-sum four-squares identity for Williamson sequences:
`(∑ j, a j)^2 + (∑ j, b j)^2 + (∑ j, c j)^2 + (∑ j, d j)^2 = 4 * n`. -/
theorem rowSum_sq_add_eq_four_mul_of_isWilliamsonSeq {n : ℕ} {a b c d : Fin n → ℤ}
    (hW : Matrix.IsWilliamsonSeq a b c d) :
    (∑ j : Fin n, a j) ^ 2 + (∑ j : Fin n, b j) ^ 2 +
      (∑ j : Fin n, c j) ^ 2 + (∑ j : Fin n, d j) ^ 2 = 4 * (n : ℤ) := by
  simpa [Matrix.seqRowSum_apply] using hW.rowsum_sq_add

/-- Williamson's row-sum four-squares identity for circulant Williamson matrices of positive
order `n`: the sum of squares of the first-row sums equals `4 * n`. -/
theorem rowSum_sq_add_eq_four_mul_of_isWilliamsonCirculant {n : ℕ} [NeZero n]
    {A B C D : Matrix (Fin n) (Fin n) ℤ} (hM : Matrix.IsWilliamsonCirculant A B C D) :
    (∑ j : Fin n, A 0 j) ^ 2 + (∑ j : Fin n, B 0 j) ^ 2 +
      (∑ j : Fin n, C 0 j) ^ 2 + (∑ j : Fin n, D 0 j) ^ 2 = 4 * (n : ℤ) := by
  rcases exists_isWilliamsonSeq_of_isWilliamsonCirculant hM with
    ⟨a, b, c, d, rfl, rfl, rfl, rfl, hW⟩
  simpa [rowCirculant_row_zero] using rowSum_sq_add_eq_four_mul_of_isWilliamsonSeq hW

/-- Explicit integer Hadamard matrix of order `20` constructed from the `n = 5` Williamson
sequence witness via `Matrix.williamsonMatrix`. -/
theorem isHadamard_williamsonMatrix_five :
    (Matrix.williamsonMatrix (rowCirculant williamsonFiveA) (rowCirculant williamsonFiveB)
      (rowCirculant williamsonFiveC) (rowCirculant williamsonFiveD)).IsHadamard :=
  isHadamard_williamsonMatrix_of_isWilliamsonSeq isWilliamsonSeq_five

/-- Explicit integer Hadamard matrix of order `20` constructed from the `n = 5` Williamson
sequence witness via `Matrix.williamsonBlockMatrixFin`. -/
theorem isHadamard_williamsonBlockMatrixFin_five :
    (Matrix.williamsonBlockMatrixFin (rowCirculant williamsonFiveA)
      (rowCirculant williamsonFiveB) (rowCirculant williamsonFiveC)
      (rowCirculant williamsonFiveD)).IsHadamard :=
  isWilliamsonSeq_five.isHadamard_williamsonBlockMatrixFin

/-- Explicit integer Hadamard matrix of order `24` constructed from the `n = 6` Williamson
sequence witness via `Matrix.williamsonMatrix`. -/
theorem isHadamard_williamsonMatrix_six :
    (Matrix.williamsonMatrix (rowCirculant williamsonSixA) (rowCirculant williamsonSixB)
      (rowCirculant williamsonSixC) (rowCirculant williamsonSixD)).IsHadamard :=
  isHadamard_williamsonMatrix_of_isWilliamsonSeq isWilliamsonSeq_six

/-- Explicit integer Hadamard matrix of order `24` constructed from the `n = 6` Williamson
sequence witness via `Matrix.williamsonBlockMatrixFin`. -/
theorem isHadamard_williamsonBlockMatrixFin_six :
    (Matrix.williamsonBlockMatrixFin (rowCirculant williamsonSixA)
      (rowCirculant williamsonSixB) (rowCirculant williamsonSixC)
      (rowCirculant williamsonSixD)).IsHadamard :=
  isWilliamsonSeq_six.isHadamard_williamsonBlockMatrixFin

end Papers.arxiv_1711_07056
