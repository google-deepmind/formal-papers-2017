module

public import Papers.arxiv_1704_08136.Defs

import Papers.arxiv_1704_08136.Necessity
import Papers.arxiv_1704_08136.Sufficient

/-!
# Complete Characterization of Sudoku Rectangle Completion

Formalization of the full if-and-only-if characterization of completable `m × n` (`n = k²`) Sudoku
rectangles (Section 3, Theorem 3), its quotient-remainder form, the regular `9 × 9` (`k = 3`)
specialization of Kanaana and Ravikumar, and intended-domain non-vacuity and refutation witnesses
from Mohammad Mahdian and Ebadollah S. Mahmoodian, *Sudoku Rectangle Completion*
(`arXiv:1704.08136v1`).

## Main declarations

- `Papers.arxiv_1704_08136.exists_isSudokuRectangle`: existence of an `m × k²` Sudoku rectangle
  for every `k, m : ℕ` with `m < k ^ 2`, constructed from `Matrix.cyclicSudokuMatrix`.
- `Papers.arxiv_1704_08136.forall_isSudokuCompletable_iff`: complete characterization of when
  every `(l * k + r) × k²` Sudoku rectangle (`l < k`, `r < k`) is completable to a Sudoku square,
  namely `l = k - 1 ∨ r = 0 ∨ l * k ≤ (k - r) * (k - l)`.
- `Papers.arxiv_1704_08136.forall_isSudokuCompletable_iff_div_mod`: equivalent characterization
  stated directly in terms of `m < k ^ 2`, `m / k`, and `m % k`.
- `Papers.arxiv_1704_08136.forall_isSudokuCompletable_nine_iff`: regular `9 × 9` (`k = 3`)
  specialization showing universal completability holds for `m < 9` if and only if `m ≠ 5`.
- `Papers.arxiv_1704_08136.exists_isSudokuRectangle_isSudokuCompletable_two_two`,
  `Papers.arxiv_1704_08136.forall_isSudokuCompletable_two_two`,
  `Papers.arxiv_1704_08136.exists_isSudokuRectangle_isSudokuCompletable_three_four`,
  `Papers.arxiv_1704_08136.forall_isSudokuCompletable_three_four`,
  `Papers.arxiv_1704_08136.exists_isSudokuRectangle_not_isSudokuCompletable_five_nine`,
  `Papers.arxiv_1704_08136.not_forall_isSudokuCompletable_five_nine`: intended-domain non-vacuity
  and Figure 1 uncompletability witnesses at `(k, m) = (2, 2)`, `(3, 4)`, and `(3, 5)`.

## Source correspondence

Corresponds to Section 1 (regular `n = 9` specialization, Figure 1, Theorem A) and Section 3
(Theorem 3) of `main.tex` (`arXiv:1704.08136v1`):
- Theorem 3: `Papers.arxiv_1704_08136.forall_isSudokuCompletable_iff`,
  `Papers.arxiv_1704_08136.forall_isSudokuCompletable_iff_div_mod`.
- Regular `9 × 9` (`n = 9`) result (Kanaana--Ravikumar):
  `Papers.arxiv_1704_08136.forall_isSudokuCompletable_nine_iff`.
- Figure 1:
  `Papers.arxiv_1704_08136.exists_isSudokuRectangle_not_isSudokuCompletable_five_nine`,
  `Papers.arxiv_1704_08136.not_forall_isSudokuCompletable_five_nine`.
-/

@[expose] public section

namespace Papers.arxiv_1704_08136

open Matrix

section Characterization

/-- Every valid parameter pair `(k, m)` with `m < k ^ 2` admits at least one `m × k²` Sudoku
rectangle, obtained by restricting the reindexed cyclic Sudoku square `cyclicSudokuMatrix k` to its
first `m` rows. -/
theorem exists_isSudokuRectangle {k m : ℕ} (hm : m < k ^ 2) :
    ∃ R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))),
      IsSudokuRectangle m R := by
  let M : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2)) :=
    reindex (sudokuBlockEquiv k) (sudokuBlockEquiv k) (cyclicSudokuMatrix k)
  have hM : M.IsSudokuMatrixFinSq :=
    isSudokuMatrixFinSq_reindex_sudokuBlockEquiv_iff.mpr (isSudokuMatrix_cyclicSudokuMatrix k)
  exact ⟨restrictPartialSudoku m (k ^ 2) M,
    isSudokuRectangle_iff.mpr
      ⟨hm, isPartialSudokuRectangle_restrict_of_isSudokuMatrixFinSq hm.le le_rfl hM⟩⟩

/-- Every `(l * k + r) × k²` Sudoku rectangle (`l < k`, `r < k`) is completable to a `k² × k²`
Sudoku square if and only if `l = k - 1`, `r = 0`, or `l * k ≤ (k - r) * (k - l)`. -/
theorem forall_isSudokuCompletable_iff {k l r : ℕ} (hl : l < k) (hr : r < k) :
    (∀ R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))),
      IsSudokuRectangle (l * k + r) R → IsSudokuCompletable R) ↔
    l = k - 1 ∨ r = 0 ∨ l * k ≤ (k - r) * (k - l) := by
  constructor
  · intro hforall
    by_contra! hneg
    rcases hneg with ⟨hlne, hr0, hcond⟩
    obtain ⟨R, hR, hnot⟩ := exists_isSudokuRectangle_not_isSudokuCompletable hl hr hlne hr0 hcond
    exact hnot (hforall R hR)
  · rintro (rfl | rfl | hcond) R hR
    · have hsub : k ^ 2 - k ≤ (k - 1) * k + r := by
        rw [Nat.sub_mul, one_mul, ← sq]
        exact Nat.le_add_right _ _
      exact isSudokuCompletable_of_sub_le hR hsub
    · rw [add_zero] at hR
      exact isSudokuCompletable_of_eq_mul hR hl
    · exact isSudokuCompletable_of_mul_add_le hR hl hr hcond

/-- Quotient-remainder form of the Sudoku rectangle completion characterization: for every
`m < k ^ 2`, every `m × k²` Sudoku rectangle is completable to a `k² × k²` Sudoku square if and
only if `m / k = k - 1`, `m % k = 0`, or `(m / k) * k ≤ (k - m % k) * (k - m / k)`. -/
theorem forall_isSudokuCompletable_iff_div_mod {k m : ℕ} (hm : m < k ^ 2) :
    (∀ R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))),
      IsSudokuRectangle m R → IsSudokuCompletable R) ↔
    m / k = k - 1 ∨ m % k = 0 ∨ (m / k) * k ≤ (k - m % k) * (k - m / k) := by
  have hk : 0 < k := by
    by_contra hk0
    have hk_zero : k = 0 := by omega
    subst hk_zero
    simp at hm
  have hl : m / k < k := Nat.div_lt_of_lt_mul (by rwa [← sq])
  have hr : m % k < k := Nat.mod_lt m hk
  have hm_eq : (m / k) * k + m % k = m := by rw [mul_comm]; exact Nat.div_add_mod m k
  have hiff := forall_isSudokuCompletable_iff hl hr
  rwa [hm_eq] at hiff

/-- Regular `9 × 9` (`k = 3`) specialization: for `m < 9`, every `m × 9` Sudoku rectangle is
completable to a `9 × 9` Sudoku square if and only if `m ≠ 5`. -/
theorem forall_isSudokuCompletable_nine_iff {m : ℕ} (hm : m < 9) :
    (∀ R : Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) (Option (Fin (3 ^ 2))),
      IsSudokuRectangle m R → IsSudokuCompletable R) ↔ m ≠ 5 := by
  have hm_sq : m < 3 ^ 2 := lt_of_lt_of_eq hm (by decide)
  rw [forall_isSudokuCompletable_iff_div_mod hm_sq]
  have hcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end Characterization

section IntendedDomainWitnesses

/-- Universal completability holds for every `2 × 4` Sudoku rectangle (`k = 2`, `m = 2`). -/
theorem forall_isSudokuCompletable_two_two :
    ∀ R : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) (Option (Fin (2 ^ 2))),
      IsSudokuRectangle 2 R → IsSudokuCompletable R :=
  (forall_isSudokuCompletable_iff_div_mod (k := 2) (m := 2) (by decide)).mpr (Or.inl (by decide))

/-- Intended-domain joint witness at `k = 2`, `m = 2`: there exists a valid `2 × 4` Sudoku
rectangle and it is completable to a `4 × 4` Sudoku square. -/
theorem exists_isSudokuRectangle_isSudokuCompletable_two_two :
    ∃ R : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) (Option (Fin (2 ^ 2))),
      IsSudokuRectangle 2 R ∧ IsSudokuCompletable R := by
  obtain ⟨R, hR⟩ := exists_isSudokuRectangle (k := 2) (m := 2) (by decide)
  exact ⟨R, hR, forall_isSudokuCompletable_two_two R hR⟩

/-- Universal completability holds for every `4 × 9` Sudoku rectangle (`k = 3`, `m = 4`),
exercising the nontrivial non-full-block condition `l * k ≤ (k - r) * (k - l)` (`3 ≤ 4`). -/
theorem forall_isSudokuCompletable_three_four :
    ∀ R : Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) (Option (Fin (3 ^ 2))),
      IsSudokuRectangle 4 R → IsSudokuCompletable R :=
  (forall_isSudokuCompletable_nine_iff (m := 4) (by decide)).mpr (by decide)

/-- Intended-domain joint witness at `k = 3`, `m = 4`: there exists a valid `4 × 9` Sudoku
rectangle and it is completable to a `9 × 9` Sudoku square. -/
theorem exists_isSudokuRectangle_isSudokuCompletable_three_four :
    ∃ R : Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) (Option (Fin (3 ^ 2))),
      IsSudokuRectangle 4 R ∧ IsSudokuCompletable R := by
  obtain ⟨R, hR⟩ := exists_isSudokuRectangle (k := 3) (m := 4) (by decide)
  exact ⟨R, hR, forall_isSudokuCompletable_three_four R hR⟩

/-- Explicit uncompletable `5 × 9` Sudoku rectangle witness (`k = 3`, `m = 5`) via
`figureOneSudokuRect`. -/
theorem exists_isSudokuRectangle_not_isSudokuCompletable_five_nine :
    ∃ R : Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) (Option (Fin (3 ^ 2))),
      IsSudokuRectangle 5 R ∧ ¬ IsSudokuCompletable R :=
  ⟨figureOneSudokuRect, isSudokuRectangle_figureOneSudokuRect,
    not_isSudokuCompletable_figureOneSudokuRect⟩

/-- Refutation of universal completability for `5 × 9` Sudoku rectangles (`k = 3`, `m = 5`) via
`figureOneSudokuRect`. -/
theorem not_forall_isSudokuCompletable_five_nine :
    ¬ ∀ R : Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) (Option (Fin (3 ^ 2))),
      IsSudokuRectangle 5 R → IsSudokuCompletable R :=
  fun h ↦ not_isSudokuCompletable_figureOneSudokuRect
    (h figureOneSudokuRect isSudokuRectangle_figureOneSudokuRect)

end IntendedDomainWitnesses

end Papers.arxiv_1704_08136
