module

public import Papers.arxiv_1704_08136.ColumnExtension

import Mathlib.Tactic.FinCases
import Papers.arxiv_1704_08136.NecessityCaseA

/-!
# Necessity Conditions for Sudoku Rectangle Completion

Formalization of the even- and odd-order large-row constructions and the main necessity theorem for
uncompletable `m × k²` Sudoku rectangles from Section 3 of Mohammad Mahdian and Ebadollah S.
Mahmoodian, *Sudoku Rectangle Completion* (`arXiv:1704.08136v1`).

## Main declarations

- `Papers.arxiv_1704_08136.exists_isSudokuRectangle_not_isSudokuCompletable`: whenever `l < k`,
  `r < k`, `l ≠ k - 1`, `r ≠ 0`, and `(k - r) * (k - l) < l * k`, there exists an uncompletable
  `(l * k + r) × k²` Sudoku rectangle.

## Source correspondence

Corresponds to Section 3 (Theorem 3, necessity) of `main.tex` (`arXiv:1704.08136v1`):
- Theorem 3 (necessity):
  `Papers.arxiv_1704_08136.exists_isSudokuRectangle_not_isSudokuCompletable`.
-/

@[expose] public section

namespace Papers.arxiv_1704_08136

open Matrix

section NecessityConstructions

private lemma mod_add_left_cancel_bc {n a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n)
    (h : (a + b) % n = (a + c) % n) : b = c := by
  have hmod : ∀ x < n, (a + x) % n = if a + x < n then a + x else a + x - n := fun x hx ↦ by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hmod b hb, hmod c hc] at h; split_ifs at h <;> omega

private lemma mod_add_right_cancel_bc {n a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n)
    (h : (a + c) % n = (b + c) % n) : a = b := by
  rw [Nat.add_comm a c, Nat.add_comm b c] at h; exact mod_add_left_cancel_bc hc ha hb h

private def rect4Table (r : Fin 11) (c : Fin 4) : Fin 16 :=
  match r.1, c.1 with
  | 0, 0 => 0  | 0, 1 => 4  | 0, 2 => 8  | 0, 3 => 12
  | 1, 0 => 1  | 1, 1 => 5  | 1, 2 => 9  | 1, 3 => 13
  | 2, 0 => 2  | 2, 1 => 6  | 2, 2 => 15 | 2, 3 => 14
  | 3, 0 => 11 | 3, 1 => 7  | 3, 2 => 3  | 3, 3 => 10
  | 4, 0 => 4  | 4, 1 => 0  | 4, 2 => 12 | 4, 3 => 8
  | 5, 0 => 5  | 5, 1 => 1  | 5, 2 => 13 | 5, 3 => 9
  | 6, 0 => 6  | 6, 1 => 2  | 6, 2 => 14 | 6, 3 => 11
  | 7, 0 => 7  | 7, 1 => 15 | 7, 2 => 10 | 7, 3 => 3
  | 8, 0 => 12 | 8, 1 => 8  | 8, 2 => 11 | 8, 3 => 15
  | 9, 0 => 13 | 9, 1 => 9  | 9, 2 => 5  | 9, 3 => 1
  | _, 0 => 14 | _, 1 => 10 | _, 2 => 6  | _, _ => 2

private lemma rect4_row_inj :
    ∀ r : Fin 11, ∀ c₁ c₂ : Fin 4, rect4Table r c₁ = rect4Table r c₂ → c₁ = c₂ := by decide

private lemma rect4_col_inj :
    ∀ c : Fin 4, ∀ r₁ r₂ : Fin 11, rect4Table r₁ c = rect4Table r₂ c → r₁ = r₂ := by
  intro c; fin_cases c <;> decide

private lemma rect4_blk0_inj :
    ∀ b : Fin 2, ∀ x₁ x₂ : Fin 4, ∀ y₁ y₂ : Fin 4,
      rect4Table ⟨b.1 * 4 + x₁.1, by omega⟩ y₁ =
        rect4Table ⟨b.1 * 4 + x₂.1, by omega⟩ y₂ → x₁ = x₂ ∧ y₁ = y₂ := by
  intro b x₁; fin_cases b <;> fin_cases x₁ <;> decide

private lemma rect4_blk2_inj :
    ∀ x₁ x₂ : Fin 3, ∀ y₁ y₂ : Fin 4,
      rect4Table ⟨8 + x₁.1, by omega⟩ y₁ = rect4Table ⟨8 + x₂.1, by omega⟩ y₂ →
        x₁ = x₂ ∧ y₁ = y₂ := by decide

private lemma rect4_F_hit :
    ∀ c : Fin 2, ∀ s : Fin 8, s ≠ 3 →
      ∃ r : Fin 8, rect4Table ⟨r.1, by omega⟩ ⟨c.1, by omega⟩ = ⟨s.1, by omega⟩ := by decide

private lemma rect4_G_rows :
    ∀ i : Fin 3, ∀ j : Fin 2, 8 ≤ (rect4Table ⟨8 + i.1, by omega⟩ ⟨j.1, by omega⟩).val := by
  decide

private lemma exists_partial_case_b_four {r : ℕ} (hr : r < 4) (hr0 : r ≠ 0) :
    ∃ R : Matrix (Fin (4 ^ 2)) (Fin (4 ^ 2)) (Option (Fin (4 ^ 2))),
      IsPartialSudokuRectangle (2 * 4 + r) 4 R ∧ ¬ IsSudokuCompletable R := by
  let Rfull : Matrix (Fin (4 ^ 2)) (Fin (4 ^ 2)) (Option (Fin (4 ^ 2))) := Matrix.of fun row col ↦
    if h : row.val < 11 ∧ col.val < 4 then some (rect4Table ⟨row.val, h.1⟩ ⟨col.val, h.2⟩)
    else none
  have hRfull_supp : ∀ row col : Fin (4 ^ 2), (Rfull row col).isSome ↔ row.val < 11 ∧ col.val < 4 :=
    fun row col ↦ by simp only [Rfull, Matrix.of_apply]; split_ifs with h <;> simp [h]
  have hRfull : IsPartialSudokuRectangle 11 4 Rfull := by
    refine isPartialSudokuRectangle_iff.mpr ⟨by decide, by decide,
      isPartialSudokuSquare_of_parts ?_ ?_ ?_, hRfull_supp⟩
    · intro row c₁ c₂ s h₁ h₂
      simp only [Rfull, Matrix.of_apply] at h₁ h₂; split_ifs at h₁ h₂
      exact Fin.ext (Fin.mk.inj (rect4_row_inj _ _ _
        ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)))
    · intro col r₁ r₂ s h₁ h₂
      simp only [Rfull, Matrix.of_apply] at h₁ h₂; split_ifs at h₁ h₂
      exact Fin.ext (Fin.mk.inj (rect4_col_inj _ _ _
        ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)))
    · intro b₁ b₂ p₁ p₂ s h₁ h₂
      simp only [Rfull, Matrix.of_apply] at h₁ h₂; split_ifs at h₁ h₂ with hrc₁ hrc₂
      have hb₂ : b₂ = 0 := Fin.ext (by
        have hc := hrc₁.2; rw [sudokuBlockEquiv_apply_eq] at hc; omega)
      subst hb₂
      have hr₁ := sudokuBlockEquiv_apply_eq b₁ p₁.1
      have hr₂ := sudokuBlockEquiv_apply_eq b₁ p₂.1
      have hc₁ : (sudokuBlockEquiv 4 (0, p₁.2)).val = p₁.2.1 := by
        rw [sudokuBlockEquiv_apply_eq]; simp
      have hc₂ : (sudokuBlockEquiv 4 (0, p₂.2)).val = p₂.2.1 := by
        rw [sudokuBlockEquiv_apply_eq]; simp
      have heq : rect4Table ⟨(sudokuBlockEquiv 4 (b₁, p₁.1)).val, hrc₁.1⟩
          ⟨(sudokuBlockEquiv 4 (0, p₁.2)).val, hrc₁.2⟩ =
          rect4Table ⟨(sudokuBlockEquiv 4 (b₁, p₂.1)).val, hrc₂.1⟩
          ⟨(sudokuBlockEquiv 4 (0, p₂.2)).val, hrc₂.2⟩ :=
        (Option.some.inj h₁).trans (Option.some.inj h₂).symm
      rcases (by omega : b₁.1 < 2 ∨ b₁.1 = 2) with hb | hb
      · have h' := rect4_blk0_inj ⟨b₁.1, hb⟩ p₁.1 p₂.1 p₁.2 p₂.2 (by
          convert heq using 2 <;> ext <;> simp [hr₁, hr₂, hc₁, hc₂])
        exact Prod.ext h'.1 h'.2
      · have h' := rect4_blk2_inj ⟨p₁.1.1, by omega⟩ ⟨p₂.1.1, by omega⟩ p₁.2 p₂.2 (by
          convert heq using 2 <;> ext <;> simp [hr₁, hr₂, hc₁, hc₂, hb])
        exact Prod.ext (Fin.ext (congrArg (fun u : Fin 3 ↦ u.1) h'.1)) h'.2
  let R := Matrix.of fun row col ↦ if row.val < 2 * 4 + r then Rfull row col else none
  have hR : IsPartialSudokuRectangle (2 * 4 + r) 4 R :=
    isPartialSudokuRectangle_truncate (by omega) hRfull
  let F : Finset (Fin (4 ^ 2)) := Finset.univ.filter fun s ↦ s.val < 8
  let G : Finset (Fin (4 ^ 2)) := Finset.univ.filter fun s ↦ 8 ≤ s.val
  have hcover : F ∪ G = Finset.univ := by
    ext s; simp only [F, G, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ Nat.lt_or_ge s.val 8⟩
  refine ⟨R, hR, not_isSudokuCompletable_of_obstruction (by decide) hr hr0 (le_refl 2) (by decide)
    hR F G hcover (by decide) 3 ?_ ?_ ?_⟩
  · intro c hc s hsF hsne
    have hs8 : s.val < 8 := (Finset.mem_filter.mp hsF).2
    obtain ⟨row, hrow⟩ := rect4_F_hit ⟨c.val, hc⟩ ⟨s.val, hs8⟩
      (fun h ↦ hsne (Fin.ext (congrArg (fun u : Fin 8 ↦ u.1) h)))
    refine ⟨⟨row.1, by omega⟩, ?_⟩
    simp only [R, Rfull, Matrix.of_apply, show row.1 < 2 * 4 + r by omega,
      show row.1 < 11 by omega, show c.val < 4 by omega, and_self, ↓reduceIte, ↓reduceDIte]
    exact congrArg (fun u : Fin 16 ↦ some u) hrow
  · intro i j
    have hij : (sudokuBlockEquiv 4 (⟨2, by decide⟩, ⟨i.1, lt_trans i.2 hr⟩)).val = 8 + i.1 := by
      rw [sudokuBlockEquiv_apply_eq]; dsimp
    let s := rect4Table ⟨8 + i.1, by omega⟩ ⟨j.1, by omega⟩
    have hsG : s ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      rect4_G_rows ⟨i.1, by omega⟩ j⟩
    refine ⟨s, hsG, ?_⟩
    simp only [R, Rfull, Matrix.of_apply, hij, show 8 + i.1 < 2 * 4 + r by omega,
      show 8 + i.1 < 11 by omega, show j.1 < 4 by omega, and_self, ↓reduceIte, ↓reduceDIte]
    rfl
  · have h8 : (sudokuBlockEquiv 4 (⟨2, by decide⟩, ⟨0, by decide⟩)).val = 8 := by
      rw [sudokuBlockEquiv_apply_eq]; simp
    have h8r : 8 < 2 * 4 + r := by omega
    refine ⟨2, 3, by decide, by decide, by decide, ⟨11, by decide, ?_⟩, ⟨15, by decide, ?_⟩⟩
    · simp only [R, Rfull, Matrix.of_apply, h8, h8r, ↓reduceIte]
      have : (if h : 8 < 11 ∧ (2 : Fin 16).val < 4 then
          some (rect4Table ⟨8, h.1⟩ ⟨(2 : Fin 16).val, h.2⟩) else none) = some 11 := by decide
      exact this
    · simp only [R, Rfull, Matrix.of_apply, h8, h8r, ↓reduceIte]
      have : (if h : 8 < 11 ∧ (3 : Fin 16).val < 4 then
          some (rect4Table ⟨8, h.1⟩ ⟨(3 : Fin 16).val, h.2⟩) else none) = some 15 := by decide
      exact this

private def blockLayoutMatrix (k a : ℕ) (idx : Fin a → Fin k → Fin k) :
    Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) :=
  Matrix.of fun row col ↦
    if hrc : row.val < a * k ∧ col.val < k then
      some (sudokuBlockEquiv k
        (idx ⟨row.val / k, Nat.div_lt_of_lt_mul (mul_comm a k ▸ hrc.1)⟩ ⟨col.val, hrc.2⟩,
          sudokuCellOffset k row))
    else none

private lemma blockLayoutMatrix_apply_block {k a : ℕ} (ha : a ≤ k)
    (idx : Fin a → Fin k → Fin k) (i : Fin a) (x j : Fin k) :
    blockLayoutMatrix k a idx
        (sudokuBlockEquiv k (⟨i.1, lt_of_lt_of_le i.2 ha⟩, x))
        ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_self_pow (by decide) k)⟩ =
      some (sudokuBlockEquiv k (idx i j, x)) := by
  have hrow : (sudokuBlockEquiv k (⟨i.1, lt_of_lt_of_le i.2 ha⟩, x)).val < a * k := by
    rw [sudokuBlockEquiv_apply_eq]
    exact lt_of_lt_of_le (by rw [Nat.add_one_mul]; exact Nat.add_lt_add_left x.2 _)
      (Nat.mul_le_mul_right k i.2)
  have hdiv : (sudokuBlockEquiv k (⟨i.1, lt_of_lt_of_le i.2 ha⟩, x)).val / k = i.1 := by
    rw [← sudokuBlockIdx_val, sudokuBlockIdx_sudokuBlockEquiv]
  simp only [blockLayoutMatrix, Matrix.of_apply, hrow, j.2, and_self, ↓reduceDIte,
    sudokuCellOffset_sudokuBlockEquiv]
  exact congrArg (fun b ↦ some (sudokuBlockEquiv k (idx b j, x))) (Fin.ext hdiv)

private lemma isPartialSudokuRectangle_blockLayout {k a : ℕ} (ha : a ≤ k)
    (idx : Fin a → Fin k → Fin k)
    (hrow : ∀ i : Fin a, Function.Injective (idx i))
    (hcol : ∀ j : Fin k, Function.Injective (fun i ↦ idx i j)) :
    IsPartialSudokuRectangle (a * k) k (blockLayoutMatrix k a idx) := by
  have hsupp : ∀ r c : Fin (k ^ 2),
      (blockLayoutMatrix k a idx r c).isSome ↔ r.val < a * k ∧ c.val < k := fun r c ↦ by
    simp only [blockLayoutMatrix, Matrix.of_apply]; split_ifs with h <;> simp [h]
  have hblk : ∀ b₁ b₂ : Fin k, ∀ p₁ p₂ : Fin k × Fin k, ∀ s : Fin (k ^ 2),
      blockLayoutMatrix k a idx (sudokuBlockEquiv k (b₁, p₁.1))
        (sudokuBlockEquiv k (b₂, p₁.2)) = some s →
      blockLayoutMatrix k a idx (sudokuBlockEquiv k (b₁, p₂.1))
        (sudokuBlockEquiv k (b₂, p₂.2)) = some s → p₁ = p₂ := by
    intro b₁ b₂ p₁ p₂ s h₁ h₂
    simp only [blockLayoutMatrix, Matrix.of_apply] at h₁ h₂; split_ifs at h₁ h₂ with hrc₁ hrc₂
    have heq := (sudokuBlockEquiv k).injective
      ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
    have hdiv1 : (sudokuBlockEquiv k (b₁, p₁.1)).val / k = b₁.1 := by
      rw [← sudokuBlockIdx_val, sudokuBlockIdx_sudokuBlockEquiv]
    have hdiv2 : (sudokuBlockEquiv k (b₁, p₂.1)).val / k = b₁.1 := by
      rw [← sudokuBlockIdx_val, sudokuBlockIdx_sudokuBlockEquiv]
    have hb₂ : b₂.1 = 0 := by
      have hc := hrc₁.2; rw [sudokuBlockEquiv_apply_eq] at hc
      by_contra! hne; have := Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hne); omega
    have hc1 : (sudokuBlockEquiv k (b₂, p₁.2)).val = p₁.2.1 := by
      rw [sudokuBlockEquiv_apply_eq, hb₂, zero_mul, zero_add]
    have hc2 : (sudokuBlockEquiv k (b₂, p₂.2)).val = p₂.2.1 := by
      rw [sudokuBlockEquiv_apply_eq, hb₂, zero_mul, zero_add]
    have hb₁_lt : b₁.1 < a := by
      rw [← hdiv1]; exact Nat.div_lt_of_lt_mul (mul_comm a k ▸ hrc₁.1)
    have hidx : idx ⟨b₁.1, hb₁_lt⟩ p₁.2 = idx ⟨b₁.1, hb₁_lt⟩ p₂.2 := by
      have h1 : (⟨(sudokuBlockEquiv k (b₁, p₁.1)).val / k,
          Nat.div_lt_of_lt_mul (mul_comm a k ▸ hrc₁.1)⟩ : Fin a) = ⟨b₁.1, hb₁_lt⟩ :=
        Fin.ext hdiv1
      have h2 : (⟨(sudokuBlockEquiv k (b₁, p₂.1)).val / k,
          Nat.div_lt_of_lt_mul (mul_comm a k ▸ hrc₂.1)⟩ : Fin a) = ⟨b₁.1, hb₁_lt⟩ :=
        Fin.ext hdiv2
      have h3 : (⟨(sudokuBlockEquiv k (b₂, p₁.2)).val, hrc₁.2⟩ : Fin k) = p₁.2 := Fin.ext hc1
      have h4 : (⟨(sudokuBlockEquiv k (b₂, p₂.2)).val, hrc₂.2⟩ : Fin k) = p₂.2 := Fin.ext hc2
      have := (Prod.mk.inj heq).1
      rwa [h1, h2, h3, h4] at this
    exact Prod.ext (by simpa using (Prod.mk.inj heq).2) (hrow _ hidx)
  refine isPartialSudokuRectangle_iff.mpr
    ⟨by rw [sq]; exact Nat.mul_le_mul_right k ha, Nat.le_self_pow (by decide) k,
      isPartialSudokuSquare_of_parts
        (row_inj_of_block_inj_lt_k (fun r c hc ↦ ((hsupp r c).mp hc).2) hblk) ?_ hblk, hsupp⟩
  intro c r₁ r₂ s h₁ h₂
  simp only [blockLayoutMatrix, Matrix.of_apply] at h₁ h₂; split_ifs at h₁ h₂ with hrc₁ hrc₂
  have heq := (sudokuBlockEquiv k).injective ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
  have hi_eq := hcol ⟨c.val, hrc₁.2⟩ (Prod.mk.inj heq).1
  have hbi : sudokuBlockIdx k r₁ = sudokuBlockIdx k r₂ :=
    Fin.ext (by rw [sudokuBlockIdx_val, sudokuBlockIdx_val]; exact congrArg Fin.val hi_eq)
  rw [← sudokuBlockEquiv_blockIdx_cellOffset k r₁, ← sudokuBlockEquiv_blockIdx_cellOffset k r₂,
    hbi, (Prod.mk.inj heq).2]

private lemma blockLayout_truncate_eq_some {k l r : ℕ} (hr : r < k)
    (idx : Fin (l + 1) → Fin k → Fin k) {row col s : Fin (k ^ 2)}
    (h : (Matrix.of fun r' c' ↦
      if r'.val < l * k + r then blockLayoutMatrix k (l + 1) idx r' c' else none) row col =
      some s) :
    ∃ (i : Fin (l + 1)) (j : Fin k), i.1 = row.val / k ∧
      (i.1 < l ∨ (sudokuCellOffset k row).1 < r) ∧ col.val = j.1 ∧
      idx i j = sudokuBlockIdx k s ∧ sudokuCellOffset k row = sudokuCellOffset k s := by
  simp only [Matrix.of_apply, blockLayoutMatrix] at h
  split_ifs at h with hr_lt hrc
  have hdiv : row.val / k < l + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm, Nat.add_one_mul]; omega)
  have hix : row.val / k < l ∨ (sudokuCellOffset k row).1 < r := by
    by_cases hi : row.val / k < l
    · exact Or.inl hi
    · right; rw [sudokuCellOffset_val]
      have hdiv' : row.val / k = l := by omega
      have := Nat.div_add_mod row.val k; rw [hdiv', mul_comm] at this; omega
  have heq := Option.some.inj h
  have hblk_s := congrArg (sudokuBlockIdx k) heq
  have hoff_s := congrArg (sudokuCellOffset k) heq
  simp only [sudokuBlockIdx_sudokuBlockEquiv, sudokuCellOffset_sudokuBlockEquiv] at hblk_s hoff_s
  exact ⟨⟨row.val / k, hdiv⟩, ⟨col.val, hrc.2⟩, rfl, hix, rfl, hblk_s, hoff_s⟩

private lemma blockLayout_perturb_not_completable {k l r q q' : ℕ}
    (hl : l < k) (hr : r < k) (hr0 : r ≠ 0) (hl3 : 3 ≤ l)
    (hq2 : 2 ≤ q) (hqk : q ≤ k) (hqq' : q' + q = k) (hq'l : q' ≤ l)
    (idx : Fin (l + 1) → Fin k → Fin k)
    (hidx_row : ∀ i, Function.Injective (idx i))
    (hidx_col : ∀ j, Function.Injective (fun i ↦ idx i j))
    (bx bx₁ bx₂ j0₁ j0₂ j1₁ j1₂ : Fin k)
    (hbx : bx.1 < q') (hbx₁ : q' ≤ bx₁.1) (hbx₂ : q' ≤ bx₂.1) (hbx₁₂ : bx₁ ≠ bx₂)
    (hj0₁ : j0₁.1 < q) (hj1₁ : j1₁.1 < q) (hj0₂ : q ≤ j0₂.1) (hj1₂ : q ≤ j1₂.1)
    (hj_ne : j0₂ ≠ j1₂)
    (h01 : idx ⟨0, Nat.succ_pos l⟩ j0₁ = bx) (h02 : idx ⟨0, Nat.succ_pos l⟩ j0₂ = bx₁)
    (h11 : idx ⟨1, by omega⟩ j1₁ = bx) (h12 : idx ⟨1, by omega⟩ j1₂ = bx₂)
    (hmiss_x0 : ∀ i : Fin (l + 1), i.1 < l → idx i j0₂ ≠ bx)
    (hmiss_x1 : ∀ i : Fin (l + 1), i.1 < l → idx i j1₂ ≠ bx)
    (hmiss_x₁ : ∀ i : Fin (l + 1), idx i j0₁ ≠ bx₁)
    (hmiss_x₂ : ∀ i : Fin (l + 1), idx i j1₁ ≠ bx₂)
    (honly_x₁ : ∀ i : Fin (l + 1), i.1 ≠ 0 → idx i j0₂ ≠ bx₁)
    (honly_x₂ : ∀ i : Fin (l + 1), i.1 ≠ 1 → idx i j1₂ ≠ bx₂)
    (hF_hit : ∀ j : Fin k, j.1 < q → ∀ b : Fin k, b.1 < q' →
      ∃ i : Fin (l + 1), i.1 < q' ∧ idx i j = b)
    (hG_bot : ∀ j : Fin k, j.1 < q → q' ≤ (idx ⟨l, Nat.lt_succ_self l⟩ j).1) :
    ∃ R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))),
      IsPartialSudokuRectangle (l * k + r) k R ∧ ¬ IsSudokuCompletable R := by
  classical
  have hkpos : 0 < k := by omega
  let Rfull := blockLayoutMatrix k (l + 1) idx
  let R' := Matrix.of fun row col ↦ if row.val < l * k + r then Rfull row col else none
  have hR' : IsPartialSudokuRectangle (l * k + r) k R' :=
    isPartialSudokuRectangle_truncate (by rw [Nat.add_one_mul]; omega)
      (isPartialSudokuRectangle_blockLayout hl idx hidx_row hidx_col)
  have hR'_lt : ∀ (i : Fin (l + 1)) (x j : Fin k), (i.1 < l ∨ x.1 < r) →
      R' (sudokuBlockEquiv k (⟨i.1, lt_of_lt_of_le i.2 hl⟩, x))
        ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_self_pow (by decide) k)⟩ =
      some (sudokuBlockEquiv k (idx i j, x)) := fun i x j hix ↦ by
    have hlt : (sudokuBlockEquiv k (⟨i.1, lt_of_lt_of_le i.2 hl⟩, x)).val < l * k + r := by
      rw [sudokuBlockEquiv_apply_eq]; dsimp only
      rcases hix with hi | hx
      · have h1 := Nat.mul_le_mul_right k hi; rw [Nat.add_one_mul] at h1; have := x.2; omega
      · have h1 := Nat.mul_le_mul_right k (Nat.le_of_lt_succ i.2); omega
    simp only [R', Matrix.of_apply, hlt, ↓reduceIte]
    exact blockLayoutMatrix_apply_block hl idx i x j
  let xk : Fin k := ⟨k - 1, by omega⟩
  let x : Fin (k ^ 2) := sudokuBlockEquiv k (bx, xk)
  let x₁ : Fin (k ^ 2) := sudokuBlockEquiv k (bx₁, xk)
  let x₂ : Fin (k ^ 2) := sudokuBlockEquiv k (bx₂, xk)
  let r0 : Fin (k ^ 2) := sudokuBlockEquiv k (⟨0, hkpos⟩, xk)
  let r1 : Fin (k ^ 2) := sudokuBlockEquiv k (⟨1, by omega⟩, xk)
  let rl : Fin (k ^ 2) := sudokuBlockEquiv k (⟨l, hl⟩, ⟨0, hkpos⟩)
  let mkCol : Fin k → Fin (k ^ 2) := fun j ↦
    ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_self_pow (by decide) k)⟩
  let c0₁ := mkCol j0₁; let c0₂ := mkCol j0₂; let c1₁ := mkCol j1₁; let c1₂ := mkCol j1₂
  have hcol_ne_bx : ∀ (j : Fin k), (∀ i : Fin (l + 1), i.1 < l → idx i j ≠ bx) →
      ∀ row, R' row (mkCol j) ≠ some x := fun j hmiss row h ↦ by
    obtain ⟨i, j', _, hix, hjv, hblk, hoff⟩ := blockLayout_truncate_eq_some hr idx h
    have hj_eq : j' = j := Fin.ext hjv.symm
    have hidx : idx i j = bx := by rw [← hj_eq, hblk, sudokuBlockIdx_sudokuBlockEquiv]
    rcases hix with hi | hx
    · exact hmiss i hi hidx
    · have : (sudokuCellOffset k row).1 = k - 1 := by rw [hoff, sudokuCellOffset_sudokuBlockEquiv]
      omega
  have hcol_ne_all : ∀ (j b : Fin k), (∀ i : Fin (l + 1), idx i j ≠ b) →
      ∀ row, R' row (mkCol j) ≠ some (sudokuBlockEquiv k (b, xk)) := fun j b hmiss row h ↦ by
    obtain ⟨i, j', _, _, hjv, hblk, _⟩ := blockLayout_truncate_eq_some hr idx h
    exact hmiss i (by rw [← Fin.ext hjv.symm, hblk, sudokuBlockIdx_sudokuBlockEquiv])
  have hr0_c01 : R' r0 c0₁ = some x := by
    rw [hR'_lt ⟨0, by omega⟩ xk j0₁ (Or.inl (by dsimp; omega)), h01]
  have hr0_c02 : R' r0 c0₂ = some x₁ := by
    rw [hR'_lt ⟨0, by omega⟩ xk j0₂ (Or.inl (by dsimp; omega)), h02]
  have hr1_c11 : R' r1 c1₁ = some x := by
    rw [hR'_lt ⟨1, by omega⟩ xk j1₁ (Or.inl (by dsimp; omega)), h11]
  have hr1_c12 : R' r1 c1₂ = some x₂ := by
    rw [hR'_lt ⟨1, by omega⟩ xk j1₂ (Or.inl (by dsimp; omega)), h12]
  let S1 := Matrix.of fun row col ↦ if row = r0 then R' r0 (Equiv.swap c0₁ c0₂ col) else R' row col
  have hr0_lt : r0.val < l * k + r := by
    rw [sudokuBlockEquiv_apply_eq]; dsimp only [xk]
    have := Nat.mul_le_mul_right k (by omega : 1 ≤ l); omega
  have hS1 : IsPartialSudokuRectangle (l * k + r) k S1 :=
    isPartialSudokuRectangle_swap hR' hr0_lt
      (by dsimp [c0₁, mkCol]; omega) (by dsimp [c0₂, mkCol]; omega)
      hr0_c01 hr0_c02 (hcol_ne_bx j0₂ hmiss_x0) (hcol_ne_all j0₁ bx₁ hmiss_x₁)
  have hr0_ne_r1 : r0 ≠ r1 := fun h ↦ by
    have := congrArg (fun u : Fin k × Fin k ↦ u.1.1) ((sudokuBlockEquiv k).injective h)
    dsimp at this; omega
  have hc0₁_ne_c1₂ : c0₁ ≠ c1₂ := fun h ↦ by
    have := congrArg Fin.val h; dsimp [c0₁, c1₂, mkCol] at this; omega
  have hc0₂_ne_c1₁ : c0₂ ≠ c1₁ := fun h ↦ by
    have := congrArg Fin.val h; dsimp [c0₂, c1₁, mkCol] at this; omega
  have hc0₂_ne_c1₂ : c0₂ ≠ c1₂ := fun h ↦
    hj_ne (Fin.ext (by have := congrArg Fin.val h; exact this))
  have hx₁_ne_x₂ : x₁ ≠ x₂ := fun h ↦
    hbx₁₂ (Prod.mk.inj ((sudokuBlockEquiv k).injective h)).1
  have hx_ne_x₁ : x ≠ x₁ := fun h ↦ by
    have := congrArg Fin.val (Prod.mk.inj ((sudokuBlockEquiv k).injective h)).1; omega
  have hx_ne_x₂ : x ≠ x₂ := fun h ↦ by
    have := congrArg Fin.val (Prod.mk.inj ((sudokuBlockEquiv k).injective h)).1; omega
  have hS1_r1_c11 : S1 r1 c1₁ = some x := by simp [S1, hr0_ne_r1.symm, hr1_c11]
  have hS1_r1_c12 : S1 r1 c1₂ = some x₂ := by simp [S1, hr0_ne_r1.symm, hr1_c12]
  have hS1_ne_x : ∀ row, S1 row c1₂ ≠ some x := fun row ↦ by
    by_cases hrow : row = r0
    · subst hrow; simp only [S1, Matrix.of_apply, ↓reduceIte,
        Equiv.swap_apply_of_ne_of_ne hc0₁_ne_c1₂.symm hc0₂_ne_c1₂.symm]
      exact hcol_ne_bx j1₂ hmiss_x1 r0
    · simp only [S1, Matrix.of_apply, hrow, ↓reduceIte]; exact hcol_ne_bx j1₂ hmiss_x1 row
  have hS1_ne_x2 : ∀ row, S1 row c1₁ ≠ some x₂ := fun row ↦ by
    by_cases hrow : row = r0
    · subst hrow; simp only [S1, Matrix.of_apply, ↓reduceIte]
      by_cases hcc : c1₁ = c0₁
      · rw [hcc, Equiv.swap_apply_left, hr0_c02]; exact fun h ↦ hx₁_ne_x₂ (Option.some.inj h)
      · rw [Equiv.swap_apply_of_ne_of_ne hcc hc0₂_ne_c1₁.symm]
        exact hcol_ne_all j1₁ bx₂ hmiss_x₂ r0
    · simp only [S1, Matrix.of_apply, hrow, ↓reduceIte]; exact hcol_ne_all j1₁ bx₂ hmiss_x₂ row
  let S2 := Matrix.of fun row col ↦ if row = r1 then S1 r1 (Equiv.swap c1₁ c1₂ col) else S1 row col
  have hr1_lt : r1.val < l * k + r := by
    rw [sudokuBlockEquiv_apply_eq]; dsimp only [xk]
    have := Nat.mul_le_mul_right k (by omega : 2 ≤ l); omega
  have hS2 : IsPartialSudokuRectangle (l * k + r) k S2 :=
    isPartialSudokuRectangle_swap hS1 hr1_lt
      (by dsimp [c1₁, mkCol]; omega) (by dsimp [c1₂, mkCol]; omega)
      hS1_r1_c11 hS1_r1_c12 hS1_ne_x hS1_ne_x2
  have hrl_lt : rl.val < l * k + r := by rw [sudokuBlockEquiv_apply_eq]; dsimp; omega
  have hR'_blk_lt : ∀ row col s, sudokuBlockIdx k row = ⟨l, hl⟩ → R' row col = some s →
      (sudokuCellOffset k s).1 < r := fun row col s hblk h ↦ by
    obtain ⟨i, _, hidiv, hix, _, _, hoff⟩ := blockLayout_truncate_eq_some hr idx h
    have hi_eq : i.1 = l := by rw [hidiv, ← sudokuBlockIdx_val, hblk]
    rcases hix with hlt | hx
    · omega
    · rwa [← hoff]
  have hS2_blk_lt : ∀ row col s, sudokuBlockIdx k row = sudokuBlockIdx k rl → col.val < k →
      S2 row col = some s → (sudokuCellOffset k s).1 < r := fun row col s hblk _ h ↦ by
    have hne0 : row ≠ r0 := fun heq ↦ by
      rw [heq, sudokuBlockIdx_sudokuBlockEquiv, sudokuBlockIdx_sudokuBlockEquiv] at hblk
      have := congrArg Fin.val hblk; dsimp at this; omega
    have hne1 : row ≠ r1 := fun heq ↦ by
      rw [heq, sudokuBlockIdx_sudokuBlockEquiv, sudokuBlockIdx_sudokuBlockEquiv] at hblk
      have := congrArg Fin.val hblk; dsimp at this; omega
    simp only [S2, S1, Matrix.of_apply, hne1, hne0, ↓reduceIte] at h
    exact hR'_blk_lt row col s (by simpa [rl] using hblk) h
  have hS2_ne_row_x1 : ∀ c, S2 rl c ≠ some x₁ := fun c h ↦ by
    have hck : c.val < k := ((hS2.isSome_iff rl c).mp (by rw [h]; rfl)).2
    have := hS2_blk_lt rl c x₁ rfl hck h
    rw [sudokuCellOffset_sudokuBlockEquiv] at this; dsimp [xk] at this; omega
  have hS2_ne_blk_x1 : ∀ row col, sudokuBlockIdx k row = sudokuBlockIdx k rl → col.val < k →
      S2 row col ≠ some x₁ := fun row col hblk hck h ↦ by
    have := hS2_blk_lt row col x₁ hblk hck h
    rw [sudokuCellOffset_sudokuBlockEquiv] at this; dsimp [xk] at this; omega
  have hS2_ne_col_x1 : ∀ row, S2 row c0₂ ≠ some x₁ := fun row h ↦ by
    by_cases h1 : row = r1
    · subst h1; simp only [S2, S1, Matrix.of_apply, ↓reduceIte,
        Equiv.swap_apply_of_ne_of_ne hc0₂_ne_c1₁ hc0₂_ne_c1₂, hr0_ne_r1.symm] at h
      obtain ⟨i, j', hidiv, _, hjv, hblk, _⟩ := blockLayout_truncate_eq_some hr idx h
      have hi1 : i.1 = 1 := by
        rw [hidiv]; have := sudokuBlockIdx_val r1; rw [sudokuBlockIdx_sudokuBlockEquiv] at this
        exact this.symm
      have hj_eq : j' = j0₂ := Fin.ext hjv.symm
      exact honly_x₁ i (by omega) (by rw [← hj_eq, hblk, sudokuBlockIdx_sudokuBlockEquiv])
    · by_cases h0 : row = r0
      · subst h0; simp only [S2, S1, Matrix.of_apply, h1, ↓reduceIte, Equiv.swap_apply_right,
          hr0_c01] at h
        exact hx_ne_x₁ (Option.some.inj h)
      · simp only [S2, S1, Matrix.of_apply, h1, h0, ↓reduceIte] at h
        obtain ⟨i, j', hidiv, _, hjv, hblk, hoff⟩ := blockLayout_truncate_eq_some hr idx h
        have hi0 : i.1 ≠ 0 := fun hi0' ↦ h0 (by
          rw [← sudokuBlockEquiv_blockIdx_cellOffset k row]
          have ho : sudokuCellOffset k row = xk := by
            rw [hoff, sudokuCellOffset_sudokuBlockEquiv]
          exact congrArg (sudokuBlockEquiv k) (Prod.ext (Fin.ext (by
            rw [sudokuBlockIdx_val, ← hidiv]; exact hi0')) ho))
        have hj_eq : j' = j0₂ := Fin.ext hjv.symm
        exact honly_x₁ i hi0 (by rw [← hj_eq, hblk, sudokuBlockIdx_sudokuBlockEquiv])
  let S3 := Matrix.of fun row col ↦ if row = rl ∧ col = c0₂ then some x₁ else S2 row col
  have hS3 : IsPartialSudokuRectangle (l * k + r) k S3 :=
    isPartialSudokuRectangle_overwrite hS2 hrl_lt (by dsimp [c0₂, mkCol]; exact j0₂.2)
      hS2_ne_row_x1 hS2_ne_col_x1 hS2_ne_blk_x1
  have hS3_ne_row_x2 : ∀ c, S3 rl c ≠ some x₂ := fun c h ↦ by
    simp only [S3, Matrix.of_apply] at h; split_ifs at h with hc
    · exact hx₁_ne_x₂ (Option.some.inj h)
    · have hck : c.val < k := ((hS2.isSome_iff rl c).mp (by rw [h]; rfl)).2
      have := hS2_blk_lt rl c x₂ rfl hck h
      rw [sudokuCellOffset_sudokuBlockEquiv] at this; dsimp [xk] at this; omega
  have hS3_ne_blk_x2 : ∀ row col, sudokuBlockIdx k row = sudokuBlockIdx k rl → col.val < k →
      S3 row col ≠ some x₂ := fun row col hblk hck h ↦ by
    simp only [S3, Matrix.of_apply] at h; split_ifs at h with hc
    · exact hx₁_ne_x₂ (Option.some.inj h)
    · have := hS2_blk_lt row col x₂ hblk hck h
      rw [sudokuCellOffset_sudokuBlockEquiv] at this; dsimp [xk] at this; omega
  have hS3_ne_col_x2 : ∀ row, S3 row c1₂ ≠ some x₂ := fun row h ↦ by
    simp only [S3, Matrix.of_apply, hc0₂_ne_c1₂.symm, and_false, ↓reduceIte] at h
    by_cases h1 : row = r1
    · subst h1; simp only [S2, S1, Matrix.of_apply, ↓reduceIte, Equiv.swap_apply_right,
        hr0_ne_r1.symm, hr1_c11] at h
      exact hx_ne_x₂ (Option.some.inj h)
    · by_cases h0 : row = r0
      · subst h0; simp only [S2, S1, Matrix.of_apply, h1, ↓reduceIte,
          Equiv.swap_apply_of_ne_of_ne hc0₁_ne_c1₂.symm hc0₂_ne_c1₂.symm] at h
        obtain ⟨i, j', hidiv, _, hjv, hblk, _⟩ := blockLayout_truncate_eq_some hr idx h
        have hi0 : i.1 = 0 := by
          rw [hidiv]; have := sudokuBlockIdx_val r0; rw [sudokuBlockIdx_sudokuBlockEquiv] at this
          exact this.symm
        have hj_eq : j' = j1₂ := Fin.ext hjv.symm
        exact honly_x₂ i (by omega) (by rw [← hj_eq, hblk, sudokuBlockIdx_sudokuBlockEquiv])
      · simp only [S2, S1, Matrix.of_apply, h1, h0, ↓reduceIte] at h
        obtain ⟨i, j', hidiv, _, hjv, hblk, hoff⟩ := blockLayout_truncate_eq_some hr idx h
        have hi1 : i.1 ≠ 1 := fun hi1' ↦ h1 (by
          rw [← sudokuBlockEquiv_blockIdx_cellOffset k row]
          have ho : sudokuCellOffset k row = xk := by
            rw [hoff, sudokuCellOffset_sudokuBlockEquiv]
          exact congrArg (sudokuBlockEquiv k) (Prod.ext (Fin.ext (by
            rw [sudokuBlockIdx_val, ← hidiv]; exact hi1')) ho))
        have hj_eq : j' = j1₂ := Fin.ext hjv.symm
        exact honly_x₂ i hi1 (by rw [← hj_eq, hblk, sudokuBlockIdx_sudokuBlockEquiv])
  let S4 := Matrix.of fun row col ↦ if row = rl ∧ col = c1₂ then some x₂ else S3 row col
  have hS4 : IsPartialSudokuRectangle (l * k + r) k S4 :=
    isPartialSudokuRectangle_overwrite hS3 hrl_lt (by dsimp [c1₂, mkCol]; exact j1₂.2)
      hS3_ne_row_x2 hS3_ne_col_x2 hS3_ne_blk_x2
  let F : Finset (Fin (k ^ 2)) := Finset.univ.filter fun s ↦ (sudokuBlockIdx k s).1 < q'
  let G : Finset (Fin (k ^ 2)) := Finset.univ.filter fun s ↦ q' ≤ (sudokuBlockIdx k s).1
  have hcover : F ∪ G = Finset.univ := by
    ext s; simp only [F, G, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ Nat.lt_or_ge _ q'⟩
  have hGcard : G.card = q * k := by
    have himg : (Finset.univ : Finset (Fin q × Fin k)).image
        (fun p ↦ sudokuBlockEquiv k (⟨q' + p.1.1, by omega⟩, p.2)) = G := by
      ext s; simp only [G, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      refine ⟨fun ⟨p, hp⟩ ↦ by rw [← hp, sudokuBlockIdx_sudokuBlockEquiv]; simp, fun hs ↦ ?_⟩
      refine ⟨(⟨(sudokuBlockIdx k s).1 - q', by omega⟩, sudokuCellOffset k s), ?_⟩
      have hb : (⟨q' + ((sudokuBlockIdx k s).1 - q'), by omega⟩ : Fin k) = sudokuBlockIdx k s :=
        Fin.ext (by dsimp; omega)
      dsimp only; rw [hb, sudokuBlockEquiv_blockIdx_cellOffset]
    have hinj : Function.Injective
        (fun p : Fin q × Fin k ↦ sudokuBlockEquiv k (⟨q' + p.1.1, by omega⟩, p.2)) :=
      fun p₁ p₂ h ↦ by
        have hp := (sudokuBlockEquiv k).injective h
        exact Prod.ext
          (Fin.ext (by have := congrArg (fun u : Fin k × Fin k ↦ u.1.1) hp; dsimp at this; omega))
          (Prod.mk.inj hp).2
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hx₁G : x₁ ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [sudokuBlockIdx_sudokuBlockEquiv]; exact hbx₁⟩
  have hx₂G : x₂ ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [sudokuBlockIdx_sudokuBlockEquiv]; exact hbx₂⟩
  refine ⟨S4, hS4, not_isSudokuCompletable_of_obstruction hl hr hr0 hq2 hqk hS4 F G hcover
    hGcard x ?_ ?_ ?_⟩
  · intro col hcol s hsF hsne
    have hq'_lt : (sudokuBlockIdx k s).1 < q' := (Finset.mem_filter.mp hsF).2
    obtain ⟨i, hi_lt, hidx_eq⟩ := hF_hit ⟨col.val, lt_of_lt_of_le hcol hqk⟩ hcol
      (sudokuBlockIdx k s) hq'_lt
    let row : Fin (k ^ 2) := sudokuBlockEquiv k (⟨i.1, lt_of_lt_of_le i.2 hl⟩, sudokuCellOffset k s)
    have hi_l : i.1 < l := lt_of_lt_of_le hi_lt hq'l
    have hR'_eq : R' row col = some s := by
      have hc_eq : col = mkCol ⟨col.val, lt_of_lt_of_le hcol hqk⟩ := rfl
      rw [hc_eq, hR'_lt i (sudokuCellOffset k s) ⟨col.val, lt_of_lt_of_le hcol hqk⟩ (Or.inl hi_l),
        hidx_eq, sudokuBlockEquiv_blockIdx_cellOffset]
    have hrow_ne_rl : row ≠ rl := fun h ↦ by
      have := congrArg (fun u : Fin k × Fin k ↦ u.1.1) ((sudokuBlockEquiv k).injective h)
      dsimp at this; omega
    have hcol_ne_c02 : col ≠ c0₂ := fun h ↦ by
      have := congrArg Fin.val h; dsimp [c0₂, mkCol] at this; omega
    have hcol_ne_c12 : col ≠ c1₂ := fun h ↦ by
      have := congrArg Fin.val h; dsimp [c1₂, mkCol] at this; omega
    have hS4_eq : S4 row col = R' row col := by
      simp only [S4, S3, Matrix.of_apply, hrow_ne_rl, false_and, ↓reduceIte]
      have hS2_eq : S2 row col = S1 row col := by
        by_cases h1 : row = r1
        · simp only [S2, Matrix.of_apply, h1, ↓reduceIte]
          have hc_ne_c11 : col ≠ c1₁ := fun h ↦ hsne (Option.some.inj (by
            rw [← hR'_eq, h1, h, hr1_c11]))
          rw [Equiv.swap_apply_of_ne_of_ne hc_ne_c11 hcol_ne_c12]
        · simp [S2, h1]
      rw [hS2_eq]
      by_cases h0 : row = r0
      · simp only [S1, Matrix.of_apply, h0, ↓reduceIte]
        have hc_ne_c01 : col ≠ c0₁ := fun h ↦ hsne (Option.some.inj (by
          rw [← hR'_eq, h0, h, hr0_c01]))
        rw [Equiv.swap_apply_of_ne_of_ne hc_ne_c01 hcol_ne_c02]
      · simp [S1, h0]
    exact ⟨row, hS4_eq.trans hR'_eq⟩
  · intro i j
    let row : Fin (k ^ 2) := sudokuBlockEquiv k (⟨l, hl⟩, ⟨i.1, lt_trans i.2 hr⟩)
    let col : Fin (k ^ 2) := mkCol ⟨j.1, lt_of_lt_of_le j.2 hqk⟩
    have hrow_ne0 : row ≠ r0 := fun h ↦ by
      have := congrArg (fun u : Fin k × Fin k ↦ u.1.1) ((sudokuBlockEquiv k).injective h)
      dsimp at this; omega
    have hrow_ne1 : row ≠ r1 := fun h ↦ by
      have := congrArg (fun u : Fin k × Fin k ↦ u.1.1) ((sudokuBlockEquiv k).injective h)
      dsimp at this; omega
    have hcol_ne02 : col ≠ c0₂ := fun h ↦ by
      have := congrArg Fin.val h; dsimp [col, c0₂, mkCol] at this; omega
    have hcol_ne12 : col ≠ c1₂ := fun h ↦ by
      have := congrArg Fin.val h; dsimp [col, c1₂, mkCol] at this; omega
    have hR'_eq : R' row col = some (sudokuBlockEquiv k
        (idx ⟨l, Nat.lt_succ_self l⟩ ⟨j.1, lt_of_lt_of_le j.2 hqk⟩, ⟨i.1, lt_trans i.2 hr⟩)) :=
      hR'_lt ⟨l, Nat.lt_succ_self l⟩ ⟨i.1, lt_trans i.2 hr⟩ ⟨j.1, lt_of_lt_of_le j.2 hqk⟩
        (Or.inr i.2)
    have hS4_eq : S4 row col = R' row col := by
      simp [S4, S3, S2, S1, hcol_ne12, hcol_ne02, hrow_ne1, hrow_ne0]
    refine ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hS4_eq.trans hR'_eq⟩
    rw [sudokuBlockIdx_sudokuBlockEquiv]
    exact hG_bot ⟨j.1, lt_of_lt_of_le j.2 hqk⟩ j.2
  · have hS4_c02 : S4 rl c0₂ = some x₁ := by simp [S4, S3, hc0₂_ne_c1₂]
    have hS4_c12 : S4 rl c1₂ = some x₂ := by simp [S4]
    by_cases hord : c0₂.1 < c1₂.1
    · exact ⟨c0₂, c1₂, hj0₂, hord, j1₂.2, ⟨x₁, hx₁G, hS4_c02⟩, ⟨x₂, hx₂G, hS4_c12⟩⟩
    · have hord' : c1₂.1 < c0₂.1 := by
        have hne : c0₂.1 ≠ c1₂.1 := fun h ↦ hc0₂_ne_c1₂ (Fin.ext h)
        omega
      exact ⟨c1₂, c0₂, hj1₂, hord', j0₂.2, ⟨x₂, hx₂G, hS4_c12⟩, ⟨x₁, hx₁G, hS4_c02⟩⟩

private lemma exists_partial_case_b_even {k l r : ℕ} (hk6 : 6 ≤ k) (heven : Even k)
    (hl : l < k) (hlne : l ≠ k - 1) (hr : r < k) (hr0 : r ≠ 0) (h2l : k ≤ 2 * l) :
    ∃ R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))),
      IsPartialSudokuRectangle (l * k + r) k R ∧ ¬ IsSudokuCompletable R := by
  obtain ⟨q, hkq⟩ := heven
  have hq_eq : k = 2 * q := by omega
  have hq3 : 3 ≤ q := by omega
  have hlq : q ≤ l := by omega
  have hl_le : l ≤ 2 * q - 2 := by omega
  let pi : Fin q → Fin q := fun j ↦
    if hj0 : j.1 = 0 then ⟨1, by omega⟩ else if hj1 : j.1 = q - 1 then ⟨0, by omega⟩
    else if hj2 : j.1 = q - 2 then ⟨2, by omega⟩ else ⟨j.1 + 2, by omega⟩
  have hpi_inj : Function.Injective pi := fun j₁ j₂ h ↦ by
    have hv := congrArg Fin.val h; dsimp only [pi] at hv
    have := j₁.2; have := j₂.2
    split_ifs at hv <;> dsimp only at hv <;> exact Fin.ext (by omega)
  let idx : Fin (l + 1) → Fin k → Fin k := fun i j ↦
    if i.1 < q then
      if j.1 < q then
        ⟨(i.1 + j.1) % q, by have := Nat.mod_lt (i.1 + j.1) (by omega : 0 < q); omega⟩
      else
        ⟨q + (i.1 + (j.1 - q)) % q, by
          have := Nat.mod_lt (i.1 + (j.1 - q)) (by omega : 0 < q); omega⟩
    else
      if j.1 < q then ⟨q + (pi ⟨(i.1 - q + j.1) % q, Nat.mod_lt _ (by omega)⟩).1, by
        have := (pi ⟨(i.1 - q + j.1) % q, Nat.mod_lt _ (by omega)⟩).2; omega⟩
      else ⟨q - 1 - ((i.1 - q + (j.1 - q)) % q), by
        have := Nat.mod_lt (i.1 - q + (j.1 - q)) (by omega : 0 < q); omega⟩
  have hidx_row : ∀ i : Fin (l + 1), Function.Injective (idx i) := fun i j₁ j₂ h ↦ by
    have hv := congrArg Fin.val h; dsimp only [idx] at hv
    have := i.2; have := j₁.2; have := j₂.2
    by_cases hi : i.1 < q <;> by_cases hj₁ : j₁.1 < q <;> by_cases hj₂ : j₂.1 < q
    · simp only [hi, hj₁, hj₂, ↓reduceIte] at hv
      exact Fin.ext (mod_add_left_cancel_bc hi hj₁ hj₂ hv)
    · simp only [hi, hj₁, hj₂, ↓reduceIte] at hv
      have := Nat.mod_lt (i.1 + j₁.1) (by omega : 0 < q); omega
    · simp only [hi, hj₁, hj₂, ↓reduceIte] at hv
      have := Nat.mod_lt (i.1 + j₂.1) (by omega : 0 < q); omega
    · simp only [hi, hj₁, hj₂, ↓reduceIte] at hv
      have := mod_add_left_cancel_bc hi (by omega : j₁.1 - q < q) (by omega : j₂.1 - q < q)
        (by omega)
      exact Fin.ext (by omega)
    · simp only [hi, hj₁, hj₂, ↓reduceIte] at hv
      have hpi_eq : pi ⟨(i.1 - q + j₁.1) % q, Nat.mod_lt _ (by omega)⟩ =
          pi ⟨(i.1 - q + j₂.1) % q, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by omega)
      have hpi := congrArg Fin.val (hpi_inj hpi_eq)
      exact Fin.ext (mod_add_left_cancel_bc (by omega : i.1 - q < q) hj₁ hj₂ hpi)
    · simp only [hi, hj₁, hj₂, ↓reduceIte] at hv
      have := Nat.mod_lt (i.1 - q + (j₂.1 - q)) (by omega : 0 < q); omega
    · simp only [hi, hj₁, hj₂, ↓reduceIte] at hv
      have := Nat.mod_lt (i.1 - q + (j₁.1 - q)) (by omega : 0 < q); omega
    · simp only [hi, hj₁, hj₂, ↓reduceIte] at hv
      have := Nat.mod_lt (i.1 - q + (j₁.1 - q)) (by omega : 0 < q)
      have := Nat.mod_lt (i.1 - q + (j₂.1 - q)) (by omega : 0 < q)
      have := mod_add_left_cancel_bc (by omega : i.1 - q < q) (by omega : j₁.1 - q < q)
        (by omega : j₂.1 - q < q) (by omega)
      exact Fin.ext (by omega)
  have hidx_col : ∀ j : Fin k, Function.Injective (fun i ↦ idx i j) := fun j i₁ i₂ h ↦ by
    have hv := congrArg Fin.val h; dsimp only [idx] at hv
    have := i₁.2; have := i₂.2; have := j.2
    by_cases hj : j.1 < q <;> by_cases hi₁ : i₁.1 < q <;> by_cases hi₂ : i₂.1 < q
    · simp only [hj, hi₁, hi₂, ↓reduceIte] at hv
      exact Fin.ext (mod_add_right_cancel_bc hi₁ hi₂ hj hv)
    · simp only [hj, hi₁, hi₂, ↓reduceIte] at hv
      have := Nat.mod_lt (i₁.1 + j.1) (by omega : 0 < q); omega
    · simp only [hj, hi₁, hi₂, ↓reduceIte] at hv
      have := Nat.mod_lt (i₂.1 + j.1) (by omega : 0 < q); omega
    · simp only [hj, hi₁, hi₂, ↓reduceIte] at hv
      have hpi_eq : pi ⟨(i₁.1 - q + j.1) % q, Nat.mod_lt _ (by omega)⟩ =
          pi ⟨(i₂.1 - q + j.1) % q, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by omega)
      have hpi := congrArg Fin.val (hpi_inj hpi_eq)
      have := mod_add_right_cancel_bc (by omega : i₁.1 - q < q) (by omega : i₂.1 - q < q) hj hpi
      exact Fin.ext (by omega)
    · simp only [hj, hi₁, hi₂, ↓reduceIte] at hv
      exact Fin.ext (mod_add_right_cancel_bc hi₁ hi₂ (by omega : j.1 - q < q) (by omega))
    · simp only [hj, hi₁, hi₂, ↓reduceIte] at hv
      have := Nat.mod_lt (i₂.1 - q + (j.1 - q)) (by omega : 0 < q); omega
    · simp only [hj, hi₁, hi₂, ↓reduceIte] at hv
      have := Nat.mod_lt (i₁.1 - q + (j.1 - q)) (by omega : 0 < q); omega
    · simp only [hj, hi₁, hi₂, ↓reduceIte] at hv
      have := Nat.mod_lt (i₁.1 - q + (j.1 - q)) (by omega : 0 < q)
      have := Nat.mod_lt (i₂.1 - q + (j.1 - q)) (by omega : 0 < q)
      have := mod_add_right_cancel_bc (by omega : i₁.1 - q < q) (by omega : i₂.1 - q < q)
        (by omega : j.1 - q < q) (by omega)
      exact Fin.ext (by omega)
  refine blockLayout_perturb_not_completable (q := q) (q' := q)
    hl hr hr0 (by omega) (by omega) (by omega) (by omega) hlq idx hidx_row hidx_col
    ⟨0, by omega⟩ ⟨q, by omega⟩ ⟨q + 2, by omega⟩
    ⟨0, by omega⟩ ⟨q, by omega⟩ ⟨q - 1, by omega⟩ ⟨q + 1, by omega⟩
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (Fin.ne_of_val_ne (by dsimp; omega))
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    (Fin.ne_of_val_ne (by dsimp; omega)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · apply Fin.ext; dsimp only [idx]
    simp only [show (0 : ℕ) < q by omega, ↓reduceIte, zero_add, Nat.zero_mod]
  · apply Fin.ext; dsimp only [idx]
    simp only [show (0 : ℕ) < q by omega, show ¬ q < q by omega, ↓reduceIte, Nat.sub_self,
      add_zero, Nat.zero_mod]
  · apply Fin.ext; dsimp only [idx]
    simp only [show (1 : ℕ) < q by omega, show q - 1 < q by omega, ↓reduceIte, Fin.val_mk]
    rw [show 1 + (q - 1) = q by omega, Nat.mod_self]
  · apply Fin.ext; dsimp only [idx]
    simp only [show (1 : ℕ) < q by omega, show ¬ q + 1 < q by omega, ↓reduceIte, Fin.val_mk]
    rw [show 1 + (q + 1 - q) = 2 by omega, Nat.mod_eq_of_lt (by omega : 2 < q)]
  · intro i hi h; have hv := congrArg Fin.val h; dsimp only [idx] at hv
    by_cases hiq : i.1 < q
    · simp only [hiq, show ¬ q < q by omega, ↓reduceIte] at hv; omega
    · simp only [hiq, show ¬ q < q by omega, ↓reduceIte] at hv
      rw [Nat.sub_self, add_zero, Nat.mod_eq_of_lt (by omega : i.1 - q < q)] at hv; omega
  · intro i hi h; have hv := congrArg Fin.val h; dsimp only [idx] at hv
    by_cases hiq : i.1 < q
    · simp only [hiq, show ¬ q + 1 < q by omega, ↓reduceIte] at hv; omega
    · simp only [hiq, show ¬ q + 1 < q by omega, ↓reduceIte] at hv
      rw [show q + 1 - q = 1 by omega, Nat.mod_eq_of_lt (by omega : i.1 - q + 1 < q)] at hv; omega
  · intro i h; have hv := congrArg Fin.val h; dsimp only [idx] at hv; have := i.2
    by_cases hiq : i.1 < q
    · simp only [hiq, show 0 < q by omega, ↓reduceIte] at hv
      have := Nat.mod_lt (i.1 + 0) (by omega : 0 < q); omega
    · simp only [hiq, show 0 < q by omega, ↓reduceIte] at hv
      have hp0 : (pi ⟨q - 1, by omega⟩).1 = 0 := by
        simp [pi, show q - 1 ≠ 0 by omega]
      have hpi0 : pi ⟨(i.1 - q + 0) % q, Nat.mod_lt _ (by omega)⟩ = pi ⟨q - 1, by omega⟩ :=
        Fin.ext (by rw [hp0]; omega)
      have hval : (i.1 - q + 0) % q = q - 1 := congrArg Fin.val (hpi_inj hpi0)
      rw [add_zero, Nat.mod_eq_of_lt (by omega : i.1 - q < q)] at hval; omega
  · intro i h; have hv := congrArg Fin.val h; dsimp only [idx] at hv; have := i.2
    by_cases hiq : i.1 < q
    · simp only [hiq, show q - 1 < q by omega, ↓reduceIte] at hv
      have := Nat.mod_lt (i.1 + (q - 1)) (by omega : 0 < q); omega
    · simp only [hiq, show q - 1 < q by omega, ↓reduceIte] at hv
      have hp2 : (pi ⟨q - 2, by omega⟩).1 = 2 := by
        simp [pi, show q - 2 ≠ 0 by omega, show q - 2 ≠ q - 1 by omega]
      have hpi2 : pi ⟨(i.1 - q + (q - 1)) % q, Nat.mod_lt _ (by omega)⟩ = pi ⟨q - 2, by omega⟩ :=
        Fin.ext (by rw [hp2]; omega)
      have hval : (i.1 - q + (q - 1)) % q = q - 2 := congrArg Fin.val (hpi_inj hpi2)
      by_cases hiq' : i.1 = q
      · rw [hiq', Nat.sub_self, zero_add, Nat.mod_eq_of_lt (by omega : q - 1 < q)] at hval; omega
      · have hmod : (i.1 - q + (q - 1)) % q = i.1 - q - 1 := by
          rw [show i.1 - q + (q - 1) = (i.1 - q - 1) + q by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hval; omega
  · intro i hi0 h; have hv := congrArg Fin.val h; dsimp only [idx] at hv
    by_cases hiq : i.1 < q
    · simp only [hiq, show ¬ q < q by omega, ↓reduceIte] at hv
      rw [Nat.sub_self, add_zero, Nat.mod_eq_of_lt hiq] at hv; omega
    · simp only [hiq, show ¬ q < q by omega, ↓reduceIte] at hv; omega
  · intro i hi1 h; have hv := congrArg Fin.val h; dsimp only [idx] at hv
    by_cases hiq : i.1 < q
    · simp only [hiq, show ¬ q + 1 < q by omega, ↓reduceIte] at hv
      rw [show q + 1 - q = 1 by omega] at hv
      have h2 : (i.1 + 1) % q = 2 := by omega
      by_cases hiq1 : i.1 + 1 < q
      · rw [Nat.mod_eq_of_lt hiq1] at h2; omega
      · have hiq_eq : i.1 + 1 = q := by omega
        rw [hiq_eq, Nat.mod_self] at h2; omega
    · simp only [hiq, show ¬ q + 1 < q by omega, ↓reduceIte] at hv; omega
  · intro j (hj : j.1 < q) b hb
    let i := (b.1 + q - j.1) % q
    have hiq : i < q := Nat.mod_lt _ (by omega)
    refine ⟨⟨i, by omega⟩, hiq, ?_⟩
    apply Fin.ext; dsimp only [idx]
    simp only [hiq, hj, ↓reduceIte]
    have h1 : (i + j.1) % q = ((b.1 + q - j.1) + j.1) % q := by simp [i, Nat.mod_add_mod]
    rw [h1, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  · intro j (hj : j.1 < q); dsimp only [idx]
    simp only [show ¬ l < q by omega, hj, ↓reduceIte]
    have := (pi ⟨(l - q + j.1) % q, Nat.mod_lt _ (by omega)⟩).2; omega

private lemma exists_partial_case_c_odd {k l r : ℕ} (hodd : Odd k)
    (hl : l < k) (hlne : l ≠ k - 1) (hr : r < k) (hr0 : r ≠ 0) (h2l : k ≤ 2 * l) :
    ∃ R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))),
      IsPartialSudokuRectangle (l * k + r) k R ∧ ¬ IsSudokuCompletable R := by
  obtain ⟨q, hkq⟩ := hodd
  have hq_eq : k = 2 * q + 1 := by omega
  have hlq : q + 1 ≤ l := by omega
  have hl_le : l ≤ 2 * q - 1 := by omega
  have hq2 : 2 ≤ q := by omega
  let idx : Fin (l + 1) → Fin k → Fin k := fun i j ↦
    if hi : i.1 < q + 1 then
      if hj : j.1 < q then ⟨(i.1 + j.1) % (q + 1), by
        have := Nat.mod_lt (i.1 + j.1) (by omega : 0 < q + 1); omega⟩
      else
        if (i.1 + (j.1 - q)) % (q + 1) = 0 then ⟨(i.1 + q) % (q + 1), by
          have := Nat.mod_lt (i.1 + q) (by omega : 0 < q + 1); omega⟩
        else ⟨q + (i.1 + (j.1 - q)) % (q + 1), by
          have := Nat.mod_lt (i.1 + (j.1 - q)) (by omega : 0 < q + 1); omega⟩
    else
      if hj : j.1 < q then ⟨q + 1 + (q - 1 - ((i.1 - (q + 1) + j.1) % q)), by
        have := Nat.mod_lt (i.1 - (q + 1) + j.1) (by omega : 0 < q); omega⟩
      else ⟨q - ((i.1 - q + (j.1 - q)) % (q + 1)), by
        have := Nat.mod_lt (i.1 - q + (j.1 - q)) (by omega : 0 < q + 1); omega⟩
  have hmod_zero_eq : ∀ {a b : ℕ}, a < q + 1 → b < q + 1 → (a + b) % (q + 1) = 0 →
      (a + q) % (q + 1) = q - b := fun {a b} ha hb hab ↦ by
    by_cases hb0 : b = 0
    · subst hb0; have ha0 : a = 0 := by rw [add_zero, Nat.mod_eq_of_lt ha] at hab; exact hab
      subst ha0; simp [Nat.mod_eq_of_lt (by omega : q < q + 1)]
    · have : a + b = q + 1 := by
        have hlt : a + b < 2 * (q + 1) := by omega
        by_contra hne
        by_cases h1 : a + b < q + 1
        · rw [Nat.mod_eq_of_lt h1] at hab; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hab; omega
      have ha_eq : a = q + 1 - b := by omega
      rw [ha_eq, show q + 1 - b + q = (q - b) + (q + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  have hidx_row : ∀ i : Fin (l + 1), Function.Injective (idx i) := fun i j₁ j₂ h ↦ by
    have hv := congrArg Fin.val h; dsimp only [idx] at hv
    have := j₁.2; have := j₂.2; have := i.2
    by_cases hi : i.1 < q + 1
    · by_cases hj₁ : j₁.1 < q <;> by_cases hj₂ : j₂.1 < q
      · simp only [hi, hj₁, hj₂, ↓reduceDIte] at hv
        exact Fin.ext (mod_add_left_cancel_bc hi (by omega : j₁.1 < q + 1)
          (by omega : j₂.1 < q + 1) hv)
      · simp only [hi, hj₁, hj₂, ↓reduceDIte] at hv
        by_cases h02 : (i.1 + (j₂.1 - q)) % (q + 1) = 0
        · simp only [h02, ↓reduceIte] at hv
          have := hmod_zero_eq hi (by omega : j₂.1 - q < q + 1) h02
          have := mod_add_left_cancel_bc hi (by omega : j₁.1 < q + 1) (by omega : q < q + 1) hv
          omega
        · simp only [h02, ↓reduceIte] at hv
          have := Nat.mod_lt (i.1 + j₁.1) (by omega : 0 < q + 1); omega
      · simp only [hi, hj₁, hj₂, ↓reduceDIte] at hv
        by_cases h01 : (i.1 + (j₁.1 - q)) % (q + 1) = 0
        · simp only [h01, ↓reduceIte] at hv
          have := hmod_zero_eq hi (by omega : j₁.1 - q < q + 1) h01
          have := mod_add_left_cancel_bc hi (by omega : q < q + 1) (by omega : j₂.1 < q + 1) hv
          omega
        · simp only [h01, ↓reduceIte] at hv
          have := Nat.mod_lt (i.1 + j₂.1) (by omega : 0 < q + 1); omega
      · simp only [hi, hj₁, hj₂, ↓reduceDIte] at hv
        by_cases h01 : (i.1 + (j₁.1 - q)) % (q + 1) = 0 <;>
            by_cases h02 : (i.1 + (j₂.1 - q)) % (q + 1) = 0
        · simp only [h01, h02, ↓reduceIte] at hv
          have := hmod_zero_eq hi (by omega : j₁.1 - q < q + 1) h01
          have := hmod_zero_eq hi (by omega : j₂.1 - q < q + 1) h02
          exact Fin.ext (by omega)
        · simp only [h01, h02, ↓reduceIte] at hv
          have := Nat.mod_lt (i.1 + q) (by omega : 0 < q + 1); omega
        · simp only [h01, h02, ↓reduceIte] at hv
          have := Nat.mod_lt (i.1 + q) (by omega : 0 < q + 1); omega
        · simp only [h01, h02, ↓reduceIte] at hv
          have := mod_add_left_cancel_bc hi (by omega : j₁.1 - q < q + 1)
            (by omega : j₂.1 - q < q + 1) (by omega)
          exact Fin.ext (by omega)
    · by_cases hj₁ : j₁.1 < q <;> by_cases hj₂ : j₂.1 < q
      · simp only [hi, hj₁, hj₂, ↓reduceDIte] at hv
        have := Nat.mod_lt (i.1 - (q + 1) + j₁.1) (by omega : 0 < q)
        have := Nat.mod_lt (i.1 - (q + 1) + j₂.1) (by omega : 0 < q)
        exact Fin.ext (mod_add_left_cancel_bc (by omega : i.1 - (q + 1) < q) hj₁ hj₂ (by omega))
      · simp only [hi, hj₁, hj₂, ↓reduceDIte] at hv
        have := Nat.mod_lt (i.1 - (q + 1) + j₁.1) (by omega : 0 < q); omega
      · simp only [hi, hj₁, hj₂, ↓reduceDIte] at hv
        have := Nat.mod_lt (i.1 - (q + 1) + j₂.1) (by omega : 0 < q); omega
      · simp only [hi, hj₁, hj₂, ↓reduceDIte] at hv
        have := Nat.mod_lt (i.1 - q + (j₁.1 - q)) (by omega : 0 < q + 1)
        have := Nat.mod_lt (i.1 - q + (j₂.1 - q)) (by omega : 0 < q + 1)
        have := mod_add_left_cancel_bc (by omega : i.1 - q < q + 1) (by omega : j₁.1 - q < q + 1)
          (by omega : j₂.1 - q < q + 1) (by omega)
        exact Fin.ext (by omega)
  have hidx_col : ∀ j : Fin k, Function.Injective (fun i ↦ idx i j) := fun j i₁ i₂ h ↦ by
    have hv := congrArg Fin.val h; dsimp only [idx] at hv
    have := i₁.2; have := i₂.2; have := j.2
    by_cases hj : j.1 < q
    · by_cases hi₁ : i₁.1 < q + 1 <;> by_cases hi₂ : i₂.1 < q + 1
      · simp only [hi₁, hi₂, hj, ↓reduceDIte] at hv
        exact Fin.ext (mod_add_right_cancel_bc hi₁ hi₂ (by omega : j.1 < q + 1) hv)
      · simp only [hi₁, hi₂, hj, ↓reduceDIte] at hv
        have := Nat.mod_lt (i₁.1 + j.1) (by omega : 0 < q + 1); omega
      · simp only [hi₁, hi₂, hj, ↓reduceDIte] at hv
        have := Nat.mod_lt (i₂.1 + j.1) (by omega : 0 < q + 1); omega
      · simp only [hi₁, hi₂, hj, ↓reduceDIte] at hv
        have hmod := mod_add_right_cancel_bc (by omega : i₁.1 - (q + 1) < q)
          (by omega : i₂.1 - (q + 1) < q) hj (by
            have := Nat.mod_lt (i₁.1 - (q + 1) + j.1) (by omega : 0 < q)
            have := Nat.mod_lt (i₂.1 - (q + 1) + j.1) (by omega : 0 < q)
            omega)
        exact Fin.ext (by omega)
    · by_cases hi₁ : i₁.1 < q + 1 <;> by_cases hi₂ : i₂.1 < q + 1
      · simp only [hi₁, hi₂, hj, ↓reduceDIte] at hv
        by_cases h01 : (i₁.1 + (j.1 - q)) % (q + 1) = 0 <;>
            by_cases h02 : (i₂.1 + (j.1 - q)) % (q + 1) = 0
        · simp only [h01, h02, ↓reduceIte] at hv
          exact Fin.ext (mod_add_right_cancel_bc hi₁ hi₂ (by omega : j.1 - q < q + 1)
            (h01.trans h02.symm))
        · simp only [h01, h02, ↓reduceIte] at hv
          have := Nat.mod_lt (i₁.1 + q) (by omega : 0 < q + 1); omega
        · simp only [h01, h02, ↓reduceIte] at hv
          have := Nat.mod_lt (i₂.1 + q) (by omega : 0 < q + 1); omega
        · simp only [h01, h02, ↓reduceIte] at hv
          exact Fin.ext (mod_add_right_cancel_bc hi₁ hi₂ (by omega : j.1 - q < q + 1) (by omega))
      · simp only [hi₁, hi₂, hj, ↓reduceDIte] at hv
        by_cases h01 : (i₁.1 + (j.1 - q)) % (q + 1) = 0
        · simp only [h01, ↓reduceIte] at hv
          rw [hmod_zero_eq hi₁ (by omega : j.1 - q < q + 1) h01] at hv
          have hmod := mod_add_right_cancel_bc (by omega : i₂.1 - q < q + 1) (by omega : 0 < q + 1)
            (by omega : j.1 - q < q + 1) (by
              have := Nat.mod_lt (i₂.1 - q + (j.1 - q)) (by omega : 0 < q + 1)
              have hlt0 : (0 + (j.1 - q)) % (q + 1) = j.1 - q := by
                rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
              omega)
          omega
        · simp only [h01, ↓reduceIte] at hv
          have := Nat.mod_lt (i₁.1 + (j.1 - q)) (by omega : 0 < q + 1); omega
      · simp only [hi₁, hi₂, hj, ↓reduceDIte] at hv
        by_cases h02 : (i₂.1 + (j.1 - q)) % (q + 1) = 0
        · simp only [h02, ↓reduceIte] at hv
          rw [hmod_zero_eq hi₂ (by omega : j.1 - q < q + 1) h02] at hv
          have hmod := mod_add_right_cancel_bc (by omega : i₁.1 - q < q + 1) (by omega : 0 < q + 1)
            (by omega : j.1 - q < q + 1) (by
              have := Nat.mod_lt (i₁.1 - q + (j.1 - q)) (by omega : 0 < q + 1)
              have hlt0 : (0 + (j.1 - q)) % (q + 1) = j.1 - q := by
                rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
              omega)
          omega
        · simp only [h02, ↓reduceIte] at hv
          have := Nat.mod_lt (i₂.1 + (j.1 - q)) (by omega : 0 < q + 1); omega
      · simp only [hi₁, hi₂, hj, ↓reduceDIte] at hv
        have := Nat.mod_lt (i₁.1 - q + (j.1 - q)) (by omega : 0 < q + 1)
        have := Nat.mod_lt (i₂.1 - q + (j.1 - q)) (by omega : 0 < q + 1)
        have hmod := mod_add_right_cancel_bc (by omega : i₁.1 - q < q + 1)
          (by omega : i₂.1 - q < q + 1) (by omega : j.1 - q < q + 1) (by omega)
        exact Fin.ext (by omega)
  refine blockLayout_perturb_not_completable hl hr hr0 (by omega) hq2 (by omega)
    (by omega) hlq idx hidx_row hidx_col
    ⟨1, by omega⟩ ⟨2 * q, by omega⟩ ⟨q + 1, by omega⟩
    ⟨1, by omega⟩ ⟨2 * q, by omega⟩ ⟨0, by omega⟩ ⟨q, by omega⟩
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (Fin.ne_of_val_ne (by dsimp; omega))
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    (Fin.ne_of_val_ne (by dsimp; omega))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · apply Fin.ext; dsimp only [idx]
    simp only [Nat.zero_lt_succ, show 1 < q by omega, ↓reduceDIte, zero_add,
      Nat.mod_eq_of_lt (by omega : 1 < q + 1)]
  · apply Fin.ext; dsimp only [idx]
    simp only [Nat.zero_lt_succ, show ¬ 2 * q < q by omega, ↓reduceDIte, Fin.val_mk, zero_add,
      show 2 * q - q = q by omega, Nat.mod_eq_of_lt (by omega : q < q + 1),
      show q ≠ 0 by omega, ↓reduceIte]; omega
  · apply Fin.ext; dsimp only [idx]
    simp only [show (1 : ℕ) < q + 1 by omega, show 0 < q by omega,
      ↓reduceDIte, Fin.val_mk, add_zero, Nat.mod_eq_of_lt (by omega : 1 < q + 1)]
  · apply Fin.ext; dsimp only [idx]
    simp only [show (1 : ℕ) < q + 1 by omega, show ¬ q < q by omega, ↓reduceDIte, Fin.val_mk,
      Nat.sub_self, add_zero, Nat.mod_eq_of_lt (by omega : 1 < q + 1),
      show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
  · intro i hi h; have hv := congrArg Fin.val h; dsimp only [idx] at hv
    by_cases hiq : i.1 < q + 1
    · simp only [hiq, show ¬ 2 * q < q by omega, ↓reduceDIte] at hv
      by_cases h0 : (i.1 + (2 * q - q)) % (q + 1) = 0
      · simp only [h0, ↓reduceIte] at hv
        have := hmod_zero_eq hiq (by omega : 2 * q - q < q + 1) h0; omega
      · simp only [h0, ↓reduceIte] at hv
        have := Nat.mod_lt (i.1 + (2 * q - q)) (by omega : 0 < q + 1); omega
    · simp only [hiq, show ¬ 2 * q < q by omega, ↓reduceDIte] at hv
      have hmod : (i.1 - q + (2 * q - q)) % (q + 1) = i.1 - q - 1 := by
        rw [show i.1 - q + (2 * q - q) = (i.1 - q - 1) + (q + 1) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hv; omega
  · intro i hi h; have hv := congrArg Fin.val h; dsimp only [idx] at hv
    by_cases hiq : i.1 < q + 1
    · simp only [hiq, show ¬ q < q by omega, ↓reduceDIte] at hv
      by_cases h0 : (i.1 + (q - q)) % (q + 1) = 0
      · simp only [h0, ↓reduceIte] at hv
        have := hmod_zero_eq hiq (by omega : q - q < q + 1) h0; omega
      · simp only [h0, ↓reduceIte] at hv
        have := Nat.mod_lt (i.1 + (q - q)) (by omega : 0 < q + 1); omega
    · simp only [hiq, show ¬ q < q by omega, ↓reduceDIte] at hv
      simp only [Nat.sub_self, add_zero, Nat.mod_eq_of_lt (by omega : i.1 - q < q + 1)] at hv
      omega
  · intro i h; have hv := congrArg Fin.val h; dsimp only [idx] at hv; have := i.2
    by_cases hiq : i.1 < q + 1
    · simp only [hiq, show 1 < q by omega, ↓reduceDIte, Fin.val_mk] at hv
      by_cases hiq' : i.1 = q
      · rw [hiq', Nat.mod_self] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < q + 1)] at hv; omega
    · simp only [hiq, show 1 < q by omega, ↓reduceDIte, Fin.val_mk] at hv
      rw [Nat.mod_eq_of_lt (by omega : i.1 - (q + 1) + 1 < q)] at hv; omega
  · intro i h; have hv := congrArg Fin.val h; dsimp only [idx] at hv; have := i.2
    by_cases hiq : i.1 < q + 1
    · simp only [hiq, show 0 < q by omega, ↓reduceDIte, Fin.val_mk] at hv
      rw [add_zero, Nat.mod_eq_of_lt hiq] at hv; omega
    · simp only [hiq, show 0 < q by omega, ↓reduceDIte, Fin.val_mk] at hv
      rw [add_zero, Nat.mod_eq_of_lt (by omega : i.1 - (q + 1) < q)] at hv; omega
  · intro i hi0 h; have hv := congrArg Fin.val h; dsimp only [idx] at hv; have := i.2
    by_cases hiq : i.1 < q + 1
    · simp only [hiq, show ¬ 2 * q < q by omega, ↓reduceDIte] at hv
      by_cases h0 : (i.1 + (2 * q - q)) % (q + 1) = 0
      · simp only [h0, ↓reduceIte] at hv
        have := Nat.mod_lt (i.1 + q) (by omega : 0 < q + 1); omega
      · simp only [h0, ↓reduceIte] at hv
        have hlt0 : (0 + q) % (q + 1) = q := by
          rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
        have hmod := mod_add_right_cancel_bc hiq (by omega : 0 < q + 1) (by omega : q < q + 1)
          (by rw [hlt0, show 2 * q - q = q by omega] at *; omega)
        omega
    · simp only [hiq, show ¬ 2 * q < q by omega, ↓reduceDIte] at hv
      have hmod : (i.1 - q + (2 * q - q)) % (q + 1) = i.1 - q - 1 := by
        rw [show i.1 - q + (2 * q - q) = (i.1 - q - 1) + (q + 1) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hv; omega
  · intro i hi1 h; have hv := congrArg Fin.val h; dsimp only [idx] at hv
    by_cases hiq : i.1 < q + 1
    · simp only [hiq, show ¬ q < q by omega, ↓reduceDIte] at hv
      by_cases h0 : (i.1 + (q - q)) % (q + 1) = 0
      · simp only [h0, ↓reduceIte] at hv
        have := Nat.mod_lt (i.1 + q) (by omega : 0 < q + 1); omega
      · simp only [h0, ↓reduceIte] at hv
        rw [Nat.sub_self, add_zero, Nat.mod_eq_of_lt hiq] at hv; omega
    · simp only [hiq, show ¬ q < q by omega, ↓reduceDIte] at hv
      have := Nat.mod_lt (i.1 - q + (q - q)) (by omega : 0 < q + 1); omega
  · intro j (hj : j.1 < q) b hb
    let i := (b.1 + (q + 1) - j.1) % (q + 1)
    have hiq : i < q + 1 := Nat.mod_lt _ (by omega : 0 < q + 1)
    refine ⟨⟨i, by omega⟩, hiq, ?_⟩
    apply Fin.ext; dsimp only [idx]
    simp only [hiq, hj, ↓reduceDIte]
    have h1 : (i + j.1) % (q + 1) = ((b.1 + (q + 1) - j.1) + j.1) % (q + 1) := by
      simp [i, Nat.mod_add_mod]
    rw [h1, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  · intro j (hj : j.1 < q); dsimp only [idx]
    simp only [show ¬ l < q + 1 by omega, hj, ↓reduceDIte]
    have := Nat.mod_lt (l - (q + 1) + j.1) (by omega : 0 < q); omega

/-- Whenever `l < k`, `r < k`, `l ≠ k - 1`, `r ≠ 0`, and `(k - r) * (k - l) < l * k`, there
exists an uncompletable `(l * k + r) × k²` Sudoku rectangle. -/
theorem exists_isSudokuRectangle_not_isSudokuCompletable {k l r : ℕ}
    (hl : l < k) (hr : r < k) (hlne : l ≠ k - 1) (hr0 : r ≠ 0)
    (hcond : (k - r) * (k - l) < l * k) :
    ∃ R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))),
      IsSudokuRectangle (l * k + r) R ∧ ¬ IsSudokuCompletable R := by
  have hm_lt : l * k + r < k ^ 2 := by
    have h1 : l * k + r < (l + 1) * k := by rw [Nat.add_one_mul]; exact Nat.add_lt_add_left hr _
    exact lt_of_lt_of_le h1 (by rw [sq]; exact Nat.mul_le_mul_right k hl)
  have hcol : ∃ R₀ : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))),
      IsPartialSudokuRectangle (l * k + r) k R₀ ∧ ¬ IsSudokuCompletable R₀ := by
    by_cases h2l : 2 * l < k
    · exact exists_partial_case_a hl hr hcond h2l
    · have hk4 : 4 ≤ k := by
        by_contra! hlt
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> omega
      rcases Nat.even_or_odd k with heven | hodd
      · by_cases hk : k = 4
        · subst hk; have hl2 : l = 2 := by omega
          subst hl2; exact exists_partial_case_b_four hr hr0
        · have hk6 : 6 ≤ k := by
            obtain ⟨q, hq⟩ := heven; omega
          exact exists_partial_case_b_even hk6 heven hl hlne hr hr0 (by omega)
      · exact exists_partial_case_c_odd hodd hl hlne hr hr0 (by omega)
  obtain ⟨R₀, hR₀, hnot⟩ := hcol
  obtain ⟨R, hR, hRef⟩ := exists_isPartialSudokuRectangle_fullCols hR₀ hm_lt.le
  exact ⟨R, isSudokuRectangle_iff.mpr ⟨hm_lt, hR⟩,
    not_isSudokuCompletable_of_partialRefines hRef hnot⟩

end NecessityConstructions

end Papers.arxiv_1704_08136
