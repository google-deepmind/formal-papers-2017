module

public import Papers.arxiv_1704_08136.ColumnExtension

/-!
# Perturbation Infrastructure and Small-Row Necessity Construction

Perturbation lemmas (row truncation, two-column swap, single-cell overwrite), the block-counting
obstruction criterion, and the small-row (`2 * l < k`) uncompletable `(l * k + r, k, k²)`-Sudoku
rectangle construction from Section 3 of Mohammad Mahdian and Ebadollah S. Mahmoodian, *Sudoku
Rectangle Completion* (`arXiv:1704.08136v1`).

## Main declarations

- `Papers.arxiv_1704_08136.isPartialSudokuRectangle_truncate`,
  `Papers.arxiv_1704_08136.isPartialSudokuRectangle_swap`,
  `Papers.arxiv_1704_08136.isPartialSudokuRectangle_overwrite`: partial-Sudoku-preserving
  perturbation operations.
- `Papers.arxiv_1704_08136.not_isSudokuCompletable_of_obstruction`: block/column symbol-counting
  obstruction for `(l * k + r, k, k²)`-Sudoku rectangles.
- `Papers.arxiv_1704_08136.exists_partial_case_a`: uncompletable `(l * k + r, k, k²)`-Sudoku
  rectangle whenever `l < k`, `r < k`, `2 * l < k`, and `(k - r) * (k - l) < l * k`.

## Source correspondence

Corresponds to Section 3 (Case (a) of Theorem 3) of `main.tex` (`arXiv:1704.08136v1`).
-/

@[expose] public section

namespace Papers.arxiv_1704_08136

open Matrix

section PerturbationAndCaseA

private lemma mod_add_left_cancel_a {n a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n)
    (h : (a + b) % n = (a + c) % n) : b = c := by
  have hmod : ∀ x < n, (a + x) % n = if a + x < n then a + x else a + x - n := fun x hx ↦ by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hmod b hb, hmod c hc] at h; split_ifs at h <;> omega

private lemma mod_add_right_cancel_a {n a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n)
    (h : (a + c) % n = (b + c) % n) : a = b := by
  rw [Nat.add_comm a c, Nat.add_comm b c] at h; exact mod_add_left_cancel_a hc ha hb h

private lemma div_mod_pair_eq {a₁ a₂ b₁ b₂ m : ℕ} (hm : 0 < m) (hb₁ : b₁ < m) (hb₂ : b₂ < m)
    (heq : a₁ * m + b₁ = a₂ * m + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hmod : (a₁ * m + b₁) % m = (a₂ * m + b₂) % m := congrArg (· % m) heq
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt hb₁, Nat.mod_eq_of_lt hb₂] at hmod
  exact ⟨Nat.eq_of_mul_eq_mul_right hm (by omega), hmod⟩

/-- Row-truncating a `(p, q, k²)`-Sudoku rectangle to its first `m ≤ p` rows yields an
`(m, q, k²)`-Sudoku rectangle. -/
lemma isPartialSudokuRectangle_truncate {k m p q : ℕ} (hmp : m ≤ p)
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle p q R) :
    IsPartialSudokuRectangle m q (Matrix.of fun r c ↦ if r.val < m then R r c else none) := by
  let P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) :=
    Matrix.of fun r c ↦ if r.val < m then R r c else none
  change IsPartialSudokuRectangle m q P
  have hlt : ∀ {r c : Fin (k ^ 2)}, r.val < m → P r c = R r c := fun hr ↦ by simp [P, hr]
  refine isPartialSudokuRectangle_iff.mpr ⟨hmp.trans hR.1, hR.2.1,
    isPartialSudokuSquare_of_parts ?_ ?_ ?_, fun r c ↦ ?_⟩
  · intro r c₁ c₂ s h₁ h₂
    by_cases hr : r.val < m
    · rw [hlt hr] at h₁ h₂; exact hR.isPartialSudokuSquare.row_inj h₁ h₂
    · simp [P, hr] at h₁
  · intro c r₁ r₂ s h₁ h₂
    by_cases hr₁ : r₁.val < m <;> by_cases hr₂ : r₂.val < m
    · rw [hlt hr₁] at h₁; rw [hlt hr₂] at h₂; exact hR.isPartialSudokuSquare.col_inj h₁ h₂
    · simp [P, hr₂] at h₂
    · simp [P, hr₁] at h₁
    · simp [P, hr₁] at h₁
  · intro b₁ b₂ p₁ p₂ s h₁ h₂
    by_cases hr₁ : (sudokuBlockEquiv k (b₁, p₁.1)).val < m <;>
        by_cases hr₂ : (sudokuBlockEquiv k (b₁, p₂.1)).val < m
    · rw [hlt hr₁] at h₁; rw [hlt hr₂] at h₂; exact hR.isPartialSudokuSquare.2 b₁ b₂ p₁ p₂ s h₁ h₂
    · simp only [P, Matrix.of_apply, hr₂, ↓reduceIte] at h₂; exact nomatch h₂
    · simp only [P, Matrix.of_apply, hr₁, ↓reduceIte] at h₁; exact nomatch h₁
    · simp only [P, Matrix.of_apply, hr₁, ↓reduceIte] at h₁; exact nomatch h₁
  · by_cases hr : r.val < m
    · rw [hlt hr, hR.isSome_iff]
      exact ⟨fun ⟨_, hc⟩ ↦ ⟨hr, hc⟩, fun ⟨_, hc⟩ ↦ ⟨lt_of_lt_of_le hr hmp, hc⟩⟩
    · simp [P, hr]

/-- Swapping two filled entries in the same row within the first `k` columns preserves
`IsPartialSudokuRectangle` when neither symbol already occurs in the target column. -/
lemma isPartialSudokuRectangle_swap {k m : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle m k R) {r₀ c₁ c₂ u v : Fin (k ^ 2)}
    (hr₀ : r₀.val < m) (hc₁ : c₁.val < k) (hc₂ : c₂.val < k)
    (hu : R r₀ c₁ = some u) (hv : R r₀ c₂ = some v)
    (hu_col : ∀ r, R r c₂ ≠ some u) (hv_col : ∀ r, R r c₁ ≠ some v) :
    IsPartialSudokuRectangle m k
      (Matrix.of fun r c ↦ if r = r₀ then R r₀ (Equiv.swap c₁ c₂ c) else R r c) := by
  let P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) :=
    Matrix.of fun r c ↦ if r = r₀ then R r₀ (Equiv.swap c₁ c₂ c) else R r c
  change IsPartialSudokuRectangle m k P
  have hswap_lt : ∀ c : Fin (k ^ 2), (Equiv.swap c₁ c₂ c).val < k ↔ c.val < k := fun c ↦ by
    by_cases h1 : c = c₁
    · subst h1; simp [hc₁, hc₂]
    · by_cases h2 : c = c₂
      · subst h2; simp [hc₁, hc₂]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hswap_bidx : ∀ c : Fin (k ^ 2),
      sudokuBlockIdx k (Equiv.swap c₁ c₂ c) = sudokuBlockIdx k c := fun c ↦ by
    by_cases h1 : c = c₁
    · subst h1; rw [Equiv.swap_apply_left]
      exact Fin.ext (by rw [sudokuBlockIdx_val, sudokuBlockIdx_val, Nat.div_eq_of_lt hc₁,
        Nat.div_eq_of_lt hc₂])
    · by_cases h2 : c = c₂
      · subst h2; rw [Equiv.swap_apply_right]
        exact Fin.ext (by rw [sudokuBlockIdx_val, sudokuBlockIdx_val, Nat.div_eq_of_lt hc₁,
          Nat.div_eq_of_lt hc₂])
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine isPartialSudokuRectangle_iff.mpr ⟨hR.1, hR.2.1,
    isPartialSudokuSquare_of_parts ?_ ?_ ?_, fun r c ↦ ?_⟩
  · intro r a₁ a₂ s h₁ h₂
    by_cases hr : r = r₀
    · subst hr; simp only [P, Matrix.of_apply, ↓reduceIte] at h₁ h₂
      exact (Equiv.swap c₁ c₂).injective (hR.isPartialSudokuSquare.row_inj h₁ h₂)
    · simp only [P, Matrix.of_apply, hr, ↓reduceIte] at h₁ h₂
      exact hR.isPartialSudokuSquare.row_inj h₁ h₂
  · intro c r₁ r₂ s h₁ h₂
    have hcross : ∀ r', r' ≠ r₀ → P r₀ c = some s → R r' c = some s → False :=
        fun r' hne h0 hr' ↦ by
      simp only [P, Matrix.of_apply, ↓reduceIte] at h0
      by_cases hc_eq₁ : c = c₁
      · subst hc_eq₁; rw [Equiv.swap_apply_left, hv] at h0
        exact absurd (hr'.trans (Option.some.inj h0 ▸ rfl)) (hv_col r')
      · by_cases hc_eq₂ : c = c₂
        · subst hc_eq₂; rw [Equiv.swap_apply_right, hu] at h0
          exact absurd (hr'.trans (Option.some.inj h0 ▸ rfl)) (hu_col r')
        · rw [Equiv.swap_apply_of_ne_of_ne hc_eq₁ hc_eq₂] at h0
          exact hne (hR.isPartialSudokuSquare.col_inj hr' h0)
    by_cases h1 : r₁ = r₀ <;> by_cases h2 : r₂ = r₀
    · exact h1.trans h2.symm
    · subst h1; simp only [P, Matrix.of_apply, h2, ↓reduceIte] at h₂
      exact absurd h₂ (fun h₂' ↦ hcross r₂ h2 h₁ h₂')
    · subst h2; simp only [P, Matrix.of_apply, h1, ↓reduceIte] at h₁
      exact absurd h₁ (fun h₁' ↦ hcross r₁ h1 h₂ h₁')
    · simp only [P, Matrix.of_apply, h1, h2, ↓reduceIte] at h₁ h₂
      exact hR.isPartialSudokuSquare.col_inj h₁ h₂
  · intro b₁ b₂ p₁ p₂ s h₁ h₂
    let colOf : Fin (k ^ 2) → Fin (k ^ 2) → Fin (k ^ 2) :=
      fun r c ↦ if r = r₀ then Equiv.swap c₁ c₂ c else c
    have hP_eq : ∀ r c, P r c = R r (colOf r c) := fun r c ↦ by
      by_cases hr : r = r₀ <;> simp [P, colOf, hr]
    have hcol_bidx : ∀ r c, sudokuBlockIdx k (colOf r c) = sudokuBlockIdx k c := fun r c ↦ by
      by_cases hr : r = r₀ <;> simp [colOf, hr, hswap_bidx]
    rw [hP_eq] at h₁ h₂
    have hbij := hR.isPartialSudokuSquare.block_inj
      (by simp only [sudokuBlockIdx_sudokuBlockEquiv])
      (by rw [hcol_bidx, hcol_bidx]; simp only [sudokuBlockIdx_sudokuBlockEquiv]) h₁ h₂
    have hr_eq := (sudokuBlockEquiv k).injective hbij.1
    have hcol_eq : colOf (sudokuBlockEquiv k (b₁, p₁.1)) (sudokuBlockEquiv k (b₂, p₁.2)) =
        colOf (sudokuBlockEquiv k (b₁, p₁.1)) (sudokuBlockEquiv k (b₂, p₂.2)) := by
      have hbij1 := hbij.1; have hbij2 := hbij.2; rw [← hbij1] at hbij2; exact hbij2
    have hcol_inj : Function.Injective (colOf (sudokuBlockEquiv k (b₁, p₁.1))) := by
      by_cases hr : sudokuBlockEquiv k (b₁, p₁.1) = r₀
      · simp only [colOf, hr, ↓reduceIte]; exact (Equiv.swap c₁ c₂).injective
      · simp only [colOf, hr, ↓reduceIte]; exact Function.injective_id
    have hc_eq := (sudokuBlockEquiv k).injective (hcol_inj hcol_eq)
    exact Prod.ext (Prod.mk.inj hr_eq).2 (Prod.mk.inj hc_eq).2
  · by_cases hr : r = r₀
    · subst hr; simp only [P, Matrix.of_apply, ↓reduceIte, hR.isSome_iff, hswap_lt, hr₀]
    · simp only [P, Matrix.of_apply, hr, ↓reduceIte, hR.isSome_iff]

/-- Overwriting a cell `(r₀, c₀)` (`r₀ < m`, `c₀ < k`) with a fresh symbol absent from row `r₀`,
column `c₀`, and block `(sudokuBlockIdx k r₀, 0)` preserves `IsPartialSudokuRectangle`. -/
lemma isPartialSudokuRectangle_overwrite {k m : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle m k R) {r₀ c₀ s₀ : Fin (k ^ 2)}
    (hr₀ : r₀.val < m) (hc₀ : c₀.val < k)
    (hrow : ∀ c, R r₀ c ≠ some s₀) (hcol : ∀ r, R r c₀ ≠ some s₀)
    (hblk : ∀ r c, sudokuBlockIdx k r = sudokuBlockIdx k r₀ → c.val < k → R r c ≠ some s₀) :
    IsPartialSudokuRectangle m k
      (Matrix.of fun r c ↦ if r = r₀ ∧ c = c₀ then some s₀ else R r c) := by
  let P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) :=
    Matrix.of fun r c ↦ if r = r₀ ∧ c = c₀ then some s₀ else R r c
  change IsPartialSudokuRectangle m k P
  refine isPartialSudokuRectangle_iff.mpr ⟨hR.1, hR.2.1,
    isPartialSudokuSquare_of_parts ?_ ?_ ?_, fun r c ↦ ?_⟩
  · intro r a₁ a₂ s h₁ h₂
    simp only [P, Matrix.of_apply] at h₁ h₂; split_ifs at h₁ h₂ with ha₁ ha₂ ha₂'
    · exact ha₁.2.trans ha₂.2.symm
    · rw [ha₁.1] at h₂; exact absurd (h₂.trans (Option.some.inj h₁ ▸ rfl)) (hrow a₂)
    · rw [ha₂'.1] at h₁; exact absurd (h₁.trans (Option.some.inj h₂ ▸ rfl)) (hrow a₁)
    · exact hR.isPartialSudokuSquare.row_inj h₁ h₂
  · intro c r₁ r₂ s h₁ h₂
    simp only [P, Matrix.of_apply] at h₁ h₂; split_ifs at h₁ h₂ with hr₁ hr₂ hr₂'
    · exact hr₁.1.trans hr₂.1.symm
    · rw [hr₁.2] at h₂; exact absurd (h₂.trans (Option.some.inj h₁ ▸ rfl)) (hcol r₂)
    · rw [hr₂'.2] at h₁; exact absurd (h₁.trans (Option.some.inj h₂ ▸ rfl)) (hcol r₁)
    · exact hR.isPartialSudokuSquare.col_inj h₁ h₂
  · intro b₁ b₂ p₁ p₂ s h₁ h₂
    simp only [P, Matrix.of_apply] at h₁ h₂; split_ifs at h₁ h₂ with hp₁ hp₂ hp₂'
    · exact Prod.ext
        (Prod.mk.inj ((sudokuBlockEquiv k).injective (hp₁.1.trans hp₂.1.symm))).2
        (Prod.mk.inj ((sudokuBlockEquiv k).injective (hp₁.2.trans hp₂.2.symm))).2
    · have hc₂ : (sudokuBlockEquiv k (b₂, p₂.2)).val < k :=
        ((hR.isSome_iff _ _).mp (by rw [h₂]; rfl)).2
      have hb₁ : sudokuBlockIdx k (sudokuBlockEquiv k (b₁, p₂.1)) = sudokuBlockIdx k r₀ := by
        rw [← hp₁.1, sudokuBlockIdx_sudokuBlockEquiv, sudokuBlockIdx_sudokuBlockEquiv]
      exact absurd (h₂.trans (Option.some.inj h₁ ▸ rfl)) (hblk _ _ hb₁ hc₂)
    · have hc₁ : (sudokuBlockEquiv k (b₂, p₁.2)).val < k :=
        ((hR.isSome_iff _ _).mp (by rw [h₁]; rfl)).2
      have hb₁ : sudokuBlockIdx k (sudokuBlockEquiv k (b₁, p₁.1)) = sudokuBlockIdx k r₀ := by
        rw [← hp₂'.1, sudokuBlockIdx_sudokuBlockEquiv, sudokuBlockIdx_sudokuBlockEquiv]
      exact absurd (h₁.trans (Option.some.inj h₂ ▸ rfl)) (hblk _ _ hb₁ hc₁)
    · exact hR.isPartialSudokuSquare.2 b₁ b₂ p₁ p₂ s h₁ h₂
  · simp only [P, Matrix.of_apply]; split_ifs with hrc
    · simp [hrc.1, hrc.2, hr₀, hc₀]
    · exact hR.isSome_iff r c

/-- Obstruction criterion for `(l * k + r, k, k²)`-Sudoku rectangles whose symbol set splits as
`F ∪ G` with `G.card = q * k` (`2 ≤ q ≤ k`), every column `< q` containing `F \ {x}`, and the
bottom block `(l, 0)` containing `r * q + 2` entries from `G`. -/
lemma not_isSudokuCompletable_of_obstruction {k l r q : ℕ}
    (hl : l < k) (hr : r < k) (hr0 : r ≠ 0) (hq2 : 2 ≤ q) (hqk : q ≤ k)
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle (l * k + r) k R)
    (F G : Finset (Fin (k ^ 2))) (hcover : F ∪ G = Finset.univ)
    (hGcard : G.card = q * k) (x : Fin (k ^ 2))
    (hF : ∀ c : Fin (k ^ 2), c.val < q → ∀ s ∈ F, s ≠ x → ∃ row : Fin (k ^ 2), R row c = some s)
    (hG1 : ∀ i : Fin r, ∀ j : Fin q, ∃ s ∈ G,
      R (sudokuBlockEquiv k (⟨l, hl⟩, ⟨i.1, lt_trans i.2 hr⟩))
        ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hqk) (Nat.le_self_pow (by decide) k)⟩ = some s)
    (hG2 : ∃ c₁ c₂ : Fin (k ^ 2), q ≤ c₁.val ∧ c₁.val < c₂.val ∧ c₂.val < k ∧
      (∃ s₁ ∈ G, R (sudokuBlockEquiv k (⟨l, hl⟩, ⟨0, lt_of_le_of_lt (Nat.zero_le _) hl⟩)) c₁ =
        some s₁) ∧
      (∃ s₂ ∈ G, R (sudokuBlockEquiv k (⟨l, hl⟩, ⟨0, lt_of_le_of_lt (Nat.zero_le _) hl⟩)) c₂ =
        some s₂)) :
    ¬ IsSudokuCompletable R := by
  classical
  rintro ⟨M, hM, hExt⟩
  have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hl
  let z : Fin k := ⟨0, hkpos⟩
  let bl : Fin k := ⟨l, hl⟩
  let cellT : Fin (k - r) × Fin q → Fin (k ^ 2) := fun p ↦
    M (sudokuBlockEquiv k (bl, ⟨r + p.1.1, by omega⟩))
      (sudokuBlockEquiv k (z, ⟨p.2.1, lt_of_lt_of_le p.2.2 hqk⟩))
  have hcellT_inj : Function.Injective cellT := fun p₁ p₂ h ↦ by
    have hp := @IsSudokuMatrixFinSq.subblock_injective _ M hM bl z
      (⟨r + p₁.1.1, by omega⟩, ⟨p₁.2.1, lt_of_lt_of_le p₁.2.2 hqk⟩)
      (⟨r + p₂.1.1, by omega⟩, ⟨p₂.2.1, lt_of_lt_of_le p₂.2.2 hqk⟩) h
    exact Prod.ext
      (Fin.ext (by have := congrArg (fun u : Fin k × Fin k ↦ u.1.1) hp; dsimp at this; omega))
      (Fin.ext (congrArg (fun u : Fin k × Fin k ↦ u.2.1) hp))
  let T : Finset (Fin (k ^ 2)) := Finset.univ.image cellT
  have hT_card : T.card = (k - r) * q := by
    rw [Finset.card_image_of_injective _ hcellT_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hTF : T ∩ F ⊆ {x} := fun s hs ↦ by
    rw [Finset.mem_inter, Finset.mem_image] at hs
    rcases hs with ⟨⟨p, _, rfl⟩, hsF⟩
    rw [Finset.mem_singleton]; by_contra hne
    let col : Fin (k ^ 2) := sudokuBlockEquiv k (z, ⟨p.2.1, lt_of_lt_of_le p.2.2 hqk⟩)
    obtain ⟨row', hrow'⟩ := hF col (by rw [sudokuBlockEquiv_apply_eq]; simp [z])
      (cellT p) hsF hne
    have hrow'_lt : row'.val < l * k + r := ((hR.isSome_iff row' col).mp (by rw [hrow']; rfl)).1
    have hrow_eq := hM.col_injective col (hExt row' col _ hrow')
    have hge : l * k + r ≤ (sudokuBlockEquiv k (bl, ⟨r + p.1.1, by omega⟩)).val := by
      rw [sudokuBlockEquiv_apply_eq]; dsimp only [bl]; omega
    omega
  have hTF_card : (T ∩ F).card ≤ 1 := (Finset.card_le_card hTF).trans (by simp)
  obtain ⟨c₁, c₂, hc₁q, hc₁₂, hc₂k, ⟨s₁, hs₁G, hs₁eq⟩, ⟨s₂, hs₂G, hs₂eq⟩⟩ := hG2
  have hcol_eq : ∀ j : Fin q, sudokuBlockEquiv k (z, ⟨j.1, lt_of_lt_of_le j.2 hqk⟩) =
      ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hqk) (Nat.le_self_pow (by decide) k)⟩ :=
    fun j ↦ Fin.ext (by rw [sudokuBlockEquiv_apply_eq]; simp [z])
  let gCell : Fin r × Fin q → Fin (k ^ 2) := fun p ↦ (hG1 p.1 p.2).choose
  have hgCell_eq : ∀ p : Fin r × Fin q,
      R (sudokuBlockEquiv k (bl, ⟨p.1.1, lt_trans p.1.2 hr⟩))
        (sudokuBlockEquiv k (z, ⟨p.2.1, lt_of_lt_of_le p.2.2 hqk⟩)) = some (gCell p) :=
    fun p ↦ by rw [hcol_eq p.2]; exact (hG1 p.1 p.2).choose_spec.2
  have hgCell_inj : Function.Injective gCell := fun p₁ p₂ h ↦ by
    have h₂ : R (sudokuBlockEquiv k (bl, ⟨p₂.1.1, lt_trans p₂.1.2 hr⟩))
        (sudokuBlockEquiv k (z, ⟨p₂.2.1, lt_of_lt_of_le p₂.2.2 hqk⟩)) = some (gCell p₁) := by
      rw [h]; exact hgCell_eq p₂
    have hp := hR.isPartialSudokuSquare.2 bl z
      (⟨p₁.1.1, lt_trans p₁.1.2 hr⟩, ⟨p₁.2.1, lt_of_lt_of_le p₁.2.2 hqk⟩)
      (⟨p₂.1.1, lt_trans p₂.1.2 hr⟩, ⟨p₂.2.1, lt_of_lt_of_le p₂.2.2 hqk⟩)
      (gCell p₁) (hgCell_eq p₁) h₂
    exact Prod.ext (Fin.ext (congrArg (fun u : Fin k × Fin k ↦ u.1.1) hp))
      (Fin.ext (congrArg (fun u : Fin k × Fin k ↦ u.2.1) hp))
  let blkG1 : Finset (Fin (k ^ 2)) := Finset.univ.image gCell
  have hblkG1_card : blkG1.card = r * q := by
    rw [Finset.card_image_of_injective _ hgCell_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hcol_blk : ∀ {c : Fin (k ^ 2)}, c.val < k →
      c = sudokuBlockEquiv k (z, sudokuCellOffset k c) := fun {c} hc ↦ by
    have : sudokuBlockIdx k c = z := Fin.ext (by rw [sudokuBlockIdx_val, Nat.div_eq_of_lt hc])
    rw [← this]; exact (sudokuBlockEquiv_blockIdx_cellOffset k c).symm
  have hs₁_not : s₁ ∉ blkG1 := by
    rw [Finset.mem_image]; rintro ⟨p, _, hp⟩
    rw [hcol_blk (lt_trans hc₁₂ hc₂k)] at hs₁eq
    have h₂ : R (sudokuBlockEquiv k (bl, ⟨p.1.1, lt_trans p.1.2 hr⟩))
        (sudokuBlockEquiv k (z, ⟨p.2.1, lt_of_lt_of_le p.2.2 hqk⟩)) = some s₁ := by
      rw [← hp]; exact hgCell_eq p
    have hp_eq := hR.isPartialSudokuSquare.2 bl z (z, sudokuCellOffset k c₁)
      (⟨p.1.1, lt_trans p.1.2 hr⟩, ⟨p.2.1, lt_of_lt_of_le p.2.2 hqk⟩) s₁ hs₁eq h₂
    have hco : (sudokuCellOffset k c₁).val = p.2.1 := congrArg (fun u : Fin k × Fin k ↦ u.2.1) hp_eq
    rw [sudokuCellOffset_val, Nat.mod_eq_of_lt (lt_trans hc₁₂ hc₂k)] at hco; omega
  have hs₂_not : s₂ ∉ insert s₁ blkG1 := by
    rw [Finset.mem_insert]
    have hc₁' := hcol_blk (lt_trans hc₁₂ hc₂k)
    have hc₂' := hcol_blk hc₂k
    rintro (rfl | hp_mem)
    · rw [hc₁'] at hs₁eq; rw [hc₂'] at hs₂eq
      have hp_eq := hR.isPartialSudokuSquare.2 bl z (z, sudokuCellOffset k c₁)
        (z, sudokuCellOffset k c₂) s₂ hs₁eq hs₂eq
      have hco : sudokuCellOffset k c₁ = sudokuCellOffset k c₂ := (Prod.mk.inj hp_eq).2
      have : c₁ = c₂ := by rw [hc₁', hc₂', hco]
      omega
    · rw [Finset.mem_image] at hp_mem; rcases hp_mem with ⟨p, _, hp⟩; rw [hc₂'] at hs₂eq
      have h₂ : R (sudokuBlockEquiv k (bl, ⟨p.1.1, lt_trans p.1.2 hr⟩))
          (sudokuBlockEquiv k (z, ⟨p.2.1, lt_of_lt_of_le p.2.2 hqk⟩)) = some s₂ := by
        rw [← hp]; exact hgCell_eq p
      have hp_eq := hR.isPartialSudokuSquare.2 bl z (z, sudokuCellOffset k c₂)
        (⟨p.1.1, lt_trans p.1.2 hr⟩, ⟨p.2.1, lt_of_lt_of_le p.2.2 hqk⟩) s₂ hs₂eq h₂
      have hco : (sudokuCellOffset k c₂).val = p.2.1 :=
        congrArg (fun u : Fin k × Fin k ↦ u.2.1) hp_eq
      rw [sudokuCellOffset_val, Nat.mod_eq_of_lt hc₂k] at hco; omega
  let blkG : Finset (Fin (k ^ 2)) := insert s₂ (insert s₁ blkG1)
  have hblkG_card : blkG.card = r * q + 2 := by
    rw [Finset.card_insert_of_notMem hs₂_not, Finset.card_insert_of_notMem hs₁_not, hblkG1_card]
  have hblkG_sub : blkG ⊆ G := fun s hs ↦ by
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact hs₂G
    · rcases Finset.mem_insert.mp hs' with rfl | hs''
      · exact hs₁G
      · rcases Finset.mem_image.mp hs'' with ⟨p, _, rfl⟩
        exact (hG1 p.1 p.2).choose_spec.1
  have hblkG_disj : Disjoint T blkG := by
    rw [Finset.disjoint_left]; intro s hsT hsB
    rcases Finset.mem_image.mp hsT with ⟨p, _, rfl⟩
    rcases Finset.mem_insert.mp hsB with hs2 | hsB'
    · have hMc₂ : M (sudokuBlockEquiv k (bl, z)) c₂ = cellT p :=
        (hExt _ _ _ hs₂eq).trans hs2.symm
      rw [hcol_blk hc₂k] at hMc₂
      have hp_eq := @IsSudokuMatrixFinSq.subblock_injective _ M hM bl z (z, sudokuCellOffset k c₂)
        (⟨r + p.1.1, by omega⟩, ⟨p.2.1, lt_of_lt_of_le p.2.2 hqk⟩) hMc₂
      have : 0 = r + p.1.1 := congrArg (fun u : Fin k × Fin k ↦ u.1.1) hp_eq
      omega
    · rcases Finset.mem_insert.mp hsB' with hs1 | hsB''
      · have hMc₁ : M (sudokuBlockEquiv k (bl, z)) c₁ = cellT p :=
          (hExt _ _ _ hs₁eq).trans hs1.symm
        rw [hcol_blk (lt_trans hc₁₂ hc₂k)] at hMc₁
        have hp_eq := @IsSudokuMatrixFinSq.subblock_injective _ M hM bl z (z, sudokuCellOffset k c₁)
          (⟨r + p.1.1, by omega⟩, ⟨p.2.1, lt_of_lt_of_le p.2.2 hqk⟩) hMc₁
        have : 0 = r + p.1.1 := congrArg (fun u : Fin k × Fin k ↦ u.1.1) hp_eq
        omega
      · rcases Finset.mem_image.mp hsB'' with ⟨p', _, hp'⟩
        have hMp' : M (sudokuBlockEquiv k (bl, ⟨p'.1.1, lt_trans p'.1.2 hr⟩))
            (sudokuBlockEquiv k (z, ⟨p'.2.1, lt_of_lt_of_le p'.2.2 hqk⟩)) = cellT p :=
          (hExt _ _ _ (hgCell_eq p')).trans hp'
        have hp_eq := @IsSudokuMatrixFinSq.subblock_injective _ M hM bl z
          (⟨p'.1.1, lt_trans p'.1.2 hr⟩, ⟨p'.2.1, lt_of_lt_of_le p'.2.2 hqk⟩)
          (⟨r + p.1.1, by omega⟩, ⟨p.2.1, lt_of_lt_of_le p.2.2 hqk⟩) hMp'
        have : p'.1.1 = r + p.1.1 := congrArg (fun u : Fin k × Fin k ↦ u.1.1) hp_eq
        omega
  have hTG_card : (T ∩ G).card ≤ q * k - (r * q + 2) := by
    have hTG_sub : T ∩ G ⊆ G \ blkG := fun s hs ↦ Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hs).2,
      Finset.disjoint_left.mp hblkG_disj (Finset.mem_inter.mp hs).1⟩
    calc (T ∩ G).card ≤ (G \ blkG).card := Finset.card_le_card hTG_sub
      _ = G.card - blkG.card := Finset.card_sdiff_of_subset hblkG_sub
      _ = q * k - (r * q + 2) := by rw [hGcard, hblkG_card]
  have hT_le : T.card ≤ (T ∩ F).card + (T ∩ G).card := by
    calc T.card = ((T ∩ F) ∪ (T ∩ G)).card := by
          rw [← Finset.inter_union_distrib_left, hcover, Finset.inter_univ]
      _ ≤ (T ∩ F).card + (T ∩ G).card := Finset.card_union_le _ _
  have hrq_le : r * q + 2 ≤ q * k := by
    have h1 : (r + 1) * q ≤ k * q := Nat.mul_le_mul_right q hr
    rw [Nat.add_one_mul, mul_comm k q] at h1; omega
  have hmul_sub : (k - r) * q = q * k - r * q := by rw [Nat.sub_mul, mul_comm k q, mul_comm r q]
  omega

private def caseAR1 (k l : ℕ) (hl : l < k) (hlpos : 0 < l)
    (i : Fin l) (x : Fin k) (j : Fin l) : Fin (k ^ 2) :=
  sudokuBlockEquiv k (⟨(i.1 + j.1) % l, lt_trans (Nat.mod_lt _ hlpos) hl⟩, x)

private def caseAR2 (k l : ℕ) (hl : l < k)
    (i : Fin (l + 1)) (x : Fin k) (j : Fin (k - l)) : Fin (k ^ 2) :=
  sudokuBlockEquiv k
    (⟨l + (i.1 + j.1) % (k - l), by
      have := Nat.mod_lt (i.1 + j.1) (Nat.sub_pos_of_lt hl); omega⟩, x)

private lemma caseAR1_lt {k l : ℕ} (hl : l < k) (hlpos : 0 < l) (i : Fin l) (x : Fin k)
    (j : Fin l) : (caseAR1 k l hl hlpos i x j).val < l * k := by
  rw [caseAR1, sudokuBlockEquiv_apply_eq]
  exact lt_of_lt_of_le (by rw [Nat.add_one_mul]; exact Nat.add_lt_add_left x.2 _)
    (Nat.mul_le_mul_right k (Nat.mod_lt _ hlpos))

private lemma caseAR2_ge {k l : ℕ} (hl : l < k) (i : Fin (l + 1)) (x : Fin k) (j : Fin (k - l)) :
    l * k ≤ (caseAR2 k l hl i x j).val := by
  rw [caseAR2, sudokuBlockEquiv_apply_eq]; dsimp
  exact le_trans (Nat.mul_le_mul_right k (Nat.le_add_right l ((i.1 + j.1) % (k - l))))
    (Nat.le_add_right _ _)

private def caseAMatrix (k l r : ℕ) (hl : l < k) (hlpos : 0 < l)
    (bot : Fin r → Fin k → Fin (k ^ 2)) :
    Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) :=
  Matrix.of fun row col ↦
    if hrow : row.val < l * k then
      let i : Fin l := ⟨row.val / k, Nat.div_lt_of_lt_mul (mul_comm l k ▸ hrow)⟩
      let x : Fin k := sudokuCellOffset k row
      if hcol : col.val < l then some (caseAR1 k l hl hlpos i x ⟨col.val, hcol⟩)
      else if hcolk : col.val < k then
        some (caseAR2 k l hl ⟨i.1, Nat.lt_succ_of_lt i.2⟩ x ⟨col.val - l, by omega⟩)
      else none
    else if hrc : row.val < l * k + r ∧ col.val < k then
      some (bot ⟨row.val - l * k, by omega⟩ ⟨col.val, hrc.2⟩)
    else none

private lemma isPartialSudokuRectangle_case_a_top {k l r : ℕ} (hl : l < k) (hr : r < k)
    (hlpos : 0 < l) (h2l : 2 * l < k) (bot : Fin r → Fin k → Fin (k ^ 2))
    (hbot_inj : Function.Injective (Function.uncurry bot))
    (hbot_left : ∀ (i : Fin r) (j : Fin l), l * k ≤ (bot i ⟨j.1, lt_trans j.2 hl⟩).val)
    (hbot_right : ∀ (i : Fin r) (j : Fin (k - l)),
      (bot i ⟨l + j.1, by omega⟩).val < l * k ∨
      bot i ⟨l + j.1, by omega⟩ =
        caseAR2 k l hl ⟨l, Nat.lt_succ_self l⟩ ⟨i.1, lt_trans i.2 hr⟩ j) :
    IsPartialSudokuRectangle (l * k + r) k (caseAMatrix k l r hl hlpos bot) := by
  have hkpos : 0 < k := lt_trans hlpos hl
  have hm_lt_hl1k : l * k + r < (l + 1) * k := by rw [Nat.add_one_mul]; omega
  have hm_le : l * k + r ≤ k ^ 2 :=
    hm_lt_hl1k.le.trans (by rw [sq]; exact Nat.mul_le_mul_right k hl)
  let z : Fin k := ⟨0, hkpos⟩
  let bl : Fin k := ⟨l, hl⟩
  have hsupp : ∀ row col : Fin (k ^ 2),
      (caseAMatrix k l r hl hlpos bot row col).isSome ↔ row.val < l * k + r ∧ col.val < k := by
    intro row col; simp only [caseAMatrix, Matrix.of_apply]
    split_ifs with hrow hcol hcolk hrc
    · simp [Nat.lt_add_right r hrow, lt_trans hcol hl]
    · simp [Nat.lt_add_right r hrow, hcolk]
    · simp; omega
    · simp [hrc]
    · simp; omega
  have hR1_col : ∀ {j : Fin l} {i₁ i₂ : Fin l} {x₁ x₂ : Fin k},
      caseAR1 k l hl hlpos i₁ x₁ j = caseAR1 k l hl hlpos i₂ x₂ j → i₁ = i₂ ∧ x₁ = x₂ := by
    intro j i₁ i₂ x₁ x₂ h
    have hp := (sudokuBlockEquiv k).injective h
    exact ⟨Fin.ext (mod_add_right_cancel_a i₁.2 i₂.2 j.2 (congrArg Fin.val (Prod.mk.inj hp).1)),
      (Prod.mk.inj hp).2⟩
  have hR2_col : ∀ {j : Fin (k - l)} {i₁ i₂ : Fin (l + 1)} {x₁ x₂ : Fin k},
      caseAR2 k l hl i₁ x₁ j = caseAR2 k l hl i₂ x₂ j → i₁ = i₂ ∧ x₁ = x₂ := by
    intro j i₁ i₂ x₁ x₂ h
    have hp := (sudokuBlockEquiv k).injective h
    have hi := mod_add_right_cancel_a (by omega : i₁.1 < k - l) (by omega : i₂.1 < k - l) j.2
      (by have := congrArg Fin.val (Prod.mk.inj hp).1; dsimp at this; omega)
    exact ⟨Fin.ext hi, (Prod.mk.inj hp).2⟩
  have hblk : ∀ b₁ b₂ : Fin k, ∀ p₁ p₂ : Fin k × Fin k, ∀ s : Fin (k ^ 2),
      caseAMatrix k l r hl hlpos bot (sudokuBlockEquiv k (b₁, p₁.1))
        (sudokuBlockEquiv k (b₂, p₁.2)) = some s →
      caseAMatrix k l r hl hlpos bot (sudokuBlockEquiv k (b₁, p₂.1))
        (sudokuBlockEquiv k (b₂, p₂.2)) = some s → p₁ = p₂ := by
    intro b₁ b₂ p₁ p₂ s h₁ h₂
    have hb₂ : b₂ = z := by
      have hc := ((hsupp _ _).mp (by rw [h₁]; rfl)).2; rw [sudokuBlockEquiv_apply_eq] at hc
      apply Fin.ext; by_contra! hne
      have := Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hne); dsimp only [z] at *; omega
    subst hb₂
    have hc₁ : (sudokuBlockEquiv k (z, p₁.2)).val = p₁.2.1 := by
      rw [sudokuBlockEquiv_apply_eq]; simp [z]
    have hc₂ : (sudokuBlockEquiv k (z, p₂.2)).val = p₂.2.1 := by
      rw [sudokuBlockEquiv_apply_eq]; simp [z]
    have hr₁_val := sudokuBlockEquiv_apply_eq b₁ p₁.1
    have hr₂_val := sudokuBlockEquiv_apply_eq b₁ p₂.1
    by_cases hb₁_lt : b₁.1 < l
    · have hr₁_lt : (sudokuBlockEquiv k (b₁, p₁.1)).val < l * k := by
        rw [hr₁_val]; exact lt_of_lt_of_le (by rw [Nat.add_one_mul]; omega)
          (Nat.mul_le_mul_right k hb₁_lt)
      have hr₂_lt : (sudokuBlockEquiv k (b₁, p₂.1)).val < l * k := by
        rw [hr₂_val]; exact lt_of_lt_of_le (by rw [Nat.add_one_mul]; omega)
          (Nat.mul_le_mul_right k hb₁_lt)
      simp only [caseAMatrix, Matrix.of_apply, hr₁_lt, ↓reduceDIte] at h₁
      simp only [caseAMatrix, Matrix.of_apply, hr₂_lt, ↓reduceDIte] at h₂
      have hdiv1 : (sudokuBlockEquiv k (b₁, p₁.1)).val / k = b₁.1 := by
        rw [← sudokuBlockIdx_val, sudokuBlockIdx_sudokuBlockEquiv]
      have hdiv2 : (sudokuBlockEquiv k (b₁, p₂.1)).val / k = b₁.1 := by
        rw [← sudokuBlockIdx_val, sudokuBlockIdx_sudokuBlockEquiv]
      by_cases hp₁c : p₁.2.1 < l <;> by_cases hp₂c : p₂.2.1 < l
      · simp only [hc₁, hc₂, hp₁c, hp₂c, ↓reduceDIte] at h₁ h₂
        have hp := (sudokuBlockEquiv k).injective
          ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
        have hco : p₁.1 = p₂.1 := by
          have := (Prod.mk.inj hp).2; simpa [sudokuCellOffset_sudokuBlockEquiv] using this
        have hmod_eq : (b₁.1 + p₁.2.1) % l = (b₁.1 + p₂.2.1) % l := by
          have := congrArg Fin.val (Prod.mk.inj hp).1; dsimp [caseAR1] at this
          rwa [hdiv1, hdiv2] at this
        exact Prod.ext hco (Fin.ext (mod_add_left_cancel_a hb₁_lt hp₁c hp₂c hmod_eq))
      · simp only [hc₁, hc₂, hp₁c, hp₂c, p₂.2.2, ↓reduceDIte] at h₁ h₂
        exact absurd (Option.some.inj h₁ ▸ caseAR1_lt hl hlpos _ _ _)
          (not_lt_of_ge (Option.some.inj h₂ ▸ caseAR2_ge hl _ _ _))
      · simp only [hc₁, hc₂, hp₁c, hp₂c, p₁.2.2, ↓reduceDIte] at h₁ h₂
        exact absurd (Option.some.inj h₂ ▸ caseAR1_lt hl hlpos _ _ _)
          (not_lt_of_ge (Option.some.inj h₁ ▸ caseAR2_ge hl _ _ _))
      · simp only [hc₁, hc₂, hp₁c, hp₂c, p₁.2.2, p₂.2.2, ↓reduceDIte] at h₁ h₂
        have hp := (sudokuBlockEquiv k).injective
          ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
        have hco : p₁.1 = p₂.1 := by
          have := (Prod.mk.inj hp).2; simpa [sudokuCellOffset_sudokuBlockEquiv] using this
        have hmod_eq : (b₁.1 + (p₁.2.1 - l)) % (k - l) = (b₁.1 + (p₂.2.1 - l)) % (k - l) := by
          have := congrArg Fin.val (Prod.mk.inj hp).1; dsimp [caseAR2] at this
          rw [hdiv1, hdiv2] at this; omega
        have hj := mod_add_left_cancel_a (by omega : b₁.1 < k - l)
          (by omega : p₁.2.1 - l < k - l) (by omega : p₂.2.1 - l < k - l) hmod_eq
        exact Prod.ext hco (Fin.ext (by omega))
    · have hlt1 := ((hsupp _ _).mp (by rw [h₁]; rfl)).1
      have hlt2 := ((hsupp _ _).mp (by rw [h₂]; rfl)).1
      have hnot1 : ¬ (sudokuBlockEquiv k (b₁, p₁.1)).val < l * k := by
        rw [hr₁_val]; have := Nat.mul_le_mul_right k (by omega : l ≤ b₁.1); omega
      have hnot2 : ¬ (sudokuBlockEquiv k (b₁, p₂.1)).val < l * k := by
        rw [hr₂_val]; have := Nat.mul_le_mul_right k (by omega : l ≤ b₁.1); omega
      simp only [caseAMatrix, Matrix.of_apply, hnot1, ↓reduceDIte, hlt1, hc₁, p₁.2.2,
        and_self] at h₁
      simp only [caseAMatrix, Matrix.of_apply, hnot2, ↓reduceDIte, hlt2, hc₂, p₂.2.2,
        and_self] at h₂
      have heq := @hbot_inj (_, _) (_, _) ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
      have hb₁_eq : b₁.1 = l := by
        rw [hr₁_val] at hlt1; by_contra! hne
        have := Nat.mul_le_mul_right k (by omega : l + 1 ≤ b₁.1)
        rw [Nat.add_one_mul] at this; omega
      have hu1 : p₁.1.1 = p₂.1.1 := by
        have := congrArg (fun u : Fin r × Fin k ↦ u.1.1) heq
        dsimp at this; rw [hr₁_val, hr₂_val, hb₁_eq] at this; omega
      have hu2 : p₁.2.1 = p₂.2.1 := congrArg (fun u : Fin r × Fin k ↦ u.2.1) heq
      exact Prod.ext (Fin.ext hu1) (Fin.ext hu2)
  refine isPartialSudokuRectangle_iff.mpr ⟨hm_le, Nat.le_self_pow (by decide) k,
    isPartialSudokuSquare_of_parts
      (row_inj_of_block_inj_lt_k (fun r c hc ↦ ((hsupp r c).mp hc).2) hblk) ?_ hblk, hsupp⟩
  intro c r₁ r₂ s h₁ h₂
  have hc : c.val < k := ((hsupp r₁ c).mp (by rw [h₁]; rfl)).2
  have hr₁_lt := ((hsupp r₁ c).mp (by rw [h₁]; rfl)).1
  have hr₂_lt := ((hsupp r₂ c).mp (by rw [h₂]; rfl)).1
  have hbot_col : ¬ r₁.val < l * k → ¬ r₂.val < l * k → r₁ = r₂ := fun hn₁ hn₂ ↦ by
    have hb₁ : sudokuBlockIdx k r₁ = bl :=
      Fin.ext (blockIdx_eq_of_val_lt (b := l) (by omega) (lt_trans hr₁_lt hm_lt_hl1k))
    have hb₂ : sudokuBlockIdx k r₂ = bl :=
      Fin.ext (blockIdx_eq_of_val_lt (b := l) (by omega) (lt_trans hr₂_lt hm_lt_hl1k))
    have hcb : sudokuBlockIdx k c = z := Fin.ext (by rw [sudokuBlockIdx_val, Nat.div_eq_of_lt hc])
    have hp := hblk bl z (sudokuCellOffset k r₁, sudokuCellOffset k c)
      (sudokuCellOffset k r₂, sudokuCellOffset k c) s
      (by rwa [← hb₁, ← hcb, sudokuBlockEquiv_blockIdx_cellOffset,
        sudokuBlockEquiv_blockIdx_cellOffset])
      (by rwa [← hb₂, ← hcb, sudokuBlockEquiv_blockIdx_cellOffset,
        sudokuBlockEquiv_blockIdx_cellOffset])
    rw [← sudokuBlockEquiv_blockIdx_cellOffset k r₁, ← sudokuBlockEquiv_blockIdx_cellOffset k r₂,
      hb₁, hb₂, (Prod.mk.inj hp).1]
  have hrow_eq_of : ∀ {r₁ r₂ : Fin (k ^ 2)}, r₁.val < l * k → r₂.val < l * k →
      r₁.val / k = r₂.val / k → sudokuCellOffset k r₁ = sudokuCellOffset k r₂ → r₁ = r₂ := by
    intro r₁ r₂ _ _ hd ho
    have hbi : sudokuBlockIdx k r₁ = sudokuBlockIdx k r₂ :=
      Fin.ext (by rw [sudokuBlockIdx_val, sudokuBlockIdx_val]; exact hd)
    rw [← sudokuBlockEquiv_blockIdx_cellOffset k r₁, ← sudokuBlockEquiv_blockIdx_cellOffset k r₂,
      hbi, ho]
  by_cases hcl : c.val < l
  · by_cases hr₁ : r₁.val < l * k <;> by_cases hr₂ : r₂.val < l * k
    · simp only [caseAMatrix, Matrix.of_apply, hr₁, hr₂, hcl, ↓reduceDIte] at h₁ h₂
      have heq := hR1_col ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
      exact hrow_eq_of hr₁ hr₂ (congrArg Fin.val heq.1) heq.2
    · simp only [caseAMatrix, Matrix.of_apply, hr₁, ↓reduceDIte, hcl] at h₁
      simp only [caseAMatrix, Matrix.of_apply, hr₂, ↓reduceDIte, hr₂_lt, hc, and_self] at h₂
      have hs1 := Option.some.inj h₁ ▸ caseAR1_lt hl hlpos _ _ _
      have hs2 := hbot_left ⟨r₂.val - l * k, by omega⟩ ⟨c.val, hcl⟩
      have hceq : bot ⟨r₂.val - l * k, by omega⟩ ⟨(⟨c.val, hcl⟩ : Fin l).1, lt_trans hcl hl⟩ = s :=
        Option.some.inj h₂
      rw [hceq] at hs2; omega
    · simp only [caseAMatrix, Matrix.of_apply, hr₂, ↓reduceDIte, hcl] at h₂
      simp only [caseAMatrix, Matrix.of_apply, hr₁, ↓reduceDIte, hr₁_lt, hc, and_self] at h₁
      have hs2 := Option.some.inj h₂ ▸ caseAR1_lt hl hlpos _ _ _
      have hs1 := hbot_left ⟨r₁.val - l * k, by omega⟩ ⟨c.val, hcl⟩
      have hceq : bot ⟨r₁.val - l * k, by omega⟩ ⟨(⟨c.val, hcl⟩ : Fin l).1, lt_trans hcl hl⟩ = s :=
        Option.some.inj h₁
      rw [hceq] at hs1; omega
    · exact hbot_col hr₁ hr₂
  · by_cases hr₁ : r₁.val < l * k <;> by_cases hr₂ : r₂.val < l * k
    · simp only [caseAMatrix, Matrix.of_apply, hr₁, hr₂, hcl, hc, ↓reduceDIte] at h₁ h₂
      have heq := hR2_col ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
      exact hrow_eq_of hr₁ hr₂ (congrArg Fin.val heq.1) heq.2
    · simp only [caseAMatrix, Matrix.of_apply, hr₁, ↓reduceDIte, hcl, hc] at h₁
      simp only [caseAMatrix, Matrix.of_apply, hr₂, ↓reduceDIte, hr₂_lt, hc, and_self] at h₂
      have hbot_eq : bot ⟨r₂.val - l * k, by omega⟩
          ⟨l + (⟨c.val - l, by omega⟩ : Fin (k - l)).1, by omega⟩ = s := by
        have hceq : (⟨l + (⟨c.val - l, by omega⟩ : Fin (k - l)).1, by omega⟩ : Fin k) =
            ⟨c.val, hc⟩ := Fin.ext (by dsimp; omega)
        rw [hceq]; exact Option.some.inj h₂
      rcases hbot_right ⟨r₂.val - l * k, by omega⟩ ⟨c.val - l, by omega⟩ with hlt | heq
      · rw [hbot_eq] at hlt
        have := Option.some.inj h₁ ▸ caseAR2_ge hl _ _ _; omega
      · rw [hbot_eq] at heq
        have heq' := hR2_col ((Option.some.inj h₁).trans heq)
        have hlt_l : r₁.val / k < l := Nat.div_lt_of_lt_mul (mul_comm l k ▸ hr₁)
        have := congrArg Fin.val heq'.1; dsimp at this; omega
    · simp only [caseAMatrix, Matrix.of_apply, hr₂, ↓reduceDIte, hcl, hc] at h₂
      simp only [caseAMatrix, Matrix.of_apply, hr₁, ↓reduceDIte, hr₁_lt, hc, and_self] at h₁
      have hbot_eq : bot ⟨r₁.val - l * k, by omega⟩
          ⟨l + (⟨c.val - l, by omega⟩ : Fin (k - l)).1, by omega⟩ = s := by
        have hceq : (⟨l + (⟨c.val - l, by omega⟩ : Fin (k - l)).1, by omega⟩ : Fin k) =
            ⟨c.val, hc⟩ := Fin.ext (by dsimp; omega)
        rw [hceq]; exact Option.some.inj h₁
      rcases hbot_right ⟨r₁.val - l * k, by omega⟩ ⟨c.val - l, by omega⟩ with hlt | heq
      · rw [hbot_eq] at hlt
        have := Option.some.inj h₂ ▸ caseAR2_ge hl _ _ _; omega
      · rw [hbot_eq] at heq
        have heq' := hR2_col ((Option.some.inj h₂).trans heq)
        have hlt_l : r₂.val / k < l := Nat.div_lt_of_lt_mul (mul_comm l k ▸ hr₂)
        have := congrArg Fin.val heq'.1; dsimp at this; omega
    · exact hbot_col hr₁ hr₂

/-- Uncompletable `(l * k + r, k, k²)`-Sudoku rectangle in the small-`l` regime `2 * l < k` when
`(k - r) * (k - l) < l * k`. -/
theorem exists_partial_case_a {k l r : ℕ} (hl : l < k) (hr : r < k)
    (hcond : (k - r) * (k - l) < l * k) (h2l : 2 * l < k) :
    ∃ R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))),
      IsPartialSudokuRectangle (l * k + r) k R ∧ ¬ IsSudokuCompletable R := by
  classical
  have hlpos : 0 < l := by
    by_contra! h; have hl0 : l = 0 := by omega
    subst hl0; simp at hcond
  have hkpos : 0 < k := lt_trans hlpos hl
  have hlk_sq : l * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k hl.le
  have hkl_pos : 0 < k - l := Nat.sub_pos_of_lt hl
  let z : Fin k := ⟨0, hkpos⟩
  let bl : Fin k := ⟨l, hl⟩
  have hR1_hit : ∀ (j : Fin l) (s : Fin (k ^ 2)), s.val < l * k →
      ∃ (i : Fin l) (x : Fin k), caseAR1 k l hl hlpos i x j = s := fun j s hs ↦ by
    have hbs : s.val / k < l := Nat.div_lt_of_lt_mul (mul_comm l k ▸ hs)
    let i : Fin l := ⟨(s.val / k + l - j.1) % l, Nat.mod_lt _ hlpos⟩
    refine ⟨i, sudokuCellOffset k s, ?_⟩
    rw [caseAR1]
    have h1 : (i.1 + j.1) % l = s.val / k := by
      have hj_le : j.1 ≤ l := j.2.le
      have h' : (i.1 + j.1) % l = ((s.val / k + l - j.1) + j.1) % l := by simp [i, Nat.mod_add_mod]
      rw [h', Nat.sub_add_cancel (le_trans hj_le (Nat.le_add_left l (s.val / k))),
        Nat.add_mod_right, Nat.mod_eq_of_lt hbs]
    have hfst : (⟨(i.1 + j.1) % l, lt_trans (Nat.mod_lt _ hlpos) hl⟩ : Fin k) =
        sudokuBlockIdx k s := Fin.ext (by rw [sudokuBlockIdx_val]; exact h1)
    rw [hfst, sudokuBlockEquiv_blockIdx_cellOffset]
  let R₂lin : Fin (k * (k - l)) → Fin (k ^ 2) := fun u ↦
    caseAR2 k l hl ⟨l, Nat.lt_succ_self l⟩
      ⟨u.1 / (k - l), Nat.div_lt_of_lt_mul (mul_comm k (k - l) ▸ u.2)⟩
      ⟨u.1 % (k - l), Nat.mod_lt _ hkl_pos⟩
  have hR₂lin_inj : Function.Injective R₂lin := fun u₁ u₂ h ↦ by
    have hp := (sudokuBlockEquiv k).injective h
    have hx := congrArg Fin.val (Prod.mk.inj hp).2
    have hmod_eq : (l % (k - l) + u₁.1 % (k - l)) % (k - l) =
        (l % (k - l) + u₂.1 % (k - l)) % (k - l) := by
      have h1 := congrArg Fin.val (Prod.mk.inj hp).1; dsimp only at h1
      have ha : ∀ a, (l + a % (k - l)) % (k - l) = (l % (k - l) + a % (k - l)) % (k - l) :=
        fun a ↦ by rw [Nat.add_mod, Nat.mod_mod]
      rw [← ha, ← ha]; omega
    have hm := mod_add_left_cancel_a (Nat.mod_lt l hkl_pos) (Nat.mod_lt _ hkl_pos)
      (Nat.mod_lt _ hkl_pos) hmod_eq
    have hval : u₁.1 = u₂.1 := by
      have h1 := Nat.div_add_mod u₁.1 (k - l)
      have h2 := Nat.div_add_mod u₂.1 (k - l)
      dsimp only at hx; rw [hx, hm] at h1; omega
    exact Fin.ext hval
  have hR₂lin_ge : ∀ u, l * k ≤ (R₂lin u).val := fun u ↦ caseAR2_ge hl _ _ _
  have hR₂lin_surj : ∀ s : Fin (k ^ 2), l * k ≤ s.val → ∃ u, R₂lin u = s := fun s hs ↦ by
    have hbs : s.val / k - l < k - l := by
      have : s.val < k * k := by rw [← sq]; exact s.2
      have : s.val / k < k := Nat.div_lt_of_lt_mul (mul_comm k k ▸ this)
      have : l ≤ s.val / k := (Nat.le_div_iff_mul_le hkpos).mpr hs
      omega
    let j : ℕ := (s.val / k - l + (k - l) - l % (k - l)) % (k - l)
    have hj : j < k - l := Nat.mod_lt _ hkl_pos
    let x := sudokuCellOffset k s
    have hxj : x.1 * (k - l) + j < k * (k - l) := by
      have h1 : x.1 * (k - l) + j < (x.1 + 1) * (k - l) := by rw [Nat.add_one_mul]; omega
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right (k - l) x.2)
    refine ⟨⟨x.1 * (k - l) + j, hxj⟩, ?_⟩
    have hdiv : (x.1 * (k - l) + j) / (k - l) = x.1 := by
      rw [Nat.mul_comm _ (k - l), Nat.mul_add_div hkl_pos, Nat.div_eq_of_lt hj, add_zero]
    have hmod : (x.1 * (k - l) + j) % (k - l) = j := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]
    dsimp only [R₂lin, caseAR2]
    have hmod_eq : (l + j) % (k - l) = s.val / k - l := by
      have h1 : (l + j) % (k - l) =
          (l % (k - l) + (s.val / k - l + (k - l) - l % (k - l))) % (k - l) := by
        dsimp only [j]; rw [Nat.add_mod l, Nat.mod_mod, Nat.add_mod_mod]
      rw [h1, Nat.add_sub_cancel' (le_trans (Nat.mod_lt l hkl_pos).le (by omega)),
        Nat.add_mod_right, Nat.mod_eq_of_lt hbs]
    have hsl : l ≤ s.val / k := (Nat.le_div_iff_mul_le hkpos).mpr hs
    rw [← sudokuBlockEquiv_blockIdx_cellOffset k s]
    exact congrArg (sudokuBlockEquiv k) (Prod.ext
      (Fin.ext (by dsimp; rw [hmod, hmod_eq, sudokuBlockIdx_val]; omega))
      (Fin.ext (by dsimp; exact hdiv)))
  have h1_mul : r * l + r * (k - l) = r * k := by rw [← mul_add, Nat.add_sub_cancel' hl.le]
  have h2_mul : (k - r) * (k - l) + r * (k - l) = k * (k - l) := by
    rw [← add_mul, Nat.sub_add_cancel hr.le]
  have h3_mul : k * (k - l) + k * l = k * k := by rw [← mul_add, Nat.sub_add_cancel hl.le]
  by_cases hlr : l + r ≤ k
  · have hmul_le : l * r ≤ (k - r) * (k - l) := by
      have h4 : k * (k - l - r) + k * l + k * r = k * k := by
        rw [← mul_add, ← mul_add]; congr 1; omega
      have := mul_comm r k; have := mul_comm r l; omega
    let bot : Fin r → Fin k → Fin (k ^ 2) := fun i j ↦
      if hj : j.1 < l then R₂lin ⟨r * (k - l) + (i.1 * l + j.1), by
        have h1 : i.1 * l + j.1 < (i.1 + 1) * l := by rw [Nat.add_one_mul]; omega
        have h2 := lt_of_lt_of_le h1 (Nat.mul_le_mul_right l i.2)
        have := mul_comm l r; omega⟩
      else R₂lin ⟨i.1 * (k - l) + (j.1 - l), by
        have h1 : i.1 * (k - l) + (j.1 - l) < (i.1 + 1) * (k - l) := by
          rw [Nat.add_one_mul]; omega
        have h2 := lt_of_lt_of_le h1 (Nat.mul_le_mul_right (k - l) i.2)
        omega⟩
    have hbot_inj : Function.Injective (Function.uncurry bot) := fun p₁ p₂ h ↦ by
      dsimp only [Function.uncurry, bot] at h; split_ifs at h with hj₁ hj₂
      · have heq := congrArg Fin.val (hR₂lin_inj h); dsimp at heq
        have h1 := div_mod_pair_eq hlpos hj₁ hj₂
          (by omega : p₁.1.1 * l + p₁.2.1 = p₂.1.1 * l + p₂.2.1)
        exact Prod.ext (Fin.ext h1.1) (Fin.ext h1.2)
      · have h1 : p₂.1.1 * (k - l) + (p₂.2.1 - l) < r * (k - l) :=
          lt_of_lt_of_le (by have := p₂.2.2; rw [Nat.add_one_mul]; omega)
            (Nat.mul_le_mul_right (k - l) p₂.1.2)
        have heq := congrArg Fin.val (hR₂lin_inj h); dsimp at heq; omega
      · have h1 : p₁.1.1 * (k - l) + (p₁.2.1 - l) < r * (k - l) :=
          lt_of_lt_of_le (by have := p₁.2.2; rw [Nat.add_one_mul]; omega)
            (Nat.mul_le_mul_right (k - l) p₁.1.2)
        have heq := congrArg Fin.val (hR₂lin_inj h); dsimp at heq; omega
      · have heq := congrArg Fin.val (hR₂lin_inj h); dsimp at heq
        have := p₁.2.2; have := p₂.2.2
        have h1 := div_mod_pair_eq hkl_pos (by omega : p₁.2.1 - l < k - l)
          (by omega : p₂.2.1 - l < k - l) heq
        exact Prod.ext (Fin.ext h1.1) (Fin.ext (by omega))
    refine ⟨caseAMatrix k l r hl hlpos bot,
      isPartialSudokuRectangle_case_a_top hl hr hlpos h2l bot hbot_inj
        (fun i j ↦ by simp [bot, j.2, hR₂lin_ge])
        (fun i j ↦ Or.inr (by
          dsimp only [bot]; simp only [show ¬ l + j.1 < l by omega, ↓reduceDIte]
          dsimp only [R₂lin]; congr 1
          · apply Fin.ext
            simp [Nat.mul_comm i.1 (k - l), Nat.mul_add_div hkl_pos, Nat.div_eq_of_lt j.2]
          · apply Fin.ext; simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2])), ?_⟩
    rintro ⟨M, hM, hExt⟩
    let cellT : Fin (k - r) × Fin l → Fin (k ^ 2) := fun p ↦
      M (sudokuBlockEquiv k (bl, ⟨r + p.1.1, by omega⟩))
        (sudokuBlockEquiv k (z, ⟨p.2.1, lt_trans p.2.2 hl⟩))
    have hcellT_inj : Function.Injective cellT := fun p₁ p₂ h ↦ by
      have hp := @IsSudokuMatrixFinSq.subblock_injective _ M hM bl z
        (⟨r + p₁.1.1, by omega⟩, ⟨p₁.2.1, lt_trans p₁.2.2 hl⟩)
        (⟨r + p₂.1.1, by omega⟩, ⟨p₂.2.1, lt_trans p₂.2.2 hl⟩) h
      exact Prod.ext (Fin.ext (by
          have := congrArg (fun u : Fin k × Fin k ↦ u.1.1) hp; dsimp at this; omega))
        (Fin.ext (congrArg (fun u : Fin k × Fin k ↦ u.2.1) hp))
    let T : Finset (Fin (k ^ 2)) := Finset.univ.image cellT
    let B : Finset (Fin (k ^ 2)) := Finset.univ.image (Function.uncurry bot)
    let Flow : Finset (Fin (k ^ 2)) := Finset.univ.filter fun s ↦ s.val < l * k
    have hT_card : T.card = (k - r) * l := by
      rw [Finset.card_image_of_injective _ hcellT_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    have hB_card : B.card = r * k := by
      rw [Finset.card_image_of_injective _ hbot_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    have hFlow_card : Flow.card = l * k := by
      have himg : (Finset.univ : Finset (Fin (l * k))).image
          (fun i : Fin (l * k) ↦ ⟨i.1, lt_of_lt_of_le i.2 hlk_sq⟩) = Flow := by
        ext s; simp only [Flow, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.2, fun hs ↦ ⟨⟨s.1, hs⟩, Fin.ext rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (Fin.mk.inj h)),
        Finset.card_univ, Fintype.card_fin]
    have hdisj_TB : Disjoint T B := Finset.disjoint_left.mpr fun s hsT hsB ↦ by
      rcases Finset.mem_image.mp hsT with ⟨p, _, rfl⟩
      rcases Finset.mem_image.mp hsB with ⟨p', _, hp'⟩
      have hR_eq : caseAMatrix k l r hl hlpos bot
          (sudokuBlockEquiv k (bl, ⟨p'.1.1, lt_trans p'.1.2 hr⟩))
          (sudokuBlockEquiv k (z, p'.2)) = some (cellT p) := by
        have hr_val : (sudokuBlockEquiv k (bl, ⟨p'.1.1, lt_trans p'.1.2 hr⟩)).val =
            l * k + p'.1.1 := by rw [sudokuBlockEquiv_apply_eq]
        have hrge : ¬ (sudokuBlockEquiv k (bl, ⟨p'.1.1, lt_trans p'.1.2 hr⟩)).val < l * k := by
          rw [hr_val]; omega
        have hrlt : (sudokuBlockEquiv k (bl, ⟨p'.1.1, lt_trans p'.1.2 hr⟩)).val < l * k + r := by
          rw [hr_val]; exact Nat.add_lt_add_left p'.1.2 _
        have hcv : (sudokuBlockEquiv k (z, p'.2)).val = p'.2.1 := by
          rw [sudokuBlockEquiv_apply_eq]; simp [z]
        simp only [caseAMatrix, Matrix.of_apply, hrge, ↓reduceDIte, hrlt, hcv, p'.2.2, and_self]
        have h1 : (⟨(sudokuBlockEquiv k (bl, ⟨p'.1.1, lt_trans p'.1.2 hr⟩)).val - l * k,
            by omega⟩ : Fin r) = p'.1 :=
          Fin.ext (by dsimp only; rw [hr_val]; omega)
        have h3 : bot p'.1 p'.2 = cellT p := hp'
        rw [h1, h3]
      have hp_eq := @IsSudokuMatrixFinSq.subblock_injective _ M hM bl z
        (⟨p'.1.1, lt_trans p'.1.2 hr⟩, p'.2)
        (⟨r + p.1.1, by omega⟩, ⟨p.2.1, lt_trans p.2.2 hl⟩) (hExt _ _ _ hR_eq)
      have : p'.1.1 = r + p.1.1 := by
        have := congrArg (fun u : Fin k × Fin k ↦ u.1.1) hp_eq; exact this
      omega
    have hdisj_TF : Disjoint T Flow := Finset.disjoint_left.mpr fun s hsT hsF ↦ by
      rcases Finset.mem_image.mp hsT with ⟨p, _, rfl⟩
      obtain ⟨i', x', hx'⟩ := hR1_hit p.2 (cellT p) (Finset.mem_filter.mp hsF).2
      let row' := sudokuBlockEquiv k (⟨i'.1, lt_trans i'.2 hl⟩, x')
      let col := sudokuBlockEquiv k (z, ⟨p.2.1, lt_trans p.2.2 hl⟩)
      have hrow'_lt : row'.val < l * k := by
        rw [sudokuBlockEquiv_apply_eq]
        exact lt_of_lt_of_le (by rw [Nat.add_one_mul]; exact Nat.add_lt_add_left x'.2 _)
          (Nat.mul_le_mul_right k i'.2)
      have hcv : col.val = p.2.1 := by rw [sudokuBlockEquiv_apply_eq]; simp [z]
      have hdiv' : row'.val / k = i'.1 := by
        rw [← sudokuBlockIdx_val, sudokuBlockIdx_sudokuBlockEquiv]
      have hR_eq : caseAMatrix k l r hl hlpos bot row' col = some (cellT p) := by
        simp only [caseAMatrix, Matrix.of_apply, hrow'_lt, ↓reduceDIte, hcv, p.2.2]
        have h1 : (⟨row'.val / k, Nat.div_lt_of_lt_mul (mul_comm l k ▸ hrow'_lt)⟩ : Fin l) = i' :=
          Fin.ext hdiv'
        have h2 : sudokuCellOffset k row' = x' := by simp [row', sudokuCellOffset_sudokuBlockEquiv]
        rw [h1, h2, hx']
      have hrow_eq := hM.col_injective col (hExt row' col _ hR_eq)
      have : l * k + r ≤ (sudokuBlockEquiv k (bl, ⟨r + p.1.1, by omega⟩)).val := by
        rw [sudokuBlockEquiv_apply_eq]; dsimp only [bl]; omega
      omega
    have hdisj_BF : Disjoint B Flow := Finset.disjoint_left.mpr fun s hsB hsF ↦ by
      rcases Finset.mem_image.mp hsB with ⟨p, _, rfl⟩
      have hs_ge : l * k ≤ (bot p.1 p.2).val := by dsimp only [bot]; split_ifs <;> exact hR₂lin_ge _
      have hs_lt := (Finset.mem_filter.mp hsF).2; dsimp only [Function.uncurry] at hs_lt; omega
    have hsum_le : (k - r) * l + r * k + l * k ≤ k ^ 2 := by
      rw [← hT_card, ← hB_card, ← hFlow_card, ← Finset.card_union_of_disjoint hdisj_TB,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_TF, hdisj_BF⟩)]
      simpa [Fintype.card_fin] using Finset.card_le_univ (T ∪ B ∪ Flow)
    have : (k - r) * l + (k - r) * (k - l) = (k - r) * k := by
      rw [← mul_add, Nat.add_sub_cancel' hl.le]
    have : (k - r) * k + r * k = k ^ 2 := by rw [← add_mul, Nat.sub_add_cancel hr.le, sq]
    omega
  · have hlr' : k < l + r := by omega
    let d := k * (l + r - k)
    have hdlk : d < l * k := by
      rw [mul_comm l k]; exact Nat.mul_lt_mul_of_pos_left (by omega) hkpos
    have hdrk : d < r * (k - l) := by
      have hkr_le : k + r ≤ 2 * k := by omega
      have hlt_sq : l * (k + r) < k * k := lt_of_le_of_lt (Nat.mul_le_mul_left l hkr_le)
        (by rw [← mul_assoc, mul_comm l 2]; exact Nat.mul_lt_mul_of_pos_right h2l hkpos)
      have h1 : d + k * k = k * (l + r) := by
        dsimp only [d]; rw [← mul_add, Nat.sub_add_cancel hlr'.le]
      have h2 : r * (k - l) + l * (k + r) = k * (l + r) := by
        calc r * (k - l) + l * (k + r) = (r * l + r * (k - l)) + l * k := by
              rw [mul_add, mul_comm l r]; omega
          _ = k * (l + r) := by rw [h1_mul, ← add_mul, mul_comm _ k, add_comm r l]
      omega
    have hdlr : (k - r) * (k - l) + d = l * r := by
      have h5 : d + k * k = k * l + k * r := by
        dsimp only [d]; rw [← mul_add, Nat.sub_add_cancel hlr'.le, mul_add]
      have := mul_comm r k; have := mul_comm r l; omega
    let coord : Fin r → Fin k → Fin (r * l) ⊕ Fin (r * (k - l)) := fun i j ↦
      if hj : j.1 < l then Sum.inl ⟨i.1 * l + j.1, by
        have h1 : i.1 * l + j.1 < (i.1 + 1) * l := by rw [Nat.add_one_mul]; omega
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right l i.2)⟩
      else Sum.inr ⟨i.1 * (k - l) + (j.1 - l), by
        have h1 : i.1 * (k - l) + (j.1 - l) < (i.1 + 1) * (k - l) := by
          have := j.2; rw [Nat.add_one_mul]; omega
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right (k - l) i.2)⟩
    have hcoord_inj : Function.Injective (Function.uncurry coord) := fun a₁ a₂ ha ↦ by
      dsimp only [Function.uncurry, coord] at ha; split_ifs at ha with ha₁ ha₂
      · have h1 := div_mod_pair_eq hlpos ha₁ ha₂ (congrArg Fin.val (Sum.inl.inj ha))
        exact Prod.ext (Fin.ext h1.1) (Fin.ext h1.2)
      · have := a₁.2.2; have := a₂.2.2
        have h1 := div_mod_pair_eq hkl_pos (by omega : a₁.2.1 - l < k - l)
          (by omega : a₂.2.1 - l < k - l) (congrArg Fin.val (Sum.inr.inj ha))
        exact Prod.ext (Fin.ext h1.1) (Fin.ext (by omega))
    let perm : Fin (r * l) ⊕ Fin (r * (k - l)) → Fin (k * (k - l)) ⊕ Fin d := fun u ↦ match u with
      | Sum.inl p => if hp : p.1 < (k - r) * (k - l) then Sum.inl ⟨r * (k - l) + p.1, by omega⟩
          else Sum.inl ⟨p.1 - (k - r) * (k - l), by
            have := mul_comm r l; have := p.2; omega⟩
      | Sum.inr q => if hq : q.1 < d then Sum.inr ⟨q.1, hq⟩
          else Sum.inl ⟨q.1, by have := q.2; omega⟩
    have hperm_inj : Function.Injective perm := fun u₁ u₂ hu ↦ by
      rcases u₁ with p₁ | q₁ <;> rcases u₂ with p₂ | q₂ <;> dsimp only [perm] at hu
      · by_cases h1 : p₁.1 < (k - r) * (k - l) <;> by_cases h2 : p₂.1 < (k - r) * (k - l) <;>
          simp only [h1, h2, ↓reduceDIte] at hu
        · have hv := congrArg Fin.val (Sum.inl.inj hu); dsimp at hv
          exact congrArg Sum.inl (Fin.ext (by omega))
        · have hv := congrArg Fin.val (Sum.inl.inj hu); dsimp at hv
          have := mul_comm r l; have := p₂.2; omega
        · have hv := congrArg Fin.val (Sum.inl.inj hu); dsimp at hv
          have := mul_comm r l; have := p₁.2; omega
        · have hv := congrArg Fin.val (Sum.inl.inj hu); dsimp at hv
          exact congrArg Sum.inl (Fin.ext (by omega))
      · by_cases h1 : p₁.1 < (k - r) * (k - l) <;> by_cases h2 : q₂.1 < d <;>
          simp only [h1, h2, ↓reduceDIte] at hu
        · exact nomatch hu
        · have hv := congrArg Fin.val (Sum.inl.inj hu); dsimp at hv; have := q₂.2; omega
        · exact nomatch hu
        · have hv := congrArg Fin.val (Sum.inl.inj hu); dsimp at hv
          have := mul_comm r l; have := p₁.2; omega
      · by_cases h1 : q₁.1 < d <;> by_cases h2 : p₂.1 < (k - r) * (k - l) <;>
          simp only [h1, h2, ↓reduceDIte] at hu
        · exact nomatch hu
        · exact nomatch hu
        · have hv := congrArg Fin.val (Sum.inl.inj hu); dsimp at hv; have := q₁.2; omega
        · have hv := congrArg Fin.val (Sum.inl.inj hu); dsimp at hv
          have := mul_comm r l; have := p₂.2; omega
      · by_cases h1 : q₁.1 < d <;> by_cases h2 : q₂.1 < d <;>
          simp only [h1, h2, ↓reduceDIte] at hu
        · have hv := congrArg Fin.val (Sum.inr.inj hu); exact congrArg Sum.inr (Fin.ext hv)
        · exact nomatch hu
        · exact nomatch hu
        · have hv := congrArg Fin.val (Sum.inl.inj hu); exact congrArg Sum.inr (Fin.ext hv)
    let botTag : Fin r → Fin k → Fin (k * (k - l)) ⊕ Fin d := fun i j ↦ perm (coord i j)
    have hbotTag_inj : Function.Injective (Function.uncurry botTag) :=
      fun p₁ p₂ h ↦ hcoord_inj (hperm_inj h)
    let botVal : Fin (k * (k - l)) ⊕ Fin d → Fin (k ^ 2) := fun t ↦ match t with
      | Sum.inl u => R₂lin u
      | Sum.inr v => ⟨v.1, lt_trans v.2 (lt_of_lt_of_le hdlk hlk_sq)⟩
    have hbotVal_inj : Function.Injective botVal := fun t₁ t₂ h ↦ by
      rcases t₁ with u₁ | v₁ <;> rcases t₂ with u₂ | v₂
      · exact congrArg Sum.inl (hR₂lin_inj h)
      · have := hR₂lin_ge u₁
        have hlt : (R₂lin u₁).val < l * k := by
          change (botVal (Sum.inl u₁)).val < l * k; rw [h]; exact lt_trans v₂.2 hdlk
        omega
      · have := hR₂lin_ge u₂
        have hlt : (R₂lin u₂).val < l * k := by
          change (botVal (Sum.inl u₂)).val < l * k; rw [← h]; exact lt_trans v₁.2 hdlk
        omega
      · exact congrArg Sum.inr (Fin.ext (Fin.mk.inj h))
    let bot : Fin r → Fin k → Fin (k ^ 2) := fun i j ↦ botVal (botTag i j)
    let R := caseAMatrix k l r hl hlpos bot
    have hR_rect := isPartialSudokuRectangle_case_a_top hl hr hlpos h2l bot
      (hbotVal_inj.comp hbotTag_inj)
      (fun i j ↦ by
        dsimp only [bot, botTag, coord, perm]; simp only [j.2, ↓reduceDIte]
        split_ifs <;> exact hR₂lin_ge _)
      (fun i j ↦ by
        dsimp only [bot, botTag, coord, perm]
        simp only [show ¬ l + j.1 < l by omega, ↓reduceDIte]
        split_ifs with hq
        · exact Or.inl (lt_trans hq hdlk)
        · refine Or.inr ?_; dsimp only [botVal, R₂lin]; congr 1
          · apply Fin.ext
            simp [Nat.mul_comm i.1 (k - l), Nat.mul_add_div hkl_pos, Nat.div_eq_of_lt j.2]
          · apply Fin.ext; simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2])
    refine ⟨R, hR_rect, ?_⟩
    rintro ⟨M, hM, hExt⟩
    let row_star := sudokuBlockEquiv k (bl, ⟨r, hr⟩)
    let col_zero : Fin (k ^ 2) := sudokuBlockEquiv k (z, z)
    have hcol0_val : col_zero.val = 0 := by rw [sudokuBlockEquiv_apply_eq]; simp [z]
    let s := M row_star col_zero
    by_cases hslt : s.val < l * k
    · obtain ⟨i', x', hx'⟩ := hR1_hit ⟨0, hlpos⟩ s hslt
      let row' := sudokuBlockEquiv k (⟨i'.1, lt_trans i'.2 hl⟩, x')
      have hrow'_lt : row'.val < l * k := by
        rw [sudokuBlockEquiv_apply_eq]
        exact lt_of_lt_of_le (by rw [Nat.add_one_mul]; exact Nat.add_lt_add_left x'.2 _)
          (Nat.mul_le_mul_right k i'.2)
      have hdiv' : row'.val / k = i'.1 := by
        rw [← sudokuBlockIdx_val, sudokuBlockIdx_sudokuBlockEquiv]
      have hR_eq : R row' col_zero = some s := by
        simp only [R, caseAMatrix, Matrix.of_apply, hrow'_lt, ↓reduceDIte, hcol0_val, hlpos]
        have h1 : (⟨row'.val / k, Nat.div_lt_of_lt_mul (mul_comm l k ▸ hrow'_lt)⟩ : Fin l) = i' :=
          Fin.ext hdiv'
        have h2 : sudokuCellOffset k row' = x' := by simp [row', sudokuCellOffset_sudokuBlockEquiv]
        rw [h1, h2, hx']
      have hrow_eq := hM.col_injective col_zero (hExt row' col_zero s hR_eq)
      have : l * k + r ≤ row_star.val := by rw [sudokuBlockEquiv_apply_eq]
      omega
    · obtain ⟨u₀, hs_val⟩ := hR₂lin_surj s (by omega)
      have hu₀_lt : u₀.1 < (k - r) * (k - l) + r * (k - l) := by rw [h2_mul]; exact u₀.2
      have hplace : ∃ (i₁ : Fin r) (j₁ : Fin k), botTag i₁ j₁ = Sum.inl u₀ := by
        by_cases hu_ge : r * (k - l) ≤ u₀.1
        · let p := u₀.1 - r * (k - l)
          have hp_lt : p < r * l := by
            have : (k - r) * (k - l) ≤ r * l := by rw [mul_comm r l, ← hdlr]; omega
            omega
          refine ⟨⟨p / l, Nat.div_lt_of_lt_mul (mul_comm l r ▸ hp_lt)⟩,
            ⟨p % l, lt_trans (Nat.mod_lt _ hlpos) hl⟩, ?_⟩
          have hdiv_eq : (p / l) * l + p % l = p := by rw [mul_comm (p / l) l, Nat.div_add_mod]
          dsimp only [botTag, coord, perm]
          simp only [Nat.mod_lt _ hlpos, ↓reduceDIte, hdiv_eq,
            show p < (k - r) * (k - l) by omega]
          exact congrArg Sum.inl (Fin.ext (by dsimp only [p]; omega))
        · by_cases hud : u₀.1 < d
          · let p := (k - r) * (k - l) + u₀.1
            have hp_lt : p < r * l := by rw [mul_comm r l, ← hdlr]; omega
            refine ⟨⟨p / l, Nat.div_lt_of_lt_mul (mul_comm l r ▸ hp_lt)⟩,
              ⟨p % l, lt_trans (Nat.mod_lt _ hlpos) hl⟩, ?_⟩
            have hdiv_eq : (p / l) * l + p % l = p := by rw [mul_comm (p / l) l, Nat.div_add_mod]
            dsimp only [botTag, coord, perm]
            simp only [Nat.mod_lt _ hlpos, ↓reduceDIte, hdiv_eq,
              show ¬ p < (k - r) * (k - l) by omega]
            exact congrArg Sum.inl (Fin.ext (by dsimp only [p]; omega))
          · refine ⟨⟨u₀.1 / (k - l), Nat.div_lt_of_lt_mul (mul_comm (k - l) r ▸ (by omega))⟩,
              ⟨l + u₀.1 % (k - l), by have := Nat.mod_lt u₀.1 hkl_pos; omega⟩, ?_⟩
            have hdiv_eq : (u₀.1 / (k - l)) * (k - l) + u₀.1 % (k - l) = u₀.1 := by
              rw [mul_comm (u₀.1 / (k - l)) (k - l), Nat.div_add_mod]
            dsimp only [botTag, coord, perm]
            simp only [show ¬ l + u₀.1 % (k - l) < l by omega, ↓reduceDIte,
              Nat.add_sub_cancel_left, hdiv_eq, show ¬ u₀.1 < d by omega]
      obtain ⟨i₁, j₁, hbot_eq⟩ := hplace
      have hR_eq : R (sudokuBlockEquiv k (bl, ⟨i₁.1, lt_trans i₁.2 hr⟩))
          (sudokuBlockEquiv k (z, j₁)) = some s := by
        have hr_val : (sudokuBlockEquiv k (bl, ⟨i₁.1, lt_trans i₁.2 hr⟩)).val = l * k + i₁.1 := by
          rw [sudokuBlockEquiv_apply_eq]
        have hrge : ¬ (sudokuBlockEquiv k (bl, ⟨i₁.1, lt_trans i₁.2 hr⟩)).val < l * k := by
          rw [hr_val]; omega
        have hrlt : (sudokuBlockEquiv k (bl, ⟨i₁.1, lt_trans i₁.2 hr⟩)).val < l * k + r := by
          rw [hr_val]; exact Nat.add_lt_add_left i₁.2 _
        have hcv : (sudokuBlockEquiv k (z, j₁)).val = j₁.1 := by
          rw [sudokuBlockEquiv_apply_eq]; simp [z]
        simp only [R, caseAMatrix, Matrix.of_apply, hrge, ↓reduceDIte, hrlt, hcv, j₁.2, and_self]
        have hrow_i₁ : (⟨(sudokuBlockEquiv k (bl, ⟨i₁.1, lt_trans i₁.2 hr⟩)).val - l * k,
            by omega⟩ : Fin r) = i₁ :=
          Fin.ext (by dsimp only; rw [hr_val]; omega)
        have hbot_s : bot i₁ j₁ = s := by dsimp only [bot]; rw [hbot_eq]; exact hs_val
        rw [hrow_i₁, hbot_s]
      have hMeq := hExt (sudokuBlockEquiv k (bl, ⟨i₁.1, lt_trans i₁.2 hr⟩))
        (sudokuBlockEquiv k (z, j₁)) s hR_eq
      have hp_eq := @IsSudokuMatrixFinSq.subblock_injective _ M hM bl z
        (⟨i₁.1, lt_trans i₁.2 hr⟩, j₁) (⟨r, hr⟩, z) hMeq
      have : i₁.1 = r := congrArg (fun u : Fin k × Fin k ↦ u.1.1) hp_eq
      omega


end PerturbationAndCaseA

end Papers.arxiv_1704_08136
