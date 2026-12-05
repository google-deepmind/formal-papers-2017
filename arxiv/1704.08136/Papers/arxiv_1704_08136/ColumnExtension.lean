module

public import Papers.arxiv_1704_08136.ColumnBlockStep

import TauCeti.Combinatorics.Graph.Matching.EdgeColoring

/-!
# Column Extension and Block Rectangle Constructions for Sudoku Rectangles

Formalization of the full-column extension theorem (via Kőnig bipartite edge-coloring) and the
cyclic Latin block rectangle construction from Section 3 of Mohammad Mahdian and Ebadollah S.
Mahmoodian, *Sudoku Rectangle Completion* (`arXiv:1704.08136v1`).

## Main declarations

- `Papers.arxiv_1704_08136.exists_isPartialSudokuRectangle_fullCols`: extending any
  `(m, k, k²)`-Sudoku rectangle (`m ≤ k²`) to an `(m, k², k²)`-Sudoku rectangle.
- `Papers.arxiv_1704_08136.latinBlockRect`,
  `Papers.arxiv_1704_08136.isPartialSudokuRectangle_latinBlockRect`,
  `Papers.arxiv_1704_08136.exists_isPartialSudokuRectangle_of_card_eq`: cyclic block constructor
  for `(ak, b, k²)` partial Sudoku rectangles over a prescribed symbol set of cardinality
  `k * max a b`.

## Source correspondence

Corresponds to Section 3 of `main.tex` (`arXiv:1704.08136v1`):
- Lemma 1: `Papers.arxiv_1704_08136.exists_isPartialSudokuRectangle_fullCols`.
- Lemma 2: `Papers.arxiv_1704_08136.latinBlockRect`,
  `Papers.arxiv_1704_08136.isPartialSudokuRectangle_latinBlockRect`,
  `Papers.arxiv_1704_08136.exists_isPartialSudokuRectangle_of_card_eq`.
-/

@[expose] public section

namespace Papers.arxiv_1704_08136

open Matrix
open scoped Graph

section FullColumnExtension

private lemma mod_add_left_cancel {n a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n)
    (h : (a + b) % n = (a + c) % n) : b = c := by
  have hmod : ∀ x < n, (a + x) % n = if a + x < n then a + x else a + x - n := fun x hx ↦ by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hmod b hb, hmod c hc] at h; split_ifs at h <;> omega

private lemma mod_add_right_cancel {n a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n)
    (h : (a + c) % n = (b + c) % n) : a = b := by
  rw [Nat.add_comm a c, Nat.add_comm b c] at h; exact mod_add_left_cancel hc ha hb h

private lemma step_extend_colBlock {k a b : ℕ} (ha : a ≤ k) (hb : b < k)
    {P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hP : RowBlockPartial a b P) :
    ∃ P' : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))),
      RowBlockPartial a (b + 1) P' ∧ ∀ r c : Fin (k ^ 2), c.val < b * k → P' r c = P r c := by
  classical
  choose assign hnot_P huniq_x hcard_x using
    fun i : Fin a ↦ step_extend_colBlock_rowAssign ha hb hP i
  let rel : (Fin a × Fin k) → Fin (k ^ 2) → Prop := fun p s ↦ s ∈ assign p.1 p.2
  let H := bipSumGraph rel
  have hH_bip : H.IsBipartition (bipLeftPart rel) (bipRightPart rel) :=
    bipSumGraph_isBipartition rel
  have : Finite E(H) := Subtype.finite
  have hdeg : ∀ u ∈ V(H), H.incidenceCount u ≤ k := by
    rintro (p | s) _
    · rw [Graph.incidenceCount_def]
      have hset : H.incidenceSet (Sum.inl p) =
          (fun s : Fin (k ^ 2) ↦ (p, s)) '' (assign p.1 p.2 : Set (Fin (k ^ 2))) := by
        ext ⟨q, s⟩; rw [Graph.mem_incidenceSet, bipSumGraph_inc_inl_iff]
        simp only [Set.mem_image, Finset.mem_coe, Prod.mk.injEq]
        exact ⟨fun ⟨hrel, hq⟩ ↦ ⟨s, hq ▸ hrel, hq.symm, rfl⟩,
          fun ⟨s', hs', hq, hs⟩ ↦ ⟨hq ▸ hs ▸ hs', hq.symm⟩⟩
      rw [hset, Set.ncard_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
        Set.ncard_coe_finset, hcard_x p.1 p.2]
    · rw [Graph.incidenceCount_def]
      have hset : H.incidenceSet (Sum.inr s) =
          (fun i : Fin a ↦ ((i, (huniq_x i s).choose), s)) '' Set.univ := by
        ext ⟨q, s'⟩; rw [Graph.mem_incidenceSet, bipSumGraph_inc_inr_iff]
        constructor
        · rintro ⟨hrel, rfl⟩
          refine ⟨q.1, Set.mem_univ _, ?_⟩
          have hq : q.2 = (huniq_x q.1 s').choose := (huniq_x q.1 s').choose_spec.2 q.2 hrel
          exact Prod.ext (Prod.ext rfl hq.symm) rfl
        · rintro ⟨i, _, hq⟩
          have hq' : q = (i, (huniq_x i s).choose) := (Prod.mk.inj hq).1.symm
          have hs' : s = s' := (Prod.mk.inj hq).2
          subst hs'; exact ⟨hq' ▸ (huniq_x i s).choose_spec.1, rfl⟩
      rw [hset, Set.ncard_image_of_injective _ (fun _ _ h ↦ congrArg (fun u ↦ u.1.1) h),
        Set.ncard_univ, Nat.card_fin]
      exact ha
  obtain ⟨col⟩ := hH_bip.nonempty_edgeColoring_iff_forall_incidenceCount_le.mpr hdeg
  have hcol_surj : ∀ i : Fin a, ∀ x : Fin k, ∀ y : Fin k,
      ∃! s : Fin (k ^ 2), ∃ h : s ∈ assign i x, col ⟨((i, x), s), h⟩ = y := by
    intro i x y
    let S := assign i x
    let f : S → Fin k := fun s ↦ col ⟨((i, x), s.1), s.2⟩
    have hf_inj : Function.Injective f := fun s₁ s₂ hcol ↦ by
      by_contra hne
      have he_ne : (⟨((i, x), s₁.1), s₁.2⟩ : E(H)) ≠ ⟨((i, x), s₂.1), s₂.2⟩ :=
        fun he ↦ hne (Subtype.ext (congrArg (fun u : E(H) ↦ u.1.2) he))
      exact col.ne_of_inc he_ne
        ((bipSumGraph_inc_inl_iff rel (i, x) ((i, x), s₁.1)).mpr ⟨s₁.2, rfl⟩)
        ((bipSumGraph_inc_inl_iff rel (i, x) ((i, x), s₂.1)).mpr ⟨s₂.2, rfl⟩) hcol
    have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by rw [Fintype.card_coe, Fintype.card_fin]; exact hcard_x i x⟩
    obtain ⟨s₀, hs₀⟩ := hf_bij.surjective y
    exact ⟨s₀.1, ⟨s₀.2, hs₀⟩, fun s' ⟨hs', hcol'⟩ ↦
      congrArg Subtype.val (@hf_inj ⟨s', hs'⟩ s₀ (hcol'.trans hs₀.symm))⟩
  let pick : Fin a → Fin k → Fin k → Fin (k ^ 2) := fun i x y ↦ (hcol_surj i x y).choose
  have hpick_assign : ∀ i x y, pick i x y ∈ assign i x :=
    fun i x y ↦ (hcol_surj i x y).choose_spec.1.1
  have hpick_col : ∀ i x y, col ⟨((i, x), pick i x y), hpick_assign i x y⟩ = y :=
    fun i x y ↦ (hcol_surj i x y).choose_spec.1.2
  let P' : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) := Matrix.of fun row c ↦
    if c.val < b * k then P row c
    else if hrc : row.val < a * k ∧ c.val < (b + 1) * k then
      some (pick ⟨row.val / k, Nat.div_lt_of_lt_mul (mul_comm a k ▸ hrc.1)⟩
        (sudokuCellOffset k row) (sudokuCellOffset k c))
    else none
  have hP'_lt : ∀ {row c : Fin (k ^ 2)}, c.val < b * k → P' row c = P row c :=
    fun {row c} hc ↦ by simp [P', hc]
  have hP'_block : ∀ {row c : Fin (k ^ 2)}, row.val < a * k → b * k ≤ c.val → c.val < (b + 1) * k →
      ∀ (hi : row.val / k < a),
      P' row c = some (pick ⟨row.val / k, hi⟩ (sudokuCellOffset k row) (sudokuCellOffset k c)) :=
    fun {row c} hrow hc1 hc2 hi ↦ by
      have hnot : ¬ c.val < b * k := by omega
      simp [P', hnot, hrow, hc2]
  refine ⟨P', ?_, fun row c hc ↦ hP'_lt hc⟩
  refine ⟨ha, hb, fun row c ↦ ?_, fun row c₁ c₂ s h₁ h₂ ↦ ?_,
    fun b₁ b₂ p₁ p₂ s h₁ h₂ ↦ ?_, fun c r₁ r₂ s hc h₁ h₂ ↦ ?_⟩
  · by_cases hcb : c.val < b * k
    · rw [hP'_lt hcb, hP.supp]
      exact ⟨fun ⟨hr, _⟩ ↦ ⟨hr, by rw [Nat.add_one_mul]; omega⟩, fun ⟨hr, _⟩ ↦ ⟨hr, hcb⟩⟩
    · simp only [P', Matrix.of_apply, hcb, ↓reduceIte]; split_ifs with hrc <;> simp [hrc]
  · have hcross : ∀ {c₀ c₁' : Fin (k ^ 2)}, c₀.val < b * k → ¬ c₁'.val < b * k →
        P' row c₀ = some s → P' row c₁' = some s → False := fun {c₀ c₁'} hc₀ hc₁' h₀ h₁' ↦ by
      rw [hP'_lt hc₀] at h₀
      have hr : row.val < a * k := ((hP.supp _ _).mp (by rw [h₀]; rfl)).1
      have hcb₁ : c₁'.val < (b + 1) * k := by
        simp only [P', Matrix.of_apply, hc₁', ↓reduceIte] at h₁'
        split_ifs at h₁' with hrc; exact hrc.2
      have hi : row.val / k < a := Nat.div_lt_of_lt_mul (mul_comm a k ▸ hr)
      rw [hP'_block hr (by omega) hcb₁ hi] at h₁'
      have hrow_eq : sudokuBlockEquiv k (⟨(⟨row.val / k, hi⟩ : Fin a).1,
          lt_of_lt_of_le hi ha⟩, sudokuCellOffset k row) = row := by
        have hbi : (⟨(⟨row.val / k, hi⟩ : Fin a).1, lt_of_lt_of_le hi ha⟩ : Fin k) =
            sudokuBlockIdx k row := Fin.ext (by rw [sudokuBlockIdx_val])
        rw [hbi]; exact sudokuBlockEquiv_blockIdx_cellOffset k row
      exact absurd h₀ (hrow_eq ▸ hnot_P ⟨row.val / k, hi⟩ (sudokuCellOffset k row) s
        (Option.some.inj h₁' ▸ hpick_assign _ _ _) c₀)
    by_cases hc₁ : c₁.val < b * k <;> by_cases hc₂ : c₂.val < b * k
    · rw [hP'_lt hc₁] at h₁; rw [hP'_lt hc₂] at h₂; exact hP.row_inj row c₁ c₂ s h₁ h₂
    · exact absurd h₂ (fun h₂' ↦ hcross hc₁ hc₂ h₁ h₂')
    · exact absurd h₁ (fun h₁' ↦ hcross hc₂ hc₁ h₂ h₁')
    · have hrc₁ : row.val < a * k ∧ c₁.val < (b + 1) * k := by
        simp only [P', Matrix.of_apply, hc₁, ↓reduceIte] at h₁; split_ifs at h₁ with hrc; exact hrc
      have hrc₂ : row.val < a * k ∧ c₂.val < (b + 1) * k := by
        simp only [P', Matrix.of_apply, hc₂, ↓reduceIte] at h₂; split_ifs at h₂ with hrc; exact hrc
      have hi : row.val / k < a := Nat.div_lt_of_lt_mul (mul_comm a k ▸ hrc₁.1)
      rw [hP'_block hrc₁.1 (by omega) hrc₁.2 hi] at h₁
      rw [hP'_block hrc₂.1 (by omega) hrc₂.2 hi] at h₂
      have hy_eq : sudokuCellOffset k c₁ = sudokuCellOffset k c₂ := by
        have hc1 := hpick_col ⟨row.val / k, hi⟩ (sudokuCellOffset k row) (sudokuCellOffset k c₁)
        have hc2 := hpick_col ⟨row.val / k, hi⟩ (sudokuCellOffset k row) (sudokuCellOffset k c₂)
        rw [← hc1, ← hc2]; congr 1
        exact Subtype.ext (Prod.ext rfl ((Option.some.inj h₁).trans (Option.some.inj h₂).symm))
      have hb₁ : sudokuBlockIdx k c₁ = ⟨b, hb⟩ :=
        Fin.ext (blockIdx_eq_of_val_lt (b := b) (by omega) hrc₁.2)
      have hb₂ : sudokuBlockIdx k c₂ = ⟨b, hb⟩ :=
        Fin.ext (blockIdx_eq_of_val_lt (b := b) (by omega) hrc₂.2)
      rw [← sudokuBlockEquiv_blockIdx_cellOffset k c₁, ← sudokuBlockEquiv_blockIdx_cellOffset k c₂,
        hb₁, hb₂, hy_eq]
  · by_cases hb₂_lt : b₂.val < b
    · have hc₁ : (sudokuBlockEquiv k (b₂, p₁.2)).val < b * k := by
        rw [sudokuBlockEquiv_apply_eq]
        have h1 : b₂.1 * k + p₁.2.1 < (b₂.1 + 1) * k := by
          rw [Nat.add_one_mul]; exact Nat.add_lt_add_left p₁.2.2 _
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right k hb₂_lt)
      have hc₂ : (sudokuBlockEquiv k (b₂, p₂.2)).val < b * k := by
        rw [sudokuBlockEquiv_apply_eq]
        have h1 : b₂.1 * k + p₂.2.1 < (b₂.1 + 1) * k := by
          rw [Nat.add_one_mul]; exact Nat.add_lt_add_left p₂.2.2 _
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right k hb₂_lt)
      rw [hP'_lt hc₁] at h₁; rw [hP'_lt hc₂] at h₂; exact hP.blk_inj b₁ b₂ p₁ p₂ s h₁ h₂
    · have hb₂_eq : b₂.val = b := by
        have hc₁ : (sudokuBlockEquiv k (b₂, p₁.2)).val < (b + 1) * k := by
          simp only [P', Matrix.of_apply] at h₁
          split_ifs at h₁ with hc hrc
          · rw [Nat.add_one_mul]; omega
          · exact hrc.2
        rw [sudokuBlockEquiv_apply_eq, Nat.add_one_mul] at hc₁
        by_contra! hne; have := Nat.mul_le_mul_right k (by omega : b + 1 ≤ b₂.val)
        rw [Nat.add_one_mul] at this; omega
      have hc₁_ge : b * k ≤ (sudokuBlockEquiv k (b₂, p₁.2)).val := by
        rw [sudokuBlockEquiv_apply_eq, hb₂_eq]; omega
      have hc₂_ge : b * k ≤ (sudokuBlockEquiv k (b₂, p₂.2)).val := by
        rw [sudokuBlockEquiv_apply_eq, hb₂_eq]; omega
      have hrc₁ : (sudokuBlockEquiv k (b₁, p₁.1)).val < a * k ∧
          (sudokuBlockEquiv k (b₂, p₁.2)).val < (b + 1) * k := by
        have hnot : ¬ (sudokuBlockEquiv k (b₂, p₁.2)).val < b * k := by omega
        simp only [P', Matrix.of_apply, hnot, ↓reduceIte] at h₁; split_ifs at h₁ with hrc; exact hrc
      have hrc₂ : (sudokuBlockEquiv k (b₁, p₂.1)).val < a * k ∧
          (sudokuBlockEquiv k (b₂, p₂.2)).val < (b + 1) * k := by
        have hnot : ¬ (sudokuBlockEquiv k (b₂, p₂.2)).val < b * k := by omega
        simp only [P', Matrix.of_apply, hnot, ↓reduceIte] at h₂; split_ifs at h₂ with hrc; exact hrc
      have hb₁_lt : b₁.val < a := by
        rw [sudokuBlockEquiv_apply_eq] at hrc₁
        by_contra! hge; have := Nat.mul_le_mul_right k hge; omega
      have hi₁ : (sudokuBlockEquiv k (b₁, p₁.1)).val / k = b₁.val := by
        rw [← sudokuBlockIdx_val, sudokuBlockIdx_sudokuBlockEquiv]
      have hi₂ : (sudokuBlockEquiv k (b₁, p₂.1)).val / k = b₁.val := by
        rw [← sudokuBlockIdx_val, sudokuBlockIdx_sudokuBlockEquiv]
      rw [hP'_block hrc₁.1 hc₁_ge hrc₁.2 (by rw [hi₁]; exact hb₁_lt)] at h₁
      rw [hP'_block hrc₂.1 hc₂_ge hrc₂.2 (by rw [hi₂]; exact hb₁_lt)] at h₂
      simp only [sudokuCellOffset_sudokuBlockEquiv] at h₁ h₂
      have hs₁ := (Option.some.inj h₁).symm
      have hs₂ := (Option.some.inj h₂).symm
      have hi_eq1 : (⟨(sudokuBlockEquiv k (b₁, p₁.1)).val / k, by rw [hi₁]; exact hb₁_lt⟩ : Fin a) =
          ⟨b₁.val, hb₁_lt⟩ := Fin.ext hi₁
      have hi_eq2 : (⟨(sudokuBlockEquiv k (b₁, p₂.1)).val / k, by rw [hi₂]; exact hb₁_lt⟩ : Fin a) =
          ⟨b₁.val, hb₁_lt⟩ := Fin.ext hi₂
      rw [hi_eq1] at hs₁ h₁; rw [hi_eq2] at hs₂ h₂
      have hp1 : p₁.1 = p₂.1 := (huniq_x ⟨b₁.val, hb₁_lt⟩ s).unique
        (hs₁ ▸ hpick_assign _ _ _) (hs₂ ▸ hpick_assign _ _ _)
      have hp2 : p₁.2 = p₂.2 := by
        have hc1 := hpick_col ⟨b₁.val, hb₁_lt⟩ p₁.1 p₁.2
        have hc2 := hpick_col ⟨b₁.val, hb₁_lt⟩ p₂.1 p₂.2
        rw [← hc1, ← hc2]; congr 1
        refine Subtype.ext (Prod.ext (Prod.ext rfl hp1)
          ((Option.some.inj h₁).trans (Option.some.inj h₂).symm))
      exact Prod.ext hp1 hp2
  · by_cases hcb : c.val < b * k
    · rw [hP'_lt hcb] at h₁ h₂; exact hP.col_inj_tail c r₁ r₂ s hc h₁ h₂
    · have hrc₁ : r₁.val < a * k ∧ c.val < (b + 1) * k := by
        simp only [P', Matrix.of_apply, hcb, ↓reduceIte] at h₁; split_ifs at h₁ with hrc; exact hrc
      have hrc₂ : r₂.val < a * k ∧ c.val < (b + 1) * k := by
        simp only [P', Matrix.of_apply, hcb, ↓reduceIte] at h₂; split_ifs at h₂ with hrc; exact hrc
      have hi₁ : r₁.val / k < a := Nat.div_lt_of_lt_mul (mul_comm a k ▸ hrc₁.1)
      have hi₂ : r₂.val / k < a := Nat.div_lt_of_lt_mul (mul_comm a k ▸ hrc₂.1)
      rw [hP'_block hrc₁.1 (by omega) hrc₁.2 hi₁] at h₁
      rw [hP'_block hrc₂.1 (by omega) hrc₂.2 hi₂] at h₂
      let i₁ : Fin a := ⟨r₁.val / k, hi₁⟩
      let i₂ : Fin a := ⟨r₂.val / k, hi₂⟩
      let x₁ := sudokuCellOffset k r₁
      let x₂ := sudokuCellOffset k r₂
      let y := sudokuCellOffset k c
      have hs₁ := Option.some.inj h₁
      have hs₂ := Option.some.inj h₂
      have he_eq : (⟨((i₁, x₁), s), hs₁ ▸ hpick_assign i₁ x₁ y⟩ : E(H)) =
          ⟨((i₂, x₂), s), hs₂ ▸ hpick_assign i₂ x₂ y⟩ := by
        by_contra hne
        have hcol1 : col ⟨((i₁, x₁), s), hs₁ ▸ hpick_assign i₁ x₁ y⟩ = y := by
          have := hpick_col i₁ x₁ y; convert this using 2; exact Subtype.ext (Prod.ext rfl hs₁.symm)
        have hcol2 : col ⟨((i₂, x₂), s), hs₂ ▸ hpick_assign i₂ x₂ y⟩ = y := by
          have := hpick_col i₂ x₂ y; convert this using 2; exact Subtype.ext (Prod.ext rfl hs₂.symm)
        exact col.ne_of_inc hne
          ((bipSumGraph_inc_inr_iff rel s _).mpr ⟨hs₁ ▸ hpick_assign i₁ x₁ y, rfl⟩)
          ((bipSumGraph_inc_inr_iff rel s _).mpr ⟨hs₂ ▸ hpick_assign i₂ x₂ y, rfl⟩)
          (hcol1.trans hcol2.symm)
      have hbi : sudokuBlockIdx k r₁ = sudokuBlockIdx k r₂ := Fin.ext
        (by rw [sudokuBlockIdx_val, sudokuBlockIdx_val]
            exact congrArg (fun e : E(H) ↦ e.1.1.1.1) he_eq)
      have hx_eq : sudokuCellOffset k r₁ = sudokuCellOffset k r₂ :=
        congrArg (fun e : E(H) ↦ e.1.1.2) he_eq
      rw [← sudokuBlockEquiv_blockIdx_cellOffset k r₁, ← sudokuBlockEquiv_blockIdx_cellOffset k r₂,
        hbi, hx_eq]

/-- **Lemma 1**: every `(m, k, k²)`-Sudoku rectangle with `m ≤ k²`
extends to an `(m, k², k²)`-Sudoku rectangle. -/
theorem exists_isPartialSudokuRectangle_fullCols {k m : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle m k R) (hm : m ≤ k ^ 2) :
    ∃ R' : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))),
      IsPartialSudokuRectangle m (k ^ 2) R' ∧
        PartialRefines (fun r c ↦ R r c) (fun r c ↦ R' r c) := by
  by_cases hk1 : k ≤ 1
  · have hkq : k = k ^ 2 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl <;> norm_num
    refine ⟨R, ?_, PartialRefines.refl _⟩; rwa [← hkq]
  · have hk2 : 2 ≤ k := by omega
    let a := if m % k = 0 then m / k else m / k + 1
    obtain ⟨R₀, hR₀, hma, hR₀_eq⟩ := pad_first_colBlock hk2 hm hR
    have hiter : ∀ b : ℕ, 1 ≤ b → b ≤ k →
        ∃ P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))),
          RowBlockPartial a b P ∧ ∀ r c : Fin (k ^ 2), c.val < k → P r c = R₀ r c := by
      intro b hb1 hbk
      induction b, hb1 using Nat.le_induction with
      | base => exact ⟨R₀, hR₀, fun _ _ _ ↦ rfl⟩
      | succ b hb1 ih =>
        obtain ⟨P, hP, hP_eq⟩ := ih (Nat.le_of_succ_le hbk)
        obtain ⟨P', hP', hP'_eq⟩ := step_extend_colBlock hP.ha hbk hP
        exact ⟨P', hP', fun r c hc ↦
          (hP'_eq r c (lt_of_lt_of_le hc (Nat.le_mul_of_pos_left k hb1))).trans (hP_eq r c hc)⟩
    obtain ⟨P, hP, hP_eq⟩ := hiter k (by omega) (le_refl k)
    let R' : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) := Matrix.of fun r c ↦
      if r.val < m then P r c else none
    have hR'_lt : ∀ {r c : Fin (k ^ 2)}, r.val < m → R' r c = P r c :=
      fun hr ↦ by simp [R', hr]
    refine ⟨R', isPartialSudokuRectangle_iff.mpr ⟨hm, le_refl _, isPartialSudokuSquare_of_parts
        (fun r c₁ c₂ s h₁ h₂ ↦ by
          by_cases hr : r.val < m
          · rw [hR'_lt hr] at h₁ h₂; exact hP.row_inj r c₁ c₂ s h₁ h₂
          · simp [R', hr] at h₁)
        (fun c r₁ r₂ s h₁ h₂ ↦ by
          by_cases hr₁ : r₁.val < m <;> by_cases hr₂ : r₂.val < m
          · rw [hR'_lt hr₁] at h₁; rw [hR'_lt hr₂] at h₂
            by_cases hc : c.val < k
            · rw [hP_eq r₁ c hc, hR₀_eq r₁ c hr₁ hc] at h₁
              rw [hP_eq r₂ c hc, hR₀_eq r₂ c hr₂ hc] at h₂
              exact hR.isPartialSudokuSquare.col_inj h₁ h₂
            · exact hP.col_inj_tail c r₁ r₂ s (by omega) h₁ h₂
          · simp [R', hr₂] at h₂
          · simp [R', hr₁] at h₁
          · simp [R', hr₁] at h₁)
        (fun b₁ b₂ p₁ p₂ s h₁ h₂ ↦ by
          by_cases hr₁ : (sudokuBlockEquiv k (b₁, p₁.1)).val < m <;>
              by_cases hr₂ : (sudokuBlockEquiv k (b₁, p₂.1)).val < m
          · rw [hR'_lt hr₁] at h₁; rw [hR'_lt hr₂] at h₂; exact hP.blk_inj b₁ b₂ p₁ p₂ s h₁ h₂
          · simp only [R', Matrix.of_apply, hr₂, ↓reduceIte] at h₂; exact nomatch h₂
          · simp only [R', Matrix.of_apply, hr₁, ↓reduceIte] at h₁; exact nomatch h₁
          · simp only [R', Matrix.of_apply, hr₁, ↓reduceIte] at h₁; exact nomatch h₁),
        fun r c ↦ by
          by_cases hr : r.val < m
          · rw [hR'_lt hr, hP.supp]
            exact ⟨fun ⟨_, hc⟩ ↦ ⟨hr, by rwa [← sq] at hc⟩,
              fun ⟨_, hc⟩ ↦ ⟨lt_of_lt_of_le hr hma, by rwa [← sq]⟩⟩
          · simp [R', hr]⟩,
      fun r c s h ↦ by
        dsimp only at h ⊢
        have hrc := (hR.isSome_iff r c).mp (by rw [h]; rfl)
        rw [hR'_lt hrc.1, hP_eq r c hrc.2, hR₀_eq r c hrc.1 hrc.2]; exact h⟩

end FullColumnExtension

section BlockRectangleLemma

/-- Explicit cyclic block construction for an `(a * k, b, k²)`-Sudoku rectangle from an injective
family `B : Fin (max a b) → Fin k → Fin (k ^ 2)` of `max a b` disjoint symbol blocks of size
`k`. -/
def latinBlockRect (k a b : ℕ) (B : Fin (max a b) → Fin k → Fin (k ^ 2)) :
    Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) :=
  Matrix.of fun r col ↦
    if hr : r.val < a * k ∧ col.val < b then
      some (B ⟨(r.val / k + col.val) % max a b,
        Nat.mod_lt _ (lt_of_lt_of_le (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hr)
          (le_max_left a b))⟩ (sudokuCellOffset k r))
    else none

lemma latinBlockRect_def (k a b : ℕ) (B : Fin (max a b) → Fin k → Fin (k ^ 2)) :
    latinBlockRect k a b B = Matrix.of fun r col ↦
      if hr : r.val < a * k ∧ col.val < b then
        some (B ⟨(r.val / k + col.val) % max a b,
          Nat.mod_lt _ (lt_of_lt_of_le (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hr)
            (le_max_left a b))⟩ (sudokuCellOffset k r))
      else none := rfl

@[simp, grind =]
lemma latinBlockRect_apply (k a b : ℕ) (B : Fin (max a b) → Fin k → Fin (k ^ 2))
    (r col : Fin (k ^ 2)) :
    latinBlockRect k a b B r col =
      if hr : r.val < a * k ∧ col.val < b then
        some (B ⟨(r.val / k + col.val) % max a b,
          Nat.mod_lt _ (lt_of_lt_of_le (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hr)
            (le_max_left a b))⟩ (sudokuCellOffset k r))
      else none := rfl

/-- Evaluates `latinBlockRect` inside row block `i < a` and column `j < b`. -/
lemma latinBlockRect_apply_block {k a b : ℕ} (B : Fin (max a b) → Fin k → Fin (k ^ 2))
    {i j : ℕ} (hi : i < a) (hj : j < b) (ha : a ≤ k) (hb : b ≤ k) (x : Fin k) :
    latinBlockRect k a b B
        (sudokuBlockEquiv k (⟨i, lt_of_lt_of_le hi ha⟩, x))
        ⟨j, lt_of_lt_of_le (lt_of_lt_of_le hj hb) (Nat.le_self_pow (by decide) k)⟩ =
      some (B ⟨(i + j) % max a b, Nat.mod_lt _
        (lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le _) hi) (le_max_left a b))⟩ x) := by
  have hrow : (sudokuBlockEquiv k (⟨i, lt_of_lt_of_le hi ha⟩, x)).val < a * k := by
    rw [sudokuBlockEquiv_apply_eq]
    have h1 : i * k + x.1 < (i + 1) * k := by rw [Nat.add_one_mul]; exact Nat.add_lt_add_left x.2 _
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right k hi)
  have hdiv : (sudokuBlockEquiv k (⟨i, lt_of_lt_of_le hi ha⟩, x)).val / k = i := by
    rw [← sudokuBlockIdx_val, sudokuBlockIdx_sudokuBlockEquiv]
  simp only [latinBlockRect_apply, hrow, hj, and_self, ↓reduceDIte,
    sudokuCellOffset_sudokuBlockEquiv]
  congr 2; exact Fin.ext (by rw [hdiv])

/-- Any entry `some s` in `latinBlockRect k a b B` belongs to the image of `B`. -/
lemma exists_of_latinBlockRect_eq_some {k a b : ℕ} {B : Fin (max a b) → Fin k → Fin (k ^ 2)}
    {r col s : Fin (k ^ 2)} (h : latinBlockRect k a b B r col = some s) :
    ∃ (t : Fin (max a b)) (x : Fin k), B t x = s := by
  simp only [latinBlockRect_apply] at h; split_ifs at h; exact ⟨_, _, Option.some.inj h⟩

/-- `latinBlockRect` yields a valid `(a * k, b, k²)`-Sudoku rectangle whenever `a ≤ k`,
`b ≤ k`, and the block family `B` is jointly injective on `Fin (max a b) × Fin k`. -/
theorem isPartialSudokuRectangle_latinBlockRect {k a b : ℕ} (ha : a ≤ k) (hb : b ≤ k)
    {B : Fin (max a b) → Fin k → Fin (k ^ 2)} (hB : Function.Injective (Function.uncurry B)) :
    IsPartialSudokuRectangle (a * k) b (latinBlockRect k a b B) := by
  refine isPartialSudokuRectangle_iff.mpr
    ⟨by rw [sq]; exact Nat.mul_le_mul_right k ha, hb.trans (Nat.le_self_pow (by decide) k),
      isPartialSudokuSquare_of_parts ?_ ?_ ?_, fun r c ↦ by
        simp only [latinBlockRect_apply]; split_ifs with hrc <;> simp [hrc]⟩
  · intro r c₁ c₂ s h₁ h₂
    simp only [latinBlockRect_apply] at h₁ h₂; split_ifs at h₁ h₂ with hr₁ hr₂
    have heq := @hB (_, _) (_, _) ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
    have hdiv : r.val / k < a := Nat.div_lt_of_lt_mul (mul_comm a k ▸ hr₁.1)
    exact Fin.ext (mod_add_left_cancel (lt_of_lt_of_le hdiv (le_max_left a b))
      (lt_of_lt_of_le hr₁.2 (le_max_right a b)) (lt_of_lt_of_le hr₂.2 (le_max_right a b))
      (congrArg (fun p : Fin (max a b) × Fin k ↦ p.1.1) heq))
  · intro c r₁ r₂ s h₁ h₂
    simp only [latinBlockRect_apply] at h₁ h₂; split_ifs at h₁ h₂ with hr₁ hr₂
    have heq := @hB (_, _) (_, _) ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
    have hdiv_eq := mod_add_right_cancel
      (lt_of_lt_of_le (Nat.div_lt_of_lt_mul (mul_comm a k ▸ hr₁.1)) (le_max_left a b))
      (lt_of_lt_of_le (Nat.div_lt_of_lt_mul (mul_comm a k ▸ hr₂.1)) (le_max_left a b))
      (lt_of_lt_of_le hr₁.2 (le_max_right a b))
      (congrArg (fun p : Fin (max a b) × Fin k ↦ p.1.1) heq)
    have hbi : sudokuBlockIdx k r₁ = sudokuBlockIdx k r₂ :=
      Fin.ext (by rw [sudokuBlockIdx_val, sudokuBlockIdx_val]; exact hdiv_eq)
    have hx : sudokuCellOffset k r₁ = sudokuCellOffset k r₂ :=
      congrArg (fun p : Fin (max a b) × Fin k ↦ p.2) heq
    rw [← sudokuBlockEquiv_blockIdx_cellOffset k r₁, ← sudokuBlockEquiv_blockIdx_cellOffset k r₂,
      hbi, hx]
  · intro b₁ b₂ p₁ p₂ s h₁ h₂
    simp only [latinBlockRect_apply] at h₁ h₂; split_ifs at h₁ h₂ with hr₁ hr₂
    have hb₂ : b₂.val = 0 := by
      have hc := hr₁.2; rw [sudokuBlockEquiv_apply_eq] at hc
      by_contra! hne; have := Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hne); omega
    have hdiv1 : (sudokuBlockEquiv k (b₁, p₁.1)).val / k = b₁.val := by
      rw [← sudokuBlockIdx_val, sudokuBlockIdx_sudokuBlockEquiv]
    have hdiv2 : (sudokuBlockEquiv k (b₁, p₂.1)).val / k = b₁.val := by
      rw [← sudokuBlockIdx_val, sudokuBlockIdx_sudokuBlockEquiv]
    have hc1 : (sudokuBlockEquiv k (b₂, p₁.2)).val = p₁.2.val := by
      rw [sudokuBlockEquiv_apply_eq, hb₂, zero_mul, zero_add]
    have hc2 : (sudokuBlockEquiv k (b₂, p₂.2)).val = p₂.2.val := by
      rw [sudokuBlockEquiv_apply_eq, hb₂, zero_mul, zero_add]
    have heq := @hB (_, _) (_, _) ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
    have ht : (b₁.val + p₁.2.val) % max a b = (b₁.val + p₂.2.val) % max a b := by
      have ht' := congrArg (fun p : Fin (max a b) × Fin k ↦ p.1.1) heq
      dsimp only at ht'; rwa [hdiv1, hdiv2, hc1, hc2] at ht'
    have hb₁_lt : b₁.val < a := by
      have hr1 := hr₁.1; rw [sudokuBlockEquiv_apply_eq] at hr1
      by_contra! hge; have := Nat.mul_le_mul_right k hge; omega
    exact Prod.ext (by simpa using congrArg (fun p : Fin (max a b) × Fin k ↦ p.2) heq)
      (Fin.ext (mod_add_left_cancel (lt_of_lt_of_le hb₁_lt (le_max_left a b))
        (lt_of_lt_of_le (hc1 ▸ hr₁.2) (le_max_right a b))
        (lt_of_lt_of_le (hc2 ▸ hr₂.2) (le_max_right a b)) ht))

/-- **Lemma 2**: for any `a, b ≤ k` and any symbol set `A` of cardinality
`k * max a b`, there exists an `(a * k, b, k²)`-Sudoku rectangle whose entries all belong to
`A`. -/
theorem exists_isPartialSudokuRectangle_of_card_eq {k a b : ℕ} (ha : a ≤ k) (hb : b ≤ k)
    {A : Finset (Fin (k ^ 2))} (hA : A.card = k * max a b) :
    ∃ R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))),
      IsPartialSudokuRectangle (a * k) b R ∧ ∀ r c s, R r c = some s → s ∈ A := by
  classical
  let e : Fin (max a b) × Fin k ≃ A := Fintype.equivOfCardEq (by simp [hA, mul_comm])
  let B : Fin (max a b) → Fin k → Fin (k ^ 2) := fun t x ↦ (e (t, x)).1
  refine ⟨latinBlockRect k a b B,
    isPartialSudokuRectangle_latinBlockRect ha hb (fun _ _ h ↦ e.injective (Subtype.ext h)),
    fun _ _ _ h ↦ ?_⟩
  obtain ⟨t, x, rfl⟩ := exists_of_latinBlockRect_eq_some h
  exact Subtype.coe_prop (e (t, x))

end BlockRectangleLemma

end Papers.arxiv_1704_08136
