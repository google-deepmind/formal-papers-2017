module

public import Papers.arxiv_1704_08136.Defs
public import TauCeti.Combinatorics.Graph.Bipartition

import TauCeti.Combinatorics.Graph.Matching.EdgeColoring

/-!
# Stage 2 Row-Block Completion and Assignment Extraction

Formalization of the full-square completion theorem, the Stage 1 column-to-symbol assignment
predicate `Papers.arxiv_1704_08136.IsRowBlockAssignment`, assignment extraction from completed
Sudoku squares, the bipartite graph helpers used in both stages, and Stage 2 row-block extension
via Kőnig's bipartite edge-coloring theorem
(`Graph.IsBipartition.nonempty_edgeColoring_iff_forall_incidenceCount_le`), from Sections 1 and 2
of Mohammad Mahdian and Ebadollah S. Mahmoodian, *Sudoku Rectangle Completion*
(`arXiv:1704.08136v1`).

## Main declarations

- `Papers.arxiv_1704_08136.IsPartialSudokuRectangle.isSudokuCompletable_sq`: any completely
  filled `(k², k², k²)`-Sudoku rectangle is completable to a flat Sudoku matrix.
- `Papers.arxiv_1704_08136.IsRowBlockAssignment`,
  `Papers.arxiv_1704_08136.stageOneAssignment`,
  `Papers.arxiv_1704_08136.stageOneAssignment_of_isSudokuMatrixFinSq`: Stage 1 column-to-symbol
  assignment predicate and extraction of a valid Stage 1 assignment from any Sudoku completion.
- `Papers.arxiv_1704_08136.bipartiteProdGraph`,
  `Papers.arxiv_1704_08136.bipartiteLeftPart`, `Papers.arxiv_1704_08136.bipartiteRightPart`,
  `Papers.arxiv_1704_08136.bipartiteProdGraph_isBipartition`: bipartite multigraph on `α ⊕ β`
  induced by a relation `E : α → β → Prop` with API lemmas.
- `Papers.arxiv_1704_08136.extendRowBlockOfAssignment`: Stage 2 row-block extension via Kőnig's
  bipartite edge coloring
  (`Graph.IsBipartition.nonempty_edgeColoring_iff_forall_incidenceCount_le`).

## Source correspondence

Corresponds to Section 1 and Section 2 of `main.tex` (`arXiv:1704.08136v1`):
- Stage 1 assignment interface and Stage 2 peeling step via Kőnig edge coloring:
  `Papers.arxiv_1704_08136.IsRowBlockAssignment`,
  `Papers.arxiv_1704_08136.stageOneAssignment_of_isSudokuMatrixFinSq`,
  `Papers.arxiv_1704_08136.extendRowBlockOfAssignment`.
-/

@[expose] public section

namespace Papers.arxiv_1704_08136

open Matrix

section FullCompletionAndAssignment

/-- A completely filled `(k², k², k²)`-Sudoku rectangle induces a flat `k² × k²` Sudoku matrix
extending it, and is therefore completable. -/
theorem IsPartialSudokuRectangle.isSudokuCompletable_sq {k : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle (k ^ 2) (k ^ 2) R) : IsSudokuCompletable R := by
  let M : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2)) :=
    Matrix.of fun r c ↦ (R r c).get ((hR.isSome_iff r c).mpr ⟨r.isLt, c.isLt⟩)
  have hMR : ∀ r c : Fin (k ^ 2), R r c = some (M r c) := fun r c ↦ (Option.some_get _).symm
  refine (isSudokuCompletable_iff).mpr ⟨M, (isSudokuMatrixFinSq_iff).mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · intro r c₁ c₂ h
    exact hR.isPartialSudokuSquare.row_inj (hMR r c₁) ((hMR r c₂).trans (congrArg some h).symm)
  · intro c r₁ r₂ h
    exact hR.isPartialSudokuSquare.col_inj (hMR r₁ c) ((hMR r₂ c).trans (congrArg some h).symm)
  · intro b₁ b₂ p₁ p₂ h
    exact hR.isPartialSudokuSquare.2 b₁ b₂ p₁ p₂ _ (hMR _ _)
      ((hMR _ _).trans (congrArg some h).symm)
  · rw [partialExtends_iff]
    intro r c s hs
    exact Option.some.inj ((hMR r c).symm.trans hs)

/-- In an `(m, k², k²)`-Sudoku rectangle `R`, every column `c` contains exactly `m` symbols. -/
lemma card_col_symbols_eq {k m : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle m (k ^ 2) R) (c : Fin (k ^ 2)) :
    (Finset.univ.filter fun s : Fin (k ^ 2) ↦ ∃ i : Fin (k ^ 2), R i c = some s).card = m := by
  classical
  let filledAt : Fin m → Fin (k ^ 2) := fun i ↦
    (R ⟨i.val, lt_of_lt_of_le i.isLt hR.1⟩ c).get ((hR.isSome_iff _ _).mpr ⟨i.isLt, c.isLt⟩)
  have hfilledAt_eq : ∀ i : Fin m,
      R ⟨i.val, lt_of_lt_of_le i.isLt hR.1⟩ c = some (filledAt i) :=
    fun i ↦ (Option.some_get _).symm
  have hfilledAt_inj : Function.Injective filledAt := fun i₁ i₂ h ↦ by
    have heq := hR.isPartialSudokuSquare.col_inj (hfilledAt_eq i₁)
      ((hfilledAt_eq i₂).trans (congrArg some h).symm)
    exact Fin.ext (congrArg (fun x : Fin (k ^ 2) ↦ x.val) heq)
  have himg : Finset.univ.filter (fun s : Fin (k ^ 2) ↦ ∃ i : Fin (k ^ 2), R i c = some s) =
      Finset.univ.image filledAt := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨i, hi⟩
      have hilt : i.val < m := ((hR.isSome_iff i c).mp (by rw [hi]; rfl)).1
      exact ⟨⟨i.val, hilt⟩, Option.some.inj ((hfilledAt_eq ⟨i.val, hilt⟩).symm.trans hi)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, hfilledAt_eq i⟩
  rw [himg, Finset.card_image_of_injective _ hfilledAt_inj, Finset.card_univ, Fintype.card_fin]

/-- Number of columns in column block `b` whose first `l` row blocks omit symbol `s` equals
`k - l`. -/
lemma card_sdiff_aboveCols_eq {k l r : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle (l * k + r) (k ^ 2) R)
    (b : Fin k) (s : Fin (k ^ 2)) :
    (Finset.univ \ Finset.univ.filter fun j : Fin k ↦
      ∃ i : Fin (k ^ 2), i.val < l * k ∧ R i (sudokuBlockEquiv k (b, j)) = some s).card =
      k - l := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    hR.card_filter_col_block_above b s]

/-- An assignment `assign : Fin (k ^ 2) → Finset (Fin (k ^ 2))` is a valid Stage 1 assignment for
extending an `(l * k + r, k², k²)`-Sudoku rectangle `R` across row block `l` when:
1. each column `c` receives `k - r` symbols;
2. no symbol assigned to column `c` appears in column `c` of `R`;
3. within each column block `b`, the sets assigned to distinct columns `j₁ ≠ j₂` are disjoint;
4. no symbol assigned to a column of block `b` appears in the `r` filled rows of block `(l, b)` in
   `R`. -/
def IsRowBlockAssignment {k : ℕ} (l r : ℕ)
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))))
    (assign : Fin (k ^ 2) → Finset (Fin (k ^ 2))) : Prop :=
  (∀ c : Fin (k ^ 2), (assign c).card = k - r) ∧
    (∀ c : Fin (k ^ 2), ∀ s ∈ assign c, ∀ i : Fin (k ^ 2), R i c ≠ some s) ∧
    (∀ b : Fin k, ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
      Disjoint (assign (sudokuBlockEquiv k (b, j₁))) (assign (sudokuBlockEquiv k (b, j₂)))) ∧
    (∀ b j₁ j₂ : Fin k, ∀ s ∈ assign (sudokuBlockEquiv k (b, j₁)), ∀ i : Fin (k ^ 2),
      l * k ≤ i.val → i.val < l * k + r → R i (sudokuBlockEquiv k (b, j₂)) ≠ some s)

lemma isRowBlockAssignment_def {k l r : ℕ}
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))))
    (assign : Fin (k ^ 2) → Finset (Fin (k ^ 2))) :
    IsRowBlockAssignment l r R assign =
      ((∀ c : Fin (k ^ 2), (assign c).card = k - r) ∧
        (∀ c : Fin (k ^ 2), ∀ s ∈ assign c, ∀ i : Fin (k ^ 2), R i c ≠ some s) ∧
        (∀ b : Fin k, ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
          Disjoint (assign (sudokuBlockEquiv k (b, j₁))) (assign (sudokuBlockEquiv k (b, j₂)))) ∧
        (∀ b j₁ j₂ : Fin k, ∀ s ∈ assign (sudokuBlockEquiv k (b, j₁)), ∀ i : Fin (k ^ 2),
          l * k ≤ i.val → i.val < l * k + r → R i (sudokuBlockEquiv k (b, j₂)) ≠ some s)) := rfl

@[simp, grind =]
lemma isRowBlockAssignment_iff {k l r : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    {assign : Fin (k ^ 2) → Finset (Fin (k ^ 2))} :
    IsRowBlockAssignment l r R assign ↔
      (∀ c : Fin (k ^ 2), (assign c).card = k - r) ∧
        (∀ c : Fin (k ^ 2), ∀ s ∈ assign c, ∀ i : Fin (k ^ 2), R i c ≠ some s) ∧
        (∀ b : Fin k, ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
          Disjoint (assign (sudokuBlockEquiv k (b, j₁))) (assign (sudokuBlockEquiv k (b, j₂)))) ∧
        (∀ b j₁ j₂ : Fin k, ∀ s ∈ assign (sudokuBlockEquiv k (b, j₁)), ∀ i : Fin (k ^ 2),
          l * k ≤ i.val → i.val < l * k + r → R i (sudokuBlockEquiv k (b, j₂)) ≠ some s) := Iff.rfl

/-- The Stage 1 column-to-symbol assignment extracted from a flat `k² × k²` matrix `M` on the
unfilled rows `l * k + r` through `(l + 1) * k - 1` of row block `l`. -/
def stageOneAssignment {k : ℕ} (l r : ℕ)
    (M : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2)))
    (c : Fin (k ^ 2)) : Finset (Fin (k ^ 2)) :=
  (Finset.univ.filter fun i : Fin (k ^ 2) ↦ l * k + r ≤ i.val ∧ i.val < (l + 1) * k).image
    fun i ↦ M i c

lemma stageOneAssignment_def {k : ℕ} (l r : ℕ)
    (M : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2)))
    (c : Fin (k ^ 2)) :
    stageOneAssignment l r M c =
      (Finset.univ.filter fun i : Fin (k ^ 2) ↦ l * k + r ≤ i.val ∧ i.val < (l + 1) * k).image
        fun i ↦ M i c := rfl

@[simp, grind =]
lemma mem_stageOneAssignment_iff {k l r : ℕ}
    {M : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2))} {c s : Fin (k ^ 2)} :
    s ∈ stageOneAssignment l r M c ↔
      ∃ i : Fin (k ^ 2), l * k + r ≤ i.val ∧ i.val < (l + 1) * k ∧ M i c = s := by
  simp [stageOneAssignment, and_assoc]

/-- Any flat Sudoku matrix `M` extending an `(l * k + r, k², k²)`-Sudoku rectangle `R` (`l < k`,
`r < k`) induces a valid Stage 1 assignment on row block `l`. -/
theorem stageOneAssignment_of_isSudokuMatrixFinSq {k l r : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    {M : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2))}
    (hR : IsPartialSudokuRectangle (l * k + r) (k ^ 2) R)
    (hl : l < k) (hr : r < k) (hM : M.IsSudokuMatrixFinSq)
    (hExt : PartialExtends (fun i j ↦ R i j) (fun i j ↦ M i j)) :
    IsRowBlockAssignment l r R (stageOneAssignment l r M) := by
  have hk2 : (l + 1) * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k hl
  have hrow_range : l * k + r < (l + 1) * k := by
    rw [Nat.add_one_mul]; exact Nat.add_lt_add_left hr (l * k)
  rw [isRowBlockAssignment_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    let rowIdx : Fin (k - r) → Fin (k ^ 2) := fun t ↦
      ⟨l * k + r + t.val, by have ht := t.isLt; rw [Nat.add_one_mul] at hk2; omega⟩
    have hrow_inj : Function.Injective rowIdx := fun t₁ t₂ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp only [rowIdx] at this; omega)
    have hfilt :
        Finset.univ.filter (fun i : Fin (k ^ 2) ↦ l * k + r ≤ i.val ∧ i.val < (l + 1) * k) =
          Finset.univ.image rowIdx := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hi1, hi2⟩
        refine ⟨⟨i.val - (l * k + r), by rw [Nat.add_one_mul] at hi2; omega⟩, Fin.ext ?_⟩
        dsimp only [rowIdx]; omega
      · rintro ⟨t, rfl⟩
        have ht := t.isLt; rw [Nat.add_one_mul]; dsimp only [rowIdx]; omega
    rw [stageOneAssignment_def, Finset.card_image_of_injective _ (hM.col_injective c),
      hfilt, Finset.card_image_of_injective _ hrow_inj, Finset.card_univ, Fintype.card_fin]
  · intro c s hs i hRic
    obtain ⟨i₀, hi₀1, _, hi₀_eq⟩ := mem_stageOneAssignment_iff.mp hs
    have hi_lt : i.val < l * k + r := ((hR.isSome_iff i c).mp (by rw [hRic]; rfl)).1
    have heq : i = i₀ := hM.col_injective c
      (((partialExtends_iff.mp hExt) i c s hRic).trans hi₀_eq.symm)
    omega
  · intro b j₁ j₂ hjne
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    obtain ⟨i₁, hi₁1, hi₁2, hM₁⟩ := mem_stageOneAssignment_iff.mp hs₁
    obtain ⟨i₂, hi₂1, hi₂2, hM₂⟩ := mem_stageOneAssignment_iff.mp hs₂
    have hb₁ : sudokuBlockIdx k i₁ = ⟨l, hl⟩ :=
      Fin.ext (blockIdx_eq_of_val_lt (le_trans (Nat.le_add_right _ _) hi₁1) hi₁2)
    have hb₂ : sudokuBlockIdx k i₂ = ⟨l, hl⟩ :=
      Fin.ext (blockIdx_eq_of_val_lt (le_trans (Nat.le_add_right _ _) hi₂1) hi₂2)
    have hi1_eq : sudokuBlockEquiv k (⟨l, hl⟩, sudokuCellOffset k i₁) = i₁ := by simp [← hb₁]
    have hi2_eq : sudokuBlockEquiv k (⟨l, hl⟩, sudokuCellOffset k i₂) = i₂ := by simp [← hb₂]
    have heqM : M (sudokuBlockEquiv k (⟨l, hl⟩, (sudokuCellOffset k i₁, j₁).1))
        (sudokuBlockEquiv k (b, (sudokuCellOffset k i₁, j₁).2)) =
        M (sudokuBlockEquiv k (⟨l, hl⟩, (sudokuCellOffset k i₂, j₂).1))
        (sudokuBlockEquiv k (b, (sudokuCellOffset k i₂, j₂).2)) := by
      dsimp only; rw [hi1_eq, hi2_eq]; exact hM₁.trans hM₂.symm
    exact hjne (congrArg Prod.snd (hM.subblock_injective ⟨l, hl⟩ b heqM))
  · intro b j₁ j₂ s hs i hi1 hi2 hRic
    obtain ⟨i₁, hi₁1, hi₁2, hM₁⟩ := mem_stageOneAssignment_iff.mp hs
    have hb : sudokuBlockIdx k i = ⟨l, hl⟩ :=
      Fin.ext (blockIdx_eq_of_val_lt hi1 (lt_trans hi2 hrow_range))
    have hb₁ : sudokuBlockIdx k i₁ = ⟨l, hl⟩ :=
      Fin.ext (blockIdx_eq_of_val_lt (le_trans (Nat.le_add_right _ _) hi₁1) hi₁2)
    have hi_eq : sudokuBlockEquiv k (⟨l, hl⟩, sudokuCellOffset k i) = i := by simp [← hb]
    have hi1_eq : sudokuBlockEquiv k (⟨l, hl⟩, sudokuCellOffset k i₁) = i₁ := by simp [← hb₁]
    have hMi : M i (sudokuBlockEquiv k (b, j₂)) = s := (partialExtends_iff.mp hExt) i _ s hRic
    have heqM : M (sudokuBlockEquiv k (⟨l, hl⟩, (sudokuCellOffset k i, j₂).1))
        (sudokuBlockEquiv k (b, (sudokuCellOffset k i, j₂).2)) =
        M (sudokuBlockEquiv k (⟨l, hl⟩, (sudokuCellOffset k i₁, j₁).1))
        (sudokuBlockEquiv k (b, (sudokuCellOffset k i₁, j₁).2)) := by
      dsimp only; rw [hi_eq, hi1_eq]; exact hMi.trans hM₁.symm
    have hoff : sudokuCellOffset k i = sudokuCellOffset k i₁ :=
      congrArg Prod.fst (hM.subblock_injective ⟨l, hl⟩ b heqM)
    have hi_eq_i1 : i = i₁ := by
      have he1 := sudokuBlockEquiv_blockIdx_cellOffset k i
      have he2 := sudokuBlockEquiv_blockIdx_cellOffset k i₁
      rw [hb, hoff, ← hb₁] at he1; exact he1.symm.trans he2
    omega

end FullCompletionAndAssignment

section BipartiteHelper

/-- Bipartite `TauCeti.Graph` on `α ⊕ β` whose edges are pairs `(a, b) : α × β` satisfying
`E a b`. -/
def bipartiteProdGraph {α β : Type*} (E : α → β → Prop) : Graph (α ⊕ β) (α × β) where
  vertexSet := Set.univ
  edgeSet := {e | E e.1 e.2}
  IsLink e u v :=
    E e.1 e.2 ∧ ((u = Sum.inl e.1 ∧ v = Sum.inr e.2) ∨ (u = Sum.inr e.2 ∧ v = Sum.inl e.1))
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1, (h.2.imp And.symm And.symm).symm⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e u v w z ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun he ↦ ⟨Sum.inl e.1, Sum.inr e.2, he, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

lemma bipartiteProdGraph_inc_inl_iff {α β : Type*} (E : α → β → Prop)
    (a : α) (e : α × β) :
    (bipartiteProdGraph E).Inc e (Sum.inl a) ↔ E e.1 e.2 ∧ e.1 = a := by
  constructor
  · rintro ⟨v, he, ⟨h1, _⟩ | ⟨h1, _⟩⟩
    · exact ⟨he, (Sum.inl.inj h1).symm⟩
    · exact nomatch h1
  · rintro ⟨he, rfl⟩; exact ⟨Sum.inr e.2, he, Or.inl ⟨rfl, rfl⟩⟩

lemma bipartiteProdGraph_inc_inr_iff {α β : Type*} (E : α → β → Prop)
    (b : β) (e : α × β) :
    (bipartiteProdGraph E).Inc e (Sum.inr b) ↔ E e.1 e.2 ∧ e.2 = b := by
  constructor
  · rintro ⟨v, he, ⟨h1, _⟩ | ⟨h1, _⟩⟩
    · exact nomatch h1
    · exact ⟨he, (Sum.inr.inj h1).symm⟩
  · rintro ⟨he, rfl⟩; exact ⟨Sum.inl e.1, he, Or.inr ⟨rfl, rfl⟩⟩

lemma bipartiteProdGraph_adj_iff {α β : Type*} (E : α → β → Prop) (a : α) (b : β) :
    (bipartiteProdGraph E).Adj (Sum.inl a) (Sum.inr b) ↔ E a b := by
  constructor
  · rintro ⟨e, he, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
    · exact (Sum.inl.inj h1).symm ▸ (Sum.inr.inj h2).symm ▸ he
    · exact nomatch h1
  · intro h; exact ⟨(a, b), h, Or.inl ⟨rfl, rfl⟩⟩

/-- Left vertex partition of `bipartiteProdGraph E`. -/
def bipartiteLeftPart {α β : Type*} [Fintype α] (E : α → β → Prop) :
    Finset (bipartiteProdGraph E).vertexSet :=
  (Finset.univ : Finset α).map
    ⟨fun a ↦ ⟨Sum.inl a, Set.mem_univ _⟩, fun _ _ h ↦ Sum.inl.inj (congrArg Subtype.val h)⟩

/-- Right vertex partition of `bipartiteProdGraph E`. -/
def bipartiteRightPart {α β : Type*} [Fintype β] (E : α → β → Prop) :
    Finset (bipartiteProdGraph E).vertexSet :=
  (Finset.univ : Finset β).map
    ⟨fun b ↦ ⟨Sum.inr b, Set.mem_univ _⟩, fun _ _ h ↦ Sum.inr.inj (congrArg Subtype.val h)⟩

@[simp]
lemma mem_bipartiteLeftPart_iff {α β : Type*} [Fintype α] (E : α → β → Prop)
    (v : (bipartiteProdGraph E).vertexSet) :
    v ∈ bipartiteLeftPart E ↔ ∃ a : α, (⟨Sum.inl a, Set.mem_univ _⟩ :
      (bipartiteProdGraph E).vertexSet) = v := by
  simp [bipartiteLeftPart]; rfl

@[simp]
lemma mem_bipartiteRightPart_iff {α β : Type*} [Fintype β] (E : α → β → Prop)
    (v : (bipartiteProdGraph E).vertexSet) :
    v ∈ bipartiteRightPart E ↔ ∃ b : β, (⟨Sum.inr b, Set.mem_univ _⟩ :
      (bipartiteProdGraph E).vertexSet) = v := by
  simp [bipartiteRightPart]; rfl

lemma sum_bipartiteLeftPart {α β γ : Type*} [Fintype α] [AddCommMonoid γ]
    (E : α → β → Prop) (f : (bipartiteProdGraph E).vertexSet → γ) :
    ∑ v ∈ bipartiteLeftPart E, f v = ∑ a : α, f ⟨Sum.inl a, Set.mem_univ _⟩ := by
  simp [bipartiteLeftPart]; rfl

lemma sum_bipartiteRightPart {α β γ : Type*} [Fintype β] [AddCommMonoid γ]
    (E : α → β → Prop) (f : (bipartiteProdGraph E).vertexSet → γ) :
    ∑ v ∈ bipartiteRightPart E, f v = ∑ b : β, f ⟨Sum.inr b, Set.mem_univ _⟩ := by
  simp [bipartiteRightPart]; rfl

/-- `(bipartiteLeftPart E, bipartiteRightPart E)` is a bipartition of `bipartiteProdGraph E`. -/
lemma bipartiteProdGraph_isBipartition {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) :
    (bipartiteProdGraph E).IsBipartition (bipartiteLeftPart E) (bipartiteRightPart E) where
  disjoint := Finset.disjoint_left.mpr fun u hL hR ↦ by
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hL
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hR
    exact nomatch ((congrArg Subtype.val ha).trans (congrArg Subtype.val hb).symm)
  mem_or_mem u := by
    rcases h : u.1 with a | b
    · exact Or.inl (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, Subtype.ext h.symm⟩)
    · exact Or.inr (Finset.mem_map.mpr ⟨b, Finset.mem_univ b, Subtype.ext h.symm⟩)
  isLink {e u v} he := by
    rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨Finset.mem_map.mpr ⟨e.1, Finset.mem_univ _, Subtype.ext hu.symm⟩,
        Finset.mem_map.mpr ⟨e.2, Finset.mem_univ _, Subtype.ext hv.symm⟩⟩
    · exact Or.inr ⟨Finset.mem_map.mpr ⟨e.2, Finset.mem_univ _, Subtype.ext hu.symm⟩,
        Finset.mem_map.mpr ⟨e.1, Finset.mem_univ _, Subtype.ext hv.symm⟩⟩

lemma bipartiteProdGraph_incidenceCount_inl {α β : Type*} [Fintype β]
    (E : α → β → Prop) (a : α) [DecidablePred fun b ↦ E a b] :
    (bipartiteProdGraph E).incidenceCount (Sum.inl a) =
      (Finset.univ.filter fun b ↦ E a b).card := by
  rw [Graph.incidenceCount_def]
  have hset :
      (bipartiteProdGraph E).incidenceSet (Sum.inl a) =
        (fun b : β ↦ (a, b)) '' ((Finset.univ.filter fun b ↦ E a b : Finset β) : Set β) := by
    ext ⟨a', b⟩
    rw [Graph.mem_incidenceSet, bipartiteProdGraph_inc_inl_iff]
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.mk.injEq]
    exact ⟨fun ⟨he, ha⟩ ↦ ⟨b, ha ▸ he, ha.symm, rfl⟩,
      fun ⟨b', hb', ha, hb⟩ ↦ ⟨ha ▸ hb ▸ hb', ha.symm⟩⟩
  rw [hset, Set.ncard_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
    Set.ncard_coe_finset]

lemma bipartiteProdGraph_incidenceCount_inr {α β : Type*} [Fintype α]
    (E : α → β → Prop) (b : β) [DecidablePred fun a ↦ E a b] :
    (bipartiteProdGraph E).incidenceCount (Sum.inr b) =
      (Finset.univ.filter fun a ↦ E a b).card := by
  rw [Graph.incidenceCount_def]
  have hset :
      (bipartiteProdGraph E).incidenceSet (Sum.inr b) =
        (fun a : α ↦ (a, b)) '' ((Finset.univ.filter fun a ↦ E a b : Finset α) : Set α) := by
    ext ⟨a, b'⟩
    rw [Graph.mem_incidenceSet, bipartiteProdGraph_inc_inr_iff]
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.mk.injEq]
    exact ⟨fun ⟨he, hb⟩ ↦ ⟨a, hb ▸ he, rfl, hb.symm⟩,
      fun ⟨a', ha', ha, hb⟩ ↦ ⟨ha ▸ hb ▸ ha', hb.symm⟩⟩
  rw [hset, Set.ncard_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),
    Set.ncard_coe_finset]

end BipartiteHelper

section StageTwoColoring

private lemma stageTwo_incidenceCount_inr_le {k l r : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    {assign : Fin (k ^ 2) → Finset (Fin (k ^ 2))}
    (hR : IsPartialSudokuRectangle (l * k + r) (k ^ 2) R)
    (hl : l < k) (hr : r < k) (hassign : IsRowBlockAssignment l r R assign)
    (s : Fin (k ^ 2)) :
    (bipartiteProdGraph (fun col sym ↦ sym ∈ assign col)).incidenceCount (Sum.inr s) ≤
      k - r := by
  classical
  rw [bipartiteProdGraph_incidenceCount_inr _ s]
  let colsOf : Finset (Fin (k ^ 2)) := Finset.univ.filter fun c ↦ s ∈ assign c
  change colsOf.card ≤ k - r
  have hblk_injOn : Set.InjOn (sudokuBlockIdx k) (colsOf : Set (Fin (k ^ 2))) := by
    intro c₁ hc₁ c₂ hc₂ hbeq
    have hc₁' : s ∈ assign c₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hc₁)).2
    have hc₂' : s ∈ assign c₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hc₂)).2
    have hce : sudokuCellOffset k c₁ = sudokuCellOffset k c₂ := by
      by_contra hne
      have hd := hassign.2.2.1 (sudokuBlockIdx k c₁) (sudokuCellOffset k c₁)
        (sudokuCellOffset k c₂) hne
      rw [sudokuBlockEquiv_blockIdx_cellOffset] at hd
      have hc2_rw : sudokuBlockEquiv k (sudokuBlockIdx k c₁, sudokuCellOffset k c₂) = c₂ := by
        rw [hbeq, sudokuBlockEquiv_blockIdx_cellOffset]
      rw [hc2_rw] at hd
      exact Finset.disjoint_left.mp hd hc₁' hc₂'
    have he1 := sudokuBlockEquiv_blockIdx_cellOffset k c₁
    have he2 := sudokuBlockEquiv_blockIdx_cellOffset k c₂
    rw [hbeq, hce] at he1; exact he1.symm.trans he2
  have hk2_lt : ∀ t : Fin r, l * k + t.val < l * k + r := fun t ↦
    Nat.add_lt_add_left t.isLt (l * k)
  have hrow_lt : ∀ t : Fin r, l * k + t.val < k ^ 2 := fun t ↦ lt_of_lt_of_le (hk2_lt t) hR.1
  let colOfRow : Fin r → Fin (k ^ 2) := fun t ↦
    (hR.existsUnique_col_eq_some (r := ⟨l * k + t.val, hrow_lt t⟩) (hk2_lt t) s).choose
  let blkOfRow : Fin r → Fin k := fun t ↦ sudokuBlockIdx k (colOfRow t)
  have hblk_row_inj : Function.Injective blkOfRow := by
    intro t₁ t₂ hbeq
    have h1 := (hR.existsUnique_col_eq_some (r := ⟨l * k + t₁.val, hrow_lt t₁⟩)
      (hk2_lt t₁) s).choose_spec.1
    have h2 := (hR.existsUnique_col_eq_some (r := ⟨l * k + t₂.val, hrow_lt t₂⟩)
      (hk2_lt t₂) s).choose_spec.1
    have hrow_range : l * k + r < (l + 1) * k := by
      rw [Nat.add_one_mul]; exact Nat.add_lt_add_left hr (l * k)
    have hrb₁ : sudokuBlockIdx k ⟨l * k + t₁.val, hrow_lt t₁⟩ = ⟨l, hl⟩ :=
      Fin.ext (blockIdx_eq_of_val_lt (Nat.le_add_right _ _) (lt_trans (hk2_lt t₁) hrow_range))
    have hrb₂ : sudokuBlockIdx k ⟨l * k + t₂.val, hrow_lt t₂⟩ = ⟨l, hl⟩ :=
      Fin.ext (blockIdx_eq_of_val_lt (Nat.le_add_right _ _) (lt_trans (hk2_lt t₂) hrow_range))
    have hrow_eq := (hR.isPartialSudokuSquare.block_inj (hrb₁.trans hrb₂.symm) hbeq h1 h2).1
    exact Fin.ext (by have := congrArg Fin.val hrow_eq; dsimp only at this; omega)
  let B_s : Finset (Fin k) := Finset.univ.image blkOfRow
  have hsub : colsOf.image (sudokuBlockIdx k) ⊆ Finset.univ \ B_s := by
    intro b hb
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ b, ?_⟩
    rw [Finset.mem_image] at hb ⊢
    rintro ⟨t, _, hbt⟩
    obtain ⟨c, hc, hbc⟩ := hb
    have hcs : s ∈ assign c := (Finset.mem_filter.mp hc).2
    have hc_eq : sudokuBlockEquiv k (b, sudokuCellOffset k c) = c := by
      rw [← hbc, sudokuBlockEquiv_blockIdx_cellOffset]
    have hcol_eq : sudokuBlockEquiv k (b, sudokuCellOffset k (colOfRow t)) = colOfRow t := by
      rw [← hbt, sudokuBlockEquiv_blockIdx_cellOffset]
    have hspec := (hR.existsUnique_col_eq_some (r := ⟨l * k + t.val, hrow_lt t⟩)
      (hk2_lt t) s).choose_spec.1
    have hcs' : s ∈ assign (sudokuBlockEquiv k (b, sudokuCellOffset k c)) := by rwa [hc_eq]
    have hdisj := hassign.2.2.2 b (sudokuCellOffset k c) (sudokuCellOffset k (colOfRow t)) s
      hcs' ⟨l * k + t.val, hrow_lt t⟩ (Nat.le_add_right _ _) (hk2_lt t)
    rw [hcol_eq] at hdisj; exact hdisj hspec
  calc
    colsOf.card = (colsOf.image (sudokuBlockIdx k)).card :=
      (Finset.card_image_of_injOn hblk_injOn).symm
    _ ≤ (Finset.univ \ B_s).card := Finset.card_le_card hsub
    _ = k - B_s.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    _ = k - r := by
      rw [Finset.card_image_of_injective _ hblk_row_inj, Finset.card_univ, Fintype.card_fin]

/-- **Stage 2 row-block extension**: given an `(l * k + r, k², k²)`-Sudoku rectangle `R`
(`l < k`, `r < k`) and a valid Stage 1 assignment `assign` on row block `l`, Kőnig's bipartite
edge-coloring theorem produces an `((l + 1) * k, k², k²)`-Sudoku rectangle `R'` refining `R`. -/
theorem extendRowBlockOfAssignment {k l r : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    {assign : Fin (k ^ 2) → Finset (Fin (k ^ 2))}
    (hR : IsPartialSudokuRectangle (l * k + r) (k ^ 2) R)
    (hl : l < k) (hr : r < k) (hassign : IsRowBlockAssignment l r R assign) :
    ∃ R' : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))),
      IsPartialSudokuRectangle ((l + 1) * k) (k ^ 2) R' ∧
        PartialRefines (fun i j ↦ R i j) (fun i j ↦ R' i j) := by
  classical
  let E : Fin (k ^ 2) → Fin (k ^ 2) → Prop := fun col s ↦ s ∈ assign col
  let G := bipartiteProdGraph E
  have hdeg : ∀ u : Fin (k ^ 2) ⊕ Fin (k ^ 2), u ∈ G.vertexSet → G.incidenceCount u ≤ k - r := by
    rintro (c | s) _
    · rw [bipartiteProdGraph_incidenceCount_inl E c]; simpa [E] using (hassign.1 c).le
    · exact stageTwo_incidenceCount_inr_le hR hl hr hassign s
  obtain ⟨col⟩ :=
    (bipartiteProdGraph_isBipartition E).nonempty_edgeColoring_iff_forall_incidenceCount_le.mpr
      hdeg
  let edgeOf : ∀ (c : Fin (k ^ 2)) (s : assign c), G.edgeSet := fun c s ↦ ⟨(c, s.1), s.2⟩
  have hedge_inl : ∀ (c : Fin (k ^ 2)) (s : assign c), G.Inc (edgeOf c s) (Sum.inl c) :=
    fun c s ↦ (bipartiteProdGraph_inc_inl_iff E c (c, s.1)).mpr ⟨s.2, rfl⟩
  have hedge_inr : ∀ (c : Fin (k ^ 2)) (s : assign c), G.Inc (edgeOf c s) (Sum.inr s.1) :=
    fun c s ↦ (bipartiteProdGraph_inc_inr_iff E s.1 (c, s.1)).mpr ⟨s.2, rfl⟩
  have hcol_bij : ∀ c : Fin (k ^ 2), Function.Bijective (fun s : assign c ↦ col (edgeOf c s)) :=
    fun c ↦ by
      have hinj : Function.Injective (fun s : assign c ↦ col (edgeOf c s)) := fun s₁ s₂ hcol ↦ by
        by_contra hne
        exact col.ne_of_inc (fun he ↦
          hne (Subtype.ext (congrArg Prod.snd (congrArg Subtype.val he))))
          (hedge_inl c s₁) (hedge_inl c s₂) hcol
      exact (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨hinj, by rw [Fintype.card_coe, Fintype.card_fin, hassign.1 c]⟩
  let rowColorEquiv : ∀ c : Fin (k ^ 2), assign c ≃ Fin (k - r) := fun c ↦
    Equiv.ofBijective (fun s : assign c ↦ col (edgeOf c s)) (hcol_bij c)
  have hk2 : (l + 1) * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k hl
  have hrow_range : l * k + r < (l + 1) * k := by
    rw [Nat.add_one_mul]; exact Nat.add_lt_add_left hr (l * k)
  let R' : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) :=
    Matrix.of fun i c ↦
      if hi : l * k + r ≤ i.val ∧ i.val < (l + 1) * k then
        some ((rowColorEquiv c).symm
          ⟨i.val - (l * k + r), by rw [Nat.add_one_mul] at hi; omega⟩).1
      else R i c
  have hR'_row : ∀ i c₁ c₂ s, R' i c₁ = some s → R' i c₂ = some s → c₁ = c₂ := by
    intro i c₁ c₂ s h₁ h₂
    dsimp only [R', Matrix.of_apply] at h₁ h₂
    split_ifs at h₁ h₂ with hi
    · let t : Fin (k - r) := ⟨i.val - (l * k + r), by rw [Nat.add_one_mul] at hi; omega⟩
      let y₁ : assign c₁ := (rowColorEquiv c₁).symm t
      let y₂ : assign c₂ := (rowColorEquiv c₂).symm t
      have hy_eq : y₁.1 = y₂.1 := (Option.some.inj h₁).trans (Option.some.inj h₂).symm
      by_contra hcne
      exact col.ne_of_inc (fun he ↦ hcne (congrArg Prod.fst (congrArg Subtype.val he)))
        (hedge_inr c₁ y₁) (hy_eq ▸ hedge_inr c₂ y₂)
        (((rowColorEquiv c₁).apply_symm_apply t).trans ((rowColorEquiv c₂).apply_symm_apply t).symm)
    · exact hR.isPartialSudokuSquare.row_inj h₁ h₂
  have hR'_col : ∀ c i₁ i₂ s, R' i₁ c = some s → R' i₂ c = some s → i₁ = i₂ := by
    intro c i₁ i₂ s h₁ h₂
    dsimp only [R', Matrix.of_apply] at h₁ h₂
    split_ifs at h₁ with hi₁ <;> split_ifs at h₂ with hi₂
    · have heq_sym : ((rowColorEquiv c).symm
          ⟨i₁.val - (l * k + r), by rw [Nat.add_one_mul] at hi₁; omega⟩) =
          ((rowColorEquiv c).symm
          ⟨i₂.val - (l * k + r), by rw [Nat.add_one_mul] at hi₂; omega⟩) :=
        Subtype.ext ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
      have heq_val := congrArg Fin.val ((rowColorEquiv c).symm.injective heq_sym)
      dsimp only at heq_val; exact Fin.ext (by omega)
    · have hs_mem := ((rowColorEquiv c).symm
        ⟨i₁.val - (l * k + r), by rw [Nat.add_one_mul] at hi₁; omega⟩).2
      exact (hassign.2.1 c s (Option.some.inj h₁ ▸ hs_mem) i₂ h₂).elim
    · have hs_mem := ((rowColorEquiv c).symm
        ⟨i₂.val - (l * k + r), by rw [Nat.add_one_mul] at hi₂; omega⟩).2
      exact (hassign.2.1 c s (Option.some.inj h₂ ▸ hs_mem) i₁ h₁).elim
    · exact hR.isPartialSudokuSquare.col_inj h₁ h₂
  have hR'_blk : ∀ b₁ b₂ : Fin k, ∀ p₁ p₂ : Fin k × Fin k, ∀ s : Fin (k ^ 2),
      R' (sudokuBlockEquiv k (b₁, p₁.1)) (sudokuBlockEquiv k (b₂, p₁.2)) = some s →
      R' (sudokuBlockEquiv k (b₁, p₂.1)) (sudokuBlockEquiv k (b₂, p₂.2)) = some s →
      p₁ = p₂ := by
    intro b₁ b₂ p₁ p₂ s h₁ h₂
    let i₁ := sudokuBlockEquiv k (b₁, p₁.1); let c₁ := sudokuBlockEquiv k (b₂, p₁.2)
    let i₂ := sudokuBlockEquiv k (b₁, p₂.1); let c₂ := sudokuBlockEquiv k (b₂, p₂.2)
    have h₁₀ : R' i₁ c₁ = some s := h₁
    have h₂₀ : R' i₂ c₂ = some s := h₂
    have hcross : ∀ (q₁ q₂ : Fin k × Fin k),
        ∀ hr₁ : l * k + r ≤ (sudokuBlockEquiv k (b₁, q₁.1)).val ∧
          (sudokuBlockEquiv k (b₁, q₁.1)).val < (l + 1) * k,
        ¬ (l * k + r ≤ (sudokuBlockEquiv k (b₁, q₂.1)).val ∧
          (sudokuBlockEquiv k (b₁, q₂.1)).val < (l + 1) * k) →
        some ((rowColorEquiv (sudokuBlockEquiv k (b₂, q₁.2))).symm
          ⟨(sudokuBlockEquiv k (b₁, q₁.1)).val - (l * k + r),
            by rw [Nat.add_one_mul] at hr₁; omega⟩).1 = some s →
        R (sudokuBlockEquiv k (b₁, q₂.1)) (sudokuBlockEquiv k (b₂, q₂.2)) = some s → False := by
      intro q₁ q₂ hr₁ _ hq₁ hq₂
      let r₁ := sudokuBlockEquiv k (b₁, q₁.1); let col₁ := sudokuBlockEquiv k (b₂, q₁.2)
      let r₂ := sudokuBlockEquiv k (b₁, q₂.1); let col₂ := sudokuBlockEquiv k (b₂, q₂.2)
      have hs₁ : s ∈ assign col₁ := by
        have hmem := ((rowColorEquiv col₁).symm
          ⟨r₁.val - (l * k + r), by rw [Nat.add_one_mul] at hr₁; omega⟩).2
        rwa [Option.some.inj hq₁] at hmem
      have hr₂_lt : r₂.val < l * k + r := ((hR.isSome_iff r₂ col₂).mp (by rw [hq₂]; rfl)).1
      have hb₁_eq : b₁.val = l := by
        rw [← sudokuBlockIdx_sudokuBlockEquiv k b₁ q₁.1]
        exact blockIdx_eq_of_val_lt (le_trans (Nat.le_add_right _ _) hr₁.1) hr₁.2
      have hr₂_ge : l * k ≤ r₂.val := by
        rw [sudokuBlockEquiv_apply_eq, hb₁_eq]; exact Nat.le_add_right _ _
      exact hassign.2.2.2 b₂ q₁.2 q₂.2 s hs₁ r₂ hr₂_ge hr₂_lt hq₂
    dsimp only [R', Matrix.of_apply] at h₁ h₂
    split_ifs at h₁ with hi₁ <;> split_ifs at h₂ with hi₂
    · have hs₁ : s ∈ assign c₁ := by
        have hmem := ((rowColorEquiv c₁).symm
          ⟨i₁.val - (l * k + r), by rw [Nat.add_one_mul] at hi₁; omega⟩).2
        rwa [Option.some.inj h₁] at hmem
      have hs₂ : s ∈ assign c₂ := by
        have hmem := ((rowColorEquiv c₂).symm
          ⟨i₂.val - (l * k + r), by rw [Nat.add_one_mul] at hi₂; omega⟩).2
        rwa [Option.some.inj h₂] at hmem
      have hp2 : p₁.2 = p₂.2 := by
        by_contra hne
        exact Finset.disjoint_left.mp (hassign.2.2.1 b₂ p₁.2 p₂.2 hne) hs₁ hs₂
      have hc_eq : c₁ = c₂ := congrArg (fun j ↦ sudokuBlockEquiv k (b₂, j)) hp2
      rw [← hc_eq] at h₂₀
      exact Prod.ext (congrArg Prod.snd ((sudokuBlockEquiv k).injective
        (hR'_col c₁ i₁ i₂ s h₁₀ h₂₀))) hp2
    · exact (hcross p₁ p₂ hi₁ hi₂ h₁ h₂).elim
    · exact (hcross p₂ p₁ hi₂ hi₁ h₂ h₁).elim
    · exact hR.isPartialSudokuSquare.2 b₁ b₂ p₁ p₂ s h₁ h₂
  refine ⟨R', (isPartialSudokuRectangle_iff).mpr ⟨hk2, le_rfl,
      (isPartialSudokuSquare_iff).mpr ⟨⟨hR'_row, hR'_col⟩, hR'_blk⟩, fun i c ↦ ?_⟩, ?_⟩
  · dsimp only [R', Matrix.of_apply]
    split_ifs with hi
    · simp only [Option.isSome_some, true_iff]; exact ⟨hi.2, c.isLt⟩
    · rw [hR.isSome_iff i c]
      exact ⟨fun ⟨hlt, hc⟩ ↦ ⟨lt_trans hlt hrow_range, hc⟩, fun ⟨hlt, hc⟩ ↦ ⟨by omega, hc⟩⟩
  · rw [partialRefines_iff]
    intro i c s hRic
    have hi_lt : i.val < l * k + r := ((hR.isSome_iff i c).mp (by rw [hRic]; rfl)).1
    dsimp only [R', Matrix.of_apply]
    split_ifs with hi
    · omega
    · exact hRic

end StageTwoColoring

end Papers.arxiv_1704_08136
