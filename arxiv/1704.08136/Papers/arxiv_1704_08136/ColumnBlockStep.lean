module

public import Papers.arxiv_1704_08136.Defs
public import TauCeti.Combinatorics.Graph.Bipartition

import TauCeti.Combinatorics.Graph.Matching.Hall

/-!
# Column-Block Partial Invariant and Row-Assignment Step

Partial Sudoku square constructors, the `a`-row-block by `b`-column-block partial invariant
`Papers.arxiv_1704_08136.RowBlockPartial`, padding of the first column block, bipartite sum-graph
API (`bipSumGraph`), and the single-row-block symbol-assignment lemma via capacitated Hall matching
supporting Lemma 1 in Section 3 of Mohammad Mahdian and Ebadollah S. Mahmoodian, *Sudoku Rectangle
Completion* (`arXiv:1704.08136v1`).

## Main declarations

- `Papers.arxiv_1704_08136.isPartialSudokuSquare_of_parts`,
  `Papers.arxiv_1704_08136.row_inj_of_block_inj_lt_k`: constructors and support-restricted row
  injectivity for `IsPartialSudokuSquare`.
- `Papers.arxiv_1704_08136.RowBlockPartial`: invariant for an `a`-row-block by `b`-column-block
  partial Sudoku submatrix.
- `Papers.arxiv_1704_08136.pad_first_colBlock`: padding an `(m, k, k²)`-Sudoku rectangle into a
  `RowBlockPartial a 1` configuration.
- `Papers.arxiv_1704_08136.bipSumGraph`, `Papers.arxiv_1704_08136.bipLeftPart`,
  `Papers.arxiv_1704_08136.bipRightPart`,
  `Papers.arxiv_1704_08136.bipSumGraph_isBipartition`: bipartite multigraph on `α ⊕ β` and
  incidence API.
- `Papers.arxiv_1704_08136.step_extend_colBlock_rowAssign`: existence of a column-block symbol
  assignment for one row block `i : Fin a` via capacitated Hall matching.

## Source correspondence

Supports Section 3 (Lemma 1) of `main.tex` (`arXiv:1704.08136v1`).
-/

@[expose] public section

namespace Papers.arxiv_1704_08136

open Matrix
open scoped Graph

section ArithmeticHelpers

/-- Constructor for `IsPartialSudokuSquare` from row, column, and block injectivity. -/
lemma isPartialSudokuSquare_of_parts {k : ℕ}
    {P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hrow : ∀ r c₁ c₂ s, P r c₁ = some s → P r c₂ = some s → c₁ = c₂)
    (hcol : ∀ c r₁ r₂ s, P r₁ c = some s → P r₂ c = some s → r₁ = r₂)
    (hblk : ∀ b₁ b₂ : Fin k, ∀ p₁ p₂ : Fin k × Fin k, ∀ s,
      P (sudokuBlockEquiv k (b₁, p₁.1)) (sudokuBlockEquiv k (b₂, p₁.2)) = some s →
      P (sudokuBlockEquiv k (b₁, p₂.1)) (sudokuBlockEquiv k (b₂, p₂.2)) = some s → p₁ = p₂) :
    IsPartialSudokuSquare P :=
  isPartialSudokuSquare_iff.mpr ⟨⟨hrow, hcol⟩, hblk⟩

/-- Row injectivity follows from block injectivity when all filled entries lie in columns `< k`. -/
lemma row_inj_of_block_inj_lt_k {k : ℕ}
    {P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hsupp : ∀ r c, (P r c).isSome → c.val < k)
    (hblk : ∀ b₁ b₂ : Fin k, ∀ p₁ p₂ : Fin k × Fin k, ∀ s,
      P (sudokuBlockEquiv k (b₁, p₁.1)) (sudokuBlockEquiv k (b₂, p₁.2)) = some s →
      P (sudokuBlockEquiv k (b₁, p₂.1)) (sudokuBlockEquiv k (b₂, p₂.2)) = some s → p₁ = p₂) :
    ∀ r c₁ c₂ s, P r c₁ = some s → P r c₂ = some s → c₁ = c₂ := by
  intro r c₁ c₂ s h₁ h₂
  have hc₁ : c₁.val < k := hsupp r c₁ (by rw [h₁]; rfl)
  have hc₂ : c₂.val < k := hsupp r c₂ (by rw [h₂]; rfl)
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by subst hk0; exact Fin.elim0 r
  let z : Fin k := ⟨0, hkpos⟩
  have hb₁ : sudokuBlockIdx k c₁ = z := Fin.ext (by rw [sudokuBlockIdx_val, Nat.div_eq_of_lt hc₁])
  have hb₂ : sudokuBlockIdx k c₂ = z := Fin.ext (by rw [sudokuBlockIdx_val, Nat.div_eq_of_lt hc₂])
  have hr : r = sudokuBlockEquiv k (sudokuBlockIdx k r, sudokuCellOffset k r) :=
    (sudokuBlockEquiv_blockIdx_cellOffset k r).symm
  have hc₁e : c₁ = sudokuBlockEquiv k (z, sudokuCellOffset k c₁) := by
    rw [← hb₁]; exact (sudokuBlockEquiv_blockIdx_cellOffset k c₁).symm
  have hc₂e : c₂ = sudokuBlockEquiv k (z, sudokuCellOffset k c₂) := by
    rw [← hb₂]; exact (sudokuBlockEquiv_blockIdx_cellOffset k c₂).symm
  have hp := hblk (sudokuBlockIdx k r) z
    (sudokuCellOffset k r, sudokuCellOffset k c₁) (sudokuCellOffset k r, sudokuCellOffset k c₂) s
    (by rwa [← hr, ← hc₁e]) (by rwa [← hr, ← hc₂e])
  rw [hc₁e, hc₂e, (Prod.mk.inj hp).2]

private lemma sum_ite_const_le {α : Type*} (s : Finset α) (c : ℕ) :
    ∑ _ ∈ s, c = s.card * c := by
  simp [Finset.sum_const, smul_eq_mul]

end ArithmeticHelpers

section FullColumnExtension

/-- Structural invariant for an `(a * k, b * k, k²)` partial submatrix `P` in which all
`k × k` blocks with `b₁ < a, b₂ < b` are completely filled, rows are injective, and columns
`c ≥ k` are injective. -/
structure RowBlockPartial {k : ℕ} (a b : ℕ)
    (P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) : Prop where
  /-- Number of filled row blocks is at most `k`. -/
  ha : a ≤ k
  /-- Number of filled column blocks is at most `k`. -/
  hb : b ≤ k
  /-- Filled cells are precisely `(r, c)` with `r < a * k` and `c < b * k`. -/
  supp : ∀ r c, (P r c).isSome ↔ r.val < a * k ∧ c.val < b * k
  /-- Distinct entries in the same row take distinct symbols. -/
  row_inj : ∀ r c₁ c₂ s, P r c₁ = some s → P r c₂ = some s → c₁ = c₂
  /-- Distinct cells in the same `k × k` block take distinct symbols. -/
  blk_inj : ∀ b₁ b₂ : Fin k, ∀ p₁ p₂ : Fin k × Fin k, ∀ s,
    P (sudokuBlockEquiv k (b₁, p₁.1)) (sudokuBlockEquiv k (b₂, p₁.2)) = some s →
    P (sudokuBlockEquiv k (b₁, p₂.1)) (sudokuBlockEquiv k (b₂, p₂.2)) = some s → p₁ = p₂
  /-- Distinct entries in any added column `c ≥ k` take distinct symbols. -/
  col_inj_tail : ∀ c r₁ r₂ s, k ≤ c.val → P r₁ c = some s → P r₂ c = some s → r₁ = r₂

/-- Pads an `(m, k, k²)`-Sudoku rectangle `R` (`2 ≤ k`, `m ≤ k²`) vertically to complete the
partially filled row block `(m / k, 0)`, yielding a `RowBlockPartial a 1` configuration agreeing
with `R` on rows `< m`. -/
lemma pad_first_colBlock {k m : ℕ} (hk : 2 ≤ k) (hm : m ≤ k ^ 2)
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle m k R) :
    let a := if m % k = 0 then m / k else m / k + 1
    ∃ R₀ : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))),
      RowBlockPartial a 1 R₀ ∧ m ≤ a * k ∧
        ∀ r c : Fin (k ^ 2), r.val < m → c.val < k → R₀ r c = R r c := by
  classical
  have hkpos : 0 < k := by omega
  let r := m % k; let l := m / k
  have hm_eq : m = l * k + r := by rw [mul_comm]; exact (Nat.div_add_mod m k).symm
  have hr_lt : r < k := Nat.mod_lt m hkpos
  by_cases hr0 : r = 0
  · have ha_eq : (if m % k = 0 then m / k else m / k + 1) = l := by simp [r, hr0, l]
    have ha : l ≤ k := Nat.le_of_mul_le_mul_right (by rw [← sq]; omega) hkpos
    rw [ha_eq]
    refine ⟨R, ⟨ha, by omega, ?_, ?_, ?_, ?_⟩, by omega, fun _ _ _ _ ↦ rfl⟩
    · intro row' col'; rw [hR.isSome_iff, show m = l * k by omega, one_mul]
    · intro _ _ _ _ h₁ h₂; exact hR.isPartialSudokuSquare.row_inj h₁ h₂
    · intro b₁ b₂ p₁ p₂ s h₁ h₂; exact hR.isPartialSudokuSquare.2 b₁ b₂ p₁ p₂ s h₁ h₂
    · intro c r₁ _ s hc h₁ _; have := (hR.isSome_iff r₁ c).mp (by rw [h₁]; rfl); omega
  · have ha_eq : (if m % k = 0 then m / k else m / k + 1) = l + 1 := by simp [r, hr0, l]
    have hl_lt : l < k := (Nat.mul_lt_mul_right hkpos).mp (by rw [← sq]; omega)
    let bl : Fin k := ⟨l, hl_lt⟩; let z : Fin k := ⟨0, hkpos⟩
    let usedFun : Fin r × Fin k → Fin (k ^ 2) := fun p ↦
      (R (sudokuBlockEquiv k (bl, ⟨p.1.1, lt_trans p.1.2 hr_lt⟩))
        (sudokuBlockEquiv k (z, p.2))).get
        ((hR.isSome_iff _ _).mpr ⟨by rw [sudokuBlockEquiv_apply_eq]; dsimp only [bl]; omega,
          by rw [sudokuBlockEquiv_apply_eq]; simp [z]⟩)
    have hused_inj : Function.Injective usedFun := fun p₁ p₂ heq ↦ by
      have h₁ : R (sudokuBlockEquiv k (bl, ⟨p₁.1.1, lt_trans p₁.1.2 hr_lt⟩))
          (sudokuBlockEquiv k (z, p₁.2)) = some (usedFun p₁) := (Option.some_get _).symm
      have h₂ : R (sudokuBlockEquiv k (bl, ⟨p₂.1.1, lt_trans p₂.1.2 hr_lt⟩))
          (sudokuBlockEquiv k (z, p₂.2)) = some (usedFun p₁) := by
        rw [heq]; exact (Option.some_get _).symm
      have hp := hR.isPartialSudokuSquare.2 bl z (⟨p₁.1.1, lt_trans p₁.1.2 hr_lt⟩, p₁.2)
        (⟨p₂.1.1, lt_trans p₂.1.2 hr_lt⟩, p₂.2) (usedFun p₁) h₁ h₂
      exact Prod.ext (Fin.ext (congrArg (fun x : Fin k × Fin k ↦ x.1.1) hp)) (Prod.mk.inj hp).2
    let used : Finset (Fin (k ^ 2)) := Finset.univ.image usedFun
    have hused_card : used.card = r * k := by
      rw [Finset.card_image_of_injective _ hused_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    let avail : Finset (Fin (k ^ 2)) := Finset.univ \ used
    have havail_card : avail.card = (k - r) * k := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hused_card,
        Nat.sub_mul, sq]
    let e : Fin (k - r) × Fin k ≃ avail := Fintype.equivOfCardEq (by simp [havail_card])
    let R₀ : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) := Matrix.of fun row col ↦
      if row.val < m then R row col
      else if hrc : row.val < (l + 1) * k ∧ col.val < k then
        some (e (⟨row.val - m, by rw [Nat.add_one_mul] at hrc; omega⟩, ⟨col.val, hrc.2⟩)).1
      else none
    have hR₀_lt : ∀ {row col : Fin (k ^ 2)}, row.val < m → R₀ row col = R row col :=
      fun hrow ↦ by simp [R₀, hrow]
    have hR₀_ge : ∀ {row col : Fin (k ^ 2)}, m ≤ row.val → row.val < (l + 1) * k →
        col.val < k → ∀ (hx : row.val - m < k - r) (hy : col.val < k),
        R₀ row col = some (e (⟨row.val - m, hx⟩, ⟨col.val, hy⟩)).1 :=
      fun {row col} hge hlt hc _ _ ↦ by simp [R₀, show ¬ row.val < m by omega, hlt, hc]
    refine ⟨R₀, ?_, by rw [ha_eq, Nat.add_one_mul]; omega, fun row col hrow _ ↦ hR₀_lt hrow⟩
    rw [ha_eq]
    refine ⟨hl_lt, by omega, fun row col ↦ ?_, fun row c₁ c₂ s h₁ h₂ ↦ ?_,
      fun b₁ b₂ p₁ p₂ s h₁ h₂ ↦ ?_, fun c r₁ _ s hc h₁ _ ↦ ?_⟩
    · by_cases hrow : row.val < m
      · rw [hR₀_lt hrow, hR.isSome_iff, one_mul]
        exact ⟨fun ⟨_, hc⟩ ↦ ⟨by rw [Nat.add_one_mul]; omega, hc⟩, fun ⟨_, hc⟩ ↦ ⟨hrow, hc⟩⟩
      · simp only [R₀, Matrix.of_apply, hrow, ↓reduceIte, one_mul]
        split_ifs with hrc <;> simp [hrc]
    · by_cases hrow : row.val < m
      · rw [hR₀_lt hrow] at h₁ h₂; exact hR.isPartialSudokuSquare.row_inj h₁ h₂
      · simp only [R₀, Matrix.of_apply, hrow, ↓reduceIte] at h₁ h₂; split_ifs at h₁ h₂
        exact Fin.ext (congrArg (fun p : Fin (k - r) × Fin k ↦ p.2.1)
          (e.injective (Subtype.ext ((Option.some.inj h₁).trans (Option.some.inj h₂).symm))))
    · have hb₂ : b₂ = z := by
        have hcol_lt : (sudokuBlockEquiv k (b₂, p₁.2)).val < k := by
          by_cases hrow : (sudokuBlockEquiv k (b₁, p₁.1)).val < m
          · rw [hR₀_lt hrow] at h₁; exact ((hR.isSome_iff _ _).mp (by rw [h₁]; rfl)).2
          · simp only [R₀, Matrix.of_apply, hrow, ↓reduceIte] at h₁
            split_ifs at h₁ with hrc; exact hrc.2
        rw [sudokuBlockEquiv_apply_eq] at hcol_lt
        apply Fin.ext; by_contra! hne
        have : k ≤ b₂.1 * k := Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hne)
        dsimp only [z] at *; omega
      subst hb₂
      have hc₁ : (sudokuBlockEquiv k (z, p₁.2)).val < k := by
        rw [sudokuBlockEquiv_apply_eq]; simp [z]
      have hc₂ : (sudokuBlockEquiv k (z, p₂.2)).val < k := by
        rw [sudokuBlockEquiv_apply_eq]; simp [z]
      have hr₁_lt : (sudokuBlockEquiv k (b₁, p₁.1)).val < (l + 1) * k := by
        by_cases hrow : (sudokuBlockEquiv k (b₁, p₁.1)).val < m
        · rw [Nat.add_one_mul]; omega
        · simp only [R₀, Matrix.of_apply, hrow, ↓reduceIte] at h₁
          split_ifs at h₁ with hrc; exact hrc.1
      have hb₁_le : b₁.val ≤ l := by
        rw [sudokuBlockEquiv_apply_eq, Nat.add_one_mul] at hr₁_lt
        by_contra! hgt; have := Nat.mul_le_mul_right k hgt; rw [Nat.add_one_mul] at this; omega
      rcases lt_or_eq_of_le hb₁_le with hb₁_lt | hb₁_eq
      · have hm1 : (sudokuBlockEquiv k (b₁, p₁.1)).val < m := by
          rw [sudokuBlockEquiv_apply_eq]
          have := Nat.mul_le_mul_right k hb₁_lt; rw [Nat.add_one_mul] at this; have := p₁.1.2; omega
        have hm2 : (sudokuBlockEquiv k (b₁, p₂.1)).val < m := by
          rw [sudokuBlockEquiv_apply_eq]
          have := Nat.mul_le_mul_right k hb₁_lt; rw [Nat.add_one_mul] at this; have := p₂.1.2; omega
        rw [hR₀_lt hm1] at h₁; rw [hR₀_lt hm2] at h₂
        exact hR.isPartialSudokuSquare.2 b₁ z p₁ p₂ s h₁ h₂
      · have hb₁_eq' : b₁ = bl := Fin.ext hb₁_eq
        subst hb₁_eq'
        by_cases hp₁ : p₁.1.val < r <;> by_cases hp₂ : p₂.1.val < r
        · rw [hR₀_lt (by rw [sudokuBlockEquiv_apply_eq]; dsimp only [bl]; omega)] at h₁
          rw [hR₀_lt (by rw [sudokuBlockEquiv_apply_eq]; dsimp only [bl]; omega)] at h₂
          exact hR.isPartialSudokuSquare.2 bl z p₁ p₂ s h₁ h₂
        · have hm1 : (sudokuBlockEquiv k (bl, p₁.1)).val < m := by
            rw [sudokuBlockEquiv_apply_eq]; dsimp only [bl]; omega
          have hge2 : m ≤ (sudokuBlockEquiv k (bl, p₂.1)).val := by
            rw [sudokuBlockEquiv_apply_eq]; dsimp only [bl]; omega
          have hlt2 : (sudokuBlockEquiv k (bl, p₂.1)).val < (l + 1) * k := by
            rw [sudokuBlockEquiv_apply_eq, Nat.add_one_mul]; dsimp only [bl]; have := p₂.1.2; omega
          rw [hR₀_lt hm1] at h₁
          rw [hR₀_ge hge2 hlt2 hc₂ (by rw [sudokuBlockEquiv_apply_eq]; dsimp only [bl]; omega)
            (by rw [sudokuBlockEquiv_apply_eq] at hc₂; simp [z])] at h₂
          have hs_used : s ∈ used := Finset.mem_image.mpr ⟨(⟨p₁.1.1, hp₁⟩, p₁.2), Finset.mem_univ _,
            Option.some.inj ((Option.some_get _).trans h₁)⟩
          have hs_avail : s ∈ avail := by rw [← Option.some.inj h₂]; exact Subtype.coe_prop _
          exact absurd hs_used (Finset.mem_sdiff.mp hs_avail).2
        · have hm2 : (sudokuBlockEquiv k (bl, p₂.1)).val < m := by
            rw [sudokuBlockEquiv_apply_eq]; dsimp only [bl]; omega
          have hge1 : m ≤ (sudokuBlockEquiv k (bl, p₁.1)).val := by
            rw [sudokuBlockEquiv_apply_eq]; dsimp only [bl]; omega
          have hlt1 : (sudokuBlockEquiv k (bl, p₁.1)).val < (l + 1) * k := by
            rw [sudokuBlockEquiv_apply_eq, Nat.add_one_mul]; dsimp only [bl]; have := p₁.1.2; omega
          rw [hR₀_lt hm2] at h₂
          rw [hR₀_ge hge1 hlt1 hc₁ (by rw [sudokuBlockEquiv_apply_eq]; dsimp only [bl]; omega)
            (by rw [sudokuBlockEquiv_apply_eq] at hc₁; simp [z])] at h₁
          have hs_used : s ∈ used := Finset.mem_image.mpr ⟨(⟨p₂.1.1, hp₂⟩, p₂.2), Finset.mem_univ _,
            Option.some.inj ((Option.some_get _).trans h₂)⟩
          have hs_avail : s ∈ avail := by rw [← Option.some.inj h₁]; exact Subtype.coe_prop _
          exact absurd hs_used (Finset.mem_sdiff.mp hs_avail).2
        · have hge1 : m ≤ (sudokuBlockEquiv k (bl, p₁.1)).val := by
            rw [sudokuBlockEquiv_apply_eq]; dsimp only [bl]; omega
          have hge2 : m ≤ (sudokuBlockEquiv k (bl, p₂.1)).val := by
            rw [sudokuBlockEquiv_apply_eq]; dsimp only [bl]; omega
          have hlt1 : (sudokuBlockEquiv k (bl, p₁.1)).val < (l + 1) * k := by
            rw [sudokuBlockEquiv_apply_eq, Nat.add_one_mul]; dsimp only [bl]; have := p₁.1.2; omega
          have hlt2 : (sudokuBlockEquiv k (bl, p₂.1)).val < (l + 1) * k := by
            rw [sudokuBlockEquiv_apply_eq, Nat.add_one_mul]; dsimp only [bl]; have := p₂.1.2; omega
          rw [hR₀_ge hge1 hlt1 hc₁ (by rw [sudokuBlockEquiv_apply_eq]; dsimp only [bl]; omega)
            (by rw [sudokuBlockEquiv_apply_eq] at hc₁; simp [z])] at h₁
          rw [hR₀_ge hge2 hlt2 hc₂ (by rw [sudokuBlockEquiv_apply_eq]; dsimp only [bl]; omega)
            (by rw [sudokuBlockEquiv_apply_eq] at hc₂; simp [z])] at h₂
          have heq := e.injective
            (Subtype.ext ((Option.some.inj h₁).trans (Option.some.inj h₂).symm))
          have hx1 : (sudokuBlockEquiv k (bl, p₁.1)).val - m =
              (sudokuBlockEquiv k (bl, p₂.1)).val - m := congrArg (fun p ↦ p.1.1) heq
          have hy1 : (sudokuBlockEquiv k (z, p₁.2)).val =
              (sudokuBlockEquiv k (z, p₂.2)).val := congrArg (fun p ↦ p.2.1) heq
          rw [sudokuBlockEquiv_apply_eq, sudokuBlockEquiv_apply_eq] at hx1 hy1
          simp only [z, zero_mul, zero_add] at hy1
          exact Prod.ext (Fin.ext (by dsimp only [bl] at hge1 hge2 hx1; omega)) (Fin.ext hy1)
    · by_cases hr1 : r₁.val < m
      · rw [hR₀_lt hr1] at h₁; have := (hR.isSome_iff r₁ c).mp (by rw [h₁]; rfl); omega
      · simp only [R₀, Matrix.of_apply, hr1, ↓reduceIte] at h₁; split_ifs at h₁ with hrc; omega

/-- Bipartite `TauCeti.Graph` on `α ⊕ β` with edge set `{e | rel e.1 e.2}`. -/
def bipSumGraph {α β : Type*} (rel : α → β → Prop) : Graph (α ⊕ β) (α × β) where
  vertexSet := Set.univ
  edgeSet := {e | rel e.1 e.2}
  IsLink e u v :=
    rel e.1 e.2 ∧ ((u = Sum.inl e.1 ∧ v = Sum.inr e.2) ∨ (u = Sum.inr e.2 ∧ v = Sum.inl e.1))
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1, (h.2.imp And.symm And.symm).symm⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e u v w z ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun he ↦ ⟨Sum.inl e.1, Sum.inr e.2, he, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

lemma bipSumGraph_inc_inl_iff {α β : Type*} (rel : α → β → Prop) (x : α) (e : α × β) :
    (bipSumGraph rel).Inc e (Sum.inl x) ↔ rel e.1 e.2 ∧ e.1 = x := by
  constructor
  · rintro ⟨v, he, ⟨h1, _⟩ | ⟨h1, _⟩⟩
    · exact ⟨he, (Sum.inl.inj h1).symm⟩
    · exact nomatch h1
  · rintro ⟨he, rfl⟩; exact ⟨Sum.inr e.2, he, Or.inl ⟨rfl, rfl⟩⟩

lemma bipSumGraph_inc_inr_iff {α β : Type*} (rel : α → β → Prop) (y : β) (e : α × β) :
    (bipSumGraph rel).Inc e (Sum.inr y) ↔ rel e.1 e.2 ∧ e.2 = y := by
  constructor
  · rintro ⟨v, he, ⟨h1, _⟩ | ⟨h1, _⟩⟩
    · exact nomatch h1
    · exact ⟨he, (Sum.inr.inj h1).symm⟩
  · rintro ⟨he, rfl⟩; exact ⟨Sum.inl e.1, he, Or.inr ⟨rfl, rfl⟩⟩

/-- Left vertex partition of `bipSumGraph rel`. -/
def bipLeftPart {α β : Type*} [Fintype α] (rel : α → β → Prop) :
    Finset V(bipSumGraph rel) :=
  (Finset.univ : Finset α).map
    ⟨fun x ↦ ⟨Sum.inl x, Set.mem_univ _⟩, fun _ _ h ↦ Sum.inl.inj (congrArg Subtype.val h)⟩

/-- Right vertex partition of `bipSumGraph rel`. -/
def bipRightPart {α β : Type*} [Fintype β] (rel : α → β → Prop) :
    Finset V(bipSumGraph rel) :=
  (Finset.univ : Finset β).map
    ⟨fun y ↦ ⟨Sum.inr y, Set.mem_univ _⟩, fun _ _ h ↦ Sum.inr.inj (congrArg Subtype.val h)⟩

/-- `(bipLeftPart rel, bipRightPart rel)` is a bipartition of `bipSumGraph rel`. -/
lemma bipSumGraph_isBipartition {α β : Type*} [Fintype α] [Fintype β]
    (rel : α → β → Prop) :
    (bipSumGraph rel).IsBipartition (bipLeftPart rel) (bipRightPart rel) where
  disjoint := Finset.disjoint_left.mpr fun u hL hR ↦ by
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hL
    obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hR
    exact nomatch (congrArg Subtype.val hx).trans (congrArg Subtype.val hy).symm
  mem_or_mem u := by
    rcases h : u.1 with x | y
    · exact Or.inl (Finset.mem_map.mpr ⟨x, Finset.mem_univ x, Subtype.ext h.symm⟩)
    · exact Or.inr (Finset.mem_map.mpr ⟨y, Finset.mem_univ y, Subtype.ext h.symm⟩)
  isLink {e u v} he := by
    rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨Finset.mem_map.mpr ⟨e.1, Finset.mem_univ _, Subtype.ext hu.symm⟩,
        Finset.mem_map.mpr ⟨e.2, Finset.mem_univ _, Subtype.ext hv.symm⟩⟩
    · exact Or.inr ⟨Finset.mem_map.mpr ⟨e.2, Finset.mem_univ _, Subtype.ext hu.symm⟩,
        Finset.mem_map.mpr ⟨e.1, Finset.mem_univ _, Subtype.ext hv.symm⟩⟩

/-- Existence of a symbol-block assignment for row block `i : Fin a` in an `(a * k, b * k, k²)`
`RowBlockPartial` matrix (`b < k`), constructed via capacitated Hall matching. -/
lemma step_extend_colBlock_rowAssign {k a b : ℕ} (ha : a ≤ k) (hb : b < k)
    {P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hP : RowBlockPartial a b P) (i : Fin a) :
    ∃ assign : Fin k → Finset (Fin (k ^ 2)),
      (∀ x s, s ∈ assign x → ∀ c : Fin (k ^ 2),
        P (sudokuBlockEquiv k (⟨i.1, lt_of_lt_of_le i.2 ha⟩, x)) c ≠ some s) ∧
      (∀ s : Fin (k ^ 2), ∃! x : Fin k, s ∈ assign x) ∧
      (∀ x : Fin k, (assign x).card = k) := by
  classical
  let i' : Fin k := ⟨i.1, lt_of_lt_of_le i.2 ha⟩
  let rowOf : Fin k → Fin (k ^ 2) := fun x ↦ sudokuBlockEquiv k (i', x)
  have hrowOf_lt : ∀ x : Fin k, (rowOf x).val < a * k := fun x ↦ by
    rw [sudokuBlockEquiv_apply_eq]
    have h1 : i.1 * k + x.1 < (i.1 + 1) * k := by
      rw [Nat.add_one_mul]; exact Nat.add_lt_add_left x.2 _
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right k i.2)
  let rowUsed : Fin k → Finset (Fin (k ^ 2)) := fun x ↦
    Finset.univ.filter fun s ↦ ∃ c : Fin (k ^ 2), P (rowOf x) c = some s
  have hrowUsed_card : ∀ x : Fin k, (rowUsed x).card = b * k := fun x ↦ by
    have hbk_le : b * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k hb.le
    let f : Fin (b * k) → Fin (k ^ 2) := fun c ↦
      (P (rowOf x) ⟨c.1, lt_of_lt_of_le c.2 hbk_le⟩).get ((hP.supp _ _).mpr ⟨hrowOf_lt x, c.2⟩)
    have hf_inj : Function.Injective f := fun c₁ c₂ h ↦ by
      have h₂ : P (rowOf x) ⟨c₂.1, lt_of_lt_of_le c₂.2 hbk_le⟩ = some (f c₁) := by
        rw [h]; exact (Option.some_get _).symm
      exact Fin.ext (Fin.mk.inj (hP.row_inj (rowOf x) _ _ (f c₁) (Option.some_get _).symm h₂))
    have himg : Finset.univ.image f = rowUsed x := by
      ext s; simp only [rowUsed, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨c, rfl⟩
        exact ⟨⟨c.1, lt_of_lt_of_le c.2 hbk_le⟩, (Option.some_get _).symm⟩
      · rintro ⟨c, hc⟩
        have hlt : c.val < b * k := ((hP.supp _ _).mp (by rw [hc]; rfl)).2
        have hc' : P (rowOf x) ⟨c.1, lt_of_lt_of_le hlt hbk_le⟩ = some s := hc
        have hget : some (f ⟨c.1, hlt⟩) = some s := by
          dsimp only [f]; exact (Option.some_get _).trans hc'
        exact ⟨⟨c.1, hlt⟩, Option.some.inj hget⟩
    rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hsym_hit : ∀ s : Fin (k ^ 2),
      b ≤ (Finset.univ.filter fun x : Fin k ↦ s ∈ rowUsed x).card := by
    intro s
    have hcell : ∀ j : Fin b, ∃ xy : Fin k × Fin k,
        P (sudokuBlockEquiv k (i', xy.1))
          (sudokuBlockEquiv k (⟨j.1, lt_trans j.2 hb⟩, xy.2)) = some s := fun j ↦ by
      let j' : Fin k := ⟨j.1, lt_trans j.2 hb⟩
      let g : Fin k × Fin k → Fin (k ^ 2) := fun p ↦
        (P (sudokuBlockEquiv k (i', p.1)) (sudokuBlockEquiv k (j', p.2))).get
          ((hP.supp _ _).mpr ⟨hrowOf_lt p.1, by
            rw [sudokuBlockEquiv_apply_eq]
            have h1 : j.1 * k + p.2.1 < (j.1 + 1) * k := by
              rw [Nat.add_one_mul]; exact Nat.add_lt_add_left p.2.2 _
            exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right k j.2)⟩)
      have hg_inj : Function.Injective g := fun p₁ p₂ h ↦ by
        have h₂ : P (sudokuBlockEquiv k (i', p₂.1)) (sudokuBlockEquiv k (j', p₂.2)) =
            some (g p₁) := by rw [h]; exact (Option.some_get _).symm
        exact hP.blk_inj i' j' p₁ p₂ (g p₁) (Option.some_get _).symm h₂
      obtain ⟨xy, hxy⟩ :=
        ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp [sq]⟩).surjective s
      exact ⟨xy, (Option.some_get _).symm.trans (congrArg some hxy)⟩
    let pick : Fin b → Fin k := fun j ↦ (hcell j).choose.1
    have hpick_inj : Function.Injective pick := fun j₁ j₂ heq ↦ by
      have hy₁ := (hcell j₁).choose_spec
      have hy₂ := (hcell j₂).choose_spec
      change P (rowOf (pick j₁)) (sudokuBlockEquiv k (⟨j₁.1, lt_trans j₁.2 hb⟩,
        (hcell j₁).choose.2)) = some s at hy₁
      change P (rowOf (pick j₂)) (sudokuBlockEquiv k (⟨j₂.1, lt_trans j₂.2 hb⟩,
        (hcell j₂).choose.2)) = some s at hy₂
      rw [heq] at hy₁
      have hblk_eq := congrArg (sudokuBlockIdx k) (hP.row_inj (rowOf (pick j₂)) _ _ s hy₁ hy₂)
      simp only [sudokuBlockIdx_sudokuBlockEquiv, Fin.mk.injEq] at hblk_eq
      exact Fin.ext hblk_eq
    calc b = (Finset.univ.image pick).card := by
          rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_fin]
      _ ≤ (Finset.univ.filter fun x : Fin k ↦ s ∈ rowUsed x).card := Finset.card_le_card
          (Finset.image_subset_iff.mpr fun j _ ↦ by
            simp only [rowUsed, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨sudokuBlockEquiv k (⟨j.1, lt_trans j.2 hb⟩, (hcell j).choose.2),
              (hcell j).choose_spec⟩)
  let rel : Fin k → Fin (k ^ 2) → Prop := fun x s ↦ s ∉ rowUsed x
  let G := bipSumGraph rel
  let L := bipLeftPart rel
  let R := bipRightPart rel
  have hLR : G.IsBipartition L R := bipSumGraph_isBipartition rel
  have : Fintype E(G) := Fintype.ofFinite _
  let cap : V(G) → ℕ := fun v ↦ match v.1 with | Sum.inl _ => k | Sum.inr _ => 1
  have hcap_eq : ∑ v ∈ L, cap v = ∑ v ∈ R, cap v := by
    have hL : ∑ v ∈ L, cap v = k ^ 2 := by
      have hcard : L.card = k := by simp [L, bipLeftPart]
      calc ∑ v ∈ L, cap v = ∑ _ ∈ L, k := Finset.sum_congr rfl fun v hv ↦ by
            obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv; rfl
        _ = L.card * k := sum_ite_const_le L k
        _ = k ^ 2 := by rw [hcard, sq]
    have hR : ∑ v ∈ R, cap v = k ^ 2 := by
      have hcard : R.card = k ^ 2 := by simp [R, bipRightPart]
      calc ∑ v ∈ R, cap v = ∑ _ ∈ R, 1 := Finset.sum_congr rfl fun v hv ↦ by
            obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hv; rfl
        _ = R.card * 1 := sum_ite_const_le R 1
        _ = k ^ 2 := by rw [hcard, mul_one]
    exact hL.trans hR.symm
  have hHall : ∀ S ⊆ L, ∑ v ∈ S, cap v ≤ ∑ v ∈ G.neighborsIn S R, cap v := by
    intro S hSL
    have hLHS : ∑ v ∈ S, cap v = S.card * k := by
      rw [← sum_ite_const_le S k]
      exact Finset.sum_congr rfl fun v hv ↦ by
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp (hSL hv); rfl
    have hRHS : ∑ v ∈ G.neighborsIn S R, cap v = (G.neighborsIn S R).card := by
      calc ∑ v ∈ G.neighborsIn S R, cap v = ∑ _ ∈ G.neighborsIn S R, 1 :=
            Finset.sum_congr rfl fun v hv ↦ by
              obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp (Graph.neighborsIn_subset hv); rfl
        _ = (G.neighborsIn S R).card := by simp
    rw [hLHS, hRHS]
    let S₀ : Finset (Fin k) := Finset.univ.filter fun x ↦ ⟨Sum.inl x, Set.mem_univ _⟩ ∈ S
    let N₀ : Finset (Fin (k ^ 2)) :=
      Finset.univ.filter fun s ↦ ⟨Sum.inr s, Set.mem_univ _⟩ ∈ G.neighborsIn S R
    have hS₀ : S₀.card = S.card := by
      refine Finset.card_bij (fun x _ ↦ ⟨Sum.inl x, Set.mem_univ _⟩)
        (fun x hx ↦ (Finset.mem_filter.mp hx).2)
        (fun _ _ _ _ h ↦ Sum.inl.inj (congrArg Subtype.val h)) fun v hv ↦ ?_
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp (hSL hv)
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    have hN₀ : N₀.card = (G.neighborsIn S R).card := by
      refine Finset.card_bij (fun s _ ↦ ⟨Sum.inr s, Set.mem_univ _⟩)
        (fun s hs ↦ (Finset.mem_filter.mp hs).2)
        (fun _ _ _ _ h ↦ Sum.inr.inj (congrArg Subtype.val h)) fun v hv ↦ ?_
      obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp (Graph.neighborsIn_subset hv)
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    have hmem_N₀ : ∀ x ∈ S₀, ∀ s : Fin (k ^ 2), s ∉ rowUsed x → s ∈ N₀ := fun x hx s hs ↦ by
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ s, (Graph.mem_neighborsIn).mpr
        ⟨Finset.mem_map.mpr ⟨s, Finset.mem_univ s, rfl⟩, ⟨Sum.inl x, Set.mem_univ _⟩, hx.2,
          ⟨(x, s), hs, Or.inl ⟨rfl, rfl⟩⟩⟩⟩
    let E_S : Finset (Fin k × Fin (k ^ 2)) := (S₀ ×ˢ N₀).filter fun p ↦ p.2 ∉ rowUsed p.1
    have hE_left : E_S.card = S₀.card * ((k - b) * k) := by
      have hcard_x : ∀ x ∈ S₀, (N₀.filter fun s ↦ s ∉ rowUsed x).card = (k - b) * k := fun x hx ↦ by
        have heq : N₀.filter (fun s ↦ s ∉ rowUsed x) = Finset.univ \ rowUsed x := by
          ext s; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact ⟨And.right, fun hs ↦ ⟨hmem_N₀ x hx s hs, hs⟩⟩
        rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          hrowUsed_card x, Nat.sub_mul, sq]
      calc E_S.card = ∑ x ∈ S₀, (N₀.filter fun s ↦ s ∉ rowUsed x).card := by
            simp only [E_S, Finset.card_filter, Finset.sum_product]
        _ = ∑ _ ∈ S₀, (k - b) * k := Finset.sum_congr rfl hcard_x
        _ = S₀.card * ((k - b) * k) := sum_ite_const_le S₀ _
    have hE_right : E_S.card ≤ N₀.card * (k - b) := by
      have hcard_s : ∀ s ∈ N₀, (S₀.filter fun x ↦ s ∉ rowUsed x).card ≤ k - b := fun s _ ↦ by
        have hcomp : (Finset.univ.filter fun x : Fin k ↦ s ∉ rowUsed x).card +
            (Finset.univ.filter fun x : Fin k ↦ s ∈ rowUsed x).card = k := by
          simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
            (fun x ↦ s ∉ rowUsed x)
        have hhit := hsym_hit s
        exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
          (by omega)
      calc E_S.card = ∑ s ∈ N₀, (S₀.filter fun x ↦ s ∉ rowUsed x).card := by
            simp only [E_S, Finset.card_filter, Finset.sum_product_right]
        _ ≤ ∑ _ ∈ N₀, (k - b) := Finset.sum_le_sum hcard_s
        _ = N₀.card * (k - b) := sum_ite_const_le N₀ _
    have hmul : S₀.card * k * (k - b) ≤ N₀.card * (k - b) := by
      rw [mul_assoc, mul_comm k (k - b)]; exact hE_left.symm.trans_le hE_right
    rw [← hS₀, ← hN₀]
    exact Nat.le_of_mul_le_mul_right hmul (Nat.sub_pos_of_lt hb)
  obtain ⟨w, _, hw_sat⟩ :=
    (hLR.exists_isCapacitatedMatching_saturating_iff cap).mpr ⟨hcap_eq, hHall⟩
  let assign : Fin k → Finset (Fin (k ^ 2)) := fun x ↦
    Finset.univ.filter fun s ↦ ∃ h : rel x s, w ⟨(x, s), h⟩ = 1
  have hmem_assign : ∀ {x s}, s ∈ assign x ↔ ∃ h : rel x s, w ⟨(x, s), h⟩ = 1 :=
    fun {x s} ↦ by simp [assign]
  refine ⟨assign, fun x s hs c hPc ↦ ?_, fun s ↦ ?_, fun x ↦ ?_⟩
  · exact (hmem_assign.mp hs).choose (Finset.mem_filter.mpr ⟨Finset.mem_univ s, c, hPc⟩)
  · let vs : V(G) := ⟨Sum.inr s, Set.mem_univ _⟩
    have hsum : ∑ e ∈ G.incidentEdges {vs}, w e = 1 := hw_sat vs
    obtain ⟨e, he_inc, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
    have hle1 : ∀ e' ∈ G.incidentEdges {vs}, w e' ≤ 1 := fun e' he' ↦
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) he').trans hsum.le
    have he_one : w e = 1 := by have := hle1 e he_inc; omega
    obtain ⟨z, hz, hez⟩ := (Graph.mem_incidentEdges G).mp he_inc
    have hzs : z = vs := by simpa using hz
    rw [hzs] at hez
    obtain ⟨hrel_e, he2⟩ := (bipSumGraph_inc_inr_iff rel s e.1).mp hez
    have hee : e = ⟨(e.1.1, s), he2 ▸ hrel_e⟩ := Subtype.ext (Prod.ext rfl he2)
    refine ⟨e.1.1, hmem_assign.mpr ⟨he2 ▸ hrel_e, by rw [← hee]; exact he_one⟩, fun x' hx' ↦ ?_⟩
    obtain ⟨hrel', hw'⟩ := hmem_assign.mp hx'
    let e' : E(G) := ⟨(x', s), hrel'⟩
    have he'_inc : e' ∈ G.incidentEdges {vs} := (Graph.mem_incidentEdges G).mpr
      ⟨vs, Finset.mem_singleton_self _, (bipSumGraph_inc_inr_iff rel s e'.1).mpr ⟨hrel', rfl⟩⟩
    have hee' : e = e' := by
      by_contra hne
      have hpair : ∑ a ∈ ({e, e'} : Finset E(G)), w a ≤ 1 := (Finset.sum_le_sum_of_subset
        (Finset.insert_subset_iff.mpr ⟨he_inc, Finset.singleton_subset_iff.mpr he'_inc⟩)).trans
        hsum.le
      rw [Finset.sum_pair hne, he_one, hw'] at hpair; omega
    exact (congrArg (fun u : E(G) ↦ u.1.1) hee').symm
  · let vx : V(G) := ⟨Sum.inl x, Set.mem_univ _⟩
    have hsum : ∑ e ∈ G.incidentEdges {vx}, w e = k := hw_sat vx
    have hle1 : ∀ e : E(G), w e ≤ 1 := fun e ↦ by
      let vs : V(G) := ⟨Sum.inr e.1.2, Set.mem_univ _⟩
      exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ((Graph.mem_incidentEdges G).mpr
        ⟨vs, Finset.mem_singleton_self _,
          (bipSumGraph_inc_inr_iff rel e.1.2 e.1).mpr ⟨e.2, rfl⟩⟩)).trans (hw_sat vs).le
    have hfin_eq : ((G.incidentEdges {vx}).filter fun e ↦ w e = 1).card = (assign x).card := by
      refine Finset.card_bij (fun e _ ↦ e.1.2) (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_)
        (fun s hs ↦ ?_)
      · obtain ⟨he_inc, he1⟩ := Finset.mem_filter.mp he
        obtain ⟨z, hz, hez⟩ := (Graph.mem_incidentEdges G).mp he_inc
        have hzx : z = vx := by simpa using hz
        rw [hzx] at hez
        obtain ⟨hrel_e, he1_eq⟩ := (bipSumGraph_inc_inl_iff rel x e.1).mp hez
        refine hmem_assign.mpr ⟨he1_eq ▸ hrel_e, ?_⟩
        have : (⟨(x, e.1.2), he1_eq ▸ hrel_e⟩ : E(G)) = e := Subtype.ext (Prod.ext he1_eq.symm rfl)
        rwa [this]
      · obtain ⟨he1_inc, _⟩ := Finset.mem_filter.mp he₁
        obtain ⟨he2_inc, _⟩ := Finset.mem_filter.mp he₂
        obtain ⟨z₁, hz₁, hez₁⟩ := (Graph.mem_incidentEdges G).mp he1_inc
        obtain ⟨z₂, hz₂, hez₂⟩ := (Graph.mem_incidentEdges G).mp he2_inc
        have hz1x : z₁ = vx := by simpa using hz₁
        have hz2x : z₂ = vx := by simpa using hz₂
        rw [hz1x] at hez₁; rw [hz2x] at hez₂
        exact Subtype.ext (Prod.ext
          (((bipSumGraph_inc_inl_iff rel x e₁.1).mp hez₁).2.trans
            ((bipSumGraph_inc_inl_iff rel x e₂.1).mp hez₂).2.symm) h)
      · obtain ⟨hrel, hw⟩ := hmem_assign.mp hs
        exact ⟨⟨(x, s), hrel⟩, Finset.mem_filter.mpr ⟨(Graph.mem_incidentEdges G).mpr
          ⟨vx, Finset.mem_singleton_self _, (bipSumGraph_inc_inl_iff rel x (x, s)).mpr ⟨hrel, rfl⟩⟩,
          hw⟩, rfl⟩
    have hsum_eq : ∑ e ∈ G.incidentEdges {vx}, w e =
        ((G.incidentEdges {vx}).filter fun e ↦ w e = 1).card := by
      calc ∑ e ∈ G.incidentEdges {vx}, w e =
            ∑ e ∈ G.incidentEdges {vx}, if w e = 1 then 1 else 0 :=
          Finset.sum_congr rfl fun e _ ↦ by have := hle1 e; split_ifs <;> omega
        _ = ((G.incidentEdges {vx}).filter fun e ↦ w e = 1).card :=
          Finset.sum_boole (R := ℕ) (fun e ↦ w e = 1) (G.incidentEdges {vx})
    rw [← hfin_eq, ← hsum_eq, hsum]

end FullColumnExtension

end Papers.arxiv_1704_08136
