module

public import PaperLib.Combinatorics.LatinSquare.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.SudokuEnumeration

/-!
# Definitions and Basic Properties for Sudoku Rectangle Completion

Canonical formalization of partial Sudoku squares, `(p, q, n)`-Sudoku rectangles, `m × n`
Sudoku rectangles, extension/completion relations, structural counting lemmas for filled rows and
row blocks, and the `5 × 9` uncompletable Sudoku rectangle example from Section 1 of Mohammad
Mahdian and Ebadollah S. Mahmoodian, *Sudoku Rectangle Completion* (`arXiv:1704.08136v1`).

## Main declarations

- `Papers.arxiv_1704_08136.sudokuBlockIdx`, `Papers.arxiv_1704_08136.sudokuCellOffset`: block
  coordinate and intra-block offset maps induced by `Matrix.sudokuBlockEquiv` (with linear-index
  formula `sudokuBlockEquiv_apply_eq`).
- `Papers.arxiv_1704_08136.sudokuSquareCount`: number of flat `k² × k²` Sudoku matrices
  (`(sudokuMatrixFinSqFinset k).card`).
- `Papers.arxiv_1704_08136.IsPartialSudokuSquare`,
  `Papers.arxiv_1704_08136.IsPartialSudokuRectangle`,
  `Papers.arxiv_1704_08136.IsSudokuRectangle`, `Papers.arxiv_1704_08136.IsSudokuCompletable`:
  canonical `Option`-matrix predicates for partial Sudoku squares, `(p, q, n)`-Sudoku rectangles,
  `m × n` Sudoku rectangles, and completable partial configurations.
- `Papers.arxiv_1704_08136.IsPartialSudokuRectangle.existsUnique_col_eq_some`: every symbol
  appears in a unique column of every completely filled row of an `(m, k², k²)`-Sudoku rectangle.
- `Papers.arxiv_1704_08136.IsPartialSudokuRectangle.existsUnique_cell_in_block`: every symbol
  appears in a unique cell of every completely filled `k × k` block of a partial Sudoku rectangle.
- `Papers.arxiv_1704_08136.figureOneSudokuRect`,
  `Papers.arxiv_1704_08136.isSudokuRectangle_figureOneSudokuRect`,
  `Papers.arxiv_1704_08136.not_isSudokuCompletable_figureOneSudokuRect`: Figure 1 (`5 × 9`)
  uncompletable example.

## Source correspondence

Corresponds to Section 1 and Section 5 (`Sud(n)`) of `main.tex` (`arXiv:1704.08136v1`):
- Row/column/block conditions and Sudoku squares: `Matrix.IsSudokuMatrixFinSq` and
  `Papers.arxiv_1704_08136.isLatinSquare_of_isSudokuMatrixFinSq`.
- Partial Sudoku squares and extensions: `Papers.arxiv_1704_08136.IsPartialSudokuSquare`,
  `PartialRefines`, `PartialExtends`, `Papers.arxiv_1704_08136.IsSudokuCompletable`.
- `(p, q, n)`-Sudoku rectangles and `m × n` Sudoku rectangles:
  `Papers.arxiv_1704_08136.IsPartialSudokuRectangle`,
  `Papers.arxiv_1704_08136.IsSudokuRectangle`.
- Figure 1: `Papers.arxiv_1704_08136.figureOneSudokuRect`,
  `Papers.arxiv_1704_08136.isSudokuRectangle_figureOneSudokuRect`,
  `Papers.arxiv_1704_08136.not_isSudokuCompletable_figureOneSudokuRect`.
-/

@[expose] public section

namespace Papers.arxiv_1704_08136

open Matrix

section BlockCoordinates

/-- Block index `b : Fin k` of a coordinate `i : Fin (k ^ 2)` under `Matrix.sudokuBlockEquiv k`. -/
def sudokuBlockIdx (k : ℕ) (i : Fin (k ^ 2)) : Fin k :=
  ((sudokuBlockEquiv k).symm i).1

/-- Intra-block offset `x : Fin k` of a coordinate `i : Fin (k ^ 2)` under
`Matrix.sudokuBlockEquiv k`. -/
def sudokuCellOffset (k : ℕ) (i : Fin (k ^ 2)) : Fin k :=
  ((sudokuBlockEquiv k).symm i).2

lemma sudokuBlockIdx_def (k : ℕ) (i : Fin (k ^ 2)) :
    sudokuBlockIdx k i = ((sudokuBlockEquiv k).symm i).1 := rfl

lemma sudokuCellOffset_def (k : ℕ) (i : Fin (k ^ 2)) :
    sudokuCellOffset k i = ((sudokuBlockEquiv k).symm i).2 := rfl

@[simp, grind =]
lemma sudokuBlockEquiv_blockIdx_cellOffset (k : ℕ) (i : Fin (k ^ 2)) :
    sudokuBlockEquiv k (sudokuBlockIdx k i, sudokuCellOffset k i) = i :=
  (sudokuBlockEquiv k).apply_symm_apply i

@[simp, grind =]
lemma sudokuBlockIdx_sudokuBlockEquiv (k : ℕ) (b x : Fin k) :
    sudokuBlockIdx k (sudokuBlockEquiv k (b, x)) = b := by
  simp [sudokuBlockIdx]

@[simp, grind =]
lemma sudokuCellOffset_sudokuBlockEquiv (k : ℕ) (b x : Fin k) :
    sudokuCellOffset k (sudokuBlockEquiv k (b, x)) = x := by
  simp [sudokuCellOffset]

lemma sudokuBlockEquiv_apply_eq {k : ℕ} (b x : Fin k) :
    (sudokuBlockEquiv k (b, x)).val = b.val * k + x.val := by
  rw [sudokuBlockEquiv_apply_val, mul_comm, add_comm]

lemma sudokuBlockIdx_val {k : ℕ} (i : Fin (k ^ 2)) :
    (sudokuBlockIdx k i).val = i.val / k := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 i
  have heq : (sudokuBlockEquiv k (sudokuBlockIdx k i, sudokuCellOffset k i)).val = i.val := by
    simp
  rw [sudokuBlockEquiv_apply_val] at heq
  rw [← heq, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (sudokuCellOffset k i).isLt, zero_add]

lemma sudokuCellOffset_val {k : ℕ} (i : Fin (k ^ 2)) :
    (sudokuCellOffset k i).val = i.val % k := by
  have heq : (sudokuBlockEquiv k (sudokuBlockIdx k i, sudokuCellOffset k i)).val = i.val := by
    simp
  rw [sudokuBlockEquiv_apply_val] at heq
  rw [← heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (sudokuCellOffset k i).isLt]

lemma blockIdx_eq_of_val_lt {k : ℕ} {i : Fin (k ^ 2)} {b : ℕ}
    (h1 : b * k ≤ i.val) (h2 : i.val < (b + 1) * k) :
    (sudokuBlockIdx k i).val = b := by
  rw [sudokuBlockIdx_val]
  exact Nat.div_eq_of_lt_le h1 h2

lemma eq_sudokuBlockEquiv_iff {k : ℕ} {i : Fin (k ^ 2)} {b x : Fin k} :
    i = sudokuBlockEquiv k (b, x) ↔ sudokuBlockIdx k i = b ∧ sudokuCellOffset k i = x := by
  constructor
  · rintro rfl; simp
  · rintro ⟨rfl, rfl⟩; simp

end BlockCoordinates

section SudokuDefinitions

/-- Every flat `k² × k²` Sudoku matrix is a Latin square on `Fin (k ^ 2)`. -/
theorem isLatinSquare_of_isSudokuMatrixFinSq {k : ℕ}
    {M : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2))}
    (hM : M.IsSudokuMatrixFinSq) : IsLatinSquare (fun r c ↦ M r c) :=
  ⟨fun r ↦ Finite.injective_iff_bijective.mp (hM.row_injective r),
    fun c ↦ Finite.injective_iff_bijective.mp (hM.col_injective c)⟩

/-- Total number `Sud(k²)` of flat `k² × k²` Sudoku matrices over `Fin (k ^ 2)`. -/
def sudokuSquareCount (k : ℕ) : ℕ :=
  (sudokuMatrixFinSqFinset k).card

lemma sudokuSquareCount_def (k : ℕ) :
    sudokuSquareCount k = (sudokuMatrixFinSqFinset k).card := rfl

/-- A `k² × k²` matrix of `Option (Fin (k ^ 2))` entries (with `none` denoting an empty cell `*`)
is a *partial Sudoku square* of order `k²` if it is a partial Latin square and no symbol occurs
twice in any `k × k` block. -/
def IsPartialSudokuSquare {k : ℕ}
    (P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) : Prop :=
  IsPartialLatinSquare (fun r c ↦ P r c) ∧
    ∀ b₁ b₂ : Fin k, ∀ p₁ p₂ : Fin k × Fin k, ∀ s : Fin (k ^ 2),
      P (sudokuBlockEquiv k (b₁, p₁.1)) (sudokuBlockEquiv k (b₂, p₁.2)) = some s →
      P (sudokuBlockEquiv k (b₁, p₂.1)) (sudokuBlockEquiv k (b₂, p₂.2)) = some s →
      p₁ = p₂

lemma isPartialSudokuSquare_def {k : ℕ}
    {P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))} :
    IsPartialSudokuSquare P =
      (IsPartialLatinSquare (fun r c ↦ P r c) ∧
        ∀ b₁ b₂ : Fin k, ∀ p₁ p₂ : Fin k × Fin k, ∀ s : Fin (k ^ 2),
          P (sudokuBlockEquiv k (b₁, p₁.1)) (sudokuBlockEquiv k (b₂, p₁.2)) = some s →
          P (sudokuBlockEquiv k (b₁, p₂.1)) (sudokuBlockEquiv k (b₂, p₂.2)) = some s →
          p₁ = p₂) :=
  rfl

@[simp, grind =]
lemma isPartialSudokuSquare_iff {k : ℕ}
    {P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))} :
    IsPartialSudokuSquare P ↔
      IsPartialLatinSquare (fun r c ↦ P r c) ∧
        ∀ b₁ b₂ : Fin k, ∀ p₁ p₂ : Fin k × Fin k, ∀ s : Fin (k ^ 2),
          P (sudokuBlockEquiv k (b₁, p₁.1)) (sudokuBlockEquiv k (b₂, p₁.2)) = some s →
          P (sudokuBlockEquiv k (b₁, p₂.1)) (sudokuBlockEquiv k (b₂, p₂.2)) = some s →
          p₁ = p₂ :=
  Iff.rfl

instance decidableIsPartialSudokuSquare {k : ℕ}
    (P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) :
    Decidable (IsPartialSudokuSquare P) :=
  decidable_of_iff
    (((∀ r c₁ c₂ s, P r c₁ = some s → P r c₂ = some s → c₁ = c₂) ∧
        (∀ c r₁ r₂ s, P r₁ c = some s → P r₂ c = some s → r₁ = r₂)) ∧
      ∀ b₁ b₂ : Fin k, ∀ p₁ p₂ : Fin k × Fin k, ∀ s : Fin (k ^ 2),
        P (sudokuBlockEquiv k (b₁, p₁.1)) (sudokuBlockEquiv k (b₂, p₁.2)) = some s →
        P (sudokuBlockEquiv k (b₁, p₂.1)) (sudokuBlockEquiv k (b₂, p₂.2)) = some s →
        p₁ = p₂)
    isPartialSudokuSquare_iff.symm

lemma IsPartialSudokuSquare.isPartialLatinSquare {k : ℕ}
    {P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hP : IsPartialSudokuSquare P) : IsPartialLatinSquare (fun r c ↦ P r c) :=
  hP.1

lemma IsPartialSudokuSquare.row_inj {k : ℕ}
    {P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hP : IsPartialSudokuSquare P) {r c₁ c₂ s : Fin (k ^ 2)}
    (h₁ : P r c₁ = some s) (h₂ : P r c₂ = some s) : c₁ = c₂ :=
  hP.1.1 r c₁ c₂ s h₁ h₂

lemma IsPartialSudokuSquare.col_inj {k : ℕ}
    {P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hP : IsPartialSudokuSquare P) {c r₁ r₂ s : Fin (k ^ 2)}
    (h₁ : P r₁ c = some s) (h₂ : P r₂ c = some s) : r₁ = r₂ :=
  hP.1.2 c r₁ r₂ s h₁ h₂

lemma IsPartialSudokuSquare.block_inj {k : ℕ}
    {P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hP : IsPartialSudokuSquare P) {r₁ r₂ c₁ c₂ s : Fin (k ^ 2)}
    (hb₁ : sudokuBlockIdx k r₁ = sudokuBlockIdx k r₂)
    (hb₂ : sudokuBlockIdx k c₁ = sudokuBlockIdx k c₂)
    (h₁ : P r₁ c₁ = some s) (h₂ : P r₂ c₂ = some s) : r₁ = r₂ ∧ c₁ = c₂ := by
  have h1' : P (sudokuBlockEquiv k (sudokuBlockIdx k r₁, sudokuCellOffset k r₁))
      (sudokuBlockEquiv k (sudokuBlockIdx k c₁, sudokuCellOffset k c₁)) = some s := by
    simpa using h₁
  have h2' : P (sudokuBlockEquiv k (sudokuBlockIdx k r₁, sudokuCellOffset k r₂))
      (sudokuBlockEquiv k (sudokuBlockIdx k c₁, sudokuCellOffset k c₂)) = some s := by
    simpa [hb₁, hb₂] using h₂
  have hp : (sudokuCellOffset k r₁, sudokuCellOffset k c₁) =
      (sudokuCellOffset k r₂, sudokuCellOffset k c₂) :=
    hP.2 (sudokuBlockIdx k r₁) (sudokuBlockIdx k c₁)
      (sudokuCellOffset k r₁, sudokuCellOffset k c₁)
      (sudokuCellOffset k r₂, sudokuCellOffset k c₂) s h1' h2'
  have hr : sudokuCellOffset k r₁ = sudokuCellOffset k r₂ := (Prod.mk.inj hp).1
  have hc : sudokuCellOffset k c₁ = sudokuCellOffset k c₂ := (Prod.mk.inj hp).2
  have hre : sudokuBlockEquiv k (sudokuBlockIdx k r₁, sudokuCellOffset k r₁) =
      sudokuBlockEquiv k (sudokuBlockIdx k r₂, sudokuCellOffset k r₂) :=
    congrArg (sudokuBlockEquiv k) (Prod.ext hb₁ hr)
  have hce : sudokuBlockEquiv k (sudokuBlockIdx k c₁, sudokuCellOffset k c₁) =
      sudokuBlockEquiv k (sudokuBlockIdx k c₂, sudokuCellOffset k c₂) :=
    congrArg (sudokuBlockEquiv k) (Prod.ext hb₂ hc)
  exact ⟨(sudokuBlockEquiv_blockIdx_cellOffset k r₁).symm.trans
      (hre.trans (sudokuBlockEquiv_blockIdx_cellOffset k r₂)),
    (sudokuBlockEquiv_blockIdx_cellOffset k c₁).symm.trans
      (hce.trans (sudokuBlockEquiv_blockIdx_cellOffset k c₂))⟩

/-- Every flat Sudoku matrix viewed as an `Option`-valued matrix is a partial Sudoku square. -/
theorem isPartialSudokuSquare_some_of_isSudokuMatrixFinSq {k : ℕ}
    {M : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2))}
    (hM : M.IsSudokuMatrixFinSq) :
    IsPartialSudokuSquare (fun r c ↦ some (M r c)) := by
  refine ⟨(isLatinSquare_of_isSudokuMatrixFinSq hM).isLatinRectangle.isPartialLatinSquare_some,
    fun b₁ b₂ p₁ p₂ s h₁ h₂ ↦ ?_⟩
  exact hM.subblock_injective b₁ b₂ ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)

/-- A `p × q` partial submatrix (`(p, q, k²)`-Sudoku rectangle) of order `k²` is a partial Sudoku
square in which the filled entries are precisely those with `r.val < p` and `c.val < q`. -/
def IsPartialSudokuRectangle {k : ℕ} (p q : ℕ)
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) : Prop :=
  p ≤ k ^ 2 ∧ q ≤ k ^ 2 ∧ IsPartialSudokuSquare R ∧
    ∀ r c : Fin (k ^ 2), (R r c).isSome ↔ r.val < p ∧ c.val < q

lemma isPartialSudokuRectangle_def {k : ℕ} (p q : ℕ)
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) :
    IsPartialSudokuRectangle p q R =
      (p ≤ k ^ 2 ∧ q ≤ k ^ 2 ∧ IsPartialSudokuSquare R ∧
        ∀ r c : Fin (k ^ 2), (R r c).isSome ↔ r.val < p ∧ c.val < q) :=
  rfl

@[simp, grind =]
lemma isPartialSudokuRectangle_iff {k : ℕ} {p q : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))} :
    IsPartialSudokuRectangle p q R ↔
      p ≤ k ^ 2 ∧ q ≤ k ^ 2 ∧ IsPartialSudokuSquare R ∧
        ∀ r c : Fin (k ^ 2), (R r c).isSome ↔ r.val < p ∧ c.val < q :=
  Iff.rfl

instance decidableIsPartialSudokuRectangle {k : ℕ} (p q : ℕ)
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) :
    Decidable (IsPartialSudokuRectangle p q R) :=
  decidable_of_iff _ isPartialSudokuRectangle_iff.symm

lemma IsPartialSudokuRectangle.isPartialSudokuSquare {k p q : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle p q R) : IsPartialSudokuSquare R :=
  hR.2.2.1

lemma IsPartialSudokuRectangle.isSome_iff {k p q : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle p q R) (r c : Fin (k ^ 2)) :
    (R r c).isSome ↔ r.val < p ∧ c.val < q :=
  hR.2.2.2 r c

lemma IsPartialSudokuRectangle.eq_none_of_not {k p q : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle p q R) {r c : Fin (k ^ 2)}
    (h : ¬ (r.val < p ∧ c.val < q)) : R r c = none := by
  have hn : ¬ (R r c).isSome := mt (hR.isSome_iff r c).mp h
  cases hx : R r c with
  | none => rfl
  | some _ => simp [hx] at hn

lemma IsPartialSudokuRectangle.exists_eq_some {k p q : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle p q R) {r c : Fin (k ^ 2)}
    (hr : r.val < p) (hc : c.val < q) : ∃ s, R r c = some s := by
  have hs : (R r c).isSome := (hR.isSome_iff r c).mpr ⟨hr, hc⟩
  exact Option.isSome_iff_exists.mp hs

/-- An `m × n` Sudoku rectangle (`n = k²`, `m < n`) is a `(m, n, n)`-Sudoku rectangle in which
all cells in the first `m` rows are filled and all remaining cells are empty. -/
def IsSudokuRectangle {k : ℕ} (m : ℕ)
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) : Prop :=
  m < k ^ 2 ∧ IsPartialSudokuRectangle m (k ^ 2) R

lemma isSudokuRectangle_def {k : ℕ} (m : ℕ)
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) :
    IsSudokuRectangle m R = (m < k ^ 2 ∧ IsPartialSudokuRectangle m (k ^ 2) R) := rfl

@[simp, grind =]
lemma isSudokuRectangle_iff {k : ℕ} {m : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))} :
    IsSudokuRectangle m R ↔ m < k ^ 2 ∧ IsPartialSudokuRectangle m (k ^ 2) R := Iff.rfl

instance decidableIsSudokuRectangle {k : ℕ} (m : ℕ)
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) :
    Decidable (IsSudokuRectangle m R) :=
  decidable_of_iff _ isSudokuRectangle_iff.symm

lemma IsSudokuRectangle.isPartialSudokuRectangle {k m : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsSudokuRectangle m R) : IsPartialSudokuRectangle m (k ^ 2) R :=
  hR.2

lemma IsSudokuRectangle.isPartialSudokuSquare {k m : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsSudokuRectangle m R) : IsPartialSudokuSquare R :=
  hR.2.isPartialSudokuSquare

/-- A partial `k² × k²` matrix `P` is *completable* to a Sudoku square if there exists a flat
Sudoku matrix `M` extending `P` (`PartialExtends P M`). -/
def IsSudokuCompletable {k : ℕ}
    (P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) : Prop :=
  ∃ M : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2)),
    M.IsSudokuMatrixFinSq ∧ PartialExtends (fun r c ↦ P r c) (fun r c ↦ M r c)

lemma isSudokuCompletable_def {k : ℕ}
    (P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) :
    IsSudokuCompletable P =
      (∃ M : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2)),
        M.IsSudokuMatrixFinSq ∧ PartialExtends (fun r c ↦ P r c) (fun r c ↦ M r c)) :=
  rfl

@[simp, grind =]
lemma isSudokuCompletable_iff {k : ℕ}
    {P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))} :
    IsSudokuCompletable P ↔
      ∃ M : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2)),
        M.IsSudokuMatrixFinSq ∧ PartialExtends (fun r c ↦ P r c) (fun r c ↦ M r c) :=
  Iff.rfl

/-- Any completable partial matrix is necessarily a partial Sudoku square. -/
theorem IsSudokuCompletable.isPartialSudokuSquare {k : ℕ}
    {P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hP : IsSudokuCompletable P) : IsPartialSudokuSquare P := by
  obtain ⟨M, hM, hExt⟩ := hP
  refine ⟨⟨fun r c₁ c₂ s h₁ h₂ ↦ hM.row_injective r ((hExt r c₁ s h₁).trans (hExt r c₂ s h₂).symm),
      fun c r₁ r₂ s h₁ h₂ ↦ hM.col_injective c ((hExt r₁ c s h₁).trans (hExt r₂ c s h₂).symm)⟩,
    fun b₁ b₂ p₁ p₂ s h₁ h₂ ↦ ?_⟩
  exact hM.subblock_injective b₁ b₂
    ((hExt _ _ s h₁).trans (hExt _ _ s h₂).symm)

/-- Completability transfers backwards along `PartialRefines`. -/
theorem IsSudokuCompletable.of_partialRefines {k : ℕ}
    {P₁ P₂ : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hRef : PartialRefines (fun r c ↦ P₁ r c) (fun r c ↦ P₂ r c))
    (h₂ : IsSudokuCompletable P₂) :
    IsSudokuCompletable P₁ := by
  obtain ⟨M, hM, hExt⟩ := h₂
  exact ⟨M, hM, hRef.partialExtends hExt⟩

/-- Uncompletable partial Sudoku squares remain uncompletable under `PartialRefines`. -/
theorem not_isSudokuCompletable_of_partialRefines {k : ℕ}
    {P₁ P₂ : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hRef : PartialRefines (fun r c ↦ P₁ r c) (fun r c ↦ P₂ r c))
    (h₁ : ¬ IsSudokuCompletable P₁) :
    ¬ IsSudokuCompletable P₂ :=
  fun h₂ ↦ h₁ (h₂.of_partialRefines hRef)

/-- Restricting a flat Sudoku matrix to its first `p` rows and `q` columns produces a
`(p, q, k²)`-Sudoku rectangle completed by `M`. -/
def restrictPartialSudoku {k : ℕ} (p q : ℕ)
    (M : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2))) :
    Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) :=
  Matrix.of fun r c ↦ if r.val < p ∧ c.val < q then some (M r c) else none

lemma restrictPartialSudoku_apply {k : ℕ} (p q : ℕ)
    (M : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2))) (r c : Fin (k ^ 2)) :
    restrictPartialSudoku p q M r c =
      if r.val < p ∧ c.val < q then some (M r c) else none := rfl

lemma isPartialSudokuRectangle_restrict_of_isSudokuMatrixFinSq {k : ℕ} {p q : ℕ}
    (hp : p ≤ k ^ 2) (hq : q ≤ k ^ 2)
    {M : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2))}
    (hM : M.IsSudokuMatrixFinSq) :
    IsPartialSudokuRectangle p q (restrictPartialSudoku p q M) := by
  refine ⟨hp, hq, ⟨⟨fun r c₁ c₂ s h₁ h₂ ↦ ?_, fun c r₁ r₂ s h₁ h₂ ↦ ?_⟩,
      fun b₁ b₂ x₁ x₂ s h₁ h₂ ↦ ?_⟩, fun r c ↦ ?_⟩
  · simp only [restrictPartialSudoku_apply] at h₁ h₂
    split_ifs at h₁ h₂
    exact hM.row_injective r ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
  · simp only [restrictPartialSudoku_apply] at h₁ h₂
    split_ifs at h₁ h₂
    exact hM.col_injective c ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
  · simp only [restrictPartialSudoku_apply] at h₁ h₂
    split_ifs at h₁ h₂
    exact hM.subblock_injective b₁ b₂ ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
  · simp [restrictPartialSudoku_apply]

lemma partialExtends_restrictPartialSudoku {k : ℕ} (p q : ℕ)
    (M : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2))) :
    PartialExtends (fun r c ↦ restrictPartialSudoku p q M r c) (fun r c ↦ M r c) := by
  intro r c s h
  simp only [restrictPartialSudoku_apply] at h
  split_ifs at h
  exact Option.some.inj h

end SudokuDefinitions

section RectangleCounting

/-- Every symbol `s : Fin (k ^ 2)` appears in a unique column in any completely filled row `r`
(`r.val < m`) of an `(m, k², k²)`-Sudoku rectangle `R`. -/
theorem IsPartialSudokuRectangle.existsUnique_col_eq_some {k m : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle m (k ^ 2) R) {r : Fin (k ^ 2)} (hr : r.val < m)
    (s : Fin (k ^ 2)) : ∃! c : Fin (k ^ 2), R r c = some s := by
  let f : Fin (k ^ 2) → Fin (k ^ 2) := fun c ↦ (R r c).get ((hR.isSome_iff r c).mpr ⟨hr, c.isLt⟩)
  have hf_inj : Function.Injective f := fun c₁ c₂ h ↦ by
    have h₁ : R r c₁ = some (f c₁) := (Option.some_get _).symm
    have h₂ : R r c₂ = some (f c₁) := by rw [h]; exact (Option.some_get _).symm
    exact hR.isPartialSudokuSquare.row_inj h₁ h₂
  obtain ⟨c, hc⟩ := (Finite.injective_iff_bijective.mp hf_inj).surjective s
  refine ⟨c, ?_, fun c' hc' ↦ hR.isPartialSudokuSquare.row_inj hc' ?_⟩
  · exact (Option.some_get _).symm.trans (congrArg some hc)
  · exact (Option.some_get _).symm.trans (congrArg some hc)

/-- Every symbol `s : Fin (k ^ 2)` appears in a unique cell `(x, y)` of any completely filled
`k × k` block `(b₁, b₂)` of a partial Sudoku rectangle `(p, q, k²)`. -/
theorem IsPartialSudokuRectangle.existsUnique_cell_in_block {k p q : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle p q R) (b₁ b₂ : Fin k)
    (hp : (b₁.val + 1) * k ≤ p) (hq : (b₂.val + 1) * k ≤ q) (s : Fin (k ^ 2)) :
    ∃! xy : Fin k × Fin k,
      R (sudokuBlockEquiv k (b₁, xy.1)) (sudokuBlockEquiv k (b₂, xy.2)) = some s := by
  have hmem : ∀ xy : Fin k × Fin k,
      (R (sudokuBlockEquiv k (b₁, xy.1)) (sudokuBlockEquiv k (b₂, xy.2))).isSome := fun xy ↦ by
    refine (hR.isSome_iff _ _).mpr ⟨?_, ?_⟩
    · rw [sudokuBlockEquiv_apply_eq]
      rw [Nat.add_one_mul] at hp
      have := xy.1.isLt; omega
    · rw [sudokuBlockEquiv_apply_eq]
      rw [Nat.add_one_mul] at hq
      have := xy.2.isLt; omega
  let f : Fin k × Fin k → Fin (k ^ 2) := fun xy ↦
    (R (sudokuBlockEquiv k (b₁, xy.1)) (sudokuBlockEquiv k (b₂, xy.2))).get (hmem xy)
  have hf_inj : Function.Injective f := fun xy₁ xy₂ h ↦ by
    have h₁ : R (sudokuBlockEquiv k (b₁, xy₁.1)) (sudokuBlockEquiv k (b₂, xy₁.2)) =
        some (f xy₁) := (Option.some_get _).symm
    have h₂ : R (sudokuBlockEquiv k (b₁, xy₂.1)) (sudokuBlockEquiv k (b₂, xy₂.2)) =
        some (f xy₁) := by rw [h]; exact (Option.some_get _).symm
    exact hR.isPartialSudokuSquare.2 b₁ b₂ xy₁ xy₂ (f xy₁) h₁ h₂
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [sq]⟩
  obtain ⟨xy, hxy⟩ := hf_bij.surjective s
  refine ⟨xy, (Option.some_get _).symm.trans (congrArg some hxy), fun xy' hxy' ↦ ?_⟩
  exact hR.isPartialSudokuSquare.2 b₁ b₂ xy' xy s hxy'
    ((Option.some_get _).symm.trans (congrArg some hxy))

/-- In an `(m, k², k²)`-Sudoku rectangle with `m = l * k + r` (`0 ≤ r < k`), every symbol `s`
appears in exactly `l` distinct columns within the first `l` row blocks and the `b`-th column
block `b : Fin k`. -/
theorem IsPartialSudokuRectangle.card_filter_col_block_above {k l r : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle (l * k + r) (k ^ 2) R)
    (b : Fin k) (s : Fin (k ^ 2)) :
    (Finset.univ.filter fun j : Fin k ↦
      ∃ i : Fin (k ^ 2), i.val < l * k ∧ R i (sudokuBlockEquiv k (b, j)) = some s).card = l := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 b
  have hl : l ≤ k := by
    have hm := hR.1
    by_contra! hgt
    have hk2 : k * k < l * k := Nat.mul_lt_mul_of_pos_right hgt hk
    rw [sq] at hm
    omega
  let blkQ : (b.val + 1) * k ≤ k ^ 2 := (Nat.mul_le_mul_right k b.2).trans_eq (sq k).symm
  let blkP : ∀ a : Fin l, (⟨a.1, Nat.lt_of_lt_of_le a.2 hl⟩ : Fin k).val * k + k ≤ l * k + r :=
    fun a ↦ by
      have ha1 : a.1 + 1 ≤ l := a.2
      have hmul : (a.1 + 1) * k ≤ l * k := Nat.mul_le_mul_right k ha1
      rw [Nat.add_one_mul] at hmul
      dsimp only
      omega
  let aboveBlock : Fin l → Fin k := fun a ↦
    (hR.existsUnique_cell_in_block ⟨a.1, Nat.lt_of_lt_of_le a.2 hl⟩ b
      (by rw [Nat.add_one_mul]; exact blkP a) blkQ s).choose.2
  have hab_inj : Function.Injective aboveBlock := by
    intro a₁ a₂ h
    have ha₁ := (hR.existsUnique_cell_in_block ⟨a₁.1, Nat.lt_of_lt_of_le a₁.2 hl⟩ b
      (by rw [Nat.add_one_mul]; exact blkP a₁) blkQ s).choose_spec.1
    have ha₂ := (hR.existsUnique_cell_in_block ⟨a₂.1, Nat.lt_of_lt_of_le a₂.2 hl⟩ b
      (by rw [Nat.add_one_mul]; exact blkP a₂) blkQ s).choose_spec.1
    dsimp only [aboveBlock] at h
    have hcol : sudokuBlockEquiv k (b, aboveBlock a₁) = sudokuBlockEquiv k (b, aboveBlock a₂) :=
      congrArg (fun j ↦ sudokuBlockEquiv k (b, j)) h
    change R _ (sudokuBlockEquiv k (b, aboveBlock a₁)) = some s at ha₁
    change R _ (sudokuBlockEquiv k (b, aboveBlock a₂)) = some s at ha₂
    have hrow_eq := hR.isPartialSudokuSquare.col_inj ha₁ (hcol ▸ ha₂)
    have hblk := congrArg (sudokuBlockIdx k) hrow_eq
    simp only [sudokuBlockIdx_sudokuBlockEquiv, Fin.mk.injEq] at hblk
    exact Fin.ext hblk
  have himg : Finset.univ.image aboveBlock =
      Finset.univ.filter (fun j : Fin k ↦
        ∃ i : Fin (k ^ 2), i.val < l * k ∧ R i (sudokuBlockEquiv k (b, j)) = some s) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨a, rfl⟩
      have hspec := (hR.existsUnique_cell_in_block ⟨a.1, Nat.lt_of_lt_of_le a.2 hl⟩ b
        (by rw [Nat.add_one_mul]; exact blkP a) blkQ s).choose_spec.1
      refine ⟨_, ?_, hspec⟩
      rw [sudokuBlockEquiv_apply_eq]
      have ha1 : a.1 + 1 ≤ l := a.2
      have hmul : (a.1 + 1) * k ≤ l * k := Nat.mul_le_mul_right k ha1
      rw [Nat.add_one_mul] at hmul
      have hx2 := (hR.existsUnique_cell_in_block ⟨a.1, Nat.lt_of_lt_of_le a.2 hl⟩ b
        (by rw [Nat.add_one_mul]; exact blkP a) blkQ s).choose.1.isLt
      dsimp only
      omega
    · rintro ⟨i, hi_lt, hi_eq⟩
      have hi_blk : (sudokuBlockIdx k i).val < l := by
        rw [sudokuBlockIdx_val]
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      let a : Fin l := ⟨(sudokuBlockIdx k i).val, hi_blk⟩
      refine ⟨a, ?_⟩
      have huniq := (hR.existsUnique_cell_in_block ⟨a.1, Nat.lt_of_lt_of_le a.2 hl⟩ b
        (by rw [Nat.add_one_mul]; exact blkP a) blkQ s).choose_spec.2
      have hi_eq' : R (sudokuBlockEquiv k (⟨a.1, Nat.lt_of_lt_of_le a.2 hl⟩,
          sudokuCellOffset k i)) (sudokuBlockEquiv k (b, j)) = some s := by
        simpa [a] using hi_eq
      exact (congrArg Prod.snd (huniq (sudokuCellOffset k i, j) hi_eq')).symm
  rw [← himg, Finset.card_image_of_injective _ hab_inj, Finset.card_univ, Fintype.card_fin]

end RectangleCounting

section FigureOneWitness

/-- The `5 × 9` partial Sudoku rectangle from Figure 1 of Mahdian and
Mahmoodian (0-indexed entries in `Fin 9`, representing symbols `1` through `9`). -/
def figureOneSudokuRect :
    Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) (Option (Fin (3 ^ 2))) :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 0, 0 => some 0 | 0, 1 => some 1 | 0, 2 => some 2 | 0, 3 => some 3 | 0, 4 => some 4
    | 0, 5 => some 5 | 0, 6 => some 6 | 0, 7 => some 7 | 0, 8 => some 8
    | 1, 0 => some 3 | 1, 1 => some 4 | 1, 2 => some 5 | 1, 3 => some 6 | 1, 4 => some 7
    | 1, 5 => some 8 | 1, 6 => some 0 | 1, 7 => some 1 | 1, 8 => some 2
    | 2, 0 => some 6 | 2, 1 => some 7 | 2, 2 => some 8 | 2, 3 => some 0 | 2, 4 => some 1
    | 2, 5 => some 2 | 2, 6 => some 3 | 2, 7 => some 4 | 2, 8 => some 5
    | 3, 0 => some 7 | 3, 1 => some 2 | 3, 2 => some 1 | 3, 3 => some 4 | 3, 4 => some 5
    | 3, 5 => some 0 | 3, 6 => some 8 | 3, 7 => some 3 | 3, 8 => some 6
    | 4, 0 => some 8 | 4, 1 => some 5 | 4, 2 => some 4 | 4, 3 => some 7 | 4, 4 => some 3
    | 4, 5 => some 6 | 4, 6 => some 1 | 4, 7 => some 2 | 4, 8 => some 0
    | _, _ => none

lemma figureOneSudokuRect_def :
    figureOneSudokuRect =
      Matrix.of fun r c ↦
        match r.val, c.val with
        | 0, 0 => some 0 | 0, 1 => some 1 | 0, 2 => some 2 | 0, 3 => some 3 | 0, 4 => some 4
        | 0, 5 => some 5 | 0, 6 => some 6 | 0, 7 => some 7 | 0, 8 => some 8
        | 1, 0 => some 3 | 1, 1 => some 4 | 1, 2 => some 5 | 1, 3 => some 6 | 1, 4 => some 7
        | 1, 5 => some 8 | 1, 6 => some 0 | 1, 7 => some 1 | 1, 8 => some 2
        | 2, 0 => some 6 | 2, 1 => some 7 | 2, 2 => some 8 | 2, 3 => some 0 | 2, 4 => some 1
        | 2, 5 => some 2 | 2, 6 => some 3 | 2, 7 => some 4 | 2, 8 => some 5
        | 3, 0 => some 7 | 3, 1 => some 2 | 3, 2 => some 1 | 3, 3 => some 4 | 3, 4 => some 5
        | 3, 5 => some 0 | 3, 6 => some 8 | 3, 7 => some 3 | 3, 8 => some 6
        | 4, 0 => some 8 | 4, 1 => some 5 | 4, 2 => some 4 | 4, 3 => some 7 | 4, 4 => some 3
        | 4, 5 => some 6 | 4, 6 => some 1 | 4, 7 => some 2 | 4, 8 => some 0
        | _, _ => none :=
  rfl

private lemma figureOneRowInj (r : Fin (3 ^ 2)) :
    ∀ c₁ c₂ : Fin (3 ^ 2), ∀ s : Fin (3 ^ 2),
      figureOneSudokuRect r c₁ = some s → figureOneSudokuRect r c₂ = some s → c₁ = c₂ := by
  have hdec : ∀ r₀ : Fin (3 ^ 2), ∀ c₁ c₂ : Fin (3 ^ 2),
      figureOneSudokuRect r₀ c₁ = figureOneSudokuRect r₀ c₂ →
      (figureOneSudokuRect r₀ c₁).isSome = true → c₁ = c₂ := fun r₀ ↦ by
    fin_cases r₀ <;> decide
  intro c₁ c₂ s h₁ h₂
  exact hdec r c₁ c₂ (h₁.trans h₂.symm) (by simp [h₁])

private lemma figureOneColInj (c : Fin (3 ^ 2)) :
    ∀ r₁ r₂ : Fin (3 ^ 2), ∀ s : Fin (3 ^ 2),
      figureOneSudokuRect r₁ c = some s → figureOneSudokuRect r₂ c = some s → r₁ = r₂ := by
  have hdec : ∀ c₀ : Fin (3 ^ 2), ∀ r₁ r₂ : Fin (3 ^ 2),
      figureOneSudokuRect r₁ c₀ = figureOneSudokuRect r₂ c₀ →
      (figureOneSudokuRect r₁ c₀).isSome = true → r₁ = r₂ := fun c₀ ↦ by
    fin_cases c₀ <;> decide
  intro r₁ r₂ s h₁ h₂
  exact hdec c r₁ r₂ (h₁.trans h₂.symm) (by simp [h₁])

private lemma figureOneBlkInj (b₁ b₂ : Fin 3) :
    ∀ p₁ p₂ : Fin 3 × Fin 3, ∀ s : Fin (3 ^ 2),
      figureOneSudokuRect (sudokuBlockEquiv 3 (b₁, p₁.1)) (sudokuBlockEquiv 3 (b₂, p₁.2)) =
        some s →
      figureOneSudokuRect (sudokuBlockEquiv 3 (b₁, p₂.1)) (sudokuBlockEquiv 3 (b₂, p₂.2)) =
        some s →
      p₁ = p₂ := by
  have hdec : ∀ b₁₀ b₂₀ : Fin 3, ∀ p₁ p₂ : Fin 3 × Fin 3,
      figureOneSudokuRect (sudokuBlockEquiv 3 (b₁₀, p₁.1)) (sudokuBlockEquiv 3 (b₂₀, p₁.2)) =
        figureOneSudokuRect (sudokuBlockEquiv 3 (b₁₀, p₂.1)) (sudokuBlockEquiv 3 (b₂₀, p₂.2)) →
      (figureOneSudokuRect (sudokuBlockEquiv 3 (b₁₀, p₁.1))
        (sudokuBlockEquiv 3 (b₂₀, p₁.2))).isSome = true →
      p₁ = p₂ := fun b₁₀ b₂₀ ↦ by
    fin_cases b₁₀ <;> fin_cases b₂₀ <;> decide
  intro p₁ p₂ s h₁ h₂
  exact hdec b₁ b₂ p₁ p₂ (h₁.trans h₂.symm) (by simp [h₁])

/-- `figureOneSudokuRect` is a valid `5 × 9` Sudoku rectangle. -/
theorem isSudokuRectangle_figureOneSudokuRect :
    IsSudokuRectangle 5 figureOneSudokuRect := by
  have hdom : ∀ r c : Fin (3 ^ 2), (figureOneSudokuRect r c).isSome ↔ r.val < 5 ∧ c.val < 9 :=
    fun r ↦ by fin_cases r <;> decide
  exact ⟨by decide, by decide, by decide, ⟨⟨figureOneRowInj, figureOneColInj⟩, figureOneBlkInj⟩,
    hdom⟩

/-- `figureOneSudokuRect` cannot be completed to a `9 × 9` Sudoku square because no
symbol in `Fin 9` is available for cell `(5, 0)` (marked with a star in Figure 1). -/
theorem not_isSudokuCompletable_figureOneSudokuRect :
    ¬ IsSudokuCompletable figureOneSudokuRect := by
  rintro ⟨M, hM, hExt⟩
  have h00 : M 0 0 = 0 := hExt 0 0 0 rfl
  have h10 : M 1 0 = 3 := hExt 1 0 3 rfl
  have h20 : M 2 0 = 6 := hExt 2 0 6 rfl
  have h30 : M 3 0 = 7 := hExt 3 0 7 rfl
  have h40 : M 4 0 = 8 := hExt 4 0 8 rfl
  have h31 : M 3 1 = 2 := hExt 3 1 2 rfl
  have h32 : M 3 2 = 1 := hExt 3 2 1 rfl
  have h41 : M 4 1 = 5 := hExt 4 1 5 rfl
  have h42 : M 4 2 = 4 := hExt 4 2 4 rfl
  have hcol := hM.col_injective 0
  have hblk := hM.subblock_injective 1 0
  have hb50 : sudokuBlockEquiv 3 (1, (2 : Fin 3)) = 5 := by decide
  have hb31 : sudokuBlockEquiv 3 (1, (0 : Fin 3)) = 3 := by decide
  have hb41 : sudokuBlockEquiv 3 (1, (1 : Fin 3)) = 4 := by decide
  have hc0 : sudokuBlockEquiv 3 (0, (0 : Fin 3)) = 0 := by decide
  have hc1 : sudokuBlockEquiv 3 (0, (1 : Fin 3)) = 1 := by decide
  have hc2 : sudokuBlockEquiv 3 (0, (2 : Fin 3)) = 2 := by decide
  match hv : M 5 0 with
  | ⟨0, _⟩ => exact absurd (hcol (hv.trans h00.symm)) (by decide)
  | ⟨1, _⟩ =>
    have heq : M (sudokuBlockEquiv 3 (1, 2)) (sudokuBlockEquiv 3 (0, 0)) =
        M (sudokuBlockEquiv 3 (1, 0)) (sudokuBlockEquiv 3 (0, 2)) := by
      rw [hb50, hc0, hb31, hc2, hv, h32]; rfl
    exact absurd (@hblk (2, 0) (0, 2) heq) (by decide)
  | ⟨2, _⟩ =>
    have heq : M (sudokuBlockEquiv 3 (1, 2)) (sudokuBlockEquiv 3 (0, 0)) =
        M (sudokuBlockEquiv 3 (1, 0)) (sudokuBlockEquiv 3 (0, 1)) := by
      rw [hb50, hc0, hb31, hc1, hv, h31]; rfl
    exact absurd (@hblk (2, 0) (0, 1) heq) (by decide)
  | ⟨3, _⟩ => exact absurd (hcol (hv.trans h10.symm)) (by decide)
  | ⟨4, _⟩ =>
    have heq : M (sudokuBlockEquiv 3 (1, 2)) (sudokuBlockEquiv 3 (0, 0)) =
        M (sudokuBlockEquiv 3 (1, 1)) (sudokuBlockEquiv 3 (0, 2)) := by
      rw [hb50, hc0, hb41, hc2, hv, h42]; rfl
    exact absurd (@hblk (2, 0) (1, 2) heq) (by decide)
  | ⟨5, _⟩ =>
    have heq : M (sudokuBlockEquiv 3 (1, 2)) (sudokuBlockEquiv 3 (0, 0)) =
        M (sudokuBlockEquiv 3 (1, 1)) (sudokuBlockEquiv 3 (0, 1)) := by
      rw [hb50, hc0, hb41, hc1, hv, h41]; rfl
    exact absurd (@hblk (2, 0) (1, 1) heq) (by decide)
  | ⟨6, _⟩ => exact absurd (hcol (hv.trans h20.symm)) (by decide)
  | ⟨7, _⟩ => exact absurd (hcol (hv.trans h30.symm)) (by decide)
  | ⟨8, _⟩ => exact absurd (hcol (hv.trans h40.symm)) (by decide)

end FigureOneWitness

end Papers.arxiv_1704_08136
