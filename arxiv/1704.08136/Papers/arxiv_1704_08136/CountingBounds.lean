module

public import Papers.arxiv_1704_08136.CountingStageOne

/-!
# Stage 2 Bipartite Counting Bounds for Sudoku Squares

Exact combinatorial Stage 2 row-extension bijections and Equations (1) and (2) from Section 5 of
Mohammad Mahdian and Ebadollah S. Mahmoodian, *Sudoku Rectangle Completion* (`arXiv:1704.08136v1`).

## Main declarations

- `Papers.arxiv_1704_08136.stageTwoGraph`,
  `Papers.arxiv_1704_08136.isBipartiteWith_stageTwoGraph`,
  `Papers.arxiv_1704_08136.isRegularOfDegree_stageTwoGraph`: Stage 2 row-extension
  `(k - t)`-regular bipartite graph for extending a Stage 1 assignment row by row inside row
  block `l`.
- `Papers.arxiv_1704_08136.prod_minBipartitePerfectMatchings_le_sudokuSquareCount_mul_factorial`,
  `Papers.arxiv_1704_08136.sudokuSquareCount_mul_factorial_le_prod_maxBipartitePerfectMatchings`,
  `Papers.arxiv_1704_08136.prod_minBipartitePerfectMatchings_le_sudokuSquareCount`,
  `Papers.arxiv_1704_08136.sudokuSquareCount_le_prod_maxBipartitePerfectMatchings`: Equations (1)
  and (2) bounding `sudokuSquareCount k` via `SimpleGraph.minBipartitePerfectMatchings` and
  `SimpleGraph.maxBipartitePerfectMatchings`.

## Source correspondence

Corresponds to the Stage 2 counting and Equations (1) and (2) of Section 5 of `main.tex`
(`arXiv:1704.08136v1`):
- Theorem B (Egorychev–Falikman / van der Waerden lower bound):
  `SimpleGraph.IsBipartiteWith.factorial_mul_div_pow_le_perfectMatchingCount`,
  `SimpleGraph.factorial_mul_div_pow_le_minBipartitePerfectMatchings` (from
  `PaperLib.Combinatorics.MatchingEnumeration.RegularMatching`).
- Theorem C (Brégman–Minc upper bound):
  `SimpleGraph.IsBipartiteWith.perfectMatchingCount_le_factorial_rpow`,
  `SimpleGraph.maxBipartitePerfectMatchings_le_factorial_rpow` (from
  `PaperLib.Combinatorics.MatchingEnumeration.RegularMatching`).
- Equation (1):
  `Papers.arxiv_1704_08136.prod_minBipartitePerfectMatchings_le_sudokuSquareCount`
  (and exact `ℕ` form
  `Papers.arxiv_1704_08136.prod_minBipartitePerfectMatchings_le_sudokuSquareCount_mul_factorial`).
- Equation (2):
  `Papers.arxiv_1704_08136.sudokuSquareCount_le_prod_maxBipartitePerfectMatchings`
  (and exact `ℕ` form
  `Papers.arxiv_1704_08136.sudokuSquareCount_mul_factorial_le_prod_maxBipartitePerfectMatchings`).
-/

@[expose] public section

open Matrix
open scoped Finset

namespace Papers.arxiv_1704_08136

section StageTwoCounting

private lemma eq_none_of_ge {k m : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle m (k ^ 2) R) {r c : Fin (k ^ 2)} (hr : ¬ r.val < m) :
    R r c = none :=
  hR.eq_none_of_not fun ⟨h, _⟩ ↦ hr h

private def restrictOptionMatrix {k : ℕ} (m : ℕ)
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) :
    Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) :=
  Matrix.of fun r c ↦ if r.val < m then R r c else none

private lemma restrictOptionMatrix_apply {k : ℕ} (m : ℕ)
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) (r c : Fin (k ^ 2)) :
    restrictOptionMatrix m R r c = if r.val < m then R r c else none := rfl

private lemma isPartialSudokuRectangle_restrictOptionMatrix {k m p : ℕ} (hmp : m ≤ p)
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle p (k ^ 2) R) :
    IsPartialSudokuRectangle m (k ^ 2) (restrictOptionMatrix m R) := by
  rw [isPartialSudokuRectangle_iff]
  refine ⟨le_trans hmp hR.1, le_rfl, isPartialSudokuSquare_iff.mpr ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro r c₁ c₂ s h₁ h₂
    simp only [restrictOptionMatrix_apply] at h₁ h₂; split_ifs at h₁ h₂
    exact hR.isPartialSudokuSquare.row_inj h₁ h₂
  · intro c r₁ r₂ s h₁ h₂
    simp only [restrictOptionMatrix_apply] at h₁ h₂; split_ifs at h₁ h₂
    exact hR.isPartialSudokuSquare.col_inj h₁ h₂
  · intro b₁ b₂ p₁ p₂ s h₁ h₂
    simp only [restrictOptionMatrix_apply] at h₁ h₂; split_ifs at h₁ h₂
    exact hR.isPartialSudokuSquare.2 b₁ b₂ p₁ p₂ s h₁ h₂
  · intro r c; simp only [restrictOptionMatrix_apply]
    split_ifs with hr
    · rw [hR.isSome_iff r c]; exact ⟨fun ⟨_, hc⟩ ↦ ⟨hr, hc⟩, fun ⟨_, hc⟩ ↦ ⟨by omega, hc⟩⟩
    · simp [hr]

private lemma partialRefines_restrictOptionMatrix {k : ℕ} (m : ℕ)
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) :
    PartialRefines (fun i j ↦ restrictOptionMatrix m R i j) (fun i j ↦ R i j) := by
  rw [partialRefines_iff]
  intro r c s hs; simp only [restrictOptionMatrix_apply] at hs; split_ifs at hs; exact hs

private lemma restrictOptionMatrix_eq_of_partialRefines {k m : ℕ}
    {R R' : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle m (k ^ 2) R)
    (hRef : PartialRefines (fun i j ↦ R i j) (fun i j ↦ R' i j)) :
    restrictOptionMatrix m R' = R := by
  refine Matrix.ext fun r c ↦ ?_
  simp only [restrictOptionMatrix_apply]
  split_ifs with hr
  · obtain ⟨s, hs⟩ := hR.exists_eq_some hr c.isLt
    exact ((partialRefines_iff.mp hRef) r c s hs).trans hs.symm
  · exact (eq_none_of_ge hR hr).symm

private lemma partialSudokuRectangleCount_eq_sum_fiber {k m p : ℕ} (hmp : m ≤ p) :
    partialSudokuRectangleCount k p =
      ∑ R : {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) //
          IsPartialSudokuRectangle m (k ^ 2) R},
        Nat.card {R' : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) //
          IsPartialSudokuRectangle p (k ^ 2) R' ∧
            PartialRefines (fun i j ↦ R.1 i j) (fun i j ↦ R' i j)} := by
  classical
  let proj : {R' // IsPartialSudokuRectangle p (k ^ 2) R'} →
      {R // IsPartialSudokuRectangle m (k ^ 2) R} :=
    fun R' ↦ ⟨restrictOptionMatrix m R'.1, isPartialSudokuRectangle_restrictOptionMatrix hmp R'.2⟩
  have heqv :
      (Σ R : {R // IsPartialSudokuRectangle m (k ^ 2) R},
        {R' : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) //
          IsPartialSudokuRectangle p (k ^ 2) R' ∧
            PartialRefines (fun i j ↦ R.1 i j) (fun i j ↦ R' i j)}) ≃
      {R' // IsPartialSudokuRectangle p (k ^ 2) R'} :=
    (Equiv.sigmaCongrRight fun R ↦
      { toFun := fun ⟨R', hR', hRef⟩ ↦
          ⟨⟨R', hR'⟩, Subtype.ext (restrictOptionMatrix_eq_of_partialRefines R.2 hRef)⟩
        invFun := fun ⟨⟨R', hR'⟩, hEq⟩ ↦ ⟨R', hR', by
          have h := congrArg Subtype.val hEq
          dsimp only [proj] at h; rw [← h]; exact partialRefines_restrictOptionMatrix m R'⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }).trans (Equiv.sigmaFiberEquiv proj)
  rw [partialSudokuRectangleCount_def, ← Nat.card_congr heqv, Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  rw [← Nat.card_eq_fintype_card]

private def rectStageOneAssignment {k : ℕ} (l : ℕ)
    (R' : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))))
    (c : Fin (k ^ 2)) : Finset (Fin (k ^ 2)) :=
  Finset.univ.filter fun s : Fin (k ^ 2) ↦
    ∃ i : Fin (k ^ 2), l * k ≤ i.val ∧ i.val < (l + 1) * k ∧ R' i c = some s

private lemma mem_rectStageOneAssignment_iff {k l : ℕ}
    {R' : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))} {c s : Fin (k ^ 2)} :
    s ∈ rectStageOneAssignment l R' c ↔
      ∃ i : Fin (k ^ 2), l * k ≤ i.val ∧ i.val < (l + 1) * k ∧ R' i c = some s := by
  simp [rectStageOneAssignment]

private lemma isRowBlockAssignment_rectStageOneAssignment {k l : ℕ}
    {R R' : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle (l * k) (k ^ 2) R) (hl : l < k)
    (hR' : IsPartialSudokuRectangle ((l + 1) * k) (k ^ 2) R')
    (hRef : PartialRefines (fun i j ↦ R i j) (fun i j ↦ R' i j)) :
    IsRowBlockAssignment l 0 R (rectStageOneAssignment l R') := by
  classical
  have hk2 : (l + 1) * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k hl
  rw [isRowBlockAssignment_iff]
  refine ⟨?_, ?_, ?_, fun _ _ _ _ _ _ h1 h2 ↦ by omega⟩
  · intro c
    let rowIdx : Fin k → Fin (k ^ 2) := fun t ↦
      ⟨l * k + t.val, by have ht := t.isLt; rw [Nat.add_one_mul] at hk2; omega⟩
    let symAt : Fin k → Fin (k ^ 2) := fun t ↦
      (R' (rowIdx t) c).get ((hR'.isSome_iff _ _).mpr ⟨by
        have ht := t.isLt; rw [Nat.add_one_mul]; dsimp only [rowIdx]; omega, c.isLt⟩)
    have hsym_eq : ∀ t : Fin k, R' (rowIdx t) c = some (symAt t) :=
      fun _ ↦ (Option.some_get _).symm
    have hsym_inj : Function.Injective symAt := fun t₁ t₂ h ↦ by
      have heq := hR'.isPartialSudokuSquare.col_inj (hsym_eq t₁)
        ((hsym_eq t₂).trans (congrArg some h).symm)
      exact Fin.ext (by have := congrArg Fin.val heq; dsimp only [rowIdx] at this; omega)
    have himg : rectStageOneAssignment l R' c = Finset.univ.image symAt := by
      ext s; simp only [mem_rectStageOneAssignment_iff, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi1, hi2, hRi⟩
        let t : Fin k := ⟨i.val - l * k, by rw [Nat.add_one_mul] at hi2; omega⟩
        have hi_eq : rowIdx t = i := Fin.ext (by dsimp only [rowIdx, t]; omega)
        exact ⟨t, Option.some.inj ((hsym_eq t).symm.trans (hi_eq.symm ▸ hRi))⟩
      · rintro ⟨t, rfl⟩
        exact ⟨rowIdx t, Nat.le_add_right _ _,
          by rw [Nat.add_one_mul]; exact Nat.add_lt_add_left t.isLt _, hsym_eq t⟩
    rw [himg, Finset.card_image_of_injective _ hsym_inj, Finset.card_univ, Fintype.card_fin,
      Nat.sub_zero]
  · intro c s hs i hRic
    obtain ⟨i₀, _, _, hR'i₀⟩ := mem_rectStageOneAssignment_iff.mp hs
    have hi_lt : i.val < l * k := ((hR.isSome_iff i c).mp (by rw [hRic]; rfl)).1
    have heq := hR'.isPartialSudokuSquare.col_inj
      ((partialRefines_iff.mp hRef) i c s hRic) hR'i₀
    omega
  · intro b j₁ j₂ hjne; rw [Finset.disjoint_left]; intro s hs₁ hs₂
    obtain ⟨i₁, hi₁1, hi₁2, hR'₁⟩ := mem_rectStageOneAssignment_iff.mp hs₁
    obtain ⟨i₂, hi₂1, hi₂2, hR'₂⟩ := mem_rectStageOneAssignment_iff.mp hs₂
    have hb₁ : sudokuBlockIdx k i₁ = ⟨l, hl⟩ := Fin.ext (blockIdx_eq_of_val_lt hi₁1 hi₁2)
    have hb₂ : sudokuBlockIdx k i₂ = ⟨l, hl⟩ := Fin.ext (blockIdx_eq_of_val_lt hi₂1 hi₂2)
    have hc_eq := (hR'.isPartialSudokuSquare.block_inj (hb₁.trans hb₂.symm) (by simp) hR'₁ hR'₂).2
    have hj_eq := congrArg (sudokuCellOffset k) hc_eq
    simp only [sudokuCellOffset_sudokuBlockEquiv] at hj_eq; exact hjne hj_eq

private def IsCompatibleStageTwo {k : ℕ} (l t : ℕ)
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))))
    (assign : Fin (k ^ 2) → Finset (Fin (k ^ 2)))
    (P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) : Prop :=
  IsPartialSudokuRectangle (l * k + t) (k ^ 2) P ∧
    PartialRefines (fun i j ↦ R i j) (fun i j ↦ P i j) ∧
    ∀ c i : Fin (k ^ 2), l * k ≤ i.val → i.val < l * k + t → ∃ s ∈ assign c, P i c = some s

private lemma card_compatibleStageTwo_zero {k l : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle (l * k) (k ^ 2) R)
    (assign : Fin (k ^ 2) → Finset (Fin (k ^ 2))) :
    Nat.card {P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) //
      IsCompatibleStageTwo l 0 R assign P} = 1 := by
  let _ : Nonempty {P // IsCompatibleStageTwo l 0 R assign P} :=
    ⟨⟨R, by simpa using hR, PartialRefines.refl _, fun _ _ h1 h2 ↦ by omega⟩⟩
  let _ : Subsingleton {P // IsCompatibleStageTwo l 0 R assign P} :=
    ⟨fun ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ ↦ Subtype.ext <| Matrix.ext fun r c ↦ by
      by_cases hr : r.val < l * k
      · have h1 := congrFun (congrFun (restrictOptionMatrix_eq_of_partialRefines hR hP₁.2.1) r) c
        have h2 := congrFun (congrFun (restrictOptionMatrix_eq_of_partialRefines hR hP₂.2.1) r) c
        simp only [restrictOptionMatrix_apply, hr, ↓reduceIte] at h1 h2
        exact h1.trans h2.symm
      · exact (eq_none_of_ge hP₁.1 (by omega)).trans (eq_none_of_ge hP₂.1 (by omega)).symm⟩
  exact Nat.card_unique

private def compatibleStageTwoTopEquiv {k l : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    {assign : Fin (k ^ 2) → Finset (Fin (k ^ 2))}
    (hR : IsPartialSudokuRectangle (l * k) (k ^ 2) R) (hl : l < k)
    (hassign : IsRowBlockAssignment l 0 R assign) :
    {P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) //
        IsCompatibleStageTwo l k R assign P} ≃
      {R' : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) //
        IsPartialSudokuRectangle ((l + 1) * k) (k ^ 2) R' ∧
          PartialRefines (fun i j ↦ R i j) (fun i j ↦ R' i j) ∧
          rectStageOneAssignment l R' = assign} where
  toFun := fun ⟨P, hP, hRef, hComp⟩ ↦
    have hP' : IsPartialSudokuRectangle ((l + 1) * k) (k ^ 2) P := by rwa [Nat.add_one_mul]
    have hassign_eq : rectStageOneAssignment l P = assign := funext fun c ↦ by
      have hsub : rectStageOneAssignment l P c ⊆ assign c := fun s' hs' ↦ by
        obtain ⟨i, hi1, hi2, hPi⟩ := mem_rectStageOneAssignment_iff.mp hs'
        obtain ⟨s₀, hs₀, hPi₀⟩ := hComp c i hi1 (by rwa [Nat.add_one_mul] at hi2)
        exact Option.some.inj (hPi.symm.trans hPi₀) ▸ hs₀
      have hcard_eq : (rectStageOneAssignment l P c).card = (assign c).card := by
        have hp_assign := isRowBlockAssignment_rectStageOneAssignment hR hl hP' hRef
        rw [(isRowBlockAssignment_iff.mp hp_assign).1 c,
          (isRowBlockAssignment_iff.mp hassign).1 c]
      exact Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    ⟨P, hP', hRef, hassign_eq⟩
  invFun := fun ⟨R', hR', hRef, hEq⟩ ↦
    ⟨R', by rwa [← Nat.add_one_mul], hRef, fun c i hi1 hi2 ↦ by
      have hi2' : i.val < (l + 1) * k := by rwa [Nat.add_one_mul]
      obtain ⟨s, hs⟩ := hR'.exists_eq_some hi2' c.isLt
      exact ⟨s, hEq ▸ mem_rectStageOneAssignment_iff.mpr ⟨i, hi1, hi2', hs⟩, hs⟩⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-- The Stage 2 bipartite graph on `Fin (k ^ 2) ⊕ Fin (k ^ 2)` for row extension given a partial
Sudoku rectangle `P` and Stage 1 assignment `assign`: column `.inl c` is adjacent to symbol `.inr s`
iff `s ∈ assign c` and `s` has not yet appeared in column `c` of `P`. -/
def stageTwoGraph {k : ℕ}
    (P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))))
    (assign : Fin (k ^ 2) → Finset (Fin (k ^ 2))) :
    SimpleGraph (Fin (k ^ 2) ⊕ Fin (k ^ 2)) where
  Adj u v := match u, v with
    | .inl c, .inr s => s ∈ assign c ∧ ∀ i : Fin (k ^ 2), P i c ≠ some s
    | .inr s, .inl c => s ∈ assign c ∧ ∀ i : Fin (k ^ 2), P i c ≠ some s
    | _, _ => False
  symm.symm u v h := by cases u <;> cases v <;> exact h
  loopless.irrefl u h := by cases u <;> exact h

lemma stageTwoGraph_def {k : ℕ}
    (P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))))
    (assign : Fin (k ^ 2) → Finset (Fin (k ^ 2))) :
    stageTwoGraph P assign =
      { Adj := fun u v ↦ match u, v with
          | .inl c, .inr s => s ∈ assign c ∧ ∀ i : Fin (k ^ 2), P i c ≠ some s
          | .inr s, .inl c => s ∈ assign c ∧ ∀ i : Fin (k ^ 2), P i c ≠ some s
          | _, _ => False
        symm := (stageTwoGraph P assign).symm
        loopless := (stageTwoGraph P assign).loopless } := rfl

@[simp, grind =]
theorem stageTwoGraph_adj_inl_inr {k : ℕ}
    (P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))))
    (assign : Fin (k ^ 2) → Finset (Fin (k ^ 2))) (c s : Fin (k ^ 2)) :
    (stageTwoGraph P assign).Adj (.inl c) (.inr s) ↔
      s ∈ assign c ∧ ∀ i : Fin (k ^ 2), P i c ≠ some s := Iff.rfl

@[simp, grind =]
theorem stageTwoGraph_adj_inr_inl {k : ℕ}
    (P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))))
    (assign : Fin (k ^ 2) → Finset (Fin (k ^ 2))) (s c : Fin (k ^ 2)) :
    (stageTwoGraph P assign).Adj (.inr s) (.inl c) ↔
      s ∈ assign c ∧ ∀ i : Fin (k ^ 2), P i c ≠ some s := Iff.rfl

@[simp]
theorem stageTwoGraph_adj_inl_inl {k : ℕ}
    (P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))))
    (assign : Fin (k ^ 2) → Finset (Fin (k ^ 2))) (c₁ c₂ : Fin (k ^ 2)) :
    ¬ (stageTwoGraph P assign).Adj (.inl c₁) (.inl c₂) := id

@[simp]
theorem stageTwoGraph_adj_inr_inr {k : ℕ}
    (P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))))
    (assign : Fin (k ^ 2) → Finset (Fin (k ^ 2))) (s₁ s₂ : Fin (k ^ 2)) :
    ¬ (stageTwoGraph P assign).Adj (.inr s₁) (.inr s₂) := id

instance instDecidableRelStageTwoGraphAdj {k : ℕ}
    (P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))))
    (assign : Fin (k ^ 2) → Finset (Fin (k ^ 2))) :
    DecidableRel (stageTwoGraph P assign).Adj := fun u v ↦ by
  cases u <;> cases v <;> simp only [stageTwoGraph_def] <;> infer_instance

/-- `stageTwoGraph P assign` is bipartite with parts `Set.range Sum.inl` and
`Set.range Sum.inr`. -/
theorem isBipartiteWith_stageTwoGraph {k : ℕ}
    (P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))))
    (assign : Fin (k ^ 2) → Finset (Fin (k ^ 2))) :
    (stageTwoGraph P assign).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
  isBipartiteWith_of_sum_adj _ (stageTwoGraph_adj_inl_inl P assign)
    (stageTwoGraph_adj_inr_inr P assign)

private lemma card_colsOf_eq {k l : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    {assign : Fin (k ^ 2) → Finset (Fin (k ^ 2))}
    (hassign : IsRowBlockAssignment l 0 R assign) (s : Fin (k ^ 2)) :
    (Finset.univ.filter fun c : Fin (k ^ 2) ↦ s ∈ assign c).card = k := by
  classical
  have hblk_univ : ∀ b : Fin k,
      Finset.univ.biUnion (fun j : Fin k ↦ assign (sudokuBlockEquiv k (b, j))) = Finset.univ := by
    intro b
    have hcard_bi : (Finset.univ.biUnion
        (fun j : Fin k ↦ assign (sudokuBlockEquiv k (b, j)))).card = k ^ 2 := by
      rw [Finset.card_biUnion
        (fun j₁ _ j₂ _ hj ↦ (isRowBlockAssignment_iff.mp hassign).2.2.1 b j₁ j₂ hj)]
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin k)),
          (assign (sudokuBlockEquiv k (b, j))).card = k := fun j _ ↦ by
        simpa using (isRowBlockAssignment_iff.mp hassign).1 (sudokuBlockEquiv k (b, j))
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, sq]
    exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_univ, Fintype.card_fin, hcard_bi])
  have hcol_ex : ∀ b : Fin k, ∃ j : Fin k, s ∈ assign (sudokuBlockEquiv k (b, j)) :=
    fun b ↦ by
      have hs : s ∈ Finset.univ.biUnion (fun j : Fin k ↦ assign (sudokuBlockEquiv k (b, j))) := by
        rw [hblk_univ b]; exact Finset.mem_univ s
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hs; exact ⟨j, hj⟩
  let colOf : Fin k → Fin (k ^ 2) := fun b ↦ sudokuBlockEquiv k (b, (hcol_ex b).choose)
  have hcolOf_inj : Function.Injective colOf := fun _ _ h ↦ by
    simpa [colOf] using congrArg (sudokuBlockIdx k) h
  have himg :
      Finset.univ.filter (fun c : Fin (k ^ 2) ↦ s ∈ assign c) = Finset.univ.image colOf := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hcs
      refine ⟨sudokuBlockIdx k c, ?_⟩
      have huniq : (hcol_ex (sudokuBlockIdx k c)).choose = sudokuCellOffset k c := by
        by_contra hne
        exact Finset.disjoint_left.mp
          ((isRowBlockAssignment_iff.mp hassign).2.2.1 (sudokuBlockIdx k c)
            (hcol_ex (sudokuBlockIdx k c)).choose (sudokuCellOffset k c) hne)
          (hcol_ex (sudokuBlockIdx k c)).choose_spec
          (by simpa only [sudokuBlockEquiv_blockIdx_cellOffset] using hcs)
      dsimp only [colOf]; rw [huniq, sudokuBlockEquiv_blockIdx_cellOffset]
    · rintro ⟨b, rfl⟩; exact (hcol_ex b).choose_spec
  rw [himg, Finset.card_image_of_injective _ hcolOf_inj, Finset.card_univ,
    Fintype.card_fin]

private lemma compatible_col_ne_of_lt {k l : ℕ}
    {R P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    {assign : Fin (k ^ 2) → Finset (Fin (k ^ 2))}
    (hR : IsPartialSudokuRectangle (l * k) (k ^ 2) R)
    (hassign : IsRowBlockAssignment l 0 R assign)
    (hRef : PartialRefines (fun i j ↦ R i j) (fun i j ↦ P i j))
    {c s i : Fin (k ^ 2)} (hs : s ∈ assign c) (hi : i.val < l * k) : P i c ≠ some s := by
  intro hPi
  obtain ⟨s₀, hs₀⟩ := hR.exists_eq_some hi c.isLt
  have hs_eq : s₀ = s := Option.some.inj (((partialRefines_iff.mp hRef) i c s₀ hs₀).symm.trans hPi)
  exact (isRowBlockAssignment_iff.mp hassign).2.1 c s hs i (hs_eq ▸ hs₀)

/-- When `P` is a Stage 2 partial extension of `R` compatible with `assign` on the first `t ≤ k`
rows of row block `l`, `stageTwoGraph P assign` is `(k - t)`-regular on both vertex parts. -/
theorem isRegularOfDegree_stageTwoGraph {k l t : ℕ}
    {R P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    {assign : Fin (k ^ 2) → Finset (Fin (k ^ 2))}
    (hR : IsPartialSudokuRectangle (l * k) (k ^ 2) R) (hl : l < k) (ht : t ≤ k)
    (hassign : IsRowBlockAssignment l 0 R assign)
    (hP : IsPartialSudokuRectangle (l * k + t) (k ^ 2) P)
    (hRef : PartialRefines (fun i j ↦ R i j) (fun i j ↦ P i j))
    (hComp : ∀ c i : Fin (k ^ 2),
      l * k ≤ i.val → i.val < l * k + t → ∃ s ∈ assign c, P i c = some s) :
    (stageTwoGraph P assign).IsRegularOfDegree (k - t) := by
  classical
  have hk2 : l * k + t ≤ k ^ 2 := by
    have h1 : (l + 1) * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k hl
    rw [Nat.add_one_mul] at h1; omega
  intro u; rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases u with
  | inl c =>
    let symAt : Fin t → Fin (k ^ 2) := fun t' ↦
      (P ⟨l * k + t'.val, by have := t'.isLt; omega⟩ c).get
        ((hP.isSome_iff _ _).mpr ⟨Nat.add_lt_add_left t'.isLt _, c.isLt⟩)
    have hsym_eq : ∀ t' : Fin t, P ⟨l * k + t'.val, by have := t'.isLt; omega⟩ c =
        some (symAt t') := fun _ ↦ (Option.some_get _).symm
    have hsym_inj : Function.Injective symAt := fun t₁ t₂ h ↦ by
      have heq := hP.isPartialSudokuSquare.col_inj (hsym_eq t₁)
        ((hsym_eq t₂).trans (congrArg some h).symm)
      have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)
    let used : Finset (Fin (k ^ 2)) := Finset.univ.image symAt
    have hused_sub : used ⊆ assign c := fun s hs ↦ by
      obtain ⟨t', _, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨s₀, hs₀, hPs₀⟩ := hComp c ⟨l * k + t'.val, by have := t'.isLt; omega⟩
        (Nat.le_add_right _ _) (Nat.add_lt_add_left t'.isLt _)
      exact Option.some.inj ((hsym_eq t').symm.trans hPs₀) ▸ hs₀
    have hused_eq : assign c \ used =
        (assign c).filter fun s ↦ ∀ i : Fin (k ^ 2), P i c ≠ some s := by
      ext s; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
        true_and, not_exists, used]
      refine ⟨fun ⟨hs, hnot⟩ ↦ ⟨hs, fun i hPi ↦ ?_⟩, fun ⟨hs, hall⟩ ↦ ⟨hs, fun t' ht' ↦ ?_⟩⟩
      · have hilt : i.val < l * k + t := ((hP.isSome_iff i c).mp (by rw [hPi]; rfl)).1
        by_cases hi_lk : i.val < l * k
        · exact compatible_col_ne_of_lt hR hassign hRef hs hi_lk hPi
        · let t' : Fin t := ⟨i.val - l * k, by omega⟩
          have hi_eq : (⟨l * k + t'.val, by have := t'.isLt; omega⟩ : Fin (k ^ 2)) = i :=
            Fin.ext (by dsimp only [t']; omega)
          exact hnot t' (Option.some.inj ((hsym_eq t').symm.trans (hi_eq.symm ▸ hPi)))
      · exact hall ⟨l * k + t'.val, by have := t'.isLt; omega⟩ (hsym_eq t' ▸ congrArg some ht')
    have hnb : (stageTwoGraph P assign).neighborFinset (.inl c) =
        (assign c \ used).map Function.Embedding.inr := by
      ext v; cases v with
      | inl _ => simp
      | inr s => simp [SimpleGraph.mem_neighborFinset, hused_eq]
    rw [hnb, Finset.card_map, Finset.card_sdiff, Finset.inter_eq_left.mpr hused_sub,
      (isRowBlockAssignment_iff.mp hassign).1 c, Nat.sub_zero,
      Finset.card_image_of_injective _ hsym_inj, Finset.card_univ, Fintype.card_fin]
  | inr s =>
    let colsOf : Finset (Fin (k ^ 2)) := Finset.univ.filter fun c : Fin (k ^ 2) ↦ s ∈ assign c
    let colOfRow : Fin t → Fin (k ^ 2) := fun t' ↦
      (hP.existsUnique_col_eq_some (r := ⟨l * k + t'.val, by have := t'.isLt; omega⟩)
        (Nat.add_lt_add_left t'.isLt _) s).choose
    have hcol_spec : ∀ t' : Fin t,
        P ⟨l * k + t'.val, by have := t'.isLt; omega⟩ (colOfRow t') = some s := fun t' ↦
      (hP.existsUnique_col_eq_some (r := ⟨l * k + t'.val, by have := t'.isLt; omega⟩)
        (Nat.add_lt_add_left t'.isLt _) s).choose_spec.1
    have hcol_inj : Function.Injective colOfRow := fun t₁ t₂ h ↦ by
      have heq := hP.isPartialSudokuSquare.col_inj (hcol_spec t₁) (h ▸ hcol_spec t₂)
      have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)
    let hitCols : Finset (Fin (k ^ 2)) := Finset.univ.image colOfRow
    have hhit_sub : hitCols ⊆ colsOf := fun c hc ↦ by
      obtain ⟨t', _, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨s₀, hs₀, hPs₀⟩ := hComp (colOfRow t') ⟨l * k + t'.val, by have := t'.isLt; omega⟩
        (Nat.le_add_right _ _) (Nat.add_lt_add_left t'.isLt _)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Option.some.inj ((hcol_spec t').symm.trans hPs₀)) ▸ hs₀⟩
    have hdiff_eq : colsOf \ hitCols =
        Finset.univ.filter fun c : Fin (k ^ 2) ↦
          s ∈ assign c ∧ ∀ i : Fin (k ^ 2), P i c ≠ some s := by
      ext c; simp only [colsOf, hitCols, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_image, not_exists]
      refine ⟨fun ⟨hs, hnot⟩ ↦ ⟨hs, fun i hPi ↦ ?_⟩, fun ⟨hs, hall⟩ ↦ ⟨hs, fun t' hc ↦ ?_⟩⟩
      · have hilt : i.val < l * k + t := ((hP.isSome_iff i c).mp (by rw [hPi]; rfl)).1
        by_cases hi_lk : i.val < l * k
        · exact compatible_col_ne_of_lt hR hassign hRef hs hi_lk hPi
        · let t' : Fin t := ⟨i.val - l * k, by omega⟩
          have hi_eq : (⟨l * k + t'.val, by have := t'.isLt; omega⟩ : Fin (k ^ 2)) = i :=
            Fin.ext (by dsimp only [t']; omega)
          exact hnot t' (hP.isPartialSudokuSquare.row_inj (hi_eq ▸ hcol_spec t') hPi)
      · exact hall ⟨l * k + t'.val, by have := t'.isLt; omega⟩ (hc ▸ hcol_spec t')
    have hnb : (stageTwoGraph P assign).neighborFinset (.inr s) =
        (colsOf \ hitCols).map Function.Embedding.inl := by
      ext v; cases v with
      | inl _ => simp [SimpleGraph.mem_neighborFinset, hdiff_eq]
      | inr _ => simp
    rw [hnb, Finset.card_map, Finset.card_sdiff, Finset.inter_eq_left.mpr hhit_sub,
      card_colsOf_eq hassign s, Finset.card_image_of_injective _ hcol_inj, Finset.card_univ,
      Fintype.card_fin]

private noncomputable def stageTwoStepEquiv {k l t : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    {assign : Fin (k ^ 2) → Finset (Fin (k ^ 2))}
    (hR : IsPartialSudokuRectangle (l * k) (k ^ 2) R) (hl : l < k) (ht : t < k)
    (hassign : IsRowBlockAssignment l 0 R assign)
    (P : {P : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) //
      IsCompatibleStageTwo l t R assign P}) :
    {P' : {P' : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) //
        IsCompatibleStageTwo l (t + 1) R assign P'} //
        restrictOptionMatrix (l * k + t) P'.1 = P.1} ≃
      {g : Fin (k ^ 2) ≃ Fin (k ^ 2) //
        ∀ c : Fin (k ^ 2), (stageTwoGraph P.1 assign).Adj (.inl c) (.inr (g c))} := by
  have hk2 : l * k + (t + 1) ≤ k ^ 2 := by
    have h1 : (l + 1) * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k hl
    rw [Nat.add_one_mul] at h1; omega
  let r₀ : Fin (k ^ 2) := ⟨l * k + t, by omega⟩
  let toFun : {P' : {P' // IsCompatibleStageTwo l (t + 1) R assign P'} //
        restrictOptionMatrix (l * k + t) P'.1 = P.1} →
      {g : Fin (k ^ 2) ≃ Fin (k ^ 2) //
        ∀ c : Fin (k ^ 2), (stageTwoGraph P.1 assign).Adj (.inl c) (.inr (g c))} :=
    fun ⟨⟨P', hP', _, hComp'⟩, hEq⟩ ↦
      let f : Fin (k ^ 2) → Fin (k ^ 2) := fun c ↦
        (P' r₀ c).get ((hP'.isSome_iff r₀ c).mpr ⟨by dsimp [r₀]; omega, c.isLt⟩)
      have hf_eq : ∀ c : Fin (k ^ 2), P' r₀ c = some (f c) := fun _ ↦ (Option.some_get _).symm
      have hf_inj : Function.Injective f := fun c₁ c₂ h ↦
        hP'.isPartialSudokuSquare.row_inj (hf_eq c₁) ((hf_eq c₂).trans (congrArg some h).symm)
      ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun c ↦ by
        rw [stageTwoGraph_adj_inl_inr]; refine ⟨?_, fun i hPi ↦ ?_⟩
        · obtain ⟨s, hs, hPs⟩ := hComp' c r₀ (Nat.le_add_right _ _) (by dsimp [r₀]; omega)
          have hfs : f c = s := Option.some.inj ((hf_eq c).symm.trans hPs)
          change f c ∈ assign c; rw [hfs]; exact hs
        · have hi_lt : i.val < l * k + t := ((P.2.1.isSome_iff i c).mp (by rw [hPi]; rfl)).1
          have hP'i : P' i c = some (f c) := by
            have hPi_eq := congrFun (congrFun hEq i) c
            simp only [restrictOptionMatrix_apply, hi_lt, ↓reduceIte] at hPi_eq
            exact hPi_eq.trans hPi
          have hv := congrArg Fin.val (hP'.isPartialSudokuSquare.col_inj hP'i (hf_eq c))
          dsimp only [r₀] at hv; omega⟩
  let invFun : {g : Fin (k ^ 2) ≃ Fin (k ^ 2) //
        ∀ c : Fin (k ^ 2), (stageTwoGraph P.1 assign).Adj (.inl c) (.inr (g c))} →
      {P' : {P' // IsCompatibleStageTwo l (t + 1) R assign P'} //
        restrictOptionMatrix (l * k + t) P'.1 = P.1} :=
    fun ⟨g, hg⟩ ↦
      let P' : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) :=
        Matrix.of fun r c ↦ if r.val = l * k + t then some (g c) else P.1 r c
      have hg_adj : ∀ c, g c ∈ assign c ∧ ∀ i : Fin (k ^ 2), P.1 i c ≠ some (g c) := fun c ↦
        (stageTwoGraph_adj_inl_inr P.1 assign c (g c)).mp (hg c)
      have hP'_row : ∀ r c₁ c₂ s, P' r c₁ = some s → P' r c₂ = some s → c₁ = c₂ := by
        intro r c₁ c₂ s h₁ h₂; dsimp only [P', Matrix.of_apply] at h₁ h₂
        split_ifs at h₁ h₂
        · exact g.injective ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
        · exact P.2.1.isPartialSudokuSquare.row_inj h₁ h₂
      have hP'_col : ∀ c r₁ r₂ s, P' r₁ c = some s → P' r₂ c = some s → r₁ = r₂ := by
        intro c r₁ r₂ s h₁ h₂; dsimp only [P', Matrix.of_apply] at h₁ h₂
        split_ifs at h₁ with hr₁ <;> split_ifs at h₂ with hr₂
        · exact Fin.ext (hr₁.trans hr₂.symm)
        · exact False.elim ((hg_adj c).2 r₂ (h₂.trans (Option.some.inj h₁ ▸ rfl)))
        · exact False.elim ((hg_adj c).2 r₁ (h₁.trans (Option.some.inj h₂ ▸ rfl)))
        · exact P.2.1.isPartialSudokuSquare.col_inj h₁ h₂
      have hP'_blk : ∀ b₁ b₂ : Fin k, ∀ p₁ p₂ : Fin k × Fin k, ∀ s : Fin (k ^ 2),
          P' (sudokuBlockEquiv k (b₁, p₁.1)) (sudokuBlockEquiv k (b₂, p₁.2)) = some s →
          P' (sudokuBlockEquiv k (b₁, p₂.1)) (sudokuBlockEquiv k (b₂, p₂.2)) = some s →
          p₁ = p₂ := by
        intro b₁ b₂ p₁ p₂ s h₁ h₂
        have hcross : ∀ q₁ q₂ : Fin k × Fin k,
            (sudokuBlockEquiv k (b₁, q₁.1)).val = l * k + t →
            (sudokuBlockEquiv k (b₁, q₂.1)).val ≠ l * k + t →
            some (g (sudokuBlockEquiv k (b₂, q₁.2))) = some s →
            P.1 (sudokuBlockEquiv k (b₁, q₂.1)) (sudokuBlockEquiv k (b₂, q₂.2)) = some s →
            False := by
          intro q₁ q₂ hq₁ _ hgs hPq₂
          let col₁ := sudokuBlockEquiv k (b₂, q₁.2)
          let row₂ := sudokuBlockEquiv k (b₁, q₂.1); let col₂ := sudokuBlockEquiv k (b₂, q₂.2)
          have hb₁_eq : b₁.val = l := by
            rw [← sudokuBlockIdx_sudokuBlockEquiv k b₁ q₁.1]
            exact blockIdx_eq_of_val_lt (by omega) (by rw [hq₁, Nat.add_one_mul]; omega)
          have hr₂_ge : l * k ≤ row₂.val := by
            rw [sudokuBlockEquiv_apply_eq, hb₁_eq]; exact Nat.le_add_right _ _
          have hr₂_lt : row₂.val < l * k + t :=
            ((P.2.1.isSome_iff row₂ col₂).mp (by rw [hPq₂]; rfl)).1
          obtain ⟨s₂, hs₂, hPs₂⟩ := P.2.2.2 col₂ row₂ hr₂_ge hr₂_lt
          have hq_col : q₁.2 = q₂.2 := by
            by_contra hne
            exact Finset.disjoint_left.mp
              ((isRowBlockAssignment_iff.mp hassign).2.2.1 b₂ q₁.2 q₂.2 hne)
              (Option.some.inj hgs ▸ (hg_adj col₁).1) (Option.some.inj (hPq₂.symm.trans hPs₂) ▸ hs₂)
          have hcol_eq : col₁ = col₂ := congrArg (fun j ↦ sudokuBlockEquiv k (b₂, j)) hq_col
          have hgs' : g col₂ = s := by rw [← hcol_eq]; exact Option.some.inj hgs
          exact (hg_adj col₂).2 row₂ (hPq₂.trans (congrArg some hgs'.symm))
        dsimp only [P', Matrix.of_apply] at h₁ h₂
        split_ifs at h₁ with hi₁ <;> split_ifs at h₂ with hi₂
        · have hblk1 : (b₁, p₁.1) = (b₁, p₂.1) :=
            (sudokuBlockEquiv k).injective (Fin.ext (hi₁.trans hi₂.symm))
          have hp1 : p₁.1 = p₂.1 := (Prod.mk.inj hblk1).2
          have hblk2 : (b₂, p₁.2) = (b₂, p₂.2) := (sudokuBlockEquiv k).injective
            (g.injective ((Option.some.inj h₁).trans (Option.some.inj h₂).symm))
          have hp2 : p₁.2 = p₂.2 := (Prod.mk.inj hblk2).2
          exact Prod.ext hp1 hp2
        · exact False.elim (hcross p₁ p₂ hi₁ hi₂ h₁ h₂)
        · exact False.elim (hcross p₂ p₁ hi₂ hi₁ h₂ h₁)
        · exact P.2.1.isPartialSudokuSquare.2 b₁ b₂ p₁ p₂ s h₁ h₂
      have hP'_rect : IsPartialSudokuRectangle (l * k + (t + 1)) (k ^ 2) P' := by
        rw [isPartialSudokuRectangle_iff]
        refine ⟨hk2, le_rfl, isPartialSudokuSquare_iff.mpr ⟨⟨hP'_row, hP'_col⟩, hP'_blk⟩,
          fun r c ↦ ?_⟩
        dsimp only [P', Matrix.of_apply]; split_ifs with hr
        · simp only [Option.isSome_some, true_iff]; exact ⟨by omega, c.isLt⟩
        · rw [P.2.1.isSome_iff r c]
          exact ⟨fun ⟨_, hc⟩ ↦ ⟨by omega, hc⟩, fun ⟨_, hc⟩ ↦ ⟨by omega, hc⟩⟩
      have hP'_ref : PartialRefines (fun i j ↦ R i j) (fun i j ↦ P' i j) := by
        rw [partialRefines_iff]; intro r c s hRrc
        have hr_lt : r.val < l * k := ((hR.isSome_iff r c).mp (by rw [hRrc]; rfl)).1
        dsimp only [P', Matrix.of_apply]; split_ifs with hr
        · omega
        · exact (partialRefines_iff.mp P.2.2.1) r c s hRrc
      have hP'_comp : ∀ c i : Fin (k ^ 2),
          l * k ≤ i.val → i.val < l * k + (t + 1) → ∃ s ∈ assign c, P' i c = some s := by
        intro c i hi1 hi2; dsimp only [P', Matrix.of_apply]; split_ifs with hi
        · exact ⟨g c, (hg_adj c).1, rfl⟩
        · exact P.2.2.2 c i hi1 (by omega)
      have hP'_eq : restrictOptionMatrix (l * k + t) P' = P.1 := by
        refine Matrix.ext fun r c ↦ ?_
        simp only [restrictOptionMatrix_apply, P', Matrix.of_apply]
        split_ifs with h1 h2
        · omega
        · rfl
        · exact (eq_none_of_ge P.2.1 h1).symm
      ⟨⟨P', hP'_rect, hP'_ref, hP'_comp⟩, hP'_eq⟩
  refine ⟨toFun, invFun, fun ⟨⟨P', hP', _, _⟩, hEq⟩ ↦ ?_, fun ⟨g, _⟩ ↦ ?_⟩
  · apply Subtype.ext; apply Subtype.ext; refine Matrix.ext fun r c ↦ ?_
    dsimp only [toFun, invFun, Matrix.of_apply]; split_ifs with hr
    · have hr0_eq : r₀ = r := Fin.ext (by dsimp only [r₀]; exact hr.symm)
      subst hr0_eq
      exact Option.some_get ((hP'.isSome_iff r₀ c).mpr ⟨by omega, c.isLt⟩)
    · by_cases hlt : r.val < l * k + t
      · have hP_eq := congrFun (congrFun hEq r) c
        simp only [restrictOptionMatrix_apply, hlt, ↓reduceIte] at hP_eq
        exact hP_eq.symm
      · exact (eq_none_of_ge P.2.1 hlt).trans (eq_none_of_ge hP' (by omega)).symm
  · apply Subtype.ext; ext c; simp [toFun, invFun, r₀]

private lemma stageTwoStep_card_bounds {k l t : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    {assign : Fin (k ^ 2) → Finset (Fin (k ^ 2))}
    (hR : IsPartialSudokuRectangle (l * k) (k ^ 2) R) (hl : l < k) (ht : t < k)
    (hassign : IsRowBlockAssignment l 0 R assign) :
    Nat.card {P // IsCompatibleStageTwo l t R assign P} *
        SimpleGraph.minBipartitePerfectMatchings (k ^ 2) (k - t) ≤
      Nat.card {P' // IsCompatibleStageTwo l (t + 1) R assign P'} ∧
    Nat.card {P' // IsCompatibleStageTwo l (t + 1) R assign P'} ≤
      Nat.card {P // IsCompatibleStageTwo l t R assign P} *
        SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) (k - t) := by
  classical
  let _ : Fintype {P // IsCompatibleStageTwo l t R assign P} := Fintype.ofFinite _
  let _ : Fintype {P' // IsCompatibleStageTwo l (t + 1) R assign P'} := Fintype.ofFinite _
  let _ : ∀ P : {P // IsCompatibleStageTwo l t R assign P},
      Fintype {P' : {P' // IsCompatibleStageTwo l (t + 1) R assign P'} //
        restrictOptionMatrix (l * k + t) P'.1 = P.1} := fun _ ↦ Fintype.ofFinite _
  let proj : {P' // IsCompatibleStageTwo l (t + 1) R assign P'} →
      {P // IsCompatibleStageTwo l t R assign P} :=
    fun P' ↦ ⟨restrictOptionMatrix (l * k + t) P'.1,
      isPartialSudokuRectangle_restrictOptionMatrix (Nat.le_succ _) P'.2.1,
      by
        rw [partialRefines_iff]; intro r c s hRrc
        have hr_lt : r.val < l * k := ((hR.isSome_iff r c).mp (by rw [hRrc]; rfl)).1
        simp only [restrictOptionMatrix_apply, show r.val < l * k + t by omega, ↓reduceIte]
        exact (partialRefines_iff.mp P'.2.2.1) r c s hRrc,
      fun c i hi1 hi2 ↦ by
        simp only [restrictOptionMatrix_apply, hi2, ↓reduceIte]
        exact P'.2.2.2 c i hi1 (lt_trans hi2 (Nat.lt_succ_self _))⟩
  have heqv : (Σ P : {P // IsCompatibleStageTwo l t R assign P},
        {P' : {P' // IsCompatibleStageTwo l (t + 1) R assign P'} //
          restrictOptionMatrix (l * k + t) P'.1 = P.1}) ≃
      {P' // IsCompatibleStageTwo l (t + 1) R assign P'} :=
    (Equiv.sigmaCongrRight fun P ↦ Equiv.subtypeEquivRight fun P' ↦ by
      simp [proj, Subtype.ext_iff]).trans (Equiv.sigmaFiberEquiv proj)
  have hsum : Nat.card {P' // IsCompatibleStageTwo l (t + 1) R assign P'} =
      ∑ P : {P // IsCompatibleStageTwo l t R assign P},
        (stageTwoGraph P.1 assign).perfectMatchingCount := by
    rw [← Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (stageTwoStepEquiv hR hl ht hassign P),
      perfectMatchingCount_sum_eq_natCard (isBipartiteWith_stageTwoGraph P.1 assign)]
  rw [hsum]
  have hcard_mul : ∀ m : ℕ, Nat.card {P // IsCompatibleStageTwo l t R assign P} * m =
      ∑ _P : {P // IsCompatibleStageTwo l t R assign P}, m := fun m ↦ by
    rw [Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hcard_mul _, hcard_mul _]
  exact ⟨Finset.sum_le_sum fun P _ ↦ (min_le_perfectMatchingCount_le_max
      (isBipartiteWith_stageTwoGraph P.1 assign)
      (isRegularOfDegree_stageTwoGraph hR hl ht.le hassign P.2.1 P.2.2.1 P.2.2.2)).1,
    Finset.sum_le_sum fun P _ ↦ (min_le_perfectMatchingCount_le_max
      (isBipartiteWith_stageTwoGraph P.1 assign)
      (isRegularOfDegree_stageTwoGraph hR hl ht.le hassign P.2.1 P.2.2.1 P.2.2.2)).2⟩

private lemma stageTwo_prod_Ioc_bounds {k l : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    {assign : Fin (k ^ 2) → Finset (Fin (k ^ 2))}
    (hR : IsPartialSudokuRectangle (l * k) (k ^ 2) R) (hl : l < k)
    (hassign : IsRowBlockAssignment l 0 R assign) :
    ∀ t ≤ k,
      ∏ r ∈ Finset.Ioc (k - t) k, SimpleGraph.minBipartitePerfectMatchings (k ^ 2) r ≤
        Nat.card {P // IsCompatibleStageTwo l t R assign P} ∧
      Nat.card {P // IsCompatibleStageTwo l t R assign P} ≤
        ∏ r ∈ Finset.Ioc (k - t) k, SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) r := by
  intro t; induction t with
  | zero => intro _; simp [card_compatibleStageTwo_zero hR assign]
  | succ t ih =>
    intro ht
    obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le ht)
    obtain ⟨hstep1, hstep2⟩ := stageTwoStep_card_bounds hR hl ht hassign
    have hIoc : Finset.Ioc (k - (t + 1)) k = insert (k - t) (Finset.Ioc (k - t) k) := by
      ext d; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hIoc, Finset.prod_insert (by simp)]
    refine ⟨?_, ?_⟩
    · calc SimpleGraph.minBipartitePerfectMatchings (k ^ 2) (k - t) *
            ∏ r ∈ Finset.Ioc (k - t) k, SimpleGraph.minBipartitePerfectMatchings (k ^ 2) r
          = (∏ r ∈ Finset.Ioc (k - t) k, SimpleGraph.minBipartitePerfectMatchings (k ^ 2) r) *
              SimpleGraph.minBipartitePerfectMatchings (k ^ 2) (k - t) := mul_comm _ _
        _ ≤ Nat.card {P // IsCompatibleStageTwo l t R assign P} *
              SimpleGraph.minBipartitePerfectMatchings (k ^ 2) (k - t) :=
            Nat.mul_le_mul_right _ ih1
        _ ≤ Nat.card {P' // IsCompatibleStageTwo l (t + 1) R assign P'} := hstep1
    · calc Nat.card {P' // IsCompatibleStageTwo l (t + 1) R assign P'}
          ≤ Nat.card {P // IsCompatibleStageTwo l t R assign P} *
              SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) (k - t) := hstep2
        _ ≤ (∏ r ∈ Finset.Ioc (k - t) k, SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) r) *
              SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) (k - t) :=
            Nat.mul_le_mul_right _ ih2
        _ = ∏ r ∈ insert (k - t) (Finset.Ioc (k - t) k),
              SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) r := by
            rw [Finset.prod_insert (by simp), mul_comm]

private lemma block_extension_card_bounds {k l : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle (l * k) (k ^ 2) R) (hl : l < k) :
    SimpleGraph.minBipartitePerfectMatchings (k ^ 2) (k ^ 2 - l * k) ^ k *
        ∏ r ∈ Finset.Icc 1 k, SimpleGraph.minBipartitePerfectMatchings (k ^ 2) r ≤
      Nat.card {R' : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) //
        IsPartialSudokuRectangle ((l + 1) * k) (k ^ 2) R' ∧
          PartialRefines (fun i j ↦ R i j) (fun i j ↦ R' i j)} * (k.factorial ^ k) ^ k ∧
    Nat.card {R' : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) //
        IsPartialSudokuRectangle ((l + 1) * k) (k ^ 2) R' ∧
          PartialRefines (fun i j ↦ R i j) (fun i j ↦ R' i j)} * (k.factorial ^ k) ^ k ≤
      SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) (k ^ 2 - l * k) ^ k *
        ∏ r ∈ Finset.Icc 1 k, SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) r := by
  classical
  let _ : Fintype {assign : Fin (k ^ 2) → Finset (Fin (k ^ 2)) //
      IsRowBlockAssignment l 0 R assign} := Fintype.ofFinite _
  let _ : Fintype {R' : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) //
      IsPartialSudokuRectangle ((l + 1) * k) (k ^ 2) R' ∧
        PartialRefines (fun i j ↦ R i j) (fun i j ↦ R' i j)} := Fintype.ofFinite _
  let proj : {R' // IsPartialSudokuRectangle ((l + 1) * k) (k ^ 2) R' ∧
        PartialRefines (fun i j ↦ R i j) (fun i j ↦ R' i j)} →
      {assign // IsRowBlockAssignment l 0 R assign} := fun R' ↦
    ⟨rectStageOneAssignment l R'.1, isRowBlockAssignment_rectStageOneAssignment hR hl R'.2.1 R'.2.2⟩
  let heqv :
      (Σ assign : {assign // IsRowBlockAssignment l 0 R assign},
        {R' : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) //
          IsPartialSudokuRectangle ((l + 1) * k) (k ^ 2) R' ∧
            PartialRefines (fun i j ↦ R i j) (fun i j ↦ R' i j) ∧
            rectStageOneAssignment l R' = assign.1}) ≃
      {R' // IsPartialSudokuRectangle ((l + 1) * k) (k ^ 2) R' ∧
        PartialRefines (fun i j ↦ R i j) (fun i j ↦ R' i j)} :=
    (Equiv.sigmaCongrRight fun assign ↦
      { toFun := fun ⟨R', hR', hRef, hEq⟩ ↦ ⟨⟨R', hR', hRef⟩, Subtype.ext hEq⟩
        invFun := fun ⟨⟨R', hR', hRef⟩, hEq⟩ ↦ ⟨R', hR', hRef, congrArg Subtype.val hEq⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }).trans (Equiv.sigmaFiberEquiv proj)
  have hIcc : Finset.Icc 1 k = Finset.Ioc (k - k) k := by ext d; simp; omega
  have hfib_bounds : ∀ assign : {assign // IsRowBlockAssignment l 0 R assign},
      ∏ r ∈ Finset.Icc 1 k, SimpleGraph.minBipartitePerfectMatchings (k ^ 2) r ≤
        Nat.card {R' // IsPartialSudokuRectangle ((l + 1) * k) (k ^ 2) R' ∧
          PartialRefines (fun i j ↦ R i j) (fun i j ↦ R' i j) ∧
          rectStageOneAssignment l R' = assign.1} ∧
      Nat.card {R' // IsPartialSudokuRectangle ((l + 1) * k) (k ^ 2) R' ∧
          PartialRefines (fun i j ↦ R i j) (fun i j ↦ R' i j) ∧
          rectStageOneAssignment l R' = assign.1} ≤
        ∏ r ∈ Finset.Icc 1 k, SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) r := fun assign ↦ by
    have hb := stageTwo_prod_Ioc_bounds hR hl assign.2 k le_rfl
    rw [← hIcc] at hb
    rwa [← Nat.card_congr (compatibleStageTwoTopEquiv hR hl assign.2)]
  have hsum : Nat.card {R' // IsPartialSudokuRectangle ((l + 1) * k) (k ^ 2) R' ∧
        PartialRefines (fun i j ↦ R i j) (fun i j ↦ R' i j)} =
      ∑ assign : {assign // IsRowBlockAssignment l 0 R assign},
        Nat.card {R' // IsPartialSudokuRectangle ((l + 1) * k) (k ^ 2) R' ∧
          PartialRefines (fun i j ↦ R i j) (fun i j ↦ R' i j) ∧
          rectStageOneAssignment l R' = assign.1} := by
    rw [← Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun assign _ ↦ ?_
    rw [← Nat.card_eq_fintype_card]
  have hconst : ∀ m : ℕ, Nat.card {assign // IsRowBlockAssignment l 0 R assign} * m =
      ∑ _assign : {assign // IsRowBlockAssignment l 0 R assign}, m := fun m ↦ by
    rw [Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hsum_lb : Nat.card {assign // IsRowBlockAssignment l 0 R assign} *
      ∏ r ∈ Finset.Icc 1 k, SimpleGraph.minBipartitePerfectMatchings (k ^ 2) r ≤
      Nat.card {R' // IsPartialSudokuRectangle ((l + 1) * k) (k ^ 2) R' ∧
        PartialRefines (fun i j ↦ R i j) (fun i j ↦ R' i j)} := by
    rw [hsum, hconst]; exact Finset.sum_le_sum fun a _ ↦ (hfib_bounds a).1
  have hsum_ub : Nat.card {R' // IsPartialSudokuRectangle ((l + 1) * k) (k ^ 2) R' ∧
        PartialRefines (fun i j ↦ R i j) (fun i j ↦ R' i j)} ≤
      Nat.card {assign // IsRowBlockAssignment l 0 R assign} *
        ∏ r ∈ Finset.Icc 1 k, SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) r := by
    rw [hsum, hconst]; exact Finset.sum_le_sum fun a _ ↦ (hfib_bounds a).2
  obtain ⟨hs1_lb, hs1_ub⟩ := stageOne_card_bounds hR
  refine ⟨?_, ?_⟩
  · calc SimpleGraph.minBipartitePerfectMatchings (k ^ 2) (k ^ 2 - l * k) ^ k *
            ∏ r ∈ Finset.Icc 1 k, SimpleGraph.minBipartitePerfectMatchings (k ^ 2) r
        ≤ (Nat.card {assign // IsRowBlockAssignment l 0 R assign} * (k.factorial ^ k) ^ k) *
            ∏ r ∈ Finset.Icc 1 k, SimpleGraph.minBipartitePerfectMatchings (k ^ 2) r :=
          Nat.mul_le_mul_right _ hs1_lb
      _ = (Nat.card {assign // IsRowBlockAssignment l 0 R assign} *
            ∏ r ∈ Finset.Icc 1 k, SimpleGraph.minBipartitePerfectMatchings (k ^ 2) r) *
            (k.factorial ^ k) ^ k := mul_right_comm _ _ _
      _ ≤ Nat.card {R' // IsPartialSudokuRectangle ((l + 1) * k) (k ^ 2) R' ∧
              PartialRefines (fun i j ↦ R i j) (fun i j ↦ R' i j)} * (k.factorial ^ k) ^ k :=
          Nat.mul_le_mul_right _ hsum_lb
  · calc Nat.card {R' // IsPartialSudokuRectangle ((l + 1) * k) (k ^ 2) R' ∧
            PartialRefines (fun i j ↦ R i j) (fun i j ↦ R' i j)} * (k.factorial ^ k) ^ k
        ≤ (Nat.card {assign // IsRowBlockAssignment l 0 R assign} *
            ∏ r ∈ Finset.Icc 1 k, SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) r) *
            (k.factorial ^ k) ^ k := Nat.mul_le_mul_right _ hsum_ub
      _ = (Nat.card {assign // IsRowBlockAssignment l 0 R assign} * (k.factorial ^ k) ^ k) *
            ∏ r ∈ Finset.Icc 1 k, SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) r :=
          mul_right_comm _ _ _
      _ ≤ SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) (k ^ 2 - l * k) ^ k *
            ∏ r ∈ Finset.Icc 1 k, SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) r :=
          Nat.mul_le_mul_right _ hs1_ub

private lemma partialSudokuRectangleCount_block_step_bounds {k l : ℕ} (hl : l < k) :
    partialSudokuRectangleCount k (l * k) *
        (SimpleGraph.minBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * l) ^ k *
          ∏ r ∈ Finset.Icc 1 k, SimpleGraph.minBipartitePerfectMatchings (k ^ 2) r) ≤
      partialSudokuRectangleCount k ((l + 1) * k) * (k.factorial ^ k) ^ k ∧
    partialSudokuRectangleCount k ((l + 1) * k) * (k.factorial ^ k) ^ k ≤
      partialSudokuRectangleCount k (l * k) *
        (SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * l) ^ k *
          ∏ r ∈ Finset.Icc 1 k, SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) r) := by
  classical
  have hmp : l * k ≤ (l + 1) * k := by rw [Nat.add_one_mul]; exact Nat.le_add_right _ _
  rw [partialSudokuRectangleCount_eq_sum_fiber hmp, Finset.sum_mul]
  have hconst : ∀ m : ℕ, partialSudokuRectangleCount k (l * k) * m =
      ∑ _R : {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) //
        IsPartialSudokuRectangle (l * k) (k ^ 2) R}, m := fun m ↦ by
    rw [partialSudokuRectangleCount_def, Nat.card_eq_fintype_card, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
  rw [hconst _, hconst _, mul_comm k l]
  exact ⟨Finset.sum_le_sum fun R _ ↦ (block_extension_card_bounds R.2 hl).1,
    Finset.sum_le_sum fun R _ ↦ (block_extension_card_bounds R.2 hl).2⟩

private lemma prod_range_block_bounds (k : ℕ) :
    ∀ l ≤ k,
      (∏ i ∈ Finset.range l,
          SimpleGraph.minBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * i) ^ k) *
        (∏ r ∈ Finset.Icc 1 k, SimpleGraph.minBipartitePerfectMatchings (k ^ 2) r) ^ l ≤
        partialSudokuRectangleCount k (l * k) * ((k.factorial ^ k) ^ k) ^ l ∧
      partialSudokuRectangleCount k (l * k) * ((k.factorial ^ k) ^ k) ^ l ≤
        (∏ i ∈ Finset.range l,
            SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * i) ^ k) *
          (∏ r ∈ Finset.Icc 1 k, SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) r) ^ l := by
  intro l; induction l with
  | zero => intro _; simp
  | succ l ih =>
    intro hl
    obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hl)
    obtain ⟨hstep1, hstep2⟩ := partialSudokuRectangleCount_block_step_bounds hl
    simp_rw [Finset.prod_range_succ, pow_succ]
    refine ⟨?_, ?_⟩
    · calc ((∏ i ∈ Finset.range l,
                SimpleGraph.minBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * i) ^ k) *
              SimpleGraph.minBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * l) ^ k) *
            ((∏ r ∈ Finset.Icc 1 k, SimpleGraph.minBipartitePerfectMatchings (k ^ 2) r) ^ l *
              ∏ r ∈ Finset.Icc 1 k, SimpleGraph.minBipartitePerfectMatchings (k ^ 2) r)
          = ((∏ i ∈ Finset.range l,
                SimpleGraph.minBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * i) ^ k) *
              (∏ r ∈ Finset.Icc 1 k, SimpleGraph.minBipartitePerfectMatchings (k ^ 2) r) ^ l) *
            (SimpleGraph.minBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * l) ^ k *
              ∏ r ∈ Finset.Icc 1 k, SimpleGraph.minBipartitePerfectMatchings (k ^ 2) r) := by ring
        _ ≤ (partialSudokuRectangleCount k (l * k) * ((k.factorial ^ k) ^ k) ^ l) * _ :=
            Nat.mul_le_mul_right _ ih1
        _ = (partialSudokuRectangleCount k (l * k) *
              (SimpleGraph.minBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * l) ^ k *
                ∏ r ∈ Finset.Icc 1 k, SimpleGraph.minBipartitePerfectMatchings (k ^ 2) r)) *
              ((k.factorial ^ k) ^ k) ^ l := mul_right_comm _ _ _
        _ ≤ (partialSudokuRectangleCount k ((l + 1) * k) * (k.factorial ^ k) ^ k) *
              ((k.factorial ^ k) ^ k) ^ l := Nat.mul_le_mul_right _ hstep1
        _ = partialSudokuRectangleCount k ((l + 1) * k) *
              (((k.factorial ^ k) ^ k) ^ l * (k.factorial ^ k) ^ k) := by ring
    · calc partialSudokuRectangleCount k ((l + 1) * k) *
              (((k.factorial ^ k) ^ k) ^ l * (k.factorial ^ k) ^ k)
          = (partialSudokuRectangleCount k ((l + 1) * k) * (k.factorial ^ k) ^ k) *
              ((k.factorial ^ k) ^ k) ^ l := by ring
        _ ≤ (partialSudokuRectangleCount k (l * k) *
              (SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * l) ^ k *
                ∏ r ∈ Finset.Icc 1 k, SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) r)) *
              ((k.factorial ^ k) ^ k) ^ l := Nat.mul_le_mul_right _ hstep2
        _ = (partialSudokuRectangleCount k (l * k) * ((k.factorial ^ k) ^ k) ^ l) *
              (SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * l) ^ k *
                ∏ r ∈ Finset.Icc 1 k, SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) r) :=
            mul_right_comm _ _ _
        _ ≤ ((∏ i ∈ Finset.range l,
                SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * i) ^ k) *
              (∏ r ∈ Finset.Icc 1 k, SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) r) ^ l) *
            (SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * l) ^ k *
              ∏ r ∈ Finset.Icc 1 k, SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) r) :=
            Nat.mul_le_mul_right _ ih2
        _ = ((∏ i ∈ Finset.range l,
                SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * i) ^ k) *
              SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * l) ^ k) *
            ((∏ r ∈ Finset.Icc 1 k, SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) r) ^ l *
              ∏ r ∈ Finset.Icc 1 k, SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) r) := by ring

private lemma prod_Icc_eq_prod_range {k : ℕ} (f : ℕ → ℕ) :
    ∏ l ∈ Finset.Icc 1 k, f (l - 1) = ∏ i ∈ Finset.range k, f i := by
  refine Finset.prod_bij (fun l _ ↦ l - 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro l hl; rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega
  · intro l₁ hl₁ l₂ hl₂ h; rw [Finset.mem_Icc] at hl₁ hl₂; omega
  · intro i hi; rw [Finset.mem_range] at hi; exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, hi⟩, rfl⟩

/-- Cleared-denominator natural-number form of Equation (1):
`(∏_{l=1}^k m(k², k² - k(l - 1))^k) * (∏_{r=1}^k m(k², r))^k ≤ Sud(k²) * ((k!)^k)^k`. -/
theorem prod_minBipartitePerfectMatchings_le_sudokuSquareCount_mul_factorial (k : ℕ) :
    (∏ l ∈ Finset.Icc 1 k,
        SimpleGraph.minBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * (l - 1)) ^ k) *
      (∏ r ∈ Finset.Icc 1 k, SimpleGraph.minBipartitePerfectMatchings (k ^ 2) r) ^ k ≤
    sudokuSquareCount k * ((k.factorial ^ k) ^ k) ^ k := by
  have hb := (prod_range_block_bounds k k le_rfl).1
  rw [← sq, ← sudokuSquareCount_eq_partialSudokuRectangleCount] at hb
  rwa [prod_Icc_eq_prod_range (fun i ↦
    SimpleGraph.minBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * i) ^ k)]

/-- Cleared-denominator natural-number form of Equation (2):
`Sud(k²) * ((k!)^k)^k ≤ (∏_{l=1}^k M(k², k² - k(l - 1))^k) * (∏_{r=1}^k M(k², r))^k`. -/
theorem sudokuSquareCount_mul_factorial_le_prod_maxBipartitePerfectMatchings (k : ℕ) :
    sudokuSquareCount k * ((k.factorial ^ k) ^ k) ^ k ≤
      (∏ l ∈ Finset.Icc 1 k,
          SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * (l - 1)) ^ k) *
        (∏ r ∈ Finset.Icc 1 k, SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) r) ^ k := by
  have hb := (prod_range_block_bounds k k le_rfl).2
  rw [← sq, ← sudokuSquareCount_eq_partialSudokuRectangleCount] at hb
  rwa [prod_Icc_eq_prod_range (fun i ↦
    SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * i) ^ k)]

private lemma prod_Icc_div_factorial_pow (k : ℕ) (f : ℕ → ℝ) :
    (∏ l ∈ Finset.Icc 1 k, (f l / (k.factorial : ℝ) ^ k) ^ k) =
      (∏ l ∈ Finset.Icc 1 k, f l ^ k) / (((k.factorial : ℝ) ^ k) ^ k) ^ k := by
  have hprod_den : ∏ _l ∈ Finset.Icc 1 k, ((k.factorial : ℝ) ^ k) ^ k =
      (((k.factorial : ℝ) ^ k) ^ k) ^ k := by
    rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  simp_rw [div_pow]
  rw [Finset.prod_div_distrib, hprod_den]

/-- **Equation (1)**:
`∏_{l=1}^k [m(k², k² - k(l - 1)) / (k!)^k]^k * (∏_{r=1}^k m(k², r))^k ≤ Sud(k²)`. -/
theorem prod_minBipartitePerfectMatchings_le_sudokuSquareCount (k : ℕ) :
    (∏ l ∈ Finset.Icc 1 k,
        ((SimpleGraph.minBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * (l - 1)) : ℝ) /
          (k.factorial : ℝ) ^ k) ^ k) *
      (∏ r ∈ Finset.Icc 1 k,
        (SimpleGraph.minBipartitePerfectMatchings (k ^ 2) r : ℝ)) ^ k ≤
    (sudokuSquareCount k : ℝ) := by
  have hden_pos : (0 : ℝ) < (((k.factorial : ℝ) ^ k) ^ k) ^ k := by
    have hk : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    positivity
  have hcast :
      (∏ l ∈ Finset.Icc 1 k,
          (SimpleGraph.minBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * (l - 1)) : ℝ) ^ k) *
        (∏ r ∈ Finset.Icc 1 k,
          (SimpleGraph.minBipartitePerfectMatchings (k ^ 2) r : ℝ)) ^ k ≤
      (sudokuSquareCount k : ℝ) * (((k.factorial : ℝ) ^ k) ^ k) ^ k := by
    exact_mod_cast prod_minBipartitePerfectMatchings_le_sudokuSquareCount_mul_factorial k
  rw [← div_le_iff₀ hden_pos] at hcast
  rwa [prod_Icc_div_factorial_pow, div_mul_eq_mul_div]

/-- **Equation (2)**:
`Sud(k²) ≤ ∏_{l=1}^k [M(k², k² - k(l - 1)) / (k!)^k]^k * (∏_{r=1}^k M(k², r))^k`. -/
theorem sudokuSquareCount_le_prod_maxBipartitePerfectMatchings (k : ℕ) :
    (sudokuSquareCount k : ℝ) ≤
      (∏ l ∈ Finset.Icc 1 k,
          ((SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * (l - 1)) : ℝ) /
            (k.factorial : ℝ) ^ k) ^ k) *
        (∏ r ∈ Finset.Icc 1 k,
          (SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) r : ℝ)) ^ k := by
  have hden_pos : (0 : ℝ) < (((k.factorial : ℝ) ^ k) ^ k) ^ k := by
    have hk : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    positivity
  have hcast :
      (sudokuSquareCount k : ℝ) * (((k.factorial : ℝ) ^ k) ^ k) ^ k ≤
        (∏ l ∈ Finset.Icc 1 k,
            (SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * (l - 1)) : ℝ) ^ k) *
          (∏ r ∈ Finset.Icc 1 k,
            (SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) r : ℝ)) ^ k := by
    exact_mod_cast sudokuSquareCount_mul_factorial_le_prod_maxBipartitePerfectMatchings k
  rw [← le_div_iff₀ hden_pos] at hcast
  rwa [prod_Icc_div_factorial_pow, div_mul_eq_mul_div]

end StageTwoCounting

end Papers.arxiv_1704_08136
