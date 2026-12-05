module

public import PaperLib.Combinatorics.MatchingEnumeration.RegularMatching
public import Papers.arxiv_1704_08136.Sufficient

/-!
# Stage 1 Bipartite Counting Bounds for Sudoku Squares

Exact enumeration of `(m, k², k²)`-Sudoku rectangles, the Stage 1 column-block
`(k² - l * k)`-regular bipartite graph `Papers.arxiv_1704_08136.stageOneBlockGraph`, and the
`(k!)^k`-to-`1` perfect-matching bijection for valid Stage 1 block assignments supporting
Section 5 of Mohammad Mahdian and Ebadollah S. Mahmoodian, *Sudoku Rectangle Completion*
(`arXiv:1704.08136v1`).

## Main declarations

- `Papers.arxiv_1704_08136.partialSudokuRectangleCount`,
  `Papers.arxiv_1704_08136.partialSudokuRectangleCount_def`,
  `Papers.arxiv_1704_08136.partialSudokuRectangleCount_zero`,
  `Papers.arxiv_1704_08136.sudokuSquareCount_eq_partialSudokuRectangleCount`: exact enumeration of
  `(m, k², k²)`-Sudoku rectangles and equivalence with `sudokuSquareCount k` at `m = k²`.
- `Papers.arxiv_1704_08136.IsBlockAssignment`,
  `Papers.arxiv_1704_08136.isBlockAssignment_def`,
  `Papers.arxiv_1704_08136.isBlockAssignment_iff`,
  `Papers.arxiv_1704_08136.stageOneBlockGraph`,
  `Papers.arxiv_1704_08136.isBipartiteWith_stageOneBlockGraph`,
  `Papers.arxiv_1704_08136.isRegularOfDegree_stageOneBlockGraph`,
  `Papers.arxiv_1704_08136.perfectMatchingCount_stageOneBlockGraph_eq`,
  `Papers.arxiv_1704_08136.stageOne_card_bounds`: Stage 1 column-block `(k² - l * k)`-regular
  bipartite graph, `(k!)^k`-to-`1` perfect-matching bijection, and product bounds.

## Source correspondence

Corresponds to the Stage 1 counting step of Section 5 of `main.tex` (`arXiv:1704.08136v1`).
-/

@[expose] public section

open Matrix
open scoped Finset

namespace Papers.arxiv_1704_08136

section BasicCounts

/-- Number of `(m, k², k²)`-Sudoku rectangles of order `k²`. -/
noncomputable def partialSudokuRectangleCount (k m : ℕ) : ℕ :=
  Nat.card {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) //
    IsPartialSudokuRectangle m (k ^ 2) R}

lemma partialSudokuRectangleCount_def (k m : ℕ) :
    partialSudokuRectangleCount k m =
      Nat.card {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) //
        IsPartialSudokuRectangle m (k ^ 2) R} := rfl

private lemma eq_none_of_ge {k m : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle m (k ^ 2) R) {r c : Fin (k ^ 2)} (hr : ¬ r.val < m) :
    R r c = none :=
  hR.eq_none_of_not fun ⟨h, _⟩ ↦ hr h

/-- There is a unique `(0, k², k²)`-Sudoku rectangle for every `k : ℕ`. -/
@[simp]
theorem partialSudokuRectangleCount_zero (k : ℕ) : partialSudokuRectangleCount k 0 = 1 := by
  rw [partialSudokuRectangleCount_def]
  let emptyRect : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) :=
    Matrix.of fun _ _ ↦ none
  have hempty : IsPartialSudokuRectangle 0 (k ^ 2) emptyRect := by
    rw [isPartialSudokuRectangle_iff]
    refine ⟨Nat.zero_le _, le_rfl, isPartialSudokuSquare_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [isPartialLatinSquare_iff]
      exact ⟨fun _ _ _ _ h _ ↦ by simp [emptyRect] at h,
        fun _ _ _ _ h _ ↦ by simp [emptyRect] at h⟩
    · intro _ _ _ _ _ h _; simp [emptyRect] at h
    · intro r c; simp [emptyRect]
  let _ : Nonempty {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) //
      IsPartialSudokuRectangle 0 (k ^ 2) R} := ⟨⟨emptyRect, hempty⟩⟩
  let _ : Subsingleton {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) //
      IsPartialSudokuRectangle 0 (k ^ 2) R} := ⟨fun ⟨R₁, hR₁⟩ ⟨R₂, hR₂⟩ ↦ by
    apply Subtype.ext
    refine Matrix.ext fun r c ↦ ?_
    exact (eq_none_of_ge hR₁ (Nat.not_lt_zero _)).trans
      (eq_none_of_ge hR₂ (Nat.not_lt_zero _)).symm⟩
  exact Nat.card_unique

/-- The number of flat `k² × k²` Sudoku matrices equals the number of `(k², k², k²)`-Sudoku
rectangles. -/
theorem sudokuSquareCount_eq_partialSudokuRectangleCount (k : ℕ) :
    sudokuSquareCount k = partialSudokuRectangleCount k (k ^ 2) := by
  rw [sudokuSquareCount_def, partialSudokuRectangleCount_def]
  let e : {M : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2)) //
        M ∈ sudokuMatrixFinSqFinset k} ≃
      {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) //
        IsPartialSudokuRectangle (k ^ 2) (k ^ 2) R} :=
    { toFun := fun ⟨M, hM⟩ ↦
        ⟨Matrix.of fun r c ↦ some (M r c), isPartialSudokuRectangle_iff.mpr
          ⟨le_rfl, le_rfl,
            isPartialSudokuSquare_some_of_isSudokuMatrixFinSq
              (mem_sudokuMatrixFinSqFinset_iff.mp hM),
            fun r c ↦ by simp [r.isLt, c.isLt]⟩⟩
      invFun := fun ⟨R, hR⟩ ↦
        let M : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2)) :=
          Matrix.of fun r c ↦ (R r c).get ((hR.isSome_iff r c).mpr ⟨r.isLt, c.isLt⟩)
        have hMR : ∀ r c : Fin (k ^ 2), R r c = some (M r c) := fun _ _ ↦ (Option.some_get _).symm
        ⟨M, mem_sudokuMatrixFinSqFinset_iff.mpr <| Matrix.isSudokuMatrixFinSq_iff.mpr
          ⟨fun r c₁ c₂ h ↦
            hR.isPartialSudokuSquare.row_inj (hMR r c₁) ((hMR r c₂).trans (congrArg some h).symm),
          fun c r₁ r₂ h ↦
            hR.isPartialSudokuSquare.col_inj (hMR r₁ c) ((hMR r₂ c).trans (congrArg some h).symm),
          fun b₁ b₂ p₁ p₂ h ↦
            hR.isPartialSudokuSquare.2 b₁ b₂ p₁ p₂ _ (hMR _ _)
              ((hMR _ _).trans (congrArg some h).symm)⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext <| Matrix.ext fun _ _ ↦ rfl
      right_inv := fun ⟨R, hR⟩ ↦ Subtype.ext <| Matrix.ext fun r c ↦ by
        exact Option.some_get ((hR.isSome_iff r c).mpr ⟨r.isLt, c.isLt⟩) }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr e

private lemma card_col_symbols_eq_count {k m : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle m (k ^ 2) R) (c : Fin (k ^ 2)) :
    (Finset.univ.filter fun s : Fin (k ^ 2) ↦ ∃ i : Fin (k ^ 2), R i c = some s).card = m := by
  classical
  let filledAt : Fin m → Fin (k ^ 2) := fun i ↦
    (R ⟨i.val, lt_of_lt_of_le i.isLt hR.1⟩ c).get ((hR.isSome_iff _ _).mpr ⟨i.isLt, c.isLt⟩)
  have hfilledAt_eq : ∀ i : Fin m,
      R ⟨i.val, lt_of_lt_of_le i.isLt hR.1⟩ c = some (filledAt i) :=
    fun _ ↦ (Option.some_get _).symm
  have hfilledAt_inj : Function.Injective filledAt := fun i₁ i₂ h ↦ by
    have heq := hR.isPartialSudokuSquare.col_inj (hfilledAt_eq i₁)
      ((hfilledAt_eq i₂).trans (congrArg some h).symm)
    exact Fin.ext (congrArg (fun x : Fin (k ^ 2) ↦ x.val) heq)
  have himg : Finset.univ.filter (fun s : Fin (k ^ 2) ↦ ∃ i : Fin (k ^ 2), R i c = some s) =
      Finset.univ.image filledAt := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨i, hi⟩
      have hilt : i.val < m := ((hR.isSome_iff i c).mp (by rw [hi]; rfl)).1
      exact ⟨⟨i.val, hilt⟩, Option.some.inj ((hfilledAt_eq ⟨i.val, hilt⟩).symm.trans hi)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, hfilledAt_eq i⟩
  rw [himg, Finset.card_image_of_injective _ hfilledAt_inj, Finset.card_univ, Fintype.card_fin]

/-- Any simple graph on `Fin N ⊕ Fin N` with no edges inside `Sum.inl` or inside `Sum.inr` is
bipartite with parts `Set.range Sum.inl` and `Set.range Sum.inr`. -/
lemma isBipartiteWith_of_sum_adj {N : ℕ} (G : SimpleGraph (Fin N ⊕ Fin N))
    (h_inl : ∀ i j, ¬ G.Adj (.inl i) (.inl j)) (h_inr : ∀ i j, ¬ G.Adj (.inr i) (.inr j)) :
    G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨Set.disjoint_left.mpr ?_, fun u v hadj ↦ ?_⟩
  · rintro _ ⟨_, rfl⟩ ⟨_, h⟩; exact Sum.inl_ne_inr h.symm
  · cases u <;> cases v
    · exact False.elim (h_inl _ _ hadj)
    · exact Or.inl ⟨Set.mem_range_self _, Set.mem_range_self _⟩
    · exact Or.inr ⟨Set.mem_range_self _, Set.mem_range_self _⟩
    · exact False.elim (h_inr _ _ hadj)

/-- Expresses `G.perfectMatchingCount` on a bipartite graph on `Fin N ⊕ Fin N` as the cardinality
of the subtype of bijections `g : Fin N ≃ Fin N` satisfying `G.Adj (.inl i) (.inr (g i))`. -/
lemma perfectMatchingCount_sum_eq_natCard {N : ℕ}
    {G : SimpleGraph (Fin N ⊕ Fin N)}
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    G.perfectMatchingCount =
      Nat.card {g : Fin N ≃ Fin N // ∀ i : Fin N, G.Adj (.inl i) (.inr (g i))} := by
  have hcov : (Set.range (Sum.inl : Fin N → Fin N ⊕ Fin N)) ∪
      (Set.range (Sum.inr : Fin N → Fin N ⊕ Fin N)) = Set.univ := by
    ext u; cases u <;> simp
  rw [hbip.perfectMatchingCount_eq_natCard_bipartiteEquiv hcov]
  let eInl : Fin N ≃ Set.range (Sum.inl : Fin N → Fin N ⊕ Fin N) :=
    { toFun := fun j ↦ ⟨.inl j, j, rfl⟩
      invFun := fun ⟨u, hu⟩ ↦ match u, hu with
        | .inl j, _ => j
        | .inr _, h => False.elim (by obtain ⟨_, hj⟩ := h; exact Sum.inl_ne_inr hj)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨u, hu⟩ ↦ match u, hu with
        | .inl _, _ => rfl
        | .inr _, h => False.elim (by obtain ⟨_, hj⟩ := h; exact Sum.inl_ne_inr hj) }
  let eInr : Fin N ≃ Set.range (Sum.inr : Fin N → Fin N ⊕ Fin N) :=
    { toFun := fun s ↦ ⟨.inr s, s, rfl⟩
      invFun := fun ⟨v, hv⟩ ↦ match v, hv with
        | .inr s, _ => s
        | .inl _, h => False.elim (by obtain ⟨_, hs⟩ := h; exact Sum.inr_ne_inl hs)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨v, hv⟩ ↦ match v, hv with
        | .inr _, _ => rfl
        | .inl _, h => False.elim (by obtain ⟨_, hs⟩ := h; exact Sum.inr_ne_inl hs) }
  let eqv : {f : Set.range (Sum.inl : Fin N → Fin N ⊕ Fin N) ≃
        Set.range (Sum.inr : Fin N → Fin N ⊕ Fin N) //
      ∀ x : Set.range (Sum.inl : Fin N → Fin N ⊕ Fin N), G.Adj x.1 (f x).1} ≃
      {g : Fin N ≃ Fin N // ∀ i : Fin N, G.Adj (.inl i) (.inr (g i))} :=
    { toFun := fun ⟨f, hf⟩ ↦ ⟨(eInl.trans f).trans eInr.symm, fun j ↦ by
        have hfj := hf (eInl j)
        have he : (f (eInl j)).1 = Sum.inr (eInr.symm (f (eInl j))) :=
          (congrArg Subtype.val (eInr.apply_symm_apply (f (eInl j)))).symm
        rwa [he] at hfj⟩
      invFun := fun ⟨g, hg⟩ ↦ ⟨(eInl.symm.trans g).trans eInr, fun ⟨u, hu⟩ ↦ by
        rcases hu with ⟨j, rfl⟩; simpa [eInl, eInr] using hg j⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ by simp)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ by simp) }
  exact Nat.card_congr eqv

/-- Any `r`-regular bipartite graph on `Fin N ⊕ Fin N` satisfies
`minBipartitePerfectMatchings N r ≤ G.perfectMatchingCount ≤ maxBipartitePerfectMatchings N r`. -/
lemma min_le_perfectMatchingCount_le_max {N r : ℕ}
    {G : SimpleGraph (Fin N ⊕ Fin N)} [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hreg : G.IsRegularOfDegree r) :
    SimpleGraph.minBipartitePerfectMatchings N r ≤ G.perfectMatchingCount ∧
      G.perfectMatchingCount ≤ SimpleGraph.maxBipartitePerfectMatchings N r := by
  have hbip' : G.IsBipartiteWith
      ((Finset.univ.map Function.Embedding.inl : Finset (Fin N ⊕ Fin N)) : Set (Fin N ⊕ Fin N))
      ((Finset.univ.map Function.Embedding.inr : Finset (Fin N ⊕ Fin N)) :
        Set (Fin N ⊕ Fin N)) := by
    convert hbip using 1 <;> (ext u; cases u <;> simp)
  have hcov : (Finset.univ.map Function.Embedding.inl : Finset (Fin N ⊕ Fin N)) ∪
      Finset.univ.map Function.Embedding.inr = Finset.univ := by
    ext u; cases u <;> simp
  exact ⟨hbip'.minBipartitePerfectMatchings_le hcov (by simp) (by simp) hreg,
    hbip'.le_maxBipartitePerfectMatchings hcov (by simp) (by simp) hreg⟩

end BasicCounts

section StageOneCounting

/-- A valid Stage 1 symbol assignment on column block `b`: each column `j` in block `b` receives a
`k`-element set of symbols absent from column `(b, j)` of `R`, and distinct columns in block `b`
receive disjoint symbol sets. -/
def IsBlockAssignment {k : ℕ}
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))))
    (b : Fin k) (assign_b : Fin k → Finset (Fin (k ^ 2))) : Prop :=
  (∀ j : Fin k, (assign_b j).card = k) ∧
    (∀ j : Fin k, ∀ s ∈ assign_b j, ∀ i : Fin (k ^ 2), R i (sudokuBlockEquiv k (b, j)) ≠ some s) ∧
    (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → Disjoint (assign_b j₁) (assign_b j₂))

lemma isBlockAssignment_def {k : ℕ}
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))))
    (b : Fin k) (assign_b : Fin k → Finset (Fin (k ^ 2))) :
    IsBlockAssignment R b assign_b =
      ((∀ j : Fin k, (assign_b j).card = k) ∧
        (∀ j : Fin k, ∀ s ∈ assign_b j, ∀ i : Fin (k ^ 2),
          R i (sudokuBlockEquiv k (b, j)) ≠ some s) ∧
        (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → Disjoint (assign_b j₁) (assign_b j₂))) := rfl

@[simp, grind =]
lemma isBlockAssignment_iff {k : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    {b : Fin k} {assign_b : Fin k → Finset (Fin (k ^ 2))} :
    IsBlockAssignment R b assign_b ↔
      (∀ j : Fin k, (assign_b j).card = k) ∧
        (∀ j : Fin k, ∀ s ∈ assign_b j, ∀ i : Fin (k ^ 2),
          R i (sudokuBlockEquiv k (b, j)) ≠ some s) ∧
        (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → Disjoint (assign_b j₁) (assign_b j₂)) := Iff.rfl

private def rowBlockAssignmentEquivPi {k l : ℕ}
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) :
    {assign : Fin (k ^ 2) → Finset (Fin (k ^ 2)) // IsRowBlockAssignment l 0 R assign} ≃
      ∀ b : Fin k, {assign_b : Fin k → Finset (Fin (k ^ 2)) // IsBlockAssignment R b assign_b} where
  toFun := fun ⟨assign, hassign⟩ b ↦
    ⟨fun j ↦ assign (sudokuBlockEquiv k (b, j)), isBlockAssignment_iff.mpr
      ⟨fun j ↦ by simpa using (isRowBlockAssignment_iff.mp hassign).1 (sudokuBlockEquiv k (b, j)),
       fun j s hs i ↦ (isRowBlockAssignment_iff.mp hassign).2.1 _ s hs i,
       fun j₁ j₂ hj ↦ (isRowBlockAssignment_iff.mp hassign).2.2.1 b j₁ j₂ hj⟩⟩
  invFun f :=
    ⟨fun c ↦ (f (sudokuBlockIdx k c)).1 (sudokuCellOffset k c), isRowBlockAssignment_iff.mpr
      ⟨fun c ↦ by simp [(isBlockAssignment_iff.mp (f (sudokuBlockIdx k c)).2).1],
       fun c s hs i ↦ by
         have h := (isBlockAssignment_iff.mp (f (sudokuBlockIdx k c)).2).2.1
           (sudokuCellOffset k c) s hs i
         simpa using h,
       fun b j₁ j₂ hj ↦ by
         have h := (isBlockAssignment_iff.mp (f b).2).2.2 j₁ j₂ hj
         have h1 : sudokuBlockIdx k (sudokuBlockEquiv k (b, j₁)) = b :=
           sudokuBlockIdx_sudokuBlockEquiv k b j₁
         have h2 : sudokuBlockIdx k (sudokuBlockEquiv k (b, j₂)) = b :=
           sudokuBlockIdx_sudokuBlockEquiv k b j₂
         have h3 : sudokuCellOffset k (sudokuBlockEquiv k (b, j₁)) = j₁ :=
           sudokuCellOffset_sudokuBlockEquiv k b j₁
         have h4 : sudokuCellOffset k (sudokuBlockEquiv k (b, j₂)) = j₂ :=
           sudokuCellOffset_sudokuBlockEquiv k b j₂
         rw [h1, h2, h3, h4]
         exact h,
       fun _ _ _ _ _ _ h1 h2 ↦ by omega⟩⟩
  left_inv := fun ⟨_, _⟩ ↦ Subtype.ext <| funext fun c ↦ by simp
  right_inv := fun f ↦ funext fun b ↦ Subtype.ext <| funext fun j ↦ by
    change (f (sudokuBlockIdx k (sudokuBlockEquiv k (b, j)))).1
        (sudokuCellOffset k (sudokuBlockEquiv k (b, j))) = (f b).1 j
    rw [sudokuBlockIdx_sudokuBlockEquiv, sudokuCellOffset_sudokuBlockEquiv]

/-- The Stage 1 bipartite graph on `Fin (k ^ 2) ⊕ Fin (k ^ 2)` for column block `b`: each column
`j` in block `b` is replicated `k` times (`(j, t)`) via `Matrix.sudokuBlockEquiv`, and copy
`.inl c` (`j = sudokuBlockIdx k c`) is adjacent to symbol `.inr s` iff `s` does not appear in
column `(b, j)` of `R`. -/
def stageOneBlockGraph {k : ℕ}
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))))
    (b : Fin k) : SimpleGraph (Fin (k ^ 2) ⊕ Fin (k ^ 2)) where
  Adj u v := match u, v with
    | .inl c, .inr s => ∀ i : Fin (k ^ 2), R i (sudokuBlockEquiv k (b, sudokuBlockIdx k c)) ≠ some s
    | .inr s, .inl c => ∀ i : Fin (k ^ 2), R i (sudokuBlockEquiv k (b, sudokuBlockIdx k c)) ≠ some s
    | _, _ => False
  symm.symm u v h := by cases u <;> cases v <;> exact h
  loopless.irrefl u h := by cases u <;> exact h

lemma stageOneBlockGraph_def {k : ℕ}
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) (b : Fin k) :
    stageOneBlockGraph R b =
      { Adj := fun u v ↦ match u, v with
          | .inl c, .inr s =>
            ∀ i : Fin (k ^ 2), R i (sudokuBlockEquiv k (b, sudokuBlockIdx k c)) ≠ some s
          | .inr s, .inl c =>
            ∀ i : Fin (k ^ 2), R i (sudokuBlockEquiv k (b, sudokuBlockIdx k c)) ≠ some s
          | _, _ => False
        symm := (stageOneBlockGraph R b).symm
        loopless := (stageOneBlockGraph R b).loopless } := rfl

@[simp, grind =]
theorem stageOneBlockGraph_adj_inl_inr {k : ℕ}
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))))
    (b : Fin k) (c s : Fin (k ^ 2)) :
    (stageOneBlockGraph R b).Adj (.inl c) (.inr s) ↔
      ∀ i : Fin (k ^ 2), R i (sudokuBlockEquiv k (b, sudokuBlockIdx k c)) ≠ some s := Iff.rfl

@[simp, grind =]
theorem stageOneBlockGraph_adj_inr_inl {k : ℕ}
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))))
    (b : Fin k) (s c : Fin (k ^ 2)) :
    (stageOneBlockGraph R b).Adj (.inr s) (.inl c) ↔
      ∀ i : Fin (k ^ 2), R i (sudokuBlockEquiv k (b, sudokuBlockIdx k c)) ≠ some s := Iff.rfl

@[simp]
theorem stageOneBlockGraph_adj_inl_inl {k : ℕ}
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))))
    (b : Fin k) (c₁ c₂ : Fin (k ^ 2)) :
    ¬ (stageOneBlockGraph R b).Adj (.inl c₁) (.inl c₂) := id

@[simp]
theorem stageOneBlockGraph_adj_inr_inr {k : ℕ}
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))))
    (b : Fin k) (s₁ s₂ : Fin (k ^ 2)) :
    ¬ (stageOneBlockGraph R b).Adj (.inr s₁) (.inr s₂) := id

instance instDecidableRelStageOneBlockGraphAdj {k : ℕ}
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) (b : Fin k) :
    DecidableRel (stageOneBlockGraph R b).Adj := fun u v ↦ by
  cases u <;> cases v <;> simp only [stageOneBlockGraph_def] <;> infer_instance

/-- `stageOneBlockGraph R b` is bipartite with parts `Set.range Sum.inl` and
`Set.range Sum.inr`. -/
theorem isBipartiteWith_stageOneBlockGraph {k : ℕ}
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) (b : Fin k) :
    (stageOneBlockGraph R b).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
  isBipartiteWith_of_sum_adj _ (stageOneBlockGraph_adj_inl_inl R b)
    (stageOneBlockGraph_adj_inr_inr R b)

/-- When `R` is an `(l * k, k², k²)`-Sudoku rectangle, `stageOneBlockGraph R b` is
`(k² - l * k)`-regular on both vertex parts. -/
theorem isRegularOfDegree_stageOneBlockGraph {k l : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle (l * k) (k ^ 2) R) (b : Fin k) :
    (stageOneBlockGraph R b).IsRegularOfDegree (k ^ 2 - l * k) := by
  classical
  intro u
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases u with
  | inl c =>
    let col := sudokuBlockEquiv k (b, sudokuBlockIdx k c)
    let used : Finset (Fin (k ^ 2)) :=
      Finset.univ.filter fun s : Fin (k ^ 2) ↦ ∃ i : Fin (k ^ 2), R i col = some s
    have hnb : (stageOneBlockGraph R b).neighborFinset (.inl c) =
        (Finset.univ \ used).map Function.Embedding.inr := by
      ext v; cases v with
      | inl _ => simp
      | inr s => simp [used, SimpleGraph.mem_neighborFinset, col]
    rw [hnb, Finset.card_map, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, card_col_symbols_eq_count hR col]
  | inr s =>
    have hR0 : IsPartialSudokuRectangle (l * k + 0) (k ^ 2) R := by simpa using hR
    let aboveCols : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦
      ∃ i : Fin (k ^ 2), i.val < l * k ∧ R i (sudokuBlockEquiv k (b, j)) = some s
    have hmem_above : ∀ j : Fin k,
        j ∈ aboveCols ↔ ∃ i : Fin (k ^ 2), R i (sudokuBlockEquiv k (b, j)) = some s := fun j ↦ by
      simp only [aboveCols, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩,
        fun ⟨i, hi⟩ ↦ ⟨i, ((hR.isSome_iff i _).mp (by rw [hi]; rfl)).1, hi⟩⟩
    let openCols : Finset (Fin k) := Finset.univ \ aboveCols
    have hopen_card : openCols.card = k - l := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        hR0.card_filter_col_block_above b s]
    have hnb : (stageOneBlockGraph R b).neighborFinset (.inr s) =
        (openCols ×ˢ (Finset.univ : Finset (Fin k))).map
          ⟨fun p ↦ .inl (sudokuBlockEquiv k p), fun _ _ h ↦
            (sudokuBlockEquiv k).injective (Sum.inl.inj h)⟩ := by
      ext v; cases v with
      | inl c =>
        simp only [SimpleGraph.mem_neighborFinset, stageOneBlockGraph_adj_inr_inl,
          Finset.mem_map, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, and_true,
          Prod.exists, openCols]
        refine ⟨fun hc ↦ ⟨sudokuBlockIdx k c, sudokuCellOffset k c, ?_, ?_⟩,
          fun ⟨j, t, hj, heq⟩ ↦ ?_⟩
        · rw [hmem_above]; simpa using hc
        · exact congrArg Sum.inl (sudokuBlockEquiv_blockIdx_cellOffset k c)
        · have hc_eq : sudokuBlockEquiv k (j, t) = c := Sum.inl.inj heq
          have hj' : ¬ ∃ i, R i (sudokuBlockEquiv k (b, j)) = some s := fun h' ↦
            hj.2 ((hmem_above j).mpr h')
          rw [← hc_eq, sudokuBlockIdx_sudokuBlockEquiv]; simpa using hj'
      | inr _ => simp
    rw [hnb, Finset.card_map, Finset.card_product, hopen_card, Finset.card_univ,
      Fintype.card_fin, Nat.sub_mul, sq]

private lemma orderIsoOfFin_val_congr {α : Type*} [LinearOrder α] {k : ℕ}
    {S T : Finset α} (hS : S.card = k) (hT : T.card = k) (hST : S = T) (u : Fin k) :
    (S.orderIsoOfFin hS u).1 = (T.orderIsoOfFin hT u).1 := by
  subst hST; rfl

private noncomputable def stageOneBlockPermEquiv {k : ℕ}
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) (b : Fin k) :
    {g : Fin (k ^ 2) ≃ Fin (k ^ 2) //
        ∀ c : Fin (k ^ 2), (stageOneBlockGraph R b).Adj (.inl c) (.inr (g c))} ≃
      {assign_b : Fin k → Finset (Fin (k ^ 2)) // IsBlockAssignment R b assign_b} ×
        (Fin k → Equiv.Perm (Fin k)) :=
  let eProd : {g : Fin (k ^ 2) ≃ Fin (k ^ 2) //
        ∀ c : Fin (k ^ 2), (stageOneBlockGraph R b).Adj (.inl c) (.inr (g c))} ≃
      {h : Fin k × Fin k ≃ Fin (k ^ 2) //
        ∀ j t : Fin k, ∀ i : Fin (k ^ 2), R i (sudokuBlockEquiv k (b, j)) ≠ some (h (j, t))} :=
    { toFun := fun ⟨g, hg⟩ ↦ ⟨(sudokuBlockEquiv k).trans g, fun j t i ↦ by
        simpa using hg (sudokuBlockEquiv k (j, t)) i⟩
      invFun := fun ⟨h, hh⟩ ↦ ⟨(sudokuBlockEquiv k).symm.trans h, fun c i ↦ by
        have h' := hh (sudokuBlockIdx k c) (sudokuCellOffset k c) i
        have hsym : (sudokuBlockEquiv k).symm c = (sudokuBlockIdx k c, sudokuCellOffset k c) := rfl
        change R i (sudokuBlockEquiv k (b, sudokuBlockIdx k c)) ≠
          some (h ((sudokuBlockEquiv k).symm c))
        rw [hsym]; exact h'⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ by simp)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ by simp) }
  let canon (S : Finset (Fin (k ^ 2))) (hS : S.card = k) : Fin k ≃ S :=
    (S.orderIsoOfFin hS).toEquiv
  let eAssign : {h : Fin k × Fin k ≃ Fin (k ^ 2) //
        ∀ j t : Fin k, ∀ i : Fin (k ^ 2), R i (sudokuBlockEquiv k (b, j)) ≠ some (h (j, t))} ≃
      {assign_b : Fin k → Finset (Fin (k ^ 2)) // IsBlockAssignment R b assign_b} ×
        (Fin k → Equiv.Perm (Fin k)) :=
    { toFun := fun ⟨h, hh⟩ ↦
        let assign_b : Fin k → Finset (Fin (k ^ 2)) := fun j ↦
          Finset.univ.image (fun t : Fin k ↦ h (j, t))
        have hinj : ∀ j : Fin k, Function.Injective (fun t : Fin k ↦ h (j, t)) :=
          fun _ _ _ ht ↦ congrArg Prod.snd (h.injective ht)
        have hcard : ∀ j : Fin k, (assign_b j).card = k := fun j ↦ by
          rw [Finset.card_image_of_injective _ (hinj j), Finset.card_univ, Fintype.card_fin]
        have hdisj : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → Disjoint (assign_b j₁) (assign_b j₂) :=
          fun j₁ j₂ hj ↦ Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ by
            obtain ⟨t₁, _, ht₁⟩ := Finset.mem_image.mp hs₁
            obtain ⟨t₂, _, ht₂⟩ := Finset.mem_image.mp hs₂
            exact hj (congrArg Prod.fst (h.injective (ht₁.trans ht₂.symm)))
        have hmem : ∀ j : Fin k, ∀ s ∈ assign_b j, ∀ i : Fin (k ^ 2),
            R i (sudokuBlockEquiv k (b, j)) ≠ some s := fun j s hs i ↦ by
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs; exact hh j t i
        let colEquiv (j : Fin k) : Fin k ≃ assign_b j :=
          Equiv.ofBijective (fun t : Fin k ↦ ⟨h (j, t), Finset.mem_image.mpr
            ⟨t, Finset.mem_univ t, rfl⟩⟩)
            ((Fintype.bijective_iff_injective_and_card _).mpr
              ⟨fun _ _ ht ↦ hinj j (congrArg Subtype.val ht), by simp [hcard j]⟩)
        (⟨assign_b, isBlockAssignment_iff.mpr ⟨hcard, hmem, hdisj⟩⟩,
          fun j ↦ (colEquiv j).trans (canon (assign_b j) (hcard j)).symm)
      invFun := fun (⟨assign_b, hassign⟩, σ) ↦
        let toSym (p : Fin k × Fin k) : Fin (k ^ 2) :=
          (canon (assign_b p.1) (hassign.1 p.1) (σ p.1 p.2)).1
        have hto_inj : Function.Injective toSym := fun ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ h ↦ by
          have hj : j₁ = j₂ := by
            by_contra hjne
            have hmem₁ := (canon (assign_b j₁) (hassign.1 j₁) (σ j₁ t₁)).2
            have hmem₂ := (canon (assign_b j₂) (hassign.1 j₂) (σ j₂ t₂)).2
            have hsub :
                (canon (assign_b j₁) (hassign.1 j₁) (σ j₁ t₁)).1 =
                  (canon (assign_b j₂) (hassign.1 j₂) (σ j₂ t₂)).1 := h
            exact Finset.disjoint_left.mp (hassign.2.2 j₁ j₂ hjne) hmem₁ (hsub ▸ hmem₂)
          subst hj
          exact Prod.ext rfl ((σ j₁).injective
            ((canon (assign_b j₁) (hassign.1 j₁)).injective (Subtype.ext h)))
        ⟨Equiv.ofBijective toSym ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨hto_inj, by simp [Fintype.card_prod, Fintype.card_fin, sq]⟩),
          fun j t i ↦ hassign.2.1 j _ (canon (assign_b j) (hassign.1 j) (σ j t)).2 i⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext <| Equiv.ext fun ⟨_, _⟩ ↦ by simp [canon]
      right_inv := fun (⟨assign_b, hassign⟩, σ) ↦ by
        have hassign_eq : (fun j : Fin k ↦ Finset.univ.image fun t : Fin k ↦
            (canon (assign_b j) (hassign.1 j) (σ j t)).1) = assign_b := by
          ext j s; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨t, rfl⟩; exact (canon (assign_b j) (hassign.1 j) (σ j t)).2
          · intro hs
            let t := (σ j).symm ((canon (assign_b j) (hassign.1 j)).symm ⟨s, hs⟩)
            refine ⟨t, ?_⟩
            simp [t]
        refine Prod.ext (Subtype.ext hassign_eq) (funext fun j ↦ Equiv.ext fun t ↦ ?_)
        dsimp only [Equiv.trans_apply, Equiv.ofBijective_apply]
        have hj_eq := congrFun hassign_eq j
        let assign_b' := fun j : Fin k ↦ Finset.univ.image fun t : Fin k ↦
          (canon (assign_b j) (hassign.1 j) (σ j t)).1
        have hcard' : (assign_b' j).card = k := by
          dsimp only [assign_b']; rw [hj_eq]; exact hassign.1 j
        apply (canon (assign_b' j) hcard').injective
        let symVal : Fin (k ^ 2) := (canon (assign_b j) (hassign.1 j) (σ j t)).1
        have hmem_b' : symVal ∈ assign_b' j :=
          Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
        have hsub_eq :
            (⟨symVal, hmem_b'⟩ : assign_b' j) =
              canon (assign_b' j) hcard' ((canon (assign_b' j) hcard').symm ⟨symVal, hmem_b'⟩) :=
          ((canon (assign_b' j) hcard').apply_symm_apply _).symm
        change (canon (assign_b' j) hcard')
          ((canon (assign_b' j) hcard').symm ⟨symVal, hmem_b'⟩) =
          canon (assign_b' j) hcard' (σ j t)
        rw [← hsub_eq]
        exact Subtype.ext (orderIsoOfFin_val_congr hcard' (hassign.1 j) hj_eq (σ j t)).symm }
  eProd.trans eAssign

/-- For every `(l * k, k², k²)`-Sudoku rectangle `R` and column block `b`, the number of perfect
matchings in `stageOneBlockGraph R b` equals `(k!) ^ k` times the number of valid Stage 1 block
assignments on block `b`. -/
theorem perfectMatchingCount_stageOneBlockGraph_eq {k : ℕ}
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) (b : Fin k) :
    (stageOneBlockGraph R b).perfectMatchingCount =
      Nat.card {assign_b : Fin k → Finset (Fin (k ^ 2)) // IsBlockAssignment R b assign_b} *
        (k.factorial ^ k) := by
  rw [perfectMatchingCount_sum_eq_natCard (isBipartiteWith_stageOneBlockGraph R b),
    Nat.card_congr (stageOneBlockPermEquiv R b), Nat.card_prod, Nat.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin k)),
    Fintype.card_perm, Fintype.card_fin]

/-- Stage 1 lower and upper counting bounds for the number of valid row-block assignments on an
`(l * k, k², k²)`-Sudoku rectangle `R`. -/
theorem stageOne_card_bounds {k l : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle (l * k) (k ^ 2) R) :
    SimpleGraph.minBipartitePerfectMatchings (k ^ 2) (k ^ 2 - l * k) ^ k ≤
      Nat.card {assign : Fin (k ^ 2) → Finset (Fin (k ^ 2)) // IsRowBlockAssignment l 0 R assign} *
        (k.factorial ^ k) ^ k ∧
    Nat.card {assign : Fin (k ^ 2) → Finset (Fin (k ^ 2)) // IsRowBlockAssignment l 0 R assign} *
        (k.factorial ^ k) ^ k ≤
      SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) (k ^ 2 - l * k) ^ k := by
  have hpi : Nat.card {assign : Fin (k ^ 2) → Finset (Fin (k ^ 2)) //
        IsRowBlockAssignment l 0 R assign} * (k.factorial ^ k) ^ k =
      ∏ b : Fin k, (stageOneBlockGraph R b).perfectMatchingCount := by
    rw [Nat.card_congr (rowBlockAssignmentEquivPi R), Nat.card_pi,
      show (k.factorial ^ k) ^ k = ∏ _b : Fin k, (k.factorial ^ k) by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun b _ ↦ (perfectMatchingCount_stageOneBlockGraph_eq R b).symm
  rw [hpi, show SimpleGraph.minBipartitePerfectMatchings (k ^ 2) (k ^ 2 - l * k) ^ k =
      ∏ _b : Fin k, SimpleGraph.minBipartitePerfectMatchings (k ^ 2) (k ^ 2 - l * k) by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
    show SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) (k ^ 2 - l * k) ^ k =
      ∏ _b : Fin k, SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) (k ^ 2 - l * k) by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
  exact ⟨Finset.prod_le_prod (fun b _ ↦ (min_le_perfectMatchingCount_le_max
      (isBipartiteWith_stageOneBlockGraph R b) (isRegularOfDegree_stageOneBlockGraph hR b)).1),
    Finset.prod_le_prod (fun b _ ↦ (min_le_perfectMatchingCount_le_max
      (isBipartiteWith_stageOneBlockGraph R b) (isRegularOfDegree_stageOneBlockGraph hR b)).2)⟩

end StageOneCounting

end Papers.arxiv_1704_08136
