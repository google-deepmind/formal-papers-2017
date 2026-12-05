module

public import Papers.arxiv_1704_08136.AlgorithmEncoding
public import Papers.arxiv_1704_08136.Sufficient

import Mathlib.Combinatorics.Hall.Basic

/-!
# Correctness and Witnesses for Polynomial-Time Sudoku Rectangle Completion

Soundness and completeness proofs for the polynomial-time decision procedure
`Papers.arxiv_1704_08136.decideSudokuRect` and completion solver
`Papers.arxiv_1704_08136.completeSudokuRect` from Section 4 of Mohammad Mahdian and Ebadollah S.
Mahmoodian, *Sudoku Rectangle Completion* (`arXiv:1704.08136v1`), together with the arbitrary-`m`
two-stage characterization
`Papers.arxiv_1704_08136.isSudokuCompletable_iff_exists_isRowBlockAssignment` and negative
(`5 × 9` Figure 1) and positive (`2 × 4`) witnesses.

## Main declarations

- `Papers.arxiv_1704_08136.isSudokuCompletable_iff_exists_isRowBlockAssignment`: arbitrary-`m`
  two-stage characterization equating completability of an `(l * k + r) × k²` Sudoku rectangle with
  the existence of a Stage 1 `IsRowBlockAssignment`.
- `Papers.arxiv_1704_08136.decideSudokuRect_eq_true_iff`,
  `Papers.arxiv_1704_08136.completeSudokuRect_eq_none_iff`,
  `Papers.arxiv_1704_08136.completeSudokuRect_some_spec`: soundness and completeness for arbitrary
  `m × k²` Sudoku rectangles.
- `Papers.arxiv_1704_08136.decideSudokuRect_figureOneSudokuRect`,
  `Papers.arxiv_1704_08136.completeSudokuRect_figureOneSudokuRect`: concrete negative witnesses on
  the `5 × 9` Figure 1 rectangle.
- `Papers.arxiv_1704_08136.witnessSudokuRect4`,
  `Papers.arxiv_1704_08136.isSudokuRectangle_witnessSudokuRect4`,
  `Papers.arxiv_1704_08136.witnessSudokuRect4_zero_zero`,
  `Papers.arxiv_1704_08136.decideSudokuRect_witnessSudokuRect4`,
  `Papers.arxiv_1704_08136.exists_completeSudokuRect_witnessSudokuRect4`: concrete non-empty
  `2 × 4` completable witness.

## Source correspondence

Corresponds to Section 4 (Theorem 4) of `main.tex` (`arXiv:1704.08136v1`), combining the
polynomial-time algorithms and complexity bounds
(`Papers.arxiv_1704_08136.computableInPolyTime_decideSudokuRect`,
`Papers.arxiv_1704_08136.computableInPolyTime_completeSudokuRect`) with full soundness and
completeness.
-/

@[expose] public section

namespace Papers.arxiv_1704_08136

open Matrix Computability

/-- **Two-stage completion characterization** (Section 4): an `(l * k + r) × k²` Sudoku
rectangle (`l < k`, `r < k`) is completable to a `k² × k²` Sudoku square if and only if it admits
a valid Stage 1 assignment `IsRowBlockAssignment l r R assign` on row block `l`. -/
theorem isSudokuCompletable_iff_exists_isRowBlockAssignment {k l r : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsSudokuRectangle (l * k + r) R) (hl : l < k) (hr : r < k) :
    IsSudokuCompletable R ↔ ∃ assign, IsRowBlockAssignment l r R assign := by
  constructor
  · intro hComp
    obtain ⟨M, hM, hExt⟩ := isSudokuCompletable_iff.mp hComp
    exact ⟨stageOneAssignment l r M,
      stageOneAssignment_of_isSudokuMatrixFinSq hR.isPartialSudokuRectangle hl hr hM hExt⟩
  · rintro ⟨assign, hassign⟩
    obtain ⟨R', hR', href⟩ :=
      extendRowBlockOfAssignment hR.isPartialSudokuRectangle hl hr hassign
    exact (isSudokuCompletable_of_isPartialSudokuRectangle_mul hR' hl).of_partialRefines href

/-! ### Arithmetic, list, and Hall matching helpers -/

private lemma mul_add_lt_mul {a b m n : ℕ} (ha : a < m) (hb : b < n) : a * n + b < m * n :=
  calc a * n + b < a * n + n := Nat.add_lt_add_left hb _
    _ = (a + 1) * n := (Nat.add_one_mul a n).symm
    _ ≤ m * n := Nat.mul_le_mul_right n ha

private lemma mul_add_div_eq {n v u : ℕ} (hu : u < n) : (v * n + u) / n = v := by
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.lt_of_le_of_lt (Nat.zero_le _) hu),
    Nat.div_eq_of_lt hu, Nat.add_zero]

private lemma mul_add_mod_eq {n v u : ℕ} (hu : u < n) : (v * n + u) % n = u := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]

private lemma getD_map_range {f : ℕ → Bool} {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i false = f i := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]

private lemma length_filter_lt (n k : ℕ) (hkn : k ≤ n) :
    ((List.range n).filter (fun i ↦ decide (i < k))).length = k := by
  induction n with
  | zero => simp [show k = 0 by omega]
  | succ n ih =>
    by_cases h : k ≤ n
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (n < k) = false by simp; omega]
      simpa using ih h
    · obtain rfl : k = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun i hi ↦ by simp only [List.mem_range] at hi; simp [hi],
        List.length_range]

private lemma list_ext_getD {L₁ L₂ : List Bool} (hl : L₁.length = L₂.length)
    (h : ∀ i < L₁.length, L₁.getD i false = L₂.getD i false) : L₁ = L₂ := by
  refine List.ext_getElem hl fun i hi _ ↦ ?_
  have hg := h i hi
  rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hl ▸ hi)] at hg

private lemma bipHasPerfectMatch_of_hall {N d : ℕ} {adj : List Bool} (hd : 0 < d)
    (hL : ∀ u : Fin N,
      (Finset.univ.filter fun v : Fin N ↦ adj.getD (u.1 * N + v.1) false = true).card = d)
    (hR : ∀ v : Fin N,
      (Finset.univ.filter fun u : Fin N ↦ adj.getD (u.1 * N + v.1) false = true).card ≤ d) :
    bipHasPerfectMatch N adj = true := by
  classical
  let T : Fin N → Finset (Fin N) := fun u ↦
    Finset.univ.filter fun v : Fin N ↦ adj.getD (u.1 * N + v.1) false = true
  have hHall : ∀ S : Finset (Fin N), S.card ≤ (S.biUnion T).card := fun S ↦ by
    have hleft : d * S.card = ∑ u ∈ S, (T u).card := by
      rw [Finset.sum_congr rfl fun u _ ↦ hL u, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum_eq : ∑ u ∈ S, (T u).card =
        ∑ u ∈ S, ∑ v ∈ S.biUnion T, if v ∈ T u then 1 else 0 :=
      Finset.sum_congr rfl fun u hu ↦ by
        have hsub : T u ⊆ S.biUnion T := Finset.subset_biUnion_of_mem T hu
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
          Finset.sum_const, smul_eq_mul, mul_one]
    have hright : ∑ v ∈ S.biUnion T, ∑ u ∈ S, (if v ∈ T u then 1 else 0) ≤
        d * (S.biUnion T).card := by
      calc ∑ v ∈ S.biUnion T, ∑ u ∈ S, (if v ∈ T u then 1 else 0)
        ≤ ∑ v ∈ S.biUnion T, d := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            refine (Finset.card_le_card fun u hu ↦ ?_).trans (hR v)
            have hu' := (Finset.mem_filter.mp hu).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu').2⟩
        _ = d * (S.biUnion T).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsum_eq, Finset.sum_comm] at hleft
    exact Nat.le_of_mul_le_mul_left (hleft.trans_le hright) hd
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective T).mp hHall
  refine (bipHasPerfectMatch_eq_true_iff N adj).mpr
    ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun u ↦ ?_⟩
  exact (Finset.mem_filter.mp (hf_mem u)).2

/-! ### Correctness of `decideSudokuRect` and `completeSudokuRect` -/

section Correctness

private abbrev RowBlkArg := ((ℕ × ℕ) × ℕ) × List Bool

private def IsGridOfRect (k : ℕ) (grid : List Bool)
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) : Prop :=
  grid.length = k ^ 6 ∧
    ∀ i j s : Fin (k ^ 2),
      grid.getD ((i.1 * k ^ 2 + j.1) * k ^ 2 + s.1) false = decide (R i j = some s)

private lemma isGridOfRect_rectToBools (k : ℕ)
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) :
    IsGridOfRect k (rectToBools k R) R :=
  ⟨length_rectToBools k R, fun i j s ↦ getD_rectToBools R i j s⟩

private lemma rectNumRows_eq {k m : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))} {grid : List Bool}
    (hR : IsSudokuRectangle m R) (hg : IsGridOfRect k grid R) :
    rectNumRows k grid = m := by
  have hm_lt : m < k ^ 2 := (isSudokuRectangle_iff.mp hR).1
  have hn_pos : 0 < k ^ 2 := Nat.lt_of_le_of_lt (Nat.zero_le m) hm_lt
  have hsq : k * k = k ^ 2 := (sq k).symm
  rw [rectNumRows_def]
  dsimp only
  rw [hsq]
  have hfilt : (fun i ↦ (List.range (k ^ 2)).any
      fun s ↦ grid.getD ((i * k ^ 2 + 0) * k ^ 2 + s) false) =
      fun i ↦ decide (i < m) := by
    funext i
    by_cases hi : i < k ^ 2
    · have his : (List.range (k ^ 2)).any
          (fun s ↦ grid.getD ((i * k ^ 2 + 0) * k ^ 2 + s) false) = true ↔
          (R ⟨i, hi⟩ ⟨0, hn_pos⟩).isSome := by
        rw [List.any_eq_true]
        constructor
        · rintro ⟨s, hs, hget⟩
          have hs' : s < k ^ 2 := List.mem_range.mp hs
          rw [hg.2 ⟨i, hi⟩ ⟨0, hn_pos⟩ ⟨s, hs'⟩, decide_eq_true_eq] at hget
          rw [hget]; rfl
        · intro hsome
          obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsome
          refine ⟨s.1, List.mem_range.mpr s.isLt, ?_⟩
          rw [hg.2 ⟨i, hi⟩ ⟨0, hn_pos⟩ s, hs]; simp
      rw [Bool.eq_iff_iff, his, decide_eq_true_eq,
        hR.isPartialSudokuRectangle.isSome_iff ⟨i, hi⟩ ⟨0, hn_pos⟩]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hn_pos⟩⟩
    · rw [decide_eq_false (by omega : ¬ i < m), Bool.eq_false_iff, ne_eq, List.any_eq_true]
      rintro ⟨s, hs, hget⟩
      have hidx : k ^ 6 ≤ (i * k ^ 2 + 0) * k ^ 2 + s := by
        have hk2_le : k ^ 2 ≤ i := by omega
        have hmul : k ^ 2 * k ^ 2 ≤ i * k ^ 2 := Nat.mul_le_mul_right (k ^ 2) hk2_le
        have hmul2 : k ^ 2 * k ^ 2 * k ^ 2 ≤ (i * k ^ 2 + 0) * k ^ 2 := by
          rw [add_zero]; exact Nat.mul_le_mul_right (k ^ 2) hmul
        calc k ^ 6 = k ^ 2 * k ^ 2 * k ^ 2 := by rw [← pow_add, ← pow_add]
          _ ≤ (i * k ^ 2 + 0) * k ^ 2 := hmul2
          _ ≤ (i * k ^ 2 + 0) * k ^ 2 + s := Nat.le_add_right _ _
      have hget_none : grid.getD ((i * k ^ 2 + 0) * k ^ 2 + s) false = false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (hg.1 ▸ hidx)]; rfl
      rw [hget_none] at hget; exact Bool.false_ne_true hget
  rw [hfilt]; exact length_filter_lt (k ^ 2) m hm_lt.le

private def availSet {k : ℕ} (l r : ℕ)
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) (b : Fin k) :
    Finset (Fin (k ^ 2)) :=
  Finset.univ.filter fun s : Fin (k ^ 2) ↦
    ∀ i : Fin (k ^ 2), l * k ≤ i.1 → i.1 < l * k + r →
      ∀ j₀ : Fin k, R i (Matrix.sudokuBlockEquiv k (b, j₀)) ≠ some s

private lemma isAvailBlk_eq_true_iff {k l r : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))} {grid : List Bool}
    (hl : l < k) (hr : r < k) (hg : IsGridOfRect k grid R) (b : Fin k) (s : Fin (k ^ 2)) :
    isAvailBlk k grid l r b.1 s.1 = true ↔ s ∈ availSet l r R b := by
  have hk2_sq : k * k = k ^ 2 := (sq k).symm
  have hrow_lt : ∀ rOff < r, l * k + rOff < k ^ 2 := fun rOff hrOff ↦ by
    have hmul : (l + 1) * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k hl
    rw [Nat.add_one_mul] at hmul; omega
  rw [isAvailBlk_def]; dsimp only [availSet]
  rw [Finset.mem_filter, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true]
  simp only [Finset.mem_univ, true_and, not_exists, not_and, List.mem_range, List.any_eq_true,
    hk2_sq]
  constructor
  · intro h i hi1 hi2 j₀ hRi
    have hi_eq : (⟨l * k + (i.1 - l * k), hrow_lt _ (by omega)⟩ : Fin (k ^ 2)) = i := by
      apply Fin.ext; dsimp only; omega
    have hcol_lt : b.1 * k + j₀.1 < k ^ 2 := by
      rw [← sudokuBlockEquiv_apply_eq b j₀]
      exact (Matrix.sudokuBlockEquiv k (b, j₀)).isLt
    have hcol_eq : (⟨b.1 * k + j₀.1, hcol_lt⟩ : Fin (k ^ 2)) =
        Matrix.sudokuBlockEquiv k (b, j₀) :=
      Fin.ext (sudokuBlockEquiv_apply_eq b j₀).symm
    refine h (i.1 - l * k) (by omega) j₀.1 j₀.2 ?_
    rw [hg.2 ⟨l * k + (i.1 - l * k), hrow_lt _ (by omega)⟩ ⟨b.1 * k + j₀.1, hcol_lt⟩ s,
      hi_eq, hcol_eq, hRi]
    exact decide_eq_true rfl
  · rintro h rOff hrOff j₀ hj₀ hget
    have hcol_lt : b.1 * k + j₀ < k ^ 2 := by
      rw [← sudokuBlockEquiv_apply_eq b ⟨j₀, hj₀⟩]
      exact (Matrix.sudokuBlockEquiv k (b, ⟨j₀, hj₀⟩)).isLt
    have hcol_eq : (⟨b.1 * k + j₀, hcol_lt⟩ : Fin (k ^ 2)) =
        Matrix.sudokuBlockEquiv k (b, ⟨j₀, hj₀⟩) :=
      Fin.ext (sudokuBlockEquiv_apply_eq b ⟨j₀, hj₀⟩).symm
    have hrow_ge : l * k ≤ (⟨l * k + rOff, hrow_lt rOff hrOff⟩ : Fin (k ^ 2)).1 :=
      Nat.le_add_right _ _
    have hrow_lt' : (⟨l * k + rOff, hrow_lt rOff hrOff⟩ : Fin (k ^ 2)).1 < l * k + r := by
      dsimp only; omega
    rw [hg.2 ⟨l * k + rOff, hrow_lt rOff hrOff⟩ ⟨b.1 * k + j₀, hcol_lt⟩ s, hcol_eq,
      decide_eq_true_eq] at hget
    exact h ⟨l * k + rOff, hrow_lt rOff hrOff⟩ hrow_ge hrow_lt' ⟨j₀, hj₀⟩ hget

private lemma card_availSet {k l r : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle (l * k + r) (k ^ 2) R)
    (hl : l < k) (hr : r < k) (b : Fin k) :
    (availSet l r R b).card = k * (k - r) := by
  classical
  have hblk_row_lt : ∀ t : Fin r, l * k + t.1 < l * k + r := fun t ↦
    Nat.add_lt_add_left t.isLt (l * k)
  let blockFilledSym : Fin r × Fin k → Fin (k ^ 2) := fun p ↦
    (R (Matrix.sudokuBlockEquiv k (⟨l, hl⟩, ⟨p.1.1, Nat.lt_trans p.1.isLt hr⟩))
      (Matrix.sudokuBlockEquiv k (b, p.2))).get
      ((hR.isSome_iff _ _).mpr ⟨by rw [sudokuBlockEquiv_apply_eq]; exact hblk_row_lt p.1,
        (Matrix.sudokuBlockEquiv k (b, p.2)).isLt⟩)
  have hblockFilled_eq : ∀ p : Fin r × Fin k,
      R (Matrix.sudokuBlockEquiv k (⟨l, hl⟩, ⟨p.1.1, Nat.lt_trans p.1.isLt hr⟩))
        (Matrix.sudokuBlockEquiv k (b, p.2)) = some (blockFilledSym p) :=
    fun p ↦ (Option.some_get _).symm
  have hblockFilled_inj : Function.Injective blockFilledSym := fun p₁ p₂ h ↦ by
    have hp := hR.isPartialSudokuSquare.2 ⟨l, hl⟩ b
      (⟨p₁.1.1, Nat.lt_trans p₁.1.isLt hr⟩, p₁.2)
      (⟨p₂.1.1, Nat.lt_trans p₂.1.isLt hr⟩, p₂.2)
      (blockFilledSym p₁) (hblockFilled_eq p₁) ((hblockFilled_eq p₂).trans (congrArg some h).symm)
    exact Prod.ext (Fin.ext (Fin.mk.inj (congrArg (fun q : Fin k × Fin k ↦ q.1) hp)))
      (congrArg (fun q : Fin k × Fin k ↦ q.2) hp)
  have hcompl_eq : Finset.univ \ availSet l r R b = Finset.univ.image blockFilledSym := by
    ext s
    simp only [availSet, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
      not_forall, not_not, Finset.mem_image, Prod.exists]
    constructor
    · rintro ⟨i, hi1, hi2, j₀, hRi⟩
      let t : Fin r := ⟨i.1 - l * k, by omega⟩
      have hi_eq : Matrix.sudokuBlockEquiv k (⟨l, hl⟩, ⟨t.1, Nat.lt_trans t.isLt hr⟩) = i := by
        apply Fin.ext; rw [sudokuBlockEquiv_apply_eq]; dsimp only [t]; omega
      exact ⟨t, j₀, Option.some.inj ((hblockFilled_eq (t, j₀)).symm.trans (hi_eq.symm ▸ hRi))⟩
    · rintro ⟨t, j₀, rfl⟩
      refine ⟨Matrix.sudokuBlockEquiv k (⟨l, hl⟩, ⟨t.1, Nat.lt_trans t.isLt hr⟩), ?_, ?_, j₀,
        hblockFilled_eq (t, j₀)⟩
      · rw [sudokuBlockEquiv_apply_eq]; exact Nat.le_add_right _ _
      · rw [sudokuBlockEquiv_apply_eq]; exact hblk_row_lt t
  have hcard_sdiff : (Finset.univ \ availSet l r R b).card = k ^ 2 - (availSet l r R b).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [hcompl_eq, Finset.card_image_of_injective _ hblockFilled_inj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard_sdiff
  have hcard_le : (availSet l r R b).card ≤ k ^ 2 := by
    simpa using Finset.card_le_univ (availSet l r R b)
  have hmul : k * (k - r) + r * k = k ^ 2 := by
    rw [mul_comm r k, ← Nat.mul_add, Nat.sub_add_cancel hr.le, sq]
  omega

private lemma length_filter_range_eq_finset (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length = ((Finset.range n).filter fun x ↦ p x = true).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
      List.filter_nil, Finset.range_add_one, Finset.filter_insert]
    cases h : p n <;> simp [h, Finset.mem_filter, Finset.mem_range, ih]

private lemma availBlkRank_eq_card {k l r : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))} {grid : List Bool}
    (hl : l < k) (hr : r < k) (hg : IsGridOfRect k grid R) (b : Fin k) (s : Fin (k ^ 2)) :
    availBlkRank k grid l r b.1 s.1 = ((availSet l r R b).filter fun s' ↦ s'.1 < s.1).card := by
  rw [availBlkRank_def, length_filter_range_eq_finset]
  refine Finset.card_bij (fun x hx ↦ ⟨x, (Finset.mem_range.mp (Finset.mem_filter.mp hx).1).trans
      s.isLt⟩) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ congrArg Fin.val h) (fun s' hs' ↦ ?_)
  · obtain ⟨hx_rng, hx_av⟩ := Finset.mem_filter.mp hx
    have hx_lt : x < s.1 := Finset.mem_range.mp hx_rng
    exact Finset.mem_filter.mpr
      ⟨(isAvailBlk_eq_true_iff hl hr hg b ⟨x, hx_lt.trans s.isLt⟩).mp hx_av, hx_lt⟩
  · obtain ⟨hs'_av, hs'_lt⟩ := Finset.mem_filter.mp hs'
    exact ⟨s'.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs'_lt,
      (isAvailBlk_eq_true_iff hl hr hg b s').mpr hs'_av⟩, rfl⟩

private lemma availBlkRank_lt {k l r : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))} {grid : List Bool}
    (hR : IsPartialSudokuRectangle (l * k + r) (k ^ 2) R)
    (hl : l < k) (hr : r < k) (hg : IsGridOfRect k grid R)
    {b : Fin k} {s : Fin (k ^ 2)} (hs : s ∈ availSet l r R b) :
    availBlkRank k grid l r b.1 s.1 < k * (k - r) := by
  rw [availBlkRank_eq_card hl hr hg b s, ← card_availSet hR hl hr b]
  refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
  have hmem := (Finset.mem_filter.mp (hsub hs)).2
  omega

private lemma availBlkRank_injOn {k l r : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))} {grid : List Bool}
    (hl : l < k) (hr : r < k) (hg : IsGridOfRect k grid R) (b : Fin k) :
    ∀ s₁ ∈ availSet l r R b, ∀ s₂ ∈ availSet l r R b,
      availBlkRank k grid l r b.1 s₁.1 = availBlkRank k grid l r b.1 s₂.1 → s₁ = s₂ := by
  intro s₁ hs₁ s₂ hs₂ heq
  rw [availBlkRank_eq_card hl hr hg b s₁, availBlkRank_eq_card hl hr hg b s₂] at heq
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hlt_card : ((availSet l r R b).filter fun s' ↦ s'.1 < s₁.1).card <
        ((availSet l r R b).filter fun s' ↦ s'.1 < s₂.1).card := by
      refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
      · obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hx1, hx2.trans hlt⟩
      · have hmem := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hs₁, hlt⟩))).2
        omega
    omega
  · have hlt_card : ((availSet l r R b).filter fun s' ↦ s'.1 < s₂.1).card <
        ((availSet l r R b).filter fun s' ↦ s'.1 < s₁.1).card := by
      refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
      · obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hx1, hx2.trans hgt⟩
      · have hmem := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hs₂, hgt⟩))).2
        omega
    omega

private noncomputable def availEquiv {k l r : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))} {grid : List Bool}
    (hR : IsPartialSudokuRectangle (l * k + r) (k ^ 2) R)
    (hl : l < k) (hr : r < k) (hg : IsGridOfRect k grid R) (b : Fin k) :
    {s : Fin (k ^ 2) // s ∈ availSet l r R b} ≃ Fin (k * (k - r)) :=
  Equiv.ofBijective
    (fun s ↦ ⟨availBlkRank k grid l r b.1 s.1.1, availBlkRank_lt hR hl hr hg s.2⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun s₁ s₂ h ↦ Subtype.ext (availBlkRank_injOn hl hr hg b s₁.1 s₁.2 s₂.1 s₂.2
        (congrArg Fin.val h)),
       by rw [Fintype.card_coe, card_availSet hR hl hr b, Fintype.card_fin]⟩)

private lemma notInCol_eq_true_iff {k : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))} {grid : List Bool}
    (hg : IsGridOfRect k grid R) (c s : Fin (k ^ 2)) :
    notInCol k grid c.1 s.1 = true ↔ ∀ i : Fin (k ^ 2), R i c ≠ some s := by
  have hsq : k * k = k ^ 2 := (sq k).symm
  rw [notInCol_def]
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true]
  simp only [List.mem_range, hsq, not_exists, not_and]
  constructor
  · intro h i hRic
    refine h i.1 i.isLt ?_
    rw [hg.2 i c s, hRic]; exact decide_eq_true rfl
  · intro h i hi hget
    rw [hg.2 ⟨i, hi⟩ c s, decide_eq_true_eq] at hget
    exact h ⟨i, hi⟩ hget

private lemma stage1Adj_getD_eq_true_iff {k l r : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))} {grid : List Bool}
    (hR : IsPartialSudokuRectangle (l * k + r) (k ^ 2) R)
    (hl : l < k) (hr : r < k) (hg : IsGridOfRect k grid R) (b : Fin k)
    (u v : Fin (k * (k - r))) :
    (stage1Adj k grid l r b.1).getD (u.1 * (k * (k - r)) + v.1) false = true ↔
      let j : Fin k := ⟨u.1 / (k - r),
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq u.2 (Nat.mul_comm _ _))⟩
      let s₀ := ((availEquiv hR hl hr hg b).symm v).1
      ∀ i : Fin (k ^ 2), R i (Matrix.sudokuBlockEquiv k (b, j)) ≠ some s₀ := by
  let d := k - r; let N₁ := k * d
  have hlt : u.1 * N₁ + v.1 < N₁ * N₁ := mul_add_lt_mul u.isLt v.isLt
  have hsq : k * k = k ^ 2 := (sq k).symm
  rw [stage1Adj_def]; dsimp only
  rw [getD_map_range hlt, mul_add_div_eq v.isLt, mul_add_mod_eq v.isLt, hsq, List.any_eq_true]
  let j : Fin k := ⟨u.1 / d, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq u.2 (Nat.mul_comm _ _))⟩
  let s₀ := (availEquiv hR hl hr hg b).symm v
  have hs₀_rk : availBlkRank k grid l r b.1 s₀.1.1 = v.1 :=
    congrArg Fin.val ((availEquiv hR hl hr hg b).apply_symm_apply v)
  constructor
  · rintro ⟨s, hs_mem, hcond⟩
    have hs_lt : s < k ^ 2 := List.mem_range.mp hs_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hs_av : (⟨s, hs_lt⟩ : Fin (k ^ 2)) ∈ availSet l r R b :=
      (isAvailBlk_eq_true_iff hl hr hg b ⟨s, hs_lt⟩).mp hcond.1.1
    have hs_eq : (⟨s, hs_lt⟩ : Fin (k ^ 2)) = s₀.1 :=
      availBlkRank_injOn hl hr hg b ⟨s, hs_lt⟩ hs_av s₀.1 s₀.2 (hcond.1.2.trans hs₀_rk.symm)
    have hs_val : s = s₀.1.1 := congrArg Fin.val hs_eq
    have hncol : notInCol k grid (Matrix.sudokuBlockEquiv k (b, j)).1 s₀.1.1 = true := by
      rw [sudokuBlockEquiv_apply_eq, ← hs_val]; exact hcond.2
    exact (notInCol_eq_true_iff hg (Matrix.sudokuBlockEquiv k (b, j)) s₀.1).mp hncol
  · intro hncol
    refine ⟨s₀.1.1, List.mem_range.mpr s₀.1.isLt, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨(isAvailBlk_eq_true_iff hl hr hg b s₀.1).mpr s₀.2, hs₀_rk⟩, ?_⟩
    rw [← sudokuBlockEquiv_apply_eq b j]
    exact (notInCol_eq_true_iff hg (Matrix.sudokuBlockEquiv k (b, j)) s₀.1).mpr hncol

private lemma stage1_hasPerfectMatch_of_assign {k l r : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))} {grid : List Bool}
    {assign : Fin (k ^ 2) → Finset (Fin (k ^ 2))}
    (hR : IsPartialSudokuRectangle (l * k + r) (k ^ 2) R)
    (hl : l < k) (hr : r < k) (hg : IsGridOfRect k grid R)
    (hassign : IsRowBlockAssignment l r R assign) (b : Fin k) :
    bipHasPerfectMatch (k * (k - r)) (stage1Adj k grid l r b.1) = true := by
  classical
  let d := k - r; let N₁ := k * d
  let eCol : ∀ j : Fin k, assign (Matrix.sudokuBlockEquiv k (b, j)) ≃ Fin d := fun j ↦
    (assign (Matrix.sudokuBlockEquiv k (b, j))).equivFin.trans (finCongr (hassign.1 _))
  let toSym : Fin N₁ → Fin (k ^ 2) := fun u ↦
    let j : Fin k := ⟨u.1 / d, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq u.2 (Nat.mul_comm _ _))⟩
    let t : Fin d := ⟨u.1 % d, Nat.mod_lt u.1 (Nat.sub_pos_of_lt hr)⟩
    ((eCol j).symm t).1
  have htoSym_mem : ∀ u : Fin N₁,
      toSym u ∈ assign (Matrix.sudokuBlockEquiv k (b, ⟨u.1 / d,
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq u.2 (Nat.mul_comm _ _))⟩)) :=
    fun u ↦ ((eCol _).symm _).2
  have htoSym_av : ∀ u : Fin N₁, toSym u ∈ availSet l r R b := fun u ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi1 hi2 j₀ hRi ↦ ?_⟩
    exact hassign.2.2.2 b _ j₀ (toSym u) (htoSym_mem u) i hi1 hi2 hRi
  let toV : Fin N₁ → Fin N₁ := fun u ↦ availEquiv hR hl hr hg b ⟨toSym u, htoSym_av u⟩
  have hinj : Function.Injective toV := fun u₁ u₂ heq ↦ by
    have hsym_eq : toSym u₁ = toSym u₂ :=
      congrArg Subtype.val ((availEquiv hR hl hr hg b).injective heq)
    let j₁ : Fin k := ⟨u₁.1 / d, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq u₁.2 (Nat.mul_comm _ _))⟩
    let j₂ : Fin k := ⟨u₂.1 / d, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq u₂.2 (Nat.mul_comm _ _))⟩
    have hj_eq : j₁ = j₂ := by
      by_contra hjne
      exact Finset.disjoint_left.mp (hassign.2.2.1 b j₁ j₂ hjne)
        (htoSym_mem u₁) (hsym_eq ▸ htoSym_mem u₂)
    have hsub : (eCol j₁).symm ⟨u₁.1 % d, Nat.mod_lt u₁.1 (Nat.sub_pos_of_lt hr)⟩ =
        (eCol j₁).symm ⟨u₂.1 % d, Nat.mod_lt u₂.1 (Nat.sub_pos_of_lt hr)⟩ := by
      apply Subtype.ext
      have h1 : ((eCol j₁).symm ⟨u₁.1 % d, Nat.mod_lt u₁.1 (Nat.sub_pos_of_lt hr)⟩).1 =
          toSym u₁ := rfl
      have h_eq : ∀ j' : Fin k, j' = j₁ →
          ((eCol j').symm ⟨u₂.1 % d, Nat.mod_lt u₂.1 (Nat.sub_pos_of_lt hr)⟩).1 =
            ((eCol j₁).symm ⟨u₂.1 % d, Nat.mod_lt u₂.1 (Nat.sub_pos_of_lt hr)⟩).1 := by
        intro j' hj'; subst hj'; rfl
      exact h1.trans (hsym_eq.trans (h_eq j₂ hj_eq.symm))
    have hmod_eq : u₁.1 % d = u₂.1 % d := congrArg Fin.val ((eCol j₁).symm.injective hsub)
    have hdiv_eq : u₁.1 / d = u₂.1 / d := congrArg Fin.val hj_eq
    apply Fin.ext
    rw [← Nat.div_add_mod u₁.1 d, ← Nat.div_add_mod u₂.1 d, hdiv_eq, hmod_eq]
  let f : Fin N₁ ≃ Fin N₁ := Equiv.ofBijective toV (Finite.injective_iff_bijective.mp hinj)
  refine (bipHasPerfectMatch_eq_true_iff N₁ (stage1Adj k grid l r b.1)).mpr ⟨f, fun u ↦ ?_⟩
  rw [stage1Adj_getD_eq_true_iff hR hl hr hg b u (f u)]
  have hs_eq : ((availEquiv hR hl hr hg b).symm (f u)).1 = toSym u := by
    change ((availEquiv hR hl hr hg b).symm (toV u)).1 = toSym u
    rw [(availEquiv hR hl hr hg b).symm_apply_apply]
  rw [hs_eq]
  exact hassign.2.1 _ (toSym u) (htoSym_mem u)

private def assignOfGrid {k : ℕ} (ag : List Bool) (c : Fin (k ^ 2)) : Finset (Fin (k ^ 2)) :=
  Finset.univ.filter fun s : Fin (k ^ 2) ↦ ag.getD (c.1 * k ^ 2 + s.1) false = true

private lemma stage1AssignGrid_spec {k l r : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))} {grid : List Bool}
    (hR : IsPartialSudokuRectangle (l * k + r) (k ^ 2) R)
    (hl : l < k) (hr : r < k) (hg : IsGridOfRect k grid R)
    (hPerf : ∀ b : Fin k, bipHasPerfectMatch (k * (k - r)) (stage1Adj k grid l r b.1) = true) :
    (stage1AssignGrid k grid l r).length = k ^ 4 ∧
      IsRowBlockAssignment l r R (assignOfGrid (stage1AssignGrid k grid l r)) := by
  let d := k - r; let N₁ := k * d
  have hag_len : (stage1AssignGrid k grid l r).length = k ^ 4 := length_stage1AssignGrid k grid l r
  have hmat_perf : ∀ b : Fin k, isPerfectBipMatch N₁ (bipMaxMatch N₁ (stage1Adj k grid l r b.1)) =
      true := fun b ↦ hPerf b
  have hmat_val : ∀ b : Fin k, isValidBipMatch N₁ (stage1Adj k grid l r b.1)
      (bipMaxMatch N₁ (stage1Adj k grid l r b.1)) = true := fun b ↦
    isValidBipMatch_bipMaxMatch N₁ (stage1Adj k grid l r b.1)
  let equivOf : Fin k → (Fin N₁ ≃ Fin N₁) := fun b ↦
    bipMatchEquiv N₁ (bipMaxMatch N₁ (stage1Adj k grid l r b.1)) (hmat_perf b)
  let symOf : ∀ b j : Fin k, Fin d → Fin (k ^ 2) := fun b j t ↦
    ((availEquiv hR hl hr hg b).symm (equivOf b ⟨j.1 * d + t.1, mul_add_lt_mul j.2 t.2⟩)).1
  have hmem_iff : ∀ (b j : Fin k) (s : Fin (k ^ 2)),
      s ∈ assignOfGrid (stage1AssignGrid k grid l r) (Matrix.sudokuBlockEquiv k (b, j)) ↔
        ∃ t : Fin d, s = symOf b j t := by
    intro b j s
    dsimp only [assignOfGrid]
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), sudokuBlockEquiv_apply_eq,
      getD_stage1AssignGrid, Bool.and_eq_true, List.any_eq_true,
      isAvailBlk_eq_true_iff hl hr hg b s]
    constructor
    · rintro ⟨hs_av, t, ht_mem, hmat⟩
      have ht_lt : t < d := List.mem_range.mp ht_mem
      refine ⟨⟨t, ht_lt⟩, ?_⟩
      have heq_v : equivOf b ⟨j.1 * d + t, mul_add_lt_mul j.2 ht_lt⟩ =
          availEquiv hR hl hr hg b ⟨s, hs_av⟩ :=
        (bipMatchEquiv_apply_eq_iff N₁ _ (hmat_perf b) _ _).mpr hmat
      exact (congrArg (fun v ↦ ((availEquiv hR hl hr hg b).symm v).1) heq_v).trans
        (congrArg Subtype.val ((availEquiv hR hl hr hg b).symm_apply_apply ⟨s, hs_av⟩)) |>.symm
    · rintro ⟨t, rfl⟩
      have hs_av : symOf b j t ∈ availSet l r R b := ((availEquiv hR hl hr hg b).symm _).2
      refine ⟨hs_av, t.1, List.mem_range.mpr t.isLt, ?_⟩
      have hrk : availBlkRank k grid l r b.1 (symOf b j t).1 =
          (equivOf b ⟨j.1 * d + t.1, mul_add_lt_mul j.2 t.2⟩).1 := by
        change (availEquiv hR hl hr hg b ⟨symOf b j t, hs_av⟩).1 = _
        have hsub : (⟨symOf b j t, hs_av⟩ : {s // s ∈ availSet l r R b}) =
            (availEquiv hR hl hr hg b).symm (equivOf b ⟨j.1 * d + t.1, mul_add_lt_mul j.2 t.2⟩) :=
          Subtype.ext rfl
        rw [hsub, (availEquiv hR hl hr hg b).apply_symm_apply]
      rw [hrk]
      exact bipMatchEquiv_matched N₁ _ (hmat_perf b) ⟨j.1 * d + t.1, mul_add_lt_mul j.2 t.2⟩
  have hsym_inj : ∀ b : Fin k, Function.Injective (fun p : Fin k × Fin d ↦ symOf b p.1 p.2) := by
    intro b ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ heq
    have h1 := Subtype.ext heq
    have h2 := (equivOf b).injective ((availEquiv hR hl hr hg b).symm.injective h1)
    have hval := congrArg Fin.val h2
    dsimp only at hval
    have hj : j₁.1 = j₂.1 := by
      have := congrArg (· / d) hval
      rwa [mul_add_div_eq t₁.isLt, mul_add_div_eq t₂.isLt] at this
    have ht : t₁.1 = t₂.1 := by
      have := congrArg (· % d) hval
      rwa [mul_add_mod_eq t₁.isLt, mul_add_mod_eq t₂.isLt] at this
    exact Prod.ext (Fin.ext hj) (Fin.ext ht)
  refine ⟨hag_len, isRowBlockAssignment_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro c
    rw [← sudokuBlockEquiv_blockIdx_cellOffset k c]
    let b := sudokuBlockIdx k c; let j := sudokuCellOffset k c
    have himg : assignOfGrid (stage1AssignGrid k grid l r) (Matrix.sudokuBlockEquiv k (b, j)) =
        Finset.univ.image (symOf b j) := by
      ext s; simp only [hmem_iff b j s, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]
    have hinj_j : Function.Injective (symOf b j) := fun t₁ t₂ h ↦
      have hp := hsym_inj b (a₁ := (j, t₁)) (a₂ := (j, t₂)) h
      congrArg Prod.snd hp
    rw [himg, Finset.card_image_of_injective _ hinj_j, Finset.card_univ, Fintype.card_fin]
  · intro c s hs i
    rw [← sudokuBlockEquiv_blockIdx_cellOffset k c] at hs ⊢
    obtain ⟨t, rfl⟩ := (hmem_iff _ _ s).mp hs
    let b := sudokuBlockIdx k c; let j := sudokuCellOffset k c
    let u : Fin N₁ := ⟨j.1 * d + t.1, mul_add_lt_mul j.isLt t.isLt⟩
    have hadj := bipMatchEquiv_adj N₁ (stage1Adj k grid l r b.1) _ (hmat_val b) (hmat_perf b) u
    have hdiv : (⟨u.1 / d, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq u.2 (Nat.mul_comm _ _))⟩ :
        Fin k) = j := Fin.ext (mul_add_div_eq t.isLt)
    have hncol := (stage1Adj_getD_eq_true_iff hR hl hr hg b u (equivOf b u)).mp hadj
    dsimp only at hncol; rw [hdiv] at hncol; exact hncol i
  · intro b j₁ j₂ hjne
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    obtain ⟨t₁, ht₁⟩ := (hmem_iff b j₁ s).mp hs₁
    obtain ⟨t₂, ht₂⟩ := (hmem_iff b j₂ s).mp hs₂
    exact hjne (congrArg Prod.fst (hsym_inj b (a₁ := (j₁, t₁)) (a₂ := (j₂, t₂))
      (ht₁.symm.trans ht₂)))
  · intro b j₁ j₂ s' hs i hi1 hi2
    obtain ⟨t₁, ht₁⟩ := (hmem_iff b j₁ s').mp hs
    have hs_av := ((availEquiv hR hl hr hg b).symm
      (equivOf b ⟨j₁.1 * d + t₁.1, mul_add_lt_mul j₁.isLt t₁.isLt⟩)).2
    rw [ht₁]; exact (Finset.mem_filter.mp hs_av).2 i hi1 hi2 j₂

private lemma stageTwo_col_card_le {k l' r' : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    {assign : Fin (k ^ 2) → Finset (Fin (k ^ 2))}
    (hR : IsPartialSudokuRectangle (l' * k + r') (k ^ 2) R)
    (hl' : l' < k) (hr' : r' < k) (hassign : IsRowBlockAssignment l' r' R assign)
    (s : Fin (k ^ 2)) :
    (Finset.univ.filter fun c : Fin (k ^ 2) ↦ s ∈ assign c).card ≤ k - r' := by
  classical
  let colsOf : Finset (Fin (k ^ 2)) := Finset.univ.filter fun c ↦ s ∈ assign c
  change colsOf.card ≤ k - r'
  have hblk_injOn : Set.InjOn (sudokuBlockIdx k) (colsOf : Set (Fin (k ^ 2))) := by
    intro c₁ hc₁ c₂ hc₂ hbeq
    have hc₁' : s ∈ assign c₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hc₁)).2
    have hc₂' : s ∈ assign c₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hc₂)).2
    have hce : sudokuCellOffset k c₁ = sudokuCellOffset k c₂ := by
      by_contra hne
      have hd := hassign.2.2.1 (sudokuBlockIdx k c₁) (sudokuCellOffset k c₁)
        (sudokuCellOffset k c₂) hne
      rw [sudokuBlockEquiv_blockIdx_cellOffset] at hd
      have hc2_rw : Matrix.sudokuBlockEquiv k
          (sudokuBlockIdx k c₁, sudokuCellOffset k c₂) = c₂ := by
        rw [hbeq, sudokuBlockEquiv_blockIdx_cellOffset]
      rw [hc2_rw] at hd
      exact Finset.disjoint_left.mp hd hc₁' hc₂'
    have he1 := sudokuBlockEquiv_blockIdx_cellOffset k c₁
    have he2 := sudokuBlockEquiv_blockIdx_cellOffset k c₂
    rw [hbeq, hce] at he1; exact he1.symm.trans he2
  have hk2_lt : ∀ t : Fin r', l' * k + t.1 < l' * k + r' := fun t ↦
    Nat.add_lt_add_left t.isLt (l' * k)
  have hrow_lt : ∀ t : Fin r', l' * k + t.1 < k ^ 2 := fun t ↦ lt_of_lt_of_le (hk2_lt t) hR.1
  let colOfRow : Fin r' → Fin (k ^ 2) := fun t ↦
    (hR.existsUnique_col_eq_some (r := ⟨l' * k + t.1, hrow_lt t⟩) (hk2_lt t) s).choose
  let blkOfRow : Fin r' → Fin k := fun t ↦ sudokuBlockIdx k (colOfRow t)
  have hblk_row_inj : Function.Injective blkOfRow := by
    intro t₁ t₂ hbeq
    have h1 := (hR.existsUnique_col_eq_some (r := ⟨l' * k + t₁.1, hrow_lt t₁⟩)
      (hk2_lt t₁) s).choose_spec.1
    have h2 := (hR.existsUnique_col_eq_some (r := ⟨l' * k + t₂.1, hrow_lt t₂⟩)
      (hk2_lt t₂) s).choose_spec.1
    have hrow_range : l' * k + r' < (l' + 1) * k := by
      rw [Nat.add_one_mul]; exact Nat.add_lt_add_left hr' (l' * k)
    have hrb₁ : sudokuBlockIdx k ⟨l' * k + t₁.1, hrow_lt t₁⟩ = ⟨l', hl'⟩ := by
      rw [Fin.ext_iff, sudokuBlockIdx_val]
      exact Nat.div_eq_of_lt_le (Nat.le_add_right _ _) (lt_trans (hk2_lt t₁) hrow_range)
    have hrb₂ : sudokuBlockIdx k ⟨l' * k + t₂.1, hrow_lt t₂⟩ = ⟨l', hl'⟩ := by
      rw [Fin.ext_iff, sudokuBlockIdx_val]
      exact Nat.div_eq_of_lt_le (Nat.le_add_right _ _) (lt_trans (hk2_lt t₂) hrow_range)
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
    have hc_eq : Matrix.sudokuBlockEquiv k (b, sudokuCellOffset k c) = c := by
      rw [← hbc, sudokuBlockEquiv_blockIdx_cellOffset]
    have hcol_eq : Matrix.sudokuBlockEquiv k (b, sudokuCellOffset k (colOfRow t)) =
        colOfRow t := by
      rw [← hbt, sudokuBlockEquiv_blockIdx_cellOffset]
    have hspec := (hR.existsUnique_col_eq_some (r := ⟨l' * k + t.1, hrow_lt t⟩)
      (hk2_lt t) s).choose_spec.1
    have hcs' : s ∈ assign (Matrix.sudokuBlockEquiv k (b, sudokuCellOffset k c)) := by
      rwa [hc_eq]
    have hdisj := hassign.2.2.2 b (sudokuCellOffset k c)
      (sudokuCellOffset k (colOfRow t)) s hcs' ⟨l' * k + t.1, hrow_lt t⟩
      (Nat.le_add_right _ _) (hk2_lt t)
    rw [hcol_eq] at hdisj; exact hdisj hspec
  calc colsOf.card = (colsOf.image (sudokuBlockIdx k)).card :=
      (Finset.card_image_of_injOn hblk_injOn).symm
    _ ≤ (Finset.univ \ B_s).card := Finset.card_le_card hsub
    _ = k - B_s.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    _ = k - r' := by
      rw [Finset.card_image_of_injective _ hblk_row_inj, Finset.card_univ, Fintype.card_fin]

private lemma stage2Step_inv {k l' r' t : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))} {st : List Bool}
    (hl' : l' < k) (hrt : r' + t < k)
    (hR : IsPartialSudokuRectangle (l' * k + (r' + t)) (k ^ 2) R)
    (hg : IsGridOfRect k ((List.range (k ^ 6)).map fun idx ↦ st.getD (k ^ 4 + idx) false) R)
    (hassign : IsRowBlockAssignment l' (r' + t) R
      (assignOfGrid ((List.range (k ^ 4)).map fun idx ↦ st.getD idx false))) :
    let st' := stage2Step k l' r' t st
    ∃ R' : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))),
      IsPartialSudokuRectangle (l' * k + (r' + (t + 1))) (k ^ 2) R' ∧
        PartialRefines (fun i j ↦ R i j) (fun i j ↦ R' i j) ∧
        IsGridOfRect k ((List.range (k ^ 6)).map fun idx ↦ st'.getD (k ^ 4 + idx) false) R' ∧
        IsRowBlockAssignment l' (r' + (t + 1)) R'
          (assignOfGrid ((List.range (k ^ 4)).map fun idx ↦ st'.getD idx false)) := by
  classical
  let currAssign := (List.range (k ^ 4)).map fun idx ↦ st.getD idx false
  have hperf : bipHasPerfectMatch (k ^ 2) currAssign = true := by
    refine bipHasPerfectMatch_of_hall (Nat.sub_pos_of_lt hrt) (fun c ↦ ?_) (fun s ↦ ?_)
    · exact hassign.1 c
    · have hle := stageTwo_col_card_le hR hl' hrt hassign s
      dsimp only [assignOfGrid] at hle
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hle
  let mat := bipMaxMatch (k ^ 2) currAssign
  have hmat_perf : isPerfectBipMatch (k ^ 2) mat = true := hperf
  have hmat_val : isValidBipMatch (k ^ 2) currAssign mat = true :=
    isValidBipMatch_bipMaxMatch (k ^ 2) currAssign
  let g := bipMatchEquiv (k ^ 2) mat hmat_perf
  have hg_adj : ∀ c : Fin (k ^ 2), g c ∈ assignOfGrid currAssign c := fun c ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, bipMatchEquiv_adj _ _ _ hmat_val hmat_perf c⟩
  let rowVal := l' * k + r' + t
  have hrow_range : rowVal < (l' + 1) * k := by rw [Nat.add_one_mul]; omega
  let R' : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))) :=
    Matrix.of fun i c ↦ if i.1 = rowVal then some (g c) else R i c
  have href : PartialRefines (fun i j ↦ R i j) (fun i j ↦ R' i j) := by
    rw [partialRefines_iff]; intro i c s hRic
    have hilt : i.1 < l' * k + (r' + t) := ((hR.isSome_iff i c).mp (by rw [hRic]; rfl)).1
    dsimp only [R', Matrix.of_apply]; split_ifs with hi
    · omega
    · exact hRic
  have hR'_row : ∀ i c₁ c₂ s, R' i c₁ = some s → R' i c₂ = some s → c₁ = c₂ := by
    intro i c₁ c₂ s h₁ h₂; dsimp only [R', Matrix.of_apply] at h₁ h₂
    split_ifs at h₁ h₂
    · exact g.injective ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
    · exact hR.isPartialSudokuSquare.row_inj h₁ h₂
  have hR'_col : ∀ c i₁ i₂ s, R' i₁ c = some s → R' i₂ c = some s → i₁ = i₂ := by
    intro c i₁ i₂ s h₁ h₂; dsimp only [R', Matrix.of_apply] at h₁ h₂
    split_ifs at h₁ with hi₁ <;> split_ifs at h₂ with hi₂
    · exact Fin.ext (hi₁.trans hi₂.symm)
    · exact ((hassign.2.1 c s (Option.some.inj h₁ ▸ hg_adj c) i₂ h₂)).elim
    · exact ((hassign.2.1 c s (Option.some.inj h₂ ▸ hg_adj c) i₁ h₁)).elim
    · exact hR.isPartialSudokuSquare.col_inj h₁ h₂
  have hR'_blk : ∀ b₁ b₂ : Fin k, ∀ p₁ p₂ : Fin k × Fin k, ∀ s,
      R' (Matrix.sudokuBlockEquiv k (b₁, p₁.1)) (Matrix.sudokuBlockEquiv k (b₂, p₁.2)) = some s →
      R' (Matrix.sudokuBlockEquiv k (b₁, p₂.1)) (Matrix.sudokuBlockEquiv k (b₂, p₂.2)) = some s →
      p₁ = p₂ := by
    intro b₁ b₂ p₁ p₂ s h₁ h₂
    let r₁ := Matrix.sudokuBlockEquiv k (b₁, p₁.1); let c₁ := Matrix.sudokuBlockEquiv k (b₂, p₁.2)
    let r₂ := Matrix.sudokuBlockEquiv k (b₁, p₂.1); let c₂ := Matrix.sudokuBlockEquiv k (b₂, p₂.2)
    dsimp only [R', Matrix.of_apply] at h₁ h₂
    split_ifs at h₁ with hr₁ <;> split_ifs at h₂ with hr₂
    · have hc_eq : c₁ = c₂ := g.injective ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
      have hj_eq : p₁.2 = p₂.2 := (Prod.mk.inj ((Matrix.sudokuBlockEquiv k).injective hc_eq)).2
      have hx_eq : r₁.1 = r₂.1 := hr₁.trans hr₂.symm
      have hi_eq : p₁.1 = p₂.1 :=
        (Prod.mk.inj ((Matrix.sudokuBlockEquiv k).injective (Fin.ext hx_eq))).2
      exact Prod.ext hi_eq hj_eq
    · have hb₁ : b₁.1 = l' := by
        rw [← sudokuBlockIdx_sudokuBlockEquiv k b₁ p₁.1, sudokuBlockIdx_val]
        exact Nat.div_eq_of_lt_le (by omega) (hr₁ ▸ hrow_range)
      have hr₂_ge : l' * k ≤ r₂.1 := by
        change l' * k ≤ (Matrix.sudokuBlockEquiv k (b₁, p₂.1)).1
        rw [sudokuBlockEquiv_apply_eq, hb₁]; exact Nat.le_add_right _ _
      have hr₂_lt : r₂.1 < l' * k + (r' + t) := ((hR.isSome_iff r₂ c₂).mp (by rw [h₂]; rfl)).1
      exact (hassign.2.2.2 b₂ p₁.2 p₂.2 s (Option.some.inj h₁ ▸ hg_adj c₁) r₂
        hr₂_ge hr₂_lt h₂).elim
    · have hb₁ : b₁.1 = l' := by
        rw [← sudokuBlockIdx_sudokuBlockEquiv k b₁ p₂.1, sudokuBlockIdx_val]
        exact Nat.div_eq_of_lt_le (by omega) (hr₂ ▸ hrow_range)
      have hr₁_ge : l' * k ≤ r₁.1 := by
        change l' * k ≤ (Matrix.sudokuBlockEquiv k (b₁, p₁.1)).1
        rw [sudokuBlockEquiv_apply_eq, hb₁]; exact Nat.le_add_right _ _
      have hr₁_lt : r₁.1 < l' * k + (r' + t) := ((hR.isSome_iff r₁ c₁).mp (by rw [h₁]; rfl)).1
      exact (hassign.2.2.2 b₂ p₂.2 p₁.2 s (Option.some.inj h₂ ▸ hg_adj c₂) r₁
        hr₁_ge hr₁_lt h₁).elim
    · exact hR.isPartialSudokuSquare.2 b₁ b₂ p₁ p₂ s h₁ h₂
  have hR' : IsPartialSudokuRectangle (l' * k + (r' + (t + 1))) (k ^ 2) R' := by
    have hrow_le : l' * k + (r' + (t + 1)) ≤ k ^ 2 := by
      have hk2 : (l' + 1) * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k hl'
      rw [Nat.add_one_mul] at hk2; omega
    refine isPartialSudokuRectangle_iff.mpr ⟨hrow_le, le_rfl,
      isPartialSudokuSquare_iff.mpr ⟨⟨hR'_row, hR'_col⟩, hR'_blk⟩, fun i c ↦ ?_⟩
    dsimp only [R', Matrix.of_apply]
    split_ifs with hi
    · simp only [Option.isSome_some, true_iff]; exact ⟨by omega, c.isLt⟩
    · rw [hR.isSome_iff i c]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
  let st' := stage2Step k l' r' t st
  let ag' := (List.range (k ^ 4)).map fun idx ↦ st'.getD idx false
  let g' := (List.range (k ^ 6)).map fun idx ↦ st'.getD (k ^ 4 + idx) false
  have hg' : IsGridOfRect k g' R' := by
    refine ⟨by simp [g'], fun i j s ↦ ?_⟩
    let idx := (i.1 * k ^ 2 + j.1) * k ^ 2 + s.1
    have hidx_lt : idx < k ^ 6 := by
      have hmul := mul_add_lt_mul (mul_add_lt_mul i.isLt j.isLt) s.isLt
      rwa [← pow_add, ← pow_add] at hmul
    dsimp only [g', st']
    rw [getD_map_range hidx_lt, getD_stage2Step_right st hidx_lt]
    have hij_eq : idx / k ^ 2 = i.1 * k ^ 2 + j.1 := mul_add_div_eq s.isLt
    have hs_eq : idx % k ^ 2 = s.1 := mul_add_mod_eq s.isLt
    have hi_eq : idx / (k ^ 2 * k ^ 2) = i.1 := by
      rw [← Nat.div_div_eq_div_mul, hij_eq, mul_add_div_eq j.isLt]
    have hj_eq : idx / k ^ 2 % k ^ 2 = j.1 := by rw [hij_eq, mul_add_mod_eq j.isLt]
    rw [hi_eq, hj_eq, hs_eq]
    dsimp only [R', Matrix.of_apply]
    by_cases hir : i.1 = rowVal
    · have hir' : decide (i.1 = l' * k + r' + t) = true := decide_eq_true hir
      have h1 : (if decide (i.1 = l' * k + r' + t) = true then
          (bipMaxMatch (k ^ 2) currAssign).getD (j.1 * k ^ 2 + s.1) false
        else st.getD (k ^ 4 + idx) false) =
          mat.getD (j.1 * k ^ 2 + s.1) false := by rw [hir']; rfl
      rw [h1]; split_ifs
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Option.some.injEq,
        ← bipMatchEquiv_apply_eq_iff _ _ hmat_perf j s]
    · have hir' : decide (i.1 = l' * k + r' + t) = false := decide_eq_false hir
      have h1 : (if decide (i.1 = l' * k + r' + t) = true then
          (bipMaxMatch (k ^ 2) currAssign).getD (j.1 * k ^ 2 + s.1) false
        else st.getD (k ^ 4 + idx) false) = st.getD (k ^ 4 + idx) false := by
        rw [hir']; exact ite_eq_right Bool.false_ne_true
      rw [h1]; split_ifs
      have hg_idx := hg.2 i j s
      rw [getD_map_range hidx_lt] at hg_idx; exact hg_idx
  have hag'_mem : ∀ c s : Fin (k ^ 2),
      s ∈ assignOfGrid ag' c ↔ s ∈ assignOfGrid currAssign c ∧ s ≠ g c := fun c s ↦ by
    have hcs : c.1 * k ^ 2 + s.1 < k ^ 4 := by
      have hmul := mul_add_lt_mul c.isLt s.isLt; rwa [← pow_add] at hmul
    simp only [assignOfGrid, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [ag', st']
    rw [getD_map_range hcs, getD_stage2Step_left st hcs]
    change (st.getD _ false && !(mat.getD _ false)) = true ↔ _
    rw [getD_map_range hcs, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      ← bipMatchEquiv_apply_eq_iff _ _ hmat_perf c s]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 h.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 h.symm⟩⟩
  have hassign' : IsRowBlockAssignment l' (r' + (t + 1)) R' (assignOfGrid ag') := by
    rw [isRowBlockAssignment_iff]
    refine ⟨fun c ↦ ?_, fun c s hs i ↦ ?_, fun b j₁ j₂ hjne ↦ ?_, fun b j₁ j₂ s hs i hi1 hi2 ↦ ?_⟩
    · have her : assignOfGrid ag' c = (assignOfGrid currAssign c).erase (g c) := by
        ext s; rw [hag'_mem c s, Finset.mem_erase, and_comm]
      rw [her, Finset.card_erase_of_mem (hg_adj c), hassign.1 c]; omega
    · obtain ⟨hs1, hs2⟩ := (hag'_mem c s).mp hs
      dsimp only [R', Matrix.of_apply]; split_ifs with hi
      · exact fun heq ↦ hs2 (Option.some.inj heq).symm
      · exact hassign.2.1 c s hs1 i
    · rw [Finset.disjoint_left]; intro s hs₁ hs₂
      exact Finset.disjoint_left.mp (hassign.2.2.1 b j₁ j₂ hjne)
        ((hag'_mem _ s).mp hs₁).1 ((hag'_mem _ s).mp hs₂).1
    · obtain ⟨hs1, hs2⟩ := (hag'_mem _ s).mp hs
      dsimp only [R', Matrix.of_apply]; split_ifs with hi
      · intro heq
        have hgs : g (Matrix.sudokuBlockEquiv k (b, j₂)) = s := Option.some.inj heq
        by_cases hj : j₁ = j₂
        · subst hj; exact hs2 hgs.symm
        · exact Finset.disjoint_left.mp (hassign.2.2.1 b j₁ j₂ hj) hs1
            (hgs ▸ hg_adj (Matrix.sudokuBlockEquiv k (b, j₂)))
      · exact hassign.2.2.2 b j₁ j₂ s hs1 i hi1 (by omega)
  exact ⟨R', hR', href, hg', hassign'⟩

private lemma completeRowBlock_spec {k l' r' : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))} {grid : List Bool}
    (hl' : l' < k) (hr' : r' < k)
    (hR : IsPartialSudokuRectangle (l' * k + r') (k ^ 2) R)
    (hg : IsGridOfRect k grid R)
    (hPerf : ∀ b : Fin k, bipHasPerfectMatch (k * (k - r')) (stage1Adj k grid l' r' b.1) = true) :
    ∃ R' : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))),
      IsPartialSudokuRectangle ((l' + 1) * k) (k ^ 2) R' ∧
        PartialRefines (fun i j ↦ R i j) (fun i j ↦ R' i j) ∧
        IsGridOfRect k (completeRowBlock k l' r' grid) R' := by
  let stepFn := fun q : (RowBlkArg × ℕ) × List Bool ↦
    stage2Step q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.2 q.2
  let initFn := fun x : RowBlkArg ↦
    stage1AssignGrid x.1.1.1 x.2 x.1.1.2 x.1.2 ++ copyGrid x.1.1.1 x.2
  let x₀ : RowBlkArg := (((k, l'), r'), grid)
  obtain ⟨hag_len, hassign⟩ := stage1AssignGrid_spec hR hl' hr' hg hPerf
  have hinv : ∀ t ≤ k - r',
      let st := iterUnary stepFn initFn x₀ t
      ∃ Rt : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))),
        IsPartialSudokuRectangle (l' * k + (r' + t)) (k ^ 2) Rt ∧
          PartialRefines (fun i j ↦ R i j) (fun i j ↦ Rt i j) ∧
          IsGridOfRect k ((List.range (k ^ 6)).map fun idx ↦ st.getD (k ^ 4 + idx) false) Rt ∧
          IsRowBlockAssignment l' (r' + t) Rt
            (assignOfGrid ((List.range (k ^ 4)).map fun idx ↦ st.getD idx false)) := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [iterUnary_zero]; dsimp only [initFn, x₀]
      rw [copyGrid_eq_of_length hg.1]
      have hag_eq : ((List.range (k ^ 4)).map fun idx ↦
          (stage1AssignGrid k grid l' r' ++ grid).getD idx false) =
          stage1AssignGrid k grid l' r' := by
        refine list_ext_getD (by simp [hag_len]) fun idx hidx ↦ ?_
        simp only [List.length_map, List.length_range] at hidx
        rw [getD_map_range hidx, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (hag_len ▸ hidx)]; rfl
      have hg_eq : ((List.range (k ^ 6)).map fun idx ↦
          (stage1AssignGrid k grid l' r' ++ grid).getD (k ^ 4 + idx) false) = grid := by
        refine list_ext_getD (by simp [hg.1]) fun idx hidx ↦ ?_
        simp only [List.length_map, List.length_range] at hidx
        rw [getD_map_range hidx, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega), hag_len, Nat.add_sub_cancel_left]; rfl
      exact ⟨R, by simpa using hR, PartialRefines.refl _, by rwa [hg_eq],
        by rw [Nat.add_zero, hag_eq]; exact hassign⟩
    | succ t ih =>
      intro ht_le
      obtain ⟨Rt, hRt, href_t, hgt, hassignt⟩ := ih (by omega)
      rw [iterUnary_succ]
      obtain ⟨R', hR', href', hg', hassign'⟩ :=
        stage2Step_inv hl' (by omega) hRt hgt hassignt
      exact ⟨R', hR', href_t.trans href', hg', hassign'⟩
  obtain ⟨Rf, hRf, href, hgf, _⟩ := hinv (k - r') le_rfl
  have hrow_eq : l' * k + (r' + (k - r')) = (l' + 1) * k := by
    rw [Nat.add_one_mul, Nat.add_sub_of_le hr'.le]
  rw [hrow_eq] at hRf
  have hcomp_eq : completeRowBlock k l' r' grid =
      (List.range (k ^ 6)).map fun idx ↦
        (iterUnary stepFn initFn x₀ (k - r')).getD (k ^ 4 + idx) false :=
    completeRowBlock_def k l' r' grid
  exact ⟨Rf, hRf, href, hcomp_eq ▸ hgf⟩

private lemma completeRawGrid_spec {k m : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))} {grid : List Bool}
    (hR : IsSudokuRectangle m R) (hg : IsGridOfRect k grid R)
    (hDec : decideGrid k grid = true) :
    ∃ M : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2)),
      M.IsSudokuMatrixFinSq ∧ PartialExtends (fun i j ↦ R i j) (fun i j ↦ M i j) ∧
        boolsToMatrix k (completeRawGrid k grid) = M := by
  have hm_lt : m < k ^ 2 := (isSudokuRectangle_iff.mp hR).1
  have hk_pos : 0 < k := by
    by_contra hk0; have : k = 0 := by omega
    subst this; simp at hm_lt
  have hm_eq : rectNumRows k grid = m := rectNumRows_eq hR hg
  let l := m / k; let r := m % k
  have hm_split : l * k + r = m := by rw [mul_comm]; exact Nat.div_add_mod m k
  have hl_lt : l < k := Nat.div_lt_of_lt_mul (by rwa [← sq])
  have hr_lt : r < k := Nat.mod_lt m hk_pos
  have hDec0 : ∀ b : Fin k, bipHasPerfectMatch (k * (k - r)) (stage1Adj k grid l r b.1) = true := by
    intro b
    have hdec' := hDec
    rw [decideGrid_def] at hdec'
    dsimp only at hdec'
    rw [hm_eq, Bool.and_eq_true, List.all_eq_true] at hdec'
    exact hdec'.2 b.1 (List.mem_range.mpr b.isLt)
  let stepFn := fun q : (RowBlkArg × ℕ) × List Bool ↦
    completeRowBlock q.1.1.1.1.1 (q.1.1.1.1.2 + q.1.2)
      (if decide (q.1.2 = 0) then q.1.1.1.2 else 0) q.2
  let initFn := fun x : RowBlkArg ↦ copyGrid x.1.1.1 x.2
  let x₀ : RowBlkArg := (((k, l), r), grid)
  have hinv : ∀ idx ≤ k - l,
      ∃ Ri : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))),
        IsPartialSudokuRectangle ((l + idx) * k + (if idx = 0 then r else 0)) (k ^ 2) Ri ∧
          PartialRefines (fun i j ↦ R i j) (fun i j ↦ Ri i j) ∧
          IsGridOfRect k (iterUnary stepFn initFn x₀ idx) Ri := by
    intro idx
    induction idx with
    | zero =>
      intro _
      rw [iterUnary_zero]; dsimp only [initFn, x₀]; rw [copyGrid_eq_of_length hg.1]
      exact ⟨R, by simpa [hm_split] using hR.isPartialSudokuRectangle, PartialRefines.refl _, hg⟩
    | succ idx ih =>
      intro hle
      obtain ⟨Ri, hRi, href_i, hgi⟩ := ih (by omega)
      have hl'_lt : l + idx < k := by omega
      have hperf_i : ∀ b : Fin k, bipHasPerfectMatch
          (k * (k - (if idx = 0 then r else 0)))
          (stage1Adj k (iterUnary stepFn initFn x₀ idx) (l + idx)
            (if idx = 0 then r else 0) b.1) = true := by
        cases idx with
        | zero =>
          rw [iterUnary_zero]; dsimp only [initFn, x₀]
          rw [copyGrid_eq_of_length hg.1]; simpa
        | succ idx' =>
          intro b
          have hr0 : (if idx' + 1 = 0 then r else 0) = 0 := by simp
          rw [hr0] at hRi ⊢
          obtain ⟨assign, hassign⟩ :=
            exists_isRowBlockAssignment hRi hl'_lt hk_pos (Or.inl rfl)
          exact stage1_hasPerfectMatch_of_assign hRi hl'_lt hk_pos hgi hassign b
      have hr'_lt : (if idx = 0 then r else 0) < k := by split_ifs <;> assumption
      obtain ⟨R', hR', href', hg'⟩ := completeRowBlock_spec hl'_lt hr'_lt hRi hgi hperf_i
      have heq_row : (l + (idx + 1)) * k + (if idx + 1 = 0 then r else 0) =
          ((l + idx) + 1) * k := by
        simp [Nat.add_assoc]
      have hstep_eq : iterUnary stepFn initFn x₀ (idx + 1) =
          completeRowBlock k (l + idx) (if idx = 0 then r else 0)
            (iterUnary stepFn initFn x₀ idx) := by
        rw [iterUnary_succ]; dsimp only [stepFn, x₀]; cases idx <;> rfl
      rw [hstep_eq, heq_row]
      exact ⟨R', hR', href_i.trans href', hg'⟩
  obtain ⟨Rf, hRf, href, hgf⟩ := hinv (k - l) le_rfl
  have hfin_row : (l + (k - l)) * k + (if k - l = 0 then r else 0) = k ^ 2 := by
    rw [Nat.add_sub_of_le hl_lt.le, sq]; split_ifs <;> omega
  rw [hfin_row] at hRf
  let M : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2)) :=
    Matrix.of fun i j ↦ (Rf i j).get ((hRf.isSome_iff i j).mpr ⟨i.isLt, j.isLt⟩)
  have hRf_eq : ∀ i j, Rf i j = some (M i j) := fun i j ↦ (Option.some_get _).symm
  have hM : M.IsSudokuMatrixFinSq := by
    rw [Matrix.isSudokuMatrixFinSq_iff]
    refine ⟨fun i c₁ c₂ h ↦ hRf.isPartialSudokuSquare.row_inj (hRf_eq i c₁)
        ((hRf_eq i c₂).trans (congrArg some h).symm),
      fun c i₁ i₂ h ↦ hRf.isPartialSudokuSquare.col_inj (hRf_eq i₁ c)
        ((hRf_eq i₂ c).trans (congrArg some h).symm),
      fun b₁ b₂ p₁ p₂ h ↦ hRf.isPartialSudokuSquare.2 b₁ b₂ p₁ p₂ _ (hRf_eq _ _)
        ((hRf_eq _ _).trans (congrArg some h).symm)⟩
  have hExt : PartialExtends (fun i j ↦ R i j) (fun i j ↦ M i j) := by
    rw [partialExtends_iff]; intro i j s hRij
    exact Option.some.inj ((hRf_eq i j).symm.trans ((partialRefines_iff.mp href) i j s hRij))
  have hraw_eq : completeRawGrid k grid = iterUnary stepFn initFn x₀ (k - l) := by
    rw [completeRawGrid_def]; dsimp only; rw [hm_eq]
  have hbm : boolsToMatrix k (completeRawGrid k grid) = M := by
    ext i j
    refine congrArg Fin.val (boolsToMatrix_apply_eq ?_ fun s hs_lt ↦ ?_)
    · rw [hraw_eq, hgf.2 i j (M i j), hRf_eq i j, decide_eq_true rfl]
    · rw [hraw_eq, hgf.2 i j s, hRf_eq i j]
      exact decide_eq_false (fun heq ↦ by
        have hval := congrArg Fin.val (Option.some.inj heq)
        omega)
  exact ⟨M, hM, hExt, hbm⟩

/-- `decideSudokuRect ⟨k, R⟩ = true` if and only if the `m × k²` Sudoku rectangle `R` is
completable to a Sudoku square. -/
theorem decideSudokuRect_eq_true_iff {k m : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsSudokuRectangle m R) :
    decideSudokuRect ⟨k, R⟩ = true ↔ IsSudokuCompletable R := by
  have hm_lt : m < k ^ 2 := (isSudokuRectangle_iff.mp hR).1
  have hk_pos : 0 < k := by
    by_contra hk0; have : k = 0 := by omega
    subst this; simp at hm_lt
  have hg := isGridOfRect_rectToBools k R
  have hm_eq : rectNumRows k (rectToBools k R) = m := rectNumRows_eq hR hg
  let l := m / k; let r := m % k
  have hm_split : l * k + r = m := by rw [mul_comm]; exact Nat.div_add_mod m k
  have hl_lt : l < k := Nat.div_lt_of_lt_mul (by rwa [← sq])
  have hr_lt : r < k := Nat.mod_lt m hk_pos
  have hR' : IsSudokuRectangle (l * k + r) R := hm_split.symm ▸ hR
  constructor
  · intro hdec
    have hPerf : ∀ b : Fin k, bipHasPerfectMatch (k * (k - r))
        (stage1Adj k (rectToBools k R) l r b.1) = true := by
      rw [decideSudokuRect_def, decideGrid_def] at hdec
      dsimp only at hdec
      rw [hm_eq, Bool.and_eq_true, List.all_eq_true] at hdec
      exact fun b ↦ hdec.2 b.1 (List.mem_range.mpr b.isLt)
    obtain ⟨_, hassign⟩ := stage1AssignGrid_spec hR'.isPartialSudokuRectangle hl_lt hr_lt hg hPerf
    exact (isSudokuCompletable_iff_exists_isRowBlockAssignment hR' hl_lt hr_lt).mpr
      ⟨_, hassign⟩
  · intro hComp
    obtain ⟨assign, hassign⟩ :=
      (isSudokuCompletable_iff_exists_isRowBlockAssignment hR' hl_lt hr_lt).mp hComp
    rw [decideSudokuRect_def, decideGrid_def]
    dsimp only
    rw [hm_eq, Bool.and_eq_true, List.all_eq_true]
    refine ⟨decide_eq_true hk_pos, fun b hb ↦ ?_⟩
    exact stage1_hasPerfectMatch_of_assign hR'.isPartialSudokuRectangle hl_lt hr_lt hg hassign
      ⟨b, List.mem_range.mp hb⟩

/-- `(completeSudokuRect ⟨k, R⟩).2 = none` if and only if the `m × k²` Sudoku rectangle `R` is
not completable to a Sudoku square. -/
theorem completeSudokuRect_eq_none_iff {k m : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsSudokuRectangle m R) :
    (completeSudokuRect ⟨k, R⟩).2 = none ↔ ¬ IsSudokuCompletable R := by
  rw [completeSudokuRect_def]
  dsimp only
  change (if decideSudokuRect ⟨k, R⟩ then _ else none) = none ↔ _
  cases hdec : decideSudokuRect ⟨k, R⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, true_iff]
    intro hComp; rw [(decideSudokuRect_eq_true_iff hR).mpr hComp] at hdec; cases hdec
  · simp only [↓reduceIte, reduceCtorEq, false_iff, not_not]
    exact (decideSudokuRect_eq_true_iff hR).mp hdec

/-- Whenever `(completeSudokuRect ⟨k, R⟩).2 = some M` on an `m × k²` Sudoku rectangle `R`, `M` is
a valid `k² × k²` Sudoku matrix extending `R`. -/
theorem completeSudokuRect_some_spec {k m : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsSudokuRectangle m R)
    {M : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2))}
    (hM : (completeSudokuRect ⟨k, R⟩).2 = some M) :
    M.IsSudokuMatrixFinSq ∧ PartialExtends (fun i j ↦ R i j) (fun i j ↦ M i j) := by
  change (⟨k, if decideGrid k (rectToBools k R) then
      some (boolsToMatrix k (completeRawGrid k (rectToBools k R))) else none⟩ :
      Σ k : ℕ, Option (Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2)))).2 = some M at hM
  dsimp only at hM
  cases hdec : decideGrid k (rectToBools k R)
  · simp [hdec] at hM
  · simp only [hdec, ↓reduceIte, Option.some.injEq] at hM
    obtain ⟨M₀, hM₀, hExt₀, hbm⟩ := completeRawGrid_spec hR (isGridOfRect_rectToBools k R) hdec
    rw [hbm] at hM; subst hM; exact ⟨hM₀, hExt₀⟩

end Correctness

/-! ### Concrete negative and positive witnesses -/

section Witnesses

/-- Negative `9 × 9` witness: `decideSudokuRect` rejects Figure 1 (`5 × 9`). -/
theorem decideSudokuRect_figureOneSudokuRect :
    decideSudokuRect ⟨3, figureOneSudokuRect⟩ = false := by
  rw [Bool.eq_false_iff, ne_eq,
    decideSudokuRect_eq_true_iff isSudokuRectangle_figureOneSudokuRect]
  exact not_isSudokuCompletable_figureOneSudokuRect

/-- Negative `9 × 9` witness: `completeSudokuRect` returns `none` on Figure 1 (`5 × 9`). -/
theorem completeSudokuRect_figureOneSudokuRect :
    (completeSudokuRect ⟨3, figureOneSudokuRect⟩).2 = none :=
  (completeSudokuRect_eq_none_iff isSudokuRectangle_figureOneSudokuRect).mpr
    not_isSudokuCompletable_figureOneSudokuRect

/-- A non-empty `2 × 4` Sudoku rectangle of order `4 = 2²`, obtained by restricting the
top-left-normalized cyclic `4 × 4` Sudoku matrix to its first two rows. -/
def witnessSudokuRect4 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) (Option (Fin (2 ^ 2))) :=
  restrictPartialSudoku 2 4
    (Matrix.reindex (Matrix.sudokuBlockEquiv 2) (Matrix.sudokuBlockEquiv 2)
      (Matrix.cyclicSudokuMatrix 2))

/-- `witnessSudokuRect4` is a valid `2 × 4` Sudoku rectangle. -/
theorem isSudokuRectangle_witnessSudokuRect4 :
    IsSudokuRectangle 2 witnessSudokuRect4 :=
  isSudokuRectangle_iff.mpr ⟨by decide,
    isPartialSudokuRectangle_restrict_of_isSudokuMatrixFinSq (by decide) (by decide)
      (Matrix.isTopLeftNormalizedSudokuFinSq_reindex_cyclicSudokuMatrix 2).isSudokuMatrixFinSq⟩

/-- `witnessSudokuRect4` is non-empty (its `(0, 0)` cell holds `some 0`). -/
theorem witnessSudokuRect4_zero_zero : witnessSudokuRect4 0 0 = some 0 := by decide

/-- Positive `4 × 4` witness: `decideSudokuRect` accepts `witnessSudokuRect4`. -/
theorem decideSudokuRect_witnessSudokuRect4 :
    decideSudokuRect ⟨2, witnessSudokuRect4⟩ = true :=
  (decideSudokuRect_eq_true_iff isSudokuRectangle_witnessSudokuRect4).mpr
    ⟨_, (Matrix.isTopLeftNormalizedSudokuFinSq_reindex_cyclicSudokuMatrix 2).isSudokuMatrixFinSq,
      partialExtends_restrictPartialSudoku 2 4 _⟩

/-- Positive `4 × 4` witness: `completeSudokuRect` computes a valid `4 × 4` Sudoku completion
extending `witnessSudokuRect4`. -/
theorem exists_completeSudokuRect_witnessSudokuRect4 :
    ∃ M : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) (Fin (2 ^ 2)),
      (completeSudokuRect ⟨2, witnessSudokuRect4⟩).2 = some M ∧
        M.IsSudokuMatrixFinSq ∧
          PartialExtends (fun i j ↦ witnessSudokuRect4 i j) (fun i j ↦ M i j) := by
  have hcomp : IsSudokuCompletable witnessSudokuRect4 :=
    ⟨_, (Matrix.isTopLeftNormalizedSudokuFinSq_reindex_cyclicSudokuMatrix 2).isSudokuMatrixFinSq,
      partialExtends_restrictPartialSudoku 2 4 _⟩
  cases hres : (completeSudokuRect ⟨2, witnessSudokuRect4⟩).2 with
  | none =>
    exact absurd ((completeSudokuRect_eq_none_iff isSudokuRectangle_witnessSudokuRect4).mp hres)
      (not_not.mpr hcomp)
  | some M =>
    exact ⟨M, rfl, completeSudokuRect_some_spec isSudokuRectangle_witnessSudokuRect4 hres⟩

end Witnesses

end Papers.arxiv_1704_08136
