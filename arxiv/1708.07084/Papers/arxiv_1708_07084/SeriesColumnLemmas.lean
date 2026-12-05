module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bao Shou, "Symbol Invariant of Partition
   and the Construction", arXiv:1708.07084, https://arxiv.org/abs/1708.07084. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   the package README.md.
-/

public import Papers.arxiv_1708_07084.RowConstruction

/-!
# Type-Specific Column-Addition Lemmas in Types $B_n$, $C_n$, and $D_n$

This module specializes the general column-addition lemmas of `RowConstruction.lean` to the three
classical series $B_n$, $C_n$, and $D_n$ (Lemmas 3.7, 3.9, 3.11, 3.13, 3.15, and 3.17 of
`arXiv:1708.07084v2`).

## Main declarations

- **Prefix preservation and row-length lower bounds**:
  `Papers.arxiv_1708_07084.symbolOfSeries_length_ge_of_const_prefix`.
- **Type-specific column-addition lemmas**:
  `Papers.arxiv_1708_07084.lemma_Lbe`, `Papers.arxiv_1708_07084.lemma_Lbo`,
  `Papers.arxiv_1708_07084.lemma_Lce`, `Papers.arxiv_1708_07084.lemma_Lco`,
  `Papers.arxiv_1708_07084.lemma_Lde`, `Papers.arxiv_1708_07084.lemma_Ldo`.

## Source correspondence

- `main.tex` (Bao Shou, *Symbol Invariant of Partition and the
  Construction*, `arXiv:1708.07084v2`, CC0 1.0):
  - Section 3.2 (lines 1057–1130, Lemmas 3.7 and 3.9).
  - Section 3.3 (lines 1202–1267, Lemmas 3.11 and 3.13).
  - Section 3.4 (lines 1295–1361, Lemmas 3.15 and 3.17).

## Formalization notes

See `README.md` (`## Formalization Notes`) for verified counterexamples and repairs of Eq. (3.33),
Eq. (3.58), the missing parity hypotheses on the longest part in Lemmas 3.7–3.17, and the `a > b`
bound in Lemmas 3.11 and 3.15.
-/

@[expose] public section

namespace Papers.arxiv_1708_07084

open Nat.Partition

private lemma sortedGE_snoc_zero {xs : List ℕ} (h : xs.SortedGE) : (xs ++ [0]).SortedGE := by
  rw [List.sortedGE_iff_pairwise, List.pairwise_append]
  refine ⟨h.pairwise, List.pairwise_singleton _ _, fun a _ b hb ↦ ?_⟩
  rw [List.mem_singleton.mp hb]
  exact Nat.zero_le a

private lemma sortedGE_paddedParts (g : ClassicalSeries) {xs : List ℕ} (h : xs.SortedGE) :
    (paddedParts g xs).SortedGE := by
  cases g with
  | B => simpa using h
  | C =>
    rw [paddedParts_C]
    split_ifs
    · exact h
    · exact sortedGE_snoc_zero h
  | D => simpa using sortedGE_snoc_zero h

private lemma addOnesColList_append_of_le {s : ℕ} {xs ys : List ℕ} (hs : s ≤ xs.length) :
    addOnesColList s (xs ++ ys) = addOnesColList s xs ++ ys := by
  induction s generalizing xs with
  | zero => rfl
  | succ s ih =>
    cases xs with
    | nil => simp at hs
    | cons x xs =>
      simp only [List.cons_append, addOnesColList_succ_cons]
      exact congrArg ((x + 1) :: ·) (ih (by simpa using hs))

private lemma paddedParts_addOnesColList (g : ClassicalSeries) {s : ℕ} {xs : List ℕ}
    (hs : s ≤ xs.length) :
    paddedParts g (addOnesColList s xs) = addOnesColList s (paddedParts g xs) := by
  have hlen : (addOnesColList s xs).length = xs.length := addOnesColList_length_of_le hs
  cases g with
  | B => rfl
  | C =>
    simp only [paddedParts_C, hlen]
    split_ifs
    · rfl
    · exact (addOnesColList_append_of_le hs).symm
  | D => exact (addOnesColList_append_of_le hs).symm

private lemma paddedParts_pref (g : ClassicalSeries) {l : List ℕ} {a : ℕ} (ha : 1 ≤ a)
    (hpref : ∀ i < a, i < l.length ∧ l.getD i 0 = l.headD 0) :
    (paddedParts g l).headD 0 = l.headD 0 ∧
      ∀ i < a, i < (paddedParts g l).length ∧
        (paddedParts g l).getD i 0 = (paddedParts g l).headD 0 := by
  have hl0 : 0 < l.length := (hpref 0 ha).1
  have hhead : (paddedParts g l).headD 0 = l.headD 0 := by
    cases g with
    | B => rfl
    | C =>
      rw [paddedParts_C]
      split_ifs
      · rfl
      · cases l with
        | nil => simp at hl0
        | cons x xs => rfl
    | D =>
      cases l with
      | nil => simp at hl0
      | cons x xs => rfl
  refine ⟨hhead, fun i hi ↦ ?_⟩
  have hpi := hpref i hi
  rw [hhead]
  cases g with
  | B => exact hpi
  | C =>
    rw [paddedParts_C]
    split_ifs
    · exact hpi
    · refine ⟨by simp; omega, ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hpi.1,
        ← List.getD_eq_getElem l 0 hpi.1]
      exact hpi.2
  | D =>
    rw [paddedParts_D]
    refine ⟨by simp; omega, ?_⟩
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hpi.1,
      ← List.getD_eq_getElem l 0 hpi.1]
    exact hpi.2

private lemma addOnesColList_const_prefix_data {xs : List ℕ} {s a : ℕ}
    (hs1 : 1 ≤ s) (hsa : s ≤ a)
    (hpref : ∀ i < a, i < xs.length ∧ xs.getD i 0 = xs.headD 0) :
    (addOnesColList s xs).length = xs.length ∧
      (addOnesColList s xs).headD 0 = xs.headD 0 + 1 ∧
      ∀ i < s, i < (addOnesColList s xs).length ∧
        (addOnesColList s xs).getD i 0 = (addOnesColList s xs).headD 0 := by
  have hxs := eq_replicate_append_drop_of_const_prefix hpref hsa
  have hadd : addOnesColList s xs = List.replicate s (xs.headD 0 + 1) ++ xs.drop s := by
    conv_lhs => rw [hxs]
    exact addOnesColList_replicate_append s (xs.headD 0) (xs.drop s)
  have hsl : s ≤ xs.length := by
    have := (hpref (s - 1) (by omega)).1
    omega
  have hlen : (addOnesColList s xs).length = xs.length := addOnesColList_length_of_le hsl
  have hhead : (addOnesColList s xs).headD 0 = xs.headD 0 + 1 := by
    rw [hadd]
    rcases s with _ | s
    · omega
    · rw [List.replicate_succ, List.cons_append]; rfl
  refine ⟨hlen, hhead, fun i hi ↦ ⟨by omega, ?_⟩⟩
  rw [hhead, hadd, List.getD_eq_getElem _ _ (by simp; omega),
    List.getElem_append_left (by simp only [List.length_replicate]; exact hi),
    List.getElem_replicate]

/-- Lower bound on both row lengths of `symbolOfSeries g l` when `l` starts with `a ≥ 2 * b`
equal entries and `1 ≤ a`. -/
theorem symbolOfSeries_length_ge_of_const_prefix (g : ClassicalSeries) {l : List ℕ} {b a : ℕ}
    (ha : 1 ≤ a) (hba : 2 * b ≤ a)
    (hpref : ∀ i < a, i < l.length ∧ l.getD i 0 = l.headD 0) :
    b ≤ (symbolOfSeries g l).top.length ∧ b ≤ (symbolOfSeries g l).bot.length := by
  obtain ⟨_, hxs_pref⟩ := paddedParts_pref g ha hpref
  exact rawSymbol_length_ge_of_const_prefix hba hxs_pref

private lemma evenPair_template (g : ClassicalSeries) {l : List ℕ} (hsort : l.SortedGE)
    (b c a : ℕ) (hba : 2 * b ≤ a) (hcb : c < b)
    (hpref : ∀ i < a, i < l.length ∧ l.getD i 0 = l.headD 0)
    (hmod : ((paddedParts g l).length + (paddedParts g l).headD 0) % 2 = 0)
    (ht : ((rawSymbol (paddedParts g l)).bot.length : ℤ) -
      (rawSymbol (paddedParts g l)).top.length = seriesOffset g) :
    let xs := paddedParts g l
    let s := rawSymbol xs
    (1 ≤ s.top.length ∧ 1 ≤ s.bot.length ∧ b ≤ s.top.length ∧ b ≤ s.bot.length) ∧
      (∀ (i : ℕ) (hi : i < b), s.top[s.top.length - 1 - i]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix g (by omega) hba hpref).1
          rw [symbolOfSeries_def] at h; dsimp only [s, xs]; omega) =
        s.top[s.top.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix g (by omega) hba hpref).1
          rw [symbolOfSeries_def] at h; dsimp only [s, xs]; omega)) ∧
      (∀ (i : ℕ) (hi : i < b), s.bot[s.bot.length - 1 - i]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix g (by omega) hba hpref).2
          rw [symbolOfSeries_def] at h; dsimp only [s, xs]; omega) =
        s.bot[s.bot.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix g (by omega) hba hpref).2
          rw [symbolOfSeries_def] at h; dsimp only [s, xs]; omega)) ∧
      ((s.bot[s.bot.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix g (by omega) hba hpref).2
          rw [symbolOfSeries_def] at h; dsimp only [s, xs]; omega) : ℤ) =
        s.top[s.top.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix g (by omega) hba hpref).1
          rw [symbolOfSeries_def] at h; dsimp only [s, xs]; omega) - seriesOffset g) ∧
      symbolOfSeries g (addOnesColList (2 * b) l) = ⟨s.top, incTailList b s.bot⟩ ∧
      symbolOfSeries g (addOnesColList (2 * c) (addOnesColList (2 * b) l)) =
        ⟨incTailList c s.top, incTailList b s.bot⟩ := by
  have ha2 : 2 ≤ a := by omega
  have ha1 : 1 ≤ a := by omega
  have hxs_sort : (paddedParts g l).SortedGE := sortedGE_paddedParts g hsort
  obtain ⟨_, hxs_pref⟩ := paddedParts_pref g ha1 hpref
  have hl_pref := lemma_Lsysy hxs_sort b a hba ha2 hxs_pref
  have hsl_b : 2 * b ≤ l.length := by
    have := (hpref (2 * b - 1) (by omega)).1
    omega
  have hl_sy1 := lemma_Lsy hxs_sort b (fun i hi ↦ hxs_pref i (by omega))
  have hl_sy1_eq := hl_sy1.2
  rw [ite_eq_right (by omega)] at hl_sy1_eq
  have hadd1_pref := addOnesColList_const_prefix_data (xs := paddedParts g l)
    (s := 2 * b) (a := a) (by omega) hba hxs_pref
  have hl_sy2 := lemma_Lsy (addOnesColList_sortedGE hxs_sort (by
    have := (hxs_pref (2 * b - 1) (by omega)).1; omega)) c
    (fun i hi ↦ hadd1_pref.2.2 i (by omega))
  have hl_sy2_eq := hl_sy2.2
  rw [ite_eq_left (by omega)] at hl_sy2_eq
  have hbot_eq : rawSymbol (addOnesColList (2 * b) (paddedParts g l)) =
      ⟨(rawSymbol (paddedParts g l)).top, incTailList b (rawSymbol (paddedParts g l)).bot⟩ := by
    rw [hl_sy1_eq, rightAdd_unitBotBlock_eq hl_sy1.1.2]
  have htop_eq :
      rawSymbol (addOnesColList (2 * c) (addOnesColList (2 * b) (paddedParts g l))) =
        ⟨incTailList c (rawSymbol (paddedParts g l)).top,
          incTailList b (rawSymbol (paddedParts g l)).bot⟩ := by
    rw [hl_sy2_eq, hbot_eq, rightAdd_unitTopBlock_eq]
    simpa [hbot_eq] using hl_sy2.1.1
  have hlen1 : (addOnesColList (2 * b) l).length = l.length := addOnesColList_length_of_le hsl_b
  have hsl_c : 2 * c ≤ (addOnesColList (2 * b) l).length := by rw [hlen1]; omega
  dsimp only
  refine ⟨⟨hl_pref.1.1, hl_pref.1.2, hl_sy1.1.1, hl_sy1.1.2⟩,
    fun i hi ↦ hl_pref.2.1 i hi, fun i hi ↦ hl_pref.2.2.1 i hi, ?_, ?_, ?_⟩
  · have hlast := hl_pref.2.2.2
    rw [ite_eq_right (by omega), ht] at hlast
    exact hlast
  · rw [symbolOfSeries_def, paddedParts_addOnesColList g hsl_b, hbot_eq]
  · rw [symbolOfSeries_def, paddedParts_addOnesColList g hsl_c,
      paddedParts_addOnesColList g hsl_b, htop_eq]

private lemma oddPair_template (g : ClassicalSeries) {l : List ℕ} (hsort : l.SortedGE)
    (b c a : ℕ) (hba : 2 * b + 1 < a) (hcb : c < b)
    (hpref : ∀ i < a, i < l.length ∧ l.getD i 0 = l.headD 0)
    (hmod : ((paddedParts g l).length + (paddedParts g l).headD 0) % 2 = 0)
    (ht : ((rawSymbol (paddedParts g l)).bot.length : ℤ) -
      (rawSymbol (paddedParts g l)).top.length = seriesOffset g) :
    let xs := paddedParts g l
    let s := rawSymbol xs
    (1 ≤ s.top.length ∧ 1 ≤ s.bot.length ∧ b + 1 ≤ s.top.length ∧ b + 1 ≤ s.bot.length) ∧
      (∀ (i : ℕ) (hi : i < b + 1), s.top[s.top.length - 1 - i]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix g (by omega)
            (show 2 * (b + 1) ≤ a by omega) hpref).1
          rw [symbolOfSeries_def] at h; dsimp only [s, xs]; omega) =
        s.top[s.top.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix g (by omega)
            (show 2 * (b + 1) ≤ a by omega) hpref).1
          rw [symbolOfSeries_def] at h; dsimp only [s, xs]; omega)) ∧
      (∀ (i : ℕ) (hi : i < b + 1), s.bot[s.bot.length - 1 - i]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix g (by omega)
            (show 2 * (b + 1) ≤ a by omega) hpref).2
          rw [symbolOfSeries_def] at h; dsimp only [s, xs]; omega) =
        s.bot[s.bot.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix g (by omega)
            (show 2 * (b + 1) ≤ a by omega) hpref).2
          rw [symbolOfSeries_def] at h; dsimp only [s, xs]; omega)) ∧
      ((s.bot[s.bot.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix g (by omega)
            (show 2 * (b + 1) ≤ a by omega) hpref).2
          rw [symbolOfSeries_def] at h; dsimp only [s, xs]; omega) : ℤ) =
        s.top[s.top.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix g (by omega)
            (show 2 * (b + 1) ≤ a by omega) hpref).1
          rw [symbolOfSeries_def] at h; dsimp only [s, xs]; omega) - seriesOffset g) ∧
      symbolOfSeries g (addOnesColList (2 * b + 1) l) =
        ⟨incTailList b s.top.dropLast, s.bot ++ [s.bot[s.bot.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix g (by omega)
            (show 2 * (b + 1) ≤ a by omega) hpref).2
          rw [symbolOfSeries_def] at h; dsimp only [s, xs]; omega)]⟩ ∧
      symbolOfSeries g (addOnesColList (2 * c + 1) (addOnesColList (2 * b + 1) l)) =
        ⟨incTailList (b + 1) s.top, incTailList c s.bot⟩ := by
  have ha2 : 2 ≤ a := by omega
  have ha1 : 1 ≤ a := by omega
  have hxs_sort : (paddedParts g l).SortedGE := sortedGE_paddedParts g hsort
  obtain ⟨_, hxs_pref⟩ := paddedParts_pref g ha1 hpref
  have hl_pref := lemma_Lsysy hxs_sort (b + 1) a (by omega) ha2 hxs_pref
  have hl_o := lemma_Lo hxs_sort b a hba hxs_pref
  have hl_o_eq := hl_o.2
  rw [ite_eq_right (by omega)] at hl_o_eq
  have hl_pair := rawSymbol_addOnes_oddPair hxs_sort hmod hcb.le
    (fun i hi ↦ hxs_pref i (by omega))
  have hbot_eq :
      rawSymbol (addOnesColList (2 * c + 1) (addOnesColList (2 * b + 1) (paddedParts g l))) =
        ⟨incTailList (b + 1) (rawSymbol (paddedParts g l)).top,
          incTailList c (rawSymbol (paddedParts g l)).bot⟩ := by
    rw [hl_pair.2, rightAdd_unitTopBlock_eq hl_pair.1.1]
    have hsub := rightAdd_unitBotBlock_eq
      (s := ⟨incTailList (b + 1) (rawSymbol (paddedParts g l)).top,
        (rawSymbol (paddedParts g l)).bot⟩) hl_pair.1.2
    simpa [incTailList_length] using hsub
  have hsl_b : 2 * b + 1 ≤ l.length := by
    have := (hpref (2 * b) (by omega)).1
    omega
  have hlen1 : (addOnesColList (2 * b + 1) l).length = l.length := addOnesColList_length_of_le hsl_b
  have hsl_c : 2 * c + 1 ≤ (addOnesColList (2 * b + 1) l).length := by rw [hlen1]; omega
  dsimp only
  refine ⟨⟨hl_pref.1.1, hl_pref.1.2, hl_o.1.2.2.1, hl_o.1.2.2.2⟩,
    fun i hi ↦ hl_pref.2.1 i hi, fun i hi ↦ hl_pref.2.2.1 i hi, ?_, ?_, ?_⟩
  · have hlast := hl_pref.2.2.2
    rw [ite_eq_right (by omega), ht] at hlast
    exact hlast
  · rw [symbolOfSeries_def, paddedParts_addOnesColList g hsl_b, hl_o_eq]
  · rw [symbolOfSeries_def, paddedParts_addOnesColList g hsl_c,
      paddedParts_addOnesColList g hsl_b, hbot_eq]

/-- **Type-$B_n$ even-column construction lemma**:
when the first `a ≥ 2 * b` parts of an orthogonal partition `ν` of `2 * n + 1` are equal and odd,
with `c < b`, the last `b` entries of `symbolB ν` are constant with `β_last = α_last + 1`,
adding `1^{2b}` increments the last `b` entries of `bot`, and further adding `1^{2c}` increments
the last `c` entries of `top` while preserving those bottom increments. -/
theorem lemma_Lbe {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsEvenPartEvenMult)
    (hodd : Odd ((ν.parts.sort (· ≥ ·)).headD 0)) (b c a : ℕ) (hba : 2 * b ≤ a) (hcb : c < b)
    (hpref : ∀ i < a, i < (ν.parts.sort (· ≥ ·)).length ∧
      (ν.parts.sort (· ≥ ·)).getD i 0 = (ν.parts.sort (· ≥ ·)).headD 0) :
    let s := symbolB ν
    (1 ≤ s.top.length ∧ 1 ≤ s.bot.length ∧ b ≤ s.top.length ∧ b ≤ s.bot.length) ∧
      (∀ (i : ℕ) (hi : i < b), s.top[s.top.length - 1 - i]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .B (by omega) hba hpref).1
          rw [← symbolB_def] at h; dsimp only [s]; omega) =
        s.top[s.top.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .B (by omega) hba hpref).1
          rw [← symbolB_def] at h; dsimp only [s]; omega)) ∧
      (∀ (i : ℕ) (hi : i < b), s.bot[s.bot.length - 1 - i]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .B (by omega) hba hpref).2
          rw [← symbolB_def] at h; dsimp only [s]; omega) =
        s.bot[s.bot.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .B (by omega) hba hpref).2
          rw [← symbolB_def] at h; dsimp only [s]; omega)) ∧
      ((s.bot[s.bot.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .B (by omega) hba hpref).2
          rw [← symbolB_def] at h; dsimp only [s]; omega) : ℤ) =
        s.top[s.top.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .B (by omega) hba hpref).1
          rw [← symbolB_def] at h; dsimp only [s]; omega) + 1) ∧
      rawSymbol (addOnesColList (2 * b) (ν.parts.sort (· ≥ ·))) = ⟨s.top, incTailList b s.bot⟩ ∧
      rawSymbol (addOnesColList (2 * c) (addOnesColList (2 * b) (ν.parts.sort (· ≥ ·)))) =
        ⟨incTailList c s.top, incTailList b s.bot⟩ := by
  have hlen_odd := odd_length_of_isEvenPartEvenMult hν
  obtain ⟨hbt, hbb⟩ := symbolB_length hν
  obtain ⟨k₁, hk₁⟩ := hlen_odd
  have hmod : ((paddedParts .B (ν.parts.sort (· ≥ ·))).length +
      (paddedParts .B (ν.parts.sort (· ≥ ·))).headD 0) % 2 = 0 := by
    obtain ⟨k₂, hk₂⟩ := hodd
    simp only [paddedParts_B]
    omega
  have ht : ((rawSymbol (paddedParts .B (ν.parts.sort (· ≥ ·)))).bot.length : ℤ) -
      (rawSymbol (paddedParts .B (ν.parts.sort (· ≥ ·)))).top.length = seriesOffset .B := by
    change ((symbolB ν).bot.length : ℤ) - (symbolB ν).top.length = -1
    rw [hbt, hbb, hk₁]
    omega
  have h := evenPair_template .B (Multiset.pairwise_sort ν.parts (· ≥ ·)).sortedGE
    b c a hba hcb hpref hmod ht
  simpa only [symbolB_def, symbolOfSeries_def, paddedParts_B, seriesOffset_B, sub_neg_eq_add]
    using h

/-- **Type-$B_n$ odd-column construction lemma**:
when the first `a > 2 * b + 1` parts of an orthogonal partition `ν` of `2 * n + 1` are equal and
odd, with `c < b`, the last `b + 1` entries of `symbolB ν` satisfy `β_last = α_last + 1`,
adding `1^{2b+1}` drops `top`'s last entry, increments the remaining last `b` entries of `top`,
and duplicates the last entry of `bot`, and adding `1^{2b+1} + 1^{2c+1}` increments the last
`b + 1` entries of `top` and the last `c` entries of `bot`. -/
theorem lemma_Lbo {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsEvenPartEvenMult)
    (hodd : Odd ((ν.parts.sort (· ≥ ·)).headD 0)) (b c a : ℕ) (hba : 2 * b + 1 < a) (hcb : c < b)
    (hpref : ∀ i < a, i < (ν.parts.sort (· ≥ ·)).length ∧
      (ν.parts.sort (· ≥ ·)).getD i 0 = (ν.parts.sort (· ≥ ·)).headD 0) :
    let s := symbolB ν
    (1 ≤ s.top.length ∧ 1 ≤ s.bot.length ∧ b + 1 ≤ s.top.length ∧ b + 1 ≤ s.bot.length) ∧
      (∀ (i : ℕ) (hi : i < b + 1), s.top[s.top.length - 1 - i]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .B (by omega)
            (show 2 * (b + 1) ≤ a by omega) hpref).1
          rw [← symbolB_def] at h; dsimp only [s]; omega) =
        s.top[s.top.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .B (by omega)
            (show 2 * (b + 1) ≤ a by omega) hpref).1
          rw [← symbolB_def] at h; dsimp only [s]; omega)) ∧
      (∀ (i : ℕ) (hi : i < b + 1), s.bot[s.bot.length - 1 - i]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .B (by omega)
            (show 2 * (b + 1) ≤ a by omega) hpref).2
          rw [← symbolB_def] at h; dsimp only [s]; omega) =
        s.bot[s.bot.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .B (by omega)
            (show 2 * (b + 1) ≤ a by omega) hpref).2
          rw [← symbolB_def] at h; dsimp only [s]; omega)) ∧
      ((s.bot[s.bot.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .B (by omega)
            (show 2 * (b + 1) ≤ a by omega) hpref).2
          rw [← symbolB_def] at h; dsimp only [s]; omega) : ℤ) =
        s.top[s.top.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .B (by omega)
            (show 2 * (b + 1) ≤ a by omega) hpref).1
          rw [← symbolB_def] at h; dsimp only [s]; omega) + 1) ∧
      rawSymbol (addOnesColList (2 * b + 1) (ν.parts.sort (· ≥ ·))) =
        ⟨incTailList b s.top.dropLast, s.bot ++ [s.bot[s.bot.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .B (by omega)
            (show 2 * (b + 1) ≤ a by omega) hpref).2
          rw [← symbolB_def] at h; dsimp only [s]; omega)]⟩ ∧
      rawSymbol (addOnesColList (2 * c + 1) (addOnesColList (2 * b + 1) (ν.parts.sort (· ≥ ·)))) =
        ⟨incTailList (b + 1) s.top, incTailList c s.bot⟩ := by
  have hlen_odd := odd_length_of_isEvenPartEvenMult hν
  obtain ⟨hbt, hbb⟩ := symbolB_length hν
  obtain ⟨k₁, hk₁⟩ := hlen_odd
  have hmod : ((paddedParts .B (ν.parts.sort (· ≥ ·))).length +
      (paddedParts .B (ν.parts.sort (· ≥ ·))).headD 0) % 2 = 0 := by
    obtain ⟨k₂, hk₂⟩ := hodd
    simp only [paddedParts_B]
    omega
  have ht : ((rawSymbol (paddedParts .B (ν.parts.sort (· ≥ ·)))).bot.length : ℤ) -
      (rawSymbol (paddedParts .B (ν.parts.sort (· ≥ ·)))).top.length = seriesOffset .B := by
    change ((symbolB ν).bot.length : ℤ) - (symbolB ν).top.length = -1
    rw [hbt, hbb, hk₁]
    omega
  have h := oddPair_template .B (Multiset.pairwise_sort ν.parts (· ≥ ·)).sortedGE
    b c a hba hcb hpref hmod ht
  simpa only [symbolB_def, symbolOfSeries_def, paddedParts_B, seriesOffset_B, sub_neg_eq_add]
    using h

/-- **Type-$C_n$ even-column construction lemma**:
when the first `a ≥ 2 * b` parts of a symplectic partition `μ` of `2 * n` are equal and even,
with `c < b`, the last `b` entries of both rows of `symbolC μ` equal `α_m`, adding `1^{2b}`
increments the last `b` entries of `bot`, and adding `1^{2b} + 1^{2c}` further increments the
last `c` entries of `top`. -/
theorem lemma_Lce {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsOddPartEvenMult)
    (heven : Even ((μ.parts.sort (· ≥ ·)).headD 0)) (b c a : ℕ) (hba : 2 * b ≤ a) (hcb : c < b)
    (hpref : ∀ i < a, i < (μ.parts.sort (· ≥ ·)).length ∧
      (μ.parts.sort (· ≥ ·)).getD i 0 = (μ.parts.sort (· ≥ ·)).headD 0) :
    let s := symbolC μ
    (1 ≤ s.top.length ∧ 1 ≤ s.bot.length ∧ b ≤ s.top.length ∧ b ≤ s.bot.length) ∧
      (∀ (i : ℕ) (hi : i < b), s.top[s.top.length - 1 - i]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .C (by omega) hba hpref).1
          rw [← symbolC_def] at h; dsimp only [s]; omega) =
        s.top[s.top.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .C (by omega) hba hpref).1
          rw [← symbolC_def] at h; dsimp only [s]; omega)) ∧
      (∀ (i : ℕ) (hi : i < b), s.bot[s.bot.length - 1 - i]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .C (by omega) hba hpref).2
          rw [← symbolC_def] at h; dsimp only [s]; omega) =
        s.bot[s.bot.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .C (by omega) hba hpref).2
          rw [← symbolC_def] at h; dsimp only [s]; omega)) ∧
      ((s.bot[s.bot.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .C (by omega) hba hpref).2
          rw [← symbolC_def] at h; dsimp only [s]; omega) : ℤ) =
        s.top[s.top.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .C (by omega) hba hpref).1
          rw [← symbolC_def] at h; dsimp only [s]; omega)) ∧
      symbolOfSeries .C (addOnesColList (2 * b) (μ.parts.sort (· ≥ ·))) =
        ⟨s.top, incTailList b s.bot⟩ ∧
      symbolOfSeries .C
          (addOnesColList (2 * c) (addOnesColList (2 * b) (μ.parts.sort (· ≥ ·)))) =
        ⟨incTailList c s.top, incTailList b s.bot⟩ := by
  have hlen_even := paddedParts_C_length_even (μ.parts.sort (· ≥ ·))
  obtain ⟨hct, hcb'⟩ := symbolC_length hμ
  obtain ⟨hhead, _⟩ := paddedParts_pref .C (by omega : 1 ≤ a) hpref
  have hmod : ((paddedParts .C (μ.parts.sort (· ≥ ·))).length +
      (paddedParts .C (μ.parts.sort (· ≥ ·))).headD 0) % 2 = 0 := by
    obtain ⟨k₁, hk₁⟩ := hlen_even
    obtain ⟨k₂, hk₂⟩ := heven
    rw [hhead]
    omega
  have ht : ((rawSymbol (paddedParts .C (μ.parts.sort (· ≥ ·)))).bot.length : ℤ) -
      (rawSymbol (paddedParts .C (μ.parts.sort (· ≥ ·)))).top.length = seriesOffset .C := by
    change ((symbolC μ).bot.length : ℤ) - (symbolC μ).top.length = 0
    rw [hct, hcb']
    omega
  have h := evenPair_template .C (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE
    b c a hba hcb hpref hmod ht
  simpa only [symbolC_def, symbolOfSeries_def, seriesOffset_C, sub_zero] using h

/-- **Type-$C_n$ odd-column construction lemma**:
when the first `a > 2 * b + 1` parts of a symplectic partition `μ` of `2 * n` are equal and even,
with `c < b`, the last `b + 1` entries of both rows of `symbolC μ` equal `α_m`, adding
`1^{2b+1}` drops `top`'s last entry, increments the remaining last `b` entries of `top`, and
duplicates `bot`'s last entry, and adding `1^{2b+1} + 1^{2c+1}` increments the last `b + 1`
entries of `top` and the last `c` entries of `bot`. -/
theorem lemma_Lco {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsOddPartEvenMult)
    (heven : Even ((μ.parts.sort (· ≥ ·)).headD 0)) (b c a : ℕ) (hba : 2 * b + 1 < a) (hcb : c < b)
    (hpref : ∀ i < a, i < (μ.parts.sort (· ≥ ·)).length ∧
      (μ.parts.sort (· ≥ ·)).getD i 0 = (μ.parts.sort (· ≥ ·)).headD 0) :
    let s := symbolC μ
    (1 ≤ s.top.length ∧ 1 ≤ s.bot.length ∧ b + 1 ≤ s.top.length ∧ b + 1 ≤ s.bot.length) ∧
      (∀ (i : ℕ) (hi : i < b + 1), s.top[s.top.length - 1 - i]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .C (by omega)
            (show 2 * (b + 1) ≤ a by omega) hpref).1
          rw [← symbolC_def] at h; dsimp only [s]; omega) =
        s.top[s.top.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .C (by omega)
            (show 2 * (b + 1) ≤ a by omega) hpref).1
          rw [← symbolC_def] at h; dsimp only [s]; omega)) ∧
      (∀ (i : ℕ) (hi : i < b + 1), s.bot[s.bot.length - 1 - i]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .C (by omega)
            (show 2 * (b + 1) ≤ a by omega) hpref).2
          rw [← symbolC_def] at h; dsimp only [s]; omega) =
        s.bot[s.bot.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .C (by omega)
            (show 2 * (b + 1) ≤ a by omega) hpref).2
          rw [← symbolC_def] at h; dsimp only [s]; omega)) ∧
      ((s.bot[s.bot.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .C (by omega)
            (show 2 * (b + 1) ≤ a by omega) hpref).2
          rw [← symbolC_def] at h; dsimp only [s]; omega) : ℤ) =
        s.top[s.top.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .C (by omega)
            (show 2 * (b + 1) ≤ a by omega) hpref).1
          rw [← symbolC_def] at h; dsimp only [s]; omega)) ∧
      symbolOfSeries .C (addOnesColList (2 * b + 1) (μ.parts.sort (· ≥ ·))) =
        ⟨incTailList b s.top.dropLast, s.bot ++ [s.bot[s.bot.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .C (by omega)
            (show 2 * (b + 1) ≤ a by omega) hpref).2
          rw [← symbolC_def] at h; dsimp only [s]; omega)]⟩ ∧
      symbolOfSeries .C
          (addOnesColList (2 * c + 1) (addOnesColList (2 * b + 1) (μ.parts.sort (· ≥ ·)))) =
        ⟨incTailList (b + 1) s.top, incTailList c s.bot⟩ := by
  have hlen_even := paddedParts_C_length_even (μ.parts.sort (· ≥ ·))
  obtain ⟨hct, hcb'⟩ := symbolC_length hμ
  obtain ⟨hhead, _⟩ := paddedParts_pref .C (by omega : 1 ≤ a) hpref
  have hmod : ((paddedParts .C (μ.parts.sort (· ≥ ·))).length +
      (paddedParts .C (μ.parts.sort (· ≥ ·))).headD 0) % 2 = 0 := by
    obtain ⟨k₁, hk₁⟩ := hlen_even
    obtain ⟨k₂, hk₂⟩ := heven
    rw [hhead]
    omega
  have ht : ((rawSymbol (paddedParts .C (μ.parts.sort (· ≥ ·)))).bot.length : ℤ) -
      (rawSymbol (paddedParts .C (μ.parts.sort (· ≥ ·)))).top.length = seriesOffset .C := by
    change ((symbolC μ).bot.length : ℤ) - (symbolC μ).top.length = 0
    rw [hct, hcb']
    omega
  have h := oddPair_template .C (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE
    b c a hba hcb hpref hmod ht
  simpa only [symbolC_def, symbolOfSeries_def, seriesOffset_C, sub_zero] using h

/-- **Type-$D_n$ even-column construction lemma**:
when the first `a ≥ 2 * b` parts of an orthogonal partition `μ` of `2 * n` are equal and odd,
with `c < b`, the last `b` entries of `symbolD μ` satisfy `β_last = α_last - 1`, adding
`1^{2b}` increments the last `b` entries of `bot`, and adding `1^{2b} + 1^{2c}` further
increments the last `c` entries of `top`. -/
theorem lemma_Lde {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsEvenPartEvenMult)
    (hodd : Odd ((μ.parts.sort (· ≥ ·)).headD 0)) (b c a : ℕ) (hba : 2 * b ≤ a) (hcb : c < b)
    (hpref : ∀ i < a, i < (μ.parts.sort (· ≥ ·)).length ∧
      (μ.parts.sort (· ≥ ·)).getD i 0 = (μ.parts.sort (· ≥ ·)).headD 0) :
    let s := symbolD μ
    (1 ≤ s.top.length ∧ 1 ≤ s.bot.length ∧ b ≤ s.top.length ∧ b ≤ s.bot.length) ∧
      (∀ (i : ℕ) (hi : i < b), s.top[s.top.length - 1 - i]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .D (by omega) hba hpref).1
          rw [← symbolD_def] at h; dsimp only [s]; omega) =
        s.top[s.top.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .D (by omega) hba hpref).1
          rw [← symbolD_def] at h; dsimp only [s]; omega)) ∧
      (∀ (i : ℕ) (hi : i < b), s.bot[s.bot.length - 1 - i]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .D (by omega) hba hpref).2
          rw [← symbolD_def] at h; dsimp only [s]; omega) =
        s.bot[s.bot.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .D (by omega) hba hpref).2
          rw [← symbolD_def] at h; dsimp only [s]; omega)) ∧
      ((s.bot[s.bot.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .D (by omega) hba hpref).2
          rw [← symbolD_def] at h; dsimp only [s]; omega) : ℤ) =
        s.top[s.top.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .D (by omega) hba hpref).1
          rw [← symbolD_def] at h; dsimp only [s]; omega) - 1) ∧
      symbolOfSeries .D (addOnesColList (2 * b) (μ.parts.sort (· ≥ ·))) =
        ⟨s.top, incTailList b s.bot⟩ ∧
      symbolOfSeries .D
          (addOnesColList (2 * c) (addOnesColList (2 * b) (μ.parts.sort (· ≥ ·)))) =
        ⟨incTailList c s.top, incTailList b s.bot⟩ := by
  have hlen_even := even_length_of_isEvenPartEvenMult hμ
  obtain ⟨hdt, hdb⟩ := symbolD_length hμ
  obtain ⟨hhead, _⟩ := paddedParts_pref .D (by omega : 1 ≤ a) hpref
  have hmod : ((paddedParts .D (μ.parts.sort (· ≥ ·))).length +
      (paddedParts .D (μ.parts.sort (· ≥ ·))).headD 0) % 2 = 0 := by
    obtain ⟨k₁, hk₁⟩ := hlen_even
    obtain ⟨k₂, hk₂⟩ := hodd
    rw [hhead, paddedParts_D, List.length_append, List.length_singleton]
    omega
  have ht : ((rawSymbol (paddedParts .D (μ.parts.sort (· ≥ ·)))).bot.length : ℤ) -
      (rawSymbol (paddedParts .D (μ.parts.sort (· ≥ ·)))).top.length = seriesOffset .D := by
    change ((symbolD μ).bot.length : ℤ) - (symbolD μ).top.length = 1
    rw [hdt, hdb]
    omega
  have h := evenPair_template .D (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE
    b c a hba hcb hpref hmod ht
  simpa only [symbolD_def, symbolOfSeries_def, seriesOffset_D] using h

/-- **Type-$D_n$ odd-column construction lemma**:
when the first `a > 2 * b + 1` parts of an orthogonal partition `μ` of `2 * n` are equal and odd,
with `c < b`, the last `b + 1` entries of `symbolD μ` satisfy `β_last = α_last - 1`, adding
`1^{2b+1}` drops `top`'s last entry, increments the remaining last `b` entries of `top`, and
duplicates `bot`'s last entry, and adding `1^{2b+1} + 1^{2c+1}` increments the last `b + 1`
entries of `top` and the last `c` entries of `bot` (preserving `α_k - 1` on the remaining
`b + 1 - c` entries of `bot`). -/
theorem lemma_Ldo {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsEvenPartEvenMult)
    (hodd : Odd ((μ.parts.sort (· ≥ ·)).headD 0)) (b c a : ℕ) (hba : 2 * b + 1 < a) (hcb : c < b)
    (hpref : ∀ i < a, i < (μ.parts.sort (· ≥ ·)).length ∧
      (μ.parts.sort (· ≥ ·)).getD i 0 = (μ.parts.sort (· ≥ ·)).headD 0) :
    let s := symbolD μ
    (1 ≤ s.top.length ∧ 1 ≤ s.bot.length ∧ b + 1 ≤ s.top.length ∧ b + 1 ≤ s.bot.length) ∧
      (∀ (i : ℕ) (hi : i < b + 1), s.top[s.top.length - 1 - i]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .D (by omega)
            (show 2 * (b + 1) ≤ a by omega) hpref).1
          rw [← symbolD_def] at h; dsimp only [s]; omega) =
        s.top[s.top.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .D (by omega)
            (show 2 * (b + 1) ≤ a by omega) hpref).1
          rw [← symbolD_def] at h; dsimp only [s]; omega)) ∧
      (∀ (i : ℕ) (hi : i < b + 1), s.bot[s.bot.length - 1 - i]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .D (by omega)
            (show 2 * (b + 1) ≤ a by omega) hpref).2
          rw [← symbolD_def] at h; dsimp only [s]; omega) =
        s.bot[s.bot.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .D (by omega)
            (show 2 * (b + 1) ≤ a by omega) hpref).2
          rw [← symbolD_def] at h; dsimp only [s]; omega)) ∧
      ((s.bot[s.bot.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .D (by omega)
            (show 2 * (b + 1) ≤ a by omega) hpref).2
          rw [← symbolD_def] at h; dsimp only [s]; omega) : ℤ) =
        s.top[s.top.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .D (by omega)
            (show 2 * (b + 1) ≤ a by omega) hpref).1
          rw [← symbolD_def] at h; dsimp only [s]; omega) - 1) ∧
      symbolOfSeries .D (addOnesColList (2 * b + 1) (μ.parts.sort (· ≥ ·))) =
        ⟨incTailList b s.top.dropLast, s.bot ++ [s.bot[s.bot.length - 1]'(by
          have h := (symbolOfSeries_length_ge_of_const_prefix .D (by omega)
            (show 2 * (b + 1) ≤ a by omega) hpref).2
          rw [← symbolD_def] at h; dsimp only [s]; omega)]⟩ ∧
      symbolOfSeries .D
          (addOnesColList (2 * c + 1) (addOnesColList (2 * b + 1) (μ.parts.sort (· ≥ ·)))) =
        ⟨incTailList (b + 1) s.top, incTailList c s.bot⟩ := by
  have hlen_even := even_length_of_isEvenPartEvenMult hμ
  obtain ⟨hdt, hdb⟩ := symbolD_length hμ
  obtain ⟨hhead, _⟩ := paddedParts_pref .D (by omega : 1 ≤ a) hpref
  have hmod : ((paddedParts .D (μ.parts.sort (· ≥ ·))).length +
      (paddedParts .D (μ.parts.sort (· ≥ ·))).headD 0) % 2 = 0 := by
    obtain ⟨k₁, hk₁⟩ := hlen_even
    obtain ⟨k₂, hk₂⟩ := hodd
    rw [hhead, paddedParts_D, List.length_append, List.length_singleton]
    omega
  have ht : ((rawSymbol (paddedParts .D (μ.parts.sort (· ≥ ·)))).bot.length : ℤ) -
      (rawSymbol (paddedParts .D (μ.parts.sort (· ≥ ·)))).top.length = seriesOffset .D := by
    change ((symbolD μ).bot.length : ℤ) - (symbolD μ).top.length = 1
    rw [hdt, hdb]
    omega
  have h := oddPair_template .D (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE
    b c a hba hcb hpref hmod ht
  simpa only [symbolD_def, symbolOfSeries_def, seriesOffset_D] using h

end Papers.arxiv_1708_07084
