module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bao Shou, "Symbol Invariant of Partition
   and the Construction", arXiv:1708.07084, https://arxiv.org/abs/1708.07084. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   the package README.md.
-/

public import Papers.arxiv_1708_07084.ClosedFormula

import Mathlib.Tactic.IntervalCases

/-!
# Even-Row Rule, Dual Symbol Inequalities, and Column-Parity Predicates

This module formalizes the first part of Section 4.1 of `arXiv:1708.07084v2` (lines 1444–1529):
the reverse-indexed symbol-equivalence and row-contribution bridge, the column-parity predicates
(`HasOnlyEvenCols`, `HasOnlyOddCols`), the even-row symbol-construction `Rule` in types $C_n$ and
$D_n$, and the four symbol entry inequalities of Proposition 9 together with the non-rigid
$B_8$ sharpness counterexample `[5, 4, 4, 2, 2]`. The maps $X_S$ and $Y_S$ live in
`DualMaps.lean`.

## Main declarations

- **Reverse-index symbol equivalence and row-contribution bridge**:
  `Papers.arxiv_1708_07084.symbolEquiv_iff_reverse_getD`,
  `Papers.arxiv_1708_07084.reverse_getD_add`,
  `Papers.arxiv_1708_07084.rcTopBit`, `Papers.arxiv_1708_07084.rcBotBit`,
  `Papers.arxiv_1708_07084.rowContrib_reverse_getD`,
  `Papers.arxiv_1708_07084.closedSymbol_reverse_getD`,
  `Papers.arxiv_1708_07084.symbolB_reverse_getD`,
  `Papers.arxiv_1708_07084.symbolC_reverse_getD`,
  `Papers.arxiv_1708_07084.symbolD_reverse_getD`.
- **Column-parity predicates and rigid-special characterizations**:
  `Papers.arxiv_1708_07084.HasOnlyEvenCols`, `Papers.arxiv_1708_07084.HasOnlyOddCols`,
  `Papers.arxiv_1708_07084.hasOnlyEvenCols_iff_forall_count_even`,
  `Papers.arxiv_1708_07084.hasOnlyOddCols_iff_conjugate_parts_odd`,
  `Papers.arxiv_1708_07084.isRigidSpecialTypeB_hasOnlyOddCols`,
  `Papers.arxiv_1708_07084.isRigidSpecialTypeC_iff_hasOnlyEvenCols`,
  `Papers.arxiv_1708_07084.isRigidSpecialTypeD_iff_hasOnlyEvenCols`,
  `Papers.arxiv_1708_07084.not_isSpecialTypeC_of_pos_of_hasOnlyOddCols`.
- **Even-row rule and Proposition 9**:
  `Papers.arxiv_1708_07084.evenCol_rowContrib_rule`,
  `Papers.arxiv_1708_07084.prop_Dual_B`, `Papers.arxiv_1708_07084.prop_Dual_C_even`,
  `Papers.arxiv_1708_07084.prop_Dual_C_odd`, `Papers.arxiv_1708_07084.prop_Dual_D`,
  `Papers.arxiv_1708_07084.exampleB8NonRigidPart`,
  `Papers.arxiv_1708_07084.exampleB8NonRigidPart_violates_dual`.

## Source correspondence

- `main.tex` (Bao Shou, *Symbol Invariant of Partition and the
  Construction*, `arXiv:1708.07084v2`, CC0 1.0):
  - Section 4.1 (lines 1444–1448, even-row `Rule`).
  - Section 4.1 (Proposition 9, lines 1455–1528): four symbol inequalities.

## Formalization notes

See `README.md` (`## Formalization Notes`) for verified counterexamples and discussion of
Proposition 9 proof index typos (`main.tex:1475, 1512`) and sharpness of rigidity
(`[5, 4, 4, 2, 2]`).
-/

@[expose] public section

namespace Papers.arxiv_1708_07084

open Nat.Partition

/-! ### 1. Reverse-indexing helpers and `SymbolEquiv` characterization -/

private lemma padLeftList_reverse (k : ℕ) (xs : List ℕ) :
    (padLeftList k xs).reverse = xs.reverse ++ List.replicate (k - xs.length) 0 := by
  rw [padLeftList_def, List.reverse_append, List.reverse_replicate]

private lemma padLeftList_reverse_getD (k : ℕ) (xs : List ℕ) (r : ℕ) :
    (padLeftList k xs).reverse.getD r 0 = xs.reverse.getD r 0 := by
  rw [padLeftList_reverse]
  rcases lt_or_ge r xs.length with hr | hr
  · rw [List.getD_eq_getElem _ _ (by simp; omega),
      List.getD_eq_getElem xs.reverse 0 (by simp; omega),
      List.getElem_append_left (by simp; omega)]
  · rw [List.getD_eq_default xs.reverse 0 (by simp; omega)]
    rcases lt_or_ge r (xs.length + (k - xs.length)) with hrk | hrk
    · rw [List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_append_right (by simp; omega), List.getElem_replicate]
    · rw [List.getD_eq_default _ _ (by simp; omega)]

private lemma rightAddList_reverse_getD (xs ys : List ℕ) (r : ℕ) :
    (rightAddList xs ys).reverse.getD r 0 = xs.reverse.getD r 0 + ys.reverse.getD r 0 := by
  set M := max xs.length ys.length
  set A := padLeftList M xs
  set B := padLeftList M ys
  have hlenA : A.length = M := by simp [A, M]
  have hlenB : B.length = M := by simp [B, M]
  have hlenR : (rightAddList xs ys).length = M := rightAddList_length xs ys
  rcases lt_or_ge r M with hr | hr
  · have hr_rev : r < (rightAddList xs ys).reverse.length := by simp [hlenR, hr]
    have hrA : r < A.reverse.length := by simp [hlenA, hr]
    have hrB : r < B.reverse.length := by simp [hlenB, hr]
    rw [List.getD_eq_getElem _ _ hr_rev, List.getElem_reverse]
    have hidxA : M - 1 - r < A.length := by rw [hlenA]; omega
    have hidxB : M - 1 - r < B.length := by rw [hlenB]; omega
    have hidxR : (rightAddList xs ys).length - 1 - r = M - 1 - r := by rw [hlenR]
    simp only [hidxR]
    have hzip : (rightAddList xs ys)[M - 1 - r]'(by rw [hlenR]; omega) =
        A[M - 1 - r]'hidxA + B[M - 1 - r]'hidxB := by
      simp only [rightAddList_def, A, B, M]
      rw [List.getElem_zipWith]
    rw [hzip]
    have hrevA : A[M - 1 - r]'hidxA = A.reverse.getD r 0 := by
      rw [List.getD_eq_getElem A.reverse 0 hrA, List.getElem_reverse]
      congr 1; rw [hlenA]
    have hrevB : B[M - 1 - r]'hidxB = B.reverse.getD r 0 := by
      rw [List.getD_eq_getElem B.reverse 0 hrB, List.getElem_reverse]
      congr 1; rw [hlenB]
    rw [hrevA, hrevB, padLeftList_reverse_getD M xs r, padLeftList_reverse_getD M ys r]
  · rw [List.getD_eq_default (rightAddList xs ys).reverse 0 (by simp [hlenR, hr]),
      List.getD_eq_default xs.reverse 0 (by simp; omega),
      List.getD_eq_default ys.reverse 0 (by simp; omega)]

private lemma unitTopBlock_top_reverse_getD (topLen botLen L r : ℕ) :
    (unitTopBlock topLen botLen L).top.reverse.getD r 0 = if r < L then 1 else 0 := by
  rw [unitTopBlock_top, padLeftList_reverse_getD, List.reverse_replicate]
  rcases lt_or_ge r L with hr | hr
  · rw [ite_eq_left hr, List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_replicate]
  · rw [ite_eq_right (not_lt.mpr hr), List.getD_eq_default _ _ (by simp [hr])]

private lemma unitTopBlock_bot_reverse_getD (topLen botLen L r : ℕ) :
    (unitTopBlock topLen botLen L).bot.reverse.getD r 0 = 0 := by
  rw [unitTopBlock_bot, List.reverse_replicate]
  rcases lt_or_ge r botLen with hr | hr
  · rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_replicate]
  · rw [List.getD_eq_default _ _ (by simp [hr])]

private lemma unitBotBlock_top_reverse_getD (topLen botLen L r : ℕ) :
    (unitBotBlock topLen botLen L).top.reverse.getD r 0 = 0 := by
  rw [unitBotBlock_top, List.reverse_replicate]
  rcases lt_or_ge r topLen with hr | hr
  · rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_replicate]
  · rw [List.getD_eq_default _ _ (by simp [hr])]

private lemma unitBotBlock_bot_reverse_getD (topLen botLen L r : ℕ) :
    (unitBotBlock topLen botLen L).bot.reverse.getD r 0 = if r < L then 1 else 0 := by
  rw [unitBotBlock_bot, padLeftList_reverse_getD, List.reverse_replicate]
  rcases lt_or_ge r L with hr | hr
  · rw [ite_eq_left hr, List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_replicate]
  · rw [ite_eq_right (not_lt.mpr hr), List.getD_eq_default _ _ (by simp [hr])]

private lemma replicate_zero_reverse_getD (k r : ℕ) :
    (List.replicate k 0).reverse.getD r 0 = 0 := by
  rw [List.reverse_replicate]
  rcases lt_or_ge r k with hr | hr
  · rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_replicate]
  · rw [List.getD_eq_default _ _ (by simp [hr])]

private lemma trimZerosList_reverse_getD (xs : List ℕ) (r : ℕ) :
    (trimZerosList xs).reverse.getD r 0 = xs.reverse.getD r 0 := by
  induction xs generalizing r with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x = 0
    · subst hx
      rw [trimZerosList_cons_zero, ih, List.reverse_cons]
      have hrevlen : xs.reverse.length = xs.length := List.length_reverse
      rcases lt_or_ge r xs.reverse.length with hr | hr
      · rw [List.getD_eq_getElem (xs.reverse ++ [0]) 0 (by simp; omega),
          List.getD_eq_getElem xs.reverse 0 hr, List.getElem_append_left hr]
      · rw [List.getD_eq_default xs.reverse 0 (by simp; omega)]
        rcases eq_or_lt_of_le hr with rfl | hgt
        · rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
          simp
        · rw [List.getD_eq_default _ _ (by simp; omega)]
    · rw [trimZerosList_cons_ne_zero hx]

private lemma trimZerosList_head_ne_zero {xs : List ℕ} (hne : trimZerosList xs ≠ []) :
    (trimZerosList xs).head hne ≠ 0 := by
  induction xs with
  | nil => simp at hne
  | cons x xs ih =>
    by_cases hx : x = 0
    · subst hx
      simp only [trimZerosList_cons_zero] at hne ⊢
      exact ih hne
    · simp [hx]

private lemma trimZerosList_eq_of_reverse_getD {xs ys : List ℕ}
    (h : ∀ r : ℕ, xs.reverse.getD r 0 = ys.reverse.getD r 0) :
    trimZerosList xs = trimZerosList ys := by
  set a := trimZerosList xs
  set b := trimZerosList ys
  have hab : ∀ r : ℕ, a.reverse.getD r 0 = b.reverse.getD r 0 := fun r ↦ by
    rw [trimZerosList_reverse_getD, trimZerosList_reverse_getD, h r]
  have hlen : a.length = b.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hb_ne : b ≠ [] := fun hb0 ↦ by rw [hb0] at hlt; simp at hlt
      have hb_pos : 0 < b.length := List.length_pos_iff.mpr hb_ne
      have hget := hab (b.length - 1)
      rw [List.getD_eq_default a.reverse 0 (by simp; omega),
        List.getD_eq_getElem b.reverse 0 (by simp; omega),
        List.getElem_reverse] at hget
      have hhd : b[b.length - 1 - (b.length - 1)]'(by omega) = b.head hb_ne := by
        simp [List.head_eq_getElem]
      rw [hhd] at hget
      exact trimZerosList_head_ne_zero hb_ne hget.symm
    · have ha_ne : a ≠ [] := fun ha0 ↦ by rw [ha0] at hgt; simp at hgt
      have ha_pos : 0 < a.length := List.length_pos_iff.mpr ha_ne
      have hget := hab (a.length - 1)
      rw [List.getD_eq_default b.reverse 0 (by simp; omega),
        List.getD_eq_getElem a.reverse 0 (by simp; omega),
        List.getElem_reverse] at hget
      have hhd : a[a.length - 1 - (a.length - 1)]'(by omega) = a.head ha_ne := by
        simp [List.head_eq_getElem]
      rw [hhd] at hget
      exact trimZerosList_head_ne_zero ha_ne hget
  apply List.reverse_injective
  refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
  have hi := hab i
  rwa [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at hi

/-- Characterization of `SymbolEquiv` in terms of reverse right-aligned entry access. -/
theorem symbolEquiv_iff_reverse_getD (s₁ s₂ : PartitionSymbol) :
    SymbolEquiv s₁ s₂ ↔
      ∀ r : ℕ, s₁.top.reverse.getD r 0 = s₂.top.reverse.getD r 0 ∧
        s₁.bot.reverse.getD r 0 = s₂.bot.reverse.getD r 0 := by
  rw [symbolEquiv_iff]
  constructor
  · intro ⟨ht, hb⟩ r
    rw [← trimZerosList_reverse_getD s₁.top r, ← trimZerosList_reverse_getD s₂.top r, ht,
      ← trimZerosList_reverse_getD s₁.bot r, ← trimZerosList_reverse_getD s₂.bot r, hb]
    exact ⟨rfl, rfl⟩
  · intro h
    exact ⟨trimZerosList_eq_of_reverse_getD fun r ↦ (h r).1,
      trimZerosList_eq_of_reverse_getD fun r ↦ (h r).2⟩

/-- Reverse-aligned entry addition lemma for `PartitionSymbol`. -/
theorem reverse_getD_add (s₁ s₂ : PartitionSymbol) (r : ℕ) :
    (s₁ + s₂).top.reverse.getD r 0 = s₁.top.reverse.getD r 0 + s₂.top.reverse.getD r 0 ∧
      (s₁ + s₂).bot.reverse.getD r 0 = s₁.bot.reverse.getD r 0 + s₂.bot.reverse.getD r 0 := by
  rw [add_top, add_bot, rightAddList_reverse_getD, rightAddList_reverse_getD]
  exact ⟨rfl, rfl⟩

/-! ### 2. Column-parity predicates, rigid-special characterizations, and even-row `Rule` -/

/-- A partition `μ` has **only even columns** (equivalently, only even rows in the transposed
Young diagram) if `conjRowLen μ j` is even for every `j`. -/
def HasOnlyEvenCols {n : ℕ} (μ : n.Partition) : Prop :=
  ∀ j : ℕ, Even (conjRowLen μ j)

theorem hasOnlyEvenCols_def {n : ℕ} (μ : n.Partition) :
    HasOnlyEvenCols μ ↔ ∀ j : ℕ, Even (conjRowLen μ j) :=
  Iff.rfl

/-- `μ` has only even columns iff every part `k` occurs in `μ` with even multiplicity. -/
theorem hasOnlyEvenCols_iff_forall_count_even {n : ℕ} (μ : n.Partition) :
    HasOnlyEvenCols μ ↔ ∀ k : ℕ, Even (μ.parts.count k) := by
  constructor
  · intro h k
    rcases k with _ | k
    · rw [Nat.Partition.count_parts_zero]
      exact Even.zero
    · have hrec := conjRowLen_eq_count_add_succ μ k
      obtain ⟨a, ha⟩ := h k
      obtain ⟨b, hb⟩ := h (k + 1)
      exact Nat.even_iff.mpr (by omega)
  · intro h j
    rw [conjRowLen_eq_card_filter_lt]
    have hsum : (μ.parts.filter (j < ·)).card =
        ∑ k ∈ μ.parts.toFinset.filter (j < ·), μ.parts.count k := by
      rw [← Multiset.toFinset_sum_count_eq (μ.parts.filter (j < ·))]
      have hto : (μ.parts.filter (j < ·)).toFinset = μ.parts.toFinset.filter (j < ·) := by
        ext x; simp
      rw [hto]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Multiset.count_filter, ite_eq_left (Finset.mem_filter.mp hk).2]
    rw [hsum]
    exact Finset.even_sum _ fun k _ ↦ h k

/-- `μ` has only even columns iff every part of `μ.conjugate` is even. -/
theorem hasOnlyEvenCols_iff_conjugate_parts_even {n : ℕ} (μ : n.Partition) :
    HasOnlyEvenCols μ ↔ ∀ a ∈ μ.conjugate.parts, Even a := by
  constructor
  · intro h a ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr ha)
    have h1 := h j
    rw [conjRowLen_def, List.getD_eq_getElem _ _ hj] at h1
    exact h1
  · intro h j
    rw [conjRowLen_def]
    rcases lt_or_ge j (μ.conjugate.parts.sort (· ≥ ·)).length with hj | hj
    · rw [List.getD_eq_getElem _ _ hj]
      exact h _ ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hj))
    · rw [List.getD_eq_default _ _ hj]
      exact Even.zero

/-- A partition `μ` has **only odd columns** (equivalently, only odd rows in the transposed
Young diagram) if `conjRowLen μ j` is odd for every nonempty column `j < μ₁`. -/
def HasOnlyOddCols {n : ℕ} (μ : n.Partition) : Prop :=
  ∀ j : ℕ, j < (μ.parts.sort (· ≥ ·)).getD 0 0 → Odd (conjRowLen μ j)

theorem hasOnlyOddCols_def {n : ℕ} (μ : n.Partition) :
    HasOnlyOddCols μ ↔ ∀ j : ℕ, j < (μ.parts.sort (· ≥ ·)).getD 0 0 → Odd (conjRowLen μ j) :=
  Iff.rfl

/-- Length of `(μ.conjugate.parts.sort (· ≥ ·))` equals the largest part
`(μ.parts.sort (· ≥ ·)).getD 0 0`. -/
theorem conjugate_sort_length_eq_head {n : ℕ} (μ : n.Partition) :
    (μ.conjugate.parts.sort (· ≥ ·)).length = (μ.parts.sort (· ≥ ·)).getD 0 0 := by
  rw [Multiset.length_sort, ← YoungDiagram.colLen_zero_ofPartition,
    YoungDiagram.ofPartition_conjugate, YoungDiagram.colLen_transpose,
    YoungDiagram.rowLen_ofPartition]

/-- `μ` has only odd columns iff every part of `μ.conjugate` is odd. -/
theorem hasOnlyOddCols_iff_conjugate_parts_odd {n : ℕ} (μ : n.Partition) :
    HasOnlyOddCols μ ↔ ∀ a ∈ μ.conjugate.parts, Odd a := by
  rw [hasOnlyOddCols_def, ← conjugate_sort_length_eq_head μ]
  constructor
  · intro h a ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr ha)
    have h1 := h j hj
    rw [conjRowLen_def, List.getD_eq_getElem _ _ hj] at h1
    exact h1
  · intro h j hj
    rw [conjRowLen_def, List.getD_eq_getElem _ _ hj]
    exact h _ ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hj))

/-- Multiplicity characterization of `HasOnlyOddCols`: either `μ₁ = 0`, or the largest part
`μ₁` has odd multiplicity and every strictly smaller positive part `k < μ₁` has even
multiplicity. -/
theorem hasOnlyOddCols_iff_count {n : ℕ} (μ : n.Partition) :
    HasOnlyOddCols μ ↔
      let m := (μ.parts.sort (· ≥ ·)).getD 0 0
      (m = 0 ∨ (Odd (μ.parts.count m) ∧ ∀ k : ℕ, 1 ≤ k → k < m → Even (μ.parts.count k))) := by
  set m := (μ.parts.sort (· ≥ ·)).getD 0 0
  dsimp only
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · rw [hasOnlyOddCols_def]
    change (∀ j < m, Odd (conjRowLen μ j)) ↔
      m = 0 ∨ Odd (μ.parts.count m) ∧ ∀ k : ℕ, 1 ≤ k → k < m → Even (μ.parts.count k)
    simp [hm0]
  · rw [hasOnlyOddCols_def]
    simp only [hm_pos.ne', false_or]
    constructor
    · intro h
      have hlast : Odd (μ.parts.count m) := by
        have hrec := conjRowLen_eq_count_add_succ μ (m - 1)
        have h0 : conjRowLen μ (m - 1 + 1) = 0 := by
          rw [Nat.sub_add_cancel hm_pos]
          exact conjRowLen_eq_zero_of_max_le μ le_rfl
        rw [h0, add_zero, Nat.sub_add_cancel hm_pos] at hrec
        rw [← hrec]
        exact h (m - 1) (Nat.sub_lt hm_pos Nat.one_pos)
      refine ⟨hlast, fun k hk1 hkm ↦ ?_⟩
      have hrec := conjRowLen_eq_count_add_succ μ (k - 1)
      rw [Nat.sub_add_cancel hk1] at hrec
      obtain ⟨a, ha⟩ := h (k - 1) (by omega)
      obtain ⟨b, hb⟩ := h k hkm
      exact Nat.even_iff.mpr (by omega)
    · intro ⟨hlast, hev⟩ j hj
      have hind : ∀ d : ℕ, j + d = m - 1 → Odd (conjRowLen μ j) := by
        intro d
        induction d generalizing j with
        | zero =>
          intro hjd
          have hj_eq : j = m - 1 := by omega
          subst hj_eq
          have hrec := conjRowLen_eq_count_add_succ μ (m - 1)
          have h0 : conjRowLen μ (m - 1 + 1) = 0 := by
            rw [Nat.sub_add_cancel hm_pos]
            exact conjRowLen_eq_zero_of_max_le μ le_rfl
          rw [h0, add_zero, Nat.sub_add_cancel hm_pos] at hrec
          rwa [hrec]
        | succ d ih =>
          intro hjd
          have hsucc_lt : j + 1 < m := by omega
          have ih' := ih (j + 1) hsucc_lt (by omega)
          have hrec := conjRowLen_eq_count_add_succ μ j
          obtain ⟨a, ha⟩ := hev (j + 1) (by omega) hsucc_lt
          obtain ⟨b, hb⟩ := ih'
          exact Nat.odd_iff.mpr (by omega)
      exact hind (m - 1 - j) (by omega)

/-- Every rigid special partition of type $B_n$ has only odd columns. -/
theorem isRigidSpecialTypeB_hasOnlyOddCols {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsRigidSpecialTypeB) : HasOnlyOddCols ν := by
  obtain ⟨_, hcnt_odd, hblk⟩ := (isRigidSpecialTypeB_iff ν).mp hν
  rw [hasOnlyOddCols_iff_count]
  dsimp only
  right
  exact ⟨hcnt_odd, fun k hk1 hkm ↦ (hblk k hk1 hkm).1⟩

/-- Every rigid special partition of type $C_n$ has only even columns. -/
theorem isRigidSpecialTypeC_hasOnlyEvenCols {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsRigidSpecialTypeC) : HasOnlyEvenCols μ := by
  have hblk := (isRigidSpecialTypeC_iff μ).mp hμ
  rw [hasOnlyEvenCols_iff_forall_count_even]
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [Nat.Partition.count_parts_zero]
    exact Even.zero
  · by_cases hkm : k ≤ (μ.parts.sort (· ≥ ·)).getD 0 0
    · exact (hblk k hk_pos hkm).1
    · have hnot : k ∉ μ.parts := fun hm ↦ by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr hm)
        have hsort := (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE
        have h0 : 0 < (μ.parts.sort (· ≥ ·)).length := Nat.zero_lt_of_lt hi
        have hle : (μ.parts.sort (· ≥ ·))[i] ≤ (μ.parts.sort (· ≥ ·)).getD 0 0 := by
          rw [List.getD_eq_getElem _ _ h0]
          rcases Nat.eq_zero_or_pos i with rfl | hi0
          · exact le_rfl
          · exact (List.pairwise_iff_getElem.mp hsort.pairwise) 0 i h0 hi hi0
        exact hkm hle
      rw [Multiset.count_eq_zero.mpr hnot]
      exact Even.zero

/-- For a rigid partition `μ` of type $C_n$, specialness is equivalent to having only even
columns. -/
theorem isRigidSpecialTypeC_iff_hasOnlyEvenCols {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsRigidTypeC) : μ.IsSpecialTypeC ↔ HasOnlyEvenCols μ := by
  refine ⟨fun hsp ↦ isRigidSpecialTypeC_hasOnlyEvenCols ⟨hμ, hsp⟩, fun hev ↦ ?_⟩
  rw [isSpecialTypeC_def]
  refine ⟨even_two_mul n, hμ.1, fun k hk ↦ ?_⟩
  have hnot : k ∉ μ.conjugate.parts := fun hm ↦
    (Nat.not_even_iff_odd.mpr hk) ((hasOnlyEvenCols_iff_conjugate_parts_even μ).mp hev k hm)
  rw [Multiset.count_eq_zero.mpr hnot]
  exact Even.zero

private lemma no_gaps_strictAnti_conj {n : ℕ} {μ : n.Partition}
    (hgap : ∀ i : ℕ,
      (μ.parts.sort (· ≥ ·)).getD i 0 ≤ (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1) :
    ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → j₂ ≤ (μ.parts.sort (· ≥ ·)).getD 0 0 →
      conjRowLen μ j₂ < conjRowLen μ j₁ := by
  have hmem_all : ∀ a, 1 ≤ a → a ≤ (μ.parts.sort (· ≥ ·)).getD 0 0 → a ∈ μ.parts := by
    set l := μ.parts.sort (· ≥ ·)
    intro a ha1 hale
    have hex : ∃ i, l.getD i 0 ≤ a :=
      ⟨l.length, by rw [List.getD_eq_default _ _ le_rfl]; omega⟩
    classical
    let i := Nat.find hex
    have hi_le : l.getD i 0 ≤ a := Nat.find_spec hex
    rcases Nat.eq_zero_or_pos i with hi0 | hipos
    · have h0 : l.getD 0 0 = a := by rw [hi0] at hi_le; omega
      have hpos : 0 < l.getD 0 0 := by omega
      have hlen0 : 0 < l.length := by
        cases hl : l with
        | nil => simp [hl] at hpos
        | cons _ _ => simp
      rw [← h0, List.getD_eq_getElem _ _ hlen0]
      exact (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hlen0)
    · have hprev : a < l.getD (i - 1) 0 := not_le.mp (Nat.find_min hex (by omega))
      have hs : l.getD (i - 1) 0 ≤ l.getD (i - 1 + 1) 0 + 1 := hgap (i - 1)
      rw [Nat.sub_add_cancel hipos] at hs
      have heq : l.getD i 0 = a := by omega
      have hpos : 0 < l.getD i 0 := by omega
      have hleni : i < l.length := by
        by_contra hge
        rw [List.getD_eq_default _ _ (not_lt.mp hge)] at hpos
        omega
      rw [← heq, List.getD_eq_getElem _ _ hleni]
      exact (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hleni)
  have hanti_conj : ∀ {a b}, a ≤ b → conjRowLen μ b ≤ conjRowLen μ a := fun h ↦ by
    rw [conjRowLen_def, conjRowLen_def, ← YoungDiagram.rowLen_ofPartition,
      ← YoungDiagram.rowLen_ofPartition]
    exact (YoungDiagram.ofPartition μ.conjugate).rowLen_anti _ _ h
  intro j₁ j₂ hj12 hj2
  have hrec := conjRowLen_eq_count_add_succ μ j₁
  have hpos_cnt : 0 < μ.parts.count (j₁ + 1) :=
    Multiset.count_pos.mpr (hmem_all (j₁ + 1) (by omega) (by omega))
  have hle : conjRowLen μ j₂ ≤ conjRowLen μ (j₁ + 1) := hanti_conj hj12
  omega

/-- Every rigid special partition of type $D_n$ has only even columns. -/
theorem isRigidSpecialTypeD_hasOnlyEvenCols {n : ℕ} {μ : (2 * n).Partition}
    (hμ : IsRigidSpecialTypeD μ) : HasOnlyEvenCols μ := by
  have hstrict : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → j₂ ≤ (μ.parts.sort (· ≥ ·)).getD 0 0 →
      conjRowLen μ j₂ < conjRowLen μ j₁ := fun {j₁ j₂} ↦ no_gaps_strictAnti_conj hμ.1.2.1
  have hsp : μ.conjugate.IsOddPartEvenMult := by
    have hspD := hμ.2
    rw [isSpecialTypeD_def] at hspD
    exact hspD.2
  rw [hasOnlyEvenCols_def]
  intro j
  rcases lt_or_ge j ((μ.parts.sort (· ≥ ·)).getD 0 0) with hj | hj
  · by_contra hodd
    have hodd' : Odd (conjRowLen μ j) := Nat.not_even_iff_odd.mp hodd
    have hlen : j < (μ.conjugate.parts.sort (· ≥ ·)).length := by
      rwa [conjugate_sort_length_eq_head]
    have hmem : conjRowLen μ j ∈ μ.conjugate.parts := by
      rw [conjRowLen_def, List.getD_eq_getElem _ _ hlen]
      exact (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hlen)
    have hcnt_even : Even (μ.conjugate.parts.count (conjRowLen μ j)) := hsp _ hodd'
    have hnodup : (μ.conjugate.parts.sort (· ≥ ·)).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro a b heq
      ext1
      rcases lt_trichotomy a.1 b.1 with h | h | h
      · have h1' : conjRowLen μ a.1 = conjRowLen μ b.1 := by
          rw [conjRowLen_def, List.getD_eq_getElem _ _ a.2, conjRowLen_def,
            List.getD_eq_getElem _ _ b.2]
          exact heq
        have hb' : b.1 ≤ (μ.parts.sort (· ≥ ·)).getD 0 0 := by
          rw [← conjugate_sort_length_eq_head]; exact b.2.le
        exact absurd h1' (hstrict h hb').ne'
      · exact h
      · have h1' : conjRowLen μ b.1 = conjRowLen μ a.1 := by
          rw [conjRowLen_def, List.getD_eq_getElem _ _ b.2, conjRowLen_def,
            List.getD_eq_getElem _ _ a.2]
          exact heq.symm
        have ha' : a.1 ≤ (μ.parts.sort (· ≥ ·)).getD 0 0 := by
          rw [← conjugate_sort_length_eq_head]; exact a.2.le
        exact absurd h1' (hstrict h ha').ne'
    have hcoe : ((μ.conjugate.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = μ.conjugate.parts :=
      Multiset.sort_eq _ _
    have hcnt1 : μ.conjugate.parts.count (conjRowLen μ j) = 1 := by
      rw [← hcoe, Multiset.coe_count]
      exact List.count_eq_one_of_mem hnodup ((Multiset.mem_sort (· ≥ ·)).mpr hmem)
    rw [hcnt1] at hcnt_even
    exact Nat.not_even_one hcnt_even
  · rw [conjRowLen_eq_zero_of_max_le μ hj]
    exact Even.zero

/-- For a rigid partition `μ` of type $D_n$, specialness is equivalent to having only even
columns. -/
theorem isRigidSpecialTypeD_iff_hasOnlyEvenCols {n : ℕ} {μ : (2 * n).Partition}
    (hμ : IsRigidTypeD μ) : μ.IsSpecialTypeD ↔ HasOnlyEvenCols μ := by
  refine ⟨fun hsp ↦ isRigidSpecialTypeD_hasOnlyEvenCols ⟨hμ, hsp⟩, fun hev ↦ ?_⟩
  rw [isSpecialTypeD_def]
  refine ⟨hμ.1, fun k hk ↦ ?_⟩
  have hnot : k ∉ μ.conjugate.parts := fun hm ↦
    (Nat.not_even_iff_odd.mpr hk) ((hasOnlyEvenCols_iff_conjugate_parts_even μ).mp hev k hm)
  rw [Multiset.count_eq_zero.mpr hnot]
  exact Even.zero

/-- For `1 ≤ n`, no partition of `2 * n` having no gaps and only odd columns can be special of
type $C_n$ (establishing why the domain of $Y_S$ consists of rigid, non-special type-$C_n$
partitions). -/
theorem not_isSpecialTypeC_of_pos_of_hasOnlyOddCols {n : ℕ} (hn : 1 ≤ n)
    {μ : (2 * n).Partition} (hodd : HasOnlyOddCols μ)
    (hgap : ∀ i : ℕ,
      (μ.parts.sort (· ≥ ·)).getD i 0 ≤ (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1) :
    ¬ μ.IsSpecialTypeC := by
  intro hsp
  have hstrict : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → j₂ ≤ (μ.parts.sort (· ≥ ·)).getD 0 0 →
      conjRowLen μ j₂ < conjRowLen μ j₁ := fun {j₁ j₂} ↦ no_gaps_strictAnti_conj hgap
  have hm_pos : 0 < (μ.parts.sort (· ≥ ·)).getD 0 0 := by
    by_contra hm0
    have hnil : μ.parts.sort (· ≥ ·) = [] := by
      cases hl : μ.parts.sort (· ≥ ·) with
      | nil => rfl
      | cons a t =>
        have ha : 0 < a := μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (by rw [hl]; simp))
        simp [hl] at hm0
        omega
    have hsum := μ.sum_sort_parts
    rw [hnil, List.sum_nil] at hsum
    omega
  have hc0_odd : Odd (conjRowLen μ 0) := hodd 0 hm_pos
  have hlen0 : 0 < (μ.conjugate.parts.sort (· ≥ ·)).length := by
    rwa [conjugate_sort_length_eq_head]
  have hmem0 : conjRowLen μ 0 ∈ μ.conjugate.parts := by
    rw [conjRowLen_def, List.getD_eq_getElem _ _ hlen0]
    exact (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hlen0)
  have hnodup : (μ.conjugate.parts.sort (· ≥ ·)).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b heq
    ext1
    rcases lt_trichotomy a.1 b.1 with h | h | h
    · have h1' : conjRowLen μ a.1 = conjRowLen μ b.1 := by
        rw [conjRowLen_def, List.getD_eq_getElem _ _ a.2, conjRowLen_def,
          List.getD_eq_getElem _ _ b.2]
        exact heq
      have hb' : b.1 ≤ (μ.parts.sort (· ≥ ·)).getD 0 0 := by
        rw [← conjugate_sort_length_eq_head]; exact b.2.le
      exact absurd h1' (hstrict h hb').ne'
    · exact h
    · have h1' : conjRowLen μ b.1 = conjRowLen μ a.1 := by
        rw [conjRowLen_def, List.getD_eq_getElem _ _ b.2, conjRowLen_def,
          List.getD_eq_getElem _ _ a.2]
        exact heq.symm
      have ha' : a.1 ≤ (μ.parts.sort (· ≥ ·)).getD 0 0 := by
        rw [← conjugate_sort_length_eq_head]; exact a.2.le
      exact absurd h1' (hstrict h ha').ne'
  have hcoe : ((μ.conjugate.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = μ.conjugate.parts :=
    Multiset.sort_eq _ _
  have hcnt1 : μ.conjugate.parts.count (conjRowLen μ 0) = 1 := by
    rw [← hcoe, Multiset.coe_count]
    exact List.count_eq_one_of_mem hnodup ((Multiset.mem_sort (· ≥ ·)).mpr hmem0)
  have hcnt_even : Even (μ.conjugate.parts.count (conjRowLen μ 0)) := hsp.2.2 _ hc0_odd
  rw [hcnt1] at hcnt_even
  exact Nat.not_even_one hcnt_even

/-- **Even-row rule in types $C_n$ and $D_n$**: when `μ` has only even columns, each column `j`
with `conjRowLen μ j = 2 * r` contributes `r` ones right-aligned to the bottom row (when
`colOffsetParity g (j + 1) = 0`) or to the top row (when `colOffsetParity g (j + 1) = 1`), and
adjoining columns occupy opposite rows of the symbol. -/
theorem evenCol_rowContrib_rule {n : ℕ} (g : ClassicalSeries) (hg : g = .C ∨ g = .D)
    (μ : (2 * n).Partition) (hμ : HasOnlyEvenCols μ) (j : ℕ) :
    let r := conjRowLen μ j / 2
    colOffsetParity g (j + 2) = 1 - colOffsetParity g (j + 1) ∧
      ((colOffsetParity g (j + 1) = 0 →
          rowContrib g (seriesTopLen μ) (seriesBotLen g μ) (j + 1) (conjRowLen μ j) =
            unitBotBlock (seriesTopLen μ) (seriesBotLen g μ) r) ∧
        (colOffsetParity g (j + 1) = 1 →
          rowContrib g (seriesTopLen μ) (seriesBotLen g μ) (j + 1) (conjRowLen μ j) =
            unitTopBlock (seriesTopLen μ) (seriesBotLen g μ) r)) ∧
      (g = .C → symbolC μ = closedSymbol .C μ) ∧
      (g = .D → symbolD μ = closedSymbol .D μ) := by
  have hev_all : ∀ k, Even (μ.parts.count k) :=
    (hasOnlyEvenCols_iff_forall_count_even μ).mp hμ
  have hS : conjRowLen μ j % 2 = 0 := Nat.even_iff.mp (hμ j)
  refine ⟨colOffsetParity_succ g (j + 1), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro hc
    rw [rowContrib_def, ite_eq_right (by omega)]
  · intro hc
    rw [rowContrib_def, ite_eq_left (by omega)]
    congr 1
    omega
  · rintro rfl
    exact symbolC_eq_closedSymbol fun k _ ↦ hev_all k
  · rintro rfl
    exact symbolD_eq_closedSymbol fun k _ ↦ hev_all k

/-! ### 3. Closed-symbol reverse evaluation and dual symbol inequalities -/

/-- Reverse-indexed (`0`-based from right) top-row indicator bit contributed by 1-indexed column
`i` of height `S` in series `g`. -/
def rcTopBit (g : ClassicalSeries) (i S r : ℕ) : ℕ :=
  if S % 2 ≠ colOffsetParity g i ∧ r < (S + 1) / 2 then 1 else 0

theorem rcTopBit_def (g : ClassicalSeries) (i S r : ℕ) :
    rcTopBit g i S r = if S % 2 ≠ colOffsetParity g i ∧ r < (S + 1) / 2 then 1 else 0 := rfl

/-- Reverse-indexed (`0`-based from right) bottom-row indicator bit contributed by 1-indexed
column `i` of height `S` in series `g`. -/
def rcBotBit (g : ClassicalSeries) (i S r : ℕ) : ℕ :=
  if S % 2 = colOffsetParity g i ∧ r < S / 2 then 1 else 0

theorem rcBotBit_def (g : ClassicalSeries) (i S r : ℕ) :
    rcBotBit g i S r = if S % 2 = colOffsetParity g i ∧ r < S / 2 then 1 else 0 := rfl

/-- Reverse-index entry evaluation of `rowContrib`. -/
theorem rowContrib_reverse_getD (g : ClassicalSeries) (topLen botLen i S r : ℕ) :
    (rowContrib g topLen botLen i S).top.reverse.getD r 0 = rcTopBit g i S r ∧
      (rowContrib g topLen botLen i S).bot.reverse.getD r 0 = rcBotBit g i S r := by
  have hc := colOffsetParity_lt_two g i
  rw [rowContrib_def, rcTopBit_def, rcBotBit_def]
  by_cases h : S % 2 ≠ colOffsetParity g i
  · rw [ite_eq_left h, unitTopBlock_top_reverse_getD, unitTopBlock_bot_reverse_getD]
    split_ifs <;> omega
  · rw [ite_eq_right h, unitBotBlock_top_reverse_getD, unitBotBlock_bot_reverse_getD]
    split_ifs <;> omega

/-- Reverse-index column sum formula for `closedSymbol`. -/
theorem closedSymbol_reverse_getD {n : ℕ} (g : ClassicalSeries) (μ : n.Partition) (r : ℕ) :
    (closedSymbol g μ).top.reverse.getD r 0 =
        ∑ j ∈ Finset.range ((μ.parts.sort (· ≥ ·)).getD 0 0),
          rcTopBit g (j + 1) (conjRowLen μ j) r ∧
      (closedSymbol g μ).bot.reverse.getD r 0 =
        ∑ j ∈ Finset.range ((μ.parts.sort (· ≥ ·)).getD 0 0),
          rcBotBit g (j + 1) (conjRowLen μ j) r := by
  rw [closedSymbol_def]
  dsimp only
  set m := (μ.parts.sort (· ≥ ·)).getD 0 0
  have hfold : ∀ k : ℕ,
      ((List.range k).foldl
          (fun acc j ↦ acc + rowContrib g (seriesTopLen μ) (seriesBotLen g μ) (j + 1)
            (conjRowLen μ j))
          (zeroSymbolOfSeries g μ)).top.reverse.getD r 0 =
        ∑ j ∈ Finset.range k, rcTopBit g (j + 1) (conjRowLen μ j) r ∧
      ((List.range k).foldl
          (fun acc j ↦ acc + rowContrib g (seriesTopLen μ) (seriesBotLen g μ) (j + 1)
            (conjRowLen μ j))
          (zeroSymbolOfSeries g μ)).bot.reverse.getD r 0 =
        ∑ j ∈ Finset.range k, rcBotBit g (j + 1) (conjRowLen μ j) r := by
    intro k
    induction k with
    | zero =>
      rw [List.range_zero, List.foldl_nil, zeroSymbolOfSeries_def, Finset.range_zero,
        Finset.sum_empty, Finset.sum_empty]
      exact ⟨replicate_zero_reverse_getD _ _, replicate_zero_reverse_getD _ _⟩
    | succ k ih =>
      rw [List.range_succ, List.foldl_concat, Finset.sum_range_succ, Finset.sum_range_succ]
      have hadd := reverse_getD_add
        ((List.range k).foldl
          (fun acc j ↦ acc + rowContrib g (seriesTopLen μ) (seriesBotLen g μ) (j + 1)
            (conjRowLen μ j))
          (zeroSymbolOfSeries g μ))
        (rowContrib g (seriesTopLen μ) (seriesBotLen g μ) (k + 1) (conjRowLen μ k)) r
      have hrc := rowContrib_reverse_getD g (seriesTopLen μ) (seriesBotLen g μ)
        (k + 1) (conjRowLen μ k) r
      omega
  exact hfold m

/-- Reverse-index column sum formula for `symbolB`. -/
theorem symbolB_reverse_getD {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsEvenPartEvenMult)
    (r : ℕ) :
    (symbolB ν).top.reverse.getD r 0 =
        ∑ j ∈ Finset.range ((ν.parts.sort (· ≥ ·)).getD 0 0),
          rcTopBit .B (j + 1) (conjRowLen ν j) r ∧
      (symbolB ν).bot.reverse.getD r 0 =
        ∑ j ∈ Finset.range ((ν.parts.sort (· ≥ ·)).getD 0 0),
          rcBotBit .B (j + 1) (conjRowLen ν j) r := by
  rw [symbolB_eq_closedSymbol hν]
  exact closedSymbol_reverse_getD .B ν r

/-- Reverse-index column sum formula for `symbolC`. -/
theorem symbolC_reverse_getD {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsOddPartEvenMult)
    (r : ℕ) :
    (symbolC μ).top.reverse.getD r 0 =
        ∑ j ∈ Finset.range ((μ.parts.sort (· ≥ ·)).getD 0 0),
          rcTopBit .C (j + 1) (conjRowLen μ j) r ∧
      (symbolC μ).bot.reverse.getD r 0 =
        ∑ j ∈ Finset.range ((μ.parts.sort (· ≥ ·)).getD 0 0),
          rcBotBit .C (j + 1) (conjRowLen μ j) r := by
  rw [symbolC_eq_closedSymbol hμ]
  exact closedSymbol_reverse_getD .C μ r

/-- Reverse-index column sum formula for `symbolD`. -/
theorem symbolD_reverse_getD {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsEvenPartEvenMult)
    (r : ℕ) :
    (symbolD μ).top.reverse.getD r 0 =
        ∑ j ∈ Finset.range ((μ.parts.sort (· ≥ ·)).getD 0 0),
          rcTopBit .D (j + 1) (conjRowLen μ j) r ∧
      (symbolD μ).bot.reverse.getD r 0 =
        ∑ j ∈ Finset.range ((μ.parts.sort (· ≥ ·)).getD 0 0),
          rcBotBit .D (j + 1) (conjRowLen μ j) r := by
  rw [symbolD_eq_closedSymbol hμ]
  exact closedSymbol_reverse_getD .D μ r

/-- Antitonicity of `conjRowLen μ`. -/
theorem conjRowLen_antitone {n : ℕ} (μ : n.Partition) : Antitone (conjRowLen μ) := by
  intro i j hij
  rw [conjRowLen_def, conjRowLen_def, ← YoungDiagram.rowLen_ofPartition,
    ← YoungDiagram.rowLen_ofPartition]
  exact (YoungDiagram.ofPartition μ.conjugate).rowLen_anti i j hij

private lemma dual_B_tail_diff (S : ℕ → ℕ) (m r : ℕ) (hm_pos : 1 ≤ m) (h0_odd : Odd (S 0))
    (hanti : Antitone S)
    (hpair : ∀ p : ℕ, S (2 * p + 1) % 2 = S (2 * p + 2) % 2)
    (hlast : Even m → S (m - 1) % 2 = 0)
    (hstrict : ∀ j₁ j₂ : ℕ, j₁ < j₂ → j₂ ≤ m → S j₂ < S j₁) :
    ∑ j ∈ Finset.range m, rcTopBit .B (j + 1) (S j) r ≤
      ∑ j ∈ Finset.range m, rcBotBit .B (j + 1) (S j) r := by
  rcases le_or_gt (S 0) (2 * r + 1) with hr | hr
  · have htop0 : ∑ j ∈ Finset.range m, rcTopBit .B (j + 1) (S j) r = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [rcTopBit]
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · have h0m : S 0 % 2 = 1 := Nat.odd_iff.mp h0_odd
        rw [ite_eq_right (fun h ↦ by simp only [colOffsetParity_B] at h; omega)]
      · have hlt : S j < S 0 := by
          rcases le_or_gt j m with hjm | hjm
          · exact hstrict 0 j hj_pos hjm
          · have := Finset.mem_range.mp hj
            omega
        rw [ite_eq_right (fun h ↦ by omega)]
    rw [htop0]
    exact Nat.zero_le _
  · let Δ : ℕ → ℤ := fun j ↦ (rcBotBit .B (j + 1) (S j) r : ℤ) - rcTopBit .B (j + 1) (S j) r
    have h0m : S 0 % 2 = 1 := Nat.odd_iff.mp h0_odd
    have hΔ0 : Δ 0 = 1 := by
      simp only [Δ, rcBotBit, rcTopBit, colOffsetParity_B, Nat.zero_add]
      rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      norm_num
    have hpair_Δ : ∀ p : ℕ,
        0 ≤ Δ (2 * p + 1) + Δ (2 * p + 2) ∨
          (Δ (2 * p + 1) + Δ (2 * p + 2) = -1 ∧ S (2 * p + 2) ≤ 2 * r + 1) := by
      intro p
      have hp := hpair p
      have ha : S (2 * p + 2) ≤ S (2 * p + 1) := hanti (by omega)
      simp only [Δ, rcBotBit, rcTopBit, colOffsetParity_B]
      have hc1 : (2 * p + 1 + 1) % 2 = 0 := by omega
      have hc2 : (2 * p + 2 + 1) % 2 = 1 := by omega
      simp only [hc1, hc2]
      rcases Nat.mod_two_eq_zero_or_one (S (2 * p + 1)) with hev | hodd
      · have hbe : S (2 * p + 2) % 2 = 0 := by omega
        left
        split_ifs <;> omega
      · have hbo : S (2 * p + 2) % 2 = 1 := by omega
        by_cases hcond : 2 * r + 1 ≤ S (2 * p + 1) ∧ S (2 * p + 2) ≤ 2 * r + 1
        · right
          refine ⟨?_, hcond.2⟩
          split_ifs <;> omega
        · left
          split_ifs <;> omega
    have hind : ∀ d : ℕ, 1 + 2 * d ≤ m →
        0 ≤ (∑ j ∈ Finset.range (1 + 2 * d), Δ j) ∧
          ((∑ j ∈ Finset.range (1 + 2 * d), Δ j) = 0 → S (2 * d) ≤ 2 * r + 1) := by
      intro d
      induction d with
      | zero =>
        intro _
        simp only [Nat.mul_zero, Nat.add_zero, Finset.range_one, Finset.sum_singleton, hΔ0]
        omega
      | succ d ih =>
        intro hd
        obtain ⟨ih_nonneg, ih_zero⟩ := ih (by omega)
        have hstep_sum : ∑ j ∈ Finset.range (1 + 2 * (d + 1)), Δ j =
            (∑ j ∈ Finset.range (1 + 2 * d), Δ j) + (Δ (2 * d + 1) + Δ (2 * d + 2)) := by
          rw [show 1 + 2 * (d + 1) = (1 + 2 * d + 1) + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, show 1 + 2 * d = 2 * d + 1 by omega,
            show 2 * d + 1 + 1 = 2 * d + 2 by omega]
          omega
        rw [hstep_sum]
        by_cases hzero : ∑ j ∈ Finset.range (1 + 2 * d), Δ j = 0
        · have hs2d := ih_zero hzero
          have hstrict_step : S (2 * d + 1) < S (2 * d) :=
            hstrict (2 * d) (2 * d + 1) (by omega) (by omega)
          have hle_next : S (2 * d + 2) ≤ S (2 * d + 1) := hanti (by omega)
          have hzero1 : Δ (2 * d + 1) = 0 := by
            have hb : rcBotBit .B (2 * d + 1 + 1) (S (2 * d + 1)) r = 0 := by
              rw [rcBotBit, ite_eq_right (by omega)]
            have ht : rcTopBit .B (2 * d + 1 + 1) (S (2 * d + 1)) r = 0 := by
              rw [rcTopBit, ite_eq_right (by omega)]
            dsimp only [Δ]; rw [hb, ht]; rfl
          have hzero2 : Δ (2 * d + 2) = 0 := by
            have hb : rcBotBit .B (2 * d + 2 + 1) (S (2 * d + 2)) r = 0 := by
              rw [rcBotBit, ite_eq_right (by omega)]
            have ht : rcTopBit .B (2 * d + 2 + 1) (S (2 * d + 2)) r = 0 := by
              rw [rcTopBit, ite_eq_right (by omega)]
            dsimp only [Δ]; rw [hb, ht]; rfl
          rw [hzero, hzero1, hzero2, show 2 * (d + 1) = 2 * d + 2 by omega]
          refine ⟨le_rfl, fun _ ↦ by omega⟩
        · rcases hpair_Δ d with hnn | ⟨hm1, hbound⟩
          · refine ⟨by omega, fun hsum ↦ by omega⟩
          · refine ⟨by omega, fun _ ↦ hbound⟩
    have htotal : 0 ≤ ∑ j ∈ Finset.range m, Δ j := by
      rcases Nat.even_or_odd m with hm_even | hm_odd
      · have hlast_ev : S (m - 1) % 2 = 0 := hlast hm_even
        obtain ⟨d, hd⟩ := hm_even
        have hlast_Δ : 0 ≤ Δ (m - 1) := by
          have hmc : colOffsetParity .B (m - 1 + 1) = 0 := by
            simp only [colOffsetParity_B]; omega
          have ht : rcTopBit .B (m - 1 + 1) (S (m - 1)) r = 0 := by
            rw [rcTopBit, hmc, ite_eq_right (by omega)]
          dsimp only [Δ]; rw [ht]; omega
        rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ]
        have h1 := (hind (d - 1) (by omega)).1
        rw [show 1 + 2 * (d - 1) = m - 1 by omega] at h1
        omega
      · obtain ⟨d, hd⟩ := hm_odd
        rw [show m = 1 + 2 * d by omega]
        exact (hind d (by omega)).1
    have hsum_eq : ∑ j ∈ Finset.range m, Δ j =
        ((∑ j ∈ Finset.range m, rcBotBit .B (j + 1) (S j) r : ℕ) : ℤ) -
          ((∑ j ∈ Finset.range m, rcTopBit .B (j + 1) (S j) r : ℕ) : ℤ) := by
      simp only [Δ, Finset.sum_sub_distrib, Nat.cast_sum]
    omega

private lemma dual_D_tail_diff (S : ℕ → ℕ) (m r : ℕ) (hm_pos : 1 ≤ m) (h0_even : Even (S 0))
    (hanti : Antitone S)
    (hpair : ∀ p : ℕ, S (2 * p + 1) % 2 = S (2 * p + 2) % 2)
    (hlast : Even m → S (m - 1) % 2 = 0)
    (hr : 2 * r + 2 ≤ S 0) :
    ∑ j ∈ Finset.range m, rcBotBit .D (j + 1) (S j) r ≤
      ∑ j ∈ Finset.range m, rcTopBit .D (j + 1) (S j) r := by
  let Δ : ℕ → ℤ := fun j ↦ (rcTopBit .D (j + 1) (S j) r : ℤ) - rcBotBit .D (j + 1) (S j) r
  have h0m : S 0 % 2 = 0 := Nat.even_iff.mp h0_even
  have hΔ0 : Δ 0 = 1 := by
    simp only [Δ, rcTopBit, rcBotBit, colOffsetParity_D, Nat.zero_add]
    rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    norm_num
  have hpair_Δ : ∀ p : ℕ,
      0 ≤ Δ (2 * p + 1) + Δ (2 * p + 2) ∨
        (Δ (2 * p + 1) + Δ (2 * p + 2) = -1 ∧ S (2 * p + 2) < 2 * r + 2) := by
    intro p
    have hp := hpair p
    have ha : S (2 * p + 2) ≤ S (2 * p + 1) := hanti (by omega)
    simp only [Δ, rcTopBit, rcBotBit, colOffsetParity_D]
    have hc1 : (2 * p + 1 + 1 + 2) % 2 = 0 := by omega
    have hc2 : (2 * p + 2 + 1 + 2) % 2 = 1 := by omega
    simp only [hc1, hc2]
    rcases Nat.mod_two_eq_zero_or_one (S (2 * p + 1)) with hev | hodd
    · have hbe : S (2 * p + 2) % 2 = 0 := by omega
      by_cases hcond : 2 * r + 2 ≤ S (2 * p + 1) ∧ S (2 * p + 2) < 2 * r + 2
      · right
        refine ⟨?_, hcond.2⟩
        split_ifs <;> omega
      · left
        split_ifs <;> omega
    · have hbo : S (2 * p + 2) % 2 = 1 := by omega
      left
      split_ifs <;> omega
  have hind : ∀ d : ℕ, 1 + 2 * d ≤ m →
      0 ≤ (∑ j ∈ Finset.range (1 + 2 * d), Δ j) ∧
        ((∑ j ∈ Finset.range (1 + 2 * d), Δ j) = 0 → S (2 * d) < 2 * r + 2) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.mul_zero, Nat.add_zero, Finset.range_one, Finset.sum_singleton, hΔ0]
      omega
    | succ d ih =>
      intro hd
      obtain ⟨ih_nonneg, ih_zero⟩ := ih (by omega)
      have hstep_sum : ∑ j ∈ Finset.range (1 + 2 * (d + 1)), Δ j =
          (∑ j ∈ Finset.range (1 + 2 * d), Δ j) + (Δ (2 * d + 1) + Δ (2 * d + 2)) := by
        rw [show 1 + 2 * (d + 1) = (1 + 2 * d + 1) + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, show 1 + 2 * d = 2 * d + 1 by omega,
          show 2 * d + 1 + 1 = 2 * d + 2 by omega]
        omega
      rw [hstep_sum]
      by_cases hzero : ∑ j ∈ Finset.range (1 + 2 * d), Δ j = 0
      · have hs2d := ih_zero hzero
        have hle1 : S (2 * d + 1) ≤ S (2 * d) := hanti (by omega)
        have hle2 : S (2 * d + 2) ≤ S (2 * d + 1) := hanti (by omega)
        have hnn1 : 0 ≤ Δ (2 * d + 1) := by
          have hb : rcBotBit .D (2 * d + 1 + 1) (S (2 * d + 1)) r = 0 := by
            rw [rcBotBit, ite_eq_right (by omega)]
          dsimp only [Δ]; rw [hb]; omega
        have hnn2 : 0 ≤ Δ (2 * d + 2) := by
          have hb : rcBotBit .D (2 * d + 2 + 1) (S (2 * d + 2)) r = 0 := by
            rw [rcBotBit, ite_eq_right (by omega)]
          dsimp only [Δ]; rw [hb]; omega
        rw [hzero, show 2 * (d + 1) = 2 * d + 2 by omega]
        refine ⟨by omega, fun _ ↦ by omega⟩
      · rcases hpair_Δ d with hnn | ⟨hm1, hbound⟩
        · refine ⟨by omega, fun hsum ↦ by omega⟩
        · refine ⟨by omega, fun _ ↦ hbound⟩
  have htotal : 0 ≤ ∑ j ∈ Finset.range m, Δ j := by
    rcases Nat.even_or_odd m with hm_even | hm_odd
    · have hlast_ev : S (m - 1) % 2 = 0 := hlast hm_even
      obtain ⟨d, hd⟩ := hm_even
      have hlast_Δ : Δ (m - 1) = -(if 2 * r + 2 ≤ S (m - 1) then 1 else 0) := by
        have hmc : colOffsetParity .D (m - 1 + 1) = 0 := by
          simp only [colOffsetParity_D]; omega
        have ht : rcTopBit .D (m - 1 + 1) (S (m - 1)) r = 0 := by
          rw [rcTopBit, hmc, ite_eq_right (by omega)]
        have hb : rcBotBit .D (m - 1 + 1) (S (m - 1)) r =
            if 2 * r + 2 ≤ S (m - 1) then 1 else 0 := by
          rw [rcBotBit, hmc]
          split_ifs <;> omega
        dsimp only [Δ]; rw [ht, hb]; split_ifs <;> omega
      rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ]
      have h1 := hind (d - 1) (by omega)
      rw [show 1 + 2 * (d - 1) = m - 1 by omega, show 2 * (d - 1) = m - 2 by omega] at h1
      have hle_last : S (m - 1) ≤ S (m - 2) := hanti (by omega)
      by_cases hz : ∑ j ∈ Finset.range (m - 1), Δ j = 0
      · have hs := h1.2 hz
        rw [hlast_Δ, ite_eq_right (by omega)]
        omega
      · have := h1.1
        rw [hlast_Δ]
        split_ifs <;> omega
    · obtain ⟨d, hd⟩ := hm_odd
      rw [show m = 1 + 2 * d by omega]
      exact (hind d (by omega)).1
  have hsum_eq : ∑ j ∈ Finset.range m, Δ j =
      ((∑ j ∈ Finset.range m, rcTopBit .D (j + 1) (S j) r : ℕ) : ℤ) -
        ((∑ j ∈ Finset.range m, rcBotBit .D (j + 1) (S j) r : ℕ) : ℤ) := by
    simp only [Δ, Finset.sum_sub_distrib, Nat.cast_sum]
  omega

/-- **Dual inequality in type $B_n$**: for a rigid (in fact, any orthogonal no-gaps) partition
`ν` of `2 * n + 1`, `(symbolB ν).top` has length `(symbolB ν).bot.length + 1`, its leading entry
`(symbolB ν).top[0]` vanishes, and `(symbolB ν).top[j + 1] ≤ (symbolB ν).bot[j]` (corresponding
to `α_i ≤ β_{i - 1}` for `i ≥ 2`) for all `j < (symbolB ν).bot.length`. -/
theorem prop_Dual_B {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB) :
    (symbolB ν).top.length = (symbolB ν).bot.length + 1 ∧
      (∀ (h0 : 0 < (symbolB ν).top.length), (symbolB ν).top[0]'h0 = 0) ∧
      ∀ (j : ℕ) (hj : j < (symbolB ν).bot.length),
        (symbolB ν).top[j + 1]'(by
          have hlen := symbolB_length hν.1
          obtain ⟨k, hk⟩ := odd_length_of_isEvenPartEvenMult hν.1
          rw [hk] at hlen
          omega) ≤ (symbolB ν).bot[j]'hj := by
  have hlen := symbolB_length hν.1
  have hodd_len := odd_length_of_isEvenPartEvenMult hν.1
  have hlen_top_eq : (symbolB ν).top.length = (symbolB ν).bot.length + 1 := by
    obtain ⟨k, hk⟩ := hodd_len
    omega
  obtain ⟨hodd0, hpairB, hlastB⟩ := prop_Pb hν.1
  have hsym := symbolB_eq_closedSymbol hν.1
  have hrev_le : ∀ r : ℕ,
      (symbolB ν).top.reverse.getD r 0 ≤ (symbolB ν).bot.reverse.getD r 0 := by
    intro r
    rw [hsym, (closedSymbol_reverse_getD .B ν r).1, (closedSymbol_reverse_getD .B ν r).2]
    set m := (ν.parts.sort (· ≥ ·)).getD 0 0
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have hnil : ν.parts.sort (· ≥ ·) = [] := by
        cases hl : ν.parts.sort (· ≥ ·) with
        | nil => rfl
        | cons a t =>
          have ha : 0 < a := ν.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (by rw [hl]; simp))
          simp [m, hl] at hm0
          omega
      have hsum := ν.sum_sort_parts
      rw [hnil, List.sum_nil] at hsum
      omega
    exact dual_B_tail_diff (conjRowLen ν) m r hm_pos hodd0 (conjRowLen_antitone ν) hpairB
      (fun hev ↦ Nat.even_iff.mp (hlastB hm_pos hev))
      (fun j₁ j₂ hj12 hj2 ↦ no_gaps_strictAnti_conj hν.2.1 hj12 hj2)
  refine ⟨hlen_top_eq, ?_, ?_⟩
  · intro h0
    have hbot0 := hrev_le ((symbolB ν).top.length - 1)
    have hlen_rev : (symbolB ν).top.reverse.length = (symbolB ν).top.length := by simp
    have hget_top : (symbolB ν).top.reverse.getD ((symbolB ν).top.length - 1) 0 =
        (symbolB ν).top[0]'h0 := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_reverse]
      congr 1
      omega
    have hget_bot : (symbolB ν).bot.reverse.getD ((symbolB ν).top.length - 1) 0 = 0 :=
      List.getD_eq_default _ _ (by simp; omega)
    omega
  · intro j hj
    set r := (symbolB ν).bot.length - 1 - j
    have hr_bot := hrev_le r
    have hget_top : (symbolB ν).top.reverse.getD r 0 =
        (symbolB ν).top[j + 1]'(by omega) := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_reverse]
      congr 1
      omega
    have hget_bot : (symbolB ν).bot.reverse.getD r 0 = (symbolB ν).bot[j]'hj := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_reverse]
      congr 1
      omega
    omega

/-- **Dual inequality in type $C_n$, even columns**: when `μ` of `2 * n` has only even columns,
`(symbolC μ).top[j] ≤ (symbolC μ).bot[j]` (`α_i ≤ β_i`) for all `j`. -/
theorem prop_Dual_C_even {n : ℕ} {μ : (2 * n).Partition} (hμ : HasOnlyEvenCols μ) :
    (symbolC μ).top.length = (symbolC μ).bot.length ∧
      ∀ (j : ℕ) (hj : j < (symbolC μ).top.length),
        (symbolC μ).top[j]'hj ≤
          (symbolC μ).bot[j]'(by
            have hodd : μ.IsOddPartEvenMult := fun k _ ↦
              (hasOnlyEvenCols_iff_forall_count_even μ).mp hμ k
            have hl := symbolC_length hodd
            omega) := by
  have hodd : μ.IsOddPartEvenMult := fun k _ ↦
    (hasOnlyEvenCols_iff_forall_count_even μ).mp hμ k
  have hl := symbolC_length hodd
  have hsym := symbolC_eq_closedSymbol hodd
  refine ⟨by omega, fun j hj ↦ ?_⟩
  set r := (symbolC μ).top.length - 1 - j
  have hrev_le : (symbolC μ).top.reverse.getD r 0 ≤ (symbolC μ).bot.reverse.getD r 0 := by
    rw [hsym, (closedSymbol_reverse_getD .C μ r).1, (closedSymbol_reverse_getD .C μ r).2]
    set m := (μ.parts.sort (· ≥ ·)).getD 0 0
    have hind : ∀ k : ℕ,
        ∑ i ∈ Finset.range (2 * k), rcTopBit .C (i + 1) (conjRowLen μ i) r ≤
          ∑ i ∈ Finset.range (2 * k), rcBotBit .C (i + 1) (conjRowLen μ i) r := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show 2 * (k + 1) = (2 * k) + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        have he1 : conjRowLen μ (2 * k) % 2 = 0 := Nat.even_iff.mp (hμ (2 * k))
        have he2 : conjRowLen μ (2 * k + 1) % 2 = 0 := Nat.even_iff.mp (hμ (2 * k + 1))
        have hanti : conjRowLen μ (2 * k + 1) ≤ conjRowLen μ (2 * k) :=
          conjRowLen_antitone μ (by omega)
        have hstep :
            rcTopBit .C (2 * k + 1) (conjRowLen μ (2 * k)) r +
              rcTopBit .C (2 * k + 1 + 1) (conjRowLen μ (2 * k + 1)) r ≤
            rcBotBit .C (2 * k + 1) (conjRowLen μ (2 * k)) r +
              rcBotBit .C (2 * k + 1 + 1) (conjRowLen μ (2 * k + 1)) r := by
          simp only [rcTopBit, rcBotBit, colOffsetParity_C]
          have hc1 : (2 * k + 1 + 1) % 2 = 0 := by omega
          have hc2 : (2 * k + 1 + 1 + 1) % 2 = 1 := by omega
          simp only [hc1, hc2]
          split_ifs <;> omega
        omega
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hm_eq : m = 2 * k := by omega
      change ∑ j ∈ Finset.range m, rcTopBit .C (j + 1) (conjRowLen μ j) r ≤
        ∑ j ∈ Finset.range m, rcBotBit .C (j + 1) (conjRowLen μ j) r
      rw [hm_eq]
      exact hind k
    · have hm_eq : m = 2 * k + 1 := by omega
      change ∑ j ∈ Finset.range m, rcTopBit .C (j + 1) (conjRowLen μ j) r ≤
        ∑ j ∈ Finset.range m, rcBotBit .C (j + 1) (conjRowLen μ j) r
      rw [hm_eq, Finset.sum_range_succ, Finset.sum_range_succ]
      have hlast : rcTopBit .C (2 * k + 1) (conjRowLen μ (2 * k)) r ≤
          rcBotBit .C (2 * k + 1) (conjRowLen μ (2 * k)) r := by
        have he : conjRowLen μ (2 * k) % 2 = 0 := Nat.even_iff.mp (hμ (2 * k))
        simp only [rcTopBit, rcBotBit, colOffsetParity_C]
        have hc : (2 * k + 1 + 1) % 2 = 0 := by omega
        simp only [hc]
        rw [ite_eq_right (by omega)]
        exact Nat.zero_le _
      exact add_le_add (hind k) hlast
  have hget_top : (symbolC μ).top.reverse.getD r 0 = (symbolC μ).top[j]'hj := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_reverse]
    congr 1; omega
  have hget_bot : (symbolC μ).bot.reverse.getD r 0 = (symbolC μ).bot[j]'(by omega) := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_reverse]
    congr 1; omega
  omega

/-- **Dual inequality in type $C_n$, odd columns**: when a symplectic partition `μ` of `2 * n`
has only odd columns, `(symbolC μ).bot[j] ≤ (symbolC μ).top[j]` (`α_i ≥ β_i`) for all `j`. -/
theorem prop_Dual_C_odd {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsOddPartEvenMult)
    (hodd : HasOnlyOddCols μ) :
    (symbolC μ).top.length = (symbolC μ).bot.length ∧
      ∀ (j : ℕ) (hj : j < (symbolC μ).top.length),
        (symbolC μ).bot[j]'(by have := symbolC_length hμ; omega) ≤ (symbolC μ).top[j]'hj := by
  have hl := symbolC_length hμ
  have hsym := symbolC_eq_closedSymbol hμ
  obtain ⟨_, hlastC⟩ := prop_Pc hμ
  set m := (μ.parts.sort (· ≥ ·)).getD 0 0
  have hm_even : Even m := by
    by_contra hm_odd
    have hm_odd' : Odd m := Nat.not_even_iff_odd.mp hm_odd
    have hm_pos : 1 ≤ m := by
      obtain ⟨k, hk⟩ := hm_odd'
      omega
    have hev := hlastC hm_odd'
    have hodd_last := hodd (m - 1) (by omega)
    exact (Nat.not_even_iff_odd.mpr hodd_last) hev
  refine ⟨by omega, fun j hj ↦ ?_⟩
  set r := (symbolC μ).top.length - 1 - j
  have hrev_le : (symbolC μ).bot.reverse.getD r 0 ≤ (symbolC μ).top.reverse.getD r 0 := by
    rw [hsym, (closedSymbol_reverse_getD .C μ r).1, (closedSymbol_reverse_getD .C μ r).2]
    obtain ⟨k, hk⟩ := hm_even
    have hm_eq : m = 2 * k := by omega
    rw [show (μ.parts.sort (· ≥ ·)).getD 0 0 = 2 * k from hm_eq]
    have hind : ∀ p : ℕ, 2 * p ≤ m →
        ∑ i ∈ Finset.range (2 * p), rcBotBit .C (i + 1) (conjRowLen μ i) r ≤
          ∑ i ∈ Finset.range (2 * p), rcTopBit .C (i + 1) (conjRowLen μ i) r := by
      intro p hp
      induction p with
      | zero => simp
      | succ p ih =>
        rw [show 2 * (p + 1) = (2 * p) + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        have ho1 : conjRowLen μ (2 * p) % 2 = 1 := Nat.odd_iff.mp (hodd (2 * p) (by omega))
        have ho2 : conjRowLen μ (2 * p + 1) % 2 = 1 :=
          Nat.odd_iff.mp (hodd (2 * p + 1) (by omega))
        have hanti : conjRowLen μ (2 * p + 1) ≤ conjRowLen μ (2 * p) :=
          conjRowLen_antitone μ (by omega)
        have hstep :
            rcBotBit .C (2 * p + 1) (conjRowLen μ (2 * p)) r +
              rcBotBit .C (2 * p + 1 + 1) (conjRowLen μ (2 * p + 1)) r ≤
            rcTopBit .C (2 * p + 1) (conjRowLen μ (2 * p)) r +
              rcTopBit .C (2 * p + 1 + 1) (conjRowLen μ (2 * p + 1)) r := by
          simp only [rcTopBit, rcBotBit, colOffsetParity_C]
          have hc1 : (2 * p + 1 + 1) % 2 = 0 := by omega
          have hc2 : (2 * p + 1 + 1 + 1) % 2 = 1 := by omega
          simp only [hc1, hc2]
          split_ifs <;> omega
        have hih := ih (by omega)
        omega
    exact hind k (by omega)
  have hget_top : (symbolC μ).top.reverse.getD r 0 = (symbolC μ).top[j]'hj := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_reverse]
    congr 1; omega
  have hget_bot : (symbolC μ).bot.reverse.getD r 0 = (symbolC μ).bot[j]'(by omega) := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_reverse]
    congr 1; omega
  omega

/-- **Dual inequality in type $D_n$**: for any orthogonal (and hence any rigid) partition `μ` of
`2 * n`, `(symbolD μ).bot` has length `(symbolD μ).top.length + 1`, and
`(symbolD μ).bot[j + 1] ≤ (symbolD μ).top[j]` (`α_i ≥ β_{i + 1}`) for all
`j < (symbolD μ).top.length`. -/
theorem prop_Dual_D {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsEvenPartEvenMult) :
    (symbolD μ).bot.length = (symbolD μ).top.length + 1 ∧
      ∀ (j : ℕ) (hj : j < (symbolD μ).top.length),
        (symbolD μ).bot[j + 1]'(by have := symbolD_length hμ; omega) ≤
          (symbolD μ).top[j]'hj := by
  have hl := symbolD_length hμ
  have hev_len := even_length_of_isEvenPartEvenMult hμ
  have hlen_bot_eq : (symbolD μ).bot.length = (symbolD μ).top.length + 1 := by
    obtain ⟨k, hk⟩ := hev_len
    omega
  obtain ⟨hev0, hpairD, hlastD⟩ := prop_Pd hμ
  have hsym := symbolD_eq_closedSymbol hμ
  refine ⟨hlen_bot_eq, fun j hj ↦ ?_⟩
  set r := (symbolD μ).top.length - 1 - j
  set m := (μ.parts.sort (· ≥ ·)).getD 0 0
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hnil : μ.parts.sort (· ≥ ·) = [] := by
      cases hl' : μ.parts.sort (· ≥ ·) with
      | nil => rfl
      | cons a t =>
        have ha : 0 < a := μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (by rw [hl']; simp))
        simp [m, hl'] at hm0
        omega
    rw [symbolD_def, symbolOfSeries_def, paddedParts_D, hnil] at hj
    simp only [List.nil_append, rawSymbol_top, rawAlpha_def, rawOdds_def,
      shiftedSeq_cons, shiftedSeq_nil] at hj
    contradiction
  have hr_bound : 2 * r + 2 ≤ conjRowLen μ 0 := by
    rw [conjRowLen_zero]
    obtain ⟨k, hk⟩ := hev_len
    omega
  have hrev_le : (symbolD μ).bot.reverse.getD r 0 ≤ (symbolD μ).top.reverse.getD r 0 := by
    rw [hsym, (closedSymbol_reverse_getD .D μ r).1, (closedSymbol_reverse_getD .D μ r).2]
    exact dual_D_tail_diff (conjRowLen μ) m r hm_pos hev0 (conjRowLen_antitone μ)
      hpairD (fun hev ↦ Nat.even_iff.mp (hlastD hm_pos hev)) hr_bound
  have hget_top : (symbolD μ).top.reverse.getD r 0 = (symbolD μ).top[j]'hj := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_reverse]
    congr 1; omega
  have hget_bot : (symbolD μ).bot.reverse.getD r 0 = (symbolD μ).bot[j + 1]'(by omega) := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_reverse]
    congr 1; omega
  omega

/-- Non-rigid orthogonal type-$B_8$ partition `[5, 4, 4, 2, 2]` (total `17 = 2 * 8 + 1`)
demonstrating sharpness of the rigidity/no-gaps requirement in the type-$B_n$ dual inequality. -/
def exampleB8NonRigidPart : (2 * 8 + 1).Partition :=
  ofList [5, 4, 4, 2, 2] rfl

theorem exampleB8NonRigidPart_def :
    exampleB8NonRigidPart = ofList [5, 4, 4, 2, 2] rfl := rfl

private lemma sort_exampleB8NonRigidPart :
    exampleB8NonRigidPart.parts.sort (· ≥ ·) = [5, 4, 4, 2, 2] := by
  change (ofList [5, 4, 4, 2, 2] _).parts.sort (· ≥ ·) = _
  exact sort_ofList_of_sortedGE_pos _ (by decide) (by decide) _

/-- `exampleB8NonRigidPart` (`[5, 4, 4, 2, 2]`) lies in the orthogonal class $\mathcal{P}_1(17)$
of type $B_8$. -/
theorem exampleB8NonRigidPart_isEvenPartEvenMult :
    exampleB8NonRigidPart.IsEvenPartEvenMult := by
  have hparts : exampleB8NonRigidPart.parts = ([5, 4, 4, 2, 2] : Multiset ℕ) := by
    change (ofList [5, 4, 4, 2, 2] _).parts = _
    exact ofList_parts_of_pos _ (by decide) _
  intro k hk
  rw [hparts]
  rcases le_or_gt k 5 with hle | hgt
  · interval_cases k <;> first | decide | exact absurd hk (by decide)
  · rw [Multiset.count_eq_zero.mpr (by simp; omega)]
    exact Even.zero

/-- `exampleB8NonRigidPart` (`[5, 4, 4, 2, 2]`) is not rigid of type $B_8$ (it has gaps). -/
theorem exampleB8NonRigidPart_not_isRigidTypeB :
    ¬ exampleB8NonRigidPart.IsRigidTypeB := by
  intro hrig
  have h2 := hrig.2.1 2
  rw [sort_exampleB8NonRigidPart] at h2
  simp at h2

/-- Exact symbol of `[5, 4, 4, 2, 2]` and explicit violation of `α₂ ≤ β₁` (`2 > 1`). -/
theorem exampleB8NonRigidPart_violates_dual :
    symbolB exampleB8NonRigidPart = ⟨[1, 2, 2], [1, 2]⟩ ∧
      ¬ ((symbolB exampleB8NonRigidPart).top[1]'(by
          rw [symbolB_def, symbolOfSeries_def, paddedParts_B, sort_exampleB8NonRigidPart]
          decide) ≤
        (symbolB exampleB8NonRigidPart).bot[0]'(by
          rw [symbolB_def, symbolOfSeries_def, paddedParts_B, sort_exampleB8NonRigidPart]
          decide)) := by
  have hsym : symbolB exampleB8NonRigidPart = ⟨[1, 2, 2], [1, 2]⟩ := by
    rw [symbolB_def, symbolOfSeries_def, paddedParts_B, sort_exampleB8NonRigidPart]
    decide
  refine ⟨hsym, ?_⟩
  simp only [hsym, List.getElem_cons_succ, List.getElem_cons_zero]
  decide

end Papers.arxiv_1708_07084
