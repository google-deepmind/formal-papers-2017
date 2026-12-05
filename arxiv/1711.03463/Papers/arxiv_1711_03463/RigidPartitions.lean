/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RepresentationTheory.NilpotentOrbit.DegreeSeesaw

/-!
# Type-$D_n$ Rigid Partitions, Conjugate-Row Sequences, and Partwise Addition

This module defines Collingwood–McGovern rigid and rigid-special partitions in type $D_n$
($\mathfrak{so}_{2n}$), computable `Decidable` instances across classical types $B_n$, $C_n$, and
$D_n$, the conjugate-row sequence API (`conjRows`, `conjRow`, `ofConjRows`), and partwise partition
addition (`partwiseAdd`) via multiset union of conjugate rows, supporting Section 2.1 of
Chuanzhong Li and Bao Shou, *Rigid Surface Operator and Symbol Invariant of Partitions*
(`arXiv:1711.03463v3`).

## Main declarations

- `Papers.arxiv_1711_03463.IsRigidTypeD`, `Papers.arxiv_1711_03463.IsRigidSpecialTypeD`
- `Papers.arxiv_1711_03463.conjRows`, `Papers.arxiv_1711_03463.conjRow`,
  `Papers.arxiv_1711_03463.ofConjRows`
- `Papers.arxiv_1711_03463.partwiseAdd`, `Papers.arxiv_1711_03463.partwiseAdd_sort_getD`

## Source correspondence

- `arXiv:1711.03463v3` (`Rigid_surface_operators_and_Symbol_Invariant_of_Partitions.tex`):
  - Section 2.1 (L339–368) ↔ `IsRigidTypeD`, `conjRows`, `conjRow`, `ofConjRows`, `partwiseAdd`
-/

public section

open Nat.Partition

namespace Papers.arxiv_1711_03463

/-! ### Internal helpers on sorted lists and partition counts -/

private lemma getD_eq_getElem_rtd {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD, hi]

private lemma getD_eq_zero_of_le_rtd {l : List ℕ} {i : ℕ} (hi : l.length ≤ i) :
    l.getD i 0 = 0 := by
  simp [List.getD, List.getElem?_eq_none hi]

private lemma getD_sort_anti_rtd {N : ℕ} (μ : N.Partition) :
    Antitone (fun i : ℕ ↦ (μ.parts.sort (· ≥ ·)).getD i 0) := by
  intro i j hij
  dsimp only
  rw [← YoungDiagram.rowLen_ofPartition, ← YoungDiagram.rowLen_ofPartition]
  exact (YoungDiagram.ofPartition μ).rowLen_anti i j hij

private lemma count_eq_zero_of_gt_rtd {N : ℕ} (μ : N.Partition) {a : ℕ} (ha : N < a) :
    μ.parts.count a = 0 := by
  rw [Multiset.count_eq_zero]
  intro hmem
  have hle : a ≤ μ.parts.sum := Multiset.le_sum_of_mem hmem
  rw [μ.parts_sum] at hle
  omega

private lemma getD_sort_eq_card_conjugate_filter {N : ℕ} (μ : N.Partition) (i : ℕ) :
    (μ.parts.sort (· ≥ ·)).getD i 0 = (μ.conjugate.parts.filter (i < ·)).card := by
  rw [← YoungDiagram.colLen_ofPartition μ.conjugate i, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.colLen_transpose, YoungDiagram.rowLen_ofPartition]

private lemma filter_ne_zero_getD_of_sortedGE_rtd {l : List ℕ} (hsort : l.SortedGE) (i : ℕ) :
    (l.filter (· ≠ 0)).getD i 0 = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a t ih =>
    have ht : t.SortedGE := hsort.pairwise.tail.sortedGE
    by_cases ha : a = 0
    · subst ha
      have ht0 : t.filter (· ≠ 0) = [] := List.filter_eq_nil_iff.mpr fun x hx ↦ by
        have hle := (List.pairwise_cons.mp hsort.pairwise).1 x hx
        simp [Nat.eq_zero_of_le_zero hle]
      rw [List.filter_cons_of_neg (by simp), ht0]
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.getD_nil, List.getD_cons_succ]
        rw [← ih ht i, ht0]
        simp
    · rw [List.filter_cons_of_pos (by simpa using ha)]
      cases i with
      | zero => simp
      | succ i => exact ih ht i

/-! ### 1. Type-$D_n$ rigid and rigid-special partitions and computable `Decidable` instances -/

/-- A partition `μ` of `2 * n` is **rigid of type $D_n$** if every even part occurs with even
multiplicity (`μ.IsEvenPartEvenMult`), consecutive sorted parts differ by at most `1` (including
the smallest positive part against the trailing zero), and no odd part occurs with multiplicity
`2`. -/
@[expose] def IsRigidTypeD {n : ℕ} (μ : (2 * n).Partition) : Prop :=
  μ.IsEvenPartEvenMult ∧
    (∀ i : ℕ, (μ.parts.sort (· ≥ ·)).getD i 0 ≤ (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1) ∧
    (∀ a : ℕ, Odd a → μ.parts.count a ≠ 2)

@[simp, grind =]
theorem isRigidTypeD_def {n : ℕ} (μ : (2 * n).Partition) :
    IsRigidTypeD μ ↔
      μ.IsEvenPartEvenMult ∧
        (∀ i : ℕ, (μ.parts.sort (· ≥ ·)).getD i 0 ≤ (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1) ∧
        (∀ a : ℕ, Odd a → μ.parts.count a ≠ 2) :=
  Iff.rfl

/-- A partition `μ` of `2 * n` is **rigid special of type $D_n$** if it is both rigid of type
$D_n$ and special of type $D_n$. -/
@[expose] def IsRigidSpecialTypeD {n : ℕ} (μ : (2 * n).Partition) : Prop :=
  IsRigidTypeD μ ∧ μ.IsSpecialTypeD

@[simp, grind =]
theorem isRigidSpecialTypeD_def {n : ℕ} (μ : (2 * n).Partition) :
    IsRigidSpecialTypeD μ ↔ IsRigidTypeD μ ∧ μ.IsSpecialTypeD :=
  Iff.rfl

/-- Bounded `Fin (N + 1)` characterization of the gapless condition on the sorted parts of a
partition `μ` of `N`. -/
theorem noGaps_iff_forall_fin {N : ℕ} (μ : N.Partition) :
    (∀ i : ℕ, (μ.parts.sort (· ≥ ·)).getD i 0 ≤ (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1) ↔
      ∀ i : Fin (N + 1),
        (μ.parts.sort (· ≥ ·)).getD (i : ℕ) 0 ≤
          (μ.parts.sort (· ≥ ·)).getD ((i : ℕ) + 1) 0 + 1 := by
  refine ⟨fun h i ↦ h i, fun h i ↦ ?_⟩
  rcases le_or_gt i N with hle | hgt
  · exact h ⟨i, Nat.lt_succ_of_le hle⟩
  · have hlen : (μ.parts.sort (· ≥ ·)).length ≤ i := by
      rw [Multiset.length_sort]
      exact (card_parts_le μ).trans hgt.le
    rw [getD_eq_zero_of_le_rtd hlen]
    exact Nat.zero_le _

/-- Bounded `Fin (N + 1)` characterization of the condition that no odd part of `μ` has
multiplicity `2`. -/
theorem forall_odd_count_ne_two_iff_forall_fin {N : ℕ} (μ : N.Partition) :
    (∀ a : ℕ, Odd a → μ.parts.count a ≠ 2) ↔
      ∀ a : Fin (N + 1), Odd (a : ℕ) → μ.parts.count (a : ℕ) ≠ 2 := by
  refine ⟨fun h a ha ↦ h a ha, fun h a ha ↦ ?_⟩
  rcases le_or_gt a N with hle | hgt
  · exact h ⟨a, Nat.lt_succ_of_le hle⟩ ha
  · rw [count_eq_zero_of_gt_rtd μ hgt]
    decide

/-- Bounded `Fin (N + 1)` characterization of the condition that no even part of `μ` has
multiplicity `2`. -/
theorem forall_even_count_ne_two_iff_forall_fin {N : ℕ} (μ : N.Partition) :
    (∀ a : ℕ, Even a → μ.parts.count a ≠ 2) ↔
      ∀ a : Fin (N + 1), Even (a : ℕ) → μ.parts.count (a : ℕ) ≠ 2 := by
  refine ⟨fun h a ha ↦ h a ha, fun h a ha ↦ ?_⟩
  rcases le_or_gt a N with hle | hgt
  · exact h ⟨a, Nat.lt_succ_of_le hle⟩ ha
  · rw [count_eq_zero_of_gt_rtd μ hgt]
    decide

/-- Computable `Decidable` instance for `IsSpecialTypeD`. -/
scoped instance instDecidableIsSpecialTypeD {n : ℕ} (μ : (2 * n).Partition) :
    Decidable μ.IsSpecialTypeD :=
  decidable_of_iff _ (isSpecialTypeD_def μ).symm

/-- Computable `Decidable` instance for `IsRigidTypeB`. -/
scoped instance instDecidableIsRigidTypeB {n : ℕ} (ν : (2 * n + 1).Partition) :
    Decidable ν.IsRigidTypeB :=
  decidable_of_iff
    (ν.IsEvenPartEvenMult ∧
      (∀ i : Fin (2 * n + 1 + 1),
        (ν.parts.sort (· ≥ ·)).getD (i : ℕ) 0 ≤
          (ν.parts.sort (· ≥ ·)).getD ((i : ℕ) + 1) 0 + 1) ∧
      (∀ a : Fin (2 * n + 1 + 1), Odd (a : ℕ) → ν.parts.count (a : ℕ) ≠ 2))
    (by
      rw [isRigidTypeB_def, noGaps_iff_forall_fin, forall_odd_count_ne_two_iff_forall_fin])

/-- Computable `Decidable` instance for `IsRigidTypeC`. -/
scoped instance instDecidableIsRigidTypeC {n : ℕ} (μ : (2 * n).Partition) :
    Decidable μ.IsRigidTypeC :=
  decidable_of_iff
    (μ.IsOddPartEvenMult ∧
      (∀ i : Fin (2 * n + 1),
        (μ.parts.sort (· ≥ ·)).getD (i : ℕ) 0 ≤
          (μ.parts.sort (· ≥ ·)).getD ((i : ℕ) + 1) 0 + 1) ∧
      (∀ a : Fin (2 * n + 1), Even (a : ℕ) → μ.parts.count (a : ℕ) ≠ 2))
    (by
      rw [isRigidTypeC_def, noGaps_iff_forall_fin, forall_even_count_ne_two_iff_forall_fin])

/-- Computable `Decidable` instance for `IsRigidTypeD`. -/
scoped instance instDecidableIsRigidTypeD {n : ℕ} (μ : (2 * n).Partition) :
    Decidable (IsRigidTypeD μ) :=
  decidable_of_iff
    (μ.IsEvenPartEvenMult ∧
      (∀ i : Fin (2 * n + 1),
        (μ.parts.sort (· ≥ ·)).getD (i : ℕ) 0 ≤
          (μ.parts.sort (· ≥ ·)).getD ((i : ℕ) + 1) 0 + 1) ∧
      (∀ a : Fin (2 * n + 1), Odd (a : ℕ) → μ.parts.count (a : ℕ) ≠ 2))
    (by
      rw [isRigidTypeD_def, noGaps_iff_forall_fin, forall_odd_count_ne_two_iff_forall_fin])

/-- Computable `Decidable` instance for `IsRigidSpecialTypeB`. -/
scoped instance instDecidableIsRigidSpecialTypeB {n : ℕ} (ν : (2 * n + 1).Partition) :
    Decidable ν.IsRigidSpecialTypeB :=
  decidable_of_iff _ (isRigidSpecialTypeB_def ν).symm

/-- Computable `Decidable` instance for `IsRigidSpecialTypeC`. -/
scoped instance instDecidableIsRigidSpecialTypeC {n : ℕ} (μ : (2 * n).Partition) :
    Decidable μ.IsRigidSpecialTypeC :=
  decidable_of_iff _ (isRigidSpecialTypeC_def μ).symm

/-- Computable `Decidable` instance for `IsRigidSpecialTypeD`. -/
scoped instance instDecidableIsRigidSpecialTypeD {n : ℕ} (μ : (2 * n).Partition) :
    Decidable (IsRigidSpecialTypeD μ) :=
  decidable_of_iff _ (isRigidSpecialTypeD_def μ).symm

/-! ### 2. Conjugate-row API (`conjRows`, `conjRow`, `ofConjRows`) -/

/-- The decreasingly sorted list of positive row lengths of the conjugate partition `μ.conjugate`
(equivalently, the positive column lengths of the Young diagram of `μ`). -/
@[expose] def conjRows {N : ℕ} (μ : N.Partition) : List ℕ :=
  μ.conjugate.parts.sort (· ≥ ·)

theorem conjRows_def {N : ℕ} (μ : N.Partition) :
    conjRows μ = μ.conjugate.parts.sort (· ≥ ·) :=
  rfl

/-- The `i`-th conjugate row length (`0`-indexed, padded with `0` for `i ≥ (conjRows μ).length`)
of a partition `μ`. -/
@[expose] def conjRow {N : ℕ} (μ : N.Partition) (i : ℕ) : ℕ :=
  (conjRows μ).getD i 0

theorem conjRow_def {N : ℕ} (μ : N.Partition) (i : ℕ) :
    conjRow μ i = (conjRows μ).getD i 0 :=
  rfl

/-- The conjugate-row list `conjRows μ` is weakly decreasing (`SortedGE`). -/
theorem conjRows_sortedGE {N : ℕ} (μ : N.Partition) : (conjRows μ).SortedGE :=
  (Multiset.pairwise_sort μ.conjugate.parts (· ≥ ·)).sortedGE

/-- Every entry of `conjRows μ` is strictly positive. -/
theorem conjRows_pos {N : ℕ} (μ : N.Partition) {x : ℕ} (hx : x ∈ conjRows μ) : 0 < x :=
  μ.conjugate.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)

/-- The entries of `conjRows μ` sum to `N`. -/
@[simp, grind =]
theorem conjRows_sum {N : ℕ} (μ : N.Partition) : (conjRows μ).sum = N :=
  sum_sort_parts μ.conjugate

/-- The conjugate-row list `conjRows μ` is empty if and only if `N = 0`. -/
@[simp, grind =]
theorem conjRows_eq_nil_iff {N : ℕ} {μ : N.Partition} : conjRows μ = [] ↔ N = 0 := by
  constructor
  · intro h
    have hs := conjRows_sum μ
    rw [h, List.sum_nil] at hs
    exact hs.symm
  · rintro rfl
    cases h : conjRows μ with
    | nil => rfl
    | cons a t =>
      have ha : 0 < a := conjRows_pos μ (by rw [h]; exact List.mem_cons_self)
      have hs := conjRows_sum μ
      rw [h, List.sum_cons] at hs
      omega

/-- Every partition of an odd integer `2 * n + 1` has at least one positive conjugate row. -/
@[simp]
theorem length_conjRows_pos_odd {n : ℕ} (ν : (2 * n + 1).Partition) :
    0 < (conjRows ν).length :=
  List.length_pos_iff.mpr (by simp)

/-- For `i < (conjRows μ).length`, `conjRow μ i` agrees with `(conjRows μ)[i]`. -/
theorem conjRow_eq_getElem {N : ℕ} (μ : N.Partition) {i : ℕ} (hi : i < (conjRows μ).length) :
    conjRow μ i = (conjRows μ)[i] :=
  getD_eq_getElem_rtd hi

/-- For `(conjRows μ).length ≤ i`, `conjRow μ i = 0`. -/
theorem conjRow_eq_zero_of_le {N : ℕ} (μ : N.Partition) {i : ℕ} (hi : (conjRows μ).length ≤ i) :
    conjRow μ i = 0 :=
  getD_eq_zero_of_le_rtd hi

@[simp, grind =]
theorem conjRow_length {N : ℕ} (μ : N.Partition) : conjRow μ (conjRows μ).length = 0 :=
  conjRow_eq_zero_of_le μ le_rfl

/-- The padded conjugate-row function `conjRow μ` is antitone. -/
theorem conjRow_anti {N : ℕ} (μ : N.Partition) : Antitone (conjRow μ) :=
  getD_sort_anti_rtd μ.conjugate

/-- Young diagram row/column duality: `i < conjRow μ k` if and only if `k` is strictly smaller
than the `i`-th sorted part of `μ`. -/
theorem lt_conjRow_iff {N : ℕ} (μ : N.Partition) (i k : ℕ) :
    i < conjRow μ k ↔ k < (μ.parts.sort (· ≥ ·)).getD i 0 := by
  rw [conjRow_def, conjRows_def, ← YoungDiagram.rowLen_ofPartition,
    ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.mem_transpose, Prod.swap_prod_mk, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.rowLen_ofPartition]

/-- The multiplicity of `k + 1` in `μ` equals the consecutive conjugate-row difference
`conjRow μ k - conjRow μ (k + 1)`. -/
theorem count_succ_eq_conjRow_sub {N : ℕ} (μ : N.Partition) (k : ℕ) :
    μ.parts.count (k + 1) = conjRow μ k - conjRow μ (k + 1) := by
  have h := count_conjugate_succ μ.conjugate k
  rwa [Nat.Partition.conjugate_conjugate] at h

/-- The `i`-th conjugate row length counts the parts of `μ` strictly greater than `i`. -/
theorem conjRow_eq_card_filter_lt {N : ℕ} (μ : N.Partition) (i : ℕ) :
    conjRow μ i = (μ.parts.filter (i < ·)).card := by
  have h := getD_sort_eq_card_conjugate_filter μ.conjugate i
  rwa [Nat.Partition.conjugate_conjugate] at h

/-- The top conjugate row `conjRow μ 0` equals the number of positive parts `μ.parts.card`. -/
@[simp, grind =]
theorem conjRow_zero_eq_card {N : ℕ} (μ : N.Partition) : conjRow μ 0 = μ.parts.card := by
  rw [conjRow_eq_card_filter_lt, filter_pos_parts]

/-- The number of positive conjugate rows `(conjRows μ).length` equals the largest sorted part of
`μ` (or `0` when `N = 0`). -/
theorem length_conjRows_eq_head_sort {N : ℕ} (μ : N.Partition) :
    (conjRows μ).length = (μ.parts.sort (· ≥ ·)).getD 0 0 := by
  rw [conjRows_def, Multiset.length_sort, ← conjRow_zero_eq_card μ.conjugate,
    conjRow_def, conjRows_def, Nat.Partition.conjugate_conjugate]

/-- A partition of `N` is uniquely determined by its conjugate-row list `conjRows`. -/
theorem conjRows_injective {N : ℕ} : Function.Injective (conjRows (N := N)) := by
  intro μ ν h
  have hconj : μ.conjugate = ν.conjugate := sort_parts_injective h
  rw [← Nat.Partition.conjugate_conjugate μ, ← Nat.Partition.conjugate_conjugate ν, hconj]

/-- Construct a partition of `N` whose conjugate has row lengths given by the nonzero entries of
`s`, given `s.sum = N`. -/
@[expose] def ofConjRows {N : ℕ} (s : List ℕ) (hsum : s.sum = N) : N.Partition :=
  (ofList s hsum).conjugate

theorem ofConjRows_def {N : ℕ} (s : List ℕ) (hsum : s.sum = N) :
    ofConjRows s hsum = (ofList s hsum).conjugate :=
  rfl

/-- For a weakly decreasing list `s` summing to `N`, `conjRows (ofConjRows s hsum)` removes
trailing zeros from `s`. -/
theorem conjRows_ofConjRows_filter {N : ℕ} (s : List ℕ) (hsort : s.SortedGE)
    (hsum : s.sum = N) :
    conjRows (ofConjRows s hsum) = s.filter (· ≠ 0) := by
  set s' := s.filter (· ≠ 0)
  have hsum' : s'.sum = N := by
    have hfilt_sum : ∀ l : List ℕ, (l.filter (· ≠ 0)).sum = l.sum := fun l ↦ by
      induction l with
      | nil => rfl
      | cons a t ih =>
        by_cases ha : a = 0
        · subst ha
          rw [List.filter_cons_of_neg (by simp), List.sum_cons, zero_add, ih]
        · rw [List.filter_cons_of_pos (by simpa using ha), List.sum_cons, List.sum_cons, ih]
    exact (hfilt_sum s).trans hsum
  have hpos' : ∀ x ∈ s', 0 < x := fun x hx ↦
    Nat.pos_of_ne_zero (by simpa [s'] using (List.mem_filter.mp hx).2)
  have hsort' : s'.SortedGE := (hsort.pairwise.filter _).sortedGE
  have heq : ofList s hsum = ofList s' hsum' := by
    ext1
    rw [ofList_parts, ofList_parts_of_pos s' hpos' hsum']
  rw [conjRows_def, ofConjRows_def, Nat.Partition.conjugate_conjugate, heq]
  exact sort_ofList_of_sortedGE_pos s' hpos' hsort' hsum'

/-- For a weakly decreasing list `s` of positive integers summing to `N`,
`conjRows (ofConjRows s hsum) = s`. -/
theorem conjRows_ofConjRows_of_pos {N : ℕ} (s : List ℕ) (hpos : ∀ x ∈ s, 0 < x)
    (hsort : s.SortedGE) (hsum : s.sum = N) :
    conjRows (ofConjRows s hsum) = s := by
  rw [conjRows_ofConjRows_filter s hsort hsum]
  exact List.filter_eq_self.mpr fun x hx ↦ by simp [(hpos x hx).ne']

/-- For a weakly decreasing list `s` summing to `N`, the `i`-th conjugate row of
`ofConjRows s hsum` agrees with `s.getD i 0`. -/
theorem conjRow_ofConjRows_of_sortedGE {N : ℕ} (s : List ℕ) (hsort : s.SortedGE)
    (hsum : s.sum = N) (i : ℕ) :
    conjRow (ofConjRows s hsum) i = s.getD i 0 := by
  rw [conjRow_def, conjRows_ofConjRows_filter s hsort hsum,
    filter_ne_zero_getD_of_sortedGE_rtd hsort]

/-- Reconstructing a partition from its conjugate-row list `conjRows μ` recovers `μ`. -/
@[simp, grind =]
theorem ofConjRows_conjRows {N : ℕ} (μ : N.Partition) :
    ofConjRows (conjRows μ) (conjRows_sum μ) = μ := by
  apply conjRows_injective
  exact conjRows_ofConjRows_of_pos (conjRows μ) (fun _ hx ↦ conjRows_pos μ hx)
    (conjRows_sortedGE μ) (conjRows_sum μ)

/-! ### 3. Partwise partition addition (`partwiseAdd`) -/

/-- Partwise sum of two partitions `μ : m.Partition` and `ν : n.Partition`, defined as the
conjugate of the partition whose parts are `μ.conjugate.parts + ν.conjugate.parts`. -/
@[expose] def partwiseAdd {m n : ℕ} (μ : m.Partition) (ν : n.Partition) : (m + n).Partition :=
  (Nat.Partition.ofSums (m + n) (μ.conjugate.parts + ν.conjugate.parts)
    (by rw [Multiset.sum_add, μ.conjugate.parts_sum, ν.conjugate.parts_sum])).conjugate

theorem partwiseAdd_def {m n : ℕ} (μ : m.Partition) (ν : n.Partition) :
    partwiseAdd μ ν =
      (Nat.Partition.ofSums (m + n) (μ.conjugate.parts + ν.conjugate.parts)
        (by rw [Multiset.sum_add, μ.conjugate.parts_sum, ν.conjugate.parts_sum])).conjugate :=
  rfl

/-- The conjugate parts of `partwiseAdd μ ν` are the multiset sum of the conjugate parts of `μ`
and `ν`. -/
theorem conjugate_partwiseAdd_parts {m n : ℕ} (μ : m.Partition) (ν : n.Partition) :
    (partwiseAdd μ ν).conjugate.parts = μ.conjugate.parts + ν.conjugate.parts := by
  rw [partwiseAdd_def, Nat.Partition.conjugate_conjugate]
  simp only [Nat.Partition.ofSums]
  refine Multiset.filter_eq_self.mpr fun x hx ↦ ?_
  rcases Multiset.mem_add.mp hx with hxμ | hxν
  · exact (μ.conjugate.parts_pos hxμ).ne'
  · exact (ν.conjugate.parts_pos hxν).ne'

/-- The conjugate-row list of `partwiseAdd μ ν` is the decreasingly sorted multiset sum of
`μ.conjugate.parts` and `ν.conjugate.parts`. -/
@[simp, grind =]
theorem conjRows_partwiseAdd {m n : ℕ} (μ : m.Partition) (ν : n.Partition) :
    conjRows (partwiseAdd μ ν) = (μ.conjugate.parts + ν.conjugate.parts).sort (· ≥ ·) := by
  rw [conjRows_def, conjugate_partwiseAdd_parts]

/-- Partwise partition addition adds the `0`-indexed sorted parts entrywise at every index `i`. -/
@[grind =]
theorem partwiseAdd_sort_getD {m n : ℕ} (μ : m.Partition) (ν : n.Partition) (i : ℕ) :
    ((partwiseAdd μ ν).parts.sort (· ≥ ·)).getD i 0 =
      (μ.parts.sort (· ≥ ·)).getD i 0 + (ν.parts.sort (· ≥ ·)).getD i 0 := by
  rw [getD_sort_eq_card_conjugate_filter, getD_sort_eq_card_conjugate_filter,
    getD_sort_eq_card_conjugate_filter, conjugate_partwiseAdd_parts, Multiset.filter_add,
    Multiset.card_add]

/-- The number of positive conjugate rows of `partwiseAdd μ ν` is the sum of the conjugate-row
lengths of `μ` and `ν`. -/
@[grind =]
theorem length_conjRows_partwiseAdd {m n : ℕ} (μ : m.Partition) (ν : n.Partition) :
    (conjRows (partwiseAdd μ ν)).length = (conjRows μ).length + (conjRows ν).length := by
  rw [length_conjRows_eq_head_sort, length_conjRows_eq_head_sort,
    length_conjRows_eq_head_sort, partwiseAdd_sort_getD]

/-- Partwise partition addition is commutative on the underlying multisets of parts. -/
theorem partwiseAdd_parts_comm {m n : ℕ} (μ : m.Partition) (ν : n.Partition) :
    (partwiseAdd μ ν).parts = (partwiseAdd ν μ).parts := by
  apply parts_eq_of_count_succ
  intro k
  rw [count_succ_eq_conjRow_sub, count_succ_eq_conjRow_sub]
  have hcr : conjRows (partwiseAdd μ ν) = conjRows (partwiseAdd ν μ) := by
    rw [conjRows_partwiseAdd, conjRows_partwiseAdd, add_comm]
  rw [conjRow_def, conjRow_def, conjRow_def, conjRow_def, hcr]

/-- Partwise partition addition is commutative on conjugate-row lists. -/
theorem conjRows_partwiseAdd_comm {m n : ℕ} (μ : m.Partition) (ν : n.Partition) :
    conjRows (partwiseAdd μ ν) = conjRows (partwiseAdd ν μ) := by
  rw [conjRows_partwiseAdd, conjRows_partwiseAdd, add_comm]


end Papers.arxiv_1711_03463
