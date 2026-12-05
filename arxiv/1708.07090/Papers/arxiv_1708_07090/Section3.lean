/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RepresentationTheory.NilpotentOrbit.Symbol.Blocks
public import PaperLib.RepresentationTheory.NilpotentOrbit.Symbol.Defs
public import PaperLib.RepresentationTheory.NilpotentOrbit.Symbol.Formula
public import PaperLib.RepresentationTheory.NilpotentOrbit.Symbol.Table

/-!
# Section 3: Building-Block Construction and Closed Formulas (`arXiv:1708.07090v1`)

This module formalizes Section 3 of Bao Shou and Qiao Wu,
*Construction of the Symbol Invariant of Partition* (`arXiv:1708.07090v1`,
`Construction_of_the_Symbol_Invariant_of_Patition.tex`,
lines 494–978):

1. **Section 3.1 (Building blocks)**: Rule A (`rule_A`), Rule B (`rule_B`), Extended Rule B for
   $1^{2m}$ (`rule_extended_B`), the combined hook $2 \cdot 1^{2m}$ (`rule_hook_two_ones`), the
   4-row summary table (`section3_building_block_summary_table`), the $2^2$ square rule
   (`rule_square_2_2`, `rule_square_2_2_decompositions`), and the $2^{2r}$ and $(2m)^{2r}$
   rectangle rules (`rule_rectangle_2_2r`, `rule_rectangle_2m_2r`).
2. **Section 3.2 (Type $B_n$)**: the rigid $B_{72}$ example `b72Partition` (`example_B72_symbol`,
   `example_B72_closedFormula`, `b72Partition_partTailCounts`), the pair-block width identity
   `section3_blockWidth_formula`, the repaired closed formula `prop_Ppb_repaired`, and the
   even-length rigid $B_{31}$ example `yb3Partition` (`yb3Partition_partTailCounts`, `remark_Yb3`).
3. **Section 3.3 (Type $C_n$)**: the rigid $C_{61}$ example `c61Partition` (labeled $C_{58}$ in
   the source; `example_C61_symbol`) and the repaired closed formula `prop_Ppc_repaired`.
4. **Section 3.4 (Type $D_n$)**: the first-row decomposition
   (`closedSymbolD_first_row_decomposition`), the repaired closed formula `prop_Ppd_repaired`, and
   the rigid $D_4$ witness `d4Partition` (`example_D4_closedFormula`).

## Main declarations

- **Section 3.1**: `rule_A`, `rule_B`, `rule_extended_B`, `rule_hook_two_ones`,
  `section3_building_block_summary_table`, `rule_square_2_2`, `rule_square_2_2_decompositions`,
  `rule_rectangle_2_2r`, `rule_rectangle_2m_2r`.
- **Section 3.2**: `b72Partition`, `b72Partition_isRigid`, `b72Partition_partTailCounts`,
  `example_B72_symbol`, `example_B72_closedFormula`, `section3_blockWidth_formula`,
  `prop_Ppb_repaired_of_isEvenPartEvenMult`, `prop_Ppb_repaired`, `yb3Partition`,
  `yb3Partition_isRigid`, `yb3Partition_partTailCounts`, `remark_Yb3`.
- **Section 3.3**: `c61Partition`, `c61Partition_isRigid`, `example_C61_symbol`,
  `prop_Ppc_repaired_of_isOddPartEvenMult`, `prop_Ppc_repaired`.
- **Section 3.4**: `closedSymbolD_first_row_decomposition`,
  `prop_Ppd_repaired_of_isEvenPartEvenMult`, `prop_Ppd_repaired`, `d4Partition`,
  `d4Partition_isRigid`, `example_D4_closedFormula`.

## Source correspondence

- `Construction_of_the_Symbol_Invariant_of_Patition.tex`
  (`arXiv:1708.07090v1`, lines 494–978):
  - Section 3.1 (Rule A, Rule B, Eqs. (3.1)–(3.4),
    Summary Table lines 603–616, Eqs. (3.5) and (3.7)): `rule_A`, `rule_B`,
    `rule_extended_B`, `rule_hook_two_ones`, `section3_building_block_summary_table`,
    `rule_square_2_2`, `rule_square_2_2_decompositions`, `rule_rectangle_2_2r`,
    `rule_rectangle_2m_2r`.
  - Section 3.2 (Section 3.2 examples, Eq. (3.18), lines 748/778, Proposition 6):
    `b72Partition`, `b72Partition_partTailCounts`, `example_B72_symbol`,
    `example_B72_closedFormula`, `section3_blockWidth_formula`, `prop_Ppb_repaired`,
    `yb3Partition`, `yb3Partition_partTailCounts`, `remark_Yb3`.
  - Section 3.3 (Example line 838, Proposition 7): `c61Partition`, `example_C61_symbol`,
    `prop_Ppc_repaired`.
  - Section 3.4 (lines 956–976, Proposition 8): `closedSymbolD_first_row_decomposition`,
    `prop_Ppd_repaired`, `d4Partition`, `example_D4_closedFormula`.

## Formalization notes

See `Errata.lean` for counterexamples to the original closed-formula
indexing and boundary offsets (Propositions 6, 7, and 8). Additionally, the
partition `8^4 7^2 6^3 5^4 4^4 3^4 2^4 1^2` in Section 3.3 (line 838) sums to `122 = 2 * 61`
(type $C_{61}$) rather than `116 = 2 * 58`, and the $D_n$ symbol bottom row has length
`L(1) / 2 + 1` rather than `L(1) / 2`.
-/

@[expose] public section

namespace Papers.arxiv_1708_07090

open Nat.Partition

/-! ### Internal helpers on concrete `ofList` partitions -/

private lemma getD_eq_getElem_s3 {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private lemma getD_step_of_lt {l : List ℕ}
    (h : ∀ i : Fin l.length, l.getD i 0 ≤ l.getD (i + 1) 0 + 1) :
    ∀ i : ℕ, l.getD i 0 ≤ l.getD (i + 1) 0 + 1 := by
  intro i
  by_cases hi : i < l.length
  · exact h ⟨i, hi⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi), Option.getD_none]
    exact Nat.zero_le _

private lemma count_coe_ne_two_of_forall {l : List ℕ} (P : ℕ → Prop)
    (h : ∀ a ∈ l, P a → l.count a ≠ 2) :
    ∀ a : ℕ, P a → (l : Multiset ℕ).count a ≠ 2 := by
  intro a ha
  rw [Multiset.coe_count]
  by_cases hm : a ∈ l
  · exact h a hm ha
  · rw [List.count_eq_zero.mpr hm]
    decide

private lemma count_coe_even_of_forall {l : List ℕ} (P : ℕ → Prop)
    (h : ∀ k ∈ l, P k → Even (l.count k)) :
    ∀ k : ℕ, P k → Even ((l : Multiset ℕ).count k) := by
  intro k hk
  rw [Multiset.coe_count]
  by_cases hm : k ∈ l
  · exact h k hm hk
  · rw [List.count_eq_zero.mpr hm]
    exact Even.zero

private lemma isRigidTypeB_of_pos_sortedGE {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
    (hsort : l.SortedGE) (hsum : l.sum = 2 * n + 1)
    (heven : ∀ k ∈ l, Even k → Even (l.count k))
    (hstep : ∀ i : Fin l.length, l.getD i 0 ≤ l.getD (i + 1) 0 + 1)
    (hodd : ∀ a ∈ l, Odd a → l.count a ≠ 2) :
    (ofList l hsum).IsRigidTypeB := by
  have hparts : (ofList l hsum).parts = (l : Multiset ℕ) :=
    ofList_parts_of_pos l hpos hsum
  have hlsort : (ofList l hsum).parts.sort (· ≥ ·) = l :=
    sort_ofList_of_sortedGE_pos l hpos hsort hsum
  rw [isRigidTypeB_def, isEvenPartEvenMult_def, hlsort, hparts]
  exact ⟨count_coe_even_of_forall Even heven, getD_step_of_lt hstep,
    count_coe_ne_two_of_forall Odd hodd⟩

private lemma isRigidTypeC_of_pos_sortedGE {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
    (hsort : l.SortedGE) (hsum : l.sum = 2 * n)
    (hodd : ∀ k ∈ l, Odd k → Even (l.count k))
    (hstep : ∀ i : Fin l.length, l.getD i 0 ≤ l.getD (i + 1) 0 + 1)
    (heven : ∀ a ∈ l, Even a → l.count a ≠ 2) :
    (ofList l hsum).IsRigidTypeC := by
  have hparts : (ofList l hsum).parts = (l : Multiset ℕ) :=
    ofList_parts_of_pos l hpos hsum
  have hlsort : (ofList l hsum).parts.sort (· ≥ ·) = l :=
    sort_ofList_of_sortedGE_pos l hpos hsort hsum
  rw [isRigidTypeC_def, isOddPartEvenMult_def, hlsort, hparts]
  exact ⟨count_coe_even_of_forall Odd hodd, getD_step_of_lt hstep,
    count_coe_ne_two_of_forall Even heven⟩

private lemma isRigidTypeD_of_pos_sortedGE {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
    (hsort : l.SortedGE) (hsum : l.sum = 2 * n)
    (heven : ∀ k ∈ l, Even k → Even (l.count k))
    (hstep : ∀ i : Fin l.length, l.getD i 0 ≤ l.getD (i + 1) 0 + 1)
    (hodd : ∀ a ∈ l, Odd a → l.count a ≠ 2) :
    (IsRigidTypeD (ofList l hsum)) := by
  have hparts : (ofList l hsum).parts = (l : Multiset ℕ) :=
    ofList_parts_of_pos l hpos hsum
  have hlsort : (ofList l hsum).parts.sort (· ≥ ·) = l :=
    sort_ofList_of_sortedGE_pos l hpos hsort hsum
  rw [isRigidTypeD_def, isEvenPartEvenMult_def, hlsort, hparts]
  exact ⟨count_coe_even_of_forall Even heven, getD_step_of_lt hstep,
    count_coe_ne_two_of_forall Odd hodd⟩

private lemma partTailCount_ofList_of_pos_sortedGE {N : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
    (hsort : l.SortedGE) (hsum : l.sum = N) (j : ℕ) :
    (partTailCount (ofList l hsum)) j = (l.filter fun x ↦ decide (j ≤ x)).length := by
  rw [partTailCount_eq_count_ge_list, sort_ofList_of_sortedGE_pos l hpos hsort hsum]

private lemma map_partTailCount_ofList {N : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
    (hsort : l.SortedGE) (hsum : l.sum = N) (xs : List ℕ) :
    xs.map (partTailCount (ofList l hsum)) =
      xs.map fun j ↦ (l.filter fun x ↦ decide (j ≤ x)).length :=
  List.map_congr_left fun j _ ↦ partTailCount_ofList_of_pos_sortedGE l hpos hsort hsum j

/-! ### 1. Section 3.1: Building blocks of symbol -/

/-- **Rule A**: adding `2` to part `i` of a weakly decreasing list `l` (assuming `i = 0` or
`l[i] + 2 ≤ l[i - 1]`) preserves `SortedGE` and increments the single entry of `symbolOfList l`
corresponding to `(shiftedSeq l)[i]` by `1` (`top` if odd, `bot` if even). -/
theorem rule_A {l : List ℕ} (hsort : l.SortedGE) {i : ℕ} (hi : i < l.length)
    (hgap : i = 0 ∨ l.getD i 0 + 2 ≤ l.getD (i - 1) 0) :
    (addConstRange l i 1 2).SortedGE ∧
      symbolOfList (addConstRange l i 1 2) =
        if (shiftedSeq l)[i]'(by rw [shiftedSeq_length]; exact hi) % 2 = 1 then
          (symbolOfList l).zipAdd
            ⟨rightBlock (symbolOfList l).top.length 1 1 (symbolTopOffset l i),
             List.replicate (symbolOfList l).bot.length 0⟩
        else
          (symbolOfList l).zipAdd
            ⟨List.replicate (symbolOfList l).top.length 0,
             rightBlock (symbolOfList l).bot.length 1 1 (symbolBotOffset l i)⟩ :=
  ⟨addConstRange_sortedGE hsort i 1 2 hgap, symbolOfList_addTwoAt hsort hi⟩

/-- **Rule B**: adding `1` to an equal adjacent pair `l[i] = l[i + 1]` (assuming `i = 0` or
`l[i] + 1 ≤ l[i - 1]`) preserves `SortedGE` and increments the single entry of `symbolOfList l`
corresponding to `l[i + 1]` by `1` (`bot` if `(shiftedSeq l)[i]` is odd, `top` if even) while
leaving all other entries unchanged. -/
theorem rule_B {l : List ℕ} (hsort : l.SortedGE) {i : ℕ} (hi : i + 1 < l.length)
    (heq : l[i] = l[i + 1]) (hgap : i = 0 ∨ l.getD i 0 + 1 ≤ l.getD (i - 1) 0) :
    (addConstRange l i 2 1).SortedGE ∧
      symbolOfList (addConstRange l i 2 1) =
        if (shiftedSeq l)[i]'(by rw [shiftedSeq_length]; omega) % 2 = 1 then
          (symbolOfList l).zipAdd
            ⟨List.replicate (symbolOfList l).top.length 0,
             rightBlock (symbolOfList l).bot.length 1 1 (symbolBotOffset l i)⟩
        else
          (symbolOfList l).zipAdd
            ⟨rightBlock (symbolOfList l).top.length 1 1 (symbolTopOffset l i),
             List.replicate (symbolOfList l).bot.length 0⟩ :=
  ⟨addConstRange_sortedGE hsort i 2 1 hgap, symbolOfList_addPairOne hsort hi heq⟩

/-- **Extended Rule B** ($1^{2m}$): adding `1` to `2 * m` equal consecutive parts starting at `i`
increments `m` bottom entries at `symbolBotOffset l i` by `1` when `(shiftedSeq l).getD i 0` is
odd, or `m` top entries at `symbolTopOffset l i` by `1` when `(shiftedSeq l).getD i 0` is even.
-/
theorem rule_extended_B {l : List ℕ} (hsort : l.SortedGE) {i m : ℕ}
    (hi : i + 2 * m ≤ l.length)
    (heq : ∀ k, i ≤ k → k < i + 2 * m → l.getD k 0 = l.getD i 0) :
    symbolOfList (addConstRange l i (2 * m) 1) =
      if (shiftedSeq l).getD i 0 % 2 = 1 then
        (symbolOfList l).zipAdd
          ⟨List.replicate (symbolOfList l).top.length 0,
           rightBlock (symbolOfList l).bot.length 1 m (symbolBotOffset l i)⟩
      else
        (symbolOfList l).zipAdd
          ⟨rightBlock (symbolOfList l).top.length 1 m (symbolTopOffset l i),
           List.replicate (symbolOfList l).bot.length 0⟩ :=
  symbolOfList_addOneEvenBlock hsort hi heq

/-- **Combined hook rule** ($2 \cdot 1^{2m}$): adding `2` at `i` and `1` on
`i + 1, ..., i + 2 * m` to `2 * m + 1` equal consecutive parts (assuming `i = 0` or
`l[i] + 2 ≤ l[i - 1]`) preserves `SortedGE` and increments `m + 1` top entries at
`symbolTopOffset l i` by `1` if `(shiftedSeq l).getD i 0` is odd, or `m + 1` bottom entries at
`symbolBotOffset l i` by `1` if even. -/
theorem rule_hook_two_ones {l : List ℕ} (hsort : l.SortedGE) {i m : ℕ}
    (hi : i + (2 * m + 1) ≤ l.length)
    (heq : ∀ k, i ≤ k → k < i + (2 * m + 1) → l.getD k 0 = l.getD i 0)
    (hgap : i = 0 ∨ l.getD i 0 + 2 ≤ l.getD (i - 1) 0) :
    (addHookBlock l i m).SortedGE ∧
      symbolOfList (addHookBlock l i m) =
        if (shiftedSeq l).getD i 0 % 2 = 1 then
          (symbolOfList l).zipAdd
            ⟨rightBlock (symbolOfList l).top.length 1 (m + 1) (symbolTopOffset l i),
             List.replicate (symbolOfList l).bot.length 0⟩
        else
          (symbolOfList l).zipAdd
            ⟨List.replicate (symbolOfList l).top.length 0,
             rightBlock (symbolOfList l).bot.length 1 (m + 1) (symbolBotOffset l i)⟩ :=
  ⟨addHookBlock_sortedGE hsort i m hgap, symbolOfList_addHookBlock hsort hi heq⟩

/-- **Summary Table of Building Blocks**: unified four-row summary for types `eo` ($1^{2m}$, odd
parity), `ee` ($1^{2m}$, even parity), `oo` ($2 \cdot 1^{2m}$, odd parity), and `oe`
($2 \cdot 1^{2m}$, even parity). -/
theorem section3_building_block_summary_table {l : List ℕ} (hsort : l.SortedGE) (i m : ℕ) :
    ((i + 2 * m ≤ l.length →
        (∀ k, i ≤ k → k < i + 2 * m → l.getD k 0 = l.getD i 0) →
        (shiftedSeq l).getD i 0 % 2 = 1 →
        symbolOfList (addConstRange l i (2 * m) 1) =
          (symbolOfList l).zipAdd
            ⟨List.replicate (symbolOfList l).top.length 0,
             rightBlock (symbolOfList l).bot.length 1 m (symbolBotOffset l i)⟩) ∧
      (i + 2 * m ≤ l.length →
        (∀ k, i ≤ k → k < i + 2 * m → l.getD k 0 = l.getD i 0) →
        (shiftedSeq l).getD i 0 % 2 = 0 →
        symbolOfList (addConstRange l i (2 * m) 1) =
          (symbolOfList l).zipAdd
            ⟨rightBlock (symbolOfList l).top.length 1 m (symbolTopOffset l i),
             List.replicate (symbolOfList l).bot.length 0⟩)) ∧
      ((i + (2 * m + 1) ≤ l.length →
        (∀ k, i ≤ k → k < i + (2 * m + 1) → l.getD k 0 = l.getD i 0) →
        (shiftedSeq l).getD i 0 % 2 = 1 →
        symbolOfList (addHookBlock l i m) =
          (symbolOfList l).zipAdd
            ⟨rightBlock (symbolOfList l).top.length 1 (m + 1) (symbolTopOffset l i),
             List.replicate (symbolOfList l).bot.length 0⟩) ∧
      (i + (2 * m + 1) ≤ l.length →
        (∀ k, i ≤ k → k < i + (2 * m + 1) → l.getD k 0 = l.getD i 0) →
        (shiftedSeq l).getD i 0 % 2 = 0 →
        symbolOfList (addHookBlock l i m) =
          (symbolOfList l).zipAdd
            ⟨List.replicate (symbolOfList l).top.length 0,
             rightBlock (symbolOfList l).bot.length 1 (m + 1) (symbolBotOffset l i)⟩)) :=
  ⟨⟨fun hi heq hodd ↦ symbolOfList_addOneEvenBlock_odd hsort hi heq hodd,
    fun hi heq heven ↦ symbolOfList_addOneEvenBlock_even hsort hi heq heven⟩,
   ⟨fun hi heq hodd ↦ symbolOfList_addHookBlock_odd hsort hi heq hodd,
    fun hi heq heven ↦ symbolOfList_addHookBlock_even hsort hi heq heven⟩⟩

/-- **Square $2^2$ rule**: adding `2` to an equal pair `l[i] = l[i + 1]` increments one top entry
at `symbolTopOffset l i` and one bottom entry at `symbolBotOffset l i` by `1`. -/
theorem rule_square_2_2 {l : List ℕ} (hsort : l.SortedGE) {i : ℕ}
    (hi : i + 1 < l.length) (heq : l[i] = l[i + 1]) :
    symbolOfList (addConstRange l i 2 2) =
      (symbolOfList l).zipAdd
        ⟨rightBlock (symbolOfList l).top.length 1 1 (symbolTopOffset l i),
         rightBlock (symbolOfList l).bot.length 1 1 (symbolBotOffset l i)⟩ :=
  symbolOfList_addRectPair hsort hi heq

/-- Two-step consistency of the $2^2$ square rule: adding `2` to two equal parts `i, i + 1`
coincides both with adding `2` at `i` then `2` at `i + 1` (two applications of Rule A) and with
adding `1` twice on `[i, i + 2)` (two applications of Rule B). -/
theorem rule_square_2_2_decompositions (l : List ℕ) (i : ℕ) :
    addConstRange (addConstRange l i 1 2) (i + 1) 1 2 = addConstRange l i 2 2 ∧
      addConstRange (addConstRange l i 2 1) i 2 1 = addConstRange l i 2 2 :=
  ⟨addConstRange_add_len l i 1 1 2, addConstRange_add l i 2 1 1⟩

/-- **Rectangle $2^{2r}$ rule**: adding `2 * r` to an equal pair `l[i] = l[i + 1]` adds `r` to one
top entry at `symbolTopOffset l i` and `r` to one bottom entry at `symbolBotOffset l i`. -/
theorem rule_rectangle_2_2r {l : List ℕ} (hsort : l.SortedGE) {i r : ℕ}
    (hi : i + 1 < l.length) (heq : l[i] = l[i + 1]) :
    symbolOfList (addConstRange l i 2 (2 * r)) =
      (symbolOfList l).zipAdd
        ⟨rightBlock (symbolOfList l).top.length r 1 (symbolTopOffset l i),
         rightBlock (symbolOfList l).bot.length r 1 (symbolBotOffset l i)⟩ := by
  have hi2 : i + 2 * 1 ≤ l.length := by omega
  have heq' : ∀ k, i ≤ k → k < i + 2 * 1 → l.getD k 0 = l.getD i 0 := by
    intro k hk1 hk2
    rcases (show k = i ∨ k = i + 1 by omega) with rfl | rfl
    · rfl
    · rw [getD_eq_getElem_s3 (by omega), getD_eq_getElem_s3 (by omega), heq]
  simpa using symbolOfList_addRectBlock hsort hi2 heq' (r := r)

/-- **General rectangle $(2m)^{2r}$ rule**: adding `2 * r` to `2 * m` equal consecutive parts
starting at `i` adds `r` to `m` top entries at `symbolTopOffset l i` and `r` to `m` bottom
entries at `symbolBotOffset l i`. -/
theorem rule_rectangle_2m_2r {l : List ℕ} (hsort : l.SortedGE) {i m r : ℕ}
    (hi : i + 2 * m ≤ l.length)
    (heq : ∀ k, i ≤ k → k < i + 2 * m → l.getD k 0 = l.getD i 0) :
    symbolOfList (addConstRange l i (2 * m) (2 * r)) =
      (symbolOfList l).zipAdd
        ⟨rightBlock (symbolOfList l).top.length r m (symbolTopOffset l i),
         rightBlock (symbolOfList l).bot.length r m (symbolBotOffset l i)⟩ :=
  symbolOfList_addRectBlock hsort hi heq

/-! ### 2. Section 3.2: Symbol of partitions in the $B_n$ theory -/

/-- The $B_{72}$ partition $9^4 8^2 7^3 6^4 5^4 4^2 3^4 2^2 1^4$ of $145 = 2 \cdot 72 + 1$. -/
def b72Partition : (2 * 72 + 1).Partition :=
  ofList
    [9, 9, 9, 9, 8, 8, 7, 7, 7, 6, 6, 6, 6, 5, 5, 5, 5, 4, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]
    (by decide)

/-- `b72Partition` is rigid of type $B_{72}$. -/
theorem b72Partition_isRigid : b72Partition.IsRigidTypeB :=
  isRigidTypeB_of_pos_sortedGE _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- The transposed row lengths `L(1), ..., L(9)` of `b72Partition` match the Young tableau
`[29, 25, 23, 19, 17, 13, 9, 6, 4]`. -/
theorem b72Partition_partTailCounts :
    (List.range' 1 9).map (partTailCount b72Partition) = [29, 25, 23, 19, 17, 13, 9, 6, 4] := by
  rw [b72Partition, map_partTailCount_ofList _ (by decide) (by decide) (by decide)]
  decide

/-- Explicit Lusztig–Springer symbol of `b72Partition`. -/
theorem example_B72_symbol :
    classicalSymbolB b72Partition =
      ⟨[0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4],
       [1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 5, 5, 5]⟩ := by
  have hsort : b72Partition.parts.sort (· ≥ ·) =
      [9, 9, 9, 9, 8, 8, 7, 7, 7, 6, 6, 6, 6, 5, 5, 5, 5, 4, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1] :=
    sort_ofList_of_sortedGE_pos _ (by decide) (by decide) (by decide)
  rw [classicalSymbolB_def, hsort]
  decide

/-- The closed building-block formula `closedSymbolB b72Partition 9` equals
`b72Partition.classicalSymbolB`. -/
theorem example_B72_closedFormula :
    closedSymbolB b72Partition 9 = classicalSymbolB b72Partition := by
  refine closedSymbolB_eq_classicalSymbolB ((isRigidTypeB_def _).mp b72Partition_isRigid).1 ?_
  rw [b72Partition, sort_ofList_of_sortedGE_pos _ (by decide) (by decide) (by decide)]
  decide

/-- **Pair-rectangle width formula**: for `2 ≤ k` with even multiplicity `μ.parts.count k`,
`2 * blockWidth μ.partTailCount k` equals `(n_k + Δ(k)) + (n_{k-1} - Δ(k-1))` in `ℤ` (and in
`ℕ` with the outer subtraction guarded against `n_{k-1} = 0, Δ(k-1) = 1`). -/
theorem section3_blockWidth_formula {N : ℕ} (μ : N.Partition) {k : ℕ}
    (hk : 2 ≤ k) (hcnt : μ.parts.count k % 2 = 0) :
    (2 * blockWidth (partTailCount μ) k : ℤ) =
        ((μ.parts.count k : ℤ) + tailDelta (partTailCount μ) k) +
          ((μ.parts.count (k - 1) : ℤ) - tailDelta (partTailCount μ) (k - 1)) ∧
      2 * blockWidth (partTailCount μ) k =
        μ.parts.count k + tailDelta (partTailCount μ) k + μ.parts.count (k - 1) -
          tailDelta (partTailCount μ) (k - 1) :=
  ⟨two_mul_blockWidth_partTailCount_int_eq μ hk hcnt,
   two_mul_blockWidth_partTailCount_eq μ hk hcnt⟩

/-- **Closed symbol formula for orthogonal partitions of `2 * n + 1`** (repaired for all
`IsEvenPartEvenMult` partitions): `ν.classicalSymbolB` equals `ν.closedSymbolB m` where `m` is
the largest part of `ν`. -/
theorem prop_Ppb_repaired_of_isEvenPartEvenMult {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsEvenPartEvenMult) :
    classicalSymbolB ν = closedSymbolB ν ((ν.parts.sort (· ≥ ·)).getD 0 0) :=
  (closedSymbolB_eq_classicalSymbolB hν le_rfl).symm

/-- **Closed symbol formula for rigid partitions in type $B_n$** (repaired): for every rigid
type-$B_n$ partition `ν`, `ν.classicalSymbolB` equals `ν.closedSymbolB m` where `m` is the
largest part of `ν`. -/
theorem prop_Ppb_repaired {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB) :
    classicalSymbolB ν = closedSymbolB ν ((ν.parts.sort (· ≥ ·)).getD 0 0) :=
  prop_Ppb_repaired_of_isEvenPartEvenMult ((isRigidTypeB_def ν).mp hν).1

/-- The even-length rigid $B_{31}$ partition $6^2 5^3 4^4 3^4 2^2 1^4$ of $63 = 2 \cdot 31 + 1$.
-/
def yb3Partition : (2 * 31 + 1).Partition :=
  ofList [6, 6, 5, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1] (by decide)

/-- `yb3Partition` is rigid of type $B_{31}$. -/
theorem yb3Partition_isRigid : yb3Partition.IsRigidTypeB :=
  isRigidTypeB_of_pos_sortedGE _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- The transposed row lengths `L(1), ..., L(6)` of `yb3Partition` are `[19, 15, 13, 9, 5, 2]`.
-/
theorem yb3Partition_partTailCounts :
    (List.range' 1 6).map (partTailCount yb3Partition) = [19, 15, 13, 9, 5, 2] := by
  rw [yb3Partition, map_partTailCount_ofList _ (by decide) (by decide) (by decide)]
  decide

/-- **Even-number-of-rows remark** on `yb3Partition`: `closedSymbolB yb3Partition 6` matches
`yb3Partition.classicalSymbolB`, and the shortest transposed row `yb3Partition.partTailCount 6`
is even (`= 2`). -/
theorem remark_Yb3 :
    closedSymbolB yb3Partition 6 = classicalSymbolB yb3Partition ∧
      Even (partTailCount yb3Partition 6) := by
  refine ⟨?_, ?_⟩
  · refine closedSymbolB_eq_classicalSymbolB ((isRigidTypeB_def _).mp yb3Partition_isRigid).1 ?_
    rw [yb3Partition, sort_ofList_of_sortedGE_pos _ (by decide) (by decide) (by decide)]
    decide
  · refine even_partTailCount_last_of_even_head_of_isEvenPartEvenMult
      ((isRigidTypeB_def _).mp yb3Partition_isRigid).1 ?_ ⟨3, rfl⟩
    rw [yb3Partition, sort_ofList_of_sortedGE_pos _ (by decide) (by decide) (by decide)]
    decide

/-! ### 3. Section 3.3: Symbol of partitions in the $C_n$ theory -/

/-- The $C_{61}$ partition $8^4 7^2 6^3 5^4 4^4 3^4 2^4 1^2$ of $122 = 2 \cdot 61$ (labeled $C_{58}$
in the source preprint). -/
def c61Partition : (2 * 61).Partition :=
  ofList
    [8, 8, 8, 8, 7, 7, 6, 6, 6, 5, 5, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1]
    (by decide)

/-- `c61Partition` is rigid of type $C_{61}$. -/
theorem c61Partition_isRigid : c61Partition.IsRigidTypeC :=
  isRigidTypeC_of_pos_sortedGE _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Explicit Lusztig–Springer symbol of `c61Partition` and agreement with `closedSymbolC`. -/
theorem example_C61_symbol :
    classicalSymbolC c61Partition =
        ⟨[1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4],
         [0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 4, 4, 4]⟩ ∧
      closedSymbolC c61Partition 8 = classicalSymbolC c61Partition := by
  have hsort : c61Partition.parts.sort (· ≥ ·) =
      [8, 8, 8, 8, 7, 7, 6, 6, 6, 5, 5, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1] :=
    sort_ofList_of_sortedGE_pos _ (by decide) (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · rw [classicalSymbolC_def, hsort, padEvenLength_def]
    decide
  · refine closedSymbolC_eq_classicalSymbolC ((isRigidTypeC_def _).mp c61Partition_isRigid).1 ?_
    rw [hsort]
    decide

/-- **Closed symbol formula for symplectic partitions of `2 * n`** (repaired for all
`IsOddPartEvenMult` partitions): `μ.classicalSymbolC` equals `μ.closedSymbolC m` where `m` is
the largest part of `μ`. -/
theorem prop_Ppc_repaired_of_isOddPartEvenMult {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsOddPartEvenMult) :
    classicalSymbolC μ = closedSymbolC μ ((μ.parts.sort (· ≥ ·)).getD 0 0) :=
  (closedSymbolC_eq_classicalSymbolC hμ le_rfl).symm

/-- **Closed symbol formula for rigid partitions in type $C_n$** (repaired): for every rigid
type-$C_n$ partition `μ`, `μ.classicalSymbolC` equals `μ.closedSymbolC m` where `m` is the
largest part of `μ`. -/
theorem prop_Ppc_repaired {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) :
    classicalSymbolC μ = closedSymbolC μ ((μ.parts.sort (· ≥ ·)).getD 0 0) :=
  prop_Ppc_repaired_of_isOddPartEvenMult ((isRigidTypeC_def μ).mp hμ).1

/-! ### 4. Section 3.4: Symbol of partitions in the $D_n$ theory -/

/-- **Type-$D_n$ first-row and block-sum decomposition**: `closedSymbolD μ m` adds the
first-row contribution `(1^{L(1)/2}; 0^{L(1)/2 + 1})` to the common orthogonal building-block sum
`closedBlockSymbolBD μ (μ.partTailCount 1 / 2) (μ.partTailCount 1 / 2 + 1) m`. -/
theorem closedSymbolD_first_row_decomposition {n : ℕ} (μ : (2 * n).Partition) (m : ℕ) :
    closedSymbolD μ m =
      ClassicalSymbol.zipAdd
        ⟨List.replicate (partTailCount μ 1 / 2) 1,
          List.replicate (partTailCount μ 1 / 2 + 1) 0⟩
        (closedBlockSymbolBD μ (partTailCount μ 1 / 2) (partTailCount μ 1 / 2 + 1) m) :=
  closedSymbolD_def μ m

/-- **Closed symbol formula for orthogonal partitions of `2 * n`** (repaired for all
`IsEvenPartEvenMult` partitions): `μ.classicalSymbolD` equals `μ.closedSymbolD m` where `m` is
the largest part of `μ`. -/
theorem prop_Ppd_repaired_of_isEvenPartEvenMult {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsEvenPartEvenMult) :
    classicalSymbolD μ = closedSymbolD μ ((μ.parts.sort (· ≥ ·)).getD 0 0) :=
  (closedSymbolD_eq_classicalSymbolD hμ le_rfl).symm

/-- **Closed symbol formula for rigid partitions in type $D_n$** (repaired): for every rigid
type-$D_n$ partition `μ`, `μ.classicalSymbolD` equals `μ.closedSymbolD m` where `m` is the
largest part of `μ`. -/
theorem prop_Ppd_repaired {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) :
    classicalSymbolD μ = closedSymbolD μ ((μ.parts.sort (· ≥ ·)).getD 0 0) :=
  prop_Ppd_repaired_of_isEvenPartEvenMult ((isRigidTypeD_def μ).mp hμ).1

/-- The rigid type-$D_4$ partition `[3, 2, 2, 1]` of `8 = 2 * 4`. -/
def d4Partition : (2 * 4).Partition :=
  ofList [3, 2, 2, 1] (by decide)

/-- `d4Partition` is rigid of type $D_4$. -/
theorem d4Partition_isRigid : IsRigidTypeD d4Partition :=
  isRigidTypeD_of_pos_sortedGE [3, 2, 2, 1] (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Concrete verification of `prop_Ppd_repaired` on `d4Partition`: `closedSymbolD d4Partition 3`
equals `d4Partition.classicalSymbolD = ⟨[2, 2], [0, 0, 0]⟩`. -/
theorem example_D4_closedFormula :
    closedSymbolD d4Partition 3 = classicalSymbolD d4Partition ∧
      classicalSymbolD d4Partition = ⟨[2, 2], [0, 0, 0]⟩ := by
  have hclosed : closedSymbolD d4Partition 3 = classicalSymbolD d4Partition := by
    refine closedSymbolD_eq_classicalSymbolD ((isRigidTypeD_def _).mp d4Partition_isRigid).1 ?_
    rw [d4Partition, sort_ofList_of_sortedGE_pos [3, 2, 2, 1] (by decide) (by decide) (by decide)]
    decide
  exact ⟨hclosed, classicalSymbolD_rigid_d4⟩

end Papers.arxiv_1708_07090
