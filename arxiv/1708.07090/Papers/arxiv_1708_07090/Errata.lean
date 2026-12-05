/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RepresentationTheory.NilpotentOrbit.Symbol.Blocks
public import PaperLib.RepresentationTheory.NilpotentOrbit.Symbol.Defs
public import PaperLib.RepresentationTheory.NilpotentOrbit.Symbol.Formula
public import PaperLib.RepresentationTheory.NilpotentOrbit.Symbol.Table
public import Mathlib.Algebra.Field.Rat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Statement Discrepancy Counterexamples and Sharp Repairs for Shou–Wu (`arXiv:1708.07090v1`)

This module formalizes concrete counterexamples on genuine rigid partitions (`IsRigidTypeB`,
`IsRigidTypeC`, `IsRigidTypeD`) and sharp repaired formulations for three statement discrepancies
in Bao Shou and Qiao Wu, *Construction of the Symbol Invariant of Partition*
(`arXiv:1708.07090v1`):

1. **Closed building-block formulas (lines 806–822, 931–946, 960–976)**:
   - On the rigid $B_5$ partition `b5Counterexample` (`[3, 2, 2, 1, 1, 1, 1]`),
     `\Delta W(2) = (n_2 - \Delta(2)) / 2 = 1/2` is not an integer, whereas the repaired
     offset width `n_2 / 2 + \Delta(3) = 2` matches `closedSymbolB`
     (`propPpb_deltaW_half_integer_B5`).
   - On the rigid $C_4$ partition `c4Counterexample` (`[2, 2, 2, 1, 1]`),
     `(n_1 - \Delta(1)) / 2 = 1/2` is not an integer, and summing the pair blocks only up to
     `(m + 1) / 2 = 1` yields `([1, 1, 0], [0, 0, 0])` rather than
     `c4Counterexample.classicalSymbolC = ([1, 1, 1], [0, 0, 1])`, whereas summing up to
     `(m + 2) / 2 = 2` (`closedSymbolC`) matches (`propPpc_truncation_C4`).
   - On the rigid $D_4$ partition `d4Counterexample` (`[3, 2, 2, 1]`), the bottom row length is
     `3 ≠ L(1) / 2 = 2`, rather `L(1) / 2 + 1 = 3` (`propPpd_bot_length_D4`).
   - The sharp repair (`closedFormulas_repair_witnesses`) invokes
     `closedSymbolB_eq_classicalSymbolB`, `closedSymbolC_eq_classicalSymbolC`,
     `closedSymbolD_eq_classicalSymbolD`, and `classicalSymbolD_length`.

2. **Unified closed symbol formula (lines 982–1000)**:
   - Sign reversal in `fbcdPiOrig` on `b0Witness` (`[1]`, rigid $B_0$) and `c1Witness` (`[1, 1]`,
     rigid $C_1$); missing shift `t` in `fbcdDeltaTopOrig` and `fbcdDeltaBotOrig` (e.g. `5/2` on
     `c4Counterexample`, `3/2` on `c1Witness`); and row-length substitution of largest part
     `m = 3` for `L(1) = 7` on `b5Counterexample` (`2 ≠ 4`) (`propFbcd_counterexamples`).
   - The sharp repair (`tableColTerm_eq_sharp_fbcd`, `propFbcd_length_repair_B5`) matches
     `tableColTerm` and `classicalSymbolB_length_parity`.

3. **Row inequalities for type-$C_n$ symbols (lines 1086–1104)**:
   - The inequalities for even versus odd transposed rows in type $C_n$ are reversed: `c1Witness`
     has all transposed rows even (`L(1) = 2`) with `top[0] = 0 < 1 = bot[0]`, and
     `c2Counterexample` (`[2, 1, 1]`, rigid $C_2$) has all transposed rows odd (`L(1) = 3`,
     `L(2) = 1`) with `bot[0] = 0 < 1 = top[0]` (`propDual2_counterexamples`).
   - The sharp repair (`propDual2_repair`) invokes
     `classicalSymbolC_alpha_le_beta_of_even_tailCounts` and
     `classicalSymbolC_beta_le_alpha_of_odd_tailCounts`.

## Main declarations

- **Rigid partition witnesses**: `b5Counterexample`, `b5Counterexample_isRigid`,
  `c4Counterexample`, `c4Counterexample_isRigid`, `d4Counterexample`, `d4Counterexample_isRigid`,
  `b0Witness`, `b0Witness_isRigid`, `c1Witness`, `c1Witness_isRigid`, `c2Counterexample`,
  `c2Counterexample_isRigid`.
- **Counterexamples**: `propPpb_deltaW_half_integer_B5`, `propPpc_truncation_C4`,
  `propPpd_bot_length_D4`, `fbcdPiOrig`, `fbcdDeltaTopOrig`, `fbcdDeltaBotOrig`,
  `propFbcd_counterexamples`, `propDual2_counterexamples`.
- **Sharp repairs**: `closedFormulas_repair_witnesses`, `fbcdPiSharp`, `fbcdDeltaTopSharp`,
  `fbcdDeltaBotSharp`, `tableColTerm_eq_sharp_fbcd`, `propFbcd_length_repair_B5`,
  `propDual2_repair`.

## Source correspondence

- `Construction_of_the_Symbol_Invariant_of_Patition.tex`
  (`arXiv:1708.07090v1`):
  - Lines 806–822 (Proposition 6): `propPpb_deltaW_half_integer_B5`.
  - Lines 931–946 (Proposition 7): `propPpc_truncation_C4`.
  - Lines 960–976 (Proposition 8): `propPpd_bot_length_D4`.
  - Lines 982–1000 (Proposition 9): `propFbcd_counterexamples`.
  - Lines 1086–1104 (Proposition 11): `propDual2_counterexamples`.
-/

@[expose] public section

namespace Papers.arxiv_1708_07090

open Nat.Partition

/-! ### Internal helpers on concrete `ofList` partitions -/

private lemma getD_step_of_lt_errata {l : List ℕ}
    (h : ∀ i : Fin l.length, l.getD i 0 ≤ l.getD (i + 1) 0 + 1) :
    ∀ i : ℕ, l.getD i 0 ≤ l.getD (i + 1) 0 + 1 := by
  intro i
  by_cases hi : i < l.length
  · exact h ⟨i, hi⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi), Option.getD_none]
    exact Nat.zero_le _

private lemma count_coe_ne_two_of_forall_errata {l : List ℕ} (P : ℕ → Prop)
    (h : ∀ a ∈ l, P a → l.count a ≠ 2) :
    ∀ a : ℕ, P a → (l : Multiset ℕ).count a ≠ 2 := by
  intro a ha
  rw [Multiset.coe_count]
  by_cases hm : a ∈ l
  · exact h a hm ha
  · rw [List.count_eq_zero.mpr hm]
    decide

private lemma isRigidTypeB_of_pos_sortedGE_errata {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
    (hsort : l.SortedGE) (hsum : l.sum = 2 * n + 1)
    (heven : ∀ k : Fin (2 * n + 2), Even (k : ℕ) → Even (l.count (k : ℕ)))
    (hstep : ∀ i : Fin l.length, l.getD i 0 ≤ l.getD (i + 1) 0 + 1)
    (hodd : ∀ a ∈ l, Odd a → l.count a ≠ 2) :
    (ofList l hsum).IsRigidTypeB := by
  have hparts : (ofList l hsum).parts = (l : Multiset ℕ) :=
    ofList_parts_of_pos l hpos hsum
  have hlsort : (ofList l hsum).parts.sort (· ≥ ·) = l :=
    sort_ofList_of_sortedGE_pos l hpos hsort hsum
  rw [isRigidTypeB_def, isEvenPartEvenMult_iff_forall_fin, hlsort, hparts]
  refine ⟨fun k hk ↦ ?_, getD_step_of_lt_errata hstep,
    count_coe_ne_two_of_forall_errata Odd hodd⟩
  rw [Multiset.coe_count]
  exact heven k hk

private lemma isRigidTypeC_of_pos_sortedGE_errata {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
    (hsort : l.SortedGE) (hsum : l.sum = 2 * n)
    (hodd : ∀ k : Fin (2 * n + 1), Odd (k : ℕ) → Even (l.count (k : ℕ)))
    (hstep : ∀ i : Fin l.length, l.getD i 0 ≤ l.getD (i + 1) 0 + 1)
    (heven : ∀ a ∈ l, Even a → l.count a ≠ 2) :
    (ofList l hsum).IsRigidTypeC := by
  have hparts : (ofList l hsum).parts = (l : Multiset ℕ) :=
    ofList_parts_of_pos l hpos hsum
  have hlsort : (ofList l hsum).parts.sort (· ≥ ·) = l :=
    sort_ofList_of_sortedGE_pos l hpos hsort hsum
  rw [isRigidTypeC_def, isOddPartEvenMult_iff_forall_fin, hlsort, hparts]
  refine ⟨fun k hk ↦ ?_, getD_step_of_lt_errata hstep,
    count_coe_ne_two_of_forall_errata Even heven⟩
  rw [Multiset.coe_count]
  exact hodd k hk

private lemma isRigidTypeD_of_pos_sortedGE_errata {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
    (hsort : l.SortedGE) (hsum : l.sum = 2 * n)
    (heven : ∀ k : Fin (2 * n + 1), Even (k : ℕ) → Even (l.count (k : ℕ)))
    (hstep : ∀ i : Fin l.length, l.getD i 0 ≤ l.getD (i + 1) 0 + 1)
    (hodd : ∀ a ∈ l, Odd a → l.count a ≠ 2) :
    (IsRigidTypeD (ofList l hsum)) := by
  have hparts : (ofList l hsum).parts = (l : Multiset ℕ) :=
    ofList_parts_of_pos l hpos hsum
  have hlsort : (ofList l hsum).parts.sort (· ≥ ·) = l :=
    sort_ofList_of_sortedGE_pos l hpos hsort hsum
  rw [isRigidTypeD_def, isEvenPartEvenMult_iff_forall_fin, hlsort, hparts]
  refine ⟨fun k hk ↦ ?_, getD_step_of_lt_errata hstep,
    count_coe_ne_two_of_forall_errata Odd hodd⟩
  rw [Multiset.coe_count]
  exact heven k hk

private lemma partTailCount_ofList {N : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
    (hsort : l.SortedGE) (hsum : l.sum = N) (j : ℕ) :
    (partTailCount (ofList l hsum)) j = (l.filter fun x ↦ decide (j ≤ x)).length := by
  rw [partTailCount_eq_count_ge_list, sort_ofList_of_sortedGE_pos l hpos hsort hsum]

private lemma count_ofList_of_pos {N : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
    (hsum : l.sum = N) (k : ℕ) :
    (ofList l hsum).parts.count k = l.count k := by
  rw [ofList_parts_of_pos l hpos hsum, Multiset.coe_count]

private lemma not_exists_intCast_of_two_mul_odd {q : ℚ} {k : ℤ}
    (hq : 2 * q = ((2 * k + 1 : ℤ) : ℚ)) : ¬ ∃ z : ℤ, q = (z : ℚ) := by
  rintro ⟨z, rfl⟩
  have hz : (2 * z : ℤ) = 2 * k + 1 := Rat.intCast_injective (by push_cast at hq ⊢; exact hq)
  omega

/-! ### 1. Rigid counterexample partitions -/

/-- Rigid type-$B_5$ partition `[3, 2, 2, 1, 1, 1, 1]`. -/
def b5Counterexample : (2 * 5 + 1).Partition :=
  ofList [3, 2, 2, 1, 1, 1, 1] (by decide)

/-- `b5Counterexample` is rigid of type $B_5$. -/
theorem b5Counterexample_isRigid : b5Counterexample.IsRigidTypeB :=
  isRigidTypeB_of_pos_sortedGE_errata [3, 2, 2, 1, 1, 1, 1] (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Rigid type-$C_4$ partition `[2, 2, 2, 1, 1]`. -/
def c4Counterexample : (2 * 4).Partition :=
  ofList [2, 2, 2, 1, 1] (by decide)

/-- `c4Counterexample` is rigid of type $C_4$. -/
theorem c4Counterexample_isRigid : c4Counterexample.IsRigidTypeC :=
  isRigidTypeC_of_pos_sortedGE_errata [2, 2, 2, 1, 1] (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Rigid type-$D_4$ partition `[3, 2, 2, 1]`. -/
def d4Counterexample : (2 * 4).Partition :=
  ofList [3, 2, 2, 1] (by decide)

/-- `d4Counterexample` is rigid of type $D_4$. -/
theorem d4Counterexample_isRigid : IsRigidTypeD d4Counterexample :=
  isRigidTypeD_of_pos_sortedGE_errata [3, 2, 2, 1] (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Rigid type-$B_0$ partition `[1]`. -/
def b0Witness : (2 * 0 + 1).Partition :=
  ofList [1] (by decide)

/-- `b0Witness` is rigid of type $B_0$. -/
theorem b0Witness_isRigid : b0Witness.IsRigidTypeB :=
  isRigidTypeB_of_pos_sortedGE_errata [1] (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Rigid type-$C_1$ partition `[1, 1]`. -/
def c1Witness : (2 * 1).Partition :=
  ofList [1, 1] (by decide)

/-- `c1Witness` is rigid of type $C_1$. -/
theorem c1Witness_isRigid : c1Witness.IsRigidTypeC :=
  isRigidTypeC_of_pos_sortedGE_errata [1, 1] (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Rigid type-$C_2$ partition `[2, 1, 1]`. -/
def c2Counterexample : (2 * 2).Partition :=
  ofList [2, 1, 1] (by decide)

/-- `c2Counterexample` is rigid of type $C_2$. -/
theorem c2Counterexample_isRigid : c2Counterexample.IsRigidTypeC :=
  isRigidTypeC_of_pos_sortedGE_errata [2, 1, 1] (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-! ### 2. Discrepancy 1: Closed building-block formulas (lines 806–822, 931–946, 960–976) -/

/-- On `b5Counterexample`, `(n_2 - \Delta(2)) / 2 = 1/2` is not an integer, whereas the repaired
parity-offset block width `n_2 / 2 + \Delta(3) = 2` produces `closedSymbolB b5Counterexample 3 =`
`b5Counterexample.classicalSymbolB`. -/
theorem propPpb_deltaW_half_integer_B5 :
    ((b5Counterexample.parts.count 2 : ℚ) -
      ((partTailCount b5Counterexample 2 % 2 : ℕ) : ℚ)) / 2 = 1 / 2 ∧
    ¬ (∃ z : ℤ, ((b5Counterexample.parts.count 2 : ℚ) -
      ((partTailCount b5Counterexample 2 % 2 : ℕ) : ℚ)) / 2 = (z : ℚ)) ∧
    b5Counterexample.parts.count 2 / 2 + tailDelta (partTailCount b5Counterexample) 3 = 2 ∧
    closedSymbolB b5Counterexample 3 = classicalSymbolB b5Counterexample := by
  have hc2 : b5Counterexample.parts.count 2 = 2 := by
    rw [b5Counterexample, count_ofList_of_pos _ (by decide) (by decide)]
    decide
  have hL2 : partTailCount b5Counterexample 2 = 3 := by
    rw [b5Counterexample, partTailCount_ofList _ (by decide) (by decide) (by decide)]
    decide
  have hL3 : partTailCount b5Counterexample 3 = 1 := by
    rw [b5Counterexample, partTailCount_ofList _ (by decide) (by decide) (by decide)]
    decide
  have hclosed : closedSymbolB b5Counterexample 3 = classicalSymbolB b5Counterexample := by
    refine closedSymbolB_eq_classicalSymbolB
      ((isRigidTypeB_def _).mp b5Counterexample_isRigid).1 ?_
    rw [b5Counterexample, sort_ofList_of_sortedGE_pos _ (by decide) (by decide) (by decide)]
    decide
  rw [hc2, hL2, tailDelta_def, hL3]
  refine ⟨?_, ?_, by decide, hclosed⟩
  · rw [show (3 % 2 : ℕ) = 1 by decide]
    norm_num
  · refine not_exists_intCast_of_two_mul_odd (k := 0) ?_
    rw [show (3 % 2 : ℕ) = 1 by decide]
    norm_num

/-- On `c4Counterexample` (`[2, 2, 2, 1, 1]`, `m = 2`), `(n_1 - \Delta(1)) / 2 = 1/2` is not an
integer, and summing `closedBlockPairTerm` only up to `(m + 1) / 2 = 1` yields
`⟨[1, 1, 0], [0, 0, 0]⟩ ≠ c4Counterexample.classicalSymbolC`, whereas summing up to
`(m + 2) / 2 = 2` (`closedSymbolC`) recovers `c4Counterexample.classicalSymbolC =`
`⟨[1, 1, 1], [0, 0, 1]⟩`. -/
theorem propPpc_truncation_C4 :
    ((c4Counterexample.parts.count 1 : ℚ) -
      ((partTailCount c4Counterexample 1 % 2 : ℕ) : ℚ)) / 2 = 1 / 2 ∧
    ¬ (∃ z : ℤ, ((c4Counterexample.parts.count 1 : ℚ) -
      ((partTailCount c4Counterexample 1 % 2 : ℕ) : ℚ)) / 2 = (z : ℚ)) ∧
    (let tl := (partTailCount c4Counterexample 1 + partTailCount c4Counterexample 1 % 2) / 2;
      ClassicalSymbol.sumList tl tl ((List.range' 1 ((2 + 1) / 2)).map fun j ↦
        closedBlockPairTerm tl tl (j - 1)
          (if j = 1 then 0 else blockWidth (partTailCount c4Counterexample) (2 * j - 1))
          (tailSp (partTailCount c4Counterexample) (2 * j))
          (c4Counterexample.parts.count (2 * j - 1) / 2 +
            tailDelta (partTailCount c4Counterexample) (2 * j))
          (decide (tailDelta (partTailCount c4Counterexample) (2 * j) = 1)))) =
      ⟨[1, 1, 0], [0, 0, 0]⟩ ∧
    (⟨[1, 1, 0], [0, 0, 0]⟩ : ClassicalSymbol) ≠ classicalSymbolC c4Counterexample ∧
    closedSymbolC c4Counterexample 2 = classicalSymbolC c4Counterexample ∧
    classicalSymbolC c4Counterexample = ⟨[1, 1, 1], [0, 0, 1]⟩ := by
  have hsort : c4Counterexample.parts.sort (· ≥ ·) = [2, 2, 2, 1, 1] :=
    sort_ofList_of_sortedGE_pos _ (by decide) (by decide) (by decide)
  have hc1 : c4Counterexample.parts.count 1 = 2 := by
    rw [c4Counterexample, count_ofList_of_pos _ (by decide) (by decide)]
    decide
  have hL1 : partTailCount c4Counterexample 1 = 5 := by
    rw [c4Counterexample, partTailCount_ofList _ (by decide) (by decide) (by decide)]
    decide
  have hL2 : partTailCount c4Counterexample 2 = 3 := by
    rw [c4Counterexample, partTailCount_ofList _ (by decide) (by decide) (by decide)]
    decide
  have hsym : classicalSymbolC c4Counterexample = ⟨[1, 1, 1], [0, 0, 1]⟩ := by
    rw [classicalSymbolC_def, hsort, padEvenLength_def]
    decide
  have hclosed : closedSymbolC c4Counterexample 2 = classicalSymbolC c4Counterexample := by
    refine closedSymbolC_eq_classicalSymbolC
      ((isRigidTypeC_def _).mp c4Counterexample_isRigid).1 ?_
    rw [hsort]
    decide
  have htrunc :
      (let tl := (partTailCount c4Counterexample 1 + partTailCount c4Counterexample 1 % 2) / 2;
        ClassicalSymbol.sumList tl tl ((List.range' 1 ((2 + 1) / 2)).map fun j ↦
          closedBlockPairTerm tl tl (j - 1)
            (if j = 1 then 0 else blockWidth (partTailCount c4Counterexample) (2 * j - 1))
            (tailSp (partTailCount c4Counterexample) (2 * j))
            (c4Counterexample.parts.count (2 * j - 1) / 2 +
              tailDelta (partTailCount c4Counterexample) (2 * j))
            (decide (tailDelta (partTailCount c4Counterexample) (2 * j) = 1)))) =
        ⟨[1, 1, 0], [0, 0, 0]⟩ := by
    dsimp only
    rw [hL1, show (5 + 5 % 2) / 2 = 3 by decide, show (2 + 1) / 2 = 1 by decide]
    simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil,
      Nat.reduceMul, Nat.sub_self, ↓reduceIte]
    rw [tailSp_def, tailDelta_def, hc1, hL2]
    decide
  refine ⟨?_, ?_, htrunc, ?_, hclosed, hsym⟩
  · rw [hc1, hL1, show (5 % 2 : ℕ) = 1 by decide]
    norm_num
  · rw [hc1, hL1]
    refine not_exists_intCast_of_two_mul_odd (k := 0) ?_
    rw [show (5 % 2 : ℕ) = 1 by decide]
    norm_num
  · rw [hsym]
    decide

/-- On `d4Counterexample` (`[3, 2, 2, 1]`), the bottom row of `classicalSymbolD` has length
`3 ≠ d4Counterexample.partTailCount 1 / 2 = 2`, matching `d4Counterexample.partTailCount 1 / 2 + 1`.
-/
theorem propPpd_bot_length_D4 :
    (classicalSymbolD d4Counterexample).bot.length = 3 ∧
    partTailCount d4Counterexample 1 / 2 = 2 ∧
    (classicalSymbolD d4Counterexample).bot.length ≠ partTailCount d4Counterexample 1 / 2 ∧
    (classicalSymbolD d4Counterexample).bot.length = partTailCount d4Counterexample 1 / 2 + 1 := by
  have hsym : classicalSymbolD d4Counterexample = ⟨[2, 2], [0, 0, 0]⟩ :=
    classicalSymbolD_rigid_d4
  have hL1 : partTailCount d4Counterexample 1 = 4 := by
    rw [d4Counterexample, partTailCount_ofList _ (by decide) (by decide) (by decide)]
    decide
  rw [hsym, hL1]
  decide

/-- Sharp repaired closed formulas and type-$D$ row lengths on the rigid witnesses
`b5Counterexample`, `c4Counterexample`, and `d4Counterexample`. -/
theorem closedFormulas_repair_witnesses :
    closedSymbolB b5Counterexample 3 = classicalSymbolB b5Counterexample ∧
    closedSymbolC c4Counterexample 2 = classicalSymbolC c4Counterexample ∧
    closedSymbolD d4Counterexample 3 = classicalSymbolD d4Counterexample ∧
    ((classicalSymbolD d4Counterexample).top.length = partTailCount d4Counterexample 1 / 2 ∧
      (classicalSymbolD d4Counterexample).bot.length =
        partTailCount d4Counterexample 1 / 2 + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine closedSymbolB_eq_classicalSymbolB
      ((isRigidTypeB_def _).mp b5Counterexample_isRigid).1 ?_
    rw [b5Counterexample, sort_ofList_of_sortedGE_pos _ (by decide) (by decide) (by decide)]
    decide
  · refine closedSymbolC_eq_classicalSymbolC
      ((isRigidTypeC_def _).mp c4Counterexample_isRigid).1 ?_
    rw [c4Counterexample, sort_ofList_of_sortedGE_pos _ (by decide) (by decide) (by decide)]
    decide
  · refine closedSymbolD_eq_classicalSymbolD
      ((isRigidTypeD_def _).mp d4Counterexample_isRigid).1 ?_
    rw [d4Counterexample, sort_ofList_of_sortedGE_pos _ (by decide) (by decide) (by decide)]
    decide
  · exact classicalSymbolD_length ((isRigidTypeD_def _).mp d4Counterexample_isRigid).1

/-! ### 3. Discrepancy 2: Unified closed symbol formula (lines 982–1000) -/

/-- Original sign indicator `\pi_i = (-1)^L (-1)^{i + 1 + t}`. -/
def fbcdPiOrig (L i : ℕ) (t : ℤ) : ℤ :=
  (-1 : ℤ) ^ L * (-1 : ℤ) ^ ((i : ℤ) + 1 + t).natAbs

theorem fbcdPiOrig_def (L i : ℕ) (t : ℤ) :
    fbcdPiOrig L i t = (-1 : ℤ) ^ L * (-1 : ℤ) ^ ((i : ℤ) + 1 + t).natAbs := rfl

/-- Original top-row width `\Delta^T_i = (L + (1 + (-1)^{i+1})/2)/2`. -/
def fbcdDeltaTopOrig (L i : ℕ) : ℚ :=
  ((L : ℚ) + (1 + (-1 : ℚ) ^ (i + 1)) / 2) / 2

theorem fbcdDeltaTopOrig_def (L i : ℕ) :
    fbcdDeltaTopOrig L i = ((L : ℚ) + (1 + (-1 : ℚ) ^ (i + 1)) / 2) / 2 := rfl

/-- Original bottom-row width `\Delta^B_i = (L + (1 + (-1)^i)/2)/2`. -/
def fbcdDeltaBotOrig (L i : ℕ) : ℚ :=
  ((L : ℚ) + (1 + (-1 : ℚ) ^ i) / 2) / 2

theorem fbcdDeltaBotOrig_def (L i : ℕ) :
    fbcdDeltaBotOrig L i = ((L : ℚ) + (1 + (-1 : ℚ) ^ i) / 2) / 2 := rfl

/-- Counterexamples to the unified closed symbol formula:
1. Sign discrepancy: on `b0Witness` (`t = -1`, `i = 1`) and `c1Witness` (`t = 0`, `i = 1`),
   `fbcdPiOrig = 1`, selecting the top row (`(1 + fbcdPiOrig) / 2 = 1`) instead of the bottom row
   (while `b0Witness.classicalSymbolB = ⟨[0], []⟩` and `c1Witness.classicalSymbolC = ⟨[0], [1]⟩`);
2. Missing shift `t` and sign discrepancy: on `c4Counterexample` (`i = 1`),
   `fbcdDeltaBotOrig (c4Counterexample.partTailCount 1) 1 = 5/2 ∉ ℤ`, and on `c1Witness`
   (`i = 1`), `fbcdDeltaTopOrig (c1Witness.partTailCount 1) 1 = 3/2 ∉ ℤ`;
3. Length formula discrepancy: on `b5Counterexample` (`m = 3`, `L(1) = 7`),
   `(m + (1 - (-1)^m) / 2) / 2 = 2 ≠ 4 = b5Counterexample.classicalSymbolB.top.length`. -/
theorem propFbcd_counterexamples :
    (fbcdPiOrig (partTailCount b0Witness 1) 1 (-1) = 1 ∧
      classicalSymbolB b0Witness = ⟨[0], []⟩) ∧
    (fbcdPiOrig (partTailCount c1Witness 1) 1 0 = 1 ∧
      classicalSymbolC c1Witness = ⟨[0], [1]⟩ ∧
      fbcdDeltaTopOrig (partTailCount c1Witness 1) 1 = 3 / 2 ∧
      ¬ (∃ z : ℤ, fbcdDeltaTopOrig (partTailCount c1Witness 1) 1 = (z : ℚ))) ∧
    (fbcdDeltaBotOrig (partTailCount c4Counterexample 1) 1 = 5 / 2 ∧
      ¬ (∃ z : ℤ, fbcdDeltaBotOrig (partTailCount c4Counterexample 1) 1 = (z : ℚ))) ∧
    ((b5Counterexample.parts.sort (· ≥ ·)).getD 0 0 = 3 ∧
      partTailCount b5Counterexample 1 = 7 ∧
      (3 + (1 - (-1 : ℤ) ^ 3).toNat / 2) / 2 = 2 ∧
      (2 : ℕ) ≠ (classicalSymbolB b5Counterexample).top.length ∧
      (classicalSymbolB b5Counterexample).top.length = 4) := by
  have hb0_L1 : partTailCount b0Witness 1 = 1 := by
    rw [b0Witness, partTailCount_ofList _ (by decide) (by decide) (by decide)]
    decide
  have hb0_sym : classicalSymbolB b0Witness = ⟨[0], []⟩ := by
    rw [b0Witness, classicalSymbolB_one]
  have hc1_L1 : partTailCount c1Witness 1 = 2 := by
    rw [c1Witness, partTailCount_ofList _ (by decide) (by decide) (by decide)]
    decide
  have hc1_sym : classicalSymbolC c1Witness = ⟨[0], [1]⟩ := by
    rw [c1Witness]
    exact classicalSymbolC_two_and_one_one.2
  have hc4_L1 : partTailCount c4Counterexample 1 = 5 := by
    rw [c4Counterexample, partTailCount_ofList _ (by decide) (by decide) (by decide)]
    decide
  have hb5_sort : b5Counterexample.parts.sort (· ≥ ·) = [3, 2, 2, 1, 1, 1, 1] :=
    sort_ofList_of_sortedGE_pos _ (by decide) (by decide) (by decide)
  have hb5_L1 : partTailCount b5Counterexample 1 = 7 := by
    rw [b5Counterexample, partTailCount_ofList _ (by decide) (by decide) (by decide)]
    decide
  have hb5_sym : classicalSymbolB b5Counterexample = ⟨[0, 0, 1, 1], [1, 1, 1]⟩ := by
    rw [classicalSymbolB_def, hb5_sort]
    decide
  refine ⟨⟨?_, hb0_sym⟩, ⟨?_, hc1_sym, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, hb5_L1, by decide, ?_, ?_⟩⟩
  · rw [hb0_L1, fbcdPiOrig_def]
    decide
  · rw [hc1_L1, fbcdPiOrig_def]
    decide
  · rw [hc1_L1, fbcdDeltaTopOrig_def]
    norm_num
  · rw [hc1_L1, fbcdDeltaTopOrig_def]
    exact not_exists_intCast_of_two_mul_odd (k := 1) (by norm_num)
  · rw [hc4_L1, fbcdDeltaBotOrig_def]
    norm_num
  · rw [hc4_L1, fbcdDeltaBotOrig_def]
    exact not_exists_intCast_of_two_mul_odd (k := 2) (by norm_num)
  · rw [hb5_sort]
    decide
  · rw [hb5_sym]
    decide
  · rw [hb5_sym]
    decide

/-- Repaired sign indicator `\pi_i = -(-1)^L (-1)^{i + 1 + t}` (matching `P^T = (1 + \pi_i)/2`
and `P^B = (1 - \pi_i)/2`). -/
def fbcdPiSharp (L i : ℕ) (t : ℤ) : ℤ :=
  -fbcdPiOrig L i t

theorem fbcdPiSharp_def (L i : ℕ) (t : ℤ) :
    fbcdPiSharp L i t = -fbcdPiOrig L i t := rfl

/-- Repaired `t`-shifted top-row width `(L + (1 + (-1)^{i + 1 + t}) / 2) / 2`. -/
def fbcdDeltaTopSharp (L i : ℕ) (t : ℤ) : ℕ :=
  (L + (if ((i : ℤ) + t + 1) % 2 = 0 then 1 else 0)) / 2

theorem fbcdDeltaTopSharp_def (L i : ℕ) (t : ℤ) :
    fbcdDeltaTopSharp L i t = (L + (if ((i : ℤ) + t + 1) % 2 = 0 then 1 else 0)) / 2 := rfl

/-- Repaired `t`-shifted bottom-row width `(L - (1 - (-1)^{i + 1 + t}) / 2) / 2`. -/
def fbcdDeltaBotSharp (L i : ℕ) (t : ℤ) : ℕ :=
  (L - (if ((i : ℤ) + t + 1) % 2 = 0 then 0 else 1)) / 2

theorem fbcdDeltaBotSharp_def (L i : ℕ) (t : ℤ) :
    fbcdDeltaBotSharp L i t = (L - (if ((i : ℤ) + t + 1) % 2 = 0 then 0 else 1)) / 2 := rfl

/-- Sharp repair of the column contribution in the unified closed formula: using the negated sign
selector `\pi_i = -(-1)^L (-1)^{i + 1 + t}` with `pTop = (1 + \pi_i) / 2`, `pBot = (1 - \pi_i) / 2`
and shifting `\Delta^T_i`, `\Delta^B_i` by `t` equals `tableColTerm` identically. -/
theorem tableColTerm_eq_sharp_fbcd (tl bl L i : ℕ) (t : ℤ) :
    let pi := fbcdPiSharp L i t
    let pTop := ((1 + pi) / 2).natAbs
    let pBot := ((1 - pi) / 2).natAbs
    tableColTerm tl bl L i t =
      ⟨if pTop = 1 then rightBlock tl 1 (fbcdDeltaTopSharp L i t) 0 else List.replicate tl 0,
       if pBot = 1 then rightBlock bl 1 (fbcdDeltaBotSharp L i t) 0
         else List.replicate bl 0⟩ := by
  dsimp only
  rw [tableColTerm_def, fbcdPiSharp_def, fbcdPiOrig_def, fbcdDeltaTopSharp_def,
    fbcdDeltaBotSharp_def]
  have hmod_natAbs :
      (((-1 : ℤ) ^ ((i : ℤ) + 1 + t).natAbs) = 1 ∧ ((i : ℤ) + t + 1) % 2 = 0) ∨
      (((-1 : ℤ) ^ ((i : ℤ) + 1 + t).natAbs) = -1 ∧ ((i : ℤ) + t + 1) % 2 ≠ 0) := by
    rcases Int.emod_two_eq_zero_or_one ((i : ℤ) + t + 1) with hev | hodd
    · left
      have hna : ((i : ℤ) + 1 + t).natAbs % 2 = 0 := by omega
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hna
      have hpow : (-1 : ℤ) ^ ((i : ℤ) + 1 + t).natAbs = 1 := by
        rw [hk, pow_mul]
        norm_num
      exact ⟨hpow, hev⟩
    · right
      have hna : ((i : ℤ) + 1 + t).natAbs % 2 = 1 := by omega
      have hpow : (-1 : ℤ) ^ ((i : ℤ) + 1 + t).natAbs = -1 := by
        rw [← Nat.div_add_mod ((i : ℤ) + 1 + t).natAbs 2, hna, pow_add, pow_mul]
        norm_num
      exact ⟨hpow, by omega⟩
  have hpowL : ((-1 : ℤ) ^ L = 1 ∧ L % 2 = 0) ∨ ((-1 : ℤ) ^ L = -1 ∧ L % 2 = 1) := by
    rcases Nat.mod_two_eq_zero_or_one L with h0 | h1
    · left
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
      have hpow : (-1 : ℤ) ^ L = 1 := by
        rw [hk, pow_mul]
        norm_num
      exact ⟨hpow, h0⟩
    · right
      have hpow : (-1 : ℤ) ^ L = -1 := by
        rw [← Nat.div_add_mod L 2, h1, pow_add, pow_mul]
        norm_num
      exact ⟨hpow, h1⟩
  rcases hmod_natAbs with ⟨h1, hm1⟩ | ⟨h1, hm1⟩ <;> rcases hpowL with ⟨hL, hLm⟩ | ⟨hL, hLm⟩
  · simp [h1, hm1, hL, hLm]
  · simp [h1, hm1, hL, hLm]
  · simp [h1, hm1, hL, hLm]
  · simp [h1, hm1, hL, hLm]

/-- Sharp length-formula repair on `b5Counterexample`: using `l = b5Counterexample.partTailCount 1`
(`= 7`) in `(l + (1 - (-1)^l) / 2) / 2` gives `4 = b5Counterexample.classicalSymbolB.top.length`
(`classicalSymbolB_length_parity`). -/
theorem propFbcd_length_repair_B5 :
    (classicalSymbolB b5Counterexample).top.length =
      (partTailCount b5Counterexample 1 +
        (1 - (-1 : ℤ) ^ (partTailCount b5Counterexample 1)).toNat / 2) / 2 ∧
    (partTailCount b5Counterexample 1 +
      (1 - (-1 : ℤ) ^ (partTailCount b5Counterexample 1)).toNat / 2) / 2 = 4 := by
  have hpar := classicalSymbolB_length_parity ((isRigidTypeB_def _).mp b5Counterexample_isRigid).1
  have hL1 : partTailCount b5Counterexample 1 = 7 := by
    rw [b5Counterexample, partTailCount_ofList _ (by decide) (by decide) (by decide)]
    decide
  refine ⟨hpar.1, ?_⟩
  rw [hL1]
  decide

/-! ### 4. Discrepancy 3: Row inequalities for type-$C_n$ symbols (lines 1086–1104) -/

/-- Counterexamples to the type-$C_n$ row inequalities in the symbol-inequality proposition:
1. `c1Witness` (`[1, 1]`) has all transposed rows even (`L(1) = 2`), yet `top[0] = 0 < 1 = bot[0]`,
   refuting `\alpha_i \ge \beta_i`;
2. `c2Counterexample` (`[2, 1, 1]`) has all transposed rows odd (`L(1) = 3`, `L(2) = 1`), yet
   `bot[0] = 0 < 1 = top[0]`, refuting `\alpha_i \le \beta_i`. -/
theorem propDual2_counterexamples :
    ((∀ j, 1 ≤ j → j ≤ 1 → Even (partTailCount c1Witness j)) ∧
      classicalSymbolC c1Witness = ⟨[0], [1]⟩ ∧
      (classicalSymbolC c1Witness).top[0]'(by
        rw [c1Witness, classicalSymbolC_two_and_one_one.2]; decide) <
        (classicalSymbolC c1Witness).bot[0]'(by
          rw [c1Witness, classicalSymbolC_two_and_one_one.2]; decide)) ∧
    ((∀ j, 1 ≤ j → j ≤ 2 → Odd (partTailCount c2Counterexample j)) ∧
      classicalSymbolC c2Counterexample = ⟨[1, 1], [0, 0]⟩ ∧
      (classicalSymbolC c2Counterexample).bot[0]'(by
        rw [c2Counterexample, classicalSymbolC_def,
          sort_ofList_of_sortedGE_pos _ (by decide) (by decide) (by decide), padEvenLength_def]
        decide) <
        (classicalSymbolC c2Counterexample).top[0]'(by
          rw [c2Counterexample, classicalSymbolC_def,
            sort_ofList_of_sortedGE_pos _ (by decide) (by decide) (by decide), padEvenLength_def]
          decide)) := by
  have hc1_even : ∀ j, 1 ≤ j → j ≤ 1 → Even (partTailCount c1Witness j) := by
    intro j hj1 hj2
    have hj : j = 1 := by omega
    subst hj
    rw [c1Witness, partTailCount_ofList _ (by decide) (by decide) (by decide)]
    exact ⟨1, by decide⟩
  have hc1_sym : classicalSymbolC c1Witness = ⟨[0], [1]⟩ := by
    rw [c1Witness]
    exact classicalSymbolC_two_and_one_one.2
  have hc2_odd : ∀ j, 1 ≤ j → j ≤ 2 → Odd (partTailCount c2Counterexample j) := by
    intro j hj1 hj2
    rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
    · rw [c2Counterexample,
        partTailCount_ofList _ (by decide) (by decide) (by decide)]
      exact ⟨1, by decide⟩
    · rw [c2Counterexample,
        partTailCount_ofList _ (by decide) (by decide) (by decide)]
      exact ⟨0, by decide⟩
  have hc2_sym : classicalSymbolC c2Counterexample = ⟨[1, 1], [0, 0]⟩ := by
    rw [c2Counterexample, classicalSymbolC_def,
      sort_ofList_of_sortedGE_pos _ (by decide) (by decide) (by decide), padEvenLength_def]
    decide
  refine ⟨⟨hc1_even, hc1_sym, ?_⟩, ⟨hc2_odd, hc2_sym, ?_⟩⟩
  · simp [hc1_sym]
  · simp [hc2_sym]

/-- Sharp repair for the type-$C_n$ row inequalities: even transposed rows imply
`\alpha_i \le \beta_i` (`classicalSymbolC_alpha_le_beta_of_even_tailCounts`), and odd transposed
rows imply `\beta_i \le \alpha_i` (`classicalSymbolC_beta_le_alpha_of_odd_tailCounts`). -/
theorem propDual2_repair :
    (∀ {i : ℕ} (hi : i < (classicalSymbolC c1Witness).top.length),
      (classicalSymbolC c1Witness).top[i] ≤
        (classicalSymbolC c1Witness).bot[i]'(by
          have hlen := classicalSymbolC_length ((isRigidTypeC_def _).mp c1Witness_isRigid).1
          omega)) ∧
    (∀ {i : ℕ} (hi : i < (classicalSymbolC c2Counterexample).top.length),
      (classicalSymbolC c2Counterexample).bot[i]'(by
        have hlen := classicalSymbolC_length ((isRigidTypeC_def _).mp c2Counterexample_isRigid).1
        omega) ≤ (classicalSymbolC c2Counterexample).top[i]) := by
  refine ⟨fun hi ↦ classicalSymbolC_alpha_le_beta_of_even_tailCounts
      ((isRigidTypeC_def _).mp c1Witness_isRigid).1 ?_ hi,
    fun hi ↦ classicalSymbolC_beta_le_alpha_of_odd_tailCounts
      ((isRigidTypeC_def _).mp c2Counterexample_isRigid).1 ?_ hi⟩
  · intro j hj1 hj2
    rw [c1Witness, sort_ofList_of_sortedGE_pos _ (by decide) (by decide) (by decide)] at hj2
    have hj : j = 1 := by simp at hj2; omega
    subst hj
    rw [c1Witness, partTailCount_ofList _ (by decide) (by decide) (by decide)]
    exact ⟨1, by decide⟩
  · intro j hj1 hj2
    rw [c2Counterexample, sort_ofList_of_sortedGE_pos _ (by decide) (by decide) (by decide)] at hj2
    have hj : j = 1 ∨ j = 2 := by simp at hj2; omega
    rcases hj with rfl | rfl
    · rw [c2Counterexample,
        partTailCount_ofList _ (by decide) (by decide) (by decide)]
      exact ⟨1, by decide⟩
    · rw [c2Counterexample,
        partTailCount_ofList _ (by decide) (by decide) (by decide)]
      exact ⟨0, by decide⟩

end Papers.arxiv_1708_07090
