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
# Section 2: Classical Partitions, Symbols, and Prefix Structure (`arXiv:1708.07090v1`)

Formalization of Section 2 of Bao Shou and Qiao Wu, *Construction of the Symbol Invariant of
Partition* (`Construction_of_the_Symbol_Invariant_of_Patition.tex`,
`arXiv:1708.07090v1`, lines 220–492), built on
`PaperLib.RepresentationTheory.NilpotentOrbit.Symbol.{Defs,Blocks,Table,Formula}`:

1. **Rigid partitions and concrete witnesses** (`rigid_witnesses_section2`):
   positive and negative verification of `IsRigidTypeB`, `IsRigidTypeC`, and `IsRigidTypeD` on
   `[3, 2, 2, 1, 1, 1, 1]`, `[2, 2, 2, 1, 1]`, `[3, 2, 2, 1]`, and non-rigid comparisons.
2. **Transposed row parity propositions** (`prop_Pb`, `prop_Pb_remark`, `prop_Pc`, `prop_Pd`):
   parity of `partTailCount 1`, consecutive parity pairs `partTailCount (2 * j)` vs
   `partTailCount (2 * j + 1)` (types $B_n$, $D_n$) and `partTailCount (2 * j - 1)` vs
   `partTailCount (2 * j)` (type $C_n$), parity of the shortest transposed row
   `partTailCount head`, and the type-$B_n$ odd-tail contrapositive remark.
3. **Definition of the classical symbol and $\beta$-number bridge**
   (`def_Dn_strictAnti_and_sortedLE`, `def_Dn_classicalSymbols_sortedLE`,
   `def_Dn_betaNumber_bridge`, `prop_L_remark_total_entries`):
   strictly decreasing shifted sequences, weakly increasing symbol rows, exact identification
   with `YoungDiagram.betaNumber`, and total entry counts of `classicalSymbolB`,
   `classicalSymbolC`, and `classicalSymbolD`.
4. **Symbol prefix-count structure** (`prop_L_B`, `prop_L_C`, `prop_L_D`,
   `prop_L_rigid_second_row_B`, `prop_L_rigid_second_row_C`, `prop_L_rigid_second_row_D`,
   `prop_L_second_row_witnesses`):
   unconditional odd/even counts `((L(k) + 1) / 2, L(k) / 2)` for every `k : ℕ`, branching into
   `(L(k) / 2, L(k) / 2)` when `L(k)` is even and `((L(k) + 1) / 2, (L(k) - 1) / 2)` when `L(k)`
   is odd (and similarly at `k - 1`), together with the proof that under rigidity at any second
   row `k` of a pairwise pattern with `Odd (L(k))`, both `Odd (L(k - 1))` and
   `Odd (l_pad - L(k) + \lambda_{L(k)})` hold unconditionally.
5. **Compact symbol row-length formulas** (`prop_ss_B`, `prop_ss_C`, `prop_ss_D`,
   `prop_ss_compact_int`, `prop_ss_B_rigid`, `prop_ss_C_rigid`, `prop_ss_D_rigid`):
   exact row lengths `(M, M + t)` with `M = (l + (1 - (-1 : ℤ) ^ l).toNat / 2) / 2`,
   `l = partTailCount 1`, and `t = -1, 0, 1` for types $B_n$, $C_n$, and $D_n$.

## Main declarations

- **Rigid partition witnesses**: `Papers.arxiv_1708_07090.rigid_witnesses_section2`.
- **Transposed row parity**: `Papers.arxiv_1708_07090.prop_Pb`,
  `Papers.arxiv_1708_07090.prop_Pb_remark`, `Papers.arxiv_1708_07090.prop_Pc`,
  `Papers.arxiv_1708_07090.prop_Pd`.
- **Symbol monotonicity, $\beta$-numbers, and entry totals**:
  `Papers.arxiv_1708_07090.def_Dn_strictAnti_and_sortedLE`,
  `Papers.arxiv_1708_07090.def_Dn_classicalSymbols_sortedLE`,
  `Papers.arxiv_1708_07090.def_Dn_betaNumber_bridge`,
  `Papers.arxiv_1708_07090.prop_L_remark_total_entries`.
- **Symbol prefix structure**: `Papers.arxiv_1708_07090.prop_L_B`,
  `Papers.arxiv_1708_07090.prop_L_C`, `Papers.arxiv_1708_07090.prop_L_D`,
  `Papers.arxiv_1708_07090.prop_L_rigid_second_row_B`,
  `Papers.arxiv_1708_07090.prop_L_rigid_second_row_C`,
  `Papers.arxiv_1708_07090.prop_L_rigid_second_row_D`,
  `Papers.arxiv_1708_07090.prop_L_second_row_witnesses`.
- **Compact symbol shapes**: `Papers.arxiv_1708_07090.prop_ss_B`,
  `Papers.arxiv_1708_07090.prop_ss_C`, `Papers.arxiv_1708_07090.prop_ss_D`,
  `Papers.arxiv_1708_07090.prop_ss_compact_int`,
  `Papers.arxiv_1708_07090.prop_ss_B_rigid`,
  `Papers.arxiv_1708_07090.prop_ss_C_rigid`,
  `Papers.arxiv_1708_07090.prop_ss_D_rigid`.

## Source correspondence

- `Construction_of_the_Symbol_Invariant_of_Patition.tex`
  (`arXiv:1708.07090v1`, lines 220–492):
  - Section 2.1 (line 228): `rigid_witnesses_section2`.
  - Proposition 1 (lines 232–240) & Remark (line 242): `prop_Pb`, `prop_Pb_remark`.
  - Proposition 2 (lines 246–248): `prop_Pc`.
  - Proposition 3 (lines 250–252): `prop_Pd`.
  - Definition 1 & Remarks (lines 258–303) & Remark (line 459):
    `def_Dn_strictAnti_and_sortedLE`, `def_Dn_classicalSymbols_sortedLE`,
    `def_Dn_betaNumber_bridge`, `prop_L_remark_total_entries`.
  - Proposition 4 (lines 325–352): `prop_L_B`, `prop_L_C`, `prop_L_D`,
    `prop_L_rigid_second_row_B`, `prop_L_rigid_second_row_C`, `prop_L_rigid_second_row_D`,
    `prop_L_second_row_witnesses`.
  - Proposition 5 (lines 463–489): `prop_ss_B`, `prop_ss_C`, `prop_ss_D`,
    `prop_ss_compact_int`, `prop_ss_B_rigid`, `prop_ss_C_rigid`, `prop_ss_D_rigid`.

## Formalization notes

None. Under the paper's standing rigidity assumption (Section 2.1, line 228), every second row
`k` of a pairwise pattern with `Odd (L(k))` automatically satisfies `Odd (L(k - 1))` and
`Odd (l_pad - L(k) + \lambda_{L(k)})` (`prop_L_rigid_second_row_{B,C,D}`), while `prop_L_{B,C,D}`
generalize Proposition 4 to arbitrary `k : ℕ`.
-/

@[expose] public section

namespace Papers.arxiv_1708_07090

open Nat.Partition

/-! ### Internal helpers -/

private lemma getD_step_of_lt_s2 {l : List ℕ}
    (h : ∀ i : Fin l.length, l.getD i 0 ≤ l.getD (i + 1) 0 + 1) :
    ∀ i : ℕ, l.getD i 0 ≤ l.getD (i + 1) 0 + 1 := by
  intro i
  by_cases hi : i < l.length
  · exact h ⟨i, hi⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi), Option.getD_none]
    exact Nat.zero_le _

private lemma count_coe_ne_two_of_forall_s2 {l : List ℕ} (P : ℕ → Prop)
    (h : ∀ a ∈ l, P a → l.count a ≠ 2) :
    ∀ a : ℕ, P a → (l : Multiset ℕ).count a ≠ 2 := by
  intro a ha
  rw [Multiset.coe_count]
  by_cases hm : a ∈ l
  · exact h a hm ha
  · rw [List.count_eq_zero.mpr hm]
    decide

private lemma isRigidTypeB_of_pos_sortedGE_s2 {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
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
  refine ⟨fun k hk ↦ ?_, getD_step_of_lt_s2 hstep, count_coe_ne_two_of_forall_s2 Odd hodd⟩
  rw [Multiset.coe_count]
  exact heven k hk

private lemma isRigidTypeC_of_pos_sortedGE_s2 {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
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
  refine ⟨fun k hk ↦ ?_, getD_step_of_lt_s2 hstep, count_coe_ne_two_of_forall_s2 Even heven⟩
  rw [Multiset.coe_count]
  exact hodd k hk

private lemma isRigidTypeD_of_pos_sortedGE_s2 {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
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
  refine ⟨fun k hk ↦ ?_, getD_step_of_lt_s2 hstep, count_coe_ne_two_of_forall_s2 Odd hodd⟩
  rw [Multiset.coe_count]
  exact heven k hk

private lemma sortedGE_append_zero_s2 {l : List ℕ} (hsort : l.SortedGE) :
    (l ++ [0]).SortedGE := by
  rw [List.sortedGE_iff_pairwise, List.pairwise_append]
  exact ⟨hsort.pairwise, by simp, fun a _ b hb ↦ by simp at hb; omega⟩

private lemma filter_ge_length_iff_s2 {l : List ℕ} (hsort : l.SortedGE) (m : ℕ) {i : ℕ}
    (hi : i < l.length) :
    m ≤ l[i] ↔ i < (l.filter fun x ↦ decide (m ≤ x)).length := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    have htsort : t.SortedGE := hsort.pairwise.tail.sortedGE
    rw [List.filter_cons]
    by_cases ha : m ≤ a
    · rw [ite_eq_left (decide_eq_true ha), List.length_cons]
      cases i with
      | zero => simp [ha]
      | succ i =>
        simp only [List.getElem_cons_succ]
        rw [Nat.succ_lt_succ_iff]
        exact ih htsort (by simpa using hi)
    · have hnil : t.filter (fun x ↦ decide (m ≤ x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        have hxa := (List.pairwise_cons.mp hsort.pairwise).1 x hx
        simp only [decide_eq_true_eq]
        omega
      rw [ite_eq_right (by simp [ha]), hnil, List.length_nil]
      cases i with
      | zero => simp [ha]
      | succ i =>
        have hle := (List.pairwise_cons.mp hsort.pairwise).1 _
          (List.getElem_mem (by simpa using hi))
        simp only [List.getElem_cons_succ]
        omega

private lemma getD_partTailCount_sub_one_eq_of_noGap_s2 {N : ℕ} (μ : N.Partition)
    (hgap : ∀ i : ℕ, (μ.parts.sort (· ≥ ·)).getD i 0 ≤
      (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1)
    {k : ℕ} (hk : 1 ≤ k) (hpos : 0 < partTailCount μ k) :
    (μ.parts.sort (· ≥ ·)).getD (partTailCount μ k - 1) 0 = k := by
  set l := μ.parts.sort (· ≥ ·)
  set L := partTailCount μ k
  have hsort : l.SortedGE := (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE
  have hL_le : L ≤ l.length := by
    rw [← partTailCount_one]
    exact partTailCount_anti μ hk
  have hfilt : L = (l.filter fun x ↦ decide (k ≤ x)).length := partTailCount_eq_count_ge_list μ k
  have hidx : L - 1 < l.length := by omega
  have hge : k ≤ l[L - 1]'hidx := by
    refine (filter_ge_length_iff_s2 hsort k hidx).mpr ?_
    omega
  have hget : l.getD (L - 1) 0 = l[L - 1]'hidx := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
  have hnext : l.getD L 0 ≤ k - 1 := by
    by_cases hLlt : L < l.length
    · have hnot : ¬ k ≤ l[L]'hLlt := fun h ↦ by
        have hlt := (filter_ge_length_iff_s2 hsort k hLlt).mp h
        omega
      have hgetL : l.getD L 0 = l[L]'hLlt := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLlt]
      omega
    · have hgetL : l.getD L 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hLlt)]
      omega
  have hg := hgap (L - 1)
  rw [show L - 1 + 1 = L by omega] at hg
  omega

private lemma prefix_counts_dichotomy_s2 (L oddCnt evenCnt : ℕ → ℕ)
    (h : ∀ m : ℕ, oddCnt m = (L m + 1) / 2 ∧ evenCnt m = L m / 2) (k : ℕ) :
    (oddCnt k = (L k + 1) / 2 ∧ evenCnt k = L k / 2) ∧
      (Even (L k) → oddCnt k = L k / 2 ∧ evenCnt k = L k / 2) ∧
      (Odd (L k) → oddCnt k = (L k + 1) / 2 ∧ evenCnt k = (L k - 1) / 2) ∧
      (Even (L (k - 1)) →
        oddCnt (k - 1) = L (k - 1) / 2 ∧ evenCnt (k - 1) = L (k - 1) / 2) ∧
      (Odd (L (k - 1)) →
        oddCnt (k - 1) = (L (k - 1) + 1) / 2 ∧ evenCnt (k - 1) = (L (k - 1) - 1) / 2) := by
  refine ⟨h k, ?_, ?_, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    have hk := h k
    omega
  · rintro ⟨r, hr⟩
    have hk := h k
    omega
  · rintro ⟨r, hr⟩
    have hk := h (k - 1)
    omega
  · rintro ⟨r, hr⟩
    have hk := h (k - 1)
    omega

private lemma parity_correction_eq_mod_two_s2 (l : ℕ) :
    (1 - (-1 : ℤ) ^ l).toNat / 2 = l % 2 := by
  rcases Nat.even_or_odd l with hl | hl
  · rw [hl.neg_one_pow, Nat.even_iff.mp hl]
    decide
  · rw [hl.neg_one_pow, Nat.odd_iff.mp hl]
    decide

/-! ### 1. Rigid partitions and concrete witnesses (Section 2.1) -/

/-- Positive and negative witnesses for `IsRigidTypeB`, `IsRigidTypeC`, and `IsRigidTypeD` on
`[3, 2, 2, 1, 1, 1, 1]` (rigid $B_5$), `[2, 2, 2, 1, 1]` (rigid $C_4$, non-rigid $D_4$),
`[3, 2, 2, 1]` (rigid $D_4$, non-rigid $C_4$), `[3, 3, 2, 2, 1]` (odd part `3` of multiplicity `2`),
`[2, 2, 1, 1]` (even part `2` of multiplicity `2`), and `[4, 4]` (gap at `0`). -/
theorem rigid_witnesses_section2 :
    (ofList [3, 2, 2, 1, 1, 1, 1] (by decide) : (2 * 5 + 1).Partition).IsRigidTypeB ∧
      ¬ (ofList [3, 3, 2, 2, 1] (by decide) : (2 * 5 + 1).Partition).IsRigidTypeB ∧
      (ofList [2, 2, 2, 1, 1] (by decide) : (2 * 4).Partition).IsRigidTypeC ∧
      ¬ (ofList [2, 2, 1, 1] (by decide) : (2 * 3).Partition).IsRigidTypeC ∧
      ¬ (ofList [3, 2, 2, 1] (by decide) : (2 * 4).Partition).IsRigidTypeC ∧
      (IsRigidTypeD (ofList [3, 2, 2, 1] (by decide) : (2 * 4).Partition)) ∧
      ¬ (IsRigidTypeD (ofList [2, 2, 2, 1, 1] (by decide) : (2 * 4).Partition)) ∧
      ¬ (IsRigidTypeD (ofList [4, 4] (by decide) : (2 * 4).Partition)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isRigidTypeB_of_pos_sortedGE_s2 [3, 2, 2, 1, 1, 1, 1] (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · intro h
    have hcnt := ((isRigidTypeB_def _).mp h).2.2 3 (by decide)
    rw [ofList_parts_of_pos _ (by decide) (by decide)] at hcnt
    exact hcnt (by decide)
  · exact isRigidTypeC_of_pos_sortedGE_s2 [2, 2, 2, 1, 1] (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · intro h
    have hcnt := ((isRigidTypeC_def _).mp h).2.2 2 (by decide)
    rw [ofList_parts_of_pos _ (by decide) (by decide)] at hcnt
    exact hcnt (by decide)
  · intro h
    have hodd := ((isRigidTypeC_def _).mp h).1 3 (by decide)
    rw [ofList_parts_of_pos _ (by decide) (by decide)] at hodd
    revert hodd
    decide
  · exact isRigidTypeD_of_pos_sortedGE_s2 [3, 2, 2, 1] (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · intro h
    have hev := ((isRigidTypeD_def _).mp h).1 2 (by decide)
    rw [ofList_parts_of_pos _ (by decide) (by decide)] at hev
    revert hev
    decide
  · intro h
    have hgap := ((isRigidTypeD_def _).mp h).2.1 1
    have hsort :
        (ofList [4, 4] (by decide) : (2 * 4).Partition).parts.sort (· ≥ ·) = [4, 4] :=
      sort_ofList_of_sortedGE_pos [4, 4] (by decide) (by decide) (by decide)
    rw [hsort] at hgap
    simp at hgap

/-! ### 2. Transposed row parity propositions (`Pb`, `Pc`, `Pd`) -/

/-- Parity structure of transposed row lengths for a rigid type-$B_n$ partition (`Pb`):
`L(1)` is odd, `L(2j) ≡ L(2j + 1) (mod 2)` for all `1 ≤ j`, and if the largest part
(number of transposed rows) is even, then the shortest transposed row `L(head)` is even. -/
theorem prop_Pb {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB) :
    Odd (partTailCount ν 1) ∧
      (∀ j : ℕ, 1 ≤ j →
        partTailCount ν (2 * j) % 2 = partTailCount ν (2 * j + 1) % 2) ∧
      (Even ((ν.parts.sort (· ≥ ·)).getD 0 0) →
        Even (partTailCount ν ((ν.parts.sort (· ≥ ·)).getD 0 0))) := by
  have hE : ν.IsEvenPartEvenMult := ((isRigidTypeB_def ν).mp hν).1
  refine ⟨odd_partTailCount_one_of_isEvenPartEvenMult hE, ?_, ?_⟩
  · intro j _
    exact partTailCount_mod_two_eq_of_isEvenPartEvenMult hE (even_two_mul j)
  · intro heven
    exact even_partTailCount_last_of_even_head_of_isEvenPartEvenMult hE rfl heven

/-- Contrapositive remark for rigid type-$B_n$ partitions: if the shortest transposed row
`L(head)` is odd, then the largest part `head` (the number of transposed rows) is odd. -/
theorem prop_Pb_remark {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB) :
    let head := (ν.parts.sort (· ≥ ·)).getD 0 0
    Odd (partTailCount ν head) → Odd head := by
  intro head hodd
  exact odd_head_of_odd_partTailCount_last ((isRigidTypeB_def ν).mp hν).1 rfl hodd

/-- Parity structure of transposed row lengths for a rigid type-$C_n$ partition (`Pc`):
`L(2j - 1) ≡ L(2j) (mod 2)` for all `1 ≤ j`, and if the largest part `head` is odd, then the
shortest transposed row `L(head)` is even. -/
theorem prop_Pc {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) :
    (∀ j : ℕ, 1 ≤ j →
      partTailCount μ (2 * j - 1) % 2 = partTailCount μ (2 * j) % 2) ∧
      (Odd ((μ.parts.sort (· ≥ ·)).getD 0 0) →
        Even (partTailCount μ ((μ.parts.sort (· ≥ ·)).getD 0 0))) := by
  have hO : μ.IsOddPartEvenMult := ((isRigidTypeC_def μ).mp hμ).1
  refine ⟨?_, ?_⟩
  · intro j hj
    have hodd : Odd (2 * j - 1) := ⟨j - 1, by omega⟩
    have hmod := partTailCount_mod_two_eq_of_isOddPartEvenMult hO hodd
    rwa [show 2 * j - 1 + 1 = 2 * j by omega] at hmod
  · intro hodd
    exact even_partTailCount_last_of_odd_head_of_isOddPartEvenMult hO rfl hodd

/-- Parity structure of transposed row lengths for a rigid type-$D_n$ partition (`Pd`):
`L(1)` is even, `L(2j) ≡ L(2j + 1) (mod 2)` for all `1 ≤ j`, and if the largest part `head` is
even, then the shortest transposed row `L(head)` is even. -/
theorem prop_Pd {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) :
    Even (partTailCount μ 1) ∧
      (∀ j : ℕ, 1 ≤ j →
        partTailCount μ (2 * j) % 2 = partTailCount μ (2 * j + 1) % 2) ∧
      (Even ((μ.parts.sort (· ≥ ·)).getD 0 0) →
        Even (partTailCount μ ((μ.parts.sort (· ≥ ·)).getD 0 0))) := by
  have hE : μ.IsEvenPartEvenMult := ((isRigidTypeD_def μ).mp hμ).1
  refine ⟨even_partTailCount_one_of_isEvenPartEvenMult hE, ?_, ?_⟩
  · intro j _
    exact partTailCount_mod_two_eq_of_isEvenPartEvenMult hE (even_two_mul j)
  · intro heven
    exact even_partTailCount_last_of_even_head_of_isEvenPartEvenMult hE rfl heven

/-! ### 3. Definition of classical symbols, $\beta$-number bridge, and entry totals -/

/-- For any weakly decreasing list `l`, `shiftedSeq l` is strictly decreasing and both rows of
`symbolOfList l` are weakly increasing. -/
theorem def_Dn_strictAnti_and_sortedLE {l : List ℕ} (hsort : l.SortedGE) :
    (shiftedSeq l).Pairwise (· > ·) ∧
      (symbolOfList l).top.SortedLE ∧
      (symbolOfList l).bot.SortedLE :=
  ⟨shiftedSeq_strictAnti_of_sortedGE hsort,
    symbolOfList_top_sortedLE hsort,
    symbolOfList_bot_sortedLE hsort⟩

/-- Strict decrease of the shifted sequence and weak increase of both symbol rows for
`classicalSymbolB`, `classicalSymbolC`, and `classicalSymbolD`. -/
theorem def_Dn_classicalSymbols_sortedLE {n : ℕ} (ν : (2 * n + 1).Partition)
    (μ : (2 * n).Partition) :
    ((shiftedSeq (ν.parts.sort (· ≥ ·))).Pairwise (· > ·) ∧
      (classicalSymbolB ν).top.SortedLE ∧ (classicalSymbolB ν).bot.SortedLE) ∧
    ((shiftedSeq (padEvenLength (μ.parts.sort (· ≥ ·)))).Pairwise (· > ·) ∧
      (classicalSymbolC μ).top.SortedLE ∧ (classicalSymbolC μ).bot.SortedLE) ∧
    ((shiftedSeq (μ.parts.sort (· ≥ ·) ++ [0])).Pairwise (· > ·) ∧
      (classicalSymbolD μ).top.SortedLE ∧ (classicalSymbolD μ).bot.SortedLE) := by
  have hsortB : (ν.parts.sort (· ≥ ·)).SortedGE :=
    (Multiset.pairwise_sort ν.parts (· ≥ ·)).sortedGE
  have hsortC : (padEvenLength (μ.parts.sort (· ≥ ·))).SortedGE :=
    padEvenLength_sortedGE (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE
  have hsortD : (μ.parts.sort (· ≥ ·) ++ [0]).SortedGE :=
    sortedGE_append_zero_s2 (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE
  rw [classicalSymbolB_def, classicalSymbolC_def, classicalSymbolD_def]
  exact ⟨def_Dn_strictAnti_and_sortedLE hsortB,
    def_Dn_strictAnti_and_sortedLE hsortC,
    def_Dn_strictAnti_and_sortedLE hsortD⟩

/-- Identification of `shiftedSeq` (unpadded, even-length padded, and zero-appended) with
`YoungDiagram.betaNumber` on `YoungDiagram.ofPartition μ`. -/
theorem def_Dn_betaNumber_bridge {N : ℕ} (μ : N.Partition) :
    (∀ (k : ℕ) (hk : k < (μ.parts.sort (· ≥ ·)).length),
      (shiftedSeq (μ.parts.sort (· ≥ ·)))[k]'(by rw [shiftedSeq_length]; exact hk) =
        (YoungDiagram.ofPartition μ).betaNumber (μ.parts.sort (· ≥ ·)).length k) ∧
    (∀ (k : ℕ) (hk : k < (padEvenLength (μ.parts.sort (· ≥ ·))).length),
      (shiftedSeq (padEvenLength (μ.parts.sort (· ≥ ·))))[k]'(by
        rw [shiftedSeq_length]; exact hk) =
        (YoungDiagram.ofPartition μ).betaNumber
          (padEvenLength (μ.parts.sort (· ≥ ·))).length k) ∧
    (∀ (k : ℕ) (hk : k < (μ.parts.sort (· ≥ ·) ++ [0]).length),
      (shiftedSeq (μ.parts.sort (· ≥ ·) ++ [0]))[k]'(by rw [shiftedSeq_length]; exact hk) =
        (YoungDiagram.ofPartition μ).betaNumber ((μ.parts.sort (· ≥ ·)).length + 1) k) := by
  set l := μ.parts.sort (· ≥ ·)
  have happend : ∀ (k : ℕ) (hk : k < (l ++ [0]).length),
      (shiftedSeq (l ++ [0]))[k]'(by rw [shiftedSeq_length]; exact hk) =
        (YoungDiagram.ofPartition μ).betaNumber (l.length + 1) k := by
    intro k hk
    rw [shiftedSeq_getElem (l ++ [0]) hk, YoungDiagram.betaNumber_def,
      YoungDiagram.rowLen_ofPartition, List.length_append, List.length_singleton]
    have hk' : k < l.length + 1 := by
      simpa only [List.length_append, List.length_singleton] using hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk') with hlt | rfl
    · rw [List.getElem_append_left hlt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt, Option.getD_some, Nat.add_comm]
    · rw [List.getElem_append_right le_rfl, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none le_rfl, Option.getD_none, Nat.add_comm]
      simp
  refine ⟨fun k hk ↦ shiftedSeq_eq_betaNumber μ hk, fun k hk ↦ ?_, happend⟩
  by_cases hodd : (μ.parts.sort (· ≥ ·)).length % 2 = 1
  · have hpad : padEvenLength (μ.parts.sort (· ≥ ·)) = μ.parts.sort (· ≥ ·) ++ [0] := by
      rw [padEvenLength_def, ite_eq_left hodd]
    simp only [hpad] at hk ⊢
    simpa only [List.length_append, List.length_singleton] using happend k hk
  · have hpad : padEvenLength (μ.parts.sort (· ≥ ·)) = μ.parts.sort (· ≥ ·) := by
      rw [padEvenLength_def, ite_eq_right hodd]
    simp only [hpad] at hk ⊢
    exact shiftedSeq_eq_betaNumber μ hk

/-- Total number of entries in `classicalSymbolB`, `classicalSymbolC`, and `classicalSymbolD`
equals the corresponding padded partition length. -/
theorem prop_L_remark_total_entries {n : ℕ} (ν : (2 * n + 1).Partition)
    (μ : (2 * n).Partition) :
    (classicalSymbolB ν).top.length + (classicalSymbolB ν).bot.length = partTailCount ν 1 ∧
      (classicalSymbolC μ).top.length + (classicalSymbolC μ).bot.length =
        (padEvenLength (μ.parts.sort (· ≥ ·))).length ∧
      (classicalSymbolD μ).top.length + (classicalSymbolD μ).bot.length =
        partTailCount μ 1 + 1 := by
  rw [classicalSymbolB_def, classicalSymbolC_def, classicalSymbolD_def,
    symbolOfList_top_length_add_bot_length, symbolOfList_top_length_add_bot_length,
    symbolOfList_top_length_add_bot_length, partTailCount_one, partTailCount_one,
    List.length_append, List.length_singleton]
  exact ⟨rfl, rfl, rfl⟩

/-! ### 4. Symbol prefix-count structure (`L`) -/

/-- Symbol prefix-count structure for rigid type-$B_n$ partitions (`L`): for every `k : ℕ`, the
first `L(k) = ν.partTailCount k` terms of `shiftedSeq (ν.parts.sort (· ≥ ·))` contain
`(L(k) + 1) / 2` odd numbers and `L(k) / 2` even numbers, yielding `(L(m) / 2, L(m) / 2)` when
`L(m)` is even and `((L(m) + 1) / 2, (L(m) - 1) / 2)` when `L(m)` is odd (for both `m = k` and
`m = k - 1`). -/
theorem prop_L_B {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB) (k : ℕ) :
    let seq := shiftedSeq (ν.parts.sort (· ≥ ·))
    let oddCnt (m : ℕ) :=
      ((seq.take (partTailCount ν m)).filter fun x ↦ decide (x % 2 = 1)).length
    let evenCnt (m : ℕ) :=
      ((seq.take (partTailCount ν m)).filter fun x ↦ decide (x % 2 = 0)).length
    (oddCnt k = (partTailCount ν k + 1) / 2 ∧ evenCnt k = partTailCount ν k / 2) ∧
      (Even (partTailCount ν k) →
        oddCnt k = partTailCount ν k / 2 ∧ evenCnt k = partTailCount ν k / 2) ∧
      (Odd (partTailCount ν k) →
        oddCnt k = (partTailCount ν k + 1) / 2 ∧
          evenCnt k = (partTailCount ν k - 1) / 2) ∧
      (Even (partTailCount ν (k - 1)) →
        oddCnt (k - 1) = partTailCount ν (k - 1) / 2 ∧
          evenCnt (k - 1) = partTailCount ν (k - 1) / 2) ∧
      (Odd (partTailCount ν (k - 1)) →
        oddCnt (k - 1) = (partTailCount ν (k - 1) + 1) / 2 ∧
          evenCnt (k - 1) = (partTailCount ν (k - 1) - 1) / 2) := by
  have hE : ν.IsEvenPartEvenMult := ((isRigidTypeB_def ν).mp hν).1
  have hodd : (ν.parts.sort (· ≥ ·)).length % 2 = 1 :=
    length_sort_parts_odd_of_isEvenPartEvenMult ν hE
  exact prefix_counts_dichotomy_s2 (partTailCount ν) _ _
    (shiftedSeq_take_partTailCount_counts_isEvenPartEvenMult hE (Or.inl rfl) hodd) k

/-- Symbol prefix-count structure for rigid type-$C_n$ partitions (`L`): for every `k : ℕ`, the
first `L(k) = μ.partTailCount k` terms of `shiftedSeq (padEvenLength (μ.parts.sort (· ≥ ·)))`
contain `(L(k) + 1) / 2` odd numbers and `L(k) / 2` even numbers, yielding `(L(m) / 2, L(m) / 2)`
when `L(m)` is even and `((L(m) + 1) / 2, (L(m) - 1) / 2)` when `L(m)` is odd (for both `m = k`
and `m = k - 1`). -/
theorem prop_L_C {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) (k : ℕ) :
    let seq := shiftedSeq (padEvenLength (μ.parts.sort (· ≥ ·)))
    let oddCnt (m : ℕ) :=
      ((seq.take (partTailCount μ m)).filter fun x ↦ decide (x % 2 = 1)).length
    let evenCnt (m : ℕ) :=
      ((seq.take (partTailCount μ m)).filter fun x ↦ decide (x % 2 = 0)).length
    (oddCnt k = (partTailCount μ k + 1) / 2 ∧ evenCnt k = partTailCount μ k / 2) ∧
      (Even (partTailCount μ k) →
        oddCnt k = partTailCount μ k / 2 ∧ evenCnt k = partTailCount μ k / 2) ∧
      (Odd (partTailCount μ k) →
        oddCnt k = (partTailCount μ k + 1) / 2 ∧
          evenCnt k = (partTailCount μ k - 1) / 2) ∧
      (Even (partTailCount μ (k - 1)) →
        oddCnt (k - 1) = partTailCount μ (k - 1) / 2 ∧
          evenCnt (k - 1) = partTailCount μ (k - 1) / 2) ∧
      (Odd (partTailCount μ (k - 1)) →
        oddCnt (k - 1) = (partTailCount μ (k - 1) + 1) / 2 ∧
          evenCnt (k - 1) = (partTailCount μ (k - 1) - 1) / 2) := by
  have hO : μ.IsOddPartEvenMult := ((isRigidTypeC_def μ).mp hμ).1
  exact prefix_counts_dichotomy_s2 (partTailCount μ) _ _
    (shiftedSeq_take_partTailCount_counts_isOddPartEvenMult hO) k

/-- Symbol prefix-count structure for rigid type-$D_n$ partitions (`L`): for every `k : ℕ`, the
first `L(k) = μ.partTailCount k` terms of `shiftedSeq (μ.parts.sort (· ≥ ·) ++ [0])` contain
`(L(k) + 1) / 2` odd numbers and `L(k) / 2` even numbers, yielding `(L(m) / 2, L(m) / 2)` when
`L(m)` is even and `((L(m) + 1) / 2, (L(m) - 1) / 2)` when `L(m)` is odd (for both `m = k` and
`m = k - 1`). -/
theorem prop_L_D {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) (k : ℕ) :
    let seq := shiftedSeq (μ.parts.sort (· ≥ ·) ++ [0])
    let oddCnt (m : ℕ) :=
      ((seq.take (partTailCount μ m)).filter fun x ↦ decide (x % 2 = 1)).length
    let evenCnt (m : ℕ) :=
      ((seq.take (partTailCount μ m)).filter fun x ↦ decide (x % 2 = 0)).length
    (oddCnt k = (partTailCount μ k + 1) / 2 ∧ evenCnt k = partTailCount μ k / 2) ∧
      (Even (partTailCount μ k) →
        oddCnt k = partTailCount μ k / 2 ∧ evenCnt k = partTailCount μ k / 2) ∧
      (Odd (partTailCount μ k) →
        oddCnt k = (partTailCount μ k + 1) / 2 ∧
          evenCnt k = (partTailCount μ k - 1) / 2) ∧
      (Even (partTailCount μ (k - 1)) →
        oddCnt (k - 1) = partTailCount μ (k - 1) / 2 ∧
          evenCnt (k - 1) = partTailCount μ (k - 1) / 2) ∧
      (Odd (partTailCount μ (k - 1)) →
        oddCnt (k - 1) = (partTailCount μ (k - 1) + 1) / 2 ∧
          evenCnt (k - 1) = (partTailCount μ (k - 1) - 1) / 2) := by
  have hE : μ.IsEvenPartEvenMult := ((isRigidTypeD_def μ).mp hμ).1
  have heven : (μ.parts.sort (· ≥ ·)).length % 2 = 0 :=
    length_sort_parts_even_of_isEvenPartEvenMult μ hE
  have hodd : (μ.parts.sort (· ≥ ·) ++ [0]).length % 2 = 1 := by
    simp only [List.length_append, List.length_singleton]
    omega
  exact prefix_counts_dichotomy_s2 (partTailCount μ) _ _
    (shiftedSeq_take_partTailCount_counts_isEvenPartEvenMult hE (Or.inr rfl) hodd) k

/-- For every rigid type-$B_n$ partition `ν` and every `j : ℕ` (in particular, every second row
`k = 2 * j + 1` with `1 ≤ j` of a pairwise pattern), `Odd (ν.partTailCount k)` forces
`Odd (ν.partTailCount (k - 1))`, `l.getD (ν.partTailCount k - 1) 0 = k`, and
`Odd (l.length - ν.partTailCount k + l.getD (ν.partTailCount k - 1) 0)`. -/
theorem prop_L_rigid_second_row_B {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB)
    {j : ℕ} (hodd : Odd (partTailCount ν (2 * j + 1))) :
    let k := 2 * j + 1
    let l := ν.parts.sort (· ≥ ·)
    Odd (partTailCount ν (k - 1)) ∧
      l.getD (partTailCount ν k - 1) 0 = k ∧
      Odd (l.length - partTailCount ν k + l.getD (partTailCount ν k - 1) 0) := by
  have hrig := (isRigidTypeB_def ν).mp hν
  have hE := hrig.1
  have hgap := hrig.2.1
  have hlen_odd : Odd (ν.parts.sort (· ≥ ·)).length := by
    rw [← partTailCount_one]
    exact odd_partTailCount_one_of_isEvenPartEvenMult hE
  have hprev_mod : partTailCount ν (2 * j) % 2 = partTailCount ν (2 * j + 1) % 2 :=
    partTailCount_mod_two_eq_of_isEvenPartEvenMult hE (even_two_mul j)
  have hprev_odd : Odd (partTailCount ν (2 * j)) :=
    Nat.odd_iff.mpr (by rw [hprev_mod]; exact Nat.odd_iff.mp hodd)
  have hL_pos : 0 < partTailCount ν (2 * j + 1) := by
    obtain ⟨r, hr⟩ := hodd
    omega
  have hL_le : partTailCount ν (2 * j + 1) ≤ (ν.parts.sort (· ≥ ·)).length := by
    rw [← partTailCount_one]
    exact partTailCount_anti ν (by omega)
  have hlam := getD_partTailCount_sub_one_eq_of_noGap_s2 ν hgap (by omega) hL_pos
  dsimp only
  rw [show 2 * j + 1 - 1 = 2 * j by omega, hlam]
  refine ⟨hprev_odd, rfl, ?_⟩
  obtain ⟨a, ha⟩ := hlen_odd
  obtain ⟨b, hb⟩ := hodd
  rw [Nat.odd_iff]
  omega

/-- For every rigid type-$C_n$ partition `μ` and every second row `k = 2 * j` (`1 ≤ j`) of a
pairwise pattern, `Odd (μ.partTailCount k)` forces `Odd (μ.partTailCount (k - 1))`,
`l.getD (μ.partTailCount k - 1) 0 = k`, `pad.getD (μ.partTailCount k - 1) 0 = k`, and
`Odd (pad.length - μ.partTailCount k + pad.getD (μ.partTailCount k - 1) 0)` for
`pad = padEvenLength (μ.parts.sort (· ≥ ·))`. -/
theorem prop_L_rigid_second_row_C {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC)
    {j : ℕ} (hj : 1 ≤ j) (hodd : Odd (partTailCount μ (2 * j))) :
    let k := 2 * j
    let l := μ.parts.sort (· ≥ ·)
    let pad := padEvenLength l
    Odd (partTailCount μ (k - 1)) ∧
      l.getD (partTailCount μ k - 1) 0 = k ∧
      pad.getD (partTailCount μ k - 1) 0 = k ∧
      Odd (pad.length - partTailCount μ k + pad.getD (partTailCount μ k - 1) 0) := by
  have hrig := (isRigidTypeC_def μ).mp hμ
  have hO := hrig.1
  have hgap := hrig.2.1
  have hprev_mod : partTailCount μ (2 * j - 1) % 2 = partTailCount μ (2 * j) % 2 := by
    have hodd_idx : Odd (2 * j - 1) := ⟨j - 1, by omega⟩
    have hmod := partTailCount_mod_two_eq_of_isOddPartEvenMult hO hodd_idx
    rwa [show 2 * j - 1 + 1 = 2 * j by omega] at hmod
  have hprev_odd : Odd (partTailCount μ (2 * j - 1)) :=
    Nat.odd_iff.mpr (by rw [hprev_mod]; exact Nat.odd_iff.mp hodd)
  have hL_pos : 0 < partTailCount μ (2 * j) := by
    obtain ⟨r, hr⟩ := hodd
    omega
  have hL_le : partTailCount μ (2 * j) ≤ (μ.parts.sort (· ≥ ·)).length := by
    rw [← partTailCount_one]
    exact partTailCount_anti μ (by omega)
  have hlam := getD_partTailCount_sub_one_eq_of_noGap_s2 μ hgap (by omega) hL_pos
  have hidx : partTailCount μ (2 * j) - 1 < (μ.parts.sort (· ≥ ·)).length := by omega
  have hpad_get : (padEvenLength (μ.parts.sort (· ≥ ·))).getD (partTailCount μ (2 * j) - 1) 0 =
      (μ.parts.sort (· ≥ ·)).getD (partTailCount μ (2 * j) - 1) 0 := by
    rw [padEvenLength_def]
    split_ifs with hp
    · have hidx_pad :
          partTailCount μ (2 * j) - 1 < (μ.parts.sort (· ≥ ·) ++ [0]).length := by
        rw [List.length_append, List.length_singleton]
        omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_pad,
        List.getElem?_eq_getElem hidx, List.getElem_append_left hidx]
    · rfl
  have hpad_len : (padEvenLength (μ.parts.sort (· ≥ ·))).length % 2 = 0 :=
    padEvenLength_length_even _
  have hL_le_pad : partTailCount μ (2 * j) ≤ (padEvenLength (μ.parts.sort (· ≥ ·))).length := by
    rw [padEvenLength_def]
    split_ifs
    · rw [List.length_append, List.length_singleton]; omega
    · exact hL_le
  dsimp only
  refine ⟨hprev_odd, hlam, hpad_get.trans hlam, ?_⟩
  rw [hpad_get, hlam, Nat.odd_iff]
  obtain ⟨r, hr⟩ := hodd
  omega

/-- For every rigid type-$D_n$ partition `μ` and every second row `k = 2 * j + 1` of a pairwise
pattern, `Odd (μ.partTailCount k)` forces `Odd (μ.partTailCount (k - 1))`,
`l.getD (μ.partTailCount k - 1) 0 = k`, `pad.getD (μ.partTailCount k - 1) 0 = k`, and
`Odd (pad.length - μ.partTailCount k + pad.getD (μ.partTailCount k - 1) 0)` for
`pad = μ.parts.sort (· ≥ ·) ++ [0]`. -/
theorem prop_L_rigid_second_row_D {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ)
    {j : ℕ} (hodd : Odd (partTailCount μ (2 * j + 1))) :
    let k := 2 * j + 1
    let l := μ.parts.sort (· ≥ ·)
    let pad := l ++ [0]
    Odd (partTailCount μ (k - 1)) ∧
      l.getD (partTailCount μ k - 1) 0 = k ∧
      pad.getD (partTailCount μ k - 1) 0 = k ∧
      Odd (pad.length - partTailCount μ k + pad.getD (partTailCount μ k - 1) 0) := by
  have hrig := (isRigidTypeD_def μ).mp hμ
  have hE := hrig.1
  have hgap := hrig.2.1
  have hlen_even : (μ.parts.sort (· ≥ ·)).length % 2 = 0 :=
    length_sort_parts_even_of_isEvenPartEvenMult μ hE
  have hprev_mod : partTailCount μ (2 * j) % 2 = partTailCount μ (2 * j + 1) % 2 :=
    partTailCount_mod_two_eq_of_isEvenPartEvenMult hE (even_two_mul j)
  have hprev_odd : Odd (partTailCount μ (2 * j)) :=
    Nat.odd_iff.mpr (by rw [hprev_mod]; exact Nat.odd_iff.mp hodd)
  have hL_pos : 0 < partTailCount μ (2 * j + 1) := by
    obtain ⟨r, hr⟩ := hodd
    omega
  have hL_le : partTailCount μ (2 * j + 1) ≤ (μ.parts.sort (· ≥ ·)).length := by
    rw [← partTailCount_one]
    exact partTailCount_anti μ (by omega)
  have hlam := getD_partTailCount_sub_one_eq_of_noGap_s2 μ hgap (by omega) hL_pos
  have hidx : partTailCount μ (2 * j + 1) - 1 < (μ.parts.sort (· ≥ ·)).length := by omega
  have hidx_pad :
      partTailCount μ (2 * j + 1) - 1 < ((μ.parts.sort (· ≥ ·)) ++ [0]).length := by
    rw [List.length_append, List.length_singleton]
    omega
  have hpad_get : ((μ.parts.sort (· ≥ ·)) ++ [0]).getD (partTailCount μ (2 * j + 1) - 1) 0 =
      (μ.parts.sort (· ≥ ·)).getD (partTailCount μ (2 * j + 1) - 1) 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_pad,
      List.getElem?_eq_getElem hidx, List.getElem_append_left hidx]
  dsimp only
  rw [show 2 * j + 1 - 1 = 2 * j by omega]
  refine ⟨hprev_odd, hlam, hpad_get.trans hlam, ?_⟩
  rw [hpad_get, hlam, List.length_append, List.length_singleton, Nat.odd_iff]
  obtain ⟨r, hr⟩ := hodd
  omega

/-- Intended-domain witnesses showing joint satisfiability of the second-row rigidity hypotheses
in `prop_L_rigid_second_row_B`, `prop_L_rigid_second_row_C`, and `prop_L_rigid_second_row_D` on
`[3, 2, 2, 1, 1, 1, 1]` ($B_5$, `k = 3`), `[2, 2, 2, 1, 1]` ($C_4$, `k = 2`), and `[3, 2, 2, 1]`
($D_4$, `k = 3`). -/
theorem prop_L_second_row_witnesses :
    (let ν : (2 * 5 + 1).Partition := ofList [3, 2, 2, 1, 1, 1, 1] (by decide);
      ν.IsRigidTypeB ∧ Odd (partTailCount ν 3)) ∧
    (let μC : (2 * 4).Partition := ofList [2, 2, 2, 1, 1] (by decide);
      μC.IsRigidTypeC ∧ Odd (partTailCount μC 2)) ∧
    (let μD : (2 * 4).Partition := ofList [3, 2, 2, 1] (by decide);
      IsRigidTypeD μD ∧ Odd (partTailCount μD 3)) := by
  dsimp only
  have hB : (ofList [3, 2, 2, 1, 1, 1, 1] (by decide) : (2 * 5 + 1).Partition).IsRigidTypeB :=
    rigid_witnesses_section2.1
  have hC : (ofList [2, 2, 2, 1, 1] (by decide) : (2 * 4).Partition).IsRigidTypeC :=
    rigid_witnesses_section2.2.2.1
  have hD : (IsRigidTypeD (ofList [3, 2, 2, 1] (by decide) : (2 * 4).Partition)) :=
    isRigidTypeD_of_pos_sortedGE_s2 [3, 2, 2, 1] (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hL_B : (partTailCount (ofList [3, 2, 2, 1, 1, 1, 1] (by decide) : (2 * 5 + 1).Partition)) 3 =
      1 := by
    rw [partTailCount_eq_count_ge_list,
      sort_ofList_of_sortedGE_pos _ (by decide) (by decide) (by decide)]
    decide
  have hL_C : (partTailCount (ofList [2, 2, 2, 1, 1] (by decide) : (2 * 4).Partition)) 2 = 3 := by
    rw [partTailCount_eq_count_ge_list,
      sort_ofList_of_sortedGE_pos _ (by decide) (by decide) (by decide)]
    decide
  have hL_D : (partTailCount (ofList [3, 2, 2, 1] (by decide) : (2 * 4).Partition)) 3 = 1 := by
    rw [partTailCount_eq_count_ge_list,
      sort_ofList_of_sortedGE_pos _ (by decide) (by decide) (by decide)]
    decide
  refine ⟨⟨hB, ?_⟩, ⟨hC, ?_⟩, ⟨hD, ?_⟩⟩
  · rw [hL_B]; exact ⟨0, rfl⟩
  · rw [hL_C]; exact ⟨1, rfl⟩
  · rw [hL_D]; exact ⟨0, rfl⟩

/-! ### 5. Compact symbol row-length formulas (`ss`) -/

/-- Compact symbol row lengths for type-$B_n$ orthogonal partitions (`ν ∈ $\mathcal{P}_1(2n+1)$`):
`top.length = M` and `bot.length = M - 1` where `l = ν.partTailCount 1` and
`M = (l + (1 - (-1 : ℤ) ^ l).toNat / 2) / 2`. -/
theorem prop_ss_B {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsEvenPartEvenMult) :
    let l := partTailCount ν 1
    let M := (l + (1 - (-1 : ℤ) ^ l).toNat / 2) / 2
    (classicalSymbolB ν).top.length = M ∧ (classicalSymbolB ν).bot.length = M - 1 :=
  classicalSymbolB_length_parity hν

/-- Compact symbol row lengths for type-$C_n$ symplectic partitions (`μ ∈ $\mathcal{P}_{-1}(2n)$`):
`top.length = M` and `bot.length = M` where `l = μ.partTailCount 1` and
`M = (l + (1 - (-1 : ℤ) ^ l).toNat / 2) / 2`. -/
theorem prop_ss_C {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsOddPartEvenMult) :
    let l := partTailCount μ 1
    let M := (l + (1 - (-1 : ℤ) ^ l).toNat / 2) / 2
    (classicalSymbolC μ).top.length = M ∧ (classicalSymbolC μ).bot.length = M := by
  have hlen := classicalSymbolC_length hμ
  dsimp only
  rw [parity_correction_eq_mod_two_s2]
  exact ⟨hlen.1, hlen.2.trans hlen.1⟩

/-- Compact symbol row lengths for type-$D_n$ orthogonal partitions (`μ ∈ $\mathcal{P}_1(2n)$`):
`top.length = M` and `bot.length = M + 1` where `l = μ.partTailCount 1` and
`M = (l + (1 - (-1 : ℤ) ^ l).toNat / 2) / 2`. -/
theorem prop_ss_D {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsEvenPartEvenMult) :
    let l := partTailCount μ 1
    let M := (l + (1 - (-1 : ℤ) ^ l).toNat / 2) / 2
    (classicalSymbolD μ).top.length = M ∧ (classicalSymbolD μ).bot.length = M + 1 := by
  have hlen := classicalSymbolD_length hμ
  have heven := even_partTailCount_one_of_isEvenPartEvenMult hμ
  dsimp only
  rw [parity_correction_eq_mod_two_s2, Nat.even_iff.mp heven, Nat.add_zero]
  exact hlen

/-- Unified integer-shift form `(M, M + t)` (`t = -1, 0, 1`) of the compact symbol row lengths
for types $B_n$, $C_n$, and $D_n$, confirming non-truncation `1 ≤ M` in type $B_n$. -/
theorem prop_ss_compact_int {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsEvenPartEvenMult)
    {μC : (2 * n).Partition} (hμC : μC.IsOddPartEvenMult)
    {μD : (2 * n).Partition} (hμD : μD.IsEvenPartEvenMult) :
    let lB := partTailCount ν 1
    let MB := (lB + (1 - (-1 : ℤ) ^ lB).toNat / 2) / 2
    let lC := partTailCount μC 1
    let MC := (lC + (1 - (-1 : ℤ) ^ lC).toNat / 2) / 2
    let lD := partTailCount μD 1
    let MD := (lD + (1 - (-1 : ℤ) ^ lD).toNat / 2) / 2
    (1 ≤ MB ∧ (classicalSymbolB ν).top.length = MB ∧
      ((classicalSymbolB ν).bot.length : ℤ) = (MB : ℤ) + (-1)) ∧
    ((classicalSymbolC μC).top.length = MC ∧
      ((classicalSymbolC μC).bot.length : ℤ) = (MC : ℤ) + 0) ∧
    ((classicalSymbolD μD).top.length = MD ∧
      ((classicalSymbolD μD).bot.length : ℤ) = (MD : ℤ) + 1) := by
  have hB := prop_ss_B hν
  have hB_odd := odd_partTailCount_one_of_isEvenPartEvenMult hν
  have hC := prop_ss_C hμC
  have hD := prop_ss_D hμD
  dsimp only at hB hC hD ⊢
  have hMB_pos : 1 ≤ (partTailCount ν 1 + (1 - (-1 : ℤ) ^ (partTailCount ν 1)).toNat / 2) / 2 := by
    rw [parity_correction_eq_mod_two_s2]
    obtain ⟨r, hr⟩ := hB_odd
    omega
  refine ⟨⟨hMB_pos, hB.1, ?_⟩, ⟨hC.1, ?_⟩, ⟨hD.1, ?_⟩⟩
  · omega
  · omega
  · omega

/-- Rigid specialization of `prop_ss_B`. -/
theorem prop_ss_B_rigid {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB) :
    let l := partTailCount ν 1
    let M := (l + (1 - (-1 : ℤ) ^ l).toNat / 2) / 2
    (classicalSymbolB ν).top.length = M ∧ (classicalSymbolB ν).bot.length = M - 1 :=
  prop_ss_B ((isRigidTypeB_def ν).mp hν).1

/-- Rigid specialization of `prop_ss_C`. -/
theorem prop_ss_C_rigid {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) :
    let l := partTailCount μ 1
    let M := (l + (1 - (-1 : ℤ) ^ l).toNat / 2) / 2
    (classicalSymbolC μ).top.length = M ∧ (classicalSymbolC μ).bot.length = M :=
  prop_ss_C ((isRigidTypeC_def μ).mp hμ).1

/-- Rigid specialization of `prop_ss_D`. -/
theorem prop_ss_D_rigid {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) :
    let l := partTailCount μ 1
    let M := (l + (1 - (-1 : ℤ) ^ l).toNat / 2) / 2
    (classicalSymbolD μ).top.length = M ∧ (classicalSymbolD μ).bot.length = M + 1 :=
  prop_ss_D ((isRigidTypeD_def μ).mp hμ).1

end Papers.arxiv_1708_07090
