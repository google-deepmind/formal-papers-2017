/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import «Papers».arxiv_1711_03463.ClassicalSymbols
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conjugate-Row Contribution Decomposition for Classical Symbols

This module formalizes Table 1 and proves the exact conjugate-row contribution decomposition
theorems for classical symbols in types $B_n$, $C_n$, and $D_n$, together with the defect
invariants and sharpness witness for `symbolD` versus `symbolDStd`, supporting Section 3.1 of
Chuanzhong Li and Bao Shou, *Rigid Surface Operator and Symbol Invariant of Partitions*
(`arXiv:1711.03463v3`).

## Main declarations

- `Papers.arxiv_1711_03463.ClassicalType`, `Papers.arxiv_1711_03463.rowContribution`,
  `Papers.arxiv_1711_03463.symbolFromConjRows`
- `Papers.arxiv_1711_03463.symbolB_equiv_symbolFromConjRows`,
  `Papers.arxiv_1711_03463.symbolC_equiv_symbolFromConjRows`,
  `Papers.arxiv_1711_03463.symbolDStd_equiv_symbolFromConjRows`,
  `Papers.arxiv_1711_03463.symbolD_equiv_symbolFromConjRows_of_mem_one`,
  `Papers.arxiv_1711_03463.symbolD_equiv_symbolFromConjRows_of_isRigidTypeD`
- `Papers.arxiv_1711_03463.symbolD_not_equiv_symbolDStd_two_two`

## Source correspondence

- `arXiv:1711.03463v3` (`Rigid_surface_operators_and_Symbol_Invariant_of_Partitions.tex`):
  - Section 3.1 (Table 1, L524–539) ↔ `ClassicalType`, `rowContribution`, `symbolFromConjRows`,
    `symbolB_equiv_symbolFromConjRows`, `symbolC_equiv_symbolFromConjRows`,
    `symbolD_equiv_symbolFromConjRows_of_isRigidTypeD`, `symbolDStd_equiv_symbolFromConjRows`,
    `symbolD_not_equiv_symbolDStd_two_two`
-/

public section

open Nat.Partition

namespace Papers.arxiv_1711_03463

private lemma sortedGE_append_replicate_zero {l : List ℕ} (hl : l.SortedGE) (k : ℕ) :
    (l ++ List.replicate k 0).SortedGE := by
  rw [List.sortedGE_iff_pairwise] at hl ⊢
  rw [List.pairwise_append]
  refine ⟨hl, ?_, fun a _ b hb ↦ by rw [List.eq_of_mem_replicate hb]; exact Nat.zero_le a⟩
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.pairwise_cons]
    exact ⟨fun b hb ↦ by rw [List.eq_of_mem_replicate hb], ih⟩

/-! ### 4. Row-contribution formula and the exact decomposition theorem -/

/-- Classical Lie type parameter for Lusztig–Shou row contributions: $B_n$ ($t = -1$),
$C_n$ ($t = 0$), and $D_n$ ($t = 1$). -/
inductive ClassicalType where
  | B : ClassicalType
  | C : ClassicalType
  | D : ClassicalType
deriving DecidableEq, Repr

/-- Contribution to the symbol from a conjugate row of length `s` at `0`-indexed position `i`. -/
@[expose] def rowContribution (ty : ClassicalType) (i : ℕ) (s : ℕ) : ClassicalSymbol :=
  let parityFlip : Bool :=
    match ty with
    | .B | .D => i % 2 == 1
    | .C => i % 2 == 0
  if s % 2 == 1 then
    if parityFlip then ⟨List.replicate ((s + 1) / 2) 1, []⟩
    else ⟨[], List.replicate ((s - 1) / 2) 1⟩
  else
    if parityFlip then ⟨[], List.replicate (s / 2) 1⟩
    else ⟨List.replicate (s / 2) 1, []⟩

theorem rowContribution_def (ty : ClassicalType) (i s : ℕ) :
    rowContribution ty i s =
      let parityFlip : Bool :=
        match ty with
        | .B | .D => i % 2 == 1
        | .C => i % 2 == 0
      if s % 2 == 1 then
        if parityFlip then ⟨List.replicate ((s + 1) / 2) 1, []⟩
        else ⟨[], List.replicate ((s - 1) / 2) 1⟩
      else
        if parityFlip then ⟨[], List.replicate (s / 2) 1⟩
        else ⟨List.replicate (s / 2) 1, []⟩ := rfl

@[simp] theorem rowContribution_D_eq_B (i s : ℕ) :
    rowContribution .D i s = rowContribution .B i s := rfl

/-- Shifting row index by `1` turns type-$B$ row contributions into type-$C$ row contributions. -/
theorem rowContribution_B_succ (i s : ℕ) :
    rowContribution .B (i + 1) s = rowContribution .C i s := by
  simp only [rowContribution]
  have h : ((i + 1) % 2 == 1) = (i % 2 == 0) := by
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> simp [Nat.add_mod, hi]
  rw [h]

/-- Shifting row index by `1` turns type-$C$ row contributions into type-$B$ row contributions. -/
theorem rowContribution_C_succ (i s : ℕ) :
    rowContribution .C (i + 1) s = rowContribution .B i s := by
  simp only [rowContribution]
  have h : ((i + 1) % 2 == 0) = (i % 2 == 1) := by
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> simp [Nat.add_mod, hi]
  rw [h]

/-- Shifting row index by `1` turns type-$D$ row contributions into type-$C$ row contributions. -/
theorem rowContribution_D_succ (i s : ℕ) :
    rowContribution .D (i + 1) s = rowContribution .C i s := rowContribution_B_succ i s

/-- Sum of conjugate-row contributions starting at `0`-indexed row `i`. -/
@[expose] def symbolFromConjRowsFrom (ty : ClassicalType) (i : ℕ) : List ℕ → ClassicalSymbol
  | [] => 0
  | s :: rest => rowContribution ty i s + symbolFromConjRowsFrom ty (i + 1) rest

@[simp] theorem symbolFromConjRowsFrom_nil (ty : ClassicalType) (i : ℕ) :
    symbolFromConjRowsFrom ty i [] = 0 := rfl
@[simp] theorem symbolFromConjRowsFrom_cons (ty : ClassicalType) (i s : ℕ) (rest : List ℕ) :
    symbolFromConjRowsFrom ty i (s :: rest) =
      rowContribution ty i s + symbolFromConjRowsFrom ty (i + 1) rest := rfl

/-- Symbol computed from a conjugate-row list `rows` by summing its row contributions. -/
@[expose] def symbolFromConjRows (ty : ClassicalType) (rows : List ℕ) : ClassicalSymbol :=
  symbolFromConjRowsFrom ty 0 rows

theorem symbolFromConjRows_def (ty : ClassicalType) (rows : List ℕ) :
    symbolFromConjRows ty rows = symbolFromConjRowsFrom ty 0 rows := rfl
@[simp] theorem symbolFromConjRows_nil (ty : ClassicalType) : symbolFromConjRows ty [] = 0 := rfl

private lemma symbolFromConjRowsFrom_D_eq_B (i : ℕ) (rows : List ℕ) :
    symbolFromConjRowsFrom .D i rows = symbolFromConjRowsFrom .B i rows := by
  induction rows generalizing i with
  | nil => rfl
  | cons s rest ih => simp [ih]

@[simp] theorem symbolFromConjRows_D_eq_B (rows : List ℕ) :
    symbolFromConjRows .D rows = symbolFromConjRows .B rows := symbolFromConjRowsFrom_D_eq_B 0 rows

private lemma symbolFromConjRowsFrom_BC_succ (rows : List ℕ) :
    (∀ i, symbolFromConjRowsFrom .B (i + 1) rows = symbolFromConjRowsFrom .C i rows) ∧
    (∀ i, symbolFromConjRowsFrom .C (i + 1) rows = symbolFromConjRowsFrom .B i rows) := by
  induction rows with
  | nil => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | cons s rest ih =>
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simp only [symbolFromConjRowsFrom_cons, rowContribution_B_succ, ih.1 (i + 1)]
    · simp only [symbolFromConjRowsFrom_cons, rowContribution_C_succ, ih.2 (i + 1)]

/-- Cons recursion for `symbolFromConjRows .B` in terms of `symbolFromConjRows .C`. -/
theorem symbolFromConjRows_B_cons (s : ℕ) (rest : List ℕ) :
    symbolFromConjRows .B (s :: rest) = rowContribution .B 0 s + symbolFromConjRows .C rest := by
  rw [symbolFromConjRows_def, symbolFromConjRowsFrom_cons,
    (symbolFromConjRowsFrom_BC_succ rest).1, ← symbolFromConjRows_def]

/-- Cons recursion for `symbolFromConjRows .D` in terms of `symbolFromConjRows .C`. -/
theorem symbolFromConjRows_D_cons (s : ℕ) (rest : List ℕ) :
    symbolFromConjRows .D (s :: rest) = rowContribution .D 0 s + symbolFromConjRows .C rest := by
  rw [symbolFromConjRows_D_eq_B, symbolFromConjRows_B_cons]; rfl

/-- Cons recursion for `symbolFromConjRows .C` in terms of `symbolFromConjRows .B`. -/
theorem symbolFromConjRows_C_cons (s : ℕ) (rest : List ℕ) :
    symbolFromConjRows .C (s :: rest) = rowContribution .C 0 s + symbolFromConjRows .B rest := by
  rw [symbolFromConjRows_def, symbolFromConjRowsFrom_cons,
    (symbolFromConjRowsFrom_BC_succ rest).2, ← symbolFromConjRows_def]

/-! ### 5. Inductive descent on conjugate rows and proof of the main decomposition theorems -/

/-- Reconstruct the sorted descending list of positive parts from a nonincreasing list `rows` of
positive conjugate row lengths: the `j`-th part (`0`-indexed, `j < rows.headD 0`) counts how many
entries of `rows` are `> j`. -/
private def partsOfRows (rows : List ℕ) : List ℕ :=
  List.ofFn fun j : Fin (rows.headD 0) ↦ (rows.filter (fun r ↦ j.val < r)).length

private lemma partsOfRows_nil : partsOfRows [] = [] := rfl

private lemma length_partsOfRows (rows : List ℕ) : (partsOfRows rows).length = rows.headD 0 := by
  simp [partsOfRows]

private lemma partsOfRows_sortedGE (rows : List ℕ) : (partsOfRows rows).SortedGE := by
  rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [partsOfRows, List.getElem_ofFn]
  have hsub : ∀ l : List ℕ,
      (l.filter (fun r ↦ j < r)).length ≤ (l.filter (fun r ↦ i < r)).length := by
    intro l
    induction l with
    | nil => simp
    | cons x t ih =>
      simp only [List.filter_cons]
      by_cases hjx : j < x
      · have hix : i < x := lt_trans hij hjx
        simp [hjx, hix, ih]
      · simp only [hjx, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hix : i < x
        · simp [hix]; omega
        · simp [hix, ih]
  exact hsub rows

private lemma partsOfRows_cons_of_sortedGE {s : ℕ} {rest : List ℕ}
    (hsort : (s :: rest).SortedGE) :
    partsOfRows (s :: rest) =
      (partsOfRows rest ++ List.replicate (s - rest.headD 0) 0).map (· + 1) := by
  have hhead : rest.headD 0 ≤ s := by
    cases rest with
    | nil => simp
    | cons r rs => exact (List.pairwise_cons.mp hsort.pairwise).1 r (List.mem_cons_self ..)
  have hrest_sort : rest.SortedGE := hsort.pairwise.tail.sortedGE
  apply List.ext_getElem
  · rw [length_partsOfRows, List.length_map, List.length_append, length_partsOfRows,
      List.length_replicate, List.headD_cons]
    omega
  · intro j hj1 hj2
    have hjs : j < s := by simpa [length_partsOfRows] using hj1
    simp only [partsOfRows, List.headD_cons, List.getElem_ofFn, List.filter_cons,
      hjs, decide_true, ↓reduceIte, List.length_cons, List.getElem_map]
    by_cases hjr : j < rest.headD 0
    · have hjr' : j < (List.ofFn fun j : Fin (rest.headD 0) ↦
          (rest.filter (fun r ↦ j.val < r)).length).length := by
        simpa using hjr
      rw [List.getElem_append_left hjr', List.getElem_ofFn]
    · have hjr' : (List.ofFn fun j : Fin (rest.headD 0) ↦
          (rest.filter (fun r ↦ j.val < r)).length).length ≤ j := by
        simpa using Nat.not_lt.mp hjr
      rw [List.getElem_append_right hjr', List.getElem_replicate]
      have hnil : rest.filter (fun r ↦ j < r) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        have hle : x ≤ rest.headD 0 := by
          cases rest with
          | nil => cases hx
          | cons r rs =>
            simp only [List.headD_cons]
            rcases List.mem_cons.mp hx with rfl | hxs
            · exact le_rfl
            · exact (List.pairwise_cons.mp hrest_sort.pairwise).1 x hxs
        simp; omega
      simp [hnil]

private lemma sort_parts_eq_partsOfRows_conjRows {N : ℕ} (μ : N.Partition) :
    μ.parts.sort (· ≥ ·) = partsOfRows (conjRows μ) := by
  have hlen : (μ.parts.sort (· ≥ ·)).length = (conjRows μ).headD 0 := by
    rw [Multiset.length_sort, ← conjRow_zero_eq_card]
    cases h : conjRows μ with
    | nil =>
      have : conjRow μ 0 = 0 := by simp [conjRow_def, h]
      simp [this]
    | cons r rs =>
      simp [conjRow_def, h]
  apply List.ext_getElem (by rw [hlen, length_partsOfRows])
  intro j hj1 hj2
  have h1 : (μ.parts.sort (· ≥ ·))[j] = (μ.parts.sort (· ≥ ·)).getD j 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1]; rfl
  rw [h1, ← YoungDiagram.rowLen_ofPartition]
  have hcol : (YoungDiagram.ofPartition μ).rowLen j =
      ((conjRows μ).filter (fun r ↦ j < r)).length := by
    have hcard : (μ.conjugate.parts.filter (j < ·)).card =
        ((conjRows μ).filter (fun r ↦ j < r)).length := by
      have hsort_eq : (conjRows μ : Multiset ℕ) = μ.conjugate.parts :=
        Multiset.sort_eq μ.conjugate.parts (· ≥ ·)
      rw [← hsort_eq, Multiset.filter_coe, Multiset.coe_card]
    rw [← hcard, ← YoungDiagram.colLen_ofPartition μ.conjugate j,
      YoungDiagram.ofPartition_conjugate, YoungDiagram.colLen_transpose]
  simpa [partsOfRows] using hcol

/-- Parity-valid conjugate-row predicates for types $B$, $C$, and $D$ (extended to arbitrary
nonincreasing lists of positive integers). -/
private def IsRowsB (rows : List ℕ) : Prop :=
  rows.SortedGE ∧ (∀ x ∈ rows, 0 < x) ∧
    Odd (rows.headD 0) ∧
    ∀ k : ℕ, rows.getD (2 * k + 1) 0 % 2 = rows.getD (2 * k + 2) 0 % 2

private def IsRowsD (rows : List ℕ) : Prop :=
  rows.SortedGE ∧ (∀ x ∈ rows, 0 < x) ∧
    Even (rows.headD 0) ∧
    ∀ k : ℕ, rows.getD (2 * k + 1) 0 % 2 = rows.getD (2 * k + 2) 0 % 2

private def IsRowsC (rows : List ℕ) : Prop :=
  rows.SortedGE ∧ (∀ x ∈ rows, 0 < x) ∧
    ∀ k : ℕ, rows.getD (2 * k) 0 % 2 = rows.getD (2 * k + 1) 0 % 2

private lemma isRowsC_tail_of_isRowsB {s : ℕ} {rest : List ℕ} (h : IsRowsB (s :: rest)) :
    IsRowsC rest :=
  ⟨h.1.pairwise.tail.sortedGE, fun x hx ↦ h.2.1 x (List.mem_cons_of_mem s hx),
    fun k ↦ by simpa using h.2.2.2 k⟩

private lemma isRowsC_tail_of_isRowsD {s : ℕ} {rest : List ℕ} (h : IsRowsD (s :: rest)) :
    IsRowsC rest :=
  ⟨h.1.pairwise.tail.sortedGE, fun x hx ↦ h.2.1 x (List.mem_cons_of_mem s hx),
    fun k ↦ by simpa using h.2.2.2 k⟩

private lemma isRowsB_tail_of_isRowsC_odd {s : ℕ} {rest : List ℕ}
    (h : IsRowsC (s :: rest)) (hs : Odd s) : IsRowsB rest := by
  refine ⟨h.1.pairwise.tail.sortedGE,
    fun x hx ↦ h.2.1 x (List.mem_cons_of_mem s hx), ?_, fun k ↦ ?_⟩
  · have h0 := h.2.2 0
    simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ] at h0
    have hhead : rest.getD 0 0 = rest.headD 0 := by cases rest <;> rfl
    rw [← hhead, Nat.odd_iff]; rw [Nat.odd_iff] at hs; omega
  · simpa [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega] using h.2.2 (k + 1)

private lemma isRowsD_tail_of_isRowsC_even {s : ℕ} {rest : List ℕ}
    (h : IsRowsC (s :: rest)) (hs : Even s) : IsRowsD rest := by
  refine ⟨h.1.pairwise.tail.sortedGE,
    fun x hx ↦ h.2.1 x (List.mem_cons_of_mem s hx), ?_, fun k ↦ ?_⟩
  · have h0 := h.2.2 0
    simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ] at h0
    have hhead : rest.getD 0 0 = rest.headD 0 := by cases rest <;> rfl
    rw [← hhead, Nat.even_iff]; rw [Nat.even_iff] at hs; omega
  · simpa [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega] using h.2.2 (k + 1)

private lemma equiv_add_bot_ones {p q k : ℕ} {a b : List ℕ} (hk : b.length ≤ k)
    (hsub : k - b.length = q) :
    (⟨List.replicate p 0 ++ a, (List.replicate q 0 ++ b).map (· + 1)⟩ : ClassicalSymbol).Equiv
      (⟨[], List.replicate k 1⟩ + ⟨a, b⟩) := by
  ext
  · simp
  · rw [ClassicalSymbol.normalize_bot, ClassicalSymbol.normalize_bot, ClassicalSymbol.add_bot,
      addRight_comm, addRight_replicate_one_eq_map_succ hk, hsub]

private lemma equiv_add_top_ones {p q k : ℕ} {a b : List ℕ} (hk : a.length ≤ k)
    (hsub : k - a.length = q) :
    (⟨(List.replicate q 0 ++ a).map (· + 1), List.replicate p 0 ++ b⟩ : ClassicalSymbol).Equiv
      (⟨List.replicate k 1, []⟩ + ⟨a, b⟩) := by
  ext
  · rw [ClassicalSymbol.normalize_top, ClassicalSymbol.normalize_top, ClassicalSymbol.add_top,
      addRight_comm, addRight_replicate_one_eq_map_succ hk, hsub]
  · simp

private lemma headD_le_of_cons_sortedGE {s : ℕ} {rest : List ℕ} (h : (s :: rest).SortedGE) :
    rest.headD 0 ≤ s := by
  cases rest with
  | nil => simp
  | cons r rs => exact (List.pairwise_cons.mp h.pairwise).1 r (List.mem_cons_self ..)

private lemma rawSymbolB_partsOfRows_cons_even {s₁ : ℕ} {rest : List ℕ}
    (hsort : (s₁ :: rest).SortedGE) (hpar : s₁ % 2 = rest.headD 0 % 2) :
    let q := (s₁ - rest.headD 0) / 2
    let s' := rawSymbolB (partsOfRows rest)
    rawSymbolB (partsOfRows (s₁ :: rest)) =
      ⟨List.replicate q 0 ++ s'.bot, (List.replicate q 0 ++ s'.top).map (· + 1)⟩ := by
  have hle := headD_le_of_cons_sortedGE hsort
  have hl'_sort := partsOfRows_sortedGE rest
  set q := (s₁ - rest.headD 0) / 2
  rw [partsOfRows_cons_of_sortedGE hsort,
    rawSymbolB_map_succ (sortedGE_append_replicate_zero hl'_sort _),
    show s₁ - rest.headD 0 = 2 * q by omega, rawSymbolB_append_replicate_two_mul_zero hl'_sort q]

private lemma rawSymbolB_partsOfRows_cons_odd {s₁ : ℕ} {rest : List ℕ}
    (hsort : (s₁ :: rest).SortedGE) (hpar : s₁ % 2 ≠ rest.headD 0 % 2) :
    let q := (s₁ - rest.headD 0) / 2
    let s' := rawSymbolB (partsOfRows rest)
    rawSymbolB (partsOfRows (s₁ :: rest)) =
      ⟨List.replicate (q + 1) 0 ++ s'.top, (List.replicate q 0 ++ s'.bot).map (· + 1)⟩ := by
  have hle := headD_le_of_cons_sortedGE hsort
  have hl'_sort := partsOfRows_sortedGE rest
  set q := (s₁ - rest.headD 0) / 2
  rw [partsOfRows_cons_of_sortedGE hsort,
    rawSymbolB_map_succ (sortedGE_append_replicate_zero hl'_sort _),
    show s₁ - rest.headD 0 = 2 * q + 1 by omega,
    rawSymbolB_append_replicate_two_mul_add_one_zero hl'_sort q]

private def InvB (rows : List ℕ) : Prop :=
  let l := partsOfRows rows; let s := rawSymbolB l
  s.top.length = (l.length + 1) / 2 ∧ s.bot.length = (l.length - 1) / 2 ∧
  s.Equiv (symbolFromConjRows .B rows)

private def InvD (rows : List ℕ) : Prop :=
  let l := partsOfRows rows; let s := rawSymbolB l
  s.top.length = l.length / 2 ∧ s.bot.length = l.length / 2 ∧
  (⟨s.bot, s.top⟩ : ClassicalSymbol).Equiv (symbolFromConjRows .D rows) ∧
  (∀ s₁ rest, rows = s₁ :: rest → rest.headD 0 < s₁ → s.top.head? = some 0)

private def InvC (rows : List ℕ) : Prop :=
  let l := partsOfRows rows; let s := rawSymbolB l
  (l.length % 2 = 0 →
    s.top.length = l.length / 2 ∧ s.bot.length = l.length / 2 ∧
    (⟨0 :: s.top, s.bot⟩ : ClassicalSymbol).Equiv (symbolFromConjRows .C rows)) ∧
  (l.length % 2 = 1 →
    s.top.length = (l.length - 1) / 2 ∧ s.bot.length = (l.length + 1) / 2 ∧
    (⟨s.bot, s.top⟩ : ClassicalSymbol).Equiv (symbolFromConjRows .C rows))

private lemma equiv_zero_cons_top (a b : List ℕ) :
    (⟨0 :: a, b⟩ : ClassicalSymbol).Equiv ⟨a, b⟩ := by ext <;> simp

private lemma length_rep_append (q : ℕ) (l : List ℕ) :
    (List.replicate q 0 ++ l).length = q + l.length := by simp

private lemma length_map_rep_append (q : ℕ) (l : List ℕ) :
    ((List.replicate q 0 ++ l).map (· + 1)).length = q + l.length := by simp

private lemma rawSymbolB_stepB {s₁ : ℕ} {rest : List ℕ}
    (hB : IsRowsB (s₁ :: rest)) (hC : InvC rest) : InvB (s₁ :: rest) := by
  have hs₁ : s₁ % 2 = 1 := Nat.odd_iff.mp hB.2.2.1
  set s₂ := rest.headD 0
  have hle : s₂ ≤ s₁ := headD_le_of_cons_sortedGE hB.1
  have hl'_len : (partsOfRows rest).length = s₂ := length_partsOfRows rest
  have hl_len : (partsOfRows (s₁ :: rest)).length = s₁ := length_partsOfRows (s₁ :: rest)
  have hrc : rowContribution .B 0 s₁ = ⟨[], List.replicate ((s₁ - 1) / 2) 1⟩ := by
    simp [rowContribution, hs₁]
  unfold InvB
  rcases Nat.mod_two_eq_zero_or_one s₂ with hs₂ | hs₂
  · obtain ⟨ht', hb', hsym'⟩ := hC.1 (by rwa [hl'_len])
    have hraw := rawSymbolB_partsOfRows_cons_odd hB.1 (by omega)
    refine ⟨by rw [hraw, hl_len, length_rep_append, ht', hl'_len]; omega,
      by rw [hraw, hl_len, length_map_rep_append, hb', hl'_len]; omega, ?_⟩
    rw [hraw, symbolFromConjRows_B_cons, hrc]
    exact ((equiv_add_bot_ones (p := (s₁ - s₂) / 2 + 1)
      (by rw [hb', hl'_len]; omega) (by rw [hb', hl'_len]; omega)).trans
      (ClassicalSymbol.equiv_add (ClassicalSymbol.equiv_refl _)
        (equiv_zero_cons_top _ _).symm)).trans
      (ClassicalSymbol.equiv_add (ClassicalSymbol.equiv_refl _) hsym')
  · obtain ⟨ht', hb', hsym'⟩ := hC.2 (by rwa [hl'_len])
    have hraw := rawSymbolB_partsOfRows_cons_even hB.1 (by omega)
    refine ⟨by rw [hraw, hl_len, length_rep_append, hb', hl'_len]; omega,
      by rw [hraw, hl_len, length_map_rep_append, ht', hl'_len]; omega, ?_⟩
    rw [hraw, symbolFromConjRows_B_cons, hrc]
    exact (equiv_add_bot_ones (p := (s₁ - s₂) / 2)
      (by rw [ht', hl'_len]; omega) (by rw [ht', hl'_len]; omega)).trans
      (ClassicalSymbol.equiv_add (ClassicalSymbol.equiv_refl _) hsym')

private lemma rawSymbolB_stepD {s₁ : ℕ} {rest : List ℕ}
    (hD : IsRowsD (s₁ :: rest)) (hC : InvC rest) : InvD (s₁ :: rest) := by
  have hs₁ : s₁ % 2 = 0 := Nat.even_iff.mp hD.2.2.1
  set s₂ := rest.headD 0
  have hle : s₂ ≤ s₁ := headD_le_of_cons_sortedGE hD.1
  have hl'_len : (partsOfRows rest).length = s₂ := length_partsOfRows rest
  have hl_len : (partsOfRows (s₁ :: rest)).length = s₁ := length_partsOfRows (s₁ :: rest)
  have hrc : rowContribution .D 0 s₁ = ⟨List.replicate (s₁ / 2) 1, []⟩ := by
    simp [rowContribution, hs₁]
  unfold InvD
  rcases Nat.mod_two_eq_zero_or_one s₂ with hs₂ | hs₂
  · obtain ⟨ht', hb', hsym'⟩ := hC.1 (by rwa [hl'_len])
    have hraw := rawSymbolB_partsOfRows_cons_even hD.1 (by omega)
    refine ⟨by rw [hraw, hl_len, length_rep_append, hb', hl'_len]; omega,
      by rw [hraw, hl_len, length_map_rep_append, ht', hl'_len]; omega, ?_, ?_⟩
    · rw [hraw, symbolFromConjRows_D_cons, hrc]
      exact ((equiv_add_top_ones (p := (s₁ - s₂) / 2)
        (by rw [ht', hl'_len]; omega) (by rw [ht', hl'_len]; omega)).trans
        (ClassicalSymbol.equiv_add (ClassicalSymbol.equiv_refl _)
          (equiv_zero_cons_top _ _).symm)).trans
        (ClassicalSymbol.equiv_add (ClassicalSymbol.equiv_refl _) hsym')
    · intro a b hab hlt; cases hab
      obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (s₁ - s₂) / 2 ≠ 0)
      rw [hraw]; dsimp only; rw [hq', List.replicate_succ]; rfl
  · obtain ⟨ht', hb', hsym'⟩ := hC.2 (by rwa [hl'_len])
    have hraw := rawSymbolB_partsOfRows_cons_odd hD.1 (by omega)
    refine ⟨by rw [hraw, hl_len, length_rep_append, ht', hl'_len]; omega,
      by rw [hraw, hl_len, length_map_rep_append, hb', hl'_len]; omega, ?_, ?_⟩
    · rw [hraw, symbolFromConjRows_D_cons, hrc]
      exact (equiv_add_top_ones (p := (s₁ - s₂) / 2 + 1)
        (by rw [hb', hl'_len]; omega) (by rw [hb', hl'_len]; omega)).trans
        (ClassicalSymbol.equiv_add (ClassicalSymbol.equiv_refl _) hsym')
    · intro a b hab _; cases hab; rw [hraw]; dsimp only; rw [List.replicate_succ]; rfl

private lemma rawSymbolB_stepC {s₁ : ℕ} {rest : List ℕ}
    (hC : IsRowsC (s₁ :: rest))
    (hB : IsRowsB rest → InvB rest) (hD : IsRowsD rest → InvD rest) : InvC (s₁ :: rest) := by
  set s₂ := rest.headD 0
  have hle : s₂ ≤ s₁ := headD_le_of_cons_sortedGE hC.1
  have hl'_len : (partsOfRows rest).length = s₂ := length_partsOfRows rest
  have hl_len : (partsOfRows (s₁ :: rest)).length = s₁ := length_partsOfRows (s₁ :: rest)
  have hpar0 : s₁ % 2 = s₂ % 2 := by
    have h0 := hC.2.2 0
    simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ] at h0
    have hhead : rest.getD 0 0 = s₂ := by cases rest <;> rfl
    rwa [← hhead]
  have hraw := rawSymbolB_partsOfRows_cons_even hC.1 hpar0
  unfold InvC
  constructor
  · intro heven
    rw [hl_len] at heven
    obtain ⟨ht', hb', hsym', _⟩ := hD (isRowsD_tail_of_isRowsC_even hC (Nat.even_iff.mpr heven))
    have hrc : rowContribution .C 0 s₁ = ⟨[], List.replicate (s₁ / 2) 1⟩ := by
      simp [rowContribution, heven]
    refine ⟨by rw [hraw, hl_len, length_rep_append, hb', hl'_len]; omega,
      by rw [hraw, hl_len, length_map_rep_append, ht', hl'_len]; omega, ?_⟩
    rw [hraw, symbolFromConjRows_C_cons, ← symbolFromConjRows_D_eq_B, hrc]
    exact (equiv_zero_cons_top _ _).trans
      ((equiv_add_bot_ones (p := (s₁ - s₂) / 2)
        (by rw [ht', hl'_len]; omega) (by rw [ht', hl'_len]; omega)).trans
        (ClassicalSymbol.equiv_add (ClassicalSymbol.equiv_refl _) hsym'))
  · intro hodd
    rw [hl_len] at hodd
    obtain ⟨ht', hb', hsym'⟩ := hB (isRowsB_tail_of_isRowsC_odd hC (Nat.odd_iff.mpr hodd))
    have hrc : rowContribution .C 0 s₁ = ⟨List.replicate ((s₁ + 1) / 2) 1, []⟩ := by
      simp [rowContribution, hodd]
    refine ⟨by rw [hraw, hl_len, length_rep_append, hb', hl'_len]; omega,
      by rw [hraw, hl_len, length_map_rep_append, ht', hl'_len]; omega, ?_⟩
    rw [hraw, symbolFromConjRows_C_cons, hrc]
    exact (equiv_add_top_ones (p := (s₁ - s₂) / 2)
      (by rw [ht', hl'_len]; omega) (by rw [ht', hl'_len]; omega)).trans
      (ClassicalSymbol.equiv_add (ClassicalSymbol.equiv_refl _) hsym')

/-- Simultaneous inductive proof of the exact row-length invariants and the row-contribution
decomposition for types $B$, $C$, and $D$ on any parity-valid conjugate-row list `rows`. -/
private lemma rawSymbolB_lengths_and_decomp (m : ℕ) :
    (∀ rows : List ℕ, rows.length = m → IsRowsB rows → InvB rows) ∧
    (∀ rows : List ℕ, rows.length = m → IsRowsD rows → InvD rows) ∧
    (∀ rows : List ℕ, rows.length = m → IsRowsC rows → InvC rows) := by
  induction m with
  | zero =>
    refine ⟨fun rows hlen hB ↦ ?_, fun rows hlen _ ↦ ?_, fun rows hlen _ ↦ ?_⟩
    · obtain rfl := List.eq_nil_of_length_eq_zero hlen
      exact absurd hB.2.2.1 Nat.not_odd_zero
    · obtain rfl := List.eq_nil_of_length_eq_zero hlen
      exact ⟨by simp [partsOfRows], by simp [partsOfRows],
        by simp [partsOfRows, ClassicalSymbol.Equiv]; rfl, fun _ _ hc _ ↦ by cases hc⟩
    · obtain rfl := List.eq_nil_of_length_eq_zero hlen
      exact ⟨fun _ ↦ ⟨by simp [partsOfRows], by simp [partsOfRows],
        by simp [partsOfRows, ClassicalSymbol.Equiv, ClassicalSymbol.normalize]⟩,
        fun hodd ↦ by simp [partsOfRows] at hodd⟩
  | succ m ih =>
    obtain ⟨ihB, ihD, ihC⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rintro (_ | ⟨s₁, rest⟩) hlen hB
      · simp at hlen
      · exact rawSymbolB_stepB hB (ihC rest (by simpa using hlen) (isRowsC_tail_of_isRowsB hB))
    · rintro (_ | ⟨s₁, rest⟩) hlen hD
      · simp at hlen
      · exact rawSymbolB_stepD hD (ihC rest (by simpa using hlen) (isRowsC_tail_of_isRowsD hD))
    · rintro (_ | ⟨s₁, rest⟩) hlen hC
      · simp at hlen
      · exact rawSymbolB_stepC hC (ihB rest (by simpa using hlen)) (ihD rest (by simpa using hlen))

private lemma headD_conjRows_eq_conjRow_zero {N : ℕ} (μ : N.Partition) :
    (conjRows μ).headD 0 = conjRow μ 0 := by
  cases h : conjRows μ <;> simp [conjRow_def, h]

private lemma isRowsB_conjRows {n : ℕ} {ν : (2 * n + 1).Partition} (h : ν.IsEvenPartEvenMult) :
    IsRowsB (conjRows ν) := by
  refine ⟨conjRows_sortedGE ν, fun _ hx ↦ conjRows_pos ν hx, ?_,
    (isEvenPartEvenMult_iff_conjRow_mod_two ν).mp h⟩
  rw [headD_conjRows_eq_conjRow_zero, conjRow_zero_eq_card]
  exact odd_card_parts_of_isEvenPartEvenMult h

private lemma isRowsD_conjRows {n : ℕ} {μ : (2 * n).Partition} (h : μ.IsEvenPartEvenMult) :
    IsRowsD (conjRows μ) := by
  refine ⟨conjRows_sortedGE μ, fun _ hx ↦ conjRows_pos μ hx, ?_,
    (isEvenPartEvenMult_iff_conjRow_mod_two μ).mp h⟩
  rw [headD_conjRows_eq_conjRow_zero, conjRow_zero_eq_card]
  exact even_card_parts_of_isEvenPartEvenMult h

private lemma isRowsC_conjRows {n : ℕ} {μ : (2 * n).Partition} (h : μ.IsOddPartEvenMult) :
    IsRowsC (conjRows μ) :=
  ⟨conjRows_sortedGE μ, fun _ hx ↦ conjRows_pos μ hx,
    (isOddPartEvenMult_iff_conjRow_mod_two μ).mp h⟩

/-- Exact row-length and defect-$1$ invariant for a type-$B_n$ symbol. -/
theorem symbolB_lengths {n : ℕ} {ν : (2 * n + 1).Partition} (h : ν.IsEvenPartEvenMult) :
    (symbolB ν).top.length = ((ν.parts.sort (· ≥ ·)).length + 1) / 2 ∧
    (symbolB ν).bot.length = ((ν.parts.sort (· ≥ ·)).length - 1) / 2 := by
  obtain ⟨hB, _, _⟩ := rawSymbolB_lengths_and_decomp (conjRows ν).length
  obtain ⟨ht, hb, _⟩ := hB (conjRows ν) rfl (isRowsB_conjRows h)
  simpa only [symbolB_def, sort_parts_eq_partsOfRows_conjRows] using ⟨ht, hb⟩

/-- Every type-$B_n$ symbol has defect $1$: `top.length = bot.length + 1`. -/
theorem symbolB_defect {n : ℕ} {ν : (2 * n + 1).Partition} (h : ν.IsEvenPartEvenMult) :
    (symbolB ν).top.length = (symbolB ν).bot.length + 1 := by
  obtain ⟨ht, hb⟩ := symbolB_lengths h
  have hodd : Odd (ν.parts.sort (· ≥ ·)).length := by
    rw [Multiset.length_sort]; exact odd_card_parts_of_isEvenPartEvenMult h
  obtain ⟨k, hk⟩ := hodd
  omega

/-- Every type-$C_n$ symbol has defect $1$: `top.length = bot.length + 1`. -/
theorem symbolC_defect {n : ℕ} {μ : (2 * n).Partition} (h : μ.IsOddPartEvenMult) :
    (symbolC μ).top.length = (symbolC μ).bot.length + 1 := by
  obtain ⟨_, _, hC⟩ := rawSymbolB_lengths_and_decomp (conjRows μ).length
  obtain ⟨hCe, hCo⟩ := hC (conjRows μ) rfl (isRowsC_conjRows h)
  have hsort := sort_parts_eq_partsOfRows_conjRows μ
  rcases Nat.mod_two_eq_zero_or_one (μ.parts.sort (· ≥ ·)).length with he | ho
  · obtain ⟨ht, hb, _⟩ := hCe (by rwa [← hsort])
    rw [symbolC_eq_of_even_len he, hsort]
    simp [ht, hb]
  · obtain ⟨ht, hb, _⟩ := hCo (by rwa [← hsort])
    rw [symbolC_eq_of_odd_len ho, hsort]
    simp only [ht, hb]
    rw [← hsort]; omega

/-- **Type-$B_n$ row-contribution decomposition**: for every $\nu \in \mathcal{P}_1(2n+1)$, the
symbol `symbolB ν` is equivalent to the sum of conjugate-row contributions
`symbolFromConjRows .B (conjRows ν)`. -/
theorem symbolB_equiv_symbolFromConjRows {n : ℕ} {ν : (2 * n + 1).Partition}
    (h : ν.IsEvenPartEvenMult) :
    (symbolB ν).Equiv (symbolFromConjRows .B (conjRows ν)) := by
  obtain ⟨hB, _, _⟩ := rawSymbolB_lengths_and_decomp (conjRows ν).length
  obtain ⟨_, _, hsym⟩ := hB (conjRows ν) rfl (isRowsB_conjRows h)
  simpa only [symbolB_def, sort_parts_eq_partsOfRows_conjRows] using hsym

/-- **Type-$C_n$ row-contribution decomposition**: for every $\mu \in \mathcal{P}_{-1}(2n)$, the
symbol `symbolC μ` is equivalent to the sum of conjugate-row contributions
`symbolFromConjRows .C (conjRows μ)`. -/
theorem symbolC_equiv_symbolFromConjRows {n : ℕ} {μ : (2 * n).Partition}
    (h : μ.IsOddPartEvenMult) :
    (symbolC μ).Equiv (symbolFromConjRows .C (conjRows μ)) := by
  obtain ⟨_, _, hC⟩ := rawSymbolB_lengths_and_decomp (conjRows μ).length
  obtain ⟨hCe, hCo⟩ := hC (conjRows μ) rfl (isRowsC_conjRows h)
  have hsort := sort_parts_eq_partsOfRows_conjRows μ
  rcases Nat.mod_two_eq_zero_or_one (μ.parts.sort (· ≥ ·)).length with he | ho
  · obtain ⟨_, _, hsym⟩ := hCe (by rwa [← hsort])
    rw [symbolC_eq_of_even_len he, hsort]; exact hsym
  · obtain ⟨_, _, hsym⟩ := hCo (by rwa [← hsort])
    rw [symbolC_eq_of_odd_len ho, hsort]; exact hsym

/-- **Type-$D_n$ standard row-contribution decomposition**: for every
$\mu \in \mathcal{P}_1(2n)$, the standard defect-$0$ Lusztig symbol `symbolDStd μ` is equivalent to
the sum of conjugate-row contributions `symbolFromConjRows .D (conjRows μ)`. -/
theorem symbolDStd_equiv_symbolFromConjRows {n : ℕ} {μ : (2 * n).Partition}
    (h : μ.IsEvenPartEvenMult) :
    (symbolDStd μ).Equiv (symbolFromConjRows .D (conjRows μ)) := by
  obtain ⟨_, hD, _⟩ := rawSymbolB_lengths_and_decomp (conjRows μ).length
  obtain ⟨_, _, hsym, _⟩ := hD (conjRows μ) rfl (isRowsD_conjRows h)
  simpa only [symbolDStd_def, sort_parts_eq_partsOfRows_conjRows] using hsym

/-- When $\mu \in \mathcal{P}_1(2n)$ is either empty or contains part `1`, `symbolD μ` is
equivalent to the standard Lusztig symbol `symbolDStd μ` (and has defect `1` whenever `μ` is
nonempty). -/
theorem symbolD_equiv_symbolDStd_of_mem_one {n : ℕ} {μ : (2 * n).Partition}
    (h : μ.IsEvenPartEvenMult) (h1 : μ.parts = 0 ∨ 1 ∈ μ.parts) :
    (symbolD μ).Equiv (symbolDStd μ) := by
  rcases h1 with hemp | hmem
  · have hnil : μ.parts.sort (· ≥ ·) = [] := by simp [hemp]
    rw [symbolD_eq_zero_of_empty hnil, symbolDStd_def, hnil, rawSymbolB_nil]
    rfl
  · have hne : μ.parts.sort (· ≥ ·) ≠ [] := by
      intro hnil
      have := (Multiset.mem_sort (· ≥ ·)).mpr hmem
      rw [hnil] at this; cases this
    have hcpos : 0 < μ.parts.count 1 := Multiset.count_pos.mpr hmem
    have hdiff : conjRow μ 1 < conjRow μ 0 := by
      have hc := count_succ_eq_conjRow_sub μ 0
      simp only [Nat.zero_add] at hc
      omega
    obtain ⟨s₁, rest, hcr⟩ : ∃ s₁ rest, conjRows μ = s₁ :: rest := by
      cases hrows : conjRows μ with
      | nil =>
        have : conjRow μ 0 = 0 := by simp [conjRow_def, hrows]
        omega
      | cons a t => exact ⟨a, t, rfl⟩
    have hlt : rest.headD 0 < s₁ := by
      have h0 : conjRow μ 0 = s₁ := by simp [conjRow_def, hcr]
      have h1' : conjRow μ 1 = rest.headD 0 := by
        cases rest <;> simp [conjRow_def, hcr]
      omega
    obtain ⟨_, hD, _⟩ := rawSymbolB_lengths_and_decomp (conjRows μ).length
    obtain ⟨_, _, _, hhead0⟩ := hD (conjRows μ) rfl (isRowsD_conjRows h)
    have htop0 : (rawSymbolB (μ.parts.sort (· ≥ ·))).top.head? = some 0 := by
      rw [sort_parts_eq_partsOfRows_conjRows]
      exact hhead0 s₁ rest hcr hlt
    obtain ⟨t, ht⟩ : ∃ t, (rawSymbolB (μ.parts.sort (· ≥ ·))).top = 0 :: t := by
      cases hraw : (rawSymbolB (μ.parts.sort (· ≥ ·))).top with
      | nil => simp [hraw] at htop0
      | cons x xs =>
        simp only [hraw, List.head?_cons, Option.some.injEq] at htop0
        exact ⟨xs, by rw [htop0]⟩
    rw [symbolD_eq_tail_top_of_nonempty hne, symbolDStd_def]
    dsimp only
    rw [ht]
    ext <;> simp

/-- Defect-$1$ invariant for `symbolD μ` when $\mu \in \mathcal{P}_1(2n)$ contains part `1`. -/
theorem symbolD_defect_of_mem_one {n : ℕ} {μ : (2 * n).Partition}
    (h : μ.IsEvenPartEvenMult) (h1 : 1 ∈ μ.parts) :
    (symbolD μ).top.length = (symbolD μ).bot.length + 1 := by
  have hne : μ.parts.sort (· ≥ ·) ≠ [] := by
    intro hnil
    have := (Multiset.mem_sort (· ≥ ·)).mpr h1
    rw [hnil] at this; cases this
  have hsort := sort_parts_eq_partsOfRows_conjRows μ
  obtain ⟨_, hD, _⟩ := rawSymbolB_lengths_and_decomp (conjRows μ).length
  obtain ⟨ht, hb, _, _⟩ := hD (conjRows μ) rfl (isRowsD_conjRows h)
  have hlen_pos : 0 < (μ.parts.sort (· ≥ ·)).length := List.length_pos_of_ne_nil hne
  have hev : Even (μ.parts.sort (· ≥ ·)).length := by
    rw [Multiset.length_sort]; exact even_card_parts_of_isEvenPartEvenMult h
  rw [symbolD_eq_tail_top_of_nonempty hne, hsort]
  simp only [List.length_tail, ht, hb]
  rw [← hsort]
  obtain ⟨r, hr⟩ := hev
  omega

/-- **Type-$D_n$ row-contribution decomposition for partitions containing `1` (or empty)**. -/
theorem symbolD_equiv_symbolFromConjRows_of_mem_one {n : ℕ} {μ : (2 * n).Partition}
    (h : μ.IsEvenPartEvenMult) (h1 : μ.parts = 0 ∨ 1 ∈ μ.parts) :
    (symbolD μ).Equiv (symbolFromConjRows .D (conjRows μ)) :=
  (symbolD_equiv_symbolDStd_of_mem_one h h1).trans (symbolDStd_equiv_symbolFromConjRows h)

/-- **Type-$D_n$ row-contribution decomposition for all rigid type-$D_n$ partitions**:
every rigid type-$D_n$ partition is either empty (`n = 0`) or contains part `1`, so `symbolD μ` is
equivalent to `symbolFromConjRows .D (conjRows μ)`. -/
theorem symbolD_equiv_symbolFromConjRows_of_isRigidTypeD {n : ℕ} {μ : (2 * n).Partition}
    (h : IsRigidTypeD μ) :
    (symbolD μ).Equiv (symbolFromConjRows .D (conjRows μ)) := by
  refine symbolD_equiv_symbolFromConjRows_of_mem_one h.1 ?_
  by_cases hemp : μ.parts = 0
  · exact Or.inl hemp
  · right
    have hne : conjRows μ ≠ [] := by
      intro hnil
      have h0 : 2 * n = 0 := (conjRows_eq_nil_iff).mp hnil
      have hsum : μ.parts.sum = 0 := μ.parts_sum.trans h0
      apply hemp
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro x hx
      have hpos : 0 < x := μ.parts_pos hx
      have hle : x ≤ μ.parts.sum := Multiset.le_sum_of_mem hx
      omega
    have hchain := ((isRigidTypeD_iff_conjRows μ).mp h).1
    have hdiff : conjRow μ 1 < conjRow μ 0 := by
      cases hcr : conjRows μ with
      | nil => exact absurd hcr hne
      | cons s₁ rest =>
        cases rest with
        | nil =>
          have hpos : 0 < s₁ := conjRows_pos μ (by simp [hcr])
          simp [conjRow_def, hcr, hpos]
        | cons s₂ rest' =>
          have hgt : s₁ > s₂ := (List.isChain_cons_cons.mp (hcr ▸ hchain)).1
          simpa [conjRow_def, hcr] using hgt
    have hc : μ.parts.count 1 = conjRow μ 0 - conjRow μ 1 := count_succ_eq_conjRow_sub μ 0
    exact Multiset.count_pos.mp (by omega)

/-- **Sharpness counterexample for `symbolD` vs. `symbolDStd` in type $D_n$**: on the non-rigid
type-$D_2$ partition $\mu = [2, 2]$ (which has $1 \notin \mu$), `symbolD μ = ⟨[1], []⟩` deletes the
nonzero entry `1` from the bottom row, whereas `symbolDStd μ = ⟨[1], [1]⟩` matches
`symbolFromConjRows .D (conjRows μ)`. -/
theorem symbolD_not_equiv_symbolDStd_two_two :
    ∃ μ : (2 * 2).Partition,
      μ.IsEvenPartEvenMult ∧
      1 ∉ μ.parts ∧
      symbolD μ = ⟨[1], []⟩ ∧
      symbolDStd μ = ⟨[1], [1]⟩ ∧
      ¬ (symbolD μ).Equiv (symbolDStd μ) ∧
      (symbolDStd μ).Equiv (symbolFromConjRows .D (conjRows μ)) := by
  let μ : (2 * 2).Partition := ofList [2, 2] rfl
  have hs : ([2, 2] : List ℕ).SortedGE := by simp [List.sortedGE_iff_pairwise]
  have hsort : μ.parts.sort (· ≥ ·) = [2, 2] :=
    sort_ofList_of_sortedGE_pos [2, 2] (by decide) hs rfl
  have hparts : μ.parts = ↑([2, 2] : List ℕ) :=
    ofList_parts_of_pos [2, 2] (by decide) rfl
  have hev : μ.IsEvenPartEvenMult := by
    rw [isEvenPartEvenMult_iff_forall_fin, hparts]
    decide
  have hraw : rawSymbolB [2, 2] = ⟨[1], [1]⟩ := rawSymbolB_two_two
  have hsymD : symbolD μ = ⟨[1], []⟩ := by
    rw [symbolD_eq_tail_top_of_nonempty (by rw [hsort]; simp), hsort, hraw]; rfl
  have hsymDStd : symbolDStd μ = ⟨[1], [1]⟩ := by
    rw [symbolDStd_def, hsort, hraw]
  refine ⟨μ, hev, by rw [hparts]; decide, hsymD, hsymDStd, ?_,
    symbolDStd_equiv_symbolFromConjRows hev⟩
  rw [hsymD, hsymDStd, ClassicalSymbol.equiv_def]
  simp [ClassicalSymbol.ext_iff]


end Papers.arxiv_1711_03463
