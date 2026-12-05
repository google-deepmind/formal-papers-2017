/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import «Papers».arxiv_1711_03463.SDualityMaps

/-!
# Algorithms $EE$, $OO$, $CE$, $CO$, $BO$, $BE$ and Functorial Correspondence

This module formalizes Sections 4.1–4.4 (Propositions 4.1–4.4 and Figs. 14–26) of Chuanzhong Li
and Bao Shou, *Rigid Surface Operator and Symbol Invariant of Partitions* (`arXiv:1711.03463v3`):

- Row-level algorithms **`algCtoBRows`** (covering $EE$, $OO$, $CE$, $CO$, Figs. 14–17) and
  **`algBtoCRows`** (covering $BO$, $BE$, Figs. 21–22), acting by transferring the longest
  conjugate row between the two factors with $\pm 1$ box adjustment.
- **Propositions 4.1 and 4.3**: unconditional symbol preservation of $EE$, $OO$, $CE$, $CO$, and
  of $BO$, $BE$.
- **Proposition 4.2**: $EE$ and $OO$ unconditionally preserve all rigidity conditions.
- **Exact rigidity failure characterizations (Type `IC` / `IB` obstructions)**:
  - Under $CE$ / $CO$ (when the leading rows have opposite parity and $L(C_2) > L(C_1)$), rigidity
    holds **if and only if** $L(C_2) \neq L(C_1) + 1$; when $L(C_2) = L(C_1) + 1$, part $1$ has
    multiplicity exactly $2$ in the receiving factor, violating rigid condition 2.
  - Under $CES$ / $COS$ (Figs. 18–19), transferring the shorter leading row preserves total box
    count and symbol (`algCESRows_preserves_sum_and_symbol`, `algCOSRows_preserves_sum_and_symbol`),
    but when $L_2 = L_1 + 1$ creates two equal leading conjugate rows, violating `IsRigidRowsB` /
    `IsRigidRowsD` (`algCESRows_not_rigid`, `algCOSRows_not_rigid`).
  - Under $BO$ / $BE$ (Figs. 21–22), rigidity holds **if and only if** $|L(B_1) - L(D_2)| \neq 1$;
    when $|L(B_1) - L(D_2)| = 1$, two equal leading conjugate rows arise, violating rigid
    condition 1.
  - Pre-swap obstructions (Figs. 20 and 23(a)–(b), and their symmetric $BE$ counterparts):
    row-level maps `preSwapCBERows`, `preSwapBOEaRows`, `preSwapBOEbRows`, `preSwapBEaRows`,
    `preSwapBEbRows` preserve total box count and symbol, yet under $|L_1 - L_2| = 1$ each violates
    rigidity (`*_not_rigid`).
- **Proposition 4.4 (Functorial 1-to-1 correspondence)**: on the ordered non-exceptional domain
  `IsNonExceptionalOrderedC` ($L_1 \le L_2$, $L_2 \neq L_1 + 1$) and `IsNonExceptionalB`, `algCtoB`
  and `algBtoC` are exact mutual-inverse bijections preserving rigidity and symbol, inducing a
  1-to-1 correspondence between same-theory symbol-preserving endomorphisms (Figs. 24–26; see
  `README.md` Note 2 for unordered $C_n$ pairs with $L_1 = L_2$ and $C_1 \neq C_2$ at $n \ge 7$).

## Main declarations

- `Papers.arxiv_1711_03463.partLength`, `Papers.arxiv_1711_03463.algCtoBRows`,
  `Papers.arxiv_1711_03463.algBtoCRows`
- `Papers.arxiv_1711_03463.algCtoBRows_preserves_sum_and_symbol`,
  `Papers.arxiv_1711_03463.algBtoCRows_preserves_sum_and_symbol`
- `Papers.arxiv_1711_03463.prop_eeoo`, `Papers.arxiv_1711_03463.algCtoBRows_rigid_iff`,
  `Papers.arxiv_1711_03463.algBtoCRows_rigid_iff`
- `Papers.arxiv_1711_03463.algCESRows`, `Papers.arxiv_1711_03463.algCESRows_not_rigid`,
  `Papers.arxiv_1711_03463.algCOSRows`, `Papers.arxiv_1711_03463.algCOSRows_not_rigid`
- `Papers.arxiv_1711_03463.preSwapCBERows`, `Papers.arxiv_1711_03463.preSwapCBERows_not_rigid`,
  `Papers.arxiv_1711_03463.preSwapBOEaRows`, `Papers.arxiv_1711_03463.preSwapBOEaRows_not_rigid`,
  `Papers.arxiv_1711_03463.preSwapBOEbRows`, `Papers.arxiv_1711_03463.preSwapBOEbRows_not_rigid`,
  `Papers.arxiv_1711_03463.preSwapBEaRows`, `Papers.arxiv_1711_03463.preSwapBEaRows_not_rigid`,
  `Papers.arxiv_1711_03463.preSwapBEbRows`, `Papers.arxiv_1711_03463.preSwapBEbRows_not_rigid`
- `Papers.arxiv_1711_03463.IsNonExceptionalOrderedC`,
  `Papers.arxiv_1711_03463.IsNonExceptionalB`,
  `Papers.arxiv_1711_03463.algCtoB`, `Papers.arxiv_1711_03463.algBtoC`,
  `Papers.arxiv_1711_03463.prop_oto`

## Source correspondence

- `arXiv:1711.03463v3` (`Rigid_surface_operators_and_Symbol_Invariant_of_Partitions.tex`):
  - Sections 4.1–4.2 (Figs. 14–20, Propositions 4.1–4.3, L970–1115) ↔ `algCtoBRows`,
    `algCtoBRows_preserves_sum_and_symbol`, `prop_eeoo`, `algCtoBRows_rigid_iff`, `algCESRows`,
    `algCOSRows`, `preSwapCBERows`
  - Section 4.3 (Figs. 21–23, L1119–1185) ↔ `algBtoCRows`, `algBtoCRows_preserves_sum_and_symbol`,
    `algBtoCRows_rigid_iff`, `preSwapBOEaRows`, `preSwapBOEbRows`, `preSwapBEaRows`,
    `preSwapBEbRows`
  - Section 4.4 (Proposition 4.4, Figs. 24–26, L1188–1236) ↔ `algCtoB`, `algBtoC`, `prop_oto`
-/

public section

open Nat.Partition

namespace Papers.arxiv_1711_03463

/-! ### 1. Leading conjugate-row length $L(\lambda)$ and row-level algorithms -/

/-- The length $L(\lambda)$ of a partition $\lambda$, equal to the longest conjugate row
`conjRow λ 0 = (conjRows λ).headD 0` (the number of parts of $\lambda$). -/
@[expose] def partLength {N : ℕ} (μ : N.Partition) : ℕ :=
  (conjRows μ).headD 0

theorem partLength_eq_conjRow_zero {N : ℕ} (μ : N.Partition) :
    partLength μ = conjRow μ 0 := by
  rw [partLength, conjRow_def]
  cases conjRows μ <;> rfl

/-- Row-level rigidity predicate for a $C$-type conjugate-row list `r`. -/
@[expose] def IsRigidRowsC (r : List ℕ) : Prop :=
  (∀ s ∈ r, 0 < s) ∧ r.IsChain (· > ·) ∧
    (∀ j : ℕ, r.getD (2 * j) 0 % 2 = r.getD (2 * j + 1) 0 % 2) ∧
    (∀ j : ℕ, r.getD (2 * j + 1) 0 - r.getD (2 * j + 2) 0 ≠ 2)

/-- Row-level rigidity predicate for a $B$-type conjugate-row list `r`. -/
@[expose] def IsRigidRowsB (r : List ℕ) : Prop :=
  (∀ s ∈ r, 0 < s) ∧ r.IsChain (· > ·) ∧ Odd (r.getD 0 0) ∧
    (∀ j : ℕ, r.getD (2 * j + 1) 0 % 2 = r.getD (2 * j + 2) 0 % 2) ∧
    (∀ j : ℕ, r.getD (2 * j) 0 - r.getD (2 * j + 1) 0 ≠ 2)

/-- Row-level rigidity predicate for a $D$-type conjugate-row list `r`. -/
@[expose] def IsRigidRowsD (r : List ℕ) : Prop :=
  (∀ s ∈ r, 0 < s) ∧ r.IsChain (· > ·) ∧ Even (r.getD 0 0) ∧
    (∀ j : ℕ, r.getD (2 * j + 1) 0 % 2 = r.getD (2 * j + 2) 0 % 2) ∧
    (∀ j : ℕ, r.getD (2 * j) 0 - r.getD (2 * j + 1) 0 ≠ 2)

theorem isRigidRowsC_of_partition {k : ℕ} {μ : (2 * k).Partition} (h : μ.IsRigidTypeC) :
    IsRigidRowsC (conjRows μ) := by
  have hrc := (isRigidTypeC_iff_conjRows μ).mp h
  exact ⟨fun s hs ↦ conjRows_pos μ hs, hrc.1,
    fun j ↦ by simpa only [conjRow_def] using hrc.2.1 j,
    fun j ↦ by simpa only [conjRow_def] using hrc.2.2 j⟩

theorem isRigidRowsB_of_partition {k : ℕ} {ν : (2 * k + 1).Partition} (h : ν.IsRigidTypeB) :
    IsRigidRowsB (conjRows ν) := by
  have hrb := (isRigidTypeB_iff_conjRows ν).mp h
  exact ⟨fun s hs ↦ conjRows_pos ν hs, hrb.1,
    by simpa only [conjRow_def] using hrb.2.1,
    fun j ↦ by simpa only [conjRow_def] using hrb.2.2.1 j,
    fun j ↦ by simpa only [conjRow_def] using hrb.2.2.2 j⟩

theorem isRigidRowsD_of_partition {k : ℕ} {μ : (2 * k).Partition} (h : IsRigidTypeD μ) :
    IsRigidRowsD (conjRows μ) := by
  have hrd := (isRigidTypeD_iff_conjRows μ).mp h
  exact ⟨fun s hs ↦ conjRows_pos μ hs, hrd.1,
    by simpa only [conjRow_def] using hrd.2.1,
    fun j ↦ by simpa only [conjRow_def] using hrd.2.2.1 j,
    fun j ↦ by simpa only [conjRow_def] using hrd.2.2.2 j⟩

/-- Unified row-level $C_n \to B_n$ algorithm (`EE`, `OO`, `CE`, `CO`) on ordered conjugate-row
lists `(r₁, r₂)` with `r₁.headD 0 ≤ r₂.headD 0`:
- `r₂ = []` (so `r₁ = []`): outputs `([1], [])`.
- `r₂ = h₂ :: t₂` with `h₂` even (`EE` if `r₁.headD 0` even, `CE` if odd):
  returns `((h₂ + 1) :: r₁, t₂)`.
- `r₂ = h₂ :: t₂` with `h₂` odd (`OO` if `r₁.headD 0` odd, `CO` if even):
  returns `(t₂, (h₂ + 1) :: r₁)`. -/
@[expose] def algCtoBRows (r₁ r₂ : List ℕ) : List ℕ × List ℕ :=
  match r₂ with
  | [] => ([1], [])
  | h₂ :: t₂ =>
    if h₂ % 2 == 0 then ((h₂ + 1) :: r₁, t₂)
    else (t₂, (h₂ + 1) :: r₁)

/-- Unified row-level $B_n \to C_n$ algorithm (`BO`, `BE`) on conjugate-row lists `(rB, rD)`:
- `BO` (when `rB.headD 0 > rD.headD 0`): deletes `hB` from `rB` and prepends `hB - 1` (omitted when
  `hB = 1` and `rD = []`) to `rD`.
- `BE` (when `rD.headD 0 > rB.headD 0`): deletes `hD` from `rD` and prepends `hD - 1` to `rB`.
Returns `(r₁, r₂)` with the receiving factor placed second (`r₁.headD 0 ≤ r₂.headD 0`). -/
@[expose] def algBtoCRows (rB rD : List ℕ) : List ℕ × List ℕ :=
  match rB, rD with
  | [], _ => ([], [])
  | hB :: tB, [] =>
    if hB = 1 then ([], []) else (tB, [hB - 1])
  | hB :: tB, hD :: tD =>
    if hB > hD then (tB, (hB - 1) :: hD :: tD)
    else (tD, (hD - 1) :: hB :: tB)

/-! ### 2. Unconditional symbol preservation -/

private lemma rowContribution_C_zero_eq_BD_zero_succ (h₂ : ℕ) :
    rowContribution .C 0 h₂ = rowContribution .B 0 (h₂ + 1) ∧
    rowContribution .C 0 h₂ = rowContribution .D 0 (h₂ + 1) := by
  have hBD : rowContribution .B 0 (h₂ + 1) = rowContribution .D 0 (h₂ + 1) :=
    prop_pair_row _ rfl
  have hmain : rowContribution .C 0 h₂ = rowContribution .B 0 (h₂ + 1) := by
    rcases Nat.even_or_odd h₂ with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hodd : Odd (m + m + 1) := ⟨m, by omega⟩
      have hp1 : pairRowPositionOf .B 0 = .top := rfl
      have hp2 : pairRowPositionOf .C 0 = .bottom := rfl
      have := (prop_row_eo (ty₁ := .B) (ty₂ := .C) (i₁ := 0) (i₂ := 0) hodd).2 hp1 hp2
      simpa only [Nat.add_sub_cancel] using this.symm
    · have hp1 : pairRowPositionOf .C 0 = .bottom := rfl
      have hp2 : pairRowPositionOf .B 0 = .top := rfl
      exact (prop_row_eo (ty₁ := .C) (ty₂ := .B) (i₁ := 0) (i₂ := 0) ⟨m, rfl⟩).1 hp1 hp2
  exact ⟨hmain, hmain.trans hBD⟩

/-- `algCtoBRows` (covering $EE$, $OO$, $CE$, and $CO$) unconditionally preserves total box count
(`+1` box) and the combined symbol invariant. -/
theorem algCtoBRows_preserves_sum_and_symbol (r₁ r₂ : List ℕ) (hnil : r₂ = [] → r₁ = []) :
    let p := algCtoBRows r₁ r₂
    p.1.sum + p.2.sum = r₁.sum + r₂.sum + 1 ∧
    symbolFromConjRows .B p.1 + symbolFromConjRows .D p.2 =
      symbolFromConjRows .C r₁ + symbolFromConjRows .C r₂ := by
  cases r₂ with
  | nil =>
    have hr1 : r₁ = [] := hnil rfl
    subst hr1
    refine ⟨rfl, ?_⟩
    change (rowContribution .B 0 1 + 0) + 0 = 0 + 0
    rw [rowContribution_eq_pairRowContribution]; rfl
  | cons h₂ t₂ =>
    dsimp only [algCtoBRows]
    by_cases hev : h₂ % 2 == 0
    · simp only [hev, ↓reduceIte, List.sum_cons]
      refine ⟨by omega, ?_⟩
      change (rowContribution .B 0 (h₂ + 1) + symbolFromConjRowsFrom .B 1 r₁) +
          symbolFromConjRows .D t₂ =
        symbolFromConjRows .C r₁ +
          (rowContribution .C 0 h₂ + symbolFromConjRowsFrom .C 1 t₂)
      rw [← (rowContribution_C_zero_eq_BD_zero_succ h₂).1,
        ← symbolFromConjRowsFrom_D_eq_B, symbolFromConjRowsFrom_D_succ_eq_C,
        symbolFromConjRowsFrom_C_succ_eq_D]
      change (rowContribution .C 0 h₂ + symbolFromConjRows .C r₁) + symbolFromConjRows .D t₂ =
        symbolFromConjRows .C r₁ + (rowContribution .C 0 h₂ + symbolFromConjRows .D t₂)
      rw [ClassicalSymbol.add_comm (rowContribution .C 0 h₂), ClassicalSymbol.add_assoc]
    · simp only [hev, Bool.false_eq_true, ↓reduceIte, List.sum_cons]
      refine ⟨by omega, ?_⟩
      change symbolFromConjRows .B t₂ +
          (rowContribution .D 0 (h₂ + 1) + symbolFromConjRowsFrom .D 1 r₁) =
        symbolFromConjRows .C r₁ +
          (rowContribution .C 0 h₂ + symbolFromConjRowsFrom .C 1 t₂)
      rw [← (rowContribution_C_zero_eq_BD_zero_succ h₂).2,
        symbolFromConjRowsFrom_D_succ_eq_C, symbolFromConjRowsFrom_C_succ_eq_D]
      change symbolFromConjRowsFrom .B 0 t₂ +
          (rowContribution .C 0 h₂ + symbolFromConjRows .C r₁) =
        symbolFromConjRows .C r₁ +
          (rowContribution .C 0 h₂ + symbolFromConjRowsFrom .D 0 t₂)
      rw [← symbolFromConjRowsFrom_D_eq_B, ClassicalSymbol.add_comm (rowContribution .C 0 h₂),
        ← ClassicalSymbol.add_assoc, ClassicalSymbol.add_comm (symbolFromConjRowsFrom .D 0 t₂),
        ClassicalSymbol.add_assoc, ClassicalSymbol.add_comm (symbolFromConjRowsFrom .D 0 t₂)]

/-- Unconditional symbol preservation of `algBtoCRows` ($BO$ and $BE$) on any valid positive
strictly decreasing conjugate-row lists `(rB, rD)` with `rB ≠ []`. -/
theorem algBtoCRows_preserves_sum_and_symbol {rB rD : List ℕ}
    (hBne : rB ≠ []) (hBpos : ∀ x ∈ rB, 0 < x) (hBch : rB.IsChain (· > ·))
    (hDpos : ∀ x ∈ rD, 0 < x) :
    let p := algBtoCRows rB rD
    p.1.sum + p.2.sum + 1 = rB.sum + rD.sum ∧
    symbolFromConjRows .C p.1 + symbolFromConjRows .C p.2 =
      symbolFromConjRows .B rB + symbolFromConjRows .D rD := by
  cases rB with
  | nil => exact absurd rfl hBne
  | cons hB tB =>
    have hhB : 0 < hB := hBpos hB (by simp)
    cases rD with
    | nil =>
      dsimp only [algBtoCRows]
      by_cases h1 : hB = 1
      · subst h1
        have htB : tB = [] := by
          cases tB with
          | nil => rfl
          | cons y ys =>
            have h1y : 1 > y := (List.isChain_cons_cons.mp hBch).1
            have hy : 0 < y := hBpos y (by simp)
            omega
        subst htB
        simp only [↓reduceIte, List.sum_nil, List.sum_cons]
        refine ⟨rfl, ?_⟩
        change 0 + 0 = (rowContribution .B 0 1 + 0) + 0
        rw [rowContribution_eq_pairRowContribution]; rfl
      · simp only [h1, ↓reduceIte, List.sum_cons, List.sum_nil]
        refine ⟨by omega, ?_⟩
        change symbolFromConjRows .C tB + (rowContribution .C 0 (hB - 1) + 0) =
          (rowContribution .B 0 hB + symbolFromConjRowsFrom .B 1 tB) + 0
        have hrc : rowContribution .C 0 (hB - 1) = rowContribution .B 0 hB := by
          have := (rowContribution_C_zero_eq_BD_zero_succ (hB - 1)).1
          rwa [show hB - 1 + 1 = hB by omega] at this
        rw [ClassicalSymbol.add_zero, ClassicalSymbol.add_zero, hrc,
          ← symbolFromConjRowsFrom_D_eq_B, symbolFromConjRowsFrom_D_succ_eq_C,
          ClassicalSymbol.add_comm]
        rfl
    | cons hD tD =>
      have hhD : 0 < hD := hDpos hD (by simp)
      dsimp only [algBtoCRows]
      by_cases hgt : hB > hD
      · simp only [hgt, ↓reduceIte, List.sum_cons]
        refine ⟨by omega, ?_⟩
        change symbolFromConjRows .C tB +
            (rowContribution .C 0 (hB - 1) + symbolFromConjRowsFrom .C 1 (hD :: tD)) =
          (rowContribution .B 0 hB + symbolFromConjRowsFrom .B 1 tB) +
            symbolFromConjRows .D (hD :: tD)
        have hrc : rowContribution .C 0 (hB - 1) = rowContribution .B 0 hB := by
          have := (rowContribution_C_zero_eq_BD_zero_succ (hB - 1)).1
          rwa [show hB - 1 + 1 = hB by omega] at this
        rw [hrc, symbolFromConjRowsFrom_C_succ_eq_D, ← symbolFromConjRowsFrom_D_eq_B,
          symbolFromConjRowsFrom_D_succ_eq_C]
        change symbolFromConjRows .C tB +
            (rowContribution .B 0 hB + symbolFromConjRows .D (hD :: tD)) =
          (rowContribution .B 0 hB + symbolFromConjRows .C tB) +
            symbolFromConjRows .D (hD :: tD)
        rw [← ClassicalSymbol.add_assoc, ClassicalSymbol.add_comm (symbolFromConjRows .C tB)]
      · simp only [hgt, ↓reduceIte, List.sum_cons]
        refine ⟨by omega, ?_⟩
        change symbolFromConjRows .C tD +
            (rowContribution .C 0 (hD - 1) + symbolFromConjRowsFrom .C 1 (hB :: tB)) =
          symbolFromConjRows .B (hB :: tB) +
            (rowContribution .D 0 hD + symbolFromConjRowsFrom .D 1 tD)
        have hrc : rowContribution .C 0 (hD - 1) = rowContribution .D 0 hD := by
          have := (rowContribution_C_zero_eq_BD_zero_succ (hD - 1)).2
          rwa [show hD - 1 + 1 = hD by omega] at this
        rw [hrc, symbolFromConjRowsFrom_C_succ_eq_D, symbolFromConjRowsFrom_D_eq_B,
          symbolFromConjRowsFrom_D_succ_eq_C]
        change symbolFromConjRows .C tD +
            (rowContribution .D 0 hD + symbolFromConjRows .B (hB :: tB)) =
          symbolFromConjRows .B (hB :: tB) +
            (rowContribution .D 0 hD + symbolFromConjRows .C tD)
        rw [ClassicalSymbol.add_comm (rowContribution .D 0 hD), ← ClassicalSymbol.add_assoc,
          ClassicalSymbol.add_comm (symbolFromConjRows .C tD), ClassicalSymbol.add_assoc,
          ClassicalSymbol.add_comm (symbolFromConjRows .C tD)]

/-! ### 3. Rigidity preservation and exact failure criteria -/

lemma even_sum_of_isRigidRowsC {r : List ℕ} (h : IsRigidRowsC r) : Even r.sum := by
  rcases h with ⟨hpos, hch, hpar, hdiff⟩
  induction r using List.twoStepInduction with
  | nil => exact ⟨0, rfl⟩
  | singleton a =>
    have ha : a % 2 = 0 := by simpa [List.getD] using hpar 0
    exact Nat.even_iff.mpr (by simpa using ha)
  | cons_cons a b t ih =>
    have hpab : a % 2 = b % 2 := by simpa [List.getD] using hpar 0
    have ht : Even t.sum := ih (fun s hs ↦ hpos s (by simp [hs]))
      (by
        cases t with
        | nil => simp
        | cons c u => exact (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).2)
      (fun j ↦ by simpa [List.getD, show 2 * (j + 1) = 2 * j + 2 by omega,
        show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega] using hpar (j + 1))
      (fun j ↦ by simpa [List.getD, show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega,
        show 2 * (j + 1) + 2 = 2 * j + 2 + 2 by omega] using hdiff (j + 1))
    obtain ⟨kt, hkt⟩ := ht
    exact Nat.even_iff.mpr (by simp only [List.sum_cons]; omega)

lemma odd_sum_of_isRigidRowsB {r : List ℕ} (h : IsRigidRowsB r) : Odd r.sum := by
  rcases h with ⟨hpos, hch, hodd0, hpar, hdiff⟩
  cases r with
  | nil => simp [List.getD] at hodd0
  | cons a t =>
    have ha : Odd a := by simpa [List.getD] using hodd0
    have ht_rig : IsRigidRowsC t :=
      ⟨fun s hs ↦ hpos s (by simp [hs]), (List.isChain_cons.mp hch).2,
        fun j ↦ by simpa [List.getD] using hpar j,
        fun j ↦ by
          have h1 := hdiff (j + 1)
          have heq1 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
          have heq2 : 2 * (j + 1) + 1 = (2 * j + 2) + 1 := by omega
          rw [heq2, heq1] at h1
          simpa only [List.getD_cons_succ] using h1⟩
    obtain ⟨ka, rfl⟩ := ha
    obtain ⟨kt, hkt⟩ := even_sum_of_isRigidRowsC ht_rig
    exact ⟨ka + kt, by simp [hkt]; omega⟩

lemma even_sum_of_isRigidRowsD {r : List ℕ} (h : IsRigidRowsD r) : Even r.sum := by
  rcases h with ⟨hpos, hch, hev0, hpar, hdiff⟩
  cases r with
  | nil => exact ⟨0, rfl⟩
  | cons a t =>
    have ha : Even a := by simpa [List.getD] using hev0
    have ht_rig : IsRigidRowsC t :=
      ⟨fun s hs ↦ hpos s (by simp [hs]), (List.isChain_cons.mp hch).2,
        fun j ↦ by simpa [List.getD] using hpar j,
        fun j ↦ by
          have h1 := hdiff (j + 1)
          have heq1 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
          have heq2 : 2 * (j + 1) + 1 = (2 * j + 2) + 1 := by omega
          rw [heq2, heq1] at h1
          simpa only [List.getD_cons_succ] using h1⟩
    obtain ⟨ka, rfl⟩ := ha
    obtain ⟨kt, hkt⟩ := even_sum_of_isRigidRowsC ht_rig
    exact ⟨ka + kt, by simp [hkt]; omega⟩

/-- Exact rigidity characterization for `algCtoBRows`: on rigid $C$-type row lists `(r₁, r₂)` with
`r₁.headD 0 ≤ r₂.headD 0`, the output `(p.1, p.2)` satisfies `IsRigidRowsB p.1 ∧ IsRigidRowsD p.2`
if and only if `r₂.headD 0 ≠ r₁.headD 0 + 1`. When `r₁.headD 0` and `r₂.headD 0` have the same
parity ($EE$ and $OO$), this condition holds automatically; when `r₂.headD 0 = r₁.headD 0 + 1`,
the first two rows of the receiving factor differ by `2`, violating the multiplicity-2 rule. -/
theorem algCtoBRows_rigid_iff {r₁ r₂ : List ℕ}
    (h1 : IsRigidRowsC r₁) (h2 : IsRigidRowsC r₂) (hle : r₁.headD 0 ≤ r₂.headD 0) :
    (IsRigidRowsB (algCtoBRows r₁ r₂).1 ∧ IsRigidRowsD (algCtoBRows r₁ r₂).2) ↔
      r₂.headD 0 ≠ r₁.headD 0 + 1 := by
  cases r₂ with
  | nil =>
    have hr1 : r₁ = [] := by
      cases r₁ with
      | nil => rfl
      | cons a t =>
        have ha : 0 < a := h1.1 a (by simp)
        simp at hle; omega
    subst hr1
    constructor
    · intro _; simp
    · intro _
      refine ⟨⟨fun s hs ↦ by simp [algCtoBRows] at hs; omega, by simp [algCtoBRows],
        ⟨0, by simp [algCtoBRows, List.getD]⟩, fun j ↦ by simp [algCtoBRows, List.getD],
        fun j ↦ by rcases j with _ | j <;> simp [algCtoBRows, List.getD]⟩,
        ⟨by simp [algCtoBRows], by simp [algCtoBRows], ⟨0, by simp [algCtoBRows, List.getD]⟩,
        fun j ↦ by simp [algCtoBRows, List.getD], fun j ↦ by simp [algCtoBRows, List.getD]⟩⟩
  | cons h₂ t₂ =>
    have hh2_pos : 0 < h₂ := h2.1 h₂ (by simp)
    have ht2_ch : t₂.IsChain (· > ·) := (List.isChain_cons.mp h2.2.1).2
    have ht2_pos : ∀ s ∈ t₂, 0 < s := fun s hs ↦ h2.1 s (by simp [hs])
    have ht2_par0 : h₂ % 2 = t₂.getD 0 0 % 2 := by simpa [List.getD] using h2.2.2.1 0
    have ht2_par : ∀ j, t₂.getD (2 * j + 1) 0 % 2 = t₂.getD (2 * j + 2) 0 % 2 := fun j ↦ by
      have := h2.2.2.1 (j + 1)
      have e1 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      have e2 : 2 * (j + 1) + 1 = (2 * j + 2) + 1 := by omega
      rw [e2, e1] at this; simpa only [List.getD_cons_succ] using this
    have ht2_diff : ∀ j, t₂.getD (2 * j) 0 - t₂.getD (2 * j + 1) 0 ≠ 2 := fun j ↦ by
      simpa [List.getD] using h2.2.2.2 j
    have hcons_ch : ((h₂ + 1) :: r₁).IsChain (· > ·) := by
      cases r₁ with
      | nil => simp
      | cons h₁ t₁ =>
        rw [List.isChain_cons_cons]
        simp only [List.headD_cons] at hle
        exact ⟨by omega, h1.2.1⟩
    have hcons_pos : ∀ s ∈ (h₂ + 1) :: r₁, 0 < s := fun s hs ↦ by
      simp only [List.mem_cons] at hs
      rcases hs with rfl | hs'
      · omega
      · exact h1.1 s hs'
    have hcons_par : ∀ j, ((h₂ + 1) :: r₁).getD (2 * j + 1) 0 % 2 =
        ((h₂ + 1) :: r₁).getD (2 * j + 2) 0 % 2 := fun j ↦ by
      simpa [List.getD] using h1.2.2.1 j
    have hcons_diff_tail : ∀ j, ((h₂ + 1) :: r₁).getD (2 * (j + 1)) 0 -
        ((h₂ + 1) :: r₁).getD (2 * (j + 1) + 1) 0 ≠ 2 := fun j ↦ by
      have h1d := h1.2.2.2 j
      have e1 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      have e2 : 2 * (j + 1) + 1 = (2 * j + 2) + 1 := by omega
      rw [e2, e1]; simpa only [List.getD_cons_succ] using h1d
    have hget0 : r₁.getD 0 0 = r₁.headD 0 := by cases r₁ <;> rfl
    dsimp only [algCtoBRows]
    rcases Nat.mod_two_eq_zero_or_one h₂ with hev | hodd
    · simp only [hev, beq_self_eq_true, ↓reduceIte, List.headD_cons]
      constructor
      · intro ⟨hB, _⟩
        have hd0 := hB.2.2.2.2 0
        simp only [Nat.mul_zero, List.getD_cons_zero, List.getD_cons_succ, hget0] at hd0
        omega
      · intro hne
        refine ⟨⟨hcons_pos, hcons_ch, Nat.odd_iff.mpr (by simp [List.getD]; omega), hcons_par,
          fun j ↦ ?_⟩,
          ⟨ht2_pos, ht2_ch, Nat.even_iff.mpr (by omega), ht2_par, ht2_diff⟩⟩
        rcases j with _ | j
        · simp only [Nat.mul_zero, List.getD_cons_zero, List.getD_cons_succ, hget0]; omega
        · exact hcons_diff_tail j
    · have hne0 : (h₂ % 2 == 0) = false := by simp [hodd]
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, List.headD_cons]
      constructor
      · intro ⟨_, hD⟩
        have hd0 := hD.2.2.2.2 0
        simp only [Nat.mul_zero, List.getD_cons_zero, List.getD_cons_succ, hget0] at hd0
        omega
      · intro hne
        refine ⟨⟨ht2_pos, ht2_ch, Nat.odd_iff.mpr (by omega), ht2_par, ht2_diff⟩,
          ⟨hcons_pos, hcons_ch, Nat.even_iff.mpr (by simp [List.getD]; omega), hcons_par,
          fun j ↦ ?_⟩⟩
        rcases j with _ | j
        · simp only [Nat.mul_zero, List.getD_cons_zero, List.getD_cons_succ, hget0]; omega
        · exact hcons_diff_tail j

/-- The algorithms $EE$ and $OO$ (same parity of leading conjugate rows
`r₁.headD 0 % 2 = r₂.headD 0 % 2`) unconditionally preserve all rigid conditions. -/
theorem prop_eeoo {r₁ r₂ : List ℕ}
    (h1 : IsRigidRowsC r₁) (h2 : IsRigidRowsC r₂) (hle : r₁.headD 0 ≤ r₂.headD 0)
    (hsame : r₁.headD 0 % 2 = r₂.headD 0 % 2) :
    IsRigidRowsB (algCtoBRows r₁ r₂).1 ∧ IsRigidRowsD (algCtoBRows r₁ r₂).2 :=
  (algCtoBRows_rigid_iff h1 h2 hle).mpr (by omega)

/-- Exact rigidity characterization for `algBtoCRows` ($BO$ and $BE$): on rigid $(B, D)$ row lists
`(rB, rD)` with `(rB, rD) ≠ ([1], [])`, the output `(p.1, p.2)` satisfies
`IsRigidRowsC p.1 ∧ IsRigidRowsC p.2` if and only if `rB.headD 0 ≠ rD.headD 0 + 1` and
`rD.headD 0 ≠ rB.headD 0 + 1` (i.e. $|L(B_1) - L(D_2)| \neq 1$). When $|L(B_1) - L(D_2)| = 1$,
the receiving factor begins with two equal conjugate rows, violating strict decrease. -/
theorem algBtoCRows_rigid_iff {rB rD : List ℕ}
    (hB : IsRigidRowsB rB) (hD : IsRigidRowsD rD) (hne0 : ¬ (rB = [1] ∧ rD = [])) :
    (IsRigidRowsC (algBtoCRows rB rD).1 ∧ IsRigidRowsC (algBtoCRows rB rD).2) ↔
      (rB.headD 0 ≠ rD.headD 0 + 1 ∧ rD.headD 0 ≠ rB.headD 0 + 1) := by
  cases rB with
  | nil => exact absurd (by simpa [List.getD] using hB.2.2.1 : Odd 0) (by decide)
  | cons hB0 tB =>
    have hB0_odd : Odd hB0 := by simpa [List.getD] using hB.2.2.1
    have hB0_pos : 0 < hB0 := hB.1 hB0 (by simp)
    have htB_rig : IsRigidRowsC tB :=
      ⟨fun s hs ↦ hB.1 s (by simp [hs]), (List.isChain_cons.mp hB.2.1).2,
        fun j ↦ by simpa [List.getD] using hB.2.2.2.1 j,
        fun j ↦ by
          have h1 := hB.2.2.2.2 (j + 1)
          have e1 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
          have e2 : 2 * (j + 1) + 1 = (2 * j + 2) + 1 := by omega
          rw [e2, e1] at h1; simpa only [List.getD_cons_succ] using h1⟩
    cases rD with
    | nil =>
      have hB_ne1 : hB0 ≠ 1 := by
        intro h1; subst h1
        have htB_nil : tB = [] := by
          cases tB with
          | nil => rfl
          | cons y ys =>
            have h1y : 1 > y := (List.isChain_cons_cons.mp hB.2.1).1
            have hy : 0 < y := hB.1 y (by simp)
            omega
        exact hne0 ⟨by rw [htB_nil], rfl⟩
      dsimp only [algBtoCRows]
      simp only [hB_ne1, ↓reduceIte, List.headD_cons, List.headD_nil]
      constructor
      · intro _; exact ⟨by omega, by omega⟩
      · intro _
        refine ⟨htB_rig, ⟨fun s hs ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; omega,
          by simp, fun j ↦ ?_, fun j ↦ ?_⟩⟩
        · rcases j with _ | j
          · obtain ⟨k, rfl⟩ := hB0_odd; simp [List.getD]
          · rw [List.getD_eq_default _ _ (by dsimp; omega),
                List.getD_eq_default _ _ (by dsimp; omega)]
        · rw [List.getD_eq_default _ _ (by dsimp; omega),
              List.getD_eq_default _ _ (by dsimp; omega)]
          omega
    | cons hD0 tD =>
      have hD0_ev : Even hD0 := by simpa [List.getD] using hD.2.2.1
      have hD0_pos : 0 < hD0 := hD.1 hD0 (by simp)
      have hne_eq : hB0 ≠ hD0 := by
        obtain ⟨kb, rfl⟩ := hB0_odd; obtain ⟨kd, rfl⟩ := hD0_ev; omega
      have htD_rig : IsRigidRowsC tD :=
        ⟨fun s hs ↦ hD.1 s (by simp [hs]), (List.isChain_cons.mp hD.2.1).2,
          fun j ↦ by simpa [List.getD] using hD.2.2.2.1 j,
          fun j ↦ by
            have h1 := hD.2.2.2.2 (j + 1)
            have e1 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
            have e2 : 2 * (j + 1) + 1 = (2 * j + 2) + 1 := by omega
            rw [e2, e1] at h1; simpa only [List.getD_cons_succ] using h1⟩
      dsimp only [algBtoCRows]
      by_cases hgt : hB0 > hD0
      · simp only [hgt, ↓reduceIte, List.headD_cons]
        constructor
        · intro ⟨_, hC2⟩
          have h12 : hB0 - 1 > hD0 := (List.isChain_cons_cons.mp hC2.2.1).1
          exact ⟨by omega, by omega⟩
        · intro ⟨hne1, _⟩
          refine ⟨htB_rig, ⟨fun s hs ↦ ?_, ?_, fun j ↦ ?_, fun j ↦ ?_⟩⟩
          · rcases List.mem_cons.mp hs with rfl | hs'
            · omega
            · exact hD.1 s hs'
          · rw [List.isChain_cons_cons]; exact ⟨by omega, hD.2.1⟩
          · rcases j with _ | j
            · obtain ⟨kb, rfl⟩ := hB0_odd; obtain ⟨kd, rfl⟩ := hD0_ev
              simp [List.getD]; omega
            · have := hD.2.2.2.1 j
              have e1 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
              have e2 : 2 * (j + 1) + 1 = (2 * j + 2) + 1 := by omega
              rw [e2, e1]; simpa only [List.getD_cons_succ] using this
          · simpa [List.getD] using hD.2.2.2.2 j
      · have hlt : hD0 > hB0 := by omega
        simp only [hgt, ↓reduceIte, List.headD_cons]
        constructor
        · intro ⟨_, hC2⟩
          have h12 : hD0 - 1 > hB0 := (List.isChain_cons_cons.mp hC2.2.1).1
          exact ⟨by omega, by omega⟩
        · intro ⟨_, hne2⟩
          refine ⟨htD_rig, ⟨fun s hs ↦ ?_, ?_, fun j ↦ ?_, fun j ↦ ?_⟩⟩
          · rcases List.mem_cons.mp hs with rfl | hs'
            · omega
            · exact hB.1 s hs'
          · rw [List.isChain_cons_cons]; exact ⟨by omega, hB.2.1⟩
          · rcases j with _ | j
            · obtain ⟨kb, rfl⟩ := hB0_odd; obtain ⟨kd, rfl⟩ := hD0_ev
              simp [List.getD]; omega
            · have := hB.2.2.2.1 j
              have e1 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
              have e2 : 2 * (j + 1) + 1 = (2 * j + 2) + 1 := by omega
              rw [e2, e1]; simpa only [List.getD_cons_succ] using this
          · simpa [List.getD] using hB.2.2.2.2 j

/-! ### 4. Row-level obstruction maps (`CES`, `COS`, and pre-swap maps) -/

/-- Row-level algorithm $CES$: moves the shorter (even) leading row `h₁` from `r₁ = h₁ :: t₁`
onto `r₂` with `+1` box appended, yielding `((h₁ + 1) :: r₂, t₁)`. -/
@[expose] def algCESRows (r₁ r₂ : List ℕ) : List ℕ × List ℕ :=
  match r₁ with
  | [] => ([1], r₂)
  | h₁ :: t₁ => ((h₁ + 1) :: r₂, t₁)

/-- `algCESRows` preserves total box count (`+1`) and the combined symbol invariant. -/
theorem algCESRows_preserves_sum_and_symbol (h₁ : ℕ) (t₁ r₂ : List ℕ) :
    let p := algCESRows (h₁ :: t₁) r₂
    p.1.sum + p.2.sum = (h₁ :: t₁).sum + r₂.sum + 1 ∧
    symbolFromConjRows .B p.1 + symbolFromConjRows .D p.2 =
      symbolFromConjRows .C (h₁ :: t₁) + symbolFromConjRows .C r₂ := by
  dsimp only [algCESRows]
  refine ⟨by simp only [List.sum_cons]; omega, ?_⟩
  change (rowContribution .B 0 (h₁ + 1) + symbolFromConjRowsFrom .B 1 r₂) +
      symbolFromConjRows .D t₁ =
    (rowContribution .C 0 h₁ + symbolFromConjRowsFrom .C 1 t₁) + symbolFromConjRows .C r₂
  rw [← (rowContribution_C_zero_eq_BD_zero_succ h₁).1, ← symbolFromConjRowsFrom_D_eq_B,
    symbolFromConjRowsFrom_D_succ_eq_C, symbolFromConjRowsFrom_C_succ_eq_D]
  change (rowContribution .C 0 h₁ + symbolFromConjRows .C r₂) + symbolFromConjRows .D t₁ =
    (rowContribution .C 0 h₁ + symbolFromConjRows .D t₁) + symbolFromConjRows .C r₂
  rw [ClassicalSymbol.add_assoc, ClassicalSymbol.add_comm (symbolFromConjRows .C r₂),
    ← ClassicalSymbol.add_assoc]

/-- Under `h₂ = h₁ + 1`, `algCESRows` produces two equal leading conjugate rows `h₂ :: h₂ :: t₂`
in the $B$-factor, violating `IsRigidRowsB`. -/
theorem algCESRows_not_rigid {h₁ h₂ : ℕ} {t₁ t₂ : List ℕ} (heq : h₂ = h₁ + 1) :
    ¬ IsRigidRowsB (algCESRows (h₁ :: t₁) (h₂ :: t₂)).1 := by
  intro hB
  have hlt := (List.isChain_cons_cons.mp hB.2.1).1
  omega

/-- Row-level algorithm $COS$: moves the shorter (odd) leading row `h₁` from `r₁ = h₁ :: t₁`
onto `r₂` with `+1` box appended, yielding `(t₁, (h₁ + 1) :: r₂)`. -/
@[expose] def algCOSRows (r₁ r₂ : List ℕ) : List ℕ × List ℕ :=
  match r₁ with
  | [] => ([], [1])
  | h₁ :: t₁ => (t₁, (h₁ + 1) :: r₂)

/-- `algCOSRows` preserves total box count (`+1`) and the combined symbol invariant. -/
theorem algCOSRows_preserves_sum_and_symbol (h₁ : ℕ) (t₁ r₂ : List ℕ) :
    let p := algCOSRows (h₁ :: t₁) r₂
    p.1.sum + p.2.sum = (h₁ :: t₁).sum + r₂.sum + 1 ∧
    symbolFromConjRows .B p.1 + symbolFromConjRows .D p.2 =
      symbolFromConjRows .C (h₁ :: t₁) + symbolFromConjRows .C r₂ := by
  dsimp only [algCOSRows]
  refine ⟨by simp only [List.sum_cons]; omega, ?_⟩
  change symbolFromConjRowsFrom .B 0 t₁ +
      (rowContribution .D 0 (h₁ + 1) + symbolFromConjRowsFrom .D 1 r₂) =
    (rowContribution .C 0 h₁ + symbolFromConjRowsFrom .C 1 t₁) + symbolFromConjRows .C r₂
  rw [← (rowContribution_C_zero_eq_BD_zero_succ h₁).2, ← symbolFromConjRowsFrom_D_eq_B,
    symbolFromConjRowsFrom_D_succ_eq_C, symbolFromConjRowsFrom_C_succ_eq_D]
  change symbolFromConjRows .D t₁ +
      (rowContribution .C 0 h₁ + symbolFromConjRows .C r₂) =
    (rowContribution .C 0 h₁ + symbolFromConjRows .D t₁) + symbolFromConjRows .C r₂
  rw [← ClassicalSymbol.add_assoc, ClassicalSymbol.add_comm (symbolFromConjRows .D t₁)]

/-- Under `h₂ = h₁ + 1`, `algCOSRows` produces two equal leading conjugate rows `h₂ :: h₂ :: t₂`
in the $D$-factor, violating `IsRigidRowsD`. -/
theorem algCOSRows_not_rigid {h₁ h₂ : ℕ} {t₁ t₂ : List ℕ} (heq : h₂ = h₁ + 1) :
    ¬ IsRigidRowsD (algCOSRows (h₁ :: t₁) (h₂ :: t₂)).2 := by
  intro hD
  have hlt := (List.isChain_cons_cons.mp hD.2.1).1
  omega

/-- Row-level pre-swap on a $C_n$ pair `(a :: t₁, h₂ :: b :: t₂)`: swaps the leading row `a`
(index `0`) of `r₁` with the second row `b` (index `1`) of `r₂`, deleting one box from `b` and
appending one box to `a`, producing `((b - 1) :: t₁, h₂ :: (a + 1) :: t₂)`. -/
@[expose] def preSwapCBERows (r₁ r₂ : List ℕ) : List ℕ × List ℕ :=
  match r₁, r₂ with
  | a :: t₁, h₂ :: b :: t₂ => ((b - 1) :: t₁, h₂ :: (a + 1) :: t₂)
  | _, _ => (r₁, r₂)

/-- `preSwapCBERows` preserves total box count and the combined $C_n$ symbol for any `b > 0`. -/
theorem preSwapCBERows_preserves_sum_and_symbol {a h₂ b : ℕ} (t₁ t₂ : List ℕ) (hb : 0 < b) :
    let p := preSwapCBERows (a :: t₁) (h₂ :: b :: t₂)
    p.1.sum + p.2.sum = (a :: t₁).sum + (h₂ :: b :: t₂).sum ∧
    symbolFromConjRows .C p.1 + symbolFromConjRows .C p.2 =
      symbolFromConjRows .C (a :: t₁) + symbolFromConjRows .C (h₂ :: b :: t₂) := by
  dsimp only [preSwapCBERows]
  refine ⟨by simp only [List.sum_cons]; omega, ?_⟩
  change symbolFromConjRows .C ((a :: t₁).set 0 (b - 1)) +
      symbolFromConjRows .C ((h₂ :: b :: t₂).set 1 (a + 1)) = _
  apply symbolFromConjRows_swap_two (by simp) (by simp)
  have hA : rowContribution .C 0 (b - 1) = rowContribution .C 1 b := by
    have h1 := (rowContribution_C_zero_eq_BD_zero_succ (b - 1)).1
    rw [show b - 1 + 1 = b by omega] at h1
    exact h1.trans (prop_pair_row b rfl)
  have hB : rowContribution .C 1 (a + 1) = rowContribution .C 0 a :=
    ((rowContribution_C_zero_eq_BD_zero_succ a).1.trans (prop_pair_row (a + 1) rfl)).symm
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, hA, hB, ClassicalSymbol.add_comm]

/-- Under `h₂ = a + 1`, `preSwapCBERows` produces two equal leading conjugate rows
`h₂ :: h₂ :: t₂` in the second $C$-factor, violating `IsRigidRowsC`. -/
theorem preSwapCBERows_not_rigid {a h₂ b : ℕ} {t₁ t₂ : List ℕ} (heq : h₂ = a + 1) :
    ¬ IsRigidRowsC (preSwapCBERows (a :: t₁) (h₂ :: b :: t₂)).2 := by
  intro hC
  have hlt := (List.isChain_cons_cons.mp hC.2.1).1
  omega

/-- Row-level pre-swap `(a)` before $BO$ on `(hB :: a :: tB', b :: tD)`: swaps row `a` (index `1`
of `B1`) with the leading row `b` (index `0` of `D2`), deleting one box from `b` and appending
one box to `a`, producing `(hB :: (b - 1) :: tB', (a + 1) :: tD)`. -/
@[expose] def preSwapBOEaRows (rB rD : List ℕ) : List ℕ × List ℕ :=
  match rB, rD with
  | hB :: a :: tB', b :: tD => (hB :: (b - 1) :: tB', (a + 1) :: tD)
  | _, _ => (rB, rD)

/-- `preSwapBOEaRows` preserves total box count and the combined $B_n$ symbol for any `b > 0`. -/
theorem preSwapBOEaRows_preserves_sum_and_symbol {hB a b : ℕ} (tB' tD : List ℕ) (hb : 0 < b) :
    let p := preSwapBOEaRows (hB :: a :: tB') (b :: tD)
    p.1.sum + p.2.sum = (hB :: a :: tB').sum + (b :: tD).sum ∧
    symbolFromConjRows .B p.1 + symbolFromConjRows .D p.2 =
      symbolFromConjRows .B (hB :: a :: tB') + symbolFromConjRows .D (b :: tD) := by
  dsimp only [preSwapBOEaRows]
  refine ⟨by simp only [List.sum_cons]; omega, ?_⟩
  change symbolFromConjRows .B ((hB :: a :: tB').set 1 (b - 1)) +
      symbolFromConjRows .D ((b :: tD).set 0 (a + 1)) = _
  apply symbolFromConjRows_swap_two (by simp) (by simp)
  have hA : rowContribution .B 1 (b - 1) = rowContribution .D 0 b := by
    have h1 := (rowContribution_C_zero_eq_BD_zero_succ (b - 1)).2
    rw [show b - 1 + 1 = b by omega] at h1
    exact (prop_pair_row (b - 1) rfl).trans h1
  have hB' : rowContribution .D 0 (a + 1) = rowContribution .B 1 a :=
    ((prop_pair_row a rfl).trans (rowContribution_C_zero_eq_BD_zero_succ a).2).symm
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, hA, hB', ClassicalSymbol.add_comm]

/-- Under `hB = b + 1` (`0 < b`), `preSwapBOEaRows` yields leading difference
`hB - (b - 1) = 2` (part `1` with multiplicity `2`) in the $B$-factor, violating `IsRigidRowsB`. -/
theorem preSwapBOEaRows_not_rigid {hB a b : ℕ} {tB' tD : List ℕ}
    (heq : hB = b + 1) (hb : 0 < b) :
    ¬ IsRigidRowsB (preSwapBOEaRows (hB :: a :: tB') (b :: tD)).1 := by
  intro hrig
  have hd0 := hrig.2.2.2.2 0
  simp only [preSwapBOEaRows, Nat.mul_zero, List.getD_cons_zero, List.getD_cons_succ] at hd0
  omega

/-- Row-level pre-swap `(b)` before $BO$ on `(hB :: a :: c :: tB'', b :: tD)`: swaps row `c`
(index `2` of `B1`, occupying the `top` pairwise position) directly with the leading row `b`
(index `0` of `D2`, also in `top` position), producing `(hB :: a :: b :: tB'', c :: tD)`. -/
@[expose] def preSwapBOEbRows (rB rD : List ℕ) : List ℕ × List ℕ :=
  match rB, rD with
  | hB :: a :: c :: tB'', b :: tD => (hB :: a :: b :: tB'', c :: tD)
  | _, _ => (rB, rD)

/-- `preSwapBOEbRows` preserves total box count and the combined $B_n$ symbol. -/
theorem preSwapBOEbRows_preserves_sum_and_symbol (hB a c b : ℕ) (tB'' tD : List ℕ) :
    let p := preSwapBOEbRows (hB :: a :: c :: tB'') (b :: tD)
    p.1.sum + p.2.sum = (hB :: a :: c :: tB'').sum + (b :: tD).sum ∧
    symbolFromConjRows .B p.1 + symbolFromConjRows .D p.2 =
      symbolFromConjRows .B (hB :: a :: c :: tB'') + symbolFromConjRows .D (b :: tD) := by
  dsimp only [preSwapBOEbRows]
  refine ⟨by simp only [List.sum_cons]; omega, ?_⟩
  change symbolFromConjRows .B ((hB :: a :: c :: tB'').set 2 b) +
      symbolFromConjRows .D ((b :: tD).set 0 c) = _
  apply symbolFromConjRows_swap_two (by simp) (by simp)
  have hA : rowContribution .B 2 b = rowContribution .D 0 b := prop_pair_row b rfl
  have hB' : rowContribution .D 0 c = rowContribution .B 2 c := prop_pair_row c rfl
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, hA, hB', ClassicalSymbol.add_comm]

/-- Under `hB = b + 1` on a rigid $B$-factor `hB :: a :: c :: tB''`, strict decrease gives
`a < hB = b + 1`, so `a ≤ b` and `hB :: a :: b :: tB''` violates `IsRigidRowsB`. -/
theorem preSwapBOEbRows_not_rigid {hB a c b : ℕ} {tB'' tD : List ℕ}
    (hB_rig : IsRigidRowsB (hB :: a :: c :: tB'')) (heq : hB = b + 1) :
    ¬ IsRigidRowsB (preSwapBOEbRows (hB :: a :: c :: tB'') (b :: tD)).1 := by
  intro hrig
  have h1 : hB > a := (List.isChain_cons_cons.mp hB_rig.2.1).1
  have h2 : a > b := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hrig.2.1).2).1
  omega

/-- Symmetric row-level pre-swap `(a)` before $BE$ on `(bB :: tB, hD :: a :: tD')`: swaps row `a`
(index `1` of `D2`) with the leading row `bB` (index `0` of `B1`), deleting one box from `bB` and
appending one box to `a`, producing `((a + 1) :: tB, hD :: (bB - 1) :: tD')`. -/
@[expose] def preSwapBEaRows (rB rD : List ℕ) : List ℕ × List ℕ :=
  match rB, rD with
  | bB :: tB, hD :: a :: tD' => ((a + 1) :: tB, hD :: (bB - 1) :: tD')
  | _, _ => (rB, rD)

/-- `preSwapBEaRows` preserves total box count and the combined $B_n$ symbol for any `bB > 0`. -/
theorem preSwapBEaRows_preserves_sum_and_symbol {bB hD a : ℕ} (tB tD' : List ℕ) (hbB : 0 < bB) :
    let p := preSwapBEaRows (bB :: tB) (hD :: a :: tD')
    p.1.sum + p.2.sum = (bB :: tB).sum + (hD :: a :: tD').sum ∧
    symbolFromConjRows .B p.1 + symbolFromConjRows .D p.2 =
      symbolFromConjRows .B (bB :: tB) + symbolFromConjRows .D (hD :: a :: tD') := by
  dsimp only [preSwapBEaRows]
  refine ⟨by simp only [List.sum_cons]; omega, ?_⟩
  change symbolFromConjRows .B ((bB :: tB).set 0 (a + 1)) +
      symbolFromConjRows .D ((hD :: a :: tD').set 1 (bB - 1)) = _
  apply symbolFromConjRows_swap_two (by simp) (by simp)
  have hA : rowContribution .B 0 (a + 1) = rowContribution .D 1 a :=
    ((prop_pair_row a rfl).trans (rowContribution_C_zero_eq_BD_zero_succ a).1).symm
  have hB' : rowContribution .D 1 (bB - 1) = rowContribution .B 0 bB := by
    have h1 := (rowContribution_C_zero_eq_BD_zero_succ (bB - 1)).1
    rw [show bB - 1 + 1 = bB by omega] at h1
    exact (prop_pair_row (bB - 1) rfl).trans h1
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, hA, hB', ClassicalSymbol.add_comm]

/-- Under `hD = bB + 1` (`0 < bB`), `preSwapBEaRows` yields leading difference
`hD - (bB - 1) = 2` (part `1` with multiplicity `2`) in the $D$-factor, violating `IsRigidRowsD`. -/
theorem preSwapBEaRows_not_rigid {bB hD a : ℕ} {tB tD' : List ℕ}
    (heq : hD = bB + 1) (hbB : 0 < bB) :
    ¬ IsRigidRowsD (preSwapBEaRows (bB :: tB) (hD :: a :: tD')).2 := by
  intro hrig
  have hd0 := hrig.2.2.2.2 0
  simp only [preSwapBEaRows, Nat.mul_zero, List.getD_cons_zero, List.getD_cons_succ] at hd0
  omega

/-- Symmetric row-level pre-swap `(b)` before $BE$ on `(bB :: tB, hD :: a :: c :: tD'')`: swaps
row `c` (index `2` of `D2`, `top` position) directly with the leading row `bB` (index `0` of
`B1`, `top` position), producing `(c :: tB, hD :: a :: bB :: tD'')`. -/
@[expose] def preSwapBEbRows (rB rD : List ℕ) : List ℕ × List ℕ :=
  match rB, rD with
  | bB :: tB, hD :: a :: c :: tD'' => (c :: tB, hD :: a :: bB :: tD'')
  | _, _ => (rB, rD)

/-- `preSwapBEbRows` preserves total box count and the combined $B_n$ symbol. -/
theorem preSwapBEbRows_preserves_sum_and_symbol (bB hD a c : ℕ) (tB tD'' : List ℕ) :
    let p := preSwapBEbRows (bB :: tB) (hD :: a :: c :: tD'')
    p.1.sum + p.2.sum = (bB :: tB).sum + (hD :: a :: c :: tD'').sum ∧
    symbolFromConjRows .B p.1 + symbolFromConjRows .D p.2 =
      symbolFromConjRows .B (bB :: tB) + symbolFromConjRows .D (hD :: a :: c :: tD'') := by
  dsimp only [preSwapBEbRows]
  refine ⟨by simp only [List.sum_cons]; omega, ?_⟩
  change symbolFromConjRows .B ((bB :: tB).set 0 c) +
      symbolFromConjRows .D ((hD :: a :: c :: tD'').set 2 bB) = _
  apply symbolFromConjRows_swap_two (by simp) (by simp)
  have hA : rowContribution .B 0 c = rowContribution .D 2 c := prop_pair_row c rfl
  have hB' : rowContribution .D 2 bB = rowContribution .B 0 bB := prop_pair_row bB rfl
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, hA, hB', ClassicalSymbol.add_comm]

/-- Under `hD = bB + 1` on a rigid $D$-factor `hD :: a :: c :: tD''`, strict decrease gives
`a < hD = bB + 1`, so `a ≤ bB` and `hD :: a :: bB :: tD''` violates `IsRigidRowsD`. -/
theorem preSwapBEbRows_not_rigid {bB hD a c : ℕ} {tB tD'' : List ℕ}
    (hD_rig : IsRigidRowsD (hD :: a :: c :: tD'')) (heq : hD = bB + 1) :
    ¬ IsRigidRowsD (preSwapBEbRows (bB :: tB) (hD :: a :: c :: tD'')).2 := by
  intro hrig
  have h1 : hD > a := (List.isChain_cons_cons.mp hD_rig.2.1).1
  have h2 : a > bB := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hrig.2.1).2).1
  omega

/-! ### 5. Exact mutual-inverse bijection on non-exceptional operators -/

/-- Row-level exact round-trip: `algBtoCRows (algCtoBRows r₁ r₂) = (r₁, r₂)` whenever `(r₁, r₂)`
is rigid $C$-type with `r₁.headD 0 ≤ r₂.headD 0` and `r₂.headD 0 ≠ r₁.headD 0 + 1`. -/
theorem algBtoCRows_algCtoBRows {r₁ r₂ : List ℕ}
    (h1 : IsRigidRowsC r₁) (h2 : IsRigidRowsC r₂)
    (hle : r₁.headD 0 ≤ r₂.headD 0) (hne : r₂.headD 0 ≠ r₁.headD 0 + 1) :
    let p := algCtoBRows r₁ r₂
    algBtoCRows p.1 p.2 = (r₁, r₂) := by
  cases r₂ with
  | nil =>
    have hr1 : r₁ = [] := by
      cases r₁ with
      | nil => rfl
      | cons a t => have := h1.1 a (by simp); simp at hle; omega
    subst hr1; rfl
  | cons h₂ t₂ =>
    have hh2_pos : 0 < h₂ := h2.1 h₂ (by simp)
    dsimp only [algCtoBRows]
    rcases Nat.mod_two_eq_zero_or_one h₂ with hev | hodd
    · simp only [hev, beq_self_eq_true, ↓reduceIte]
      cases t₂ with
      | nil =>
        have hne0 : h₂ ≠ 0 := by omega
        dsimp only [algBtoCRows]
        simp [hne0]
      | cons t2h t2t =>
        have hgt : h₂ + 1 > t2h := by
          have := (List.isChain_cons_cons.mp h2.2.1).1; omega
        dsimp only [algBtoCRows]
        simp [hgt]
    · have hne0 : (h₂ % 2 == 0) = false := by simp [hodd]
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      have ht2_ne : t₂ ≠ [] := by
        intro hnil; subst hnil
        have := h2.2.2.1 0; simp [List.getD] at this; omega
      cases t₂ with
      | nil => exact absurd rfl ht2_ne
      | cons t2h t2t =>
        have hlt : ¬ (t2h > h₂ + 1) := by
          have := (List.isChain_cons_cons.mp h2.2.1).1; omega
        dsimp only [algBtoCRows]
        simp [hlt]

/-- Row-level exact round-trip: `algCtoBRows (algBtoCRows rB rD) = (rB, rD)` whenever `(rB, rD)`
is rigid $(B, D)$-type with `(rB, rD) ≠ ([1], [])` and `|rB.headD 0 - rD.headD 0| ≠ 1`.
(Also holds on `([1], [])` directly!) -/
theorem algCtoBRows_algBtoCRows {rB rD : List ℕ}
    (hB : IsRigidRowsB rB) (hD : IsRigidRowsD rD)
    (hne : (rB = [1] ∧ rD = []) ∨
      (rB.headD 0 ≠ rD.headD 0 + 1 ∧ rD.headD 0 ≠ rB.headD 0 + 1)) :
    let p := algBtoCRows rB rD
    algCtoBRows p.1 p.2 = (rB, rD) := by
  cases rB with
  | nil => exact absurd (by simpa [List.getD] using hB.2.2.1 : Odd 0) (by decide)
  | cons hB0 tB =>
    have hB0_odd : Odd hB0 := by simpa [List.getD] using hB.2.2.1
    cases rD with
    | nil =>
      dsimp only [algBtoCRows]
      by_cases h1 : hB0 = 1
      · subst h1
        have htB_nil : tB = [] := by
          cases tB with
          | nil => rfl
          | cons y ys =>
            have := (List.isChain_cons_cons.mp hB.2.1).1
            have := hB.1 y (by simp); omega
        subst htB_nil; rfl
      · simp only [h1, ↓reduceIte, algCtoBRows]
        have hev : (hB0 - 1) % 2 = 0 := by obtain ⟨k, rfl⟩ := hB0_odd; omega
        simp only [hev, beq_self_eq_true, ↓reduceIte]
        have : hB0 - 1 + 1 = hB0 := by obtain ⟨k, rfl⟩ := hB0_odd; omega
        simp [this]
    | cons hD0 tD =>
      have hD0_ev : Even hD0 := by simpa [List.getD] using hD.2.2.1
      have hD0_pos : 0 < hD0 := hD.1 hD0 (by simp)
      dsimp only [algBtoCRows]
      by_cases hgt : hB0 > hD0
      · simp only [hgt, ↓reduceIte, algCtoBRows]
        have hev : (hB0 - 1) % 2 = 0 := by obtain ⟨k, rfl⟩ := hB0_odd; omega
        simp only [hev, beq_self_eq_true, ↓reduceIte]
        have : hB0 - 1 + 1 = hB0 := by obtain ⟨k, rfl⟩ := hB0_odd; omega
        simp [this]
      · simp only [hgt, ↓reduceIte, algCtoBRows]
        have hodd : (hD0 - 1) % 2 = 1 := by obtain ⟨k, rfl⟩ := hD0_ev; omega
        have hne0 : ((hD0 - 1) % 2 == 0) = false := by simp [hodd]
        simp only [hne0, Bool.false_eq_true, ↓reduceIte]
        have : hD0 - 1 + 1 = hD0 := by omega
        simp [this]

/-- Non-exceptional ordered $C_n$ rigid surface operators: those satisfying
`partLength op.fst ≤ partLength op.snd` and `partLength op.snd ≠ partLength op.fst + 1`
(the exact domain on which `EE`, `OO`, `CE`, `CO` preserve rigidity). -/
@[expose] def IsNonExceptionalOrderedC {n : ℕ} (op : RigidSurfaceOpC n) : Prop :=
  partLength op.fst ≤ partLength op.snd ∧ partLength op.snd ≠ partLength op.fst + 1

/-- Non-exceptional $B_n$ rigid surface operators: those satisfying either `n = 0` or
`|partLength op.fst - partLength op.snd| ≠ 1` (the exact domain on which `BO`, `BE` preserve
rigidity). -/
@[expose] def IsNonExceptionalB {n : ℕ} (op : RigidSurfaceOpB n) : Prop :=
  (conjRows op.fst = [1] ∧ conjRows op.snd = []) ∨
    (partLength op.fst ≠ partLength op.snd + 1 ∧ partLength op.snd ≠ partLength op.fst + 1)

/-- Partition-level map **`algCtoB`** implementing $EE$, $OO$, $CE$, $CO$ on non-exceptional
ordered $C_n$ rigid surface operators. -/
@[expose] def algCtoB {n : ℕ} (op : RigidSurfaceOpC n) (h : IsNonExceptionalOrderedC op) :
    RigidSurfaceOpB n :=
  have h1 := isRigidRowsC_of_partition op.fst_rigid
  have h2 := isRigidRowsC_of_partition op.snd_rigid
  have hnil : conjRows op.snd = [] → conjRows op.fst = [] := fun hr2 ↦ by
    cases hr1 : conjRows op.fst with
    | nil => rfl
    | cons a t =>
      have ha : 0 < a := h1.1 a (by rw [hr1]; simp)
      have hle := h.1
      simp only [partLength, hr1, hr2, List.headD_cons, List.headD_nil] at hle
      omega
  have hrig := (algCtoBRows_rigid_iff h1 h2 h.1).mpr h.2
  have hss := algCtoBRows_preserves_sum_and_symbol (conjRows op.fst) (conjRows op.snd) hnil
  have hss1 : (algCtoBRows (conjRows op.fst) (conjRows op.snd)).1.sum +
      (algCtoBRows (conjRows op.fst) (conjRows op.snd)).2.sum =
      (conjRows op.fst).sum + (conjRows op.snd).sum + 1 := hss.1
  have hodd1 : Odd (algCtoBRows (conjRows op.fst) (conjRows op.snd)).1.sum :=
    odd_sum_of_isRigidRowsB hrig.1
  have hev2 : Even (algCtoBRows (conjRows op.fst) (conjRows op.snd)).2.sum :=
    even_sum_of_isRigidRowsD hrig.2
  have hsum_orig : (conjRows op.fst).sum + (conjRows op.snd).sum = 2 * n := by
    have hs1 := conjRows_sum op.fst
    have hs2 := conjRows_sum op.snd
    have hk := op.hk
    omega
  let k' := (algCtoBRows (conjRows op.fst) (conjRows op.snd)).1.sum / 2
  have hk1 : (algCtoBRows (conjRows op.fst) (conjRows op.snd)).1.sum = 2 * k' + 1 := by
    obtain ⟨m, hm⟩ := hodd1; omega
  have hk2 : (algCtoBRows (conjRows op.fst) (conjRows op.snd)).2.sum = 2 * (n - k') := by
    obtain ⟨m1, hm1⟩ := hodd1; obtain ⟨m2, hm2⟩ := hev2; omega
  { k := k'
    hk := by obtain ⟨m1, hm1⟩ := hodd1; obtain ⟨m2, hm2⟩ := hev2; omega
    fst := ofConjRows (algCtoBRows (conjRows op.fst) (conjRows op.snd)).1 hk1
    snd := ofConjRows (algCtoBRows (conjRows op.fst) (conjRows op.snd)).2 hk2
    fst_rigid := isRigidTypeB_ofConjRows _ hrig.1.1 hk1 hrig.1.2.1 hrig.1.2.2.1
      hrig.1.2.2.2.1 hrig.1.2.2.2.2
    snd_rigid := isRigidTypeD_ofConjRows _ hrig.2.1 hk2 hrig.2.2.1 hrig.2.2.2.1
      hrig.2.2.2.2.1 hrig.2.2.2.2.2 }

theorem algCtoB_conjRows {n : ℕ} (op : RigidSurfaceOpC n) (h : IsNonExceptionalOrderedC op) :
    conjRows (algCtoB op h).fst = (algCtoBRows (conjRows op.fst) (conjRows op.snd)).1 ∧
    conjRows (algCtoB op h).snd = (algCtoBRows (conjRows op.fst) (conjRows op.snd)).2 := by
  have h1 := isRigidRowsC_of_partition op.fst_rigid
  have h2 := isRigidRowsC_of_partition op.snd_rigid
  have hrig := (algCtoBRows_rigid_iff h1 h2 h.1).mpr h.2
  exact ⟨conjRows_ofConjRows_of_pos _ hrig.1.1 (sortedGE_of_isChain_gt hrig.1.2.1) _,
    conjRows_ofConjRows_of_pos _ hrig.2.1 (sortedGE_of_isChain_gt hrig.2.2.1) _⟩

theorem algCtoB_symbol_equiv {n : ℕ} (op : RigidSurfaceOpC n) (h : IsNonExceptionalOrderedC op) :
    (algCtoB op h).symbol.Equiv op.symbol := by
  have h1 := isRigidRowsC_of_partition op.fst_rigid
  have hnil : conjRows op.snd = [] → conjRows op.fst = [] := fun hr2 ↦ by
    cases hr1 : conjRows op.fst with
    | nil => rfl
    | cons a t =>
      have ha : 0 < a := h1.1 a (by rw [hr1]; simp)
      have hle := h.1
      simp only [partLength, hr1, hr2, List.headD_cons, List.headD_nil] at hle
      omega
  have hss := algCtoBRows_preserves_sum_and_symbol (conjRows op.fst) (conjRows op.snd) hnil
  have hcr := algCtoB_conjRows op h
  have hsym := (algCtoB op h).symbol_equiv_conjRows
  rw [hcr.1, hcr.2, hss.2] at hsym
  exact hsym.trans op.symbol_equiv_conjRows.symm

theorem algCtoB_isNonExceptional {n : ℕ} (op : RigidSurfaceOpC n)
    (h : IsNonExceptionalOrderedC op) :
    IsNonExceptionalB (algCtoB op h) := by
  have hcr := algCtoB_conjRows op h
  have h2 := isRigidRowsC_of_partition op.snd_rigid
  cases hr2 : conjRows op.snd with
  | nil =>
    left
    rw [hcr.1, hcr.2, hr2]; exact ⟨rfl, rfl⟩
  | cons h₂ t₂ =>
    right
    rw [partLength, partLength, hcr.1, hcr.2, hr2]
    dsimp only [algCtoBRows]
    have ht2_lt : t₂.headD 0 < h₂ := by
      cases t₂ with
      | nil => exact h2.1 h₂ (by rw [hr2]; simp)
      | cons a u =>
        have hch : List.IsChain (· > ·) (h₂ :: a :: u) := hr2 ▸ h2.2.1
        exact (List.isChain_cons_cons.mp hch).1
    have hle1 : (conjRows op.fst).headD 0 ≤ h₂ := by simpa [partLength, hr2] using h.1
    rcases Nat.mod_two_eq_zero_or_one h₂ with hev | hodd
    · simp only [hev, beq_self_eq_true, ↓reduceIte, List.headD_cons]
      exact ⟨by omega, by omega⟩
    · have hne0 : (h₂ % 2 == 0) = false := by simp [hodd]
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, List.headD_cons]
      exact ⟨by omega, by omega⟩

/-- Partition-level map **`algBtoC`** implementing $BO$ and $BE$ on non-exceptional $B_n$ rigid
surface operators. -/
@[expose] def algBtoC {n : ℕ} (op : RigidSurfaceOpB n) (h : IsNonExceptionalB op) :
    RigidSurfaceOpC n :=
  have hB := isRigidRowsB_of_partition op.fst_rigid
  have hD := isRigidRowsD_of_partition op.snd_rigid
  have hBne : conjRows op.fst ≠ [] := fun hnil ↦ by
    have := conjRows_eq_nil_iff.mp hnil
    omega
  have hrig : IsRigidRowsC (algBtoCRows (conjRows op.fst) (conjRows op.snd)).1 ∧
      IsRigidRowsC (algBtoCRows (conjRows op.fst) (conjRows op.snd)).2 := by
    rcases h with ⟨h1, h2⟩ | hne
    · rw [h1, h2]
      exact ⟨⟨by simp [algBtoCRows], by simp [algBtoCRows],
        fun j ↦ by simp [algBtoCRows, List.getD], fun j ↦ by simp [algBtoCRows, List.getD]⟩,
        ⟨by simp [algBtoCRows], by simp [algBtoCRows],
        fun j ↦ by simp [algBtoCRows, List.getD], fun j ↦ by simp [algBtoCRows, List.getD]⟩⟩
    · exact (algBtoCRows_rigid_iff hB hD (fun ⟨h1, h2⟩ ↦ by
        have := hne.1; simp [partLength, h1, h2] at this)).mpr hne
  have hss := algBtoCRows_preserves_sum_and_symbol hBne hB.1 hB.2.1 hD.1
  have hss1 : (algBtoCRows (conjRows op.fst) (conjRows op.snd)).1.sum +
      (algBtoCRows (conjRows op.fst) (conjRows op.snd)).2.sum + 1 =
      (conjRows op.fst).sum + (conjRows op.snd).sum := hss.1
  have hev1 : Even (algBtoCRows (conjRows op.fst) (conjRows op.snd)).1.sum :=
    even_sum_of_isRigidRowsC hrig.1
  have hev2 : Even (algBtoCRows (conjRows op.fst) (conjRows op.snd)).2.sum :=
    even_sum_of_isRigidRowsC hrig.2
  have hsum_orig : (conjRows op.fst).sum + (conjRows op.snd).sum = 2 * n + 1 := by
    have hs1 := conjRows_sum op.fst
    have hs2 := conjRows_sum op.snd
    have hk := op.hk
    omega
  let k' := (algBtoCRows (conjRows op.fst) (conjRows op.snd)).1.sum / 2
  have hk1 : (algBtoCRows (conjRows op.fst) (conjRows op.snd)).1.sum = 2 * k' := by
    obtain ⟨m, hm⟩ := hev1; omega
  have hk2 : (algBtoCRows (conjRows op.fst) (conjRows op.snd)).2.sum = 2 * (n - k') := by
    obtain ⟨m1, hm1⟩ := hev1; obtain ⟨m2, hm2⟩ := hev2; omega
  { k := k'
    hk := by obtain ⟨m1, hm1⟩ := hev1; obtain ⟨m2, hm2⟩ := hev2; omega
    fst := ofConjRows (algBtoCRows (conjRows op.fst) (conjRows op.snd)).1 hk1
    snd := ofConjRows (algBtoCRows (conjRows op.fst) (conjRows op.snd)).2 hk2
    fst_rigid := isRigidTypeC_ofConjRows _ hrig.1.1 hk1 hrig.1.2.1 hrig.1.2.2.1 hrig.1.2.2.2
    snd_rigid := isRigidTypeC_ofConjRows _ hrig.2.1 hk2 hrig.2.2.1 hrig.2.2.2.1 hrig.2.2.2.2 }

theorem algBtoC_conjRows {n : ℕ} (op : RigidSurfaceOpB n) (h : IsNonExceptionalB op) :
    conjRows (algBtoC op h).fst = (algBtoCRows (conjRows op.fst) (conjRows op.snd)).1 ∧
    conjRows (algBtoC op h).snd = (algBtoCRows (conjRows op.fst) (conjRows op.snd)).2 := by
  have hB := isRigidRowsB_of_partition op.fst_rigid
  have hD := isRigidRowsD_of_partition op.snd_rigid
  have hrig : IsRigidRowsC (algBtoCRows (conjRows op.fst) (conjRows op.snd)).1 ∧
      IsRigidRowsC (algBtoCRows (conjRows op.fst) (conjRows op.snd)).2 := by
    rcases h with ⟨h1, h2⟩ | hne
    · rw [h1, h2]
      exact ⟨⟨by simp [algBtoCRows], by simp [algBtoCRows],
        fun j ↦ by simp [algBtoCRows, List.getD], fun j ↦ by simp [algBtoCRows, List.getD]⟩,
        ⟨by simp [algBtoCRows], by simp [algBtoCRows],
        fun j ↦ by simp [algBtoCRows, List.getD], fun j ↦ by simp [algBtoCRows, List.getD]⟩⟩
    · exact (algBtoCRows_rigid_iff hB hD (fun ⟨h1, h2⟩ ↦ by
        have := hne.1; simp [partLength, h1, h2] at this)).mpr hne
  exact ⟨conjRows_ofConjRows_of_pos _ hrig.1.1 (sortedGE_of_isChain_gt hrig.1.2.1) _,
    conjRows_ofConjRows_of_pos _ hrig.2.1 (sortedGE_of_isChain_gt hrig.2.2.1) _⟩

theorem algBtoC_symbol_equiv {n : ℕ} (op : RigidSurfaceOpB n) (h : IsNonExceptionalB op) :
    (algBtoC op h).symbol.Equiv op.symbol := by
  have hB := isRigidRowsB_of_partition op.fst_rigid
  have hD := isRigidRowsD_of_partition op.snd_rigid
  have hBne : conjRows op.fst ≠ [] := fun hnil ↦ by
    have := conjRows_eq_nil_iff.mp hnil
    omega
  have hss := algBtoCRows_preserves_sum_and_symbol hBne hB.1 hB.2.1 hD.1
  have hcr := algBtoC_conjRows op h
  have hsym := (algBtoC op h).symbol_equiv_conjRows
  rw [hcr.1, hcr.2, hss.2] at hsym
  exact hsym.trans op.symbol_equiv_conjRows.symm

theorem algBtoC_isNonExceptional {n : ℕ} (op : RigidSurfaceOpB n) (h : IsNonExceptionalB op) :
    IsNonExceptionalOrderedC (algBtoC op h) := by
  have hcr := algBtoC_conjRows op h
  have hB := isRigidRowsB_of_partition op.fst_rigid
  have hD := isRigidRowsD_of_partition op.snd_rigid
  have hBne : conjRows op.fst ≠ [] := fun hnil ↦ by
    have := conjRows_eq_nil_iff.mp hnil; omega
  rw [IsNonExceptionalOrderedC, partLength, partLength, hcr.1, hcr.2]
  cases hrB : conjRows op.fst with
  | nil => exact absurd hrB hBne
  | cons hB0 tB =>
    have htB_lt : tB.headD 0 < hB0 := by
      cases tB with
      | nil => exact hB.1 hB0 (by rw [hrB]; simp)
      | cons a u =>
        have hch : List.IsChain (· > ·) (hB0 :: a :: u) := hrB ▸ hB.2.1
        exact (List.isChain_cons_cons.mp hch).1
    have hdiffB0 : hB0 - tB.headD 0 ≠ 2 := by
      have := hB.2.2.2.2 0
      rw [hrB] at this
      cases tB <;> simpa [List.getD] using this
    cases hrD : conjRows op.snd with
    | nil =>
      dsimp only [algBtoCRows]
      by_cases h1 : hB0 = 1
      · simp [h1]
      · simp only [h1, ↓reduceIte, List.headD_cons]
        exact ⟨by omega, by omega⟩
    | cons hD0 tD =>
      have htD_lt : tD.headD 0 < hD0 := by
        cases tD with
        | nil => exact hD.1 hD0 (by rw [hrD]; simp)
        | cons a u =>
          have hch : List.IsChain (· > ·) (hD0 :: a :: u) := hrD ▸ hD.2.1
          exact (List.isChain_cons_cons.mp hch).1
      have hdiffD0 : hD0 - tD.headD 0 ≠ 2 := by
        have := hD.2.2.2.2 0
        rw [hrD] at this
        cases tD <;> simpa [List.getD] using this
      dsimp only [algBtoCRows]
      by_cases hgt : hB0 > hD0
      · simp only [hgt, ↓reduceIte, List.headD_cons]
        exact ⟨by omega, by omega⟩
      · simp only [hgt, ↓reduceIte, List.headD_cons]
        exact ⟨by omega, by omega⟩

/-- Equality of `RigidSurfaceOpC n` from equal conjugate-row lists. -/
theorem rigidSurfaceOpC_ext_of_conjRows {n : ℕ} {op₁ op₂ : RigidSurfaceOpC n}
    (h1 : conjRows op₁.fst = conjRows op₂.fst)
    (h2 : conjRows op₁.snd = conjRows op₂.snd) : op₁ = op₂ := by
  have hk : op₁.k = op₂.k := by
    have s1 := conjRows_sum op₁.fst
    have s2 := conjRows_sum op₂.fst
    rw [h1] at s1; omega
  cases op₁ with
  | mk k₁ hk₁ f₁ s₁ rf₁ rs₁ =>
    cases op₂ with
    | mk k₂ hk₂ f₂ s₂ rf₂ rs₂ =>
      dsimp only at hk h1 h2
      subst hk
      have hf : f₁ = f₂ := eq_of_conjRows_eq h1
      have hs : s₁ = s₂ := eq_of_conjRows_eq h2
      subst hf; subst hs; rfl

/-- Equality of `RigidSurfaceOpB n` from equal conjugate-row lists. -/
theorem rigidSurfaceOpB_ext_of_conjRows {n : ℕ} {op₁ op₂ : RigidSurfaceOpB n}
    (h1 : conjRows op₁.fst = conjRows op₂.fst)
    (h2 : conjRows op₁.snd = conjRows op₂.snd) : op₁ = op₂ := by
  have hk : op₁.k = op₂.k := by
    have s1 := conjRows_sum op₁.fst
    have s2 := conjRows_sum op₂.fst
    rw [h1] at s1; omega
  cases op₁ with
  | mk k₁ hk₁ f₁ s₁ rf₁ rs₁ =>
    cases op₂ with
    | mk k₂ hk₂ f₂ s₂ rf₂ rs₂ =>
      dsimp only at hk h1 h2
      subst hk
      have hf : f₁ = f₂ := eq_of_conjRows_eq h1
      have hs : s₁ = s₂ := eq_of_conjRows_eq h2
      subst hf; subst hs; rfl

/-- Functorial 1-to-1 correspondence between non-exceptional rigid surface operators:
1. `algCtoB` and `algBtoC` are exact mutual-inverse symbol-preserving bijections between the
   non-exceptional subtypes `NonExC n := {op : RigidSurfaceOpC n // IsNonExceptionalOrderedC op}`
   and `NonExB n := {op : RigidSurfaceOpB n // IsNonExceptionalB op}`.
2. Consequently, conjugation by `(algCtoB, algBtoC)` gives an explicit 1-to-1 bijection between
   same-theory symbol-preserving endomorphisms on `NonExC n` and same-theory symbol-preserving
   endomorphisms on `NonExB n`. -/
theorem prop_oto (n : ℕ) :
    let NonExC := {op : RigidSurfaceOpC n // IsNonExceptionalOrderedC op}
    let NonExB := {op : RigidSurfaceOpB n // IsNonExceptionalB op}
    let F : NonExC → NonExB := fun x ↦ ⟨algCtoB x.1 x.2, algCtoB_isNonExceptional x.1 x.2⟩
    let G : NonExB → NonExC := fun y ↦ ⟨algBtoC y.1 y.2, algBtoC_isNonExceptional y.1 y.2⟩
    (∀ x : NonExC, G (F x) = x) ∧
    (∀ y : NonExB, F (G y) = y) ∧
    (∀ x : NonExC, (F x).1.symbol.Equiv x.1.symbol) ∧
    (∀ g : NonExC → NonExC,
      (∀ x, (g x).1.symbol.Equiv x.1.symbol) ↔
        (∀ y, (F (g (G y))).1.symbol.Equiv y.1.symbol)) := by
  dsimp only
  have hGF : ∀ x : {op : RigidSurfaceOpC n // IsNonExceptionalOrderedC op},
      (⟨algBtoC (algCtoB x.1 x.2) (algCtoB_isNonExceptional x.1 x.2),
        algBtoC_isNonExceptional _ _⟩ : {op : RigidSurfaceOpC n // IsNonExceptionalOrderedC op}) =
      x := by
    intro ⟨op, hop⟩
    apply Subtype.ext
    apply rigidSurfaceOpC_ext_of_conjRows
    · rw [(algBtoC_conjRows _ _).1, (algCtoB_conjRows _ _).1, (algCtoB_conjRows _ _).2]
      exact congrArg Prod.fst (algBtoCRows_algCtoBRows (isRigidRowsC_of_partition op.fst_rigid)
        (isRigidRowsC_of_partition op.snd_rigid) hop.1 hop.2)
    · rw [(algBtoC_conjRows _ _).2, (algCtoB_conjRows _ _).1, (algCtoB_conjRows _ _).2]
      exact congrArg Prod.snd (algBtoCRows_algCtoBRows (isRigidRowsC_of_partition op.fst_rigid)
        (isRigidRowsC_of_partition op.snd_rigid) hop.1 hop.2)
  have hFG : ∀ y : {op : RigidSurfaceOpB n // IsNonExceptionalB op},
      (⟨algCtoB (algBtoC y.1 y.2) (algBtoC_isNonExceptional y.1 y.2),
        algCtoB_isNonExceptional _ _⟩ : {op : RigidSurfaceOpB n // IsNonExceptionalB op}) =
      y := by
    intro ⟨op, hop⟩
    apply Subtype.ext
    apply rigidSurfaceOpB_ext_of_conjRows
    · rw [(algCtoB_conjRows _ _).1, (algBtoC_conjRows _ _).1, (algBtoC_conjRows _ _).2]
      exact congrArg Prod.fst (algCtoBRows_algBtoCRows (isRigidRowsB_of_partition op.fst_rigid)
        (isRigidRowsD_of_partition op.snd_rigid) hop)
    · rw [(algCtoB_conjRows _ _).2, (algBtoC_conjRows _ _).1, (algBtoC_conjRows _ _).2]
      exact congrArg Prod.snd (algCtoBRows_algBtoCRows (isRigidRowsB_of_partition op.fst_rigid)
        (isRigidRowsD_of_partition op.snd_rigid) hop)
  refine ⟨hGF, hFG, fun x ↦ algCtoB_symbol_equiv x.1 x.2, fun g ↦ ⟨fun hg y ↦ ?_, fun hg' x ↦ ?_⟩⟩
  · exact (algCtoB_symbol_equiv _ _).trans
      ((hg ⟨algBtoC y.1 y.2, algBtoC_isNonExceptional y.1 y.2⟩).trans
        (algBtoC_symbol_equiv y.1 y.2))
  · have h1 := hg' ⟨algCtoB x.1 x.2, algCtoB_isNonExceptional x.1 x.2⟩
    have hgx : ⟨algBtoC (algCtoB x.1 x.2) (algCtoB_isNonExceptional x.1 x.2),
        algBtoC_isNonExceptional _ _⟩ = x := hGF x
    rw [hgx] at h1
    exact (algCtoB_symbol_equiv (g x).1 (g x).2).symm.trans
      (h1.trans (algCtoB_symbol_equiv x.1 x.2))

end Papers.arxiv_1711_03463
