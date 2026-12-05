/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import «Papers».arxiv_1711_03463.RowContributions

/-!
# The $X_S$ and $Y_S$ Bijections and Conjugate-Row Splitting

This module formalizes Section 3.2 (Lemmas 3.2–3.3 and Eqs. (3.21)–(3.23)) of Chuanzhong Li and
Bao Shou, *Rigid Surface Operator and Symbol Invariant of Partitions* (`arXiv:1711.03463v3`):

- Predicates `AllOddConjRows` and `AllEvenConjRows` on partitions, and the conjugate-row splitting
  operations `oddConjRows` / `evenConjRows` taking any rigid $B_n$ or $C_n$ partition into rigid
  all-odd and all-even factors while preserving total size and symbol.
- The bijection **`X_S`** (`mapXSRows` / `mapXS`) between all-odd rigid $B_k$ partitions and
  all-even rigid $C_k$ partitions (Eq. (3.21), Fig. 11), with exact inverse `mapXSInv`, and
  **Lemma 3.2** (symbol preservation).
- The bijection **`Y_S`** (`mapYSRows` / `mapYS`) between all-odd rigid $C_k$ partitions and
  all-even rigid $D_k$ partitions (Eq. (3.22), Fig. 12), with exact inverse `mapYSInv`, and
  **Lemma 3.3** (symbol preservation).
- The structural identity **`X_S(m → m - 1) = Y_S`** (Eq. (3.23)): dropping the leading conjugate
  row identifies $X_S$ with $Y_S$.

## Main declarations

- `Papers.arxiv_1711_03463.AllOddConjRows`, `Papers.arxiv_1711_03463.AllEvenConjRows`
- `Papers.arxiv_1711_03463.mapXSRows`, `Papers.arxiv_1711_03463.mapXSInvRows`,
  `Papers.arxiv_1711_03463.mapYSRows`, `Papers.arxiv_1711_03463.mapYSInvRows`
- `Papers.arxiv_1711_03463.mapXS`, `Papers.arxiv_1711_03463.mapXSInv`,
  `Papers.arxiv_1711_03463.mapYS`, `Papers.arxiv_1711_03463.mapYSInv`
- `Papers.arxiv_1711_03463.lemma_sxs`, `Papers.arxiv_1711_03463.lemma_sys`,
  `Papers.arxiv_1711_03463.eq_xyxy`
- `Papers.arxiv_1711_03463.oddConjRows`, `Papers.arxiv_1711_03463.evenConjRows`,
  `Papers.arxiv_1711_03463.split_rigidC_rows`, `Papers.arxiv_1711_03463.split_rigidB_rows`

## Source correspondence

- `arXiv:1711.03463v3` (`Rigid_surface_operators_and_Symbol_Invariant_of_Partitions.tex`):
  - Section 3.2 (Eqs. (3.21)–(3.23), Figs. 11–12, Lemmas 3.2–3.3, L775–845) ↔ `mapXS`, `mapYS`,
    `lemma_sxs`, `lemma_sys`, `eq_xyxy`
-/

public section

open Nat.Partition

namespace Papers.arxiv_1711_03463

/-! ### 1. Partition equality from conjugate rows & parity predicates -/

/-- Two partitions of the same integer `N` with equal conjugate-row lists are equal. -/
theorem eq_of_conjRows_eq {N : ℕ} {μ ν : N.Partition} (h : conjRows μ = conjRows ν) : μ = ν := by
  have hc : μ.conjugate.parts = ν.conjugate.parts := by
    rw [← Multiset.sort_eq μ.conjugate.parts (· ≥ ·),
        ← Multiset.sort_eq ν.conjugate.parts (· ≥ ·)]
    exact congrArg (fun l : List ℕ ↦ (l : Multiset ℕ)) h
  have hconj : μ.conjugate = ν.conjugate := Nat.Partition.ext hc
  have h1 := μ.conjugate_conjugate
  have h2 := ν.conjugate_conjugate
  rw [← h1, hconj, h2]

/-- A partition `μ` has **all-odd conjugate rows** if every entry of `conjRows μ` is odd. -/
@[expose] def AllOddConjRows {N : ℕ} (μ : N.Partition) : Prop :=
  ∀ s ∈ conjRows μ, Odd s

/-- A partition `μ` has **all-even conjugate rows** if every entry of `conjRows μ` is even. -/
@[expose] def AllEvenConjRows {N : ℕ} (μ : N.Partition) : Prop :=
  ∀ s ∈ conjRows μ, Even s

/-! ### 2. Row-level definitions `mapYSRows`, `mapYSInvRows`, `mapXSRows`, `mapXSInvRows` -/

/-- Map $Y_S$ on an even-length strictly decreasing list of positive odd conjugate rows:
`[s₁, s₂, s₃, s₄, …] ↦ [s₁ + 1, s₂ - 1, s₃ + 1, s₄ - 1, …]` with any trailing `0` dropped. -/
@[expose] def mapYSRows : List ℕ → List ℕ
  | [] => []
  | [a] => [a + 1]
  | [a, b] => if b = 1 then [a + 1] else [a + 1, b - 1]
  | a :: b :: c :: rest => (a + 1) :: (b - 1) :: mapYSRows (c :: rest)

@[simp] theorem mapYSRows_nil : mapYSRows [] = [] := rfl
@[simp] theorem mapYSRows_singleton (a : ℕ) : mapYSRows [a] = [a + 1] := rfl
@[simp] theorem mapYSRows_pair (a b : ℕ) :
    mapYSRows [a, b] = if b = 1 then [a + 1] else [a + 1, b - 1] := rfl
@[simp] theorem mapYSRows_cons_cons_cons (a b c : ℕ) (rest : List ℕ) :
    mapYSRows (a :: b :: c :: rest) = (a + 1) :: (b - 1) :: mapYSRows (c :: rest) := rfl

/-- Inverse of $Y_S$ on a strictly decreasing list of positive even conjugate rows of a rigid
$D_k$ partition: `[e₁, e₂, …] ↦ [e₁ - 1, e₂ + 1, …]`, appending `1` when the list has odd length. -/
@[expose] def mapYSInvRows : List ℕ → List ℕ
  | [] => []
  | [e] => [e - 1, 1]
  | e₁ :: e₂ :: rest => (e₁ - 1) :: (e₂ + 1) :: mapYSInvRows rest

@[simp] theorem mapYSInvRows_nil : mapYSInvRows [] = [] := rfl
@[simp] theorem mapYSInvRows_singleton (e : ℕ) : mapYSInvRows [e] = [e - 1, 1] := rfl
@[simp] theorem mapYSInvRows_cons_cons (e₁ e₂ : ℕ) (rest : List ℕ) :
    mapYSInvRows (e₁ :: e₂ :: rest) = (e₁ - 1) :: (e₂ + 1) :: mapYSInvRows rest := rfl

/-- Map $X_S$ on an odd-length strictly decreasing list of positive odd conjugate rows of a rigid
$B_k$ partition: `[1] ↦ []`, `s₁ :: rest ↦ (s₁ - 1) :: mapYSRows rest` when `s₁ > 1`. -/
@[expose] def mapXSRows : List ℕ → List ℕ
  | [] => []
  | [1] => []
  | s₁ :: rest => (s₁ - 1) :: mapYSRows rest

@[simp] theorem mapXSRows_nil : mapXSRows [] = [] := rfl
@[simp] theorem mapXSRows_singleton_one : mapXSRows [1] = [] := rfl

/-- Inverse of $X_S$ on a strictly decreasing list of positive even conjugate rows of a rigid
$C_k$ partition: `[] ↦ [1]`, `e₁ :: rest ↦ (e₁ + 1) :: mapYSInvRows rest`. -/
@[expose] def mapXSInvRows : List ℕ → List ℕ
  | [] => [1]
  | e₁ :: rest => (e₁ + 1) :: mapYSInvRows rest

@[simp] theorem mapXSInvRows_nil : mapXSInvRows [] = [1] := rfl
@[simp] theorem mapXSInvRows_cons (e₁ : ℕ) (rest : List ℕ) :
    mapXSInvRows (e₁ :: rest) = (e₁ + 1) :: mapYSInvRows rest := rfl

/-- On conjugate rows `s₁ :: rest` with `s₁ > 1`, dropping the leading row identifies $X_S$
directly with $Y_S$: `mapXSRows (s₁ :: rest) = (s₁ - 1) :: mapYSRows rest`. -/
theorem eq_xyxy {s₁ : ℕ} (hs₁ : 1 < s₁) (rest : List ℕ) :
    mapXSRows (s₁ :: rest) = (s₁ - 1) :: mapYSRows rest := by
  cases rest with
  | nil =>
    cases s₁ with
    | zero => omega
    | succ m =>
      cases m with
      | zero => omega
      | succ k => rfl
  | cons b t =>
    cases s₁ with
    | zero => omega
    | succ m =>
      cases m with
      | zero => omega
      | succ k => rfl

/-! ### 3. Structural characterizations of rigid all-odd and all-even row lists -/

/-- Strictly decreasing list of positive odd integers of even length with rigid $C_k$ gap
condition `rows[2j+1] - rows[2j+2] ≠ 2`. -/
@[expose] def IsRigidOddRowsC (rows : List ℕ) : Prop :=
  rows.IsChain (· > ·) ∧ (∀ s ∈ rows, Odd s) ∧ Even rows.length ∧
    ∀ j : ℕ, rows.getD (2 * j + 1) 0 - rows.getD (2 * j + 2) 0 ≠ 2

/-- Strictly decreasing list of positive even integers with rigid $D_k$ gap condition
`rows[2j] - rows[2j+1] ≠ 2`. -/
@[expose] def IsRigidEvenRowsD (rows : List ℕ) : Prop :=
  rows.IsChain (· > ·) ∧ (∀ s ∈ rows, 0 < s ∧ Even s) ∧
    ∀ j : ℕ, rows.getD (2 * j) 0 - rows.getD (2 * j + 1) 0 ≠ 2

/-- Strictly decreasing list of positive odd integers of odd length with rigid $B_k$ gap
condition `rows[2j] - rows[2j+1] ≠ 2`. -/
@[expose] def IsRigidOddRowsB (rows : List ℕ) : Prop :=
  rows.IsChain (· > ·) ∧ (∀ s ∈ rows, Odd s) ∧ Odd rows.length ∧
    ∀ j : ℕ, rows.getD (2 * j) 0 - rows.getD (2 * j + 1) 0 ≠ 2

/-- Strictly decreasing list of positive even integers with rigid $C_k$ gap condition
`rows[2j+1] - rows[2j+2] ≠ 2` (length may be even or odd, e.g. `[2]` for $1^2$ in $C_1$). -/
@[expose] def IsRigidEvenRowsC (rows : List ℕ) : Prop :=
  rows.IsChain (· > ·) ∧ (∀ s ∈ rows, 0 < s ∧ Even s) ∧
    ∀ j : ℕ, rows.getD (2 * j + 1) 0 - rows.getD (2 * j + 2) 0 ≠ 2

theorem isRigidOddRowsC_of_partition {k : ℕ} {μ : (2 * k).Partition}
    (hr : μ.IsRigidTypeC) (ho : AllOddConjRows μ) : IsRigidOddRowsC (conjRows μ) := by
  have hrc := (isRigidTypeC_iff_conjRows μ).mp hr
  refine ⟨hrc.1, ho, ?_, fun j ↦ by simpa only [conjRow_def] using hrc.2.2 j⟩
  by_contra hnot
  have hodd : Odd (conjRows μ).length := Nat.not_even_iff_odd.mp hnot
  have hev := even_conjRow_last_of_isRigidTypeC hr hodd
  have hpos : 0 < (conjRows μ).length := by obtain ⟨m, hm⟩ := hodd; omega
  have hmem : conjRow μ ((conjRows μ).length - 1) ∈ conjRows μ := by
    rw [conjRow_def, List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem (by omega)
  exact (Nat.not_even_iff_odd.mpr (ho _ hmem)) hev

theorem isRigidEvenRowsD_of_partition {k : ℕ} {μ : (2 * k).Partition}
    (hr : IsRigidTypeD μ) (he : AllEvenConjRows μ) : IsRigidEvenRowsD (conjRows μ) := by
  have hrd := (isRigidTypeD_iff_conjRows μ).mp hr
  exact ⟨hrd.1, fun s hs ↦ ⟨conjRows_pos μ hs, he s hs⟩,
    fun j ↦ by simpa only [conjRow_def] using hrd.2.2.2 j⟩

theorem isRigidOddRowsB_of_partition {k : ℕ} {ν : (2 * k + 1).Partition}
    (hr : ν.IsRigidTypeB) (ho : AllOddConjRows ν) : IsRigidOddRowsB (conjRows ν) := by
  have hrb := (isRigidTypeB_iff_conjRows ν).mp hr
  refine ⟨hrb.1, ho, ?_, fun j ↦ by simpa only [conjRow_def] using hrb.2.2.2 j⟩
  by_contra hnot
  have hev : Even (conjRows ν).length := Nat.not_odd_iff_even.mp hnot
  have hne : conjRows ν ≠ [] := fun hnil ↦ by
    have := conjRows_eq_nil_iff.mp hnil
    omega
  have hpos : 0 < (conjRows ν).length := List.length_pos_of_ne_nil hne
  have hev_last := even_conjRow_last_of_isRigidTypeB hr hev
  have hmem : conjRow ν ((conjRows ν).length - 1) ∈ conjRows ν := by
    rw [conjRow_def, List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem (by omega)
  exact (Nat.not_even_iff_odd.mpr (ho _ hmem)) hev_last

theorem isRigidEvenRowsC_of_partition {k : ℕ} {μ : (2 * k).Partition}
    (hr : μ.IsRigidTypeC) (he : AllEvenConjRows μ) : IsRigidEvenRowsC (conjRows μ) := by
  have hrc := (isRigidTypeC_iff_conjRows μ).mp hr
  exact ⟨hrc.1, fun s hs ↦ ⟨conjRows_pos μ hs, he s hs⟩,
    fun j ↦ by simpa only [conjRow_def] using hrc.2.2 j⟩

private lemma even_sum_of_even_len_odd_elems {rows : List ℕ}
    (ho : ∀ s ∈ rows, Odd s) (hlen : Even rows.length) : Even rows.sum := by
  induction rows using List.twoStepInduction with
  | nil => exact ⟨0, rfl⟩
  | singleton a => exfalso; obtain ⟨m, hm⟩ := hlen; simp at hm; omega
  | cons_cons a b t ih =>
    have ha : Odd a := ho a (by simp)
    have hb : Odd b := ho b (by simp)
    have htl : Even t.length := by
      obtain ⟨m, hm⟩ := hlen; simp at hm; exact ⟨m - 1, by omega⟩
    have ht : Even t.sum := ih (fun s hs ↦ ho s (by simp [hs])) htl
    obtain ⟨ka, rfl⟩ := ha; obtain ⟨kb, rfl⟩ := hb; obtain ⟨kt, hkt⟩ := ht
    exact ⟨ka + kb + 1 + kt, by simp [hkt]; omega⟩

theorem even_sum_of_isRigidOddRowsC {rows : List ℕ} (h : IsRigidOddRowsC rows) :
    Even rows.sum :=
  even_sum_of_even_len_odd_elems h.2.1 h.2.2.1

theorem even_sum_of_allEven {rows : List ℕ} (he : ∀ s ∈ rows, Even s) :
    Even rows.sum := by
  induction rows with
  | nil => exact ⟨0, rfl⟩
  | cons a t ih =>
    obtain ⟨ka, rfl⟩ := he a (by simp)
    obtain ⟨kt, hkt⟩ := ih (fun s hs ↦ he s (by simp [hs]))
    exact ⟨ka + kt, by simp [hkt]; omega⟩

theorem odd_sum_of_isRigidOddRowsB {rows : List ℕ} (h : IsRigidOddRowsB rows) :
    Odd rows.sum := by
  rcases h with ⟨_, ho, hlen, _⟩
  cases rows with
  | nil => exfalso; obtain ⟨m, hm⟩ := hlen; simp at hm
  | cons a t =>
    obtain ⟨ka, rfl⟩ := ho a (by simp)
    have htl : Even t.length := by
      obtain ⟨m, hm⟩ := hlen; simp at hm; exact ⟨m, by omega⟩
    obtain ⟨kt, hkt⟩ := even_sum_of_even_len_odd_elems (fun s hs ↦ ho s (by simp [hs])) htl
    exact ⟨ka + kt, by simp [hkt]; omega⟩

/-! ### 4. Helper lemmas on `symbolFromConjRowsFrom` index invariance -/

theorem symbolFromConjRowsFrom_add_two (ty : ClassicalType) (i : ℕ) (rows : List ℕ) :
    symbolFromConjRowsFrom ty (i + 2) rows = symbolFromConjRowsFrom ty i rows := by
  induction rows generalizing i with
  | nil => rfl
  | cons a t ih =>
    simp only [symbolFromConjRowsFrom_cons]
    have hrc : rowContribution ty (i + 2) a = rowContribution ty i a := by
      apply prop_pair_row a
      cases ty <;> simp
    rw [hrc, show i + 2 + 1 = i + 1 + 2 by omega, ih (i + 1)]

theorem symbolFromConjRowsFrom_D_eq_B (i : ℕ) (rows : List ℕ) :
    symbolFromConjRowsFrom .D i rows = symbolFromConjRowsFrom .B i rows := by
  induction rows generalizing i with
  | nil => rfl
  | cons a t ih =>
    simp only [symbolFromConjRowsFrom_cons]
    have hrc : rowContribution .D i a = rowContribution .B i a :=
      prop_pair_row a (by simp)
    rw [hrc, ih (i + 1)]

theorem symbolFromConjRowsFrom_D_succ_eq_C (i : ℕ) (rows : List ℕ) :
    symbolFromConjRowsFrom .D (i + 1) rows = symbolFromConjRowsFrom .C i rows := by
  induction rows generalizing i with
  | nil => rfl
  | cons a t ih =>
    simp only [symbolFromConjRowsFrom_cons]
    have hrc : rowContribution .D (i + 1) a = rowContribution .C i a := by
      apply prop_pair_row a
      simp only [pairRowPositionOf_D, pairRowPositionOf_C]
      rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> simp [Nat.add_mod, hi]
    rw [hrc, ih (i + 1)]

/-- Shifting a type-$C$ row index by `+1` equals the unshifted type-$D$ row contribution sum. -/
theorem symbolFromConjRowsFrom_C_succ_eq_D (i : ℕ) (rows : List ℕ) :
    symbolFromConjRowsFrom .C (i + 1) rows = symbolFromConjRowsFrom .D i rows := by
  induction rows generalizing i with
  | nil => rfl
  | cons a t ih =>
    simp only [symbolFromConjRowsFrom_cons]
    have hrc : rowContribution .C (i + 1) a = rowContribution .D i a := by
      apply prop_pair_row a
      simp only [pairRowPositionOf_C, pairRowPositionOf_D]
      rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> simp [Nat.add_mod, hi]
    rw [hrc, ih (i + 1)]

/-! ### 5. Core bijections `mapYSRows` ↔ `mapYSInvRows` and `mapXSRows` ↔ `mapXSInvRows` -/

theorem headD_mapYSRows_eq (c : ℕ) (u : List ℕ) :
    (mapYSRows (c :: u)).headD 0 = c + 1 := by
  cases u with
  | nil => rfl
  | cons d v =>
    cases v with
    | nil => by_cases hd : d = 1 <;> simp [mapYSRows, hd]
    | cons e w => rfl

theorem headD_mapYSInvRows_of_ne_nil {l : List ℕ} (h : l ≠ []) :
    (mapYSInvRows l).headD 0 = l.headD 0 - 1 := by
  cases l with
  | nil => contradiction
  | cons e t => cases t <;> rfl

/-- Full specification of `mapYSRows`: preserves sum, maps `IsRigidOddRowsC` into
`IsRigidEvenRowsD`, satisfies `mapYSInvRows (mapYSRows rows) = rows`, and preserves the symbol. -/
theorem mapYSRows_spec {rows : List ℕ} (h : IsRigidOddRowsC rows) :
    (mapYSRows rows).sum = rows.sum ∧
    IsRigidEvenRowsD (mapYSRows rows) ∧
    mapYSInvRows (mapYSRows rows) = rows ∧
    symbolFromConjRows .D (mapYSRows rows) = symbolFromConjRows .C rows := by
  induction rows using List.twoStepInduction with
  | nil =>
    refine ⟨rfl, ⟨by simp [mapYSRows], by simp [mapYSRows],
      fun j ↦ by simp [mapYSRows, List.getD]⟩, rfl, rfl⟩
  | singleton a =>
    exfalso; obtain ⟨m, hm⟩ := h.2.2.1; simp at hm; omega
  | cons_cons a b t ih =>
    rcases h with ⟨hch, ho, hlen, hdiff⟩
    have hab : a > b := (List.isChain_cons_cons.mp hch).1
    obtain ⟨ka, rfl⟩ := ho a (by simp)
    obtain ⟨kb, rfl⟩ := ho b (by simp)
    have hkab : ka > kb := by omega
    have hpair_top : rowContribution .D 0 (2 * ka + 1 + 1) =
        rowContribution .C 0 (2 * ka + 1) := by
      have hp1 : pairRowPositionOf .C 0 = .bottom := rfl
      have hp2 : pairRowPositionOf .D 0 = .top := rfl
      exact ((prop_row_eo (ty₁ := .C) (ty₂ := .D) (i₁ := 0) (i₂ := 0) ⟨ka, rfl⟩).1 hp1 hp2).symm
    have hpair_bot : rowContribution .D 1 (2 * kb + 1 - 1) =
        rowContribution .C 1 (2 * kb + 1) := by
      have hp1 : pairRowPositionOf .C 1 = .top := rfl
      have hp2 : pairRowPositionOf .D 1 = .bottom := rfl
      exact ((prop_row_eo (ty₁ := .C) (ty₂ := .D) (i₁ := 1) (i₂ := 1) ⟨kb, rfl⟩).2 hp1 hp2).symm
    cases t with
    | nil =>
      by_cases hkb : kb = 0
      · subst hkb
        have h1 : 2 * 0 + 1 = 1 := rfl
        simp only [h1, mapYSRows, ↓reduceIte, mapYSInvRows, List.sum_cons, List.sum_nil]
        refine ⟨by omega, ⟨by simp, ?_, ?_⟩, ?_, ?_⟩
        · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          subst hs; exact ⟨by omega, ⟨ka + 1, by omega⟩⟩
        · intro j
          rcases j with _ | j
          · simp [List.getD]; omega
          · rw [List.getD_eq_default _ _ (by dsimp; omega),
                List.getD_eq_default _ _ (by dsimp; omega)]
            omega
        · simp
        · change symbolFromConjRowsFrom .D 0 [2 * ka + 1 + 1] =
            symbolFromConjRowsFrom .C 0 [2 * ka + 1, 1]
          simp only [symbolFromConjRowsFrom_cons, symbolFromConjRowsFrom_nil,
            ClassicalSymbol.add_zero]
          have h10 : rowContribution .C 1 1 = 0 := by
            rw [rowContribution_eq_pairRowContribution]; rfl
          rw [h10, ClassicalSymbol.add_zero, hpair_top]
      · have hne1 : 2 * kb + 1 ≠ 1 := by omega
        simp only [mapYSRows, hne1, ↓reduceIte, mapYSInvRows, List.sum_cons, List.sum_nil]
        refine ⟨by omega, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
        · simp; omega
        · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl
          · exact ⟨by omega, ⟨ka + 1, by omega⟩⟩
          · exact ⟨by omega, ⟨kb, by omega⟩⟩
        · intro j
          rcases j with _ | j
          · simp [List.getD]; omega
          · rw [List.getD_eq_default _ _ (by dsimp; omega),
                List.getD_eq_default _ _ (by dsimp; omega)]
            omega
        · simp
        · change symbolFromConjRowsFrom .D 0 [2 * ka + 1 + 1, 2 * kb + 1 - 1] =
            symbolFromConjRowsFrom .C 0 [2 * ka + 1, 2 * kb + 1]
          simp only [symbolFromConjRowsFrom_cons, symbolFromConjRowsFrom_nil,
            ClassicalSymbol.add_zero]
          rw [hpair_top, hpair_bot]
    | cons c u =>
      have hbc : 2 * kb + 1 > c := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1
      have hdiff0 : (2 * kb + 1) - c ≠ 2 := by simpa [List.getD] using hdiff 0
      obtain ⟨kc, rfl⟩ := ho c (by simp)
      have hgap : kb ≥ kc + 2 := by omega
      have ht_rig : IsRigidOddRowsC ((2 * kc + 1) :: u) := by
        refine ⟨(List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).2,
          fun s hs ↦ ho s (by simp [hs]), ?_, fun j ↦ ?_⟩
        · obtain ⟨m, hm⟩ := hlen
          simp only [List.length_cons] at hm ⊢
          exact ⟨m - 1, by omega⟩
        · simpa [List.getD, show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega,
            show 2 * (j + 1) + 2 = 2 * j + 2 + 2 by omega] using hdiff (j + 1)
      obtain ⟨hsum_t, hrig_t, hinv_t, hsym_t⟩ := ih ht_rig
      simp only [mapYSRows, mapYSInvRows, List.sum_cons]
      refine ⟨by simp only [List.sum_cons] at hsum_t; omega, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · have hne_t : mapYSRows ((2 * kc + 1) :: u) ≠ [] := by
          cases u with
          | nil => simp [mapYSRows]
          | cons d v =>
            cases v with
            | nil => by_cases hd : d = 1 <;> simp [mapYSRows, hd]
            | cons e w => simp [mapYSRows]
        rw [List.isChain_cons_cons]
        refine ⟨by omega, ?_⟩
        cases hm : mapYSRows ((2 * kc + 1) :: u) with
        | nil => exact absurd hm hne_t
        | cons h1 rest1 =>
          have hh1 : h1 = 2 * kc + 1 + 1 := by
            have := headD_mapYSRows_eq (2 * kc + 1) u; rw [hm] at this; simpa using this
          rw [List.isChain_cons_cons]
          exact ⟨by omega, hm ▸ hrig_t.1⟩
      · intro s hs; simp only [List.mem_cons] at hs
        rcases hs with rfl | rfl | hs'
        · exact ⟨by omega, ⟨ka + 1, by omega⟩⟩
        · exact ⟨by omega, ⟨kb, by omega⟩⟩
        · exact hrig_t.2.1 s hs'
      · intro j
        rcases j with _ | j
        · simp [List.getD]; omega
        · simpa [List.getD, show 2 * (j + 1) = 2 * j + 2 by omega,
            show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega] using hrig_t.2.2 j
      · simp [hinv_t]
      · change symbolFromConjRowsFrom .D 0
            ((2 * ka + 1 + 1) :: (2 * kb + 1 - 1) :: mapYSRows ((2 * kc + 1) :: u)) =
          symbolFromConjRowsFrom .C 0 ((2 * ka + 1) :: (2 * kb + 1) :: (2 * kc + 1) :: u)
        simp only [symbolFromConjRowsFrom_cons]
        rw [hpair_top, hpair_bot, symbolFromConjRowsFrom_add_two, symbolFromConjRowsFrom_add_two]
        change rowContribution .C 0 (2 * ka + 1) +
            (rowContribution .C 1 (2 * kb + 1) +
              symbolFromConjRows .D (mapYSRows ((2 * kc + 1) :: u))) =
          rowContribution .C 0 (2 * ka + 1) +
            (rowContribution .C 1 (2 * kb + 1) + symbolFromConjRows .C ((2 * kc + 1) :: u))
        rw [hsym_t]

/-- Full specification of `mapYSInvRows`: preserves sum, maps `IsRigidEvenRowsD` into
`IsRigidOddRowsC`, satisfies `mapYSRows (mapYSInvRows rows) = rows`, and preserves the symbol. -/
theorem mapYSInvRows_spec {rows : List ℕ} (h : IsRigidEvenRowsD rows) :
    (mapYSInvRows rows).sum = rows.sum ∧
    IsRigidOddRowsC (mapYSInvRows rows) ∧
    mapYSRows (mapYSInvRows rows) = rows ∧
    symbolFromConjRows .C (mapYSInvRows rows) = symbolFromConjRows .D rows := by
  induction rows using List.twoStepInduction with
  | nil =>
    refine ⟨rfl, ⟨by simp [mapYSInvRows], by simp [mapYSInvRows], ⟨0, rfl⟩,
      fun j ↦ by simp [mapYSInvRows, List.getD]⟩, rfl, rfl⟩
  | singleton e =>
    rcases h with ⟨_, hev, hdiff⟩
    obtain ⟨hpos, ⟨ke, rfl⟩⟩ := hev e (by simp)
    have hdiff0 : (ke + ke) - 0 ≠ 2 := by simpa [List.getD] using hdiff 0
    have hke : 2 ≤ ke := by omega
    simp only [mapYSInvRows, mapYSRows, ↓reduceIte, List.sum_cons, List.sum_nil]
    refine ⟨by omega, ⟨by simp; omega, ?_, ⟨1, rfl⟩, ?_⟩, ?_, ?_⟩
    · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact ⟨ke - 1, by omega⟩
      · exact ⟨0, rfl⟩
    · intro j
      rcases j with _ | j
      · simp [List.getD]
      · rw [List.getD_eq_default _ _ (by dsimp; omega),
            List.getD_eq_default _ _ (by dsimp; omega)]
        omega
    · simp; omega
    · change symbolFromConjRowsFrom .C 0 [ke + ke - 1, 1] =
        symbolFromConjRowsFrom .D 0 [ke + ke]
      simp only [symbolFromConjRowsFrom_cons, symbolFromConjRowsFrom_nil, ClassicalSymbol.add_zero]
      have h10 : rowContribution .C 1 1 = 0 := by
        rw [rowContribution_eq_pairRowContribution]; rfl
      have h0 : rowContribution .C 0 (ke + ke - 1) = rowContribution .D 0 (ke + ke) := by
        have hp1 : pairRowPositionOf .C 0 = .bottom := rfl
        have hp2 : pairRowPositionOf .D 0 = .top := rfl
        have hodd : Odd (ke + ke - 1) := ⟨ke - 1, by omega⟩
        have := (prop_row_eo (ty₁ := .C) (ty₂ := .D) (i₁ := 0) (i₂ := 0) hodd).1 hp1 hp2
        rwa [show ke + ke - 1 + 1 = ke + ke by omega] at this
      rw [h10, ClassicalSymbol.add_zero, h0]
  | cons_cons e₁ e₂ t ih =>
    rcases h with ⟨hch, hev, hdiff⟩
    have he12 : e₁ > e₂ := (List.isChain_cons_cons.mp hch).1
    obtain ⟨hp1, ⟨k1, rfl⟩⟩ := hev e₁ (by simp)
    obtain ⟨hp2, ⟨k2, rfl⟩⟩ := hev e₂ (by simp)
    have hdiff0 : (k1 + k1) - (k2 + k2) ≠ 2 := by simpa [List.getD] using hdiff 0
    have hk12 : k1 ≥ k2 + 2 := by omega
    have ht_rig : IsRigidEvenRowsD t := by
      refine ⟨?_, fun s hs ↦ hev s (by simp [hs]), fun j ↦ ?_⟩
      · cases t with
        | nil => simp
        | cons c u => exact (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).2
      · simpa [List.getD, show 2 * (j + 1) = 2 * j + 2 by omega,
          show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega] using hdiff (j + 1)
    obtain ⟨hsum_t, hrig_t, hinv_t, hsym_t⟩ := ih ht_rig
    have h0 : rowContribution .C 0 (k1 + k1 - 1) = rowContribution .D 0 (k1 + k1) := by
      have hp1' : pairRowPositionOf .C 0 = .bottom := rfl
      have hp2' : pairRowPositionOf .D 0 = .top := rfl
      have hodd : Odd (k1 + k1 - 1) := ⟨k1 - 1, by omega⟩
      have := (prop_row_eo (ty₁ := .C) (ty₂ := .D) (i₁ := 0) (i₂ := 0) hodd).1 hp1' hp2'
      rwa [show k1 + k1 - 1 + 1 = k1 + k1 by omega] at this
    have h1 : rowContribution .C 1 (k2 + k2 + 1) = rowContribution .D 1 (k2 + k2) := by
      have hp1' : pairRowPositionOf .C 1 = .top := rfl
      have hp2' : pairRowPositionOf .D 1 = .bottom := rfl
      have hodd : Odd (k2 + k2 + 1) := ⟨k2, by omega⟩
      have := (prop_row_eo (ty₁ := .C) (ty₂ := .D) (i₁ := 1) (i₂ := 1) hodd).2 hp1' hp2'
      rwa [show k2 + k2 + 1 - 1 = k2 + k2 by omega] at this
    have hchain_out : ((k1 + k1 - 1) :: (k2 + k2 + 1) :: mapYSInvRows t).IsChain (· > ·) := by
      rw [List.isChain_cons_cons]
      refine ⟨by omega, ?_⟩
      cases t with
      | nil => simp [mapYSInvRows]
      | cons c u =>
        have h2c : k2 + k2 > c :=
          (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1
        have hne : mapYSInvRows (c :: u) ≠ [] := by cases u <;> simp [mapYSInvRows]
        cases hm : mapYSInvRows (c :: u) with
        | nil => exact absurd hm hne
        | cons h' rest' =>
          have hh' : h' = c - 1 := by
            have := headD_mapYSInvRows_of_ne_nil (l := c :: u) (by simp)
            rw [hm] at this; simpa using this
          rw [List.isChain_cons_cons]
          exact ⟨by omega, hm ▸ hrig_t.1⟩
    have hodd_out : ∀ s ∈ (k1 + k1 - 1) :: (k2 + k2 + 1) :: mapYSInvRows t, Odd s := by
      intro s hs; simp only [List.mem_cons] at hs
      rcases hs with rfl | rfl | hs'
      · exact ⟨k1 - 1, by omega⟩
      · exact ⟨k2, by omega⟩
      · exact hrig_t.2.1 s hs'
    have hlen_out : Even ((k1 + k1 - 1) :: (k2 + k2 + 1) :: mapYSInvRows t).length := by
      obtain ⟨m, hm⟩ := hrig_t.2.2.1
      exact ⟨m + 1, by simp [hm]; omega⟩
    have hdiff_out : ∀ j : ℕ,
        ((k1 + k1 - 1) :: (k2 + k2 + 1) :: mapYSInvRows t).getD (2 * j + 1) 0 -
          ((k1 + k1 - 1) :: (k2 + k2 + 1) :: mapYSInvRows t).getD (2 * j + 2) 0 ≠ 2 := by
      intro j
      rcases j with _ | j
      · cases t with
        | nil => simp [mapYSInvRows, List.getD]; omega
        | cons c u =>
          have h2c : k2 + k2 > c :=
            (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1
          obtain ⟨_, ⟨kc, rfl⟩⟩ := hev c (by simp)
          have hh' : (mapYSInvRows ((kc + kc) :: u)).getD 0 0 = kc + kc - 1 := by
            cases u <;> rfl
          simp only [Nat.mul_zero, List.getD_cons_succ, List.getD_cons_zero]
          rw [hh']; omega
      · simpa [List.getD, show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega,
          show 2 * (j + 1) + 2 = 2 * j + 2 + 2 by omega] using hrig_t.2.2.2 j
    refine ⟨by simp [mapYSInvRows]; omega,
      ⟨hchain_out, hodd_out, hlen_out, hdiff_out⟩, ?_, ?_⟩
    · change mapYSRows ((k1 + k1 - 1) :: (k2 + k2 + 1) :: mapYSInvRows t) =
        (k1 + k1) :: (k2 + k2) :: t
      cases t with
      | nil =>
        have hne1 : k2 + k2 + 1 ≠ 1 := by omega
        change (if k2 + k2 + 1 = 1 then [k1 + k1 - 1 + 1]
          else [k1 + k1 - 1 + 1, k2 + k2 + 1 - 1]) = [k1 + k1, k2 + k2]
        rw [ite_eq_right hne1]
        simp only [List.cons.injEq, and_true]
        omega
      | cons c u =>
        have hne : mapYSInvRows (c :: u) ≠ [] := by cases u <;> simp [mapYSInvRows]
        cases hm : mapYSInvRows (c :: u) with
        | nil => exact absurd hm hne
        | cons h' rest' =>
          simp only [mapYSRows]
          have hinv' : mapYSRows (h' :: rest') = c :: u := hm ▸ hinv_t
          rw [hinv']
          congr 1
          omega
    · change symbolFromConjRowsFrom .C 0 ((k1 + k1 - 1) :: (k2 + k2 + 1) :: mapYSInvRows t) =
        symbolFromConjRowsFrom .D 0 ((k1 + k1) :: (k2 + k2) :: t)
      simp only [symbolFromConjRowsFrom_cons]
      rw [h0, h1, symbolFromConjRowsFrom_add_two, symbolFromConjRowsFrom_add_two]
      change rowContribution .D 0 (k1 + k1) +
          (rowContribution .D 1 (k2 + k2) + symbolFromConjRows .C (mapYSInvRows t)) =
        rowContribution .D 0 (k1 + k1) +
          (rowContribution .D 1 (k2 + k2) + symbolFromConjRows .D t)
      rw [hsym_t]

/-- Full specification of `mapXSRows`: decreases sum by `1`, maps `IsRigidOddRowsB` into
`IsRigidEvenRowsC`, satisfies `mapXSInvRows (mapXSRows rows) = rows`, and preserves the symbol. -/
theorem mapXSRows_spec {rows : List ℕ} (h : IsRigidOddRowsB rows) :
    (mapXSRows rows).sum + 1 = rows.sum ∧
    IsRigidEvenRowsC (mapXSRows rows) ∧
    mapXSInvRows (mapXSRows rows) = rows ∧
    symbolFromConjRows .C (mapXSRows rows) = symbolFromConjRows .B rows := by
  rcases h with ⟨hch, ho, hlen, hdiff⟩
  cases rows with
  | nil => exfalso; obtain ⟨m, hm⟩ := hlen; simp at hm
  | cons a t =>
    obtain ⟨ka, rfl⟩ := ho a (by simp)
    cases t with
    | nil =>
      by_cases hka : ka = 0
      · subst hka
        refine ⟨rfl, ⟨by simp [mapXSRows], by simp [mapXSRows],
          fun j ↦ by simp [mapXSRows, List.getD]⟩, rfl, ?_⟩
        change 0 = rowContribution .B 0 1 + 0
        rw [ClassicalSymbol.add_zero, rowContribution_eq_pairRowContribution]; rfl
      · have hgt : 1 < 2 * ka + 1 := by omega
        rw [eq_xyxy hgt []]
        simp only [mapYSRows, mapXSInvRows, mapYSInvRows, List.sum_cons, List.sum_nil]
        refine ⟨by omega, ⟨by simp, ?_, ?_⟩, ?_, ?_⟩
        · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          subst hs; exact ⟨by omega, ⟨ka, by omega⟩⟩
        · intro j
          rw [List.getD_eq_default _ _ (by dsimp; omega),
              List.getD_eq_default _ _ (by dsimp; omega)]
          omega
        · simp
        · change symbolFromConjRowsFrom .C 0 [2 * ka + 1 - 1] =
            symbolFromConjRowsFrom .B 0 [2 * ka + 1]
          simp only [symbolFromConjRowsFrom_cons, symbolFromConjRowsFrom_nil,
            ClassicalSymbol.add_zero]
          have hp1 : pairRowPositionOf .B 0 = .top := rfl
          have hp2 : pairRowPositionOf .C 0 = .bottom := rfl
          exact ((prop_row_eo (ty₁ := .B) (ty₂ := .C) (i₁ := 0) (i₂ := 0) ⟨ka, rfl⟩).2 hp1 hp2).symm
    | cons b u =>
      have hab : 2 * ka + 1 > b := (List.isChain_cons_cons.mp hch).1
      obtain ⟨kb, rfl⟩ := ho b (by simp)
      have hdiff0 : (2 * ka + 1) - (2 * kb + 1) ≠ 2 := by simpa [List.getD] using hdiff 0
      have hkab : ka ≥ kb + 2 := by omega
      have hgt : 1 < 2 * ka + 1 := by omega
      rw [eq_xyxy hgt ((2 * kb + 1) :: u)]
      have ht_rig : IsRigidOddRowsC ((2 * kb + 1) :: u) := by
        refine ⟨(List.isChain_cons_cons.mp hch).2, fun s hs ↦ ho s (by simp [hs]), ?_, fun j ↦ ?_⟩
        · obtain ⟨m, hm⟩ := hlen
          simp only [List.length_cons] at hm ⊢
          exact ⟨m, by omega⟩
        · have h1 := hdiff (j + 1)
          have heq1 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
          have heq2 : 2 * (j + 1) + 1 = (2 * j + 2) + 1 := by omega
          rw [heq2, heq1] at h1
          simpa only [List.getD_cons_succ] using h1
      obtain ⟨hsum_t, hrig_t, hinv_t, hsym_t⟩ := mapYSRows_spec ht_rig
      have hhead : (mapYSRows ((2 * kb + 1) :: u)).headD 0 = 2 * kb + 1 + 1 :=
        headD_mapYSRows_eq (2 * kb + 1) u
      have hne_t : mapYSRows ((2 * kb + 1) :: u) ≠ [] := by
        cases u with
        | nil => simp [mapYSRows]
        | cons d v =>
          cases v with
          | nil => by_cases hd : d = 1 <;> simp [mapYSRows, hd]
          | cons e w => simp [mapYSRows]
      refine ⟨by simp only [List.sum_cons] at hsum_t ⊢; omega, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · cases hm : mapYSRows ((2 * kb + 1) :: u) with
        | nil => exact absurd hm hne_t
        | cons h1 rest1 =>
          have hh1 : h1 = 2 * kb + 1 + 1 := by rw [hm] at hhead; simpa using hhead
          rw [List.isChain_cons_cons]
          exact ⟨by omega, hm ▸ hrig_t.1⟩
      · intro s hs; simp only [List.mem_cons] at hs
        rcases hs with rfl | hs'
        · exact ⟨by omega, ⟨ka, by omega⟩⟩
        · exact hrig_t.2.1 s hs'
      · intro j
        simpa [List.getD] using hrig_t.2.2 j
      · simp [mapXSInvRows, hinv_t]
      · change symbolFromConjRowsFrom .C 0 ((2 * ka + 1 - 1) :: mapYSRows ((2 * kb + 1) :: u)) =
          symbolFromConjRowsFrom .B 0 ((2 * ka + 1) :: (2 * kb + 1) :: u)
        simp only [symbolFromConjRowsFrom_cons]
        have h0 : rowContribution .C 0 (2 * ka + 1 - 1) = rowContribution .B 0 (2 * ka + 1) := by
          have hp1 : pairRowPositionOf .B 0 = .top := rfl
          have hp2 : pairRowPositionOf .C 0 = .bottom := rfl
          exact ((prop_row_eo (ty₁ := .B) (ty₂ := .C) (i₁ := 0) (i₂ := 0) ⟨ka, rfl⟩).2 hp1 hp2).symm
        rw [h0, symbolFromConjRowsFrom_C_succ_eq_D, ← symbolFromConjRowsFrom_D_eq_B,
          symbolFromConjRowsFrom_D_succ_eq_C]
        exact congrArg (rowContribution .B 0 (2 * ka + 1) + ·) hsym_t

/-- Full specification of `mapXSInvRows`: increases sum by `1`, maps `IsRigidEvenRowsC` into
`IsRigidOddRowsB`, satisfies `mapXSRows (mapXSInvRows rows) = rows`, and preserves the symbol. -/
theorem mapXSInvRows_spec {rows : List ℕ} (h : IsRigidEvenRowsC rows) :
    (mapXSInvRows rows).sum = rows.sum + 1 ∧
    IsRigidOddRowsB (mapXSInvRows rows) ∧
    mapXSRows (mapXSInvRows rows) = rows ∧
    symbolFromConjRows .B (mapXSInvRows rows) = symbolFromConjRows .C rows := by
  rcases h with ⟨hch, hev, hdiff⟩
  cases rows with
  | nil =>
    refine ⟨rfl, ⟨by simp [mapXSInvRows],
      fun s hs ↦ by
        simp only [mapXSInvRows, List.mem_cons, List.not_mem_nil, or_false] at hs
        subst hs; exact ⟨0, rfl⟩,
      ⟨0, rfl⟩,
      fun j ↦ by rcases j with _ | j <;> simp [mapXSInvRows, List.getD]⟩, rfl, ?_⟩
    change rowContribution .B 0 1 + 0 = 0
    rw [ClassicalSymbol.add_zero, rowContribution_eq_pairRowContribution]; rfl
  | cons e₁ t =>
    obtain ⟨hp1, ⟨k1, rfl⟩⟩ := hev e₁ (by simp)
    have ht_rig : IsRigidEvenRowsD t :=
      ⟨(List.isChain_cons.mp hch).2, fun s hs ↦ hev s (by simp [hs]), fun j ↦ by
        simpa [List.getD] using hdiff j⟩
    obtain ⟨hsum_t, hrig_t, hinv_t, hsym_t⟩ := mapYSInvRows_spec ht_rig
    have hgt : 1 < k1 + k1 + 1 := by omega
    simp only [mapXSInvRows]
    refine ⟨by simp [List.sum_cons]; omega, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · cases t with
      | nil => simp [mapYSInvRows]
      | cons e₂ u =>
        have h12 : k1 + k1 > e₂ := (List.isChain_cons_cons.mp hch).1
        have hne : mapYSInvRows (e₂ :: u) ≠ [] := by cases u <;> simp [mapYSInvRows]
        cases hm : mapYSInvRows (e₂ :: u) with
        | nil => exact absurd hm hne
        | cons h' rest' =>
          have hh' : h' = e₂ - 1 := by
            have := headD_mapYSInvRows_of_ne_nil (l := e₂ :: u) (by simp)
            rw [hm] at this; simpa using this
          rw [List.isChain_cons_cons]
          exact ⟨by omega, hm ▸ hrig_t.1⟩
    · intro s hs; simp only [List.mem_cons] at hs
      rcases hs with rfl | hs'
      · exact ⟨k1, by omega⟩
      · exact hrig_t.2.1 s hs'
    · obtain ⟨m, hm⟩ := hrig_t.2.2.1
      exact ⟨m, by simp [hm]; omega⟩
    · intro j
      rcases j with _ | j
      · cases t with
        | nil => simp [mapYSInvRows, List.getD]; omega
        | cons e₂ u =>
          have h12 : k1 + k1 > e₂ := (List.isChain_cons_cons.mp hch).1
          obtain ⟨_, ⟨k2, rfl⟩⟩ := hev e₂ (by simp)
          have hh' : (mapYSInvRows ((k2 + k2) :: u)).getD 0 0 = k2 + k2 - 1 := by
            cases u <;> rfl
          simp only [Nat.mul_zero, List.getD_cons_zero, List.getD_cons_succ]
          rw [hh']; omega
      · have h1 := hrig_t.2.2.2 j
        have heq1 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
        have heq2 : 2 * (j + 1) + 1 = (2 * j + 2) + 1 := by omega
        rw [heq2, heq1]
        simpa only [List.getD_cons_succ] using h1
    · rw [eq_xyxy hgt (mapYSInvRows t), hinv_t]
      simp
    · change symbolFromConjRowsFrom .B 0 ((k1 + k1 + 1) :: mapYSInvRows t) =
        symbolFromConjRowsFrom .C 0 ((k1 + k1) :: t)
      simp only [symbolFromConjRowsFrom_cons]
      have h0 : rowContribution .B 0 (k1 + k1 + 1) = rowContribution .C 0 (k1 + k1) := by
        have hp1' : pairRowPositionOf .B 0 = .top := rfl
        have hp2' : pairRowPositionOf .C 0 = .bottom := rfl
        have hodd : Odd (k1 + k1 + 1) := ⟨k1, by omega⟩
        have := (prop_row_eo (ty₁ := .B) (ty₂ := .C) (i₁ := 0) (i₂ := 0) hodd).2 hp1' hp2'
        rwa [show k1 + k1 + 1 - 1 = k1 + k1 by omega] at this
      rw [h0, ← symbolFromConjRowsFrom_D_eq_B, symbolFromConjRowsFrom_D_succ_eq_C,
        symbolFromConjRowsFrom_C_succ_eq_D]
      exact congrArg (rowContribution .C 0 (k1 + k1) + ·) hsym_t

/-! ### 6. Partition-level maps `mapXS`, `mapXSInv`, `mapYS`, `mapYSInv` -/

/-- Map $X_S$ on partitions: maps an all-odd rigid $B_k$ partition `ν` to an all-even rigid
$C_k$ partition. -/
@[expose] def mapXS {k : ℕ} (ν : (2 * k + 1).Partition)
    (hr : ν.IsRigidTypeB) (ho : AllOddConjRows ν) : (2 * k).Partition :=
  have hspec := mapXSRows_spec (isRigidOddRowsB_of_partition hr ho)
  ofConjRows (mapXSRows (conjRows ν)) (by
    have hsum : (conjRows ν).sum = 2 * k + 1 := conjRows_sum ν
    omega)

theorem mapXS_conjRows {k : ℕ} (ν : (2 * k + 1).Partition)
    (hr : ν.IsRigidTypeB) (ho : AllOddConjRows ν) :
    conjRows (mapXS ν hr ho) = mapXSRows (conjRows ν) := by
  have hspec := mapXSRows_spec (isRigidOddRowsB_of_partition hr ho)
  exact conjRows_ofConjRows_of_pos _ (fun s hs ↦ (hspec.2.1.2.1 s hs).1)
    (sortedGE_of_isChain_gt hspec.2.1.1) _

theorem mapXS_isRigidTypeC {k : ℕ} (ν : (2 * k + 1).Partition)
    (hr : ν.IsRigidTypeB) (ho : AllOddConjRows ν) :
    (mapXS ν hr ho).IsRigidTypeC := by
  have hspec := mapXSRows_spec (isRigidOddRowsB_of_partition hr ho)
  exact isRigidTypeC_ofConjRows _ (fun s hs ↦ (hspec.2.1.2.1 s hs).1) _
    hspec.2.1.1
    (fun j ↦ by
      have hmod : ∀ i, (mapXSRows (conjRows ν)).getD i 0 % 2 = 0 := fun i ↦ by
        by_cases hi : i < (mapXSRows (conjRows ν)).length
        · rw [List.getD_eq_getElem _ _ hi]
          obtain ⟨m, hm⟩ := (hspec.2.1.2.1 _ (List.getElem_mem hi)).2; omega
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
      rw [hmod, hmod])
    hspec.2.1.2.2

theorem mapXS_allEven {k : ℕ} (ν : (2 * k + 1).Partition)
    (hr : ν.IsRigidTypeB) (ho : AllOddConjRows ν) :
    AllEvenConjRows (mapXS ν hr ho) := by
  intro s hs
  rw [mapXS_conjRows] at hs
  exact ((mapXSRows_spec (isRigidOddRowsB_of_partition hr ho)).2.1.2.1 s hs).2

/-- The map $X_S$ preserves the symbol invariant: `symbolC (mapXS ν hr ho) ~ symbolB ν`. -/
theorem lemma_sxs {k : ℕ} (ν : (2 * k + 1).Partition)
    (hr : ν.IsRigidTypeB) (ho : AllOddConjRows ν) :
    (symbolC (mapXS ν hr ho)).Equiv (symbolB ν) := by
  have hspec := mapXSRows_spec (isRigidOddRowsB_of_partition hr ho)
  have h1 := symbolC_equiv_symbolFromConjRows (mapXS_isRigidTypeC ν hr ho).1
  have h2 := symbolB_equiv_symbolFromConjRows hr.1
  rw [mapXS_conjRows, hspec.2.2.2] at h1
  exact h1.trans h2.symm

/-- **Inverse map $X_S^{-1}$**: maps an all-even rigid $C_k$ partition `μ` to an all-odd rigid
$B_k$ partition. -/
@[expose] def mapXSInv {k : ℕ} (μ : (2 * k).Partition)
    (hr : μ.IsRigidTypeC) (he : AllEvenConjRows μ) : (2 * k + 1).Partition :=
  have hspec := mapXSInvRows_spec (isRigidEvenRowsC_of_partition hr he)
  ofConjRows (mapXSInvRows (conjRows μ)) (by
    have hsum : (conjRows μ).sum = 2 * k := conjRows_sum μ
    omega)

theorem mapXSInv_conjRows {k : ℕ} (μ : (2 * k).Partition)
    (hr : μ.IsRigidTypeC) (he : AllEvenConjRows μ) :
    conjRows (mapXSInv μ hr he) = mapXSInvRows (conjRows μ) := by
  have hspec := mapXSInvRows_spec (isRigidEvenRowsC_of_partition hr he)
  exact conjRows_ofConjRows_of_pos _
    (fun s hs ↦ by obtain ⟨m, rfl⟩ := hspec.2.1.2.1 s hs; omega)
    (sortedGE_of_isChain_gt hspec.2.1.1) _

theorem mapXSInv_isRigidTypeB {k : ℕ} (μ : (2 * k).Partition)
    (hr : μ.IsRigidTypeC) (he : AllEvenConjRows μ) :
    (mapXSInv μ hr he).IsRigidTypeB := by
  have hspec := mapXSInvRows_spec (isRigidEvenRowsC_of_partition hr he)
  have hpos : ∀ s ∈ mapXSInvRows (conjRows μ), 0 < s :=
    fun s hs ↦ by obtain ⟨m, rfl⟩ := hspec.2.1.2.1 s hs; omega
  have hlen_odd : Odd (mapXSInvRows (conjRows μ)).length := hspec.2.1.2.2.1
  have hlen_pos : 0 < (mapXSInvRows (conjRows μ)).length := by obtain ⟨m, hm⟩ := hlen_odd; omega
  exact isRigidTypeB_ofConjRows _ hpos _ hspec.2.1.1
    (by rw [List.getD_eq_getElem _ _ hlen_pos]; exact hspec.2.1.2.1 _ (List.getElem_mem hlen_pos))
    (fun j ↦ by
      by_cases h1 : 2 * j + 1 < (mapXSInvRows (conjRows μ)).length
      · have h2 : 2 * j + 2 < (mapXSInvRows (conjRows μ)).length := by
          obtain ⟨m, hm⟩ := hlen_odd; omega
        rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
        obtain ⟨a, ha⟩ := hspec.2.1.2.1 _ (List.getElem_mem h1)
        obtain ⟨b, hb⟩ := hspec.2.1.2.1 _ (List.getElem_mem h2)
        omega
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h1),
            List.getD_eq_default _ _ (by omega)])
    hspec.2.1.2.2.2

theorem mapXSInv_allOdd {k : ℕ} (μ : (2 * k).Partition)
    (hr : μ.IsRigidTypeC) (he : AllEvenConjRows μ) :
    AllOddConjRows (mapXSInv μ hr he) := by
  intro s hs
  rw [mapXSInv_conjRows] at hs
  exact (mapXSInvRows_spec (isRigidEvenRowsC_of_partition hr he)).2.1.2.1 s hs

theorem mapXSInv_symbol_equiv {k : ℕ} (μ : (2 * k).Partition)
    (hr : μ.IsRigidTypeC) (he : AllEvenConjRows μ) :
    (symbolB (mapXSInv μ hr he)).Equiv (symbolC μ) := by
  have hspec := mapXSInvRows_spec (isRigidEvenRowsC_of_partition hr he)
  have h1 := symbolB_equiv_symbolFromConjRows (mapXSInv_isRigidTypeB μ hr he).1
  have h2 := symbolC_equiv_symbolFromConjRows hr.1
  rw [mapXSInv_conjRows, hspec.2.2.2] at h1
  exact h1.trans h2.symm

/-- `mapXSInv` is the exact left inverse of `mapXS`. -/
theorem mapXSInv_mapXS {k : ℕ} (ν : (2 * k + 1).Partition)
    (hr : ν.IsRigidTypeB) (ho : AllOddConjRows ν) :
    mapXSInv (mapXS ν hr ho) (mapXS_isRigidTypeC ν hr ho) (mapXS_allEven ν hr ho) = ν := by
  apply eq_of_conjRows_eq
  rw [mapXSInv_conjRows, mapXS_conjRows]
  exact (mapXSRows_spec (isRigidOddRowsB_of_partition hr ho)).2.2.1

/-- `mapXS` is the exact left inverse of `mapXSInv`. -/
theorem mapXS_mapXSInv {k : ℕ} (μ : (2 * k).Partition)
    (hr : μ.IsRigidTypeC) (he : AllEvenConjRows μ) :
    mapXS (mapXSInv μ hr he) (mapXSInv_isRigidTypeB μ hr he) (mapXSInv_allOdd μ hr he) = μ := by
  apply eq_of_conjRows_eq
  rw [mapXS_conjRows, mapXSInv_conjRows]
  exact (mapXSInvRows_spec (isRigidEvenRowsC_of_partition hr he)).2.2.1

/-- Map $Y_S$ on partitions: maps an all-odd rigid $C_k$ partition `μ` to an all-even rigid
$D_k$ partition. -/
@[expose] def mapYS {k : ℕ} (μ : (2 * k).Partition)
    (hr : μ.IsRigidTypeC) (ho : AllOddConjRows μ) : (2 * k).Partition :=
  have hspec := mapYSRows_spec (isRigidOddRowsC_of_partition hr ho)
  ofConjRows (mapYSRows (conjRows μ)) (hspec.1.trans (conjRows_sum μ))

theorem mapYS_conjRows {k : ℕ} (μ : (2 * k).Partition)
    (hr : μ.IsRigidTypeC) (ho : AllOddConjRows μ) :
    conjRows (mapYS μ hr ho) = mapYSRows (conjRows μ) := by
  have hspec := mapYSRows_spec (isRigidOddRowsC_of_partition hr ho)
  exact conjRows_ofConjRows_of_pos _ (fun s hs ↦ (hspec.2.1.2.1 s hs).1)
    (sortedGE_of_isChain_gt hspec.2.1.1) _

theorem mapYS_isRigidTypeD {k : ℕ} (μ : (2 * k).Partition)
    (hr : μ.IsRigidTypeC) (ho : AllOddConjRows μ) :
    IsRigidTypeD (mapYS μ hr ho) := by
  have hspec := mapYSRows_spec (isRigidOddRowsC_of_partition hr ho)
  have hev_all : ∀ i, Even ((mapYSRows (conjRows μ)).getD i 0) := fun i ↦ by
    by_cases hi : i < (mapYSRows (conjRows μ)).length
    · rw [List.getD_eq_getElem _ _ hi]; exact (hspec.2.1.2.1 _ (List.getElem_mem hi)).2
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; exact ⟨0, rfl⟩
  exact isRigidTypeD_ofConjRows _ (fun s hs ↦ (hspec.2.1.2.1 s hs).1) _ hspec.2.1.1
    (hev_all 0)
    (fun j ↦ by
      obtain ⟨a, ha⟩ := hev_all (2 * j + 1)
      obtain ⟨b, hb⟩ := hev_all (2 * j + 2)
      omega)
    hspec.2.1.2.2

theorem mapYS_allEven {k : ℕ} (μ : (2 * k).Partition)
    (hr : μ.IsRigidTypeC) (ho : AllOddConjRows μ) :
    AllEvenConjRows (mapYS μ hr ho) := by
  intro s hs
  rw [mapYS_conjRows] at hs
  exact ((mapYSRows_spec (isRigidOddRowsC_of_partition hr ho)).2.1.2.1 s hs).2

/-- The map $Y_S$ preserves the symbol invariant: `symbolD (mapYS μ hr ho) ~ symbolC μ`. -/
theorem lemma_sys {k : ℕ} (μ : (2 * k).Partition)
    (hr : μ.IsRigidTypeC) (ho : AllOddConjRows μ) :
    (symbolD (mapYS μ hr ho)).Equiv (symbolC μ) := by
  have hspec := mapYSRows_spec (isRigidOddRowsC_of_partition hr ho)
  have h1 := symbolD_equiv_symbolFromConjRows_of_isRigidTypeD (mapYS_isRigidTypeD μ hr ho)
  have h2 := symbolC_equiv_symbolFromConjRows hr.1
  rw [mapYS_conjRows, hspec.2.2.2] at h1
  exact h1.trans h2.symm

/-- **Inverse map $Y_S^{-1}$**: maps an all-even rigid $D_k$ partition `μ` to an all-odd rigid
$C_k$ partition. -/
@[expose] def mapYSInv {k : ℕ} (μ : (2 * k).Partition)
    (hr : IsRigidTypeD μ) (he : AllEvenConjRows μ) : (2 * k).Partition :=
  have hspec := mapYSInvRows_spec (isRigidEvenRowsD_of_partition hr he)
  ofConjRows (mapYSInvRows (conjRows μ)) (hspec.1.trans (conjRows_sum μ))

theorem mapYSInv_conjRows {k : ℕ} (μ : (2 * k).Partition)
    (hr : IsRigidTypeD μ) (he : AllEvenConjRows μ) :
    conjRows (mapYSInv μ hr he) = mapYSInvRows (conjRows μ) := by
  have hspec := mapYSInvRows_spec (isRigidEvenRowsD_of_partition hr he)
  exact conjRows_ofConjRows_of_pos _
    (fun s hs ↦ by obtain ⟨m, rfl⟩ := hspec.2.1.2.1 s hs; omega)
    (sortedGE_of_isChain_gt hspec.2.1.1) _

theorem mapYSInv_isRigidTypeC {k : ℕ} (μ : (2 * k).Partition)
    (hr : IsRigidTypeD μ) (he : AllEvenConjRows μ) :
    (mapYSInv μ hr he).IsRigidTypeC := by
  have hspec := mapYSInvRows_spec (isRigidEvenRowsD_of_partition hr he)
  have hpos : ∀ s ∈ mapYSInvRows (conjRows μ), 0 < s :=
    fun s hs ↦ by obtain ⟨m, rfl⟩ := hspec.2.1.2.1 s hs; omega
  have hlen_ev : Even (mapYSInvRows (conjRows μ)).length := hspec.2.1.2.2.1
  exact isRigidTypeC_ofConjRows _ hpos _ hspec.2.1.1
    (fun j ↦ by
      by_cases h1 : 2 * j < (mapYSInvRows (conjRows μ)).length
      · have h2 : 2 * j + 1 < (mapYSInvRows (conjRows μ)).length := by
          obtain ⟨m, hm⟩ := hlen_ev; omega
        rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
        obtain ⟨a, ha⟩ := hspec.2.1.2.1 _ (List.getElem_mem h1)
        obtain ⟨b, hb⟩ := hspec.2.1.2.1 _ (List.getElem_mem h2)
        omega
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h1),
            List.getD_eq_default _ _ (by omega)])
    hspec.2.1.2.2.2

theorem mapYSInv_allOdd {k : ℕ} (μ : (2 * k).Partition)
    (hr : IsRigidTypeD μ) (he : AllEvenConjRows μ) :
    AllOddConjRows (mapYSInv μ hr he) := by
  intro s hs
  rw [mapYSInv_conjRows] at hs
  exact (mapYSInvRows_spec (isRigidEvenRowsD_of_partition hr he)).2.1.2.1 s hs

theorem mapYSInv_symbol_equiv {k : ℕ} (μ : (2 * k).Partition)
    (hr : IsRigidTypeD μ) (he : AllEvenConjRows μ) :
    (symbolC (mapYSInv μ hr he)).Equiv (symbolD μ) := by
  have hspec := mapYSInvRows_spec (isRigidEvenRowsD_of_partition hr he)
  have h1 := symbolC_equiv_symbolFromConjRows (mapYSInv_isRigidTypeC μ hr he).1
  have h2 := symbolD_equiv_symbolFromConjRows_of_isRigidTypeD hr
  rw [mapYSInv_conjRows, hspec.2.2.2] at h1
  exact h1.trans h2.symm

/-- `mapYSInv` is the exact left inverse of `mapYS`. -/
theorem mapYSInv_mapYS {k : ℕ} (μ : (2 * k).Partition)
    (hr : μ.IsRigidTypeC) (ho : AllOddConjRows μ) :
    mapYSInv (mapYS μ hr ho) (mapYS_isRigidTypeD μ hr ho) (mapYS_allEven μ hr ho) = μ := by
  apply eq_of_conjRows_eq
  rw [mapYSInv_conjRows, mapYS_conjRows]
  exact (mapYSRows_spec (isRigidOddRowsC_of_partition hr ho)).2.2.1

/-- `mapYS` is the exact left inverse of `mapYSInv`. -/
theorem mapYS_mapYSInv {k : ℕ} (μ : (2 * k).Partition)
    (hr : IsRigidTypeD μ) (he : AllEvenConjRows μ) :
    mapYS (mapYSInv μ hr he) (mapYSInv_isRigidTypeC μ hr he) (mapYSInv_allOdd μ hr he) = μ := by
  apply eq_of_conjRows_eq
  rw [mapYS_conjRows, mapYSInv_conjRows]
  exact (mapYSInvRows_spec (isRigidEvenRowsD_of_partition hr he)).2.2.1

/-! ### 7. Splitting a rigid $B_n$ or $C_n$ partition into odd and even conjugate rows -/

/-- Filter the odd conjugate rows of `rows`. -/
@[expose] def oddConjRows (rows : List ℕ) : List ℕ :=
  rows.filter (fun s ↦ s % 2 == 1)

/-- Filter the even conjugate rows of `rows`. -/
@[expose] def evenConjRows (rows : List ℕ) : List ℕ :=
  rows.filter (fun s ↦ s % 2 == 0)

theorem oddConjRows_sum_add_evenConjRows_sum (rows : List ℕ) :
    (oddConjRows rows).sum + (evenConjRows rows).sum = rows.sum := by
  induction rows with
  | nil => rfl
  | cons a t ih =>
    unfold oddConjRows evenConjRows at ih ⊢
    simp only [List.filter_cons, List.sum_cons]
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> simp [ha] <;> omega

private lemma isChain_filter_gt {l : List ℕ} (p : ℕ → Bool) (h : l.IsChain (· > ·)) :
    (l.filter p).IsChain (· > ·) := by
  rw [List.isChain_iff_pairwise] at h ⊢
  exact h.filter p

private lemma odd_head_ge_three_of_isRigidOddRowsC {rows : List ℕ}
    (h : IsRigidOddRowsC rows) {c : ℕ} {u : List ℕ} (heq : rows = c :: u) : 3 ≤ c := by
  subst heq
  rcases h with ⟨hch, ho, hlen, _⟩
  cases u with
  | nil => exfalso; obtain ⟨m, hm⟩ := hlen; simp at hm; omega
  | cons d v =>
    have hcd : c > d := (List.isChain_cons_cons.mp hch).1
    obtain ⟨kd, rfl⟩ := ho d (by simp)
    obtain ⟨kc, rfl⟩ := ho c (by simp)
    omega

private lemma gap_ge_four_of_crossed {b c : ℕ} {u : List ℕ}
    (hch : (b :: c :: u).IsChain (· > ·))
    (hpar : ∀ j, (c :: u).getD (2 * j) 0 % 2 = (c :: u).getD (2 * j + 1) 0 % 2)
    (hdiff_par : b % 2 ≠ c % 2) :
    ∀ y ∈ u, y % 2 = b % 2 → b - y ≥ 4 := by
  intro y hy hypar
  cases u with
  | nil => simp at hy
  | cons d v =>
    have hcd : c > d := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1
    have hbc : b > c := (List.isChain_cons_cons.mp hch).1
    have hpcd : c % 2 = d % 2 := by simpa [List.getD] using hpar 0
    have hyd : y ≤ d := by
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy'
      · exact le_rfl
      · have hpw := List.isChain_iff_pairwise.mp
          (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).2
        exact Nat.le_of_lt ((List.pairwise_cons.mp hpw).1 y hy')
    have hyne : y ≠ d := fun h ↦ hdiff_par (by omega)
    omega

/-- Splitting a rigid $C_n$-type conjugate-row list into odd and even rows: preserves both
rigidity invariants and splits `symbolFromConjRows .C` additively. -/
theorem split_rigidC_rows {rows : List ℕ}
    (hpos : ∀ s ∈ rows, 0 < s) (hch : rows.IsChain (· > ·))
    (hpar : ∀ j : ℕ, rows.getD (2 * j) 0 % 2 = rows.getD (2 * j + 1) 0 % 2)
    (hdiff : ∀ j : ℕ, rows.getD (2 * j + 1) 0 - rows.getD (2 * j + 2) 0 ≠ 2) :
    IsRigidOddRowsC (oddConjRows rows) ∧
    IsRigidEvenRowsC (evenConjRows rows) ∧
    symbolFromConjRows .C (oddConjRows rows) + symbolFromConjRows .C (evenConjRows rows) =
      symbolFromConjRows .C rows := by
  induction rows using List.twoStepInduction with
  | nil =>
    exact ⟨⟨by simp [oddConjRows], by simp [oddConjRows], ⟨0, rfl⟩,
      fun j ↦ by simp [oddConjRows, List.getD]⟩,
      ⟨by simp [evenConjRows], by simp [evenConjRows],
      fun j ↦ by simp [evenConjRows, List.getD]⟩, by simp [oddConjRows, evenConjRows]⟩
  | singleton a =>
    have ha_ev : a % 2 = 0 := by simpa [List.getD] using hpar 0
    have hpos_a : 0 < a := hpos a (by simp)
    have hodd_nil : oddConjRows [a] = [] := by simp [oddConjRows, ha_ev]
    have hev_a : evenConjRows [a] = [a] := by simp [evenConjRows, ha_ev]
    rw [hodd_nil, hev_a]
    refine ⟨⟨by simp, by simp, ⟨0, rfl⟩, fun j ↦ by simp [List.getD]⟩,
      ⟨by simp, fun s hs ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        subst hs; exact ⟨hpos_a, Nat.even_iff.mpr ha_ev⟩,
      fun j ↦ by
        rw [List.getD_eq_default _ _ (by dsimp; omega),
            List.getD_eq_default _ _ (by dsimp; omega)]
        omega⟩, ClassicalSymbol.zero_add _⟩
  | cons_cons a b t ih =>
    have hab : a > b := (List.isChain_cons_cons.mp hch).1
    have hpab : a % 2 = b % 2 := by simpa [List.getD] using hpar 0
    have hpos_a : 0 < a := hpos a (by simp)
    have hpos_b : 0 < b := hpos b (by simp)
    have ht_ch : t.IsChain (· > ·) := by
      cases t with
      | nil => simp
      | cons c u => exact (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).2
    have ht_par : ∀ j, t.getD (2 * j) 0 % 2 = t.getD (2 * j + 1) 0 % 2 := fun j ↦ by
      simpa [List.getD, show 2 * (j + 1) = 2 * j + 2 by omega,
        show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega] using hpar (j + 1)
    have ht_diff : ∀ j, t.getD (2 * j + 1) 0 - t.getD (2 * j + 2) 0 ≠ 2 := fun j ↦ by
      simpa [List.getD, show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega,
        show 2 * (j + 1) + 2 = 2 * j + 2 + 2 by omega] using hdiff (j + 1)
    obtain ⟨ht_odd, ht_even, ht_sym⟩ := ih (fun s hs ↦ hpos s (by simp [hs])) ht_ch ht_par ht_diff
    have hdiff0 : b - t.getD 0 0 ≠ 2 := by simpa [List.getD] using hdiff 0
    have hpair_sym : ∀ r : List ℕ,
        symbolFromConjRows .C (a :: b :: r) =
          rowContribution .C 0 a + (rowContribution .C 1 b + symbolFromConjRows .C r) := fun r ↦ by
      change symbolFromConjRowsFrom .C 0 (a :: b :: r) = _
      simp only [symbolFromConjRowsFrom_cons, symbolFromConjRowsFrom_add_two]
      rfl
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha
    · have hb : b % 2 = 0 := by omega
      have hodd_eq : oddConjRows (a :: b :: t) = oddConjRows t := by
        simp [oddConjRows, ha, hb]
      have hev_eq : evenConjRows (a :: b :: t) = a :: b :: evenConjRows t := by
        simp [evenConjRows, ha, hb]
      rw [hodd_eq, hev_eq]
      refine ⟨ht_odd, ⟨?_, ?_, ?_⟩, ?_⟩
      · have := isChain_filter_gt (fun s ↦ s % 2 == 0) hch
        simpa [evenConjRows, ha, hb] using this
      · intro s hs; simp only [List.mem_cons] at hs
        rcases hs with rfl | rfl | hs'
        · exact ⟨hpos_a, Nat.even_iff.mpr ha⟩
        · exact ⟨hpos_b, Nat.even_iff.mpr hb⟩
        · exact ht_even.2.1 s hs'
      · intro j
        rcases j with _ | j
        · simp only [Nat.mul_zero, List.getD_cons_succ, List.getD_cons_zero]
          cases hf : evenConjRows t with
          | nil =>
            cases t with
            | nil => simpa [List.getD] using hdiff0
            | cons c u =>
              have hbc : b > c := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1
              have hc_odd : c % 2 = 1 := by
                by_contra hne
                have hce : c % 2 = 0 := by omega
                have hmem : c ∈ evenConjRows (c :: u) := by simp [evenConjRows, hce]
                rw [hf] at hmem; simp at hmem
              have hmem_odd : oddConjRows (c :: u) = c :: oddConjRows u := by
                simp [oddConjRows, hc_odd]
              have hc3 : 3 ≤ c := odd_head_ge_three_of_isRigidOddRowsC ht_odd hmem_odd
              simp [List.getD]; omega
          | cons y ys =>
            simp only [List.getD_cons_zero]
            cases t with
            | nil => simp [evenConjRows] at hf
            | cons c u =>
              by_cases hce : c % 2 = 0
              · have hyc : y = c := by
                  simp only [evenConjRows, List.filter_cons, hce, beq_self_eq_true,
                    ↓reduceIte] at hf
                  exact (List.cons.inj hf).1.symm
                subst hyc; simpa [List.getD] using hdiff0
              · have hmem : y ∈ u := by
                  have hne : (c % 2 == 0) = false := by
                    rcases Nat.mod_two_eq_zero_or_one c with h0 | h1 <;> simp_all
                  simp only [evenConjRows, List.filter_cons, hne, Bool.false_eq_true,
                    ↓reduceIte] at hf
                  have hy_in : y ∈ u.filter (fun s ↦ s % 2 == 0) := by rw [hf]; simp
                  exact (List.mem_filter.mp hy_in).1
                have hy_ev : y % 2 = b % 2 := by
                  have hy_in : y ∈ evenConjRows (c :: u) := by rw [hf]; simp
                  have := (List.mem_filter.mp hy_in).2
                  simp at this; omega
                have h4 := gap_ge_four_of_crossed (List.isChain_cons_cons.mp hch).2 ht_par
                  (by omega) y hmem hy_ev
                omega
        · simpa [List.getD, show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega,
            show 2 * (j + 1) + 2 = 2 * j + 2 + 2 by omega] using ht_even.2.2 j
      · rw [hpair_sym (evenConjRows t), hpair_sym t, ← ht_sym]
        rw [ClassicalSymbol.add_comm (symbolFromConjRows .C (oddConjRows t)),
          ClassicalSymbol.add_assoc, ClassicalSymbol.add_assoc,
          ClassicalSymbol.add_comm (symbolFromConjRows .C (evenConjRows t))]
    · have hb : b % 2 = 1 := by omega
      have hodd_eq : oddConjRows (a :: b :: t) = a :: b :: oddConjRows t := by
        simp [oddConjRows, ha, hb]
      have hev_eq : evenConjRows (a :: b :: t) = evenConjRows t := by
        simp [evenConjRows, ha, hb]
      rw [hodd_eq, hev_eq]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ht_even, ?_⟩
      · have := isChain_filter_gt (fun s ↦ s % 2 == 1) hch
        simpa [oddConjRows, ha, hb] using this
      · intro s hs; simp only [List.mem_cons] at hs
        rcases hs with rfl | rfl | hs'
        · exact Nat.odd_iff.mpr ha
        · exact Nat.odd_iff.mpr hb
        · exact ht_odd.2.1 s hs'
      · obtain ⟨m, hm⟩ := ht_odd.2.2.1
        exact ⟨m + 1, by simp [hm]; omega⟩
      · intro j
        rcases j with _ | j
        · simp only [Nat.mul_zero, List.getD_cons_succ, List.getD_cons_zero]
          cases hf : oddConjRows t with
          | nil => simp [List.getD]; omega
          | cons y ys =>
            simp only [List.getD_cons_zero]
            cases t with
            | nil => simp [oddConjRows] at hf
            | cons c u =>
              by_cases hco : c % 2 = 1
              · have hyc : y = c := by
                  simp only [oddConjRows, List.filter_cons, hco, beq_self_eq_true, ↓reduceIte] at hf
                  exact (List.cons.inj hf).1.symm
                subst hyc; simpa [List.getD] using hdiff0
              · have hmem : y ∈ u := by
                  have hne : (c % 2 == 1) = false := by
                    rcases Nat.mod_two_eq_zero_or_one c with h0 | h1 <;> simp_all
                  simp only [oddConjRows, List.filter_cons, hne, Bool.false_eq_true,
                    ↓reduceIte] at hf
                  have hy_in : y ∈ u.filter (fun s ↦ s % 2 == 1) := by rw [hf]; simp
                  exact (List.mem_filter.mp hy_in).1
                have hy_odd : y % 2 = b % 2 := by
                  have hy_in : y ∈ oddConjRows (c :: u) := by rw [hf]; simp
                  have := (List.mem_filter.mp hy_in).2
                  simp at this; omega
                have h4 := gap_ge_four_of_crossed (List.isChain_cons_cons.mp hch).2 ht_par
                  (by omega) y hmem hy_odd
                omega
        · simpa [List.getD, show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega,
            show 2 * (j + 1) + 2 = 2 * j + 2 + 2 by omega] using ht_odd.2.2.2 j
      · rw [hpair_sym (oddConjRows t), hpair_sym t, ← ht_sym,
          ClassicalSymbol.add_assoc, ClassicalSymbol.add_assoc]

/-- Splitting a rigid $B_n$ partition's conjugate rows into odd and even rows preserves both
rigidity invariants (`IsRigidOddRowsB` and `IsRigidEvenRowsC`) and splits the symbol additively. -/
theorem split_rigidB_rows {k : ℕ} {ν : (2 * k + 1).Partition} (hr : ν.IsRigidTypeB) :
    IsRigidOddRowsB (oddConjRows (conjRows ν)) ∧
    IsRigidEvenRowsC (evenConjRows (conjRows ν)) ∧
    symbolFromConjRows .B (oddConjRows (conjRows ν)) +
        symbolFromConjRows .C (evenConjRows (conjRows ν)) =
      symbolFromConjRows .B (conjRows ν) := by
  have hrb := (isRigidTypeB_iff_conjRows ν).mp hr
  have hne : conjRows ν ≠ [] := fun hnil ↦ by
    have := conjRows_eq_nil_iff.mp hnil
    omega
  cases hcr : conjRows ν with
  | nil => exact absurd hcr hne
  | cons a t =>
    have ha_odd : Odd a := by
      have := hrb.2.1; rw [conjRow_def, hcr] at this; exact this
    have ha_mod : a % 2 = 1 := Nat.odd_iff.mp ha_odd
    have hch_all : (a :: t).IsChain (· > ·) := hcr ▸ hrb.1
    have ht_pos : ∀ s ∈ t, 0 < s := fun s hs ↦ conjRows_pos ν (by rw [hcr]; simp [hs])
    have ht_ch : t.IsChain (· > ·) := (List.isChain_cons.mp hch_all).2
    have ht_par : ∀ j, t.getD (2 * j) 0 % 2 = t.getD (2 * j + 1) 0 % 2 := fun j ↦ by
      have := hrb.2.2.1 j
      simpa [conjRow_def, hcr, List.getD] using this
    have ht_diff : ∀ j, t.getD (2 * j + 1) 0 - t.getD (2 * j + 2) 0 ≠ 2 := fun j ↦ by
      have := hrb.2.2.2 (j + 1)
      simpa [conjRow_def, hcr, List.getD, show 2 * (j + 1) = 2 * j + 1 + 1 by omega,
        show 2 * (j + 1) + 1 = 2 * j + 2 + 1 by omega] using this
    obtain ⟨ht_odd, ht_even, ht_sym⟩ := split_rigidC_rows ht_pos ht_ch ht_par ht_diff
    have hodd_eq : oddConjRows (a :: t) = a :: oddConjRows t := by simp [oddConjRows, ha_mod]
    have hev_eq : evenConjRows (a :: t) = evenConjRows t := by simp [evenConjRows, ha_mod]
    rw [hodd_eq, hev_eq]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ht_even, ?_⟩
    · have := isChain_filter_gt (fun s ↦ s % 2 == 1) hch_all
      simpa [oddConjRows, ha_mod] using this
    · intro s hs; simp only [List.mem_cons] at hs
      rcases hs with rfl | hs'
      · exact ha_odd
      · exact ht_odd.2.1 s hs'
    · obtain ⟨m, hm⟩ := ht_odd.2.2.1
      exact ⟨m, by simp [hm]; omega⟩
    · intro j
      rcases j with _ | j
      · simp only [Nat.mul_zero, List.getD_cons_zero, List.getD_cons_succ]
        have hdiff0 : a - t.getD 0 0 ≠ 2 := by
          have := hrb.2.2.2 0; simpa [conjRow_def, hcr, List.getD] using this
        cases hf : oddConjRows t with
        | nil => simp [List.getD]; omega
        | cons y ys =>
          simp only [List.getD_cons_zero]
          cases t with
          | nil => simp [oddConjRows] at hf
          | cons c u =>
            by_cases hco : c % 2 = 1
            · have hyc : y = c := by
                simp only [oddConjRows, List.filter_cons, hco, beq_self_eq_true, ↓reduceIte] at hf
                exact (List.cons.inj hf).1.symm
              subst hyc; simpa [List.getD] using hdiff0
            · have hmem : y ∈ u := by
                have hne' : (c % 2 == 1) = false := by
                  rcases Nat.mod_two_eq_zero_or_one c with h0 | h1 <;> simp_all
                simp only [oddConjRows, List.filter_cons, hne', Bool.false_eq_true,
                  ↓reduceIte] at hf
                have hy_in : y ∈ u.filter (fun s ↦ s % 2 == 1) := by rw [hf]; simp
                exact (List.mem_filter.mp hy_in).1
              have hy_odd : y % 2 = a % 2 := by
                have hy_in : y ∈ oddConjRows (c :: u) := by rw [hf]; simp
                have := (List.mem_filter.mp hy_in).2
                simp at this; omega
              have h4 := gap_ge_four_of_crossed hch_all ht_par (by omega) y hmem hy_odd
              omega
      · simpa [List.getD, show 2 * (j + 1) = 2 * j + 1 + 1 by omega,
          show 2 * (j + 1) + 1 = 2 * j + 2 + 1 by omega] using ht_odd.2.2.2 j
    · change (rowContribution .B 0 a + symbolFromConjRowsFrom .B 1 (oddConjRows t)) +
          symbolFromConjRows .C (evenConjRows t) =
        rowContribution .B 0 a + symbolFromConjRowsFrom .B 1 t
      rw [← symbolFromConjRowsFrom_D_eq_B, symbolFromConjRowsFrom_D_succ_eq_C,
        ← symbolFromConjRowsFrom_D_eq_B, symbolFromConjRowsFrom_D_succ_eq_C,
        ClassicalSymbol.add_assoc]
      exact congrArg (rowContribution .B 0 a + ·) ht_sym

/-- Concatenating the odd and even conjugate rows of `rows` is a permutation of `rows`. -/
theorem oddConjRows_append_evenConjRows_perm (rows : List ℕ) :
    (oddConjRows rows ++ evenConjRows rows).Perm rows := by
  induction rows with
  | nil => simp [oddConjRows, evenConjRows]
  | cons a t ih =>
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha
    · have h1 : oddConjRows (a :: t) = oddConjRows t := by simp [oddConjRows, ha]
      have h2 : evenConjRows (a :: t) = a :: evenConjRows t := by simp [evenConjRows, ha]
      rw [h1, h2]
      exact List.perm_middle.trans (ih.cons a)
    · have h1 : oddConjRows (a :: t) = a :: oddConjRows t := by simp [oddConjRows, ha]
      have h2 : evenConjRows (a :: t) = evenConjRows t := by simp [evenConjRows, ha]
      rw [h1, h2, List.cons_append]
      exact ih.cons a

end Papers.arxiv_1711_03463
