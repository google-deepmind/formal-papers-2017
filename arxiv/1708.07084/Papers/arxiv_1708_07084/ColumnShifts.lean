module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bao Shou, "Symbol Invariant of Partition
   and the Construction", arXiv:1708.07084, https://arxiv.org/abs/1708.07084. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   the package README.md.
-/

public import Papers.arxiv_1708_07084.ColumnPartitions

/-!
# Column-Shift Operators and Symbol-Bit Lemmas

This module defines the alternating column-length shift functions `xsColFn` and `xsInvColFn` used
in the dual maps $X_S$ and $Y_S$ of Section 4.1 of `arXiv:1708.07084v2`, together with list-sum,
positive-filtering, `Pairwise (· > ·)`, single-column symbol-bit preservation, and Young-diagram
row/column comparison helpers.

## Main declarations

- **Alternating column-shift operations**:
  `Papers.arxiv_1708_07084.xsColFn`, `Papers.arxiv_1708_07084.xsInvColFn`,
  `Papers.arxiv_1708_07084.sum_mapIdx_xsColFn`,
  `Papers.arxiv_1708_07084.sum_mapIdx_xsInvColFn`,
  `Papers.arxiv_1708_07084.getD_mapIdx_xsColFn`,
  `Papers.arxiv_1708_07084.getD_mapIdx_xsColFn_ge`,
  `Papers.arxiv_1708_07084.getD_mapIdx_xsInvColFn`,
  `Papers.arxiv_1708_07084.getD_mapIdx_xsInvColFn_ge`.
- **Filtering and strict decreasingness**:
  `Papers.arxiv_1708_07084.sum_filter_pos_eq_sum`,
  `Papers.arxiv_1708_07084.filter_pos_of_pairwise_gt`,
  `Papers.arxiv_1708_07084.filter_pos_prefix_eq`,
  `Papers.arxiv_1708_07084.getD_filter_pos_of_pairwise_gt`,
  `Papers.arxiv_1708_07084.xsColFn_pairwise_gt`,
  `Papers.arxiv_1708_07084.xsInvColFn_pairwise_gt`.
- **Column-bit and Young-diagram helpers**:
  `Papers.arxiv_1708_07084.rcBits_xsCol_B_to_C`,
  `Papers.arxiv_1708_07084.rcBits_xsInvCol_C_to_D`,
  `Papers.arxiv_1708_07084.rcBits_zero_height`,
  `Papers.arxiv_1708_07084.symbolEquiv_of_closedSymbol_bits_eq`,
  `Papers.arxiv_1708_07084.lt_conjRowLen_iff_lt_getD`,
  `Papers.arxiv_1708_07084.conjRowLen_eq_of_forall_getD_lt`.

## Source correspondence

- `main.tex` (Bao Shou, *Symbol Invariant of Partition and the
  Construction*, `arXiv:1708.07084v2`, CC0 1.0):
  - Section 4.1 (Eqs. (4.7)–(4.8), lines 1532–1548): column-length shifts underlying $X_S$
    and $Y_S$.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1708_07084

open Nat.Partition

/-! ### 1. Column-shift operations `xsColFn` and `xsInvColFn` -/

/-- Column-length shift for $X_S$ and $Y_S^{-1}$: subtracts `1` at even `0`-based indices and adds
`1` at odd `0`-based indices. -/
def xsColFn (i x : ℕ) : ℕ :=
  if i % 2 = 0 then x - 1 else x + 1

theorem xsColFn_def (i x : ℕ) :
    xsColFn i x = if i % 2 = 0 then x - 1 else x + 1 := rfl

@[simp]
theorem xsColFn_even {i : ℕ} (hi : i % 2 = 0) (x : ℕ) : xsColFn i x = x - 1 := by
  simp [xsColFn, hi]

@[simp]
theorem xsColFn_odd {i : ℕ} (hi : i % 2 = 1) (x : ℕ) : xsColFn i x = x + 1 := by
  simp [xsColFn, show i % 2 ≠ 0 by omega]

/-- Column-length shift for $X_S^{-1}$ and $Y_S$: adds `1` at even `0`-based indices and subtracts
`1` at odd `0`-based indices. -/
def xsInvColFn (i x : ℕ) : ℕ :=
  if i % 2 = 0 then x + 1 else x - 1

theorem xsInvColFn_def (i x : ℕ) :
    xsInvColFn i x = if i % 2 = 0 then x + 1 else x - 1 := rfl

@[simp]
theorem xsInvColFn_even {i : ℕ} (hi : i % 2 = 0) (x : ℕ) : xsInvColFn i x = x + 1 := by
  simp [xsInvColFn, hi]

@[simp]
theorem xsInvColFn_odd {i : ℕ} (hi : i % 2 = 1) (x : ℕ) : xsInvColFn i x = x - 1 := by
  simp [xsInvColFn, show i % 2 ≠ 0 by omega]

/-- Default-0 indexing of `S.mapIdx xsColFn` within bounds. -/
theorem getD_mapIdx_xsColFn {S : List ℕ} {i : ℕ} (hi : i < S.length) :
    (S.mapIdx xsColFn).getD i 0 = xsColFn i S[i] := by
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_mapIdx]; exact hi), List.getElem_mapIdx]

/-- Default-0 indexing of `S.mapIdx xsColFn` out of bounds. -/
theorem getD_mapIdx_xsColFn_ge {S : List ℕ} {i : ℕ} (hi : S.length ≤ i) :
    (S.mapIdx xsColFn).getD i 0 = 0 :=
  List.getD_eq_default _ _ (by simp only [List.length_mapIdx]; exact hi)

/-- Default-0 indexing of `S.mapIdx xsInvColFn` within bounds. -/
theorem getD_mapIdx_xsInvColFn {S : List ℕ} {i : ℕ} (hi : i < S.length) :
    (S.mapIdx xsInvColFn).getD i 0 = xsInvColFn i S[i] := by
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_mapIdx]; exact hi), List.getElem_mapIdx]

/-- Default-0 indexing of `S.mapIdx xsInvColFn` out of bounds. -/
theorem getD_mapIdx_xsInvColFn_ge {S : List ℕ} {i : ℕ} (hi : S.length ≤ i) :
    (S.mapIdx xsInvColFn).getD i 0 = 0 :=
  List.getD_eq_default _ _ (by simp only [List.length_mapIdx]; exact hi)

/-- Sum of `S.mapIdx xsColFn` when all entries of `S` are positive. -/
theorem sum_mapIdx_xsColFn {S : List ℕ} (hpos : ∀ x ∈ S, 0 < x) :
    ((S.mapIdx xsColFn).sum : ℤ) = (S.sum : ℤ) - if S.length % 2 = 1 then 1 else 0 := by
  have haux : ∀ k : ℕ, ∀ L : List ℕ, (∀ x ∈ L, 0 < x) →
      ((L.mapIdx (fun i x ↦ xsColFn (k + i) x)).sum : ℤ) =
        (L.sum : ℤ) + if L.length % 2 = 0 then 0 else if k % 2 = 0 then -1 else 1 := by
    intro k L
    induction L generalizing k with
    | nil => intro _; simp
    | cons a t ih =>
      intro hL
      have ha : 0 < a := hL a List.mem_cons_self
      have ht := ih (k + 1) (fun x hx ↦ hL x (List.mem_cons_of_mem _ hx))
      simp only [List.mapIdx_cons, Nat.add_zero, List.sum_cons, List.length_cons, Nat.cast_add]
      have hshift : t.mapIdx (fun i x ↦ xsColFn (k + (i + 1)) x) =
          t.mapIdx (fun i x ↦ xsColFn (k + 1 + i) x) := by
        congr 1; funext i x; congr 1; omega
      rw [hshift, ht]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
        rcases Nat.mod_two_eq_zero_or_one t.length with htl | htl
      · have hk1 : (k + 1) % 2 = 1 := by omega
        have htl1 : (t.length + 1) % 2 = 1 := by omega
        rw [xsColFn_even hk, ite_eq_right (by omega : ¬ (t.length + 1) % 2 = 0),
          ite_eq_left hk, ite_eq_left htl]
        omega
      · have hk1 : (k + 1) % 2 = 1 := by omega
        have htl1 : (t.length + 1) % 2 = 0 := by omega
        rw [xsColFn_even hk, ite_eq_left htl1, ite_eq_right (by omega : ¬ t.length % 2 = 0),
          ite_eq_right (by omega : ¬ (k + 1) % 2 = 0)]
        omega
      · have hk1 : (k + 1) % 2 = 0 := by omega
        have htl1 : (t.length + 1) % 2 = 1 := by omega
        rw [xsColFn_odd hk, ite_eq_right (by omega : ¬ (t.length + 1) % 2 = 0),
          ite_eq_right (by omega : ¬ k % 2 = 0), ite_eq_left htl]
        omega
      · have hk1 : (k + 1) % 2 = 0 := by omega
        have htl1 : (t.length + 1) % 2 = 0 := by omega
        rw [xsColFn_odd hk, ite_eq_left htl1, ite_eq_right (by omega : ¬ t.length % 2 = 0),
          ite_eq_left hk1]
        omega
  have h0 := haux 0 S hpos
  simp only [Nat.zero_add, Nat.zero_mod, ↓reduceIte] at h0
  change ((S.mapIdx xsColFn).sum : ℤ) =
      (S.sum : ℤ) + if S.length % 2 = 0 then 0 else -1 at h0
  rcases Nat.mod_two_eq_zero_or_one S.length with hs | hs
  · rw [ite_eq_left hs] at h0
    rw [ite_eq_right (by omega : ¬ S.length % 2 = 1)]
    omega
  · rw [ite_eq_right (by omega : ¬ S.length % 2 = 0)] at h0
    rw [ite_eq_left hs]
    omega

/-- Sum of `S.mapIdx xsInvColFn` when every odd-indexed entry of `S` is at least `1`. -/
theorem sum_mapIdx_xsInvColFn {S : List ℕ}
    (hpos : ∀ (i : ℕ) (hi : i < S.length), i % 2 = 1 → 1 ≤ S[i]'hi) :
    ((S.mapIdx xsInvColFn).sum : ℤ) = (S.sum : ℤ) + if S.length % 2 = 1 then 1 else 0 := by
  have haux : ∀ k : ℕ, ∀ L : List ℕ,
      (∀ (i : ℕ) (hi : i < L.length), (k + i) % 2 = 1 → 1 ≤ L[i]'hi) →
      ((L.mapIdx (fun i x ↦ xsInvColFn (k + i) x)).sum : ℤ) =
        (L.sum : ℤ) + if L.length % 2 = 0 then 0 else if k % 2 = 0 then 1 else -1 := by
    intro k L
    induction L generalizing k with
    | nil => intro _; simp
    | cons a t ih =>
      intro hL
      have ht := ih (k + 1) (fun i hi hpar ↦ by
        have := hL (i + 1) (by simpa only [List.length_cons] using Nat.succ_lt_succ hi)
          (by omega)
        simpa only [List.getElem_cons_succ] using this)
      simp only [List.mapIdx_cons, Nat.add_zero, List.sum_cons, List.length_cons, Nat.cast_add]
      have hshift : t.mapIdx (fun i x ↦ xsInvColFn (k + (i + 1)) x) =
          t.mapIdx (fun i x ↦ xsInvColFn (k + 1 + i) x) := by
        congr 1; funext i x; congr 1; omega
      rw [hshift, ht]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
        rcases Nat.mod_two_eq_zero_or_one t.length with htl | htl
      · have htl1 : (t.length + 1) % 2 = 1 := by omega
        rw [xsInvColFn_even hk, ite_eq_right (by omega : ¬ (t.length + 1) % 2 = 0),
          ite_eq_left hk, ite_eq_left htl]
        omega
      · have hk1 : (k + 1) % 2 = 1 := by omega
        have htl1 : (t.length + 1) % 2 = 0 := by omega
        rw [xsInvColFn_even hk, ite_eq_left htl1, ite_eq_right (by omega : ¬ t.length % 2 = 0),
          ite_eq_right (by omega : ¬ (k + 1) % 2 = 0)]
        omega
      · have ha : 1 ≤ a := by
          have := hL 0 (by simp) (by simpa only [Nat.add_zero] using hk)
          simpa only [List.getElem_cons_zero] using this
        have htl1 : (t.length + 1) % 2 = 1 := by omega
        rw [xsInvColFn_odd hk, ite_eq_right (by omega : ¬ (t.length + 1) % 2 = 0),
          ite_eq_right (by omega : ¬ k % 2 = 0), ite_eq_left htl]
        omega
      · have ha : 1 ≤ a := by
          have := hL 0 (by simp) (by simpa only [Nat.add_zero] using hk)
          simpa only [List.getElem_cons_zero] using this
        have hk1 : (k + 1) % 2 = 0 := by omega
        have htl1 : (t.length + 1) % 2 = 0 := by omega
        rw [xsInvColFn_odd hk, ite_eq_left htl1, ite_eq_right (by omega : ¬ t.length % 2 = 0),
          ite_eq_left hk1]
        omega
  have h0 := haux 0 S (fun i hi hp ↦ hpos i hi (by simpa only [Nat.zero_add] using hp))
  simp only [Nat.zero_add, Nat.zero_mod, ↓reduceIte] at h0
  rcases Nat.mod_two_eq_zero_or_one S.length with hs | hs
  · rw [ite_eq_left hs] at h0
    rw [ite_eq_right (by omega : ¬ S.length % 2 = 1)]
    omega
  · rw [ite_eq_right (by omega : ¬ S.length % 2 = 0)] at h0
    rw [ite_eq_left hs]
    omega

/-! ### 2. Positive filtering and strict decreasingness under column shifts -/

/-- Filtering positive entries from a list of `ℕ` preserves its sum. -/
theorem sum_filter_pos_eq_sum (L : List ℕ) : (L.filter (0 < ·)).sum = L.sum := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [ih]
    · simp [ha, ih]

/-- A strictly decreasing list `S` either has all positive elements or equals `pr ++ [0]` for a
strictly positive prefix `pr`. -/
theorem filter_pos_of_pairwise_gt {S : List ℕ} (h : S.Pairwise (· > ·)) :
    S.filter (0 < ·) = S ∨ ∃ pr, S = pr ++ [0] ∧ ∀ x ∈ pr, 0 < x := by
  induction S with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · right
      have ht0 : t = [] := by
        cases ht : t with
        | nil => rfl
        | cons b u =>
          have hgt := (List.pairwise_cons.mp h).1 b (by rw [ht]; exact List.mem_cons_self)
          omega
      subst ht0
      exact ⟨[], rfl, by simp⟩
    · rcases ih (List.pairwise_cons.mp h).2 with ht | ⟨pr, rfl, hpr⟩
      · left; simp [ha, ht]
      · right
        refine ⟨a :: pr, rfl, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ha
        · exact hpr x hx

/-- Filtering positive elements drops a trailing `0` after a positive prefix `pr`. -/
theorem filter_pos_prefix_eq {pr : List ℕ} (hpr : ∀ x ∈ pr, 0 < x) :
    (pr ++ [0]).filter (0 < ·) = pr := by
  rw [List.filter_append, List.filter_eq_self.mpr (fun x hx ↦ decide_eq_true (hpr x hx))]
  simp

/-- Default-0 indexing of `S.filter (0 < ·)` agrees with `S.getD j 0` when `S` is strictly
decreasing. -/
theorem getD_filter_pos_of_pairwise_gt {S : List ℕ} (h : S.Pairwise (· > ·)) (j : ℕ) :
    (S.filter (0 < ·)).getD j 0 = S.getD j 0 := by
  rcases filter_pos_of_pairwise_gt h with h1 | ⟨pr, rfl, hpr⟩
  · rw [h1]
  · rw [filter_pos_prefix_eq hpr]
    rcases lt_or_ge j pr.length with hj | hj
    · rw [List.getD_eq_getElem pr 0 hj, List.getD_eq_getElem (pr ++ [0]) 0 (by simp; omega),
        List.getElem_append_left hj]
    · rcases eq_or_lt_of_le hj with rfl | hgt
      · rw [List.getD_eq_default pr 0 le_rfl, List.getD_eq_getElem (pr ++ [0]) 0 (by simp),
          List.getElem_append_right le_rfl]
        simp
      · rw [List.getD_eq_default pr 0 hj, List.getD_eq_default (pr ++ [0]) 0 (by simp; omega)]

/-- `xsColFn` preserves strict decreasingness when every `(2 * p, 2 * p + 1)` drop is at least
`4`. -/
theorem xsColFn_pairwise_gt {S : List ℕ} (hgt : S.Pairwise (· > ·))
    (hgap4 : ∀ p : ℕ, 2 * p + 1 < S.length → 4 ≤ S.getD (2 * p) 0 - S.getD (2 * p + 1) 0) :
    (S.mapIdx xsColFn).Pairwise (· > ·) := by
  apply pairwise_gt_of_succ_lt
  intro i hi
  have hiS : i + 1 < S.length := by simpa only [List.length_mapIdx] using hi
  have hlt := pairwise_gt_getD_lt hgt (show i < i + 1 by omega) hiS
  rw [List.getD_eq_getElem S 0 hiS, List.getD_eq_getElem S 0 (by omega)] at hlt
  simp only [List.getElem_mapIdx]
  rcases Nat.mod_two_eq_zero_or_one i with hev | hodd
  · obtain ⟨p, hp⟩ : ∃ p, i = 2 * p := ⟨i / 2, by omega⟩
    subst hp
    have h4 := hgap4 p hiS
    rw [List.getD_eq_getElem S 0 (by omega), List.getD_eq_getElem S 0 hiS] at h4
    rw [xsColFn_even hev, xsColFn_odd (by omega)]
    omega
  · rw [xsColFn_odd hodd, xsColFn_even (by omega)]
    omega

/-- `xsInvColFn` preserves strict decreasingness when every `(2 * p + 1, 2 * p + 2)` drop is at
least `4`. -/
theorem xsInvColFn_pairwise_gt {S : List ℕ} (hgt : S.Pairwise (· > ·))
    (hgap4 : ∀ p : ℕ, 2 * p + 2 < S.length → 4 ≤ S.getD (2 * p + 1) 0 - S.getD (2 * p + 2) 0) :
    (S.mapIdx xsInvColFn).Pairwise (· > ·) := by
  apply pairwise_gt_of_succ_lt
  intro i hi
  have hiS : i + 1 < S.length := by simpa only [List.length_mapIdx] using hi
  have hlt := pairwise_gt_getD_lt hgt (show i < i + 1 by omega) hiS
  rw [List.getD_eq_getElem S 0 hiS, List.getD_eq_getElem S 0 (by omega)] at hlt
  simp only [List.getElem_mapIdx]
  rcases Nat.mod_two_eq_zero_or_one i with hev | hodd
  · rw [xsInvColFn_even hev, xsInvColFn_odd (by omega)]
    omega
  · obtain ⟨p, hp⟩ : ∃ p, i = 2 * p + 1 := ⟨i / 2, by omega⟩
    subst hp
    have h4 := hgap4 p hiS
    rw [List.getD_eq_getElem S 0 (by omega), List.getD_eq_getElem S 0 hiS] at h4
    rw [xsInvColFn_odd hodd, xsInvColFn_even (by omega)]
    omega

/-! ### 3. Symbol-bit preservation and Young-diagram comparison helpers -/

/-- Single-column symbol contribution preservation from type $B_n$ to type $C_n$ under `xsColFn`
on an odd column height `S`. -/
theorem rcBits_xsCol_B_to_C (j S r : ℕ) (hS : Odd S) :
    rcTopBit .C (j + 1) (xsColFn j S) r = rcTopBit .B (j + 1) S r ∧
      rcBotBit .C (j + 1) (xsColFn j S) r = rcBotBit .B (j + 1) S r := by
  obtain ⟨k, rfl⟩ := hS
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · have hcB : colOffsetParity .B (j + 1) = 1 := by simp [colOffsetParity_B]; omega
    have hcC : colOffsetParity .C (j + 1) = 0 := by simp [colOffsetParity_C]; omega
    rw [rcTopBit_def, rcTopBit_def, rcBotBit_def, rcBotBit_def, xsColFn_even hj, hcB, hcC]
    constructor <;> split_ifs <;> omega
  · have hcB : colOffsetParity .B (j + 1) = 0 := by simp [colOffsetParity_B]; omega
    have hcC : colOffsetParity .C (j + 1) = 1 := by simp [colOffsetParity_C]; omega
    rw [rcTopBit_def, rcTopBit_def, rcBotBit_def, rcBotBit_def, xsColFn_odd hj, hcB, hcC]
    constructor <;> split_ifs <;> omega

/-- Single-column symbol contribution preservation from type $C_n$ to type $D_n$ under
`xsInvColFn` on an odd column height `S`. -/
theorem rcBits_xsInvCol_C_to_D (j S r : ℕ) (hS : Odd S) :
    rcTopBit .D (j + 1) (xsInvColFn j S) r = rcTopBit .C (j + 1) S r ∧
      rcBotBit .D (j + 1) (xsInvColFn j S) r = rcBotBit .C (j + 1) S r := by
  obtain ⟨k, rfl⟩ := hS
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · have hcC : colOffsetParity .C (j + 1) = 0 := by simp [colOffsetParity_C]; omega
    have hcD : colOffsetParity .D (j + 1) = 1 := by simp [colOffsetParity_D]; omega
    rw [rcTopBit_def, rcTopBit_def, rcBotBit_def, rcBotBit_def, xsInvColFn_even hj, hcC, hcD]
    constructor <;> split_ifs <;> omega
  · have hcC : colOffsetParity .C (j + 1) = 1 := by simp [colOffsetParity_C]; omega
    have hcD : colOffsetParity .D (j + 1) = 0 := by simp [colOffsetParity_D]; omega
    rw [rcTopBit_def, rcTopBit_def, rcBotBit_def, rcBotBit_def, xsInvColFn_odd hj, hcC, hcD]
    constructor <;> split_ifs <;> omega

/-- Column height `0` contributes `(0, 0)` in every series. -/
theorem rcBits_zero_height (g : ClassicalSeries) (i r : ℕ) :
    rcTopBit g i 0 r = 0 ∧ rcBotBit g i 0 r = 0 := by
  rw [rcTopBit_def, rcBotBit_def]
  split_ifs <;> omega

/-- Reverse-indexed equivalence of two symbols from matching column-sum decompositions over
`Finset.range`. -/
theorem symbolEquiv_of_closedSymbol_bits_eq {n₁ n₂ : ℕ} (g₁ g₂ : ClassicalSeries)
    {μ₁ : n₁.Partition} {μ₂ : n₂.Partition}
    (h1 : symbolOfSeries g₁ (μ₁.parts.sort (· ≥ ·)) = closedSymbol g₁ μ₁)
    (h2 : symbolOfSeries g₂ (μ₂.parts.sort (· ≥ ·)) = closedSymbol g₂ μ₂)
    (hsum : ∀ r : ℕ,
      ∑ j ∈ Finset.range ((μ₁.parts.sort (· ≥ ·)).getD 0 0),
        rcTopBit g₁ (j + 1) (conjRowLen μ₁ j) r =
          ∑ j ∈ Finset.range ((μ₂.parts.sort (· ≥ ·)).getD 0 0),
            rcTopBit g₂ (j + 1) (conjRowLen μ₂ j) r ∧
      ∑ j ∈ Finset.range ((μ₁.parts.sort (· ≥ ·)).getD 0 0),
        rcBotBit g₁ (j + 1) (conjRowLen μ₁ j) r =
          ∑ j ∈ Finset.range ((μ₂.parts.sort (· ≥ ·)).getD 0 0),
            rcBotBit g₂ (j + 1) (conjRowLen μ₂ j) r) :
    SymbolEquiv (symbolOfSeries g₁ (μ₁.parts.sort (· ≥ ·)))
      (symbolOfSeries g₂ (μ₂.parts.sort (· ≥ ·))) := by
  rw [symbolEquiv_iff_reverse_getD]
  intro r
  rw [h1, h2, (closedSymbol_reverse_getD g₁ μ₁ r).1, (closedSymbol_reverse_getD g₁ μ₁ r).2,
    (closedSymbol_reverse_getD g₂ μ₂ r).1, (closedSymbol_reverse_getD g₂ μ₂ r).2]
  exact hsum r

/-- Dual Young-diagram characterization of strict inequality with `conjRowLen`. -/
theorem lt_conjRowLen_iff_lt_getD {n : ℕ} (μ : n.Partition) (i j : ℕ) :
    i < conjRowLen μ j ↔ j < (μ.parts.sort (· ≥ ·)).getD i 0 := by
  have h1 : conjRowLen μ j = (YoungDiagram.ofPartition μ).colLen j := by
    rw [conjRowLen_def, ← YoungDiagram.rowLen_ofPartition, YoungDiagram.ofPartition_conjugate,
      YoungDiagram.rowLen_transpose]
  rw [h1, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.rowLen_ofPartition]

/-- Two partitions of `n` have identical `conjRowLen` if and only if they have the same `<` cuts
along every row. -/
theorem conjRowLen_eq_of_forall_getD_lt {n : ℕ} {μ₁ μ₂ : n.Partition}
    (h : ∀ i j : ℕ, j < (μ₁.parts.sort (· ≥ ·)).getD i 0 ↔ j < (μ₂.parts.sort (· ≥ ·)).getD i 0)
    (j : ℕ) : conjRowLen μ₁ j = conjRowLen μ₂ j := by
  have hparts_eq : ∀ i : ℕ,
      (μ₁.parts.sort (· ≥ ·)).getD i 0 = (μ₂.parts.sort (· ≥ ·)).getD i 0 := by
    intro i
    rcases lt_trichotomy ((μ₁.parts.sort (· ≥ ·)).getD i 0)
        ((μ₂.parts.sort (· ≥ ·)).getD i 0) with hlt | heq | hgt
    · exfalso
      have hbad := (h i ((μ₁.parts.sort (· ≥ ·)).getD i 0)).mpr hlt
      omega
    · exact heq
    · exfalso
      have hbad := (h i ((μ₂.parts.sort (· ≥ ·)).getD i 0)).mp hgt
      omega
  rw [conjRowLen_eq_card_filter_lt, conjRowLen_eq_card_filter_lt]
  have hsort_eq : μ₁.parts.sort (· ≥ ·) = μ₂.parts.sort (· ≥ ·) := by
    have hlen : (μ₁.parts.sort (· ≥ ·)).length = (μ₂.parts.sort (· ≥ ·)).length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm : (μ₂.parts.sort (· ≥ ·))[(μ₂.parts.sort (· ≥ ·)).length - 1]'(Nat.sub_lt
            (by omega) Nat.one_pos) ∈ μ₂.parts :=
          (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem _)
        have hpos := μ₂.parts_pos hm
        have he := hparts_eq ((μ₂.parts.sort (· ≥ ·)).length - 1)
        rw [List.getD_eq_default _ _ (by omega),
          List.getD_eq_getElem _ _ (Nat.sub_lt (by omega) Nat.one_pos)] at he
        omega
      · have hm : (μ₁.parts.sort (· ≥ ·))[(μ₁.parts.sort (· ≥ ·)).length - 1]'(Nat.sub_lt
            (by omega) Nat.one_pos) ∈ μ₁.parts :=
          (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem _)
        have hpos := μ₁.parts_pos hm
        have he := hparts_eq ((μ₁.parts.sort (· ≥ ·)).length - 1)
        rw [List.getD_eq_getElem _ _ (Nat.sub_lt (by omega) Nat.one_pos),
          List.getD_eq_default _ _ (by omega)] at he
        omega
    refine List.ext_getElem hlen fun i hi1 hi2 ↦ ?_
    have hi := hparts_eq i
    rwa [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at hi
  have hcoe : ((μ₁.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ) =
      ((μ₂.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ) :=
    congrArg (fun l : List ℕ ↦ (l : Multiset ℕ)) hsort_eq
  rw [Multiset.sort_eq, Multiset.sort_eq] at hcoe
  rw [hcoe]

end Papers.arxiv_1708_07084
