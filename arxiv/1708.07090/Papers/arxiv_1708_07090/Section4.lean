/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RepresentationTheory.NilpotentOrbit.Symbol.Blocks
public import PaperLib.RepresentationTheory.NilpotentOrbit.Symbol.Defs
public import PaperLib.RepresentationTheory.NilpotentOrbit.Symbol.Formula
public import PaperLib.RepresentationTheory.NilpotentOrbit.Symbol.Table
public import Mathlib.Algebra.Ring.NegOnePow

import Mathlib.Tactic.Linarith

/-!
# Section 4: Row-by-Row Formula, Equivalence, and Rigid Symbol Inequalities

Formalization of Section 4 (*Discussions*) of Bao Shou and Qiao Wu,
*Construction of the Symbol Invariant of Partition* (`arXiv:1708.07090v1`, lines 980–1106),
building on `PaperLib.RepresentationTheory.NilpotentOrbit.Symbol.{Defs,Blocks,Table,Formula}`.

## Main declarations

- **Repaired row-by-row symbol formula (Proposition 9, Section 4 table)**:
  - `Papers.arxiv_1708_07090.fbcdPiRepaired`,
    `Papers.arxiv_1708_07090.fbcdPiRepaired_eq_neg_mul_negOnePow`
  - `Papers.arxiv_1708_07090.fbcdProjTop`,
    `Papers.arxiv_1708_07090.fbcdProjBot`,
    `Papers.arxiv_1708_07090.fbcdDeltaTopRepaired`,
    `Papers.arxiv_1708_07090.fbcdDeltaBotRepaired`,
    `Papers.arxiv_1708_07090.fbcdRowLen`
  - `Papers.arxiv_1708_07090.fbcdColTermRepaired`,
    `Papers.arxiv_1708_07090.fbcdSymbolRepaired`
  - `Papers.arxiv_1708_07090.fbcdColTermRepaired_row_odd_even`,
    `Papers.arxiv_1708_07090.fbcdColTermRepaired_row_even_odd`,
    `Papers.arxiv_1708_07090.fbcdColTermRepaired_row_even_even`,
    `Papers.arxiv_1708_07090.fbcdColTermRepaired_row_odd_odd`
  - `Papers.arxiv_1708_07090.fbcdColTermRepaired_eq_tableColTerm`,
    `Papers.arxiv_1708_07090.fbcdSymbolRepaired_eq_tableSymbol`
  - `Papers.arxiv_1708_07090.prop_Fbcd_repaired_B`,
    `Papers.arxiv_1708_07090.prop_Fbcd_repaired_C`,
    `Papers.arxiv_1708_07090.prop_Fbcd_repaired_D`,
    `Papers.arxiv_1708_07090.prop_Fbcd_repaired`
- **Pair-block decomposition and equivalence of the two closed formulas (Proposition 10)**:
  - `Papers.arxiv_1708_07090.pair_even_rows_tableColTerm_eq`,
    `Papers.arxiv_1708_07090.pair_odd_rows_tableColTerm_eq`,
    `Papers.arxiv_1708_07090.pair_even_rows_fbcdColTermRepaired_eq`,
    `Papers.arxiv_1708_07090.pair_odd_rows_fbcdColTermRepaired_eq`
  - `Papers.arxiv_1708_07090.prop_Dual_equivalence_B_of_isEvenPartEvenMult`,
    `Papers.arxiv_1708_07090.prop_Dual_equivalence_B`,
    `Papers.arxiv_1708_07090.prop_Dual_equivalence_C_of_isOddPartEvenMult`,
    `Papers.arxiv_1708_07090.prop_Dual_equivalence_C`,
    `Papers.arxiv_1708_07090.prop_Dual_equivalence_D_of_isEvenPartEvenMult`,
    `Papers.arxiv_1708_07090.prop_Dual_equivalence_D`
- **Rigid symbol row inequalities (Proposition 11, repaired)**:
  - `Papers.arxiv_1708_07090.prop_Dual_inequalities_B`,
    `Papers.arxiv_1708_07090.prop_Dual_inequalities_D`,
    `Papers.arxiv_1708_07090.prop_Dual_inequalities_C_odd_rows`,
    `Papers.arxiv_1708_07090.prop_Dual_inequalities_C_even_rows`

## Source correspondence

- `Construction_of_the_Symbol_Invariant_of_Patition.tex`
  (Section 4, lines 980–1106):
  - Proposition 9 & Eq. (4.1) (lines 982–1000) & Section 4 table (lines 1004–1016) ↔
    `fbcdPiRepaired`, `fbcdProjTop`, `fbcdProjBot`, `fbcdDeltaTopRepaired`,
    `fbcdDeltaBotRepaired`, `fbcdColTermRepaired`, `fbcdSymbolRepaired`,
    `fbcdColTermRepaired_eq_tableColTerm`, `fbcdSymbolRepaired_eq_tableSymbol`, and
    `prop_Fbcd_repaired_{B,C,D}` / `prop_Fbcd_repaired`.
  - Proposition 10 (lines 1022–1024, Remark line 1080) & pair-block proof (lines 1029–1075) ↔
    `pair_even_rows_tableColTerm_eq`, `pair_odd_rows_tableColTerm_eq`, and
    `prop_Dual_equivalence_{B,C,D}`.
  - Proposition 11 (lines 1086–1104) ↔
    `prop_Dual_inequalities_B`, `prop_Dual_inequalities_D`,
    `prop_Dual_inequalities_C_odd_rows`, `prop_Dual_inequalities_C_even_rows`.

## Formalization notes

- In Proposition 9 (lines 984–999), the sign selector requires an overall minus sign
  $\pi_i = -(-1)^{L(i)} (-1)^{i+1+t}$, the top/bottom widths require the $t$-shifted
  parity terms $(L + (1 + (-1)^{i+1+t})/2)/2$ and $(L - (1 + (-1)^{i+t})/2)/2$, and the
  shape parameter $l$ is governed by $L(1)$ rather than the largest part $m$.
- In the odd-row pair calculation of the Proposition 10 proof (lines 1054–1065), the bottom-row
  width is $b = (L(k+1) - 1)/2$ rather than $b + 1$.
- In the Proposition 11 inequalities (line 1092), type $B_n$ ($t = -1$) satisfies
  $\alpha_{i+1} \le \beta_i$ ($0 \le i < M - 1$) together with $\alpha_0 = 0$ (0-indexed),
  and type $C_n$ satisfies $\beta_i \le \alpha_i$ when all transposed row lengths $L(j)$ are odd
  and $\alpha_i \le \beta_i$ when all $L(j)$ are even (matching the proof at line 1099).
-/

@[expose] public section

namespace Papers.arxiv_1708_07090

open Nat.Partition

/-! ### Internal helpers -/

private lemma zipAdd_zero_right {tl bl : ℕ} {top : List ℕ} (ht : top.length = tl) :
    ClassicalSymbol.zipAdd ⟨top, List.replicate bl 0⟩
        ⟨List.replicate tl 0, List.replicate bl 0⟩ =
      ⟨top, List.replicate bl 0⟩ := by
  ext1
  · apply List.ext_getElem
    · simp [ht]
    · intro i hi1 hi2
      simp only [ClassicalSymbol.zipAdd_top, List.getElem_zipWith, List.getElem_replicate]
      omega
  · apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [ClassicalSymbol.zipAdd_bot, List.getElem_zipWith, List.getElem_replicate]

private lemma zipAdd_zero_left {tl bl : ℕ} {bot : List ℕ} (hb : bot.length = bl) :
    ClassicalSymbol.zipAdd ⟨List.replicate tl 0, List.replicate bl 0⟩
        ⟨List.replicate tl 0, bot⟩ =
      ⟨List.replicate tl 0, bot⟩ := by
  ext1
  · apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [ClassicalSymbol.zipAdd_top, List.getElem_zipWith, List.getElem_replicate]
  · apply List.ext_getElem
    · simp [hb]
    · intro i hi1 hi2
      simp only [ClassicalSymbol.zipAdd_bot, List.getElem_zipWith, List.getElem_replicate]
      omega

private lemma zipAdd_block_top_zero_bot {tl bl w : ℕ} (hw : w ≤ tl) :
    ClassicalSymbol.zipAdd ⟨rightBlock tl 1 w 0, List.replicate bl 0⟩
        ⟨List.replicate tl 0, List.replicate bl 0⟩ =
      ⟨rightBlock tl 1 w 0, List.replicate bl 0⟩ :=
  zipAdd_zero_right (rightBlock_length (by omega))

private lemma zipAdd_zero_top_block_bot {tl bl w : ℕ} (hw : w ≤ bl) :
    ClassicalSymbol.zipAdd ⟨List.replicate tl 0, List.replicate bl 0⟩
        ⟨List.replicate tl 0, rightBlock bl 1 w 0⟩ =
      ⟨List.replicate tl 0, rightBlock bl 1 w 0⟩ :=
  zipAdd_zero_left (rightBlock_length (by omega))

/-! ### 1. Repaired row-by-row formula (`Fbcd`) and agreement with the Section 4 table -/

/-- Repaired sign selector $\pi_i = -(-1)^L (-1)^{i+1+t} \in \{1, -1\}$ in the row-by-row
symbol formula, selecting top-row contributions when `+1` and bottom-row contributions when
`-1`. -/
def fbcdPiRepaired (L i : ℕ) (t : ℤ) : ℤ :=
  if ((L : ℤ) + i + t) % 2 = 0 then 1 else -1

theorem fbcdPiRepaired_def (L i : ℕ) (t : ℤ) :
    fbcdPiRepaired L i t = if ((L : ℤ) + i + t) % 2 = 0 then 1 else -1 :=
  rfl

/-- `fbcdPiRepaired` takes values only in `{1, -1}`. -/
theorem fbcdPiRepaired_eq_one_or_neg_one (L i : ℕ) (t : ℤ) :
    fbcdPiRepaired L i t = 1 ∨ fbcdPiRepaired L i t = -1 := by
  rw [fbcdPiRepaired_def]
  split_ifs <;> simp

@[simp, grind =]
theorem fbcdPiRepaired_eq_one_iff (L i : ℕ) (t : ℤ) :
    fbcdPiRepaired L i t = 1 ↔ ((L : ℤ) + i + t) % 2 = 0 := by
  rw [fbcdPiRepaired_def]
  split_ifs with h <;> simp [h]

@[simp, grind =]
theorem fbcdPiRepaired_eq_neg_one_iff (L i : ℕ) (t : ℤ) :
    fbcdPiRepaired L i t = -1 ↔ ((L : ℤ) + i + t) % 2 ≠ 0 := by
  rw [fbcdPiRepaired_def]
  split_ifs with h <;> simp [h]

/-- Equivalence of `fbcdPiRepaired` with the explicit alternating product
$-(-1)^L (-1)^{i + 1 + t}$. -/
theorem fbcdPiRepaired_eq_neg_mul_negOnePow (L i : ℕ) (t : ℤ) :
    fbcdPiRepaired L i t =
      -((-1 : ℤ) ^ L * (Int.negOnePow ((i : ℤ) + 1 + t) : ℤ)) := by
  rw [fbcdPiRepaired_def]
  rcases Nat.even_or_odd L with hL | hL <;>
    rcases Int.even_or_odd ((i : ℤ) + 1 + t) with hit | hit
  · rw [hL.neg_one_pow, Int.negOnePow_even _ hit]
    obtain ⟨a, ha⟩ := hL
    obtain ⟨b, hb⟩ := hit
    rw [ite_eq_right (by omega)]
    norm_num
  · rw [hL.neg_one_pow, Int.negOnePow_odd _ hit]
    obtain ⟨a, ha⟩ := hL
    obtain ⟨b, hb⟩ := hit
    rw [ite_eq_left (by omega)]
    norm_num
  · rw [hL.neg_one_pow, Int.negOnePow_even _ hit]
    obtain ⟨a, ha⟩ := hL
    obtain ⟨b, hb⟩ := hit
    rw [ite_eq_left (by omega)]
    norm_num
  · rw [hL.neg_one_pow, Int.negOnePow_odd _ hit]
    obtain ⟨a, ha⟩ := hL
    obtain ⟨b, hb⟩ := hit
    rw [ite_eq_right (by omega)]
    norm_num

/-- Top-row projection indicator $P_i^T = (1 + \pi_i) / 2 \in \{0, 1\}$ in the repaired
row-by-row formula. -/
def fbcdProjTop (L i : ℕ) (t : ℤ) : ℕ :=
  if fbcdPiRepaired L i t = 1 then 1 else 0

theorem fbcdProjTop_def (L i : ℕ) (t : ℤ) :
    fbcdProjTop L i t = if fbcdPiRepaired L i t = 1 then 1 else 0 :=
  rfl

/-- Bottom-row projection indicator $P_i^B = (1 - \pi_i) / 2 \in \{0, 1\}$ in the repaired
row-by-row formula. -/
def fbcdProjBot (L i : ℕ) (t : ℤ) : ℕ :=
  if fbcdPiRepaired L i t = -1 then 1 else 0

theorem fbcdProjBot_def (L i : ℕ) (t : ℤ) :
    fbcdProjBot L i t = if fbcdPiRepaired L i t = -1 then 1 else 0 :=
  rfl

/-- Integer expression `(fbcdProjTop L i t : ℤ) = (1 + fbcdPiRepaired L i t) / 2`. -/
theorem fbcdProjTop_cast_int (L i : ℕ) (t : ℤ) :
    (fbcdProjTop L i t : ℤ) = (1 + fbcdPiRepaired L i t) / 2 := by
  rw [fbcdProjTop_def]
  rcases fbcdPiRepaired_eq_one_or_neg_one L i t with h | h <;> simp [h]

/-- Integer expression `(fbcdProjBot L i t : ℤ) = (1 - fbcdPiRepaired L i t) / 2`. -/
theorem fbcdProjBot_cast_int (L i : ℕ) (t : ℤ) :
    (fbcdProjBot L i t : ℤ) = (1 - fbcdPiRepaired L i t) / 2 := by
  rw [fbcdProjBot_def]
  rcases fbcdPiRepaired_eq_one_or_neg_one L i t with h | h <;> simp [h]

/-- Complementary projection identity $P_i^T + P_i^B = 1$. -/
theorem fbcdProjTop_add_fbcdProjBot (L i : ℕ) (t : ℤ) :
    fbcdProjTop L i t + fbcdProjBot L i t = 1 := by
  rw [fbcdProjTop_def, fbcdProjBot_def]
  rcases fbcdPiRepaired_eq_one_or_neg_one L i t with h | h <;> simp [h]

@[simp, grind =]
theorem fbcdProjTop_eq_one_iff (L i : ℕ) (t : ℤ) :
    fbcdProjTop L i t = 1 ↔ ((L : ℤ) + i + t) % 2 = 0 := by
  simp only [fbcdProjTop_def, fbcdPiRepaired_eq_one_iff]
  split_ifs with h <;> simp [h]

@[simp, grind =]
theorem fbcdProjBot_eq_one_iff (L i : ℕ) (t : ℤ) :
    fbcdProjBot L i t = 1 ↔ ((L : ℤ) + i + t) % 2 ≠ 0 := by
  simp only [fbcdProjBot_def, fbcdPiRepaired_eq_neg_one_iff]
  split_ifs with h <;> simp [h]

@[simp, grind =]
theorem fbcdProjTop_eq_zero_iff (L i : ℕ) (t : ℤ) :
    fbcdProjTop L i t = 0 ↔ ((L : ℤ) + i + t) % 2 ≠ 0 := by
  simp only [fbcdProjTop_def, fbcdPiRepaired_eq_one_iff]
  split_ifs with h <;> simp [h]

@[simp, grind =]
theorem fbcdProjBot_eq_zero_iff (L i : ℕ) (t : ℤ) :
    fbcdProjBot L i t = 0 ↔ ((L : ℤ) + i + t) % 2 = 0 := by
  simp only [fbcdProjBot_def, fbcdPiRepaired_eq_neg_one_iff]
  split_ifs with h <;> simp_all

/-- Repaired top-row block width $\Delta_i^T = \frac{1}{2}(L + \frac{1 + (-1)^{i+1+t}}{2})$
(matching `(L + 1) / 2` when `i + t + 1` is even and `L / 2` when `i + t + 1` is odd). -/
def fbcdDeltaTopRepaired (L i : ℕ) (t : ℤ) : ℕ :=
  if ((i : ℤ) + 1 + t) % 2 = 0 then (L + 1) / 2 else L / 2

theorem fbcdDeltaTopRepaired_def (L i : ℕ) (t : ℤ) :
    fbcdDeltaTopRepaired L i t =
      if ((i : ℤ) + 1 + t) % 2 = 0 then (L + 1) / 2 else L / 2 :=
  rfl

/-- Repaired bottom-row block width $\Delta_i^B = \frac{1}{2}(L - \frac{1 + (-1)^{i+t}}{2})$
(matching `(L - 1) / 2` when `i + t` is even and `L / 2` when `i + t` is odd). -/
def fbcdDeltaBotRepaired (L i : ℕ) (t : ℤ) : ℕ :=
  if ((i : ℤ) + t) % 2 = 0 then (L - 1) / 2 else L / 2

theorem fbcdDeltaBotRepaired_def (L i : ℕ) (t : ℤ) :
    fbcdDeltaBotRepaired L i t =
      if ((i : ℤ) + t) % 2 = 0 then (L - 1) / 2 else L / 2 :=
  rfl

/-- Exact integer expression for `fbcdDeltaTopRepaired` in terms of `Int.negOnePow`. -/
theorem fbcdDeltaTopRepaired_cast_int (L i : ℕ) (t : ℤ) :
    (fbcdDeltaTopRepaired L i t : ℤ) =
      ((L : ℤ) + (1 + (Int.negOnePow ((i : ℤ) + 1 + t) : ℤ)) / 2) / 2 := by
  rw [fbcdDeltaTopRepaired_def]
  rcases Int.even_or_odd ((i : ℤ) + 1 + t) with hit | hit
  · rw [Int.negOnePow_even _ hit]
    obtain ⟨b, hb⟩ := hit
    rw [ite_eq_left (by omega)]
    norm_num
  · rw [Int.negOnePow_odd _ hit]
    obtain ⟨b, hb⟩ := hit
    rw [ite_eq_right (by omega)]
    norm_num

/-- Exact integer expression for `fbcdDeltaBotRepaired` in terms of `Int.negOnePow` whenever
`L` and `i + t` are not simultaneously `0` and even (in particular whenever `P_i^B = 1`). -/
theorem fbcdDeltaBotRepaired_cast_int {L i : ℕ} {t : ℤ} (hpos : 0 < L ∨ ((i : ℤ) + t) % 2 ≠ 0) :
    (fbcdDeltaBotRepaired L i t : ℤ) =
      ((L : ℤ) - (1 + (Int.negOnePow ((i : ℤ) + t) : ℤ)) / 2) / 2 := by
  rw [fbcdDeltaBotRepaired_def]
  rcases Int.even_or_odd ((i : ℤ) + t) with hit | hit
  · rw [Int.negOnePow_even _ hit]
    obtain ⟨b, hb⟩ := hit
    have hLpos : 0 < L := by omega
    rw [ite_eq_left (by omega)]
    norm_num
    omega
  · rw [Int.negOnePow_odd _ hit]
    obtain ⟨b, hb⟩ := hit
    rw [ite_eq_right (by omega)]
    norm_num

/-- Shape half-length parameter $l(r) = (r + (1 - (-1)^r) / 2) / 2$ determined by the
partition length $r = L(1)$. -/
def fbcdRowLen (r : ℕ) : ℕ :=
  (r + r % 2) / 2

theorem fbcdRowLen_def (r : ℕ) : fbcdRowLen r = (r + r % 2) / 2 :=
  rfl

/-- `fbcdRowLen r` equals `(r + 1) / 2` and `(r + (1 - (-1)^r) / 2) / 2`. -/
theorem fbcdRowLen_eq_add_one_div_two (r : ℕ) :
    fbcdRowLen r = (r + 1) / 2 ∧
      (fbcdRowLen r : ℤ) = ((r : ℤ) + (1 - (-1 : ℤ) ^ r) / 2) / 2 := by
  rw [fbcdRowLen_def]
  rcases Nat.even_or_odd r with hr | hr
  · rw [hr.neg_one_pow]
    obtain ⟨k, rfl⟩ := hr
    omega
  · rw [hr.neg_one_pow]
    obtain ⟨k, rfl⟩ := hr
    omega

/-- Single-column contribution of the repaired row-by-row formula (`Fbcd`), combining the
top-row block of width `fbcdProjTop L i t * fbcdDeltaTopRepaired L i t` and the bottom-row
block of width `fbcdProjBot L i t * fbcdDeltaBotRepaired L i t` in shape `(tl, bl)`. -/
def fbcdColTermRepaired (tl bl L i : ℕ) (t : ℤ) : ClassicalSymbol :=
  ClassicalSymbol.zipAdd
    ⟨rightBlock tl 1 (fbcdProjTop L i t * fbcdDeltaTopRepaired L i t) 0, List.replicate bl 0⟩
    ⟨List.replicate tl 0, rightBlock bl 1 (fbcdProjBot L i t * fbcdDeltaBotRepaired L i t) 0⟩

theorem fbcdColTermRepaired_def (tl bl L i : ℕ) (t : ℤ) :
    fbcdColTermRepaired tl bl L i t =
      ClassicalSymbol.zipAdd
        ⟨rightBlock tl 1 (fbcdProjTop L i t * fbcdDeltaTopRepaired L i t) 0, List.replicate bl 0⟩
        ⟨List.replicate tl 0, rightBlock bl 1 (fbcdProjBot L i t * fbcdDeltaBotRepaired L i t) 0⟩ :=
  rfl

@[simp, grind =]
theorem fbcdColTermRepaired_top_length (tl bl L i : ℕ) (t : ℤ) (hL : (L + 1) / 2 ≤ tl) :
    (fbcdColTermRepaired tl bl L i t).top.length = tl := by
  rw [fbcdColTermRepaired_def, ClassicalSymbol.zipAdd_top, List.length_zipWith,
    List.length_replicate]
  have hw : fbcdProjTop L i t * fbcdDeltaTopRepaired L i t ≤ tl := by
    rw [fbcdProjTop_def, fbcdDeltaTopRepaired_def]
    split_ifs <;> omega
  rw [rightBlock_length (by omega), min_self]

@[simp, grind =]
theorem fbcdColTermRepaired_bot_length (tl bl L i : ℕ) (t : ℤ) (hL : L / 2 ≤ bl) :
    (fbcdColTermRepaired tl bl L i t).bot.length = bl := by
  rw [fbcdColTermRepaired_def, ClassicalSymbol.zipAdd_bot, List.length_zipWith,
    List.length_replicate]
  have hw : fbcdProjBot L i t * fbcdDeltaBotRepaired L i t ≤ bl := by
    rw [fbcdProjBot_def, fbcdDeltaBotRepaired_def]
    split_ifs <;> omega
  rw [rightBlock_length (by omega), min_self]

/-- Row 1 of the Section 4 table: when `L` is odd and `i + t + 1` is even,
`fbcdColTermRepaired` adds `(L + 1) / 2` ones to the right end of the top row. -/
theorem fbcdColTermRepaired_row_odd_even {tl bl L i : ℕ} {t : ℤ}
    (hL : L % 2 = 1) (hit : ((i : ℤ) + t + 1) % 2 = 0) (htl : (L + 1) / 2 ≤ tl) :
    fbcdColTermRepaired tl bl L i t =
      ⟨rightBlock tl 1 ((L + 1) / 2) 0, List.replicate bl 0⟩ := by
  have htop : fbcdProjTop L i t = 1 := (fbcdProjTop_eq_one_iff L i t).mpr (by omega)
  have hbot : fbcdProjBot L i t = 0 := (fbcdProjBot_eq_zero_iff L i t).mpr (by omega)
  have hdt : fbcdDeltaTopRepaired L i t = (L + 1) / 2 := by
    rw [fbcdDeltaTopRepaired_def, ite_eq_left (by omega)]
  rw [fbcdColTermRepaired_def, htop, hbot, hdt, Nat.one_mul, Nat.zero_mul,
    rightBlock_zero_width bl 1 0 (Nat.zero_le bl)]
  exact zipAdd_block_top_zero_bot htl

/-- Row 2 of the Section 4 table: when `L` is even and `i + t + 1` is odd,
`fbcdColTermRepaired` adds `L / 2` ones to the right end of the top row. -/
theorem fbcdColTermRepaired_row_even_odd {tl bl L i : ℕ} {t : ℤ}
    (hL : L % 2 = 0) (hit : ((i : ℤ) + t + 1) % 2 ≠ 0) (htl : L / 2 ≤ tl) :
    fbcdColTermRepaired tl bl L i t =
      ⟨rightBlock tl 1 (L / 2) 0, List.replicate bl 0⟩ := by
  have htop : fbcdProjTop L i t = 1 := (fbcdProjTop_eq_one_iff L i t).mpr (by omega)
  have hbot : fbcdProjBot L i t = 0 := (fbcdProjBot_eq_zero_iff L i t).mpr (by omega)
  have hdt : fbcdDeltaTopRepaired L i t = L / 2 := by
    rw [fbcdDeltaTopRepaired_def, ite_eq_right (by omega)]
  rw [fbcdColTermRepaired_def, htop, hbot, hdt, Nat.one_mul, Nat.zero_mul,
    rightBlock_zero_width bl 1 0 (Nat.zero_le bl)]
  exact zipAdd_block_top_zero_bot htl

/-- Row 3 of the Section 4 table: when `L` is even and `i + t + 1` is even,
`fbcdColTermRepaired` adds `L / 2` ones to the right end of the bottom row. -/
theorem fbcdColTermRepaired_row_even_even {tl bl L i : ℕ} {t : ℤ}
    (hL : L % 2 = 0) (hit : ((i : ℤ) + t + 1) % 2 = 0) (hbl : L / 2 ≤ bl) :
    fbcdColTermRepaired tl bl L i t =
      ⟨List.replicate tl 0, rightBlock bl 1 (L / 2) 0⟩ := by
  have htop : fbcdProjTop L i t = 0 := (fbcdProjTop_eq_zero_iff L i t).mpr (by omega)
  have hbot : fbcdProjBot L i t = 1 := (fbcdProjBot_eq_one_iff L i t).mpr (by omega)
  have hdb : fbcdDeltaBotRepaired L i t = L / 2 := by
    rw [fbcdDeltaBotRepaired_def, ite_eq_right (by omega)]
  rw [fbcdColTermRepaired_def, htop, hbot, hdb, Nat.zero_mul, Nat.one_mul,
    rightBlock_zero_width tl 1 0 (Nat.zero_le tl)]
  exact zipAdd_zero_top_block_bot hbl

/-- Row 4 of the Section 4 table: when `L` is odd and `i + t + 1` is odd,
`fbcdColTermRepaired` adds `(L - 1) / 2` ones to the right end of the bottom row. -/
theorem fbcdColTermRepaired_row_odd_odd {tl bl L i : ℕ} {t : ℤ}
    (hL : L % 2 = 1) (hit : ((i : ℤ) + t + 1) % 2 ≠ 0) (hbl : (L - 1) / 2 ≤ bl) :
    fbcdColTermRepaired tl bl L i t =
      ⟨List.replicate tl 0, rightBlock bl 1 ((L - 1) / 2) 0⟩ := by
  have htop : fbcdProjTop L i t = 0 := (fbcdProjTop_eq_zero_iff L i t).mpr (by omega)
  have hbot : fbcdProjBot L i t = 1 := (fbcdProjBot_eq_one_iff L i t).mpr (by omega)
  have hdb : fbcdDeltaBotRepaired L i t = (L - 1) / 2 := by
    rw [fbcdDeltaBotRepaired_def, ite_eq_left (by omega)]
  rw [fbcdColTermRepaired_def, htop, hbot, hdb, Nat.zero_mul, Nat.one_mul,
    rightBlock_zero_width tl 1 0 (Nat.zero_le tl)]
  exact zipAdd_zero_top_block_bot hbl

/-- Exact agreement between `fbcdColTermRepaired` and `tableColTerm` across all four rows of
the Section 4 table. -/
theorem fbcdColTermRepaired_eq_tableColTerm {tl bl L i : ℕ} {t : ℤ}
    (htl : (L + 1) / 2 ≤ tl) (hbl : L / 2 ≤ bl) :
    fbcdColTermRepaired tl bl L i t = tableColTerm tl bl L i t := by
  rw [tableColTerm_def]
  by_cases hit : ((i : ℤ) + t + 1) % 2 = 0 <;> rcases Nat.mod_two_eq_zero_or_one L with hL | hL
  · rw [ite_eq_left hit, ite_eq_right (by omega : L % 2 ≠ 1)]
    exact fbcdColTermRepaired_row_even_even hL hit hbl
  · rw [ite_eq_left hit, ite_eq_left hL]
    exact fbcdColTermRepaired_row_odd_even hL hit htl
  · rw [ite_eq_right hit, ite_eq_right (by omega : L % 2 ≠ 1)]
    exact fbcdColTermRepaired_row_even_odd hL hit (by omega)
  · rw [ite_eq_right hit, ite_eq_left hL]
    exact fbcdColTermRepaired_row_odd_odd hL hit (by omega)

/-- Sum over `1 ≤ i ≤ m` of the repaired row-by-row column contributions (`Fbcd` / `FbFb`)
of shape `(tl, bl)` and type offset `t`. -/
def fbcdSymbolRepaired (tl bl : ℕ) (t : ℤ) (tailCount : ℕ → ℕ) (m : ℕ) : ClassicalSymbol :=
  ClassicalSymbol.sumList tl bl
    ((List.range' 1 m).map fun i ↦ fbcdColTermRepaired tl bl (tailCount i) i t)

theorem fbcdSymbolRepaired_def (tl bl : ℕ) (t : ℤ) (tailCount : ℕ → ℕ) (m : ℕ) :
    fbcdSymbolRepaired tl bl t tailCount m =
      ClassicalSymbol.sumList tl bl
        ((List.range' 1 m).map fun i ↦ fbcdColTermRepaired tl bl (tailCount i) i t) :=
  rfl

@[simp, grind =]
theorem fbcdSymbolRepaired_zero (tl bl : ℕ) (t : ℤ) (tailCount : ℕ → ℕ) :
    fbcdSymbolRepaired tl bl t tailCount 0 = ClassicalSymbol.zeroShape tl bl := by
  simp [fbcdSymbolRepaired_def]

@[simp, grind =]
theorem fbcdSymbolRepaired_top_length (tl bl : ℕ) (t : ℤ) (tailCount : ℕ → ℕ) (m : ℕ)
    (hm : ∀ i ∈ List.range' 1 m, (tailCount i + 1) / 2 ≤ tl) :
    (fbcdSymbolRepaired tl bl t tailCount m).top.length = tl := by
  rw [fbcdSymbolRepaired_def]
  refine ClassicalSymbol.sumList_top_length tl bl _ fun x hx ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact fbcdColTermRepaired_top_length tl bl (tailCount i) i t (hm i hi)

@[simp, grind =]
theorem fbcdSymbolRepaired_bot_length (tl bl : ℕ) (t : ℤ) (tailCount : ℕ → ℕ) (m : ℕ)
    (hm : ∀ i ∈ List.range' 1 m, tailCount i / 2 ≤ bl) :
    (fbcdSymbolRepaired tl bl t tailCount m).bot.length = bl := by
  rw [fbcdSymbolRepaired_def]
  refine ClassicalSymbol.sumList_bot_length tl bl _ fun x hx ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact fbcdColTermRepaired_bot_length tl bl (tailCount i) i t (hm i hi)

/-- Equivalence between `fbcdSymbolRepaired` and `tableSymbol` whenever each column width lies
within the symbol shape `(tl, bl)`. -/
theorem fbcdSymbolRepaired_eq_tableSymbol (tl bl : ℕ) (t : ℤ) (tailCount : ℕ → ℕ) (m : ℕ)
    (hm : ∀ i ∈ List.range' 1 m, (tailCount i + 1) / 2 ≤ tl ∧ tailCount i / 2 ≤ bl) :
    fbcdSymbolRepaired tl bl t tailCount m = tableSymbol tl bl t tailCount m := by
  rw [fbcdSymbolRepaired_def, tableSymbol_def]
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  exact fbcdColTermRepaired_eq_tableColTerm (hm i hi).1 (hm i hi).2

private lemma mem_range'_one_ge_s4 {i m : ℕ} (hi : i ∈ List.range' 1 m) : 1 ≤ i := by
  obtain ⟨k, _, rfl⟩ := List.mem_range'.mp hi
  omega

/-- Repaired row-by-row formula (`Fbcd`) in type $B_n$ (`t = -1`): for any orthogonal
partition `ν` of `2 * n + 1` and `m` at least the largest part of `ν`, `ν.classicalSymbolB`
equals `fbcdSymbolRepaired` with shape `((ν.partTailCount 1 + 1) / 2, (ν.partTailCount 1 - 1) / 2)`
determined by `L(1)`. -/
theorem prop_Fbcd_repaired_B {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsEvenPartEvenMult)
    {m : ℕ} (hm : (ν.parts.sort (· ≥ ·)).getD 0 0 ≤ m) :
    classicalSymbolB ν =
      fbcdSymbolRepaired ((partTailCount ν 1 + 1) / 2) ((partTailCount ν 1 - 1) / 2) (-1)
        (partTailCount ν) m := by
  obtain ⟨r, hr⟩ := odd_partTailCount_one_of_isEvenPartEvenMult hν
  rw [classicalSymbolB_eq_tableSymbol hν hm, fbcdSymbolRepaired_eq_tableSymbol]
  intro i hi
  have hi1 := mem_range'_one_ge_s4 hi
  have hanti := partTailCount_anti ν hi1
  omega

/-- Repaired row-by-row formula (`Fbcd`) in type $C_n$ (`t = 0`): for any symplectic
partition `μ` of `2 * n` and `m` at least the largest part of `μ`, `μ.classicalSymbolC` equals
`fbcdSymbolRepaired` with equal row lengths `(μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2`
determined by `L(1)`. -/
theorem prop_Fbcd_repaired_C {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsOddPartEvenMult)
    {m : ℕ} (hm : (μ.parts.sort (· ≥ ·)).getD 0 0 ≤ m) :
    classicalSymbolC μ =
      fbcdSymbolRepaired ((partTailCount μ 1 + partTailCount μ 1 % 2) / 2)
        ((partTailCount μ 1 + partTailCount μ 1 % 2) / 2) 0 (partTailCount μ) m := by
  rw [classicalSymbolC_eq_tableSymbol hμ hm, fbcdSymbolRepaired_eq_tableSymbol]
  intro i hi
  have hi1 := mem_range'_one_ge_s4 hi
  have hanti := partTailCount_anti μ hi1
  omega

/-- Repaired row-by-row formula (`Fbcd`) in type $D_n$ (`t = 1`): for any orthogonal
partition `μ` of `2 * n` and `m` at least the largest part of `μ`, `μ.classicalSymbolD` equals
`fbcdSymbolRepaired` with shape `(μ.partTailCount 1 / 2, μ.partTailCount 1 / 2 + 1)`
determined by `L(1)`. -/
theorem prop_Fbcd_repaired_D {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsEvenPartEvenMult)
    {m : ℕ} (hm : (μ.parts.sort (· ≥ ·)).getD 0 0 ≤ m) :
    classicalSymbolD μ =
      fbcdSymbolRepaired (partTailCount μ 1 / 2) (partTailCount μ 1 / 2 + 1) 1
        (partTailCount μ) m := by
  obtain ⟨r, hr⟩ := even_partTailCount_one_of_isEvenPartEvenMult hμ
  rw [classicalSymbolD_eq_tableSymbol hμ hm, fbcdSymbolRepaired_eq_tableSymbol]
  intro i hi
  have hi1 := mem_range'_one_ge_s4 hi
  have hanti := partTailCount_anti μ hi1
  omega

private lemma prop_Fbcd_repaired_B_of_eq {N n : ℕ} (hN : N = 2 * n + 1) (μ : N.Partition)
    (hμ : μ.IsEvenPartEvenMult) {tl bl m : ℕ}
    (htl : tl = fbcdRowLen (partTailCount μ 1))
    (hbl : (bl : ℤ) = (tl : ℤ) + (-1))
    (hm : (μ.parts.sort (· ≥ ·)).getD 0 0 ≤ m) :
    symbolOfList (μ.parts.sort (· ≥ ·)) =
      fbcdSymbolRepaired tl bl (-1) (partTailCount μ) m := by
  subst hN
  obtain ⟨r, hr⟩ := odd_partTailCount_one_of_isEvenPartEvenMult hμ
  have htl' : tl = (partTailCount μ 1 + 1) / 2 := by
    rw [htl, fbcdRowLen_def]
    omega
  have hbl' : bl = (partTailCount μ 1 - 1) / 2 := by omega
  rw [← classicalSymbolB_def, htl', hbl']
  exact prop_Fbcd_repaired_B hμ hm

private lemma prop_Fbcd_repaired_C_of_eq {N n : ℕ} (hN : N = 2 * n) (μ : N.Partition)
    (hμ : μ.IsOddPartEvenMult) {tl bl m : ℕ}
    (htl : tl = fbcdRowLen (partTailCount μ 1))
    (hbl : (bl : ℤ) = (tl : ℤ) + 0)
    (hm : (μ.parts.sort (· ≥ ·)).getD 0 0 ≤ m) :
    symbolOfList (padEvenLength (μ.parts.sort (· ≥ ·))) =
      fbcdSymbolRepaired tl bl 0 (partTailCount μ) m := by
  subst hN
  have htl' : tl = (partTailCount μ 1 + partTailCount μ 1 % 2) / 2 := by
    rw [htl, fbcdRowLen_def]
  have hbl' : bl = tl := by omega
  rw [← classicalSymbolC_def, hbl', htl']
  exact prop_Fbcd_repaired_C hμ hm

private lemma prop_Fbcd_repaired_D_of_eq {N n : ℕ} (hN : N = 2 * n) (μ : N.Partition)
    (hμ : μ.IsEvenPartEvenMult) {tl bl m : ℕ}
    (htl : tl = fbcdRowLen (partTailCount μ 1))
    (hbl : (bl : ℤ) = (tl : ℤ) + 1)
    (hm : (μ.parts.sort (· ≥ ·)).getD 0 0 ≤ m) :
    symbolOfList (μ.parts.sort (· ≥ ·) ++ [0]) =
      fbcdSymbolRepaired tl bl 1 (partTailCount μ) m := by
  subst hN
  obtain ⟨r, hr⟩ := even_partTailCount_one_of_isEvenPartEvenMult hμ
  have htl' : tl = partTailCount μ 1 / 2 := by
    rw [htl, fbcdRowLen_def]
    omega
  have hbl' : bl = partTailCount μ 1 / 2 + 1 := by omega
  rw [← classicalSymbolD_def, htl', hbl']
  exact prop_Fbcd_repaired_D hμ hm

/-- Unified repaired row-by-row formula (`Fbcd`) across types $B_n$ (`t = -1`), $C_n$
(`t = 0`), and $D_n$ (`t = 1`) with shape `(l, l + t)` determined by
`l = fbcdRowLen (μ.partTailCount 1)`. -/
theorem prop_Fbcd_repaired {N : ℕ} {μ : N.Partition} {t : ℤ} {tl bl m : ℕ}
    (ht : (t = -1 ∧ Odd N ∧ μ.IsEvenPartEvenMult) ∨
      (t = 0 ∧ Even N ∧ μ.IsOddPartEvenMult) ∨
      (t = 1 ∧ Even N ∧ μ.IsEvenPartEvenMult))
    (htl : tl = fbcdRowLen (partTailCount μ 1))
    (hbl : (bl : ℤ) = (tl : ℤ) + t)
    (hm : (μ.parts.sort (· ≥ ·)).getD 0 0 ≤ m) :
    (if t = -1 then symbolOfList (μ.parts.sort (· ≥ ·))
     else if t = 0 then symbolOfList (padEvenLength (μ.parts.sort (· ≥ ·)))
     else symbolOfList (μ.parts.sort (· ≥ ·) ++ [0])) =
      fbcdSymbolRepaired tl bl t (partTailCount μ) m := by
  rcases ht with ⟨rfl, hNodd, hμ⟩ | ⟨rfl, hNeven, hμ⟩ | ⟨rfl, hNeven, hμ⟩
  · obtain ⟨n, hn⟩ := hNodd
    rw [ite_eq_left rfl]
    exact prop_Fbcd_repaired_B_of_eq (by omega : N = 2 * n + 1) μ hμ htl hbl hm
  · obtain ⟨n, hn⟩ := hNeven
    rw [ite_eq_right (by omega), ite_eq_left rfl]
    exact prop_Fbcd_repaired_C_of_eq (by omega : N = 2 * n) μ hμ htl hbl hm
  · obtain ⟨n, hn⟩ := hNeven
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact prop_Fbcd_repaired_D_of_eq (by omega : N = 2 * n) μ hμ htl hbl hm

/-! ### 2. Pair-block decomposition and equivalence of the closed formulas (Proposition 10) -/

/-- Even-row pair decomposition (`2^{2b} 1^{2c}` in the proof of the first proposition `Dual`,
lines 1029–1050): when `k + t + 1` is even, summing `tableColTerm` at column `k` (length
`2 * b + 2 * c`) and column `k + 1` (length `2 * b`) equals the `zipAdd` of the `2^{2b}`
rectangle `closedBlockPairTerm tl bl 1 b 0 0 false` and the `1^{2c}` block
`closedBlockPairTerm tl bl 0 0 b c false`. -/
theorem pair_even_rows_tableColTerm_eq {tl bl k b c : ℕ} {t : ℤ}
    (ht : ((k : ℤ) + t + 1) % 2 = 0) (htop : b ≤ tl) (hbot : b + c ≤ bl) :
    (tableColTerm tl bl (2 * b + 2 * c) k t).zipAdd
        (tableColTerm tl bl (2 * b) (k + 1) t) =
      (closedBlockPairTerm tl bl 1 b 0 0 false).zipAdd
        (closedBlockPairTerm tl bl 0 0 b c false) := by
  have ht1 : ¬ (((k + 1 : ℕ) : ℤ) + t + 1) % 2 = 0 := by omega
  have hev1 : (2 * b + 2 * c) % 2 ≠ 1 := by omega
  have hev2 : (2 * b) % 2 ≠ 1 := by omega
  rw [tableColTerm_def, tableColTerm_def, ite_eq_left ht, ite_eq_right ht1,
    ite_eq_right hev1, ite_eq_right hev2,
    show (2 * b + 2 * c) / 2 = b + c by omega, show (2 * b) / 2 = b by omega]
  ext1
  · apply List.ext_getElem
    · rw [ClassicalSymbol.zipAdd_top, ClassicalSymbol.zipAdd_top,
        List.length_zipWith, List.length_zipWith, List.length_replicate,
        rightBlock_length (by omega),
        closedBlockPairTerm_top_length (by omega) (by simp),
        closedBlockPairTerm_top_length (by omega) (by simp), min_self]
    · intro i hi1 _
      have hitl : i < tl := by
        rw [ClassicalSymbol.zipAdd_top, List.length_zipWith, List.length_replicate,
          rightBlock_length (by omega), min_self] at hi1
        exact hi1
      simp only [ClassicalSymbol.zipAdd_top, List.getElem_zipWith, List.getElem_replicate]
      rw [rightBlock_getElem (by omega) hitl,
        closedBlockPairTerm_top_getElem (by omega) (by simp) hitl,
        closedBlockPairTerm_top_getElem (by omega) (by simp) hitl]
      simp
  · apply List.ext_getElem
    · rw [ClassicalSymbol.zipAdd_bot, ClassicalSymbol.zipAdd_bot,
        List.length_zipWith, List.length_zipWith, List.length_replicate,
        rightBlock_length (by omega),
        closedBlockPairTerm_bot_length (by omega) (fun _ ↦ by omega),
        closedBlockPairTerm_bot_length (by omega) (fun _ ↦ by omega), min_self]
    · intro i hi1 _
      have hibl : i < bl := by
        rw [ClassicalSymbol.zipAdd_bot, List.length_zipWith, List.length_replicate,
          rightBlock_length (by omega), min_self] at hi1
        exact hi1
      simp only [ClassicalSymbol.zipAdd_bot, List.getElem_zipWith, List.getElem_replicate]
      rw [rightBlock_getElem (by omega) hibl,
        closedBlockPairTerm_bot_getElem (by omega) (fun _ ↦ by omega) hibl,
        closedBlockPairTerm_bot_getElem (by omega) (fun _ ↦ by omega) hibl]
      simp only [Nat.sub_zero, Nat.add_zero, true_and]
      split_ifs <;> omega

/-- Right-aligned single-block evaluation of `pair_even_rows_tableColTerm_eq`. -/
theorem pair_even_rows_tableColTerm_eq_rightBlock {tl bl k b c : ℕ} {t : ℤ}
    (ht : ((k : ℤ) + t + 1) % 2 = 0) (htop : b ≤ tl) (hbot : b + c ≤ bl) :
    (tableColTerm tl bl (2 * b + 2 * c) k t).zipAdd
        (tableColTerm tl bl (2 * b) (k + 1) t) =
      ⟨rightBlock tl 1 b 0, rightBlock bl 1 (b + c) 0⟩ := by
  rw [pair_even_rows_tableColTerm_eq ht htop hbot]
  ext1
  · apply List.ext_getElem
    · rw [ClassicalSymbol.zipAdd_top, List.length_zipWith,
        closedBlockPairTerm_top_length (by omega) (by simp),
        closedBlockPairTerm_top_length (by omega) (by simp),
        rightBlock_length (by omega), min_self]
    · intro i hi1 _
      have hitl : i < tl := by
        rw [ClassicalSymbol.zipAdd_top, List.length_zipWith,
          closedBlockPairTerm_top_length (by omega) (by simp),
          closedBlockPairTerm_top_length (by omega) (by simp), min_self] at hi1
        exact hi1
      simp only [ClassicalSymbol.zipAdd_top, List.getElem_zipWith]
      rw [closedBlockPairTerm_top_getElem (by omega) (by simp) hitl,
        closedBlockPairTerm_top_getElem (by omega) (by simp) hitl,
        rightBlock_getElem (by omega) hitl]
      simp
  · apply List.ext_getElem
    · rw [ClassicalSymbol.zipAdd_bot, List.length_zipWith,
        closedBlockPairTerm_bot_length (by omega) (fun _ ↦ by omega),
        closedBlockPairTerm_bot_length (by omega) (fun _ ↦ by omega),
        rightBlock_length (by omega), min_self]
    · intro i hi1 _
      have hibl : i < bl := by
        rw [ClassicalSymbol.zipAdd_bot, List.length_zipWith,
          closedBlockPairTerm_bot_length (by omega) (fun _ ↦ by omega),
          closedBlockPairTerm_bot_length (by omega) (fun _ ↦ by omega), min_self] at hi1
        exact hi1
      simp only [ClassicalSymbol.zipAdd_bot, List.getElem_zipWith]
      rw [closedBlockPairTerm_bot_getElem (by omega) (fun _ ↦ by omega) hibl,
        closedBlockPairTerm_bot_getElem (by omega) (fun _ ↦ by omega) hibl,
        rightBlock_getElem (by omega) hibl]
      simp only [Nat.sub_zero, true_and]
      split_ifs <;> omega

/-- Even-row pair decomposition (`2^{2b} 1^{2c}`) stated directly for `fbcdColTermRepaired`. -/
theorem pair_even_rows_fbcdColTermRepaired_eq {tl bl k b c : ℕ} {t : ℤ}
    (ht : ((k : ℤ) + t + 1) % 2 = 0) (htop : b ≤ tl) (hbot : b + c ≤ bl) :
    (fbcdColTermRepaired tl bl (2 * b + 2 * c) k t).zipAdd
        (fbcdColTermRepaired tl bl (2 * b) (k + 1) t) =
      (closedBlockPairTerm tl bl 1 b 0 0 false).zipAdd
        (closedBlockPairTerm tl bl 0 0 b c false) := by
  have ht1 : ¬ (((k + 1 : ℕ) : ℤ) + t + 1) % 2 = 0 := by omega
  have hev1 : (2 * b + 2 * c) % 2 = 0 := by omega
  have hev2 : (2 * b) % 2 = 0 := by omega
  rw [fbcdColTermRepaired_row_even_even hev1 ht (by omega),
    fbcdColTermRepaired_row_even_odd hev2 ht1 (by omega)]
  have htab := pair_even_rows_tableColTerm_eq ht htop hbot
  rwa [tableColTerm_def, tableColTerm_def, ite_eq_left ht, ite_eq_right ht1,
    ite_eq_right (by omega : (2 * b + 2 * c) % 2 ≠ 1),
    ite_eq_right (by omega : (2 * b) % 2 ≠ 1)] at htab

/-- Odd-row pair decomposition (`2^{2b+1} 1^{2c}` in the proof of the first proposition `Dual`,
lines 1051–1072, repaired with bottom width `b` instead of `b + 1`): when `k + t + 1` is even,
summing `tableColTerm` at column `k` (length `2 * b + 2 * c + 1`) and column `k + 1` (length
`2 * b + 1`) equals the `zipAdd` of the `2^{2b}` rectangle `closedBlockPairTerm tl bl 1 b 0 0 true`
and the `2 \cdot 1^{2c}` block `closedBlockPairTerm tl bl 0 0 b (c + 1) true`. -/
theorem pair_odd_rows_tableColTerm_eq {tl bl k b c : ℕ} {t : ℤ}
    (ht : ((k : ℤ) + t + 1) % 2 = 0) (htop : b + c + 1 ≤ tl) (hbot : b ≤ bl) :
    (tableColTerm tl bl (2 * b + 2 * c + 1) k t).zipAdd
        (tableColTerm tl bl (2 * b + 1) (k + 1) t) =
      (closedBlockPairTerm tl bl 1 b 0 0 true).zipAdd
        (closedBlockPairTerm tl bl 0 0 b (c + 1) true) := by
  have ht1 : ¬ (((k + 1 : ℕ) : ℤ) + t + 1) % 2 = 0 := by omega
  have hodd1 : (2 * b + 2 * c + 1) % 2 = 1 := by omega
  have hodd2 : (2 * b + 1) % 2 = 1 := by omega
  rw [tableColTerm_def, tableColTerm_def, ite_eq_left ht, ite_eq_right ht1,
    ite_eq_left hodd1, ite_eq_left hodd2,
    show (2 * b + 2 * c + 1 + 1) / 2 = b + c + 1 by omega,
    show (2 * b + 1 - 1) / 2 = b by omega]
  ext1
  · apply List.ext_getElem
    · rw [ClassicalSymbol.zipAdd_top, ClassicalSymbol.zipAdd_top,
        List.length_zipWith, List.length_zipWith, List.length_replicate,
        rightBlock_length (by omega),
        closedBlockPairTerm_top_length (by omega) (fun _ ↦ by omega),
        closedBlockPairTerm_top_length (by omega) (fun _ ↦ by omega), min_self]
    · intro i hi1 _
      have hitl : i < tl := by
        rw [ClassicalSymbol.zipAdd_top, List.length_zipWith, List.length_replicate,
          rightBlock_length (by omega), min_self] at hi1
        exact hi1
      simp only [ClassicalSymbol.zipAdd_top, List.getElem_zipWith, List.getElem_replicate]
      rw [rightBlock_getElem (by omega) hitl,
        closedBlockPairTerm_top_getElem (by omega) (fun _ ↦ by omega) hitl,
        closedBlockPairTerm_top_getElem (by omega) (fun _ ↦ by omega) hitl]
      simp only [Nat.sub_zero, true_and, Nat.add_zero]
      split_ifs <;> omega
  · apply List.ext_getElem
    · rw [ClassicalSymbol.zipAdd_bot, ClassicalSymbol.zipAdd_bot,
        List.length_zipWith, List.length_zipWith, List.length_replicate,
        rightBlock_length (by omega),
        closedBlockPairTerm_bot_length (by omega) (by simp),
        closedBlockPairTerm_bot_length (by omega) (by simp), min_self]
    · intro i hi1 _
      have hibl : i < bl := by
        rw [ClassicalSymbol.zipAdd_bot, List.length_zipWith, List.length_replicate,
          rightBlock_length (by omega), min_self] at hi1
        exact hi1
      simp only [ClassicalSymbol.zipAdd_bot, List.getElem_zipWith, List.getElem_replicate]
      rw [rightBlock_getElem (by omega) hibl,
        closedBlockPairTerm_bot_getElem (by omega) (by simp) hibl,
        closedBlockPairTerm_bot_getElem (by omega) (by simp) hibl]
      simp

/-- Right-aligned single-block evaluation of `pair_odd_rows_tableColTerm_eq`. -/
theorem pair_odd_rows_tableColTerm_eq_rightBlock {tl bl k b c : ℕ} {t : ℤ}
    (ht : ((k : ℤ) + t + 1) % 2 = 0) (htop : b + c + 1 ≤ tl) (hbot : b ≤ bl) :
    (tableColTerm tl bl (2 * b + 2 * c + 1) k t).zipAdd
        (tableColTerm tl bl (2 * b + 1) (k + 1) t) =
      ⟨rightBlock tl 1 (b + c + 1) 0, rightBlock bl 1 b 0⟩ := by
  rw [pair_odd_rows_tableColTerm_eq ht htop hbot]
  ext1
  · apply List.ext_getElem
    · rw [ClassicalSymbol.zipAdd_top, List.length_zipWith,
        closedBlockPairTerm_top_length (by omega) (fun _ ↦ by omega),
        closedBlockPairTerm_top_length (by omega) (fun _ ↦ by omega),
        rightBlock_length (by omega), min_self]
    · intro i hi1 _
      have hitl : i < tl := by
        rw [ClassicalSymbol.zipAdd_top, List.length_zipWith,
          closedBlockPairTerm_top_length (by omega) (fun _ ↦ by omega),
          closedBlockPairTerm_top_length (by omega) (fun _ ↦ by omega), min_self] at hi1
        exact hi1
      simp only [ClassicalSymbol.zipAdd_top, List.getElem_zipWith]
      rw [closedBlockPairTerm_top_getElem (by omega) (fun _ ↦ by omega) hitl,
        closedBlockPairTerm_top_getElem (by omega) (fun _ ↦ by omega) hitl,
        rightBlock_getElem (by omega) hitl]
      simp only [Nat.sub_zero, true_and]
      split_ifs <;> omega
  · apply List.ext_getElem
    · rw [ClassicalSymbol.zipAdd_bot, List.length_zipWith,
        closedBlockPairTerm_bot_length (by omega) (by simp),
        closedBlockPairTerm_bot_length (by omega) (by simp),
        rightBlock_length (by omega), min_self]
    · intro i hi1 _
      have hibl : i < bl := by
        rw [ClassicalSymbol.zipAdd_bot, List.length_zipWith,
          closedBlockPairTerm_bot_length (by omega) (by simp),
          closedBlockPairTerm_bot_length (by omega) (by simp), min_self] at hi1
        exact hi1
      simp only [ClassicalSymbol.zipAdd_bot, List.getElem_zipWith]
      rw [closedBlockPairTerm_bot_getElem (by omega) (by simp) hibl,
        closedBlockPairTerm_bot_getElem (by omega) (by simp) hibl,
        rightBlock_getElem (by omega) hibl]
      simp

/-- Odd-row pair decomposition (`2^{2b+1} 1^{2c}`) stated directly for `fbcdColTermRepaired`. -/
theorem pair_odd_rows_fbcdColTermRepaired_eq {tl bl k b c : ℕ} {t : ℤ}
    (ht : ((k : ℤ) + t + 1) % 2 = 0) (htop : b + c + 1 ≤ tl) (hbot : b ≤ bl) :
    (fbcdColTermRepaired tl bl (2 * b + 2 * c + 1) k t).zipAdd
        (fbcdColTermRepaired tl bl (2 * b + 1) (k + 1) t) =
      (closedBlockPairTerm tl bl 1 b 0 0 true).zipAdd
        (closedBlockPairTerm tl bl 0 0 b (c + 1) true) := by
  have ht1 : ¬ (((k + 1 : ℕ) : ℤ) + t + 1) % 2 = 0 := by omega
  have hodd1 : (2 * b + 2 * c + 1) % 2 = 1 := by omega
  have hodd2 : (2 * b + 1) % 2 = 1 := by omega
  rw [fbcdColTermRepaired_row_odd_even hodd1 ht (by omega),
    fbcdColTermRepaired_row_odd_odd hodd2 ht1 (by omega)]
  have htab := pair_odd_rows_tableColTerm_eq ht htop hbot
  rwa [tableColTerm_def, tableColTerm_def, ite_eq_left ht, ite_eq_right ht1,
    ite_eq_left hodd1, ite_eq_left hodd2] at htab

/-- Partition-level pair-block decomposition unifying the even-row and odd-row pair formulas
on any column pair `(k, k + 1)` with `((k : ℤ) + t + 1) % 2 = 0` and even multiplicity
`μ.parts.count k`. -/
theorem pair_partition_tableColTerm_eq {N : ℕ} (μ : N.Partition) {tl bl k : ℕ} {t : ℤ}
    (ht : ((k : ℤ) + t + 1) % 2 = 0) (hcnt : μ.parts.count k % 2 = 0)
    (htop : (partTailCount μ k + 1) / 2 ≤ tl) (hbot : partTailCount μ k / 2 ≤ bl) :
    (tableColTerm tl bl (partTailCount μ k) k t).zipAdd
        (tableColTerm tl bl (partTailCount μ (k + 1)) (k + 1) t) =
      (closedBlockPairTerm tl bl 1 (tailSp (partTailCount μ) (k + 1)) 0 0
          (decide (tailDelta (partTailCount μ) (k + 1) = 1))).zipAdd
        (closedBlockPairTerm tl bl 0 0 (tailSp (partTailCount μ) (k + 1))
          (μ.parts.count k / 2 + tailDelta (partTailCount μ) (k + 1))
          (decide (tailDelta (partTailCount μ) (k + 1) = 1))) := by
  have hsub := partTailCount_sub_succ μ k
  have hle := partTailCount_anti μ (show k ≤ k + 1 by omega)
  set b := tailSp (partTailCount μ) (k + 1)
  set c := μ.parts.count k / 2
  rw [tailDelta_def]
  rcases Nat.mod_two_eq_zero_or_one (partTailCount μ (k + 1)) with hev | hodd
  · have hflag : decide (partTailCount μ (k + 1) % 2 = 1) = false := by
      simp [hev]
    have hk1 : partTailCount μ (k + 1) = 2 * b := by
      rw [show b = tailSp (partTailCount μ) (k + 1) from rfl, tailSp_def]; omega
    have hk0 : partTailCount μ k = 2 * b + 2 * c := by omega
    rw [hk0] at htop hbot
    rw [hflag, hev, Nat.add_zero, hk0, hk1]
    exact pair_even_rows_tableColTerm_eq ht (by omega) (by omega)
  · have hflag : decide (partTailCount μ (k + 1) % 2 = 1) = true := by
      simp [hodd]
    have hk1 : partTailCount μ (k + 1) = 2 * b + 1 := by
      rw [show b = tailSp (partTailCount μ) (k + 1) from rfl, tailSp_def]; omega
    have hk0 : partTailCount μ k = 2 * b + 2 * c + 1 := by omega
    rw [hk0] at htop hbot
    rw [hflag, hodd, hk0, hk1]
    exact pair_odd_rows_tableColTerm_eq ht (by omega) (by omega)

/-- General equivalence between `closedSymbolB` and `fbcdSymbolRepaired` for all orthogonal
partitions in $\mathcal{P}_1(2n+1)$ (first proposition `Dual`). -/
theorem prop_Dual_equivalence_B_of_isEvenPartEvenMult {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsEvenPartEvenMult) {m : ℕ} (hm : (ν.parts.sort (· ≥ ·)).getD 0 0 ≤ m) :
    closedSymbolB ν m =
      fbcdSymbolRepaired ((partTailCount ν 1 + 1) / 2) ((partTailCount ν 1 - 1) / 2) (-1)
        (partTailCount ν) m := by
  obtain ⟨r, hr⟩ := odd_partTailCount_one_of_isEvenPartEvenMult hν
  rw [closedSymbolB_eq_tableSymbol hν hm, fbcdSymbolRepaired_eq_tableSymbol]
  intro i hi
  have hi1 := mem_range'_one_ge_s4 hi
  have hanti := partTailCount_anti ν hi1
  omega

/-- First proposition `Dual` (lines 1022–1024): for a rigid type-$B_n$ partition `ν`,
`ν.closedSymbolB m` agrees with `fbcdSymbolRepaired`. -/
theorem prop_Dual_equivalence_B {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB)
    {m : ℕ} (hm : (ν.parts.sort (· ≥ ·)).getD 0 0 ≤ m) :
    closedSymbolB ν m =
      fbcdSymbolRepaired ((partTailCount ν 1 + 1) / 2) ((partTailCount ν 1 - 1) / 2) (-1)
        (partTailCount ν) m :=
  prop_Dual_equivalence_B_of_isEvenPartEvenMult ((isRigidTypeB_def ν).mp hν).1 hm

/-- General equivalence between `closedSymbolC` and `fbcdSymbolRepaired` for all symplectic
partitions in $\mathcal{P}_{-1}(2n)$ (first proposition `Dual`, Remark at line 1080). -/
theorem prop_Dual_equivalence_C_of_isOddPartEvenMult {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsOddPartEvenMult) {m : ℕ} (hm : (μ.parts.sort (· ≥ ·)).getD 0 0 ≤ m) :
    closedSymbolC μ m =
      fbcdSymbolRepaired ((partTailCount μ 1 + partTailCount μ 1 % 2) / 2)
        ((partTailCount μ 1 + partTailCount μ 1 % 2) / 2) 0 (partTailCount μ) m := by
  rw [closedSymbolC_eq_tableSymbol hμ hm, fbcdSymbolRepaired_eq_tableSymbol]
  intro i hi
  have hi1 := mem_range'_one_ge_s4 hi
  have hanti := partTailCount_anti μ hi1
  omega

/-- First proposition `Dual` for type $C_n$ (Remark at line 1080): for a rigid type-$C_n$
partition `μ`, `μ.closedSymbolC m` agrees with `fbcdSymbolRepaired`. -/
theorem prop_Dual_equivalence_C {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC)
    {m : ℕ} (hm : (μ.parts.sort (· ≥ ·)).getD 0 0 ≤ m) :
    closedSymbolC μ m =
      fbcdSymbolRepaired ((partTailCount μ 1 + partTailCount μ 1 % 2) / 2)
        ((partTailCount μ 1 + partTailCount μ 1 % 2) / 2) 0 (partTailCount μ) m :=
  prop_Dual_equivalence_C_of_isOddPartEvenMult ((isRigidTypeC_def μ).mp hμ).1 hm

/-- General equivalence between `closedSymbolD` and `fbcdSymbolRepaired` for all orthogonal
partitions in $\mathcal{P}_1(2n)$ (first proposition `Dual`, Remark at line 1080). -/
theorem prop_Dual_equivalence_D_of_isEvenPartEvenMult {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsEvenPartEvenMult) {m : ℕ} (hm : (μ.parts.sort (· ≥ ·)).getD 0 0 ≤ m) :
    closedSymbolD μ m =
      fbcdSymbolRepaired (partTailCount μ 1 / 2) (partTailCount μ 1 / 2 + 1) 1
        (partTailCount μ) m := by
  obtain ⟨r, hr⟩ := even_partTailCount_one_of_isEvenPartEvenMult hμ
  rw [closedSymbolD_eq_tableSymbol hμ hm, fbcdSymbolRepaired_eq_tableSymbol]
  intro i hi
  have hi1 := mem_range'_one_ge_s4 hi
  have hanti := partTailCount_anti μ hi1
  omega

/-- First proposition `Dual` for type $D_n$ (Remark at line 1080): for a rigid type-$D_n$
partition `μ`, `μ.closedSymbolD m` agrees with `fbcdSymbolRepaired`. -/
theorem prop_Dual_equivalence_D {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ)
    {m : ℕ} (hm : (μ.parts.sort (· ≥ ·)).getD 0 0 ≤ m) :
    closedSymbolD μ m =
      fbcdSymbolRepaired (partTailCount μ 1 / 2) (partTailCount μ 1 / 2 + 1) 1
        (partTailCount μ) m :=
  prop_Dual_equivalence_D_of_isEvenPartEvenMult ((isRigidTypeD_def μ).mp hμ).1 hm

/-! ### 3. Rigid symbol inequalities (Proposition 11, repaired, lines 1086–1104) -/

/-- Second proposition `Dual` (repaired) for type $B_n$: for any rigid type-$B_n$ partition
`ν`, $\alpha_{i+1} \le \beta_i$ whenever `i + 1 < ν.classicalSymbolB.top.length`, and
$\alpha_0 = 0$. -/
theorem prop_Dual_inequalities_B {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB) :
    (∀ i : ℕ, (hi : i + 1 < (classicalSymbolB ν).top.length) →
      (classicalSymbolB ν).top[i + 1] ≤
        (classicalSymbolB ν).bot[i]'(by
          have h1 := ((isRigidTypeB_def ν).mp hν).1
          have hlen := classicalSymbolB_length h1
          obtain ⟨k, hk⟩ := odd_partTailCount_one_of_isEvenPartEvenMult h1
          omega)) ∧
      (∀ (h0 : 0 < (classicalSymbolB ν).top.length),
        (classicalSymbolB ν).top[0] = 0) :=
  ⟨fun _ hi ↦ classicalSymbolB_alpha_succ_le_beta hν hi,
    fun _ ↦ classicalSymbolB_top_zero hν⟩

/-- Second proposition `Dual` for type $D_n$: for any rigid type-$D_n$ partition `μ`,
$\beta_{i+1} \le \alpha_i$ for all `i < μ.classicalSymbolD.top.length`. -/
theorem prop_Dual_inequalities_D {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) :
    ∀ (i : ℕ) (hi : i < (classicalSymbolD μ).top.length),
      (classicalSymbolD μ).bot[i + 1]'(by
        have h1 := ((isRigidTypeD_def μ).mp hμ).1
        have hlen := classicalSymbolD_length h1
        omega) ≤ (classicalSymbolD μ).top[i] :=
  fun _ hi ↦ classicalSymbolD_beta_succ_le_alpha ((isRigidTypeD_def μ).mp hμ).1 hi

/-- Second proposition `Dual` (repaired) for type $C_n$ with all transposed row lengths odd:
for a rigid type-$C_n$ partition `μ` satisfying `Odd (μ.partTailCount j)` for all
`1 ≤ j ≤ (μ.parts.sort (· ≥ ·)).getD 0 0`, one has $\beta_i \le \alpha_i$ for all
`i < μ.classicalSymbolC.top.length`. -/
theorem prop_Dual_inequalities_C_odd_rows {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsRigidTypeC)
    (hodd : ∀ j, 1 ≤ j → j ≤ (μ.parts.sort (· ≥ ·)).getD 0 0 →
      Odd (partTailCount μ j)) :
    ∀ (i : ℕ) (hi : i < (classicalSymbolC μ).top.length),
      (classicalSymbolC μ).bot[i]'(by
        have h1 := ((isRigidTypeC_def μ).mp hμ).1
        have hlen := classicalSymbolC_length h1
        omega) ≤ (classicalSymbolC μ).top[i] :=
  fun _ hi ↦ classicalSymbolC_beta_le_alpha_of_odd_tailCounts
    ((isRigidTypeC_def μ).mp hμ).1 hodd hi

/-- Second proposition `Dual` (repaired) for type $C_n$ with all transposed row lengths even:
for a rigid type-$C_n$ partition `μ` satisfying `Even (μ.partTailCount j)` for all
`1 ≤ j ≤ (μ.parts.sort (· ≥ ·)).getD 0 0`, one has $\alpha_i \le \beta_i$ for all
`i < μ.classicalSymbolC.top.length`. -/
theorem prop_Dual_inequalities_C_even_rows {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsRigidTypeC)
    (heven : ∀ j, 1 ≤ j → j ≤ (μ.parts.sort (· ≥ ·)).getD 0 0 →
      Even (partTailCount μ j)) :
    ∀ (i : ℕ) (hi : i < (classicalSymbolC μ).top.length),
      (classicalSymbolC μ).top[i] ≤
        (classicalSymbolC μ).bot[i]'(by
          have h1 := ((isRigidTypeC_def μ).mp hμ).1
          have hlen := classicalSymbolC_length h1
          omega) :=
  fun _ hi ↦ classicalSymbolC_alpha_le_beta_of_even_tailCounts
    ((isRigidTypeC_def μ).mp hμ).1 heven hi

/-! ### 4. Intended-domain witnesses and discrepancy checks -/

private lemma list_no_gap_of_fin (l : List ℕ)
    (h : ∀ i : Fin (l.length + 1), l.getD i 0 ≤ l.getD (i + 1) 0 + 1) :
    ∀ i : ℕ, l.getD i 0 ≤ l.getD (i + 1) 0 + 1 := by
  intro i
  by_cases hi : i < l.length + 1
  · exact h ⟨i, hi⟩
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l.length ≤ i)]

private lemma multiset_count_ne_two_of_fin (N : ℕ) (m : Multiset ℕ) (hm : m.sum = N)
    (P : ℕ → Prop) (h : ∀ a : Fin (N + 1), P (a : ℕ) → m.count (a : ℕ) ≠ 2) :
    ∀ a : ℕ, P a → m.count a ≠ 2 := by
  intro a ha
  by_cases ha_le : a ≤ N
  · exact h ⟨a, Nat.lt_succ_of_le ha_le⟩ ha
  · rw [Multiset.count_eq_zero.mpr]
    · omega
    · intro hmem
      have hle : a ≤ m.sum := Multiset.le_sum_of_mem hmem
      omega

/-- Non-degenerate rigid type-$B_5$ witness `[3, 2, 2, 1, 1, 1, 1]`, verifying `IsRigidTypeB`,
`prop_Dual_equivalence_B`, and `prop_Dual_inequalities_B`. -/
theorem section4_rigid_b5_witness :
    let ν : (2 * 5 + 1).Partition := ofList [3, 2, 2, 1, 1, 1, 1] (by decide)
    ν.IsRigidTypeB ∧ classicalSymbolB ν = ⟨[0, 0, 1, 1], [1, 1, 1]⟩ ∧
      closedSymbolB ν 3 = fbcdSymbolRepaired 4 3 (-1) (partTailCount ν) 3 := by
  dsimp only
  let ν : (2 * 5 + 1).Partition := ofList [3, 2, 2, 1, 1, 1, 1] (by decide)
  have hparts : ν.parts = ({3, 2, 2, 1, 1, 1, 1} : Multiset ℕ) :=
    ofList_parts_of_pos [3, 2, 2, 1, 1, 1, 1] (by decide) (by decide)
  have hsort : ν.parts.sort (· ≥ ·) = [3, 2, 2, 1, 1, 1, 1] :=
    sort_ofList_of_sortedGE_pos [3, 2, 2, 1, 1, 1, 1] (by decide) (by decide) (by decide)
  have hrig : ν.IsRigidTypeB := by
    rw [isRigidTypeB_def, isEvenPartEvenMult_iff_forall_fin, hsort]
    refine ⟨by rw [hparts]; decide, list_no_gap_of_fin _ (by decide),
      multiset_count_ne_two_of_fin (2 * 5 + 1) ν.parts ν.parts_sum _ (by rw [hparts]; decide)⟩
  have hsym : classicalSymbolB ν = ⟨[0, 0, 1, 1], [1, 1, 1]⟩ := by
    rw [classicalSymbolB_def, hsort]
    decide
  have hL1 : partTailCount ν 1 = 7 := by
    rw [partTailCount_one, hsort]
    decide
  have hm : (ν.parts.sort (· ≥ ·)).getD 0 0 ≤ 3 := by
    rw [hsort]
    decide
  have heq := prop_Dual_equivalence_B hrig hm
  rw [hL1, show (7 + 1) / 2 = 4 by decide, show (7 - 1) / 2 = 3 by decide] at heq
  exact ⟨hrig, hsym, heq⟩

/-- Non-degenerate rigid type-$C_4$ and type-$C_5$ witnesses showing that odd transposed row
lengths satisfy `bot[i] ≤ top[i]` (disproving `top[0] ≤ bot[0]`), while even transposed row
lengths satisfy `top[i] ≤ bot[i]` (disproving `bot[0] ≤ top[0]`). -/
theorem section4_rigid_c_inequality_witnesses :
    let μOdd : (2 * 4).Partition := ofList [2, 2, 2, 1, 1] (by decide)
    let μEven : (2 * 5).Partition := ofList [2, 2, 2, 2, 1, 1] (by decide)
    μOdd.IsRigidTypeC ∧ classicalSymbolC μOdd = ⟨[1, 1, 1], [0, 0, 1]⟩ ∧
      μEven.IsRigidTypeC ∧ classicalSymbolC μEven = ⟨[0, 1, 1], [1, 1, 1]⟩ := by
  dsimp only
  let μOdd : (2 * 4).Partition := ofList [2, 2, 2, 1, 1] (by decide)
  let μEven : (2 * 5).Partition := ofList [2, 2, 2, 2, 1, 1] (by decide)
  have hpO : μOdd.parts = ({2, 2, 2, 1, 1} : Multiset ℕ) :=
    ofList_parts_of_pos [2, 2, 2, 1, 1] (by decide) (by decide)
  have hsO : μOdd.parts.sort (· ≥ ·) = [2, 2, 2, 1, 1] :=
    sort_ofList_of_sortedGE_pos [2, 2, 2, 1, 1] (by decide) (by decide) (by decide)
  have hpE : μEven.parts = ({2, 2, 2, 2, 1, 1} : Multiset ℕ) :=
    ofList_parts_of_pos [2, 2, 2, 2, 1, 1] (by decide) (by decide)
  have hsE : μEven.parts.sort (· ≥ ·) = [2, 2, 2, 2, 1, 1] :=
    sort_ofList_of_sortedGE_pos [2, 2, 2, 2, 1, 1] (by decide) (by decide) (by decide)
  have hrO : μOdd.IsRigidTypeC := by
    rw [isRigidTypeC_def, isOddPartEvenMult_iff_forall_fin, hsO]
    refine ⟨by rw [hpO]; decide, list_no_gap_of_fin _ (by decide),
      multiset_count_ne_two_of_fin (2 * 4) μOdd.parts μOdd.parts_sum _ (by rw [hpO]; decide)⟩
  have hrE : μEven.IsRigidTypeC := by
    rw [isRigidTypeC_def, isOddPartEvenMult_iff_forall_fin, hsE]
    refine ⟨by rw [hpE]; decide, list_no_gap_of_fin _ (by decide),
      multiset_count_ne_two_of_fin (2 * 5) μEven.parts μEven.parts_sum _ (by rw [hpE]; decide)⟩
  have hcO : classicalSymbolC μOdd = ⟨[1, 1, 1], [0, 0, 1]⟩ := by
    rw [classicalSymbolC_def, hsO]
    decide
  have hcE : classicalSymbolC μEven = ⟨[0, 1, 1], [1, 1, 1]⟩ := by
    rw [classicalSymbolC_def, hsE]
    decide
  exact ⟨hrO, hcO, hrE, hcE⟩

/-- Concrete verification on the literal `Fbcd` sign expression at `L = 2`, `i = 1`, `t = 0`
(the $C_1$ partition `[1, 1]`): the un-negated product `(-1)^2 * (-1)^(1 + 1 + 0)` equals `1`
instead of `-1`, whereas `fbcdPiRepaired 2 1 0 = -1` places `1` in the bottom row as required by
`μ.classicalSymbolC = ⟨[0], [1]⟩`. -/
theorem section4_fbcd_sign_check_c1 :
    (-1 : ℤ) ^ 2 * (Int.negOnePow ((1 : ℤ) + 1 + 0) : ℤ) = 1 ∧
      fbcdPiRepaired 2 1 0 = -1 ∧
      fbcdSymbolRepaired 1 1 0 (partTailCount (ofList [1, 1] (by decide) : (2 * 1).Partition)) 1 =
        (classicalSymbolC (ofList [1, 1] (by decide) : (2 * 1).Partition)) := by
  refine ⟨by decide, by decide, ?_⟩
  let μ : (2 * 1).Partition := ofList [1, 1] (by decide)
  have hs : μ.parts.sort (· ≥ ·) = [1, 1] :=
    sort_ofList_of_sortedGE_pos [1, 1] (by decide) (by decide) (by decide)
  have hμ : μ.IsOddPartEvenMult := by
    rw [isOddPartEvenMult_iff_forall_fin,
      ofList_parts_of_pos [1, 1] (by decide) (by decide)]
    decide
  have hL1 : partTailCount μ 1 = 2 := by
    rw [partTailCount_one, hs]
    decide
  have hm : (μ.parts.sort (· ≥ ·)).getD 0 0 ≤ 1 := by
    rw [hs]
    decide
  have hrep := prop_Fbcd_repaired_C hμ hm
  rw [hL1, show (2 + 2 % 2) / 2 = 1 by decide] at hrep
  exact hrep.symm

/-- Non-degenerate rigid type-$D_4$ witness `[3, 2, 2, 1]`, verifying `IsRigidTypeD`,
`prop_Dual_equivalence_D`, and `prop_Dual_inequalities_D`. -/
theorem section4_rigid_d4_witness :
    let μ : (2 * 4).Partition := ofList [3, 2, 2, 1] (by decide)
    IsRigidTypeD μ ∧ classicalSymbolD μ = ⟨[2, 2], [0, 0, 0]⟩ ∧
      closedSymbolD μ 3 = fbcdSymbolRepaired 2 3 1 (partTailCount μ) 3 := by
  dsimp only
  let μ : (2 * 4).Partition := ofList [3, 2, 2, 1] (by decide)
  have hparts : μ.parts = ({3, 2, 2, 1} : Multiset ℕ) :=
    ofList_parts_of_pos [3, 2, 2, 1] (by decide) (by decide)
  have hsort : μ.parts.sort (· ≥ ·) = [3, 2, 2, 1] :=
    sort_ofList_of_sortedGE_pos [3, 2, 2, 1] (by decide) (by decide) (by decide)
  have hrig : IsRigidTypeD μ := by
    rw [isRigidTypeD_iff_forall_fin, isEvenPartEvenMult_iff_forall_fin, hsort, hparts]
    decide
  have hsym : classicalSymbolD μ = ⟨[2, 2], [0, 0, 0]⟩ := classicalSymbolD_rigid_d4
  have hL1 : partTailCount μ 1 = 4 := by
    rw [partTailCount_one, hsort]
    decide
  have hm : (μ.parts.sort (· ≥ ·)).getD 0 0 ≤ 3 := by
    rw [hsort]
    decide
  have heq := prop_Dual_equivalence_D hrig hm
  rw [hL1, show (4 : ℕ) / 2 = 2 by decide] at heq
  exact ⟨hrig, hsym, heq⟩

end Papers.arxiv_1708_07090
