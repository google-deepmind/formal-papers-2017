module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bao Shou, "Symbol Invariant of Partition
   and the Construction", arXiv:1708.07084, https://arxiv.org/abs/1708.07084. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   the package README.md.
-/

public import Papers.arxiv_1708_07084.SeriesColumnLemmas

/-!
# Row-Contribution Tables and Closed Symbol Formulas

This module formalizes Sections 1 and 3.2–3.5 of `arXiv:1708.07084v2`: the row-by-row symbol
contribution tables in classical types $B_n$, $C_n$, and $D_n$, the repaired unified projection and
block-length closed formulas (Propositions 1, 5, and 8; Eqs. (1.1), (3.41), and (3.60)),
and the proof that the row-sum construction equals `symbolOfSeries`, `symbolB`,
`symbolC`, and `symbolD`.

## Main declarations

- **Row-contribution operator and table**:
  `Papers.arxiv_1708_07084.colOffsetParity`, `Papers.arxiv_1708_07084.rowContrib`,
  `Papers.arxiv_1708_07084.rowContrib_table`, `Papers.arxiv_1708_07084.seriesTopLen`,
  `Papers.arxiv_1708_07084.seriesBotLen`, `Papers.arxiv_1708_07084.zeroSymbolOfSeries`,
  `Papers.arxiv_1708_07084.closedSymbol`.
- **Repaired closed-formula projections and block lengths**:
  `Papers.arxiv_1708_07084.closedSign`, `Papers.arxiv_1708_07084.closedProjTop`,
  `Papers.arxiv_1708_07084.closedProjBot`, `Papers.arxiv_1708_07084.closedDeltaTop`,
  `Papers.arxiv_1708_07084.closedDeltaBot`, `Papers.arxiv_1708_07084.closedFormulaSymbol`,
  `Papers.arxiv_1708_07084.closedFormulaSymbol_eq_closedSymbol`.
- **Main row-construction closed-formula theorems**:
  `Papers.arxiv_1708_07084.symbolB_eq_closedSymbol`,
  `Papers.arxiv_1708_07084.symbolC_eq_closedSymbol`,
  `Papers.arxiv_1708_07084.symbolD_eq_closedSymbol`,
  `Papers.arxiv_1708_07084.symbolB_eq_closedFormulaSymbol`,
  `Papers.arxiv_1708_07084.symbolC_eq_closedFormulaSymbol`,
  `Papers.arxiv_1708_07084.symbolD_eq_closedFormulaSymbol`.

## Source correspondence

- `main.tex` (Bao Shou, *Symbol Invariant of Partition and the
  Construction*, `arXiv:1708.07084v2`, CC0 1.0):
  - Section 1 (lines 306–340, unified table and Proposition 1, Eq. (1.1)).
  - Section 3.2 (lines 1134–1184, $B_n$ table, Eq. (3.40), Proposition 5, Eq. (3.41)).
  - Section 3.3 (lines 1271–1285, $C_n$ row-contribution table).
  - Section 3.4 (lines 1363–1377, $D_n$ row-contribution table).
  - Section 3.5 (lines 1394–1437, unified table and Proposition 8, Eq. (3.60)).

## Formalization notes

See `README.md` (`## Formalization Notes`) for verified counterexamples and repairs of
Propositions 1, 5, and 8 (swapped projection operators $P^T_i / P^B_i$, sign index $(-1)^{i+1}$
vs $(-1)^{S_i}$ in $\Delta^T_i / \Delta^B_i$, and the padding width `l` using largest part $m$
rather than partition length in Propositions 1 and 8).
-/

@[expose] public section

namespace Papers.arxiv_1708_07084

open Nat.Partition

/-! ### 1. Row-contribution operator and four-case table -/

/-- Parity (`0` or `1`) of `i + seriesOffset g + 1` governing row placement in the $i$-th row
(1-indexed) of the row-contribution table (`0` for even, `1` for odd). -/
def colOffsetParity (g : ClassicalSeries) (i : ℕ) : ℕ :=
  match g with
  | .B => i % 2
  | .C => (i + 1) % 2
  | .D => (i + 2) % 2

theorem colOffsetParity_def (g : ClassicalSeries) (i : ℕ) :
    colOffsetParity g i =
      match g with
      | .B => i % 2
      | .C => (i + 1) % 2
      | .D => (i + 2) % 2 :=
  rfl

@[simp]
theorem colOffsetParity_B (i : ℕ) : colOffsetParity .B i = i % 2 := rfl

@[simp]
theorem colOffsetParity_C (i : ℕ) : colOffsetParity .C i = (i + 1) % 2 := rfl

@[simp]
theorem colOffsetParity_D (i : ℕ) : colOffsetParity .D i = (i + 2) % 2 := rfl

theorem colOffsetParity_lt_two (g : ClassicalSeries) (i : ℕ) : colOffsetParity g i < 2 := by
  cases g <;> simp <;> omega

@[simp]
theorem colOffsetParity_succ (g : ClassicalSeries) (i : ℕ) :
    colOffsetParity g (i + 1) = 1 - colOffsetParity g i := by
  cases g <;> simp <;> omega

/-- Congruence relation linking `colOffsetParity g i` to `(i : ℤ) + seriesOffset g + 1`. -/
theorem colOffsetParity_int_emod (g : ClassicalSeries) (i : ℕ) :
    (colOffsetParity g i : ℤ) = ((i : ℤ) + seriesOffset g + 1) % 2 := by
  cases g with
  | B =>
    simp only [colOffsetParity_B, seriesOffset_B]
    omega
  | C =>
    simp only [colOffsetParity_C, seriesOffset_C, add_zero]
    omega
  | D =>
    simp only [colOffsetParity_D, seriesOffset_D]
    omega

/-- Symbol contribution of a single transposed row (1-indexed column `i`, length `S`) inside a
symbol of dimensions `(topLen, botLen)`. -/
def rowContrib (g : ClassicalSeries) (topLen botLen i S : ℕ) : PartitionSymbol :=
  if S % 2 ≠ colOffsetParity g i then
    unitTopBlock topLen botLen ((S + 1) / 2)
  else
    unitBotBlock topLen botLen (S / 2)

theorem rowContrib_def (g : ClassicalSeries) (topLen botLen i S : ℕ) :
    rowContrib g topLen botLen i S =
      if S % 2 ≠ colOffsetParity g i then
        unitTopBlock topLen botLen ((S + 1) / 2)
      else
        unitBotBlock topLen botLen (S / 2) :=
  rfl

/-- Exact match between `rowContrib` and the four-case row-contribution table for types $B_n$,
$C_n$, and $D_n$. -/
theorem rowContrib_table (g : ClassicalSeries) (topLen botLen i S : ℕ) :
    (S % 2 = 1 ∧ colOffsetParity g i = 0 →
        rowContrib g topLen botLen i S = unitTopBlock topLen botLen ((S + 1) / 2)) ∧
      (S % 2 = 0 ∧ colOffsetParity g i = 1 →
        rowContrib g topLen botLen i S = unitTopBlock topLen botLen (S / 2)) ∧
      (S % 2 = 0 ∧ colOffsetParity g i = 0 →
        rowContrib g topLen botLen i S = unitBotBlock topLen botLen (S / 2)) ∧
      (S % 2 = 1 ∧ colOffsetParity g i = 1 →
        rowContrib g topLen botLen i S = unitBotBlock topLen botLen ((S - 1) / 2)) := by
  rw [rowContrib_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hs, ho⟩
    rw [ite_eq_left (by omega)]
  · rintro ⟨hs, ho⟩
    rw [ite_eq_left (by omega), show (S + 1) / 2 = S / 2 by omega]
  · rintro ⟨hs, ho⟩
    rw [ite_eq_right (by omega)]
  · rintro ⟨hs, ho⟩
    rw [ite_eq_right (by omega), show (S - 1) / 2 = S / 2 by omega]

/-! ### 2. Repaired projections, lengths, and closed formulas (Propositions 1, 5, and 8) -/

/-- The alternating sign `(-1)^S * (-1)^{i + 1 + t}` appearing in the closed symbol formula. -/
def closedSign (g : ClassicalSeries) (i S : ℕ) : ℤ :=
  if S % 2 = colOffsetParity g i then 1 else -1

theorem closedSign_def (g : ClassicalSeries) (i S : ℕ) :
    closedSign g i S = if S % 2 = colOffsetParity g i then 1 else -1 := rfl

/-- Exponential identity equating `closedSign g i S` with `(-1)^S * (-1)^(i + 1 + t)`. -/
theorem closedSign_eq_neg_one_pow (g : ClassicalSeries) (i S : ℕ) :
    closedSign g i S =
      (-1 : ℤ) ^ S * (-1 : ℤ) ^ Int.natAbs ((i : ℤ) + seriesOffset g + 1) := by
  have hp1 : (-1 : ℤ) ^ S = if S % 2 = 0 then 1 else -1 := by
    rcases Nat.even_or_odd S with ⟨k, hk⟩ | ⟨k, hk⟩
    · subst hk
      rw [show k + k = 2 * k by omega, pow_mul, neg_one_sq, one_pow,
        ite_eq_left (by omega)]
    · subst hk
      rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul,
        ite_eq_right (by omega)]
  have hp2 : (-1 : ℤ) ^ Int.natAbs ((i : ℤ) + seriesOffset g + 1) =
      if colOffsetParity g i = 0 then 1 else -1 := by
    have habs : Int.natAbs ((i : ℤ) + seriesOffset g + 1) % 2 = colOffsetParity g i := by
      cases g with
      | B => simp only [colOffsetParity_B, seriesOffset_B]; omega
      | C => simp only [colOffsetParity_C, seriesOffset_C]; omega
      | D => simp only [colOffsetParity_D, seriesOffset_D]; omega
    rcases Nat.even_or_odd (Int.natAbs ((i : ℤ) + seriesOffset g + 1)) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, show k + k = 2 * k by omega, pow_mul, neg_one_sq, one_pow,
        ite_eq_left (by omega)]
    · rw [hk, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul,
        ite_eq_right (by omega)]
  rw [closedSign_def, hp1, hp2]
  have hc := colOffsetParity_lt_two g i
  rcases Nat.mod_two_eq_zero_or_one S with hs | hs <;>
    split_ifs <;> omega

/-- Repaired top-row projection operator `P^T_i = (1 - π_i) / 2` in `{0, 1}`. -/
def closedProjTop (g : ClassicalSeries) (i S : ℕ) : ℕ :=
  if S % 2 ≠ colOffsetParity g i then 1 else 0

/-- Repaired bottom-row projection operator `P^B_i = (1 + π_i) / 2` in `{0, 1}`. -/
def closedProjBot (g : ClassicalSeries) (i S : ℕ) : ℕ :=
  if S % 2 = colOffsetParity g i then 1 else 0

/-- Repaired top-row block length `Δ^T_i = (S_i + (1 - (-1)^{S_i})/2) / 2`. -/
def closedDeltaTop (S : ℕ) : ℕ :=
  (S + 1) / 2

/-- Repaired bottom-row block length `Δ^B_i = (S_i - (1 - (-1)^{S_i})/2) / 2`. -/
def closedDeltaBot (S : ℕ) : ℕ :=
  S / 2

theorem closedProjTop_eq (g : ClassicalSeries) (i S : ℕ) :
    (closedProjTop g i S : ℤ) = (1 - closedSign g i S) / 2 := by
  simp only [closedProjTop, closedSign_def]
  split_ifs <;> omega

theorem closedProjBot_eq (g : ClassicalSeries) (i S : ℕ) :
    (closedProjBot g i S : ℤ) = (1 + closedSign g i S) / 2 := by
  simp only [closedProjBot, closedSign_def]
  split_ifs <;> omega

theorem closedDeltaTop_eq (S : ℕ) :
    2 * (closedDeltaTop S : ℤ) = S + (1 - (-1 : ℤ) ^ S) / 2 := by
  rcases Nat.even_or_odd S with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    rw [show k + k = 2 * k by omega, pow_mul, neg_one_sq, one_pow]
    simp only [closedDeltaTop]
    omega
  · subst hk
    rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    simp only [closedDeltaTop]
    omega

theorem closedDeltaBot_eq (S : ℕ) :
    2 * (closedDeltaBot S : ℤ) = S - (1 - (-1 : ℤ) ^ S) / 2 := by
  rcases Nat.even_or_odd S with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    rw [show k + k = 2 * k by omega, pow_mul, neg_one_sq, one_pow]
    simp only [closedDeltaBot]
    omega
  · subst hk
    rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    simp only [closedDeltaBot]
    omega

private theorem unitTopBlock_zero (topLen botLen : ℕ) :
    unitTopBlock topLen botLen 0 = ⟨List.replicate topLen 0, List.replicate botLen 0⟩ := by
  rw [unitTopBlock_def, padLeftList_def]
  simp

private theorem unitBotBlock_zero (topLen botLen : ℕ) :
    unitBotBlock topLen botLen 0 = ⟨List.replicate topLen 0, List.replicate botLen 0⟩ := by
  rw [unitBotBlock_def, padLeftList_def]
  simp

/-- Repaired single-row closed formula matches `rowContrib`. -/
theorem rowContrib_eq_closedFormula_term (g : ClassicalSeries) (topLen botLen i S : ℕ) :
    rowContrib g topLen botLen i S =
      unitTopBlock topLen botLen (closedProjTop g i S * closedDeltaTop S) +
        unitBotBlock topLen botLen (closedProjBot g i S * closedDeltaBot S) := by
  rw [rowContrib_def]
  simp only [closedProjTop, closedProjBot, closedDeltaTop, closedDeltaBot]
  by_cases h : S % 2 = colOffsetParity g i
  · have hne : ¬ S % 2 ≠ colOffsetParity g i := not_not.mpr h
    rw [ite_eq_right hne, ite_eq_right hne, ite_eq_left h, zero_mul, one_mul, unitTopBlock_zero,
      rightAdd_replicate_zero_left]
    refine PartitionSymbol.ext ?_ ?_
    · dsimp only
      rw [unitBotBlock_top, padLeftList_of_le (by simp)]
    · dsimp only
      exact (padLeftList_of_le (by simp [unitBotBlock_bot])).symm
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_right h, one_mul, zero_mul, unitBotBlock_zero,
      rightAdd_replicate_zero_right]
    refine PartitionSymbol.ext ?_ ?_
    · dsimp only
      exact (padLeftList_of_le (by simp [unitTopBlock_top])).symm
    · dsimp only
      rw [unitTopBlock_bot, padLeftList_of_le (by simp)]

/-- Top-row target width `m = (l + 1) / 2` in the unified symbol definition. -/
def seriesTopLen {n : ℕ} (μ : n.Partition) : ℕ :=
  ((μ.parts.sort (· ≥ ·)).length + 1) / 2

theorem seriesTopLen_def {n : ℕ} (μ : n.Partition) :
    seriesTopLen μ = ((μ.parts.sort (· ≥ ·)).length + 1) / 2 := rfl

/-- Bottom-row target width `m + t` in the unified symbol definition (`0` when `n = 0` in type
$B_n$, though type $B_n$ has odd total `2 * n + 1 ≥ 1`). -/
def seriesBotLen {n : ℕ} (g : ClassicalSeries) (μ : n.Partition) : ℕ :=
  match g with
  | .B => (μ.parts.sort (· ≥ ·)).length / 2
  | .C => ((μ.parts.sort (· ≥ ·)).length + 1) / 2
  | .D => (μ.parts.sort (· ≥ ·)).length / 2 + 1

theorem seriesBotLen_def {n : ℕ} (g : ClassicalSeries) (μ : n.Partition) :
    seriesBotLen g μ =
      match g with
      | .B => (μ.parts.sort (· ≥ ·)).length / 2
      | .C => ((μ.parts.sort (· ≥ ·)).length + 1) / 2
      | .D => (μ.parts.sort (· ≥ ·)).length / 2 + 1 :=
  rfl

/-- Initial all-zero symbol of width `(seriesTopLen μ, seriesBotLen g μ)`. -/
def zeroSymbolOfSeries {n : ℕ} (g : ClassicalSeries) (μ : n.Partition) : PartitionSymbol :=
  ⟨List.replicate (seriesTopLen μ) 0, List.replicate (seriesBotLen g μ) 0⟩

theorem zeroSymbolOfSeries_def {n : ℕ} (g : ClassicalSeries) (μ : n.Partition) :
    zeroSymbolOfSeries g μ =
      ⟨List.replicate (seriesTopLen μ) 0, List.replicate (seriesBotLen g μ) 0⟩ :=
  rfl

/-- Symbol obtained by summing the row contributions over columns `i = 1, ..., μ₁` (using
`0`-indexed `j = i - 1` via `conjRowLen μ j`). -/
def closedSymbol {n : ℕ} (g : ClassicalSeries) (μ : n.Partition) : PartitionSymbol :=
  let m := (μ.parts.sort (· ≥ ·)).getD 0 0
  (List.range m).foldl
    (fun acc j ↦ acc + rowContrib g (seriesTopLen μ) (seriesBotLen g μ) (j + 1) (conjRowLen μ j))
    (zeroSymbolOfSeries g μ)

theorem closedSymbol_def {n : ℕ} (g : ClassicalSeries) (μ : n.Partition) :
    closedSymbol g μ =
      let m := (μ.parts.sort (· ≥ ·)).getD 0 0
      (List.range m).foldl
        (fun acc j ↦
          acc + rowContrib g (seriesTopLen μ) (seriesBotLen g μ) (j + 1) (conjRowLen μ j))
        (zeroSymbolOfSeries g μ) :=
  rfl

/-- Repaired closed symbol formula written explicitly using `closedProjTop`, `closedDeltaTop`,
`closedProjBot`, and `closedDeltaBot`. -/
def closedFormulaSymbol {n : ℕ} (g : ClassicalSeries) (μ : n.Partition) : PartitionSymbol :=
  let m := (μ.parts.sort (· ≥ ·)).getD 0 0
  let topLen := seriesTopLen μ
  let botLen := seriesBotLen g μ
  (List.range m).foldl
    (fun acc j ↦
      let S := conjRowLen μ j
      acc +
        (unitTopBlock topLen botLen (closedProjTop g (j + 1) S * closedDeltaTop S) +
          unitBotBlock topLen botLen (closedProjBot g (j + 1) S * closedDeltaBot S)))
    (zeroSymbolOfSeries g μ)

theorem closedFormulaSymbol_def {n : ℕ} (g : ClassicalSeries) (μ : n.Partition) :
    closedFormulaSymbol g μ =
      let m := (μ.parts.sort (· ≥ ·)).getD 0 0
      let topLen := seriesTopLen μ
      let botLen := seriesBotLen g μ
      (List.range m).foldl
        (fun acc j ↦
          let S := conjRowLen μ j
          acc +
            (unitTopBlock topLen botLen (closedProjTop g (j + 1) S * closedDeltaTop S) +
              unitBotBlock topLen botLen (closedProjBot g (j + 1) S * closedDeltaBot S)))
        (zeroSymbolOfSeries g μ) :=
  rfl

private theorem conjRowLen_le_len {n : ℕ} (μ : n.Partition) (j : ℕ) :
    conjRowLen μ j ≤ (μ.parts.sort (· ≥ ·)).length := by
  rw [conjRowLen_eq_card_filter_lt, Multiset.length_sort]
  exact Multiset.card_le_card (Multiset.filter_le _ _)

private theorem conjRowLen_div_le_lengths {n : ℕ} (g : ClassicalSeries) (μ : n.Partition) (j : ℕ)
    (hlen : g = .B → Odd (μ.parts.sort (· ≥ ·)).length)
    (hlenD : g = .D → Even (μ.parts.sort (· ≥ ·)).length) :
    (conjRowLen μ j + 1) / 2 ≤ seriesTopLen μ ∧
      conjRowLen μ j / 2 ≤ seriesBotLen g μ := by
  have hle := conjRowLen_le_len μ j
  cases g with
  | B =>
    obtain ⟨k, hk⟩ := hlen rfl
    simp only [seriesTopLen_def, seriesBotLen_def]
    omega
  | C =>
    simp only [seriesTopLen_def, seriesBotLen_def]
    omega
  | D =>
    obtain ⟨k, hk⟩ := hlenD rfl
    simp only [seriesTopLen_def, seriesBotLen_def]
    omega

/-- Equality between the explicit projection/delta closed formula `closedFormulaSymbol` and the
table-based `closedSymbol` for all partitions in types $B_n$, $C_n$, and $D_n$. -/
theorem closedFormulaSymbol_eq_closedSymbol {n : ℕ} (g : ClassicalSeries) (μ : n.Partition) :
    closedFormulaSymbol g μ = closedSymbol g μ := by
  rw [closedFormulaSymbol_def, closedSymbol_def]
  dsimp only
  congr 1
  funext acc j
  rw [rowContrib_eq_closedFormula_term]

/-! ### 3. Column truncation and inductive symbol equality -/

private def capList (k : ℕ) (xs : List ℕ) : List ℕ :=
  xs.map (min · k)

private lemma capList_zero (xs : List ℕ) : capList 0 xs = List.replicate xs.length 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [capList, List.map_cons, Nat.min_zero, List.length_cons, List.replicate_succ]
    exact congrArg (0 :: ·) ih

private lemma capList_of_le {k : ℕ} {xs : List ℕ} (hk : ∀ x ∈ xs, x ≤ k) :
    capList k xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [capList, List.map_cons, List.mem_cons] at hk ⊢
    rw [Nat.min_eq_left (hk x (Or.inl rfl)),
      show xs.map (min · k) = xs from ih fun y hy ↦ hk y (Or.inr hy)]

private lemma capList_length (k : ℕ) (xs : List ℕ) : (capList k xs).length = xs.length := by
  simp [capList]

private lemma capList_sortedGE (k : ℕ) {xs : List ℕ} (h : xs.SortedGE) :
    (capList k xs).SortedGE := by
  rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [capList, List.length_map] at hi hj
  simp only [capList, List.getElem_map]
  have hle := (List.pairwise_iff_getElem.mp h.pairwise) i j hi hj hij
  omega

private lemma capList_snoc_zero (k : ℕ) (xs : List ℕ) :
    capList k (xs ++ [0]) = capList k xs ++ [0] := by
  simp [capList]

private lemma capList_paddedParts (g : ClassicalSeries) (k : ℕ) (l : List ℕ) :
    capList k (paddedParts g l) = paddedParts g (capList k l) := by
  cases g with
  | B => rfl
  | C =>
    simp only [paddedParts_C, capList_length]
    split_ifs
    · rfl
    · exact capList_snoc_zero k l
  | D => exact capList_snoc_zero k l

private lemma addOnesColList_append_of_le' {s : ℕ} {xs ys : List ℕ} (hs : s ≤ xs.length) :
    addOnesColList s (xs ++ ys) = addOnesColList s xs ++ ys := by
  induction s generalizing xs with
  | zero => rfl
  | succ s ih =>
    cases xs with
    | nil => simp at hs
    | cons x xs =>
      simp only [List.cons_append, addOnesColList_succ_cons]
      exact congrArg ((x + 1) :: ·) (ih (by simpa using hs))

private lemma paddedParts_addOnesColList' (g : ClassicalSeries) {s : ℕ} {xs : List ℕ}
    (hs : s ≤ xs.length) :
    paddedParts g (addOnesColList s xs) = addOnesColList s (paddedParts g xs) := by
  have hlen : (addOnesColList s xs).length = xs.length := addOnesColList_length_of_le hs
  cases g with
  | B => rfl
  | C =>
    simp only [paddedParts_C, hlen]
    split_ifs
    · rfl
    · exact (addOnesColList_append_of_le' hs).symm
  | D => exact (addOnesColList_append_of_le' hs).symm

private lemma sortedGE_split_gt (k : ℕ) (u : List ℕ) (hu : u.SortedGE) :
    ∃ a b, u = a ++ b ∧ (∀ x ∈ a, k < x) ∧ (∀ x ∈ b, x ≤ k) := by
  induction u with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons x u ih =>
    obtain ⟨a, b, rfl, ha, hb⟩ := ih hu.pairwise.tail.sortedGE
    by_cases hx : k < x
    · exact ⟨x :: a, b, rfl, fun y hy ↦ by
        rcases List.mem_cons.mp hy with rfl | hy <;> [exact hx; exact ha y hy], hb⟩
    · refine ⟨[], x :: (a ++ b), rfl, by simp, fun y hy ↦ ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · have hxy := (List.pairwise_cons.mp hu.pairwise).1 y hy
        omega

private lemma length_filter_lt_eq_conjRowLen {n : ℕ} (μ : n.Partition) (k : ℕ) :
    ((μ.parts.sort (· ≥ ·)).filter (k < ·)).length = conjRowLen μ k := by
  rw [conjRowLen_eq_card_filter_lt, ← Multiset.coe_card, ← Multiset.filter_coe,
    Multiset.sort_eq]

private lemma getElem_lt_iff_lt_conjRowLen {n : ℕ} (μ : n.Partition) (k i : ℕ)
    (hi : i < (μ.parts.sort (· ≥ ·)).length) :
    k < (μ.parts.sort (· ≥ ·))[i] ↔ i < conjRowLen μ k := by
  set l := μ.parts.sort (· ≥ ·)
  have hsort : l.SortedGE := (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE
  obtain ⟨a, b, hEq, ha, hb⟩ := sortedGE_split_gt k l hsort
  have hfilt : l.filter (k < ·) = a := by
    rw [hEq, List.filter_append,
      List.filter_eq_self.mpr (fun x hx ↦ decide_eq_true (ha x hx)),
      List.filter_eq_nil_iff.mpr (fun x hx ↦ by have := hb x hx; simp; omega), List.append_nil]
  have hlen_c : conjRowLen μ k = a.length := by
    rw [← length_filter_lt_eq_conjRowLen μ k, hfilt]
  rw [hlen_c]
  have hget : l[i] = (a ++ b)[i]'(by simpa [← hEq] using hi) := by
    congr 1
  rw [hget]
  constructor
  · intro hki
    by_contra hge
    have hle : a.length ≤ i := Nat.le_of_not_lt hge
    rw [List.getElem_append_right hle] at hki
    have hmem : b[i - a.length]'(by
        have hlen_ab : (a ++ b).length = l.length := by rw [← hEq]
        simp only [List.length_append] at hlen_ab
        omega) ∈ b := List.getElem_mem _
    have := hb _ hmem
    omega
  · intro hia
    rw [List.getElem_append_left hia]
    exact ha _ (List.getElem_mem hia)

private lemma capList_succ_parts {n : ℕ} (μ : n.Partition) (k : ℕ) :
    capList (k + 1) (μ.parts.sort (· ≥ ·)) =
      addOnesColList (conjRowLen μ k) (capList k (μ.parts.sort (· ≥ ·))) := by
  set l := μ.parts.sort (· ≥ ·)
  have hle : conjRowLen μ k ≤ l.length := conjRowLen_le_len μ k
  have hlenR : (addOnesColList (conjRowLen μ k) (capList k l)).length = l.length := by
    rw [addOnesColList_length_of_le (by rw [capList_length]; exact hle), capList_length]
  refine List.ext_getElem (by rw [capList_length, hlenR]) fun i hi1 hi2 ↦ ?_
  have hil : i < l.length := by simpa [capList_length] using hi1
  rw [addOnesColList_getElem_of_le (by rw [capList_length]; exact hle) (by
    rw [capList_length]; exact hil)]
  simp only [capList, List.getElem_map]
  have hlt_iff := getElem_lt_iff_lt_conjRowLen μ k i hil
  split_ifs with hic
  · have hki : k < l[i] := hlt_iff.mpr hic
    omega
  · have hle_k : l[i] ≤ k := Nat.le_of_not_lt (fun h ↦ hic (hlt_iff.mp h))
    omega

private lemma capList_succ_paddedParts (g : ClassicalSeries) {n : ℕ} (μ : n.Partition) (k : ℕ) :
    capList (k + 1) (paddedParts g (μ.parts.sort (· ≥ ·))) =
      addOnesColList (conjRowLen μ k) (capList k (paddedParts g (μ.parts.sort (· ≥ ·)))) := by
  rw [capList_paddedParts, capList_paddedParts, capList_succ_parts,
    paddedParts_addOnesColList' g (by rw [capList_length]; exact conjRowLen_le_len μ k)]

private lemma capList_paddedParts_const_prefix (g : ClassicalSeries) {n : ℕ} (μ : n.Partition)
    (k : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ conjRowLen μ (k - 1)) :
    let xs := capList k (paddedParts g (μ.parts.sort (· ≥ ·)))
    xs.headD 0 = k ∧
      ∀ i < conjRowLen μ (k - 1), i < xs.length ∧ xs.getD i 0 = xs.headD 0 := by
  set l := μ.parts.sort (· ≥ ·)
  set xs := capList k (paddedParts g l)
  have hlen_l : conjRowLen μ (k - 1) ≤ l.length := conjRowLen_le_len μ (k - 1)
  have hl0 : 0 < l.length := by omega
  have hle_xs : l.length ≤ (paddedParts g l).length := by
    cases g with
    | B => rw [paddedParts_B]
    | C => rw [paddedParts_C]; split_ifs <;> simp
    | D => rw [paddedParts_D]; simp
  have h0_lt : k - 1 < l[0]'hl0 := (getElem_lt_iff_lt_conjRowLen μ (k - 1) 0 hl0).mpr hm
  have hhead_xs : xs.headD 0 = k := by
    have hxs_pos : 0 < xs.length := by rw [capList_length]; omega
    have h0eq : xs[0]'hxs_pos = k := by
      simp only [xs, capList, List.getElem_map]
      have hp0 : (paddedParts g l)[0]'(by omega) = l[0]'hl0 := by
        cases g with
        | B => rfl
        | C =>
          simp only [paddedParts_C]
          split_ifs
          · rfl
          · exact List.getElem_append_left hl0
        | D => exact List.getElem_append_left hl0
      rw [hp0]
      omega
    cases hxs : xs with
    | nil => simp [hxs] at hxs_pos
    | cons a t =>
      simp only [List.headD_cons]
      have h0' : (a :: t)[0]'(by simp) = a := rfl
      simpa [hxs] using h0eq
  refine ⟨hhead_xs, fun i hi ↦ ⟨by rw [capList_length]; omega, ?_⟩⟩
  have hil : i < l.length := by omega
  have hxi_len : i < xs.length := by rw [capList_length]; omega
  rw [List.getD_eq_getElem _ _ hxi_len, hhead_xs]
  simp only [xs, capList, List.getElem_map]
  have hp_i : (paddedParts g l)[i]'(by omega) = l[i]'hil := by
    cases g with
    | B => rfl
    | C =>
      simp only [paddedParts_C]
      split_ifs
      · rfl
      · exact List.getElem_append_left hil
    | D => exact List.getElem_append_left hil
  have hik : k - 1 < l[i]'hil := (getElem_lt_iff_lt_conjRowLen μ (k - 1) i hil).mpr hi
  rw [hp_i]
  omega

private lemma capList_paddedParts_sortedGE (g : ClassicalSeries) {n : ℕ} (μ : n.Partition)
    (k : ℕ) : (capList k (paddedParts g (μ.parts.sort (· ≥ ·)))).SortedGE := by
  refine capList_sortedGE k ?_
  have hsort : (μ.parts.sort (· ≥ ·)).SortedGE :=
    (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE
  have hsnoc : ∀ u : List ℕ, u.SortedGE → (u ++ [0]).SortedGE := fun u hu ↦ by
    rw [List.sortedGE_iff_pairwise, List.pairwise_append]
    refine ⟨hu.pairwise, List.pairwise_singleton _ _, fun a _ b hb ↦ ?_⟩
    rw [List.mem_singleton.mp hb]
    exact Nat.zero_le a
  cases g with
  | B => exact hsort
  | C =>
    rw [paddedParts_C]
    split_ifs
    · exact hsort
    · exact hsnoc _ hsort
  | D => exact hsnoc _ hsort

private lemma conjRowLen_pos_of_lt_max {n : ℕ} (μ : n.Partition) {k : ℕ}
    (hk : k < (μ.parts.sort (· ≥ ·)).getD 0 0) : 1 ≤ conjRowLen μ k := by
  set l := μ.parts.sort (· ≥ ·)
  have hl0 : 0 < l.length := by
    by_contra hge
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hnil] at hk
  rw [List.getD_eq_getElem _ _ hl0] at hk
  have h0 : 0 < conjRowLen μ k := (getElem_lt_iff_lt_conjRowLen μ k 0 hl0).mp hk
  omega

private lemma conjRowLen_antitone {n : ℕ} (μ : n.Partition) {i j : ℕ} (hij : i ≤ j) :
    conjRowLen μ j ≤ conjRowLen μ i := by
  rw [conjRowLen_eq_card_filter_lt, conjRowLen_eq_card_filter_lt]
  refine Multiset.card_le_card (Multiset.le_iff_count.mpr fun x ↦ ?_)
  simp only [Multiset.count_filter]
  split_ifs <;> omega

private lemma rawSymbol_capList_pair_step (g : ClassicalSeries) {n : ℕ} (μ : n.Partition) (k : ℕ)
    (hk2 : k + 1 < (μ.parts.sort (· ≥ ·)).getD 0 0)
    (hcol : colOffsetParity g (k + 1) = 0)
    (hpar : conjRowLen μ k % 2 = conjRowLen μ (k + 1) % 2)
    (hlenB : g = .B → Odd (μ.parts.sort (· ≥ ·)).length)
    (hlenD : g = .D → Even (μ.parts.sort (· ≥ ·)).length)
    (hmod : ((capList k (paddedParts g (μ.parts.sort (· ≥ ·)))).length +
      (capList k (paddedParts g (μ.parts.sort (· ≥ ·)))).headD 0) % 2 = 0)
    (hsym_len :
      (rawSymbol (capList k (paddedParts g (μ.parts.sort (· ≥ ·))))).top.length = seriesTopLen μ ∧
      (rawSymbol (capList k (paddedParts g (μ.parts.sort (· ≥ ·))))).bot.length =
        seriesBotLen g μ) :
    ((capList (k + 2) (paddedParts g (μ.parts.sort (· ≥ ·)))).length +
      (capList (k + 2) (paddedParts g (μ.parts.sort (· ≥ ·)))).headD 0) % 2 = 0 ∧
      ((rawSymbol (capList (k + 2) (paddedParts g (μ.parts.sort (· ≥ ·))))).top.length =
          seriesTopLen μ ∧
        (rawSymbol (capList (k + 2) (paddedParts g (μ.parts.sort (· ≥ ·))))).bot.length =
          seriesBotLen g μ) ∧
      rawSymbol (capList (k + 2) (paddedParts g (μ.parts.sort (· ≥ ·)))) =
        rawSymbol (capList k (paddedParts g (μ.parts.sort (· ≥ ·)))) +
          rowContrib g (seriesTopLen μ) (seriesBotLen g μ) (k + 1) (conjRowLen μ k) +
          rowContrib g (seriesTopLen μ) (seriesBotLen g μ) (k + 2) (conjRowLen μ (k + 1)) := by
  set l := μ.parts.sort (· ≥ ·)
  set xs := paddedParts g l
  set xk := capList k xs
  set xk1 := capList (k + 1) xs
  set xk2 := capList (k + 2) xs
  have hS1_pos : 1 ≤ conjRowLen μ k :=
    conjRowLen_pos_of_lt_max μ (Nat.lt_of_succ_lt hk2)
  have hS2_pos : 1 ≤ conjRowLen μ (k + 1) := conjRowLen_pos_of_lt_max μ hk2
  have hS2_le_S1 : conjRowLen μ (k + 1) ≤ conjRowLen μ k :=
    conjRowLen_antitone μ (Nat.le_succ k)
  have hpref_k : ∀ i < conjRowLen μ k, i < xk.length ∧ xk.getD i 0 = xk.headD 0 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · intro i hi
      have hlen_l : conjRowLen μ 0 ≤ l.length := conjRowLen_le_len μ 0
      have hle_xs : l.length ≤ xs.length := by
        cases g <;> simp [xs]; split_ifs <;> simp
      have hxk0 : xk = List.replicate xs.length 0 := capList_zero xs
      have hix : i < xk.length := by rw [capList_length]; omega
      refine ⟨hix, ?_⟩
      rw [hxk0, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
      cases hxl : xs.length with
      | zero => omega
      | succ _ => rfl
    · have hkm : 1 ≤ conjRowLen μ (k - 1) :=
        hS1_pos.trans (conjRowLen_antitone μ (Nat.sub_le k 1))
      have hpr := (capList_paddedParts_const_prefix g μ k hk_pos hkm).2
      intro i hi
      exact hpr i (lt_of_lt_of_le hi (conjRowLen_antitone μ (Nat.sub_le k 1)))
  have hpr1 := capList_paddedParts_const_prefix g μ (k + 1) (by omega) hS1_pos
  have hpr2 := capList_paddedParts_const_prefix g μ (k + 2) (by omega) hS2_pos
  simp only [Nat.add_sub_cancel] at hpr1 hpr2
  have hxk_sort : xk.SortedGE := capList_paddedParts_sortedGE g μ k
  have hxk1_sort : xk1.SortedGE := capList_paddedParts_sortedGE g μ (k + 1)
  have hstep1 : xk1 = addOnesColList (conjRowLen μ k) xk := capList_succ_paddedParts g μ k
  have hstep2 : xk2 = addOnesColList (conjRowLen μ (k + 1)) xk1 :=
    capList_succ_paddedParts g μ (k + 1)
  have hmod2 : (xk2.length + xk2.headD 0) % 2 = 0 := by
    have hlen_eq : xk2.length = xk.length := by simp [xk2, xk, capList_length]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hxk0 : xk = List.replicate xs.length 0 := capList_zero xs
      have hhead0 : xk.headD 0 = 0 := by
        rw [hxk0]
        cases hxl : xs.length with
        | zero => rfl
        | succ _ => rfl
      rw [hlen_eq, hpr2.1]
      rw [hhead0] at hmod
      omega
    · have hkm : 1 ≤ conjRowLen μ (k - 1) :=
        hS1_pos.trans (conjRowLen_antitone μ (Nat.sub_le k 1))
      have hpr0 := capList_paddedParts_const_prefix g μ k hk_pos hkm
      rw [hlen_eq, hpr2.1]
      rw [hpr0.1] at hmod
      omega
  have hcol2 : colOffsetParity g (k + 2) = 1 := by
    rw [show k + 2 = (k + 1) + 1 by omega, colOffsetParity_succ, hcol]
  have hbd1 := conjRowLen_div_le_lengths g μ k hlenB hlenD
  have hbd2 := conjRowLen_div_le_lengths g μ (k + 1) hlenB hlenD
  have hsym_eq : rawSymbol xk2 =
      rawSymbol xk +
        rowContrib g (seriesTopLen μ) (seriesBotLen g μ) (k + 1) (conjRowLen μ k) +
        rowContrib g (seriesTopLen μ) (seriesBotLen g μ) (k + 2) (conjRowLen μ (k + 1)) := by
    rcases Nat.even_or_odd (conjRowLen μ k) with ⟨b, hb⟩ | ⟨b, hb⟩
    · have hS1_eq : conjRowLen μ k = 2 * b := by omega
      have hS2_even : Even (conjRowLen μ (k + 1)) := Nat.even_iff.mpr (by omega)
      obtain ⟨c, hc⟩ := hS2_even
      have hS2_eq : conjRowLen μ (k + 1) = 2 * c := by omega
      have hcb : c ≤ b := by omega
      have hL1 := lemma_Lsy hxk_sort b (fun i hi ↦ hpref_k i (by omega))
      have hL1_eq := hL1.2
      rw [ite_eq_right (by omega), ← hS1_eq, ← hstep1] at hL1_eq
      have hmod1 : (xk1.length + xk1.headD 0) % 2 = 1 := by
        have hlen_eq : xk1.length = xk.length := by simp [xk1, xk, capList_length]
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · have hxk0 : xk = List.replicate xs.length 0 := capList_zero xs
          have hhead0 : xk.headD 0 = 0 := by
            rw [hxk0]
            cases xs.length <;> rfl
          rw [hlen_eq, hpr1.1]
          rw [hhead0] at hmod
          omega
        · have hkm : 1 ≤ conjRowLen μ (k - 1) :=
            hS1_pos.trans (conjRowLen_antitone μ (Nat.sub_le k 1))
          have hpr0 := capList_paddedParts_const_prefix g μ k hk_pos hkm
          rw [hlen_eq, hpr1.1]
          rw [hpr0.1] at hmod
          omega
      have hL2 := lemma_Lsy hxk1_sort c (fun i hi ↦ hpr1.2 i (by omega))
      have hL2_eq := hL2.2
      rw [ite_eq_left hmod1, ← hS2_eq, ← hstep2] at hL2_eq
      rw [hL2_eq, hL1_eq, hsym_len.1, hsym_len.2]
      have hmid : (rawSymbol xk + unitBotBlock (seriesTopLen μ) (seriesBotLen g μ) b).top.length =
          seriesTopLen μ ∧
          (rawSymbol xk + unitBotBlock (seriesTopLen μ) (seriesBotLen g μ) b).bot.length =
          seriesBotLen g μ := by
        rw [add_top, add_bot, rightAddList_length, rightAddList_length,
          unitBotBlock_top_length, unitBotBlock_bot_length (by omega), hsym_len.1, hsym_len.2,
          max_self, max_self]
        exact ⟨rfl, rfl⟩
      rw [hmid.1, hmid.2]
      have hr1 : rowContrib g (seriesTopLen μ) (seriesBotLen g μ) (k + 1) (conjRowLen μ k) =
          unitBotBlock (seriesTopLen μ) (seriesBotLen g μ) b := by
        rw [rowContrib_def, ite_eq_right (by omega), hS1_eq, Nat.mul_div_right _ (by decide)]
      have hr2 : rowContrib g (seriesTopLen μ) (seriesBotLen g μ) (k + 2) (conjRowLen μ (k + 1)) =
          unitTopBlock (seriesTopLen μ) (seriesBotLen g μ) c := by
        rw [rowContrib_def, ite_eq_left (by omega), hS2_eq]
        congr 1
        omega
      rw [hr1, hr2]
    · have hS1_eq : conjRowLen μ k = 2 * b + 1 := by omega
      have hS2_odd : Odd (conjRowLen μ (k + 1)) := Nat.odd_iff.mpr (by omega)
      obtain ⟨c, hc⟩ := hS2_odd
      have hS2_eq : conjRowLen μ (k + 1) = 2 * c + 1 := by omega
      have hcb : c ≤ b := by omega
      have hpair := rawSymbol_addOnes_oddPair hxk_sort hmod hcb (fun i hi ↦ hpref_k i (by omega))
      rw [← hS1_eq, ← hstep1, ← hS2_eq, ← hstep2, hsym_len.1, hsym_len.2] at hpair
      have hr1 : rowContrib g (seriesTopLen μ) (seriesBotLen g μ) (k + 1) (conjRowLen μ k) =
          unitTopBlock (seriesTopLen μ) (seriesBotLen g μ) (b + 1) := by
        rw [rowContrib_def, ite_eq_left (by omega), hS1_eq]
        congr 1
        omega
      have hr2 : rowContrib g (seriesTopLen μ) (seriesBotLen g μ) (k + 2) (conjRowLen μ (k + 1)) =
          unitBotBlock (seriesTopLen μ) (seriesBotLen g μ) c := by
        rw [rowContrib_def, ite_eq_right (by omega), hS2_eq]
        congr 1
        omega
      rw [hr1, hr2, hpair.2]
  have hnew_len : (rawSymbol xk2).top.length = seriesTopLen μ ∧
      (rawSymbol xk2).bot.length = seriesBotLen g μ := by
    rw [hsym_eq, add_top, add_bot, rightAddList_length, rightAddList_length,
      add_top, add_bot, rightAddList_length, rightAddList_length, hsym_len.1, hsym_len.2]
    have hrc1 : (rowContrib g (seriesTopLen μ) (seriesBotLen g μ) (k + 1)
          (conjRowLen μ k)).top.length = seriesTopLen μ ∧
        (rowContrib g (seriesTopLen μ) (seriesBotLen g μ) (k + 1)
          (conjRowLen μ k)).bot.length = seriesBotLen g μ := by
      rw [rowContrib_def]
      split_ifs
      · exact ⟨unitTopBlock_top_length hbd1.1, unitTopBlock_bot_length _ _ _⟩
      · exact ⟨unitBotBlock_top_length _ _ _, unitBotBlock_bot_length hbd1.2⟩
    have hrc2 : (rowContrib g (seriesTopLen μ) (seriesBotLen g μ) (k + 2)
          (conjRowLen μ (k + 1))).top.length = seriesTopLen μ ∧
        (rowContrib g (seriesTopLen μ) (seriesBotLen g μ) (k + 2)
          (conjRowLen μ (k + 1))).bot.length = seriesBotLen g μ := by
      rw [rowContrib_def]
      split_ifs
      · exact ⟨unitTopBlock_top_length hbd2.1, unitTopBlock_bot_length _ _ _⟩
      · exact ⟨unitBotBlock_top_length _ _ _, unitBotBlock_bot_length hbd2.2⟩
    rw [hrc1.1, hrc1.2, hrc2.1, hrc2.2, max_self, max_self, max_self, max_self]
    exact ⟨rfl, rfl⟩
  exact ⟨hmod2, hnew_len, hsym_eq⟩

private lemma rawSymbol_capList_last_even_step (g : ClassicalSeries) {n : ℕ} (μ : n.Partition)
    (k : ℕ) (hk : k < (μ.parts.sort (· ≥ ·)).getD 0 0)
    (hcol : colOffsetParity g (k + 1) = 0)
    (heven : Even (conjRowLen μ k))
    (hmod : ((capList k (paddedParts g (μ.parts.sort (· ≥ ·)))).length +
      (capList k (paddedParts g (μ.parts.sort (· ≥ ·)))).headD 0) % 2 = 0)
    (hsym_len :
      (rawSymbol (capList k (paddedParts g (μ.parts.sort (· ≥ ·))))).top.length = seriesTopLen μ ∧
      (rawSymbol (capList k (paddedParts g (μ.parts.sort (· ≥ ·))))).bot.length =
        seriesBotLen g μ) :
    rawSymbol (capList (k + 1) (paddedParts g (μ.parts.sort (· ≥ ·)))) =
      rawSymbol (capList k (paddedParts g (μ.parts.sort (· ≥ ·)))) +
        rowContrib g (seriesTopLen μ) (seriesBotLen g μ) (k + 1) (conjRowLen μ k) := by
  set l := μ.parts.sort (· ≥ ·)
  set xs := paddedParts g l
  set xk := capList k xs
  set xk1 := capList (k + 1) xs
  have hS1_pos : 1 ≤ conjRowLen μ k := conjRowLen_pos_of_lt_max μ hk
  have hpref_k : ∀ i < conjRowLen μ k, i < xk.length ∧ xk.getD i 0 = xk.headD 0 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · intro i hi
      have hlen_l : conjRowLen μ 0 ≤ l.length := conjRowLen_le_len μ 0
      have hle_xs : l.length ≤ xs.length := by
        cases g <;> simp [xs]; split_ifs <;> simp
      have hxk0 : xk = List.replicate xs.length 0 := capList_zero xs
      have hix : i < xk.length := by rw [capList_length]; omega
      refine ⟨hix, ?_⟩
      rw [hxk0, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
      cases xs.length <;> rfl
    · have hkm : 1 ≤ conjRowLen μ (k - 1) :=
        hS1_pos.trans (conjRowLen_antitone μ (Nat.sub_le k 1))
      have hpr := (capList_paddedParts_const_prefix g μ k hk_pos hkm).2
      intro i hi
      exact hpr i (lt_of_lt_of_le hi (conjRowLen_antitone μ (Nat.sub_le k 1)))
  obtain ⟨b, hb⟩ := heven
  have hS1_eq : conjRowLen μ k = 2 * b := by omega
  have hxk_sort : xk.SortedGE := capList_paddedParts_sortedGE g μ k
  have hstep1 : xk1 = addOnesColList (conjRowLen μ k) xk := capList_succ_paddedParts g μ k
  have hL1 := lemma_Lsy hxk_sort b (fun i hi ↦ hpref_k i (by omega))
  have hL1_eq := hL1.2
  rw [ite_eq_right (by omega), ← hS1_eq, ← hstep1] at hL1_eq
  rw [hL1_eq, hsym_len.1, hsym_len.2]
  have hr1 : rowContrib g (seriesTopLen μ) (seriesBotLen g μ) (k + 1) (conjRowLen μ k) =
      unitBotBlock (seriesTopLen μ) (seriesBotLen g μ) b := by
    rw [rowContrib_def, ite_eq_right (by omega), hS1_eq, Nat.mul_div_right _ (by decide)]
  rw [hr1]

private lemma foldl_range'_eq_capList (g : ClassicalSeries) {n : ℕ} (μ : n.Partition)
    (hlenB : g = .B → Odd (μ.parts.sort (· ≥ ·)).length)
    (hlenD : g = .D → Even (μ.parts.sort (· ≥ ·)).length)
    (hpair : ∀ j, colOffsetParity g (j + 1) = 0 →
      j + 1 < (μ.parts.sort (· ≥ ·)).getD 0 0 →
      conjRowLen μ j % 2 = conjRowLen μ (j + 1) % 2)
    (hlast : ∀ j, colOffsetParity g (j + 1) = 0 →
      j + 1 = (μ.parts.sort (· ≥ ·)).getD 0 0 →
      Even (conjRowLen μ j)) :
    ∀ d k : ℕ, k + d = (μ.parts.sort (· ≥ ·)).getD 0 0 →
      colOffsetParity g (k + 1) = 0 →
      ((capList k (paddedParts g (μ.parts.sort (· ≥ ·)))).length +
        (capList k (paddedParts g (μ.parts.sort (· ≥ ·)))).headD 0) % 2 = 0 →
      ((rawSymbol (capList k (paddedParts g (μ.parts.sort (· ≥ ·))))).top.length =
          seriesTopLen μ ∧
        (rawSymbol (capList k (paddedParts g (μ.parts.sort (· ≥ ·))))).bot.length =
          seriesBotLen g μ) →
      (List.range' k d).foldl
        (fun acc j ↦
          acc + rowContrib g (seriesTopLen μ) (seriesBotLen g μ) (j + 1) (conjRowLen μ j))
        (rawSymbol (capList k (paddedParts g (μ.parts.sort (· ≥ ·))))) =
        symbolOfSeries g (μ.parts.sort (· ≥ ·)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k hkd hcol hmod hlen
    rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
    · have hd_eq : d = 0 := by omega
      subst hd_eq
      rw [Nat.add_zero] at hkd
      rw [List.range'_zero, List.foldl_nil]
      have hcap : capList k (paddedParts g (μ.parts.sort (· ≥ ·))) =
          paddedParts g (μ.parts.sort (· ≥ ·)) := by
        rw [capList_paddedParts, capList_of_le]
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have hsort := (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE
        have h0 : 0 < (μ.parts.sort (· ≥ ·)).length := Nat.zero_lt_of_lt hi
        have hle0 : (μ.parts.sort (· ≥ ·))[i] ≤ (μ.parts.sort (· ≥ ·))[0]'h0 := by
          rcases Nat.eq_zero_or_pos i with rfl | hi0
          · exact le_rfl
          · exact (List.pairwise_iff_getElem.mp hsort.pairwise) 0 i h0 hi hi0
        rw [hkd, List.getD_eq_getElem _ _ h0]
        exact hle0
      rw [hcap, symbolOfSeries_def]
    · rw [List.range'_one, List.foldl_cons, List.foldl_nil,
        ← rawSymbol_capList_last_even_step g μ k (by omega) hcol
          (hlast k hcol (by omega)) hmod hlen]
      have hcap : capList (k + 1) (paddedParts g (μ.parts.sort (· ≥ ·))) =
          paddedParts g (μ.parts.sort (· ≥ ·)) := by
        rw [capList_paddedParts, capList_of_le]
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have hsort := (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE
        have h0 : 0 < (μ.parts.sort (· ≥ ·)).length := Nat.zero_lt_of_lt hi
        have hle0 : (μ.parts.sort (· ≥ ·))[i] ≤ (μ.parts.sort (· ≥ ·))[0]'h0 := by
          rcases Nat.eq_zero_or_pos i with rfl | hi0
          · exact le_rfl
          · exact (List.pairwise_iff_getElem.mp hsort.pairwise) 0 i h0 hi hi0
        rw [← List.getD_eq_getElem _ _ h0, ← hkd] at hle0
        exact hle0
      rw [hcap, symbolOfSeries_def]
    · obtain ⟨r, hr⟩ : ∃ r, d = r + 2 := ⟨d - 2, by omega⟩
      subst hr
      rw [show List.range' k (r + 2) = k :: (k + 1) :: List.range' (k + 2) r by
        rw [List.range'_succ, List.range'_succ, show k + 1 + 1 = k + 2 by omega],
        List.foldl_cons, List.foldl_cons]
      have hstep := rawSymbol_capList_pair_step g μ k (by omega) hcol
        (hpair k hcol (by omega)) hlenB hlenD hmod hlen
      rw [← hstep.2.2]
      have hcol2 : colOffsetParity g (k + 2 + 1) = 0 := by
        rw [show k + 2 + 1 = (k + 2) + 1 by omega, colOffsetParity_succ,
          show k + 2 = (k + 1) + 1 by omega, colOffsetParity_succ, hcol]
      exact ih r (by omega) (k + 2) (by omega) hcol2 hstep.1 hstep.2.1

private lemma range_eq_range' (m : ℕ) : List.range m = List.range' 0 m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, ih, show m + 1 = m + 1 from rfl, List.range'_1_concat, Nat.zero_add]

private lemma range_eq_cons_range'_one {m : ℕ} (hm : 1 ≤ m) :
    List.range m = 0 :: List.range' 1 (m - 1) := by
  cases m with
  | zero => omega
  | succ m =>
    rw [range_eq_range', List.range'_succ, Nat.zero_add, Nat.add_sub_cancel]

/-- **Type-$B_n$ row-construction closed-formula theorem**: for any orthogonal partition `ν` of
`2 * n + 1`, the normalized symbol `symbolB ν` equals `closedSymbol .B ν`. -/
theorem symbolB_eq_closedSymbol {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsEvenPartEvenMult) : symbolB ν = closedSymbol .B ν := by
  obtain ⟨hodd0, hpairB, hlastB⟩ := prop_Pb hν
  obtain ⟨b0, hb0⟩ := hodd0
  set l := ν.parts.sort (· ≥ ·) with hl_def
  have hlen_odd : l.length = 2 * b0 + 1 := by
    rw [hl_def]
    simpa [conjRowLen_zero] using hb0
  have hm_pos : 1 ≤ l.getD 0 0 := by
    have hsum : l.sum = 2 * n + 1 := by rw [hl_def]; exact ν.sum_sort_parts
    cases hl : l with
    | nil => simp [hl] at hsum
    | cons a t =>
      have ha : 0 < a := ν.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (by
        rw [← hl_def, hl]; simp))
      exact ha
  have hcap1 : capList 1 (paddedParts .B l) = List.replicate (2 * b0 + 1) 1 := by
    rw [paddedParts_B]
    have h1 : ∀ (i : ℕ) (hi : i < l.length), l[i] ≥ 1 := fun i hi ↦
      ν.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (by
        rw [← hl_def]; exact List.getElem_mem hi))
    refine List.ext_getElem (by simp [capList, hlen_odd]) fun i hi1 hi2 ↦ ?_
    have hi_l : i < l.length := by simpa [capList] using hi1
    simp only [capList, List.getElem_map, List.getElem_replicate]
    have := h1 i hi_l
    omega
  have hsym1 : rawSymbol (capList 1 (paddedParts .B l)) =
      zeroSymbolOfSeries .B ν +
        rowContrib .B (seriesTopLen ν) (seriesBotLen .B ν) 1 (conjRowLen ν 0) := by
    have hconj0 : conjRowLen ν 0 = 2 * b0 + 1 := by
      rw [conjRowLen_zero, ← hl_def, hlen_odd]
    rw [hcap1, rawSymbol_replicate_one, zeroSymbolOfSeries_def, rowContrib_def,
      ite_eq_right (by simp only [colOffsetParity_B, hconj0]; omega),
      seriesTopLen_def, seriesBotLen_def, ← hl_def, hlen_odd, hconj0,
      show (2 * b0 + 1 + 1) / 2 = b0 + 1 by omega, show (2 * b0 + 1) / 2 = b0 by omega,
      rightAdd_replicate_zero_left]
    rw [unitBotBlock_def, padLeftList_of_le (by simp)]
    dsimp only
    rw [padLeftList_of_le (by simp), padLeftList_of_le (by simp)]
  have hmod1 : ((capList 1 (paddedParts .B l)).length +
      (capList 1 (paddedParts .B l)).headD 0) % 2 = 0 := by
    rw [hcap1, List.length_replicate, List.replicate_succ]
    simp
    omega
  have hlen1 : (rawSymbol (capList 1 (paddedParts .B l))).top.length = seriesTopLen ν ∧
      (rawSymbol (capList 1 (paddedParts .B l))).bot.length = seriesBotLen .B ν := by
    rw [hcap1, rawSymbol_replicate_one, unitBotBlock_top_length,
      unitBotBlock_bot_length le_rfl, seriesTopLen_def, seriesBotLen_def, ← hl_def, hlen_odd]
    dsimp only
    omega
  have hfold := foldl_range'_eq_capList .B ν
    (fun _ ↦ odd_length_of_isEvenPartEvenMult hν) (fun h ↦ by cases h)
    (fun j hcol _ ↦ by
      simp only [colOffsetParity_B] at hcol
      obtain ⟨r, hr⟩ := Nat.even_iff.mpr (by omega : (j + 1) % 2 = 0)
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · omega
      · have hj_eq : j = 2 * (r - 1) + 1 := by omega
        rw [hj_eq, show 2 * (r - 1) + 1 + 1 = 2 * (r - 1) + 2 by omega]
        exact hpairB (r - 1))
    (fun j hcol hj_eq ↦ by
      simp only [colOffsetParity_B] at hcol
      have hm_ev : Even ((ν.parts.sort (· ≥ ·)).getD 0 0) := by
        rw [← hj_eq]; exact Nat.even_iff.mpr hcol
      have hm_pos' : 1 ≤ (ν.parts.sort (· ≥ ·)).getD 0 0 := by rw [← hl_def]; exact hm_pos
      have hjm : j = (ν.parts.sort (· ≥ ·)).getD 0 0 - 1 := by omega
      rw [hjm]
      exact hlastB hm_pos' hm_ev)
    ((ν.parts.sort (· ≥ ·)).getD 0 0 - 1) 1
    (by have : 1 ≤ (ν.parts.sort (· ≥ ·)).getD 0 0 := by rw [← hl_def]; exact hm_pos
        omega)
    (by decide) hmod1 hlen1
  rw [symbolB_def, ← hfold, closedSymbol_def]
  dsimp only
  rw [← hl_def, range_eq_cons_range'_one hm_pos, List.foldl_cons, Nat.zero_add, ← hsym1]

/-- **Type-$C_n$ row-construction closed-formula theorem**: for any symplectic partition `μ` of
`2 * n`, the normalized symbol `symbolC μ` equals the row-contribution sum `closedSymbol .C μ`. -/
theorem symbolC_eq_closedSymbol {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsOddPartEvenMult) : symbolC μ = closedSymbol .C μ := by
  obtain ⟨hpairC, hlastC⟩ := prop_Pc hμ
  set l := μ.parts.sort (· ≥ ·) with hl_def
  rcases Nat.eq_zero_or_pos (l.getD 0 0) with hm0 | hm_pos
  · have hnil : l = [] := by
      cases hl : l with
      | nil => rfl
      | cons a t =>
        have ha : 0 < a := μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (by
          rw [← hl_def, hl]; simp))
        simp [hl] at hm0
        omega
    have hm0' : (μ.parts.sort (· ≥ ·)).getD 0 0 = 0 := by rw [← hl_def, hnil]; rfl
    rw [symbolC_def, symbolOfSeries_def, closedSymbol_def]
    dsimp only
    rw [hm0', List.range_zero, List.foldl_nil, zeroSymbolOfSeries_def, seriesTopLen_def,
      seriesBotLen_def, ← hl_def, hnil, paddedParts_C]
    decide
  · have hlen_even := paddedParts_C_length_even l
    have hcap0 : capList 0 (paddedParts .C l) = List.replicate (paddedParts .C l).length 0 :=
      capList_zero _
    have hsym0 : rawSymbol (capList 0 (paddedParts .C l)) = zeroSymbolOfSeries .C μ := by
      rw [hcap0, rawSymbol_replicate_zero, zeroSymbolOfSeries_def, seriesTopLen_def,
        seriesBotLen_def, paddedParts_C_length, ← hl_def, PartitionSymbol.ext_iff]
      exact ⟨congrArg (List.replicate · 0) (by omega),
        congrArg (List.replicate · 0) (by dsimp only; omega)⟩
    have hmod0 : ((capList 0 (paddedParts .C l)).length +
        (capList 0 (paddedParts .C l)).headD 0) % 2 = 0 := by
      rw [hcap0, List.length_replicate]
      obtain ⟨k, hk⟩ := hlen_even
      cases hpl : (paddedParts .C l).length with
      | zero => simp
      | succ p =>
        rw [List.replicate_succ, List.headD_cons]
        omega
    have hlen0 : (rawSymbol (capList 0 (paddedParts .C l))).top.length = seriesTopLen μ ∧
        (rawSymbol (capList 0 (paddedParts .C l))).bot.length = seriesBotLen .C μ := by
      rw [hsym0, zeroSymbolOfSeries_def, List.length_replicate, List.length_replicate,
        seriesTopLen_def, seriesBotLen_def]
      exact ⟨rfl, rfl⟩
    have hfold := foldl_range'_eq_capList .C μ
      (fun h ↦ by cases h) (fun h ↦ by cases h)
      (fun j hcol _ ↦ by
        simp only [colOffsetParity_C] at hcol
        obtain ⟨r, hr⟩ := Nat.even_iff.mpr hcol
        have hj_eq : j = 2 * (r - 1) := by omega
        rw [hj_eq]
        exact hpairC (r - 1))
      (fun j hcol hj_eq ↦ by
        simp only [colOffsetParity_C] at hcol
        have hm_odd : Odd ((μ.parts.sort (· ≥ ·)).getD 0 0) := by
          rw [← hj_eq]
          exact Nat.odd_iff.mpr (by omega)
        have hjm : j = (μ.parts.sort (· ≥ ·)).getD 0 0 - 1 := by omega
        rw [hjm]
        exact hlastC hm_odd)
      ((μ.parts.sort (· ≥ ·)).getD 0 0) 0 (Nat.zero_add _) (by decide) hmod0 hlen0
    rw [← range_eq_range'] at hfold
    rw [symbolC_def, ← hfold, closedSymbol_def]
    dsimp only
    rw [← hl_def, ← hsym0]

/-- **Type-$D_n$ row-construction closed-formula theorem**: for any orthogonal partition `μ` of
`2 * n`, the normalized symbol `symbolD μ` equals the row-contribution sum `closedSymbol .D μ`. -/
theorem symbolD_eq_closedSymbol {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsEvenPartEvenMult) : symbolD μ = closedSymbol .D μ := by
  obtain ⟨hev0, hpairD, hlastD⟩ := prop_Pd hμ
  set l := μ.parts.sort (· ≥ ·) with hl_def
  rcases Nat.eq_zero_or_pos (l.getD 0 0) with hm0 | hm_pos
  · have hnil : l = [] := by
      cases hl : l with
      | nil => rfl
      | cons a t =>
        have ha : 0 < a := μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (by
          rw [← hl_def, hl]; simp))
        simp [hl] at hm0
        omega
    have hm0' : (μ.parts.sort (· ≥ ·)).getD 0 0 = 0 := by rw [← hl_def, hnil]; rfl
    rw [symbolD_def, symbolOfSeries_def, closedSymbol_def]
    dsimp only
    rw [hm0', List.range_zero, List.foldl_nil, zeroSymbolOfSeries_def, seriesTopLen_def,
      seriesBotLen_def, ← hl_def, hnil, paddedParts_D]
    decide
  · obtain ⟨topLen, htopLen⟩ := hev0
    have hlen_l : l.length = 2 * topLen := by
      have hlen_c : (μ.parts.sort (· ≥ ·)).length = topLen + topLen := by
        simpa [conjRowLen_zero] using htopLen
      rw [hl_def, hlen_c]
      omega
    have htop_eq : seriesTopLen μ = topLen := by
      rw [seriesTopLen_def, ← hl_def, hlen_l]
      omega
    have hbot_eq : seriesBotLen .D μ = topLen + 1 := by
      rw [seriesBotLen_def, ← hl_def, hlen_l, show 2 * topLen / 2 = topLen by omega]
    have htop_pos : 1 ≤ topLen := by
      rcases Nat.eq_zero_or_pos topLen with rfl | htp
      · have hnil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp [hnil] at hm_pos
      · exact htp
    have hcap0 : capList 0 (paddedParts .D l) = List.replicate (2 * topLen + 1) 0 := by
      rw [capList_zero, paddedParts_D, List.length_append, List.length_singleton, hlen_l]
    have hcap1 : capList 1 (paddedParts .D l) = List.replicate (2 * topLen) 1 ++ [0] := by
      rw [paddedParts_D, capList_snoc_zero]
      congr 1
      refine List.ext_getElem (by simp [capList, hlen_l]) fun i hi1 hi2 ↦ ?_
      have hi_l : i < l.length := by simpa [capList] using hi1
      simp only [capList, List.getElem_map, List.getElem_replicate]
      have hl_i : 1 ≤ l[i]'hi_l :=
        μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (by
          rw [← hl_def]; exact List.getElem_mem hi_l))
      omega
    have hsym0 : rawSymbol (capList 0 (paddedParts .D l)) = zeroSymbolOfSeries .D μ := by
      rw [hcap0, rawSymbol_replicate_zero, zeroSymbolOfSeries_def, htop_eq, hbot_eq,
        PartitionSymbol.ext_iff]
      exact ⟨congrArg (List.replicate · 0) (by omega), congrArg (List.replicate · 0) (by omega)⟩
    have hsym1 : rawSymbol (capList 1 (paddedParts .D l)) =
        zeroSymbolOfSeries .D μ +
          rowContrib .D (seriesTopLen μ) (seriesBotLen .D μ) 1 (conjRowLen μ 0) := by
      have hxs0_sort : (capList 0 (paddedParts .D l)).SortedGE :=
        capList_paddedParts_sortedGE .D μ 0
      have hpref0 : ∀ i < 2 * topLen,
          i < (capList 0 (paddedParts .D l)).length ∧
            (capList 0 (paddedParts .D l)).getD i 0 =
              (capList 0 (paddedParts .D l)).headD 0 := by
        intro i hi
        rw [hcap0]
        refine ⟨by simp; omega, ?_⟩
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate, List.replicate_succ]
        rfl
      have hL0 := lemma_Lsy hxs0_sort topLen hpref0
      have hL0_eq := hL0.2
      have hmod0 : ((capList 0 (paddedParts .D l)).length +
          (capList 0 (paddedParts .D l)).headD 0) % 2 = 1 := by
        rw [hcap0, List.length_replicate, List.replicate_succ]
        simp
      rw [ite_eq_left hmod0] at hL0_eq
      have hadd_eq : addOnesColList (2 * topLen) (capList 0 (paddedParts .D l)) =
          capList 1 (paddedParts .D l) := by
        rw [capList_succ_paddedParts, show conjRowLen μ 0 = 2 * topLen by
          rw [conjRowLen_zero, ← hl_def]; exact hlen_l]
      have hlen0_top : (rawSymbol (capList 0 (paddedParts .D l))).top.length = topLen := by
        rw [hsym0, zeroSymbolOfSeries_def, htop_eq, List.length_replicate]
      have hlen0_bot : (rawSymbol (capList 0 (paddedParts .D l))).bot.length = topLen + 1 := by
        rw [hsym0, zeroSymbolOfSeries_def, hbot_eq, List.length_replicate]
      have hconj0 : conjRowLen μ 0 = 2 * topLen := by
        rw [conjRowLen_zero, ← hl_def]; exact hlen_l
      have hne0 : (2 * topLen) % 2 ≠ colOffsetParity .D 1 := by
        rw [colOffsetParity_D]
        omega
      rw [← hadd_eq, hL0_eq, hlen0_top, hlen0_bot, hsym0, htop_eq, hbot_eq,
        rowContrib_def, hconj0, ite_eq_left hne0, show (2 * topLen + 1) / 2 = topLen by omega]
    have hmod1 : ((capList 1 (paddedParts .D l)).length +
        (capList 1 (paddedParts .D l)).headD 0) % 2 = 0 := by
      rw [hcap1, List.length_append, List.length_replicate, List.length_singleton]
      have hhd : (List.replicate (2 * topLen) 1 ++ [0]).headD 0 = 1 := by
        cases htl : topLen with
        | zero => omega
        | succ m =>
          rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, List.replicate_succ, List.cons_append]
          rfl
      rw [hhd]
      omega
    have hlen1 : (rawSymbol (capList 1 (paddedParts .D l))).top.length = seriesTopLen μ ∧
        (rawSymbol (capList 1 (paddedParts .D l))).bot.length = seriesBotLen .D μ := by
      rw [hsym1, add_top, add_bot, rightAddList_length, rightAddList_length,
        zeroSymbolOfSeries_def, List.length_replicate, List.length_replicate, htop_eq, hbot_eq]
      have hconj0 : conjRowLen μ 0 = 2 * topLen := by
        rw [conjRowLen_zero, ← hl_def]; exact hlen_l
      have hne0 : (2 * topLen) % 2 ≠ colOffsetParity .D 1 := by
        rw [colOffsetParity_D]
        omega
      have hrc : (rowContrib .D topLen (topLen + 1) 1 (conjRowLen μ 0)).top.length = topLen ∧
          (rowContrib .D topLen (topLen + 1) 1 (conjRowLen μ 0)).bot.length = topLen + 1 := by
        rw [rowContrib_def, hconj0, ite_eq_left hne0]
        exact ⟨unitTopBlock_top_length (by omega), unitTopBlock_bot_length _ _ _⟩
      rw [hrc.1, hrc.2, max_self, max_self]
      exact ⟨rfl, rfl⟩
    have hfold := foldl_range'_eq_capList .D μ
      (fun h ↦ by cases h) (fun _ ↦ even_length_of_isEvenPartEvenMult hμ)
      (fun j hcol _ ↦ by
        simp only [colOffsetParity_D] at hcol
        obtain ⟨r, hr⟩ := Nat.even_iff.mpr (by omega : (j + 1) % 2 = 0)
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · omega
        · have hj_eq : j = 2 * (r - 1) + 1 := by omega
          rw [hj_eq, show 2 * (r - 1) + 1 + 1 = 2 * (r - 1) + 2 by omega]
          exact hpairD (r - 1))
      (fun j hcol hj_eq ↦ by
        simp only [colOffsetParity_D] at hcol
        have hm_ev : Even ((μ.parts.sort (· ≥ ·)).getD 0 0) := by
          rw [← hj_eq]; exact Nat.even_iff.mpr (by omega)
        have hm_pos' : 1 ≤ (μ.parts.sort (· ≥ ·)).getD 0 0 := by rw [← hl_def]; exact hm_pos
        have hjm : j = (μ.parts.sort (· ≥ ·)).getD 0 0 - 1 := by omega
        rw [hjm]
        exact hlastD hm_pos' hm_ev)
      ((μ.parts.sort (· ≥ ·)).getD 0 0 - 1) 1
      (by have : 1 ≤ (μ.parts.sort (· ≥ ·)).getD 0 0 := by rw [← hl_def]; exact hm_pos
          omega)
      (by decide) hmod1 hlen1
    rw [symbolD_def, ← hfold, closedSymbol_def]
    dsimp only
    rw [← hl_def, range_eq_cons_range'_one hm_pos, List.foldl_cons, Nat.zero_add, ← hsym1]

/-- **Type-$B_n$ closed-formula theorem**: `symbolB ν = closedFormulaSymbol .B ν`
for every orthogonal partition `ν` of `2 * n + 1` (including every rigid partition). -/
theorem symbolB_eq_closedFormulaSymbol {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsEvenPartEvenMult) : symbolB ν = closedFormulaSymbol .B ν :=
  (symbolB_eq_closedSymbol hν).trans (closedFormulaSymbol_eq_closedSymbol .B ν).symm

/-- **Type-$C_n$ closed-formula theorem**:
`symbolC μ = closedFormulaSymbol .C μ` for every symplectic partition `μ` of `2 * n`. -/
theorem symbolC_eq_closedFormulaSymbol {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsOddPartEvenMult) : symbolC μ = closedFormulaSymbol .C μ :=
  (symbolC_eq_closedSymbol hμ).trans (closedFormulaSymbol_eq_closedSymbol .C μ).symm

/-- **Type-$D_n$ closed-formula theorem**:
`symbolD μ = closedFormulaSymbol .D μ` for every orthogonal partition `μ` of `2 * n`. -/
theorem symbolD_eq_closedFormulaSymbol {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsEvenPartEvenMult) : symbolD μ = closedFormulaSymbol .D μ :=
  (symbolD_eq_closedSymbol hμ).trans (closedFormulaSymbol_eq_closedSymbol .D μ).symm

end Papers.arxiv_1708_07084
