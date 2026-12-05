module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bao Shou, "Symbol Invariant of Partition
   and the Construction", arXiv:1708.07084, https://arxiv.org/abs/1708.07084. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   the package README.md.
-/

public import Papers.arxiv_1708_07084.ClosedFormula
public import Papers.arxiv_1708_07084.DualMaps
public import Papers.arxiv_1708_07084.DualMapYS

import Mathlib.Tactic.IntervalCases

/-!
# Rigid Counterexamples for Source Discrepancies and Worked Dual-Map Checks

This module constructs genuine classical rigid (and rigid special) partition witnesses under
standard Lean axioms for each mathematical discrepancy recorded in `README.md`
(`## Formalization Notes`), together with explicit worked evaluations of the dual maps
$X_S$ and $Y_S$.

## Main declarations

- **Closed symbol formula witnesses**: `printedProjTop`, `printedProjBot`, `printedTwoDeltaTop`,
  `printedTwoDeltaBot`, `exampleB10Part_isRigidSpecialTypeB`, `exampleB1RigidPart`,
  `exampleB1RigidPart_isRigidSpecialTypeB`, `exampleB1RigidPart_printed_closedFormula_ne`,
  `exampleB10Part_printed_delta_discrepancy`, `exampleB10Part_printed_paddingWidth_ne`.
- **Single-step odd-column witness**: `exampleB5RigidPart`, `exampleB5RigidPart_isRigidTypeB`,
  `exampleB5RigidPart_oddCol_step`.
- **Type-specific column-addition witnesses**: `exampleB17EvenHeadRigidPart`,
  `exampleB17EvenHeadRigidPart_isRigidTypeB`, `exampleB17EvenHeadRigidPart_lastEntry_discrepancy`,
  `exampleC11OddHeadRigidPart`, `exampleC11OddHeadRigidPart_isRigidTypeC`,
  `exampleC11OddHeadRigidPart_lastEntry_discrepancy`, `exampleD6EvenHeadRigidPart`,
  `exampleD6EvenHeadRigidPart_isRigidTypeD`, `exampleD6EvenHeadRigidPart_lastEntry_discrepancy`,
  `exampleC4ShortPrefixRigidPart`, `exampleC4ShortPrefixRigidPart_isRigidTypeC`,
  `exampleC4ShortPrefixRigidPart_prefix_discrepancy`, `exampleD9ShortPrefixRigidPart`,
  `exampleD9ShortPrefixRigidPart_isRigidTypeD`, `exampleD9ShortPrefixRigidPart_prefix_discrepancy`,
  `exampleB2BaseRigidPart`, `exampleB2BaseRigidPart_isRigidSpecialTypeB`,
  `exampleB2BaseRigidPart_evenPair_bot_entry`, `exampleD4BaseRigidPart`,
  `exampleD4BaseRigidPart_isRigidSpecialTypeD`, `exampleD4BaseRigidPart_oddPair_bot_entry`.
- **Dual-map domain and worked $X_S$ / $Y_S$ evaluations**: `exampleC2OddColsRigidPart`,
  `exampleC2OddColsRigidPart_isRigidTypeC`, `exampleC2OddColsRigidPart_hasOnlyOddCols`,
  `exampleC2OddColsRigidPart_props`, `mapYS_exampleC2OddColsRigidPart`, `mapXS_exampleB10Part`,
  `mapXS_exampleB10Part_props`.

## Source correspondence

- `main.tex` (Bao Shou, *Symbol Invariant of Partition and the
  Construction*, `arXiv:1708.07084v2`, CC0 1.0): Proposition 5 (lines 1168–1184), Propositions 1
  and 8 (lines 322–340, 1419–1437), Lemma 3.4 (Eq. (3.22), lines 967–981), Lemmas 3.7–3.17
  (Eqs. (3.31), (3.33), (3.42), (3.51), (3.58), lines 1057–1350), Eq. (2.4) (lines 386–390),
  and Eqs. (4.7)–(4.8) (lines 1532–1548).
-/

@[expose] public section

namespace Papers.arxiv_1708_07084

open Nat.Partition

/-! ### 1. Finite list-to-partition verification helpers -/

private lemma count_eq_zero_of_headD_lt {l : List ℕ} (hsort : l.SortedGE) {k : ℕ}
    (hk : l.headD 0 < k) : l.count k = 0 := by
  refine List.count_eq_zero.mpr fun hmem ↦ ?_
  cases l with
  | nil => simp at hmem
  | cons x xs =>
    simp only [List.headD_cons] at hk
    rcases List.mem_cons.mp hmem with rfl | hxs
    · omega
    · have := (List.pairwise_cons.mp hsort.pairwise).1 k hxs; omega

private lemma sort_of_eq_ofList {N : ℕ} {μ : N.Partition} {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x)
    (hsort : l.SortedGE) {hsum : l.sum = N} (hμ : μ = ofList l hsum) :
    μ.parts.sort (· ≥ ·) = l := by
  subst hμ; exact sort_ofList_of_sortedGE_pos l hpos hsort hsum

private lemma count_of_eq_ofList {N : ℕ} {μ : N.Partition} {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x)
    {hsum : l.sum = N} (hμ : μ = ofList l hsum) (k : ℕ) : μ.parts.count k = l.count k := by
  subst hμ; rw [ofList_parts_of_pos l hpos hsum, Multiset.coe_count]

private lemma conjRowLen_of_eq_ofList {N : ℕ} {μ : N.Partition} {l : List ℕ}
    (hpos : ∀ x ∈ l, 0 < x) {hsum : l.sum = N} (hμ : μ = ofList l hsum) (j : ℕ) :
    conjRowLen μ j = (l.filter (j < ·)).length := by
  subst hμ
  rw [conjRowLen_eq_card_filter_lt, ofList_parts_of_pos l hpos hsum, Multiset.filter_coe,
    Multiset.coe_card]

private lemma conjugate_sort_of_eq_ofList {N : ℕ} {μ : N.Partition} {l : List ℕ}
    (hpos : ∀ x ∈ l, 0 < x) (hsort : l.SortedGE) {hsum : l.sum = N} (hμ : μ = ofList l hsum) :
    μ.conjugate.parts.sort (· ≥ ·) =
      (List.range (l.getD 0 0)).map (fun i ↦ (l.filter (i < ·)).length) := by
  refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
  · rw [conjugate_sort_length_eq_head, sort_of_eq_ofList hpos hsort hμ,
      List.length_map, List.length_range]
  · rw [← List.getD_eq_getElem _ 0 hi1, ← conjRowLen_def, conjRowLen_of_eq_ofList hpos hμ i,
      List.getElem_map, List.getElem_range]

private lemma no_gaps_of_eq_ofList {N : ℕ} {μ : N.Partition} {l : List ℕ}
    (hpos : ∀ x ∈ l, 0 < x) (hsort : l.SortedGE) {hsum : l.sum = N} (hμ : μ = ofList l hsum)
    (hgap : ∀ i : Fin l.length, l.getD (i : ℕ) 0 ≤ l.getD ((i : ℕ) + 1) 0 + 1) (i : ℕ) :
    (μ.parts.sort (· ≥ ·)).getD i 0 ≤ (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1 := by
  rw [sort_of_eq_ofList hpos hsort hμ]
  rcases lt_or_ge i l.length with hi | hi
  · exact hgap ⟨i, hi⟩
  · rw [List.getD_eq_default l 0 hi]; exact Nat.zero_le _

private lemma rigidOrthogonal_of_eq_ofList {N : ℕ} {μ : N.Partition} {l : List ℕ}
    (hpos : ∀ x ∈ l, 0 < x) (hsort : l.SortedGE) {hsum : l.sum = N} (hμ : μ = ofList l hsum)
    (hev : ∀ k : Fin (l.headD 0 + 1), (k : ℕ) % 2 = 0 → l.count (k : ℕ) % 2 = 0)
    (hgap : ∀ i : Fin l.length, l.getD (i : ℕ) 0 ≤ l.getD ((i : ℕ) + 1) 0 + 1)
    (hne2 : ∀ a : Fin (l.headD 0 + 1), (a : ℕ) % 2 = 1 → l.count (a : ℕ) ≠ 2) :
    μ.IsEvenPartEvenMult ∧
      (∀ i : ℕ, (μ.parts.sort (· ≥ ·)).getD i 0 ≤ (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1) ∧
      (∀ a : ℕ, Odd a → μ.parts.count a ≠ 2) := by
  refine ⟨fun k hk ↦ ?_, no_gaps_of_eq_ofList hpos hsort hμ hgap, fun a ha ↦ ?_⟩
  · rw [count_of_eq_ofList hpos hμ]
    rcases lt_or_ge k (l.headD 0 + 1) with hlt | hge
    · exact Nat.even_iff.mpr (hev ⟨k, hlt⟩ (Nat.even_iff.mp hk))
    · rw [count_eq_zero_of_headD_lt hsort (by omega)]; exact Even.zero
  · rw [count_of_eq_ofList hpos hμ]
    rcases lt_or_ge a (l.headD 0 + 1) with hlt | hge
    · exact hne2 ⟨a, hlt⟩ (Nat.odd_iff.mp ha)
    · rw [count_eq_zero_of_headD_lt hsort (by omega)]; decide

private lemma isRigidTypeC_of_eq_ofList {n : ℕ} {μ : (2 * n).Partition} {l : List ℕ}
    (hpos : ∀ x ∈ l, 0 < x) (hsort : l.SortedGE) {hsum : l.sum = 2 * n} (hμ : μ = ofList l hsum)
    (hod : ∀ k : Fin (l.headD 0 + 1), (k : ℕ) % 2 = 1 → l.count (k : ℕ) % 2 = 0)
    (hgap : ∀ i : Fin l.length, l.getD (i : ℕ) 0 ≤ l.getD ((i : ℕ) + 1) 0 + 1)
    (hne2 : ∀ a : Fin (l.headD 0 + 1), (a : ℕ) % 2 = 0 → l.count (a : ℕ) ≠ 2) :
    μ.IsRigidTypeC := by
  rw [isRigidTypeC_def]
  refine ⟨fun k hk ↦ ?_, no_gaps_of_eq_ofList hpos hsort hμ hgap, fun a ha ↦ ?_⟩
  · rw [count_of_eq_ofList hpos hμ]
    rcases lt_or_ge k (l.headD 0 + 1) with hlt | hge
    · exact Nat.even_iff.mpr (hod ⟨k, hlt⟩ (Nat.odd_iff.mp hk))
    · rw [count_eq_zero_of_headD_lt hsort (by omega)]; exact Even.zero
  · rw [count_of_eq_ofList hpos hμ]
    rcases lt_or_ge a (l.headD 0 + 1) with hlt | hge
    · exact hne2 ⟨a, hlt⟩ (Nat.even_iff.mp ha)
    · rw [count_eq_zero_of_headD_lt hsort (by omega)]; decide

private lemma isSpecialTypeB_of_eq_ofList {n : ℕ} {ν : (2 * n + 1).Partition} {l : List ℕ}
    (hpos : ∀ x ∈ l, 0 < x) (hsort : l.SortedGE) {hsum : l.sum = 2 * n + 1}
    (hν : ν = ofList l hsum) (hev : ν.IsEvenPartEvenMult)
    (hpair : ∀ j : Fin (l.length + 1),
      1 ≤ (j : ℕ) → l.getD (2 * (j : ℕ) - 1) 0 % 2 = l.getD (2 * (j : ℕ)) 0 % 2) :
    ν.IsSpecialTypeB := by
  rw [isSpecialTypeB_iff_pairedParity, sort_of_eq_ofList hpos hsort hν]
  refine ⟨⟨n, rfl⟩, hev, fun j hj ↦ ?_⟩
  rcases lt_or_ge j (l.length + 1) with hlt | hge
  · exact hpair ⟨j, hlt⟩ hj
  · rw [List.getD_eq_default l 0 (by omega), List.getD_eq_default l 0 (by omega)]

private lemma hasOnlyEvenCols_of_eq_ofList {N : ℕ} {μ : N.Partition} {l : List ℕ}
    (hpos : ∀ x ∈ l, 0 < x) (hsort : l.SortedGE) {hsum : l.sum = N} (hμ : μ = ofList l hsum)
    (hev : ∀ k : Fin (l.headD 0 + 1), l.count (k : ℕ) % 2 = 0) : HasOnlyEvenCols μ := by
  rw [hasOnlyEvenCols_iff_forall_count_even]; intro k; rw [count_of_eq_ofList hpos hμ]
  rcases lt_or_ge k (l.headD 0 + 1) with hlt | hge
  · exact Nat.even_iff.mpr (hev ⟨k, hlt⟩)
  · rw [count_eq_zero_of_headD_lt hsort (by omega)]; exact Even.zero

private lemma const_prefix_of_fin {l : List ℕ} {a v : ℕ}
    (h : ∀ i : Fin a, (i : ℕ) < l.length ∧ l.getD (i : ℕ) 0 = v) :
    ∀ i < a, i < l.length ∧ l.getD i 0 = v := fun i hi ↦ h ⟨i, hi⟩

/-! ### 2. Closed symbol formula projections, block lengths, and padding width -/

/-- Literal printed top-row projection `(1 + π_i) / 2` over `ℤ` in the closed symbol formula. -/
def printedProjTop (g : ClassicalSeries) (i S : ℕ) : ℤ := (1 + closedSign g i S) / 2

theorem printedProjTop_def (g : ClassicalSeries) (i S : ℕ) :
    printedProjTop g i S = (1 + closedSign g i S) / 2 := rfl

/-- Literal printed bottom-row projection `(1 - π_i) / 2` over `ℤ` in the closed symbol formula. -/
def printedProjBot (g : ClassicalSeries) (i S : ℕ) : ℤ := (1 - closedSign g i S) / 2

theorem printedProjBot_def (g : ClassicalSeries) (i S : ℕ) :
    printedProjBot g i S = (1 - closedSign g i S) / 2 := rfl

/-- Literal printed doubled top-row block length `2 * Δ^T_i = S + (1 + (-1)^(i + 1)) / 2` over `ℤ`.
-/
def printedTwoDeltaTop (i S : ℕ) : ℤ := (S : ℤ) + (1 + (-1 : ℤ) ^ (i + 1)) / 2

theorem printedTwoDeltaTop_def (i S : ℕ) :
    printedTwoDeltaTop i S = (S : ℤ) + (1 + (-1 : ℤ) ^ (i + 1)) / 2 := rfl

/-- Literal printed doubled bottom-row block length `2 * Δ^B_i = S + (1 + (-1)^i) / 2` over `ℤ`. -/
def printedTwoDeltaBot (i S : ℕ) : ℤ := (S : ℤ) + (1 + (-1 : ℤ) ^ i) / 2

theorem printedTwoDeltaBot_def (i S : ℕ) :
    printedTwoDeltaBot i S = (S : ℤ) + (1 + (-1 : ℤ) ^ i) / 2 := rfl

/-- The worked $B_{10}$ partition `3^3 2^4 1^4` is rigid special of type $B_{10}$. -/
theorem exampleB10Part_isRigidSpecialTypeB : exampleB10Part.IsRigidSpecialTypeB :=
  example_B10_isRigidSpecial

/-- Rigid special type-$B_1$ partition `1^3` (`[1, 1, 1]`, sum `3 = 2 * 1 + 1`). -/
def exampleB1RigidPart : (2 * 1 + 1).Partition := ofList [1, 1, 1] rfl

/-- `exampleB1RigidPart` (`1^3`) is rigid special of type $B_1$. -/
theorem exampleB1RigidPart_isRigidSpecialTypeB : exampleB1RigidPart.IsRigidSpecialTypeB := by
  have hrig : exampleB1RigidPart.IsRigidTypeB :=
    (isRigidTypeB_def _).mpr (rigidOrthogonal_of_eq_ofList (by decide) (by decide)
      (rfl : exampleB1RigidPart = ofList [1, 1, 1] rfl) (by decide) (by decide) (by decide))
  exact ⟨hrig, isSpecialTypeB_of_eq_ofList (by decide) (by decide)
    (rfl : exampleB1RigidPart = ofList [1, 1, 1] rfl) hrig.1 (by decide)⟩

/-- On the rigid special $B_1$ partition `1^3` (`m = 1`, `S₁ = 3`), `printedProjTop` evaluates to
`1` and `printedProjBot` evaluates to `0`, routing column `1` to the top row (`⟨[1, 1], [0]⟩`)
rather than `symbolB exampleB1RigidPart = ⟨[0, 0], [1]⟩`. -/
theorem exampleB1RigidPart_printed_closedFormula_ne :
    let S₁ := conjRowLen exampleB1RigidPart 0
    let topLen := seriesTopLen exampleB1RigidPart
    let botLen := seriesBotLen .B exampleB1RigidPart
    S₁ = 3 ∧ symbolB exampleB1RigidPart = ⟨[0, 0], [1]⟩ ∧
      printedProjTop .B 1 S₁ = 1 ∧ printedProjBot .B 1 S₁ = 0 ∧ printedTwoDeltaTop 1 S₁ = 2 * 2 ∧
      zeroSymbolOfSeries .B exampleB1RigidPart +
          (unitTopBlock topLen botLen 2 + unitBotBlock topLen botLen 0) = ⟨[1, 1], [0]⟩ ∧
      zeroSymbolOfSeries .B exampleB1RigidPart +
          (unitTopBlock topLen botLen 2 + unitBotBlock topLen botLen 0) ≠
        symbolB exampleB1RigidPart := by
  have h0 : exampleB1RigidPart = ofList [1, 1, 1] rfl := rfl
  dsimp only
  rw [conjRowLen_of_eq_ofList (by decide) h0, zeroSymbolOfSeries_def, seriesTopLen_def,
    seriesBotLen_def, symbolB_def, symbolOfSeries_def, paddedParts_B,
    sort_of_eq_ofList (by decide) (by decide) h0]
  decide

/-- On `exampleB10Part` (`3^3 2^4 1^4`, `S₁ = 11, S₂ = 7, S₃ = 3`), `printedTwoDeltaTop 2 S₂ = 7`
and `printedTwoDeltaBot 1 S₁ = 11` are odd over `ℤ`, whereas `2 * closedDeltaTop S₂ = 8` and
`2 * closedDeltaBot S₁ = 10`. -/
theorem exampleB10Part_printed_delta_discrepancy :
    let S₁ := conjRowLen exampleB10Part 0
    let S₂ := conjRowLen exampleB10Part 1
    let S₃ := conjRowLen exampleB10Part 2
    S₁ = 11 ∧ S₂ = 7 ∧ S₃ = 3 ∧
      printedTwoDeltaTop 2 S₂ = 7 ∧ ¬ Even (printedTwoDeltaTop 2 S₂) ∧
      2 * (closedDeltaTop S₂ : ℤ) = 8 ∧
      printedTwoDeltaBot 1 S₁ = 11 ∧ ¬ Even (printedTwoDeltaBot 1 S₁) ∧
      2 * (closedDeltaBot S₁ : ℤ) = 10 := by
  dsimp only
  rw [conjRowLen_of_eq_ofList (by decide) exampleB10Part_def,
    conjRowLen_of_eq_ofList (by decide) exampleB10Part_def,
    conjRowLen_of_eq_ofList (by decide) exampleB10Part_def]
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, by decide, ?_, by decide⟩
  · rw [show printedTwoDeltaTop 2 _ = 7 by decide]; rintro ⟨k, hk⟩
    change (7 : ℤ) = k + k at hk; omega
  · rw [show printedTwoDeltaBot 1 _ = 11 by decide]; rintro ⟨k, hk⟩
    change (11 : ℤ) = k + k at hk; omega

/-- On `exampleB10Part` (`3^3 2^4 1^4`), substituting the largest part `m = 3` into
`(m + (1 - (-1)^m) / 2) / 2` gives `2`, whereas `(symbolB exampleB10Part).top.length` and
`seriesTopLen exampleB10Part` (from partition length `11`) equal `6`. -/
theorem exampleB10Part_printed_paddingWidth_ne :
    let m := (exampleB10Part.parts.sort (· ≥ ·)).headD 0
    let ell := (exampleB10Part.parts.sort (· ≥ ·)).length
    m = 3 ∧ ell = 11 ∧ ((m : ℤ) + (1 - (-1 : ℤ) ^ m) / 2) / 2 = 2 ∧
      ((symbolB exampleB10Part).top.length : ℤ) = 6 ∧
      ((m : ℤ) + (1 - (-1 : ℤ) ^ m) / 2) / 2 ≠ ((symbolB exampleB10Part).top.length : ℤ) ∧
      ((ell : ℤ) + (1 - (-1 : ℤ) ^ ell) / 2) / 2 = 6 ∧ seriesTopLen exampleB10Part = 6 := by
  dsimp only
  rw [example_B10_symbol, seriesTopLen_def,
    sort_of_eq_ofList (by decide) (by decide) exampleB10Part_def]
  decide

/-! ### 3. Single-step odd-column bottom-row update witness -/

/-- Rigid type-$B_5$ partition `2^4 1^3` (`[2, 2, 2, 2, 1, 1, 1]`, sum `11 = 2 * 5 + 1`). -/
def exampleB5RigidPart : (2 * 5 + 1).Partition := ofList [2, 2, 2, 2, 1, 1, 1] rfl

/-- `exampleB5RigidPart` (`2^4 1^3`) is rigid of type $B_5$. -/
theorem exampleB5RigidPart_isRigidTypeB : exampleB5RigidPart.IsRigidTypeB :=
  (isRigidTypeB_def _).mpr (rigidOrthogonal_of_eq_ofList (by decide) (by decide)
    (rfl : exampleB5RigidPart = ofList [2, 2, 2, 2, 1, 1, 1] rfl)
    (by decide) (by decide) (by decide))

/-- On `exampleB5RigidPart` (`2^4 1^3`), the first `a = 4` sorted parts equal `2` (`4 > 2 * 1 + 1`
for `b = 1`) and `l + λ₁ = 9` is odd; adding `1^3` maps `symbolB` from
`⟨[0, 0, 0, 0], [1, 2, 2]⟩` to `⟨[0, 0, 0, 0, 0], [1, 3]⟩`, incrementing bottom index `1` to `3`.
-/
theorem exampleB5RigidPart_oddCol_step :
    let xs := exampleB5RigidPart.parts.sort (· ≥ ·)
    (∀ i < 4, i < xs.length ∧ xs.getD i 0 = 2) ∧
      xs.length + xs.headD 0 = 9 ∧ Odd (xs.length + xs.headD 0) ∧
      symbolB exampleB5RigidPart = ⟨[0, 0, 0, 0], [1, 2, 2]⟩ ∧
      rawSymbol (addOnesColList 3 xs) = ⟨[0, 0, 0, 0, 0], [1, 3]⟩ ∧
      (rawSymbol (addOnesColList 3 xs)).bot ≠ [1, 2] := by
  have h0 : exampleB5RigidPart = ofList [2, 2, 2, 2, 1, 1, 1] rfl := rfl
  dsimp only; rw [symbolB_def, symbolOfSeries_def, paddedParts_B,
    sort_of_eq_ofList (by decide) (by decide) h0]
  exact ⟨const_prefix_of_fin (by decide), rfl, ⟨4, rfl⟩, by decide, by decide, by decide⟩

/-! ### 4. Type-specific column-addition hypotheses and two-row bottom entries -/

/-- Rigid type-$B_{17}$ partition `4^4 3^4 2^2 1^3` (`sum = 35 = 2 * 17 + 1`) with even head `4`. -/
def exampleB17EvenHeadRigidPart : (2 * 17 + 1).Partition :=
  ofList [4, 4, 4, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1] rfl

/-- `exampleB17EvenHeadRigidPart` (`4^4 3^4 2^2 1^3`) is rigid of type $B_{17}$. -/
theorem exampleB17EvenHeadRigidPart_isRigidTypeB : exampleB17EvenHeadRigidPart.IsRigidTypeB :=
  (isRigidTypeB_def _).mpr (rigidOrthogonal_of_eq_ofList (by decide) (by decide)
    (rfl : exampleB17EvenHeadRigidPart = ofList [4, 4, 4, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1] rfl)
    (by decide) (by decide) (by decide))

/-- Witness for the odd-largest-part requirement in type $B_n$: `exampleB17EvenHeadRigidPart` has
last two transposed rows of equal parity (`8` and `4`) and `a = 4 > 2 * 1` equal leading parts,
yet largest part `4` is even and `symbolB` has last bottom entry `3 = 1 + 2` rather than `1 + 1`. -/
theorem exampleB17EvenHeadRigidPart_lastEntry_discrepancy :
    let xs := exampleB17EvenHeadRigidPart.parts.sort (· ≥ ·)
    conjRowLen exampleB17EvenHeadRigidPart 2 = 8 ∧ conjRowLen exampleB17EvenHeadRigidPart 3 = 4 ∧
      conjRowLen exampleB17EvenHeadRigidPart 2 % 2 =
        conjRowLen exampleB17EvenHeadRigidPart 3 % 2 ∧
      (∀ i < 4, i < xs.length ∧ xs.getD i 0 = xs.headD 0) ∧ Even (xs.headD 0) ∧
      symbolB exampleB17EvenHeadRigidPart = ⟨[0, 0, 0, 1, 1, 1, 1], [1, 2, 2, 2, 3, 3]⟩ ∧
      (symbolB exampleB17EvenHeadRigidPart).bot.getLast? = some 3 ∧
      (symbolB exampleB17EvenHeadRigidPart).top.getLast? = some 1 := by
  have h0 : exampleB17EvenHeadRigidPart = ofList [4, 4, 4, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1] rfl := rfl
  dsimp only; rw [conjRowLen_of_eq_ofList (by decide) h0, conjRowLen_of_eq_ofList (by decide) h0,
    symbolB_def, symbolOfSeries_def, paddedParts_B, sort_of_eq_ofList (by decide) (by decide) h0]
  exact ⟨by decide, by decide, by decide, const_prefix_of_fin (by decide), ⟨2, rfl⟩,
    by decide, by decide, by decide⟩

/-- Rigid type-$C_{11}$ partition `3^4 2^4 1^2` (`sum = 22 = 2 * 11`) with odd largest part `3`. -/
def exampleC11OddHeadRigidPart : (2 * 11).Partition := ofList [3, 3, 3, 3, 2, 2, 2, 2, 1, 1] rfl

/-- `exampleC11OddHeadRigidPart` (`3^4 2^4 1^2`) is rigid of type $C_{11}$. -/
theorem exampleC11OddHeadRigidPart_isRigidTypeC : exampleC11OddHeadRigidPart.IsRigidTypeC :=
  isRigidTypeC_of_eq_ofList (by decide) (by decide)
    (rfl : exampleC11OddHeadRigidPart = ofList [3, 3, 3, 3, 2, 2, 2, 2, 1, 1] rfl)
    (by decide) (by decide) (by decide)

/-- Witness for the even-largest-part requirement in type $C_n$: `exampleC11OddHeadRigidPart` has
last two transposed rows of equal parity (`8` and `4`) and `a = 4 > 2 * 1` equal leading parts,
yet largest part `3` is odd and the last entries of `(symbolC _).bot` and `(symbolC _).top` differ.
-/
theorem exampleC11OddHeadRigidPart_lastEntry_discrepancy :
    let xs := exampleC11OddHeadRigidPart.parts.sort (· ≥ ·)
    conjRowLen exampleC11OddHeadRigidPart 1 = 8 ∧ conjRowLen exampleC11OddHeadRigidPart 2 = 4 ∧
      conjRowLen exampleC11OddHeadRigidPart 1 % 2 =
        conjRowLen exampleC11OddHeadRigidPart 2 % 2 ∧
      (∀ i < 4, i < xs.length ∧ xs.getD i 0 = xs.headD 0) ∧ Odd (xs.headD 0) ∧
      symbolC exampleC11OddHeadRigidPart = ⟨[0, 1, 1, 1, 1], [1, 1, 1, 2, 2]⟩ ∧
      (symbolC exampleC11OddHeadRigidPart).bot.getLast? ≠
        (symbolC exampleC11OddHeadRigidPart).top.getLast? := by
  have h0 : exampleC11OddHeadRigidPart = ofList [3, 3, 3, 3, 2, 2, 2, 2, 1, 1] rfl := rfl
  dsimp only; rw [conjRowLen_of_eq_ofList (by decide) h0, conjRowLen_of_eq_ofList (by decide) h0,
    symbolC_def, symbolOfSeries_def, paddedParts_C, sort_of_eq_ofList (by decide) (by decide) h0]
  exact ⟨by decide, by decide, by decide, const_prefix_of_fin (by decide), ⟨1, rfl⟩,
    by decide, by decide⟩

/-- Rigid type-$D_6$ partition `2^4 1^4` (`sum = 12 = 2 * 6`) with even largest part `2`. -/
def exampleD6EvenHeadRigidPart : (2 * 6).Partition := ofList [2, 2, 2, 2, 1, 1, 1, 1] rfl

/-- `exampleD6EvenHeadRigidPart` (`2^4 1^4`) is rigid of type $D_6$. -/
theorem exampleD6EvenHeadRigidPart_isRigidTypeD : IsRigidTypeD exampleD6EvenHeadRigidPart :=
  (isRigidTypeD_def _).mpr (rigidOrthogonal_of_eq_ofList (by decide) (by decide)
    (rfl : exampleD6EvenHeadRigidPart = ofList [2, 2, 2, 2, 1, 1, 1, 1] rfl)
    (by decide) (by decide) (by decide))

/-- Witness for the odd-largest-part requirement in type $D_n$: `exampleD6EvenHeadRigidPart` has
transposed rows `8` and `4` of equal parity and `a = 4 > 2 * 1` equal leading parts, yet largest
part `2` is even and `(symbolD _).bot`'s last entry equals `(symbolD _).top`'s last entry (`1`). -/
theorem exampleD6EvenHeadRigidPart_lastEntry_discrepancy :
    let xs := exampleD6EvenHeadRigidPart.parts.sort (· ≥ ·)
    conjRowLen exampleD6EvenHeadRigidPart 0 = 8 ∧ conjRowLen exampleD6EvenHeadRigidPart 1 = 4 ∧
      conjRowLen exampleD6EvenHeadRigidPart 0 % 2 =
        conjRowLen exampleD6EvenHeadRigidPart 1 % 2 ∧
      (∀ i < 4, i < xs.length ∧ xs.getD i 0 = xs.headD 0) ∧ Even (xs.headD 0) ∧
      symbolD exampleD6EvenHeadRigidPart = ⟨[1, 1, 1, 1], [0, 0, 0, 1, 1]⟩ ∧
      (symbolD exampleD6EvenHeadRigidPart).bot.getLast? = some 1 ∧
      (symbolD exampleD6EvenHeadRigidPart).top.getLast? = some 1 := by
  have h0 : exampleD6EvenHeadRigidPart = ofList [2, 2, 2, 2, 1, 1, 1, 1] rfl := rfl
  dsimp only; rw [conjRowLen_of_eq_ofList (by decide) h0, conjRowLen_of_eq_ofList (by decide) h0,
    symbolD_def, symbolOfSeries_def, paddedParts_D, sort_of_eq_ofList (by decide) (by decide) h0]
  exact ⟨by decide, by decide, by decide, const_prefix_of_fin (by decide), ⟨1, rfl⟩,
    by decide, by decide, by decide⟩

/-- Rigid type-$C_4$ partition `2^3 1^2` (`[2, 2, 2, 1, 1]`, sum `8 = 2 * 4`). -/
def exampleC4ShortPrefixRigidPart : (2 * 4).Partition := ofList [2, 2, 2, 1, 1] rfl

/-- `exampleC4ShortPrefixRigidPart` (`2^3 1^2`) is rigid of type $C_4$. -/
theorem exampleC4ShortPrefixRigidPart_isRigidTypeC :
    exampleC4ShortPrefixRigidPart.IsRigidTypeC :=
  isRigidTypeC_of_eq_ofList (by decide) (by decide)
    (rfl : exampleC4ShortPrefixRigidPart = ofList [2, 2, 2, 1, 1] rfl)
    (by decide) (by decide) (by decide)

/-- Witness for the `2 * b ≤ a` prefix requirement in type $C_n$: `exampleC4ShortPrefixRigidPart`
has even largest part `2`, equal-parity transposed rows `5` and `3`, and `a = 3 > b = 2`, yet
`symbolC` is `⟨[1, 1, 1], [0, 0, 1]⟩`, so `(symbolC _).bot[1] = 0 ≠ 1 = (symbolC _).top[2]`. -/
theorem exampleC4ShortPrefixRigidPart_prefix_discrepancy :
    let xs := exampleC4ShortPrefixRigidPart.parts.sort (· ≥ ·)
    Even (xs.headD 0) ∧ conjRowLen exampleC4ShortPrefixRigidPart 0 = 5 ∧
      conjRowLen exampleC4ShortPrefixRigidPart 1 = 3 ∧
      (∀ i < 3, i < xs.length ∧ xs.getD i 0 = xs.headD 0) ∧
      symbolC exampleC4ShortPrefixRigidPart = ⟨[1, 1, 1], [0, 0, 1]⟩ ∧
      (symbolC exampleC4ShortPrefixRigidPart).bot.getD 1 0 ≠
        (symbolC exampleC4ShortPrefixRigidPart).top.getD 2 0 := by
  have h0 : exampleC4ShortPrefixRigidPart = ofList [2, 2, 2, 1, 1] rfl := rfl
  dsimp only; rw [conjRowLen_of_eq_ofList (by decide) h0, conjRowLen_of_eq_ofList (by decide) h0,
    symbolC_def, symbolOfSeries_def, paddedParts_C, sort_of_eq_ofList (by decide) (by decide) h0]
  exact ⟨⟨1, rfl⟩, by decide, by decide, const_prefix_of_fin (by decide), by decide, by decide⟩

/-- Rigid type-$D_9$ partition `3^3 2^2 1^5` (`sum = 18 = 2 * 9`). -/
def exampleD9ShortPrefixRigidPart : (2 * 9).Partition :=
  ofList [3, 3, 3, 2, 2, 1, 1, 1, 1, 1] rfl

/-- `exampleD9ShortPrefixRigidPart` (`3^3 2^2 1^5`) is rigid of type $D_9$. -/
theorem exampleD9ShortPrefixRigidPart_isRigidTypeD :
    IsRigidTypeD exampleD9ShortPrefixRigidPart :=
  (isRigidTypeD_def _).mpr (rigidOrthogonal_of_eq_ofList (by decide) (by decide)
    (rfl : exampleD9ShortPrefixRigidPart = ofList [3, 3, 3, 2, 2, 1, 1, 1, 1, 1] rfl)
    (by decide) (by decide) (by decide))

/-- Witness for the `2 * b ≤ a` prefix requirement in type $D_n$: `exampleD9ShortPrefixRigidPart`
has odd largest part `3`, equal-parity last two transposed rows (`5` and `3`), and `a = 3 > b = 2`,
yet `symbolD` is `⟨[1, 1, 2, 2, 2], [0, 0, 0, 0, 0, 1]⟩`, so `(symbolD _).bot[4] = 0 ≠ 2 - 1`. -/
theorem exampleD9ShortPrefixRigidPart_prefix_discrepancy :
    let xs := exampleD9ShortPrefixRigidPart.parts.sort (· ≥ ·)
    Odd (xs.headD 0) ∧ conjRowLen exampleD9ShortPrefixRigidPart 1 = 5 ∧
      conjRowLen exampleD9ShortPrefixRigidPart 2 = 3 ∧
      (∀ i < 3, i < xs.length ∧ xs.getD i 0 = xs.headD 0) ∧
      symbolD exampleD9ShortPrefixRigidPart = ⟨[1, 1, 2, 2, 2], [0, 0, 0, 0, 0, 1]⟩ ∧
      (symbolD exampleD9ShortPrefixRigidPart).bot.getD 4 0 ≠
        (symbolD exampleD9ShortPrefixRigidPart).top.getD 4 0 - 1 := by
  have h0 : exampleD9ShortPrefixRigidPart = ofList [3, 3, 3, 2, 2, 1, 1, 1, 1, 1] rfl := rfl
  dsimp only; rw [conjRowLen_of_eq_ofList (by decide) h0, conjRowLen_of_eq_ofList (by decide) h0,
    symbolD_def, symbolOfSeries_def, paddedParts_D, sort_of_eq_ofList (by decide) (by decide) h0]
  exact ⟨⟨1, rfl⟩, by decide, by decide, const_prefix_of_fin (by decide), by decide, by decide⟩

/-- Rigid special type-$B_2$ base partition `1^5` (`[1, 1, 1, 1, 1]`, sum `5 = 2 * 2 + 1`). -/
def exampleB2BaseRigidPart : (2 * 2 + 1).Partition := ofList [1, 1, 1, 1, 1] rfl

/-- `exampleB2BaseRigidPart` (`1^5`) is rigid special of type $B_2$. -/
theorem exampleB2BaseRigidPart_isRigidSpecialTypeB :
    exampleB2BaseRigidPart.IsRigidSpecialTypeB := by
  have h0 : exampleB2BaseRigidPart = ofList [1, 1, 1, 1, 1] rfl := rfl
  have hrig : exampleB2BaseRigidPart.IsRigidTypeB :=
    (isRigidTypeB_def _).mpr (rigidOrthogonal_of_eq_ofList (by decide) (by decide) h0
      (by decide) (by decide) (by decide))
  exact ⟨hrig, isSpecialTypeB_of_eq_ofList (by decide) (by decide) h0 hrig.1 (by decide)⟩

/-- Two-row even-column check on `exampleB2BaseRigidPart` (`1^5`, `b = 2, c = 1`): `symbolB` is
`⟨[0, 0, 0], [1, 1]⟩`, and adding `1^4 + 1^2` produces `⟨[0, 0, 1], [2, 2]⟩`, so bottom index `0`
equals `2 = α_3 + 2` rather than `α_2 + 1 = 1`. -/
theorem exampleB2BaseRigidPart_evenPair_bot_entry :
    let xs := exampleB2BaseRigidPart.parts.sort (· ≥ ·)
    symbolB exampleB2BaseRigidPart = ⟨[0, 0, 0], [1, 1]⟩ ∧
      rawSymbol (addOnesColList 2 (addOnesColList 4 xs)) = ⟨[0, 0, 1], [2, 2]⟩ ∧
      (rawSymbol (addOnesColList 2 (addOnesColList 4 xs))).bot.getD 0 0 = 2 ∧
      (symbolB exampleB2BaseRigidPart).top.getD 1 0 + 1 = 1 := by
  have h0 : exampleB2BaseRigidPart = ofList [1, 1, 1, 1, 1] rfl := rfl
  dsimp only; rw [symbolB_def, symbolOfSeries_def, paddedParts_B,
    sort_of_eq_ofList (by decide) (by decide) h0]; decide

/-- Rigid special type-$D_4$ base partition `1^8` (`sum = 8 = 2 * 4`). -/
def exampleD4BaseRigidPart : (2 * 4).Partition := ofList [1, 1, 1, 1, 1, 1, 1, 1] rfl

/-- `exampleD4BaseRigidPart` (`1^8`) is rigid special of type $D_4$. -/
theorem exampleD4BaseRigidPart_isRigidSpecialTypeD :
    IsRigidSpecialTypeD exampleD4BaseRigidPart := by
  have h0 : exampleD4BaseRigidPart = ofList [1, 1, 1, 1, 1, 1, 1, 1] rfl := rfl
  have hrig : IsRigidTypeD exampleD4BaseRigidPart :=
    (isRigidTypeD_def _).mpr (rigidOrthogonal_of_eq_ofList (by decide) (by decide) h0
      (by decide) (by decide) (by decide))
  exact ⟨hrig, (isRigidSpecialTypeD_iff_hasOnlyEvenCols hrig).mpr
    (hasOnlyEvenCols_of_eq_ofList (by decide) (by decide) h0 (by decide))⟩

/-- Two-row odd-column check on `exampleD4BaseRigidPart` (`1^8`, `b = 2, c = 1`): `symbolD` is
`⟨[1, 1, 1, 1], [0, 0, 0, 0, 0]⟩`, and adding `1^5 + 1^3` produces `⟨[1, 2, 2, 2], [0, 0, 0, 0,
1]⟩`, so bottom index `2` remains `0 = α_4 - 1` rather than `α_4 = 1`. -/
theorem exampleD4BaseRigidPart_oddPair_bot_entry :
    let xs := exampleD4BaseRigidPart.parts.sort (· ≥ ·)
    symbolD exampleD4BaseRigidPart = ⟨[1, 1, 1, 1], [0, 0, 0, 0, 0]⟩ ∧
      symbolOfSeries .D (addOnesColList 3 (addOnesColList 5 xs)) =
        ⟨[1, 2, 2, 2], [0, 0, 0, 0, 1]⟩ ∧
      (symbolOfSeries .D (addOnesColList 3 (addOnesColList 5 xs))).bot.getD 2 0 = 0 ∧
      (symbolD exampleD4BaseRigidPart).top.getD 3 0 = 1 := by
  have h0 : exampleD4BaseRigidPart = ofList [1, 1, 1, 1, 1, 1, 1, 1] rfl := rfl
  dsimp only; rw [symbolD_def, sort_of_eq_ofList (by decide) (by decide) h0]; decide

/-! ### 5. Domain of $Y_S$, multiplicity edge case, and worked $X_S$ evaluation -/

/-- Rigid odd-column type-$C_2$ partition `2^1 1^2` (`[2, 1, 1]`, sum `4 = 2 * 2`). -/
def exampleC2OddColsRigidPart : (2 * 2).Partition := ofList [2, 1, 1] rfl

/-- `exampleC2OddColsRigidPart` (`2^1 1^2`) is rigid of type $C_2$. -/
theorem exampleC2OddColsRigidPart_isRigidTypeC : exampleC2OddColsRigidPart.IsRigidTypeC :=
  isRigidTypeC_of_eq_ofList (by decide) (by decide)
    (rfl : exampleC2OddColsRigidPart = ofList [2, 1, 1] rfl)
    (by decide) (by decide) (by decide)

/-- `exampleC2OddColsRigidPart` (`2^1 1^2`) has only odd columns (`[3, 1]`). -/
theorem exampleC2OddColsRigidPart_hasOnlyOddCols : HasOnlyOddCols exampleC2OddColsRigidPart := by
  have h0 : exampleC2OddColsRigidPart = ofList [2, 1, 1] rfl := rfl
  rw [hasOnlyOddCols_def, sort_of_eq_ofList (by decide) (by decide) h0]
  intro j hj; rw [conjRowLen_of_eq_ofList (by decide) h0]
  simp only [List.getD_cons_zero] at hj
  interval_cases j <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩]

/-- `exampleC2OddColsRigidPart` (`2^1 1^2`) is rigid of type $C_2$ with only odd columns, yet is
not special of type $C_2$, witnessing that the domain of $Y_S$ for positive rank consists of
non-special rigid odd-column type-$C_n$ partitions. -/
theorem exampleC2OddColsRigidPart_props :
    exampleC2OddColsRigidPart.IsRigidTypeC ∧ HasOnlyOddCols exampleC2OddColsRigidPart ∧
      ¬ exampleC2OddColsRigidPart.IsSpecialTypeC :=
  ⟨exampleC2OddColsRigidPart_isRigidTypeC, exampleC2OddColsRigidPart_hasOnlyOddCols,
    not_isSpecialTypeC_of_pos_of_hasOnlyOddCols (by decide : 1 ≤ 2)
      exampleC2OddColsRigidPart_hasOnlyOddCols exampleC2OddColsRigidPart_isRigidTypeC.2.1⟩

/-- Explicit evaluation of $Y_S$ on `exampleC2OddColsRigidPart` (`2^1 1^2`): its image is the
rigid special $D_2$ partition `1^4`, preserving the symbol up to leading zeros and reducing the
multiplicity of the largest even part `m = 2` by `1` (`1 → 0`) rather than `2`. -/
theorem mapYS_exampleC2OddColsRigidPart :
    let ν : (2 * 2).Partition := ofList [1, 1, 1, 1] rfl
    mapYS exampleC2OddColsRigidPart_isRigidTypeC exampleC2OddColsRigidPart_hasOnlyOddCols = ν ∧
      IsRigidSpecialTypeD ν ∧ SymbolEquiv (symbolC exampleC2OddColsRigidPart) (symbolD ν) ∧
      exampleC2OddColsRigidPart.parts.count 2 = 1 ∧ ν.parts.count 2 = 0 := by
  intro ν
  have hC : exampleC2OddColsRigidPart = ofList [2, 1, 1] rfl := rfl
  have hν_eq : ν = ofList [1, 1, 1, 1] (by decide : [1, 1, 1, 1].sum = 2 * 2) := rfl
  have heq :
      mapYS exampleC2OddColsRigidPart_isRigidTypeC exampleC2OddColsRigidPart_hasOnlyOddCols =
        ν := by
    apply partition_eq_of_conjRowLen_eq; intro j
    rcases lt_or_ge j 2 with hj | hj
    · rw [conjRowLen_mapYS, conjugate_sort_of_eq_ofList (by decide) (by decide) hC,
        conjRowLen_of_eq_ofList (by decide) hν_eq]
      interval_cases j <;> decide
    · rw [conjRowLen_mapYS, conjugate_sort_of_eq_ofList (by decide) (by decide) hC,
        List.getD_eq_default _ 0 (by simp; omega), conjRowLen_eq_zero_of_max_le ν
          (by rw [sort_of_eq_ofList (by decide) (by decide) hν_eq]; simp; omega)]
  refine ⟨heq, heq ▸ mapYS_isRigidSpecialTypeD _ _, heq ▸ symbolEquiv_mapYS _ _, ?_, ?_⟩
  · rw [count_of_eq_ofList (by decide) hC]; decide
  · rw [count_of_eq_ofList (by decide) hν_eq]; decide

/-- Evaluation of $X_S$ on the worked $B_{10}$ partition `3^3 2^4 1^4` yields the worked $C_{10}$
partition `3^2 2^6 1^2`. -/
theorem mapXS_exampleB10Part : mapXS exampleB10Part_isRigidSpecialTypeB = exampleC10Part := by
  apply partition_eq_of_conjRowLen_eq; intro j
  rcases lt_or_ge j 3 with hj | hj
  · rw [conjRowLen_mapXS,
      conjugate_sort_of_eq_ofList (by decide) (by decide) exampleB10Part_def,
      conjRowLen_of_eq_ofList (by decide) exampleC10Part_def]
    interval_cases j <;> decide
  · rw [conjRowLen_mapXS,
      conjugate_sort_of_eq_ofList (by decide) (by decide) exampleB10Part_def,
      List.getD_eq_default _ 0 (by simp; omega),
      conjRowLen_eq_zero_of_max_le exampleC10Part
        (by rw [sort_of_eq_ofList (by decide) (by decide) exampleC10Part_def]; simp; omega)]

/-- Companion multiplicity and symbol-equivalence check for `mapXS_exampleB10Part`: part `2` has
even multiplicity `4` in `exampleB10Part` and multiplicity `6 = 4 + 2` in `exampleC10Part`. -/
theorem mapXS_exampleB10Part_props :
    exampleB10Part.parts.count 2 = 4 ∧
      (mapXS exampleB10Part_isRigidSpecialTypeB).parts.count 2 = 6 ∧
      SymbolEquiv (symbolB exampleB10Part) (symbolC exampleC10Part) := by
  rw [mapXS_exampleB10Part]
  refine ⟨?_, ?_, ?_⟩
  · rw [count_of_eq_ofList (by decide) exampleB10Part_def]; decide
  · rw [count_of_eq_ofList (by decide) exampleC10Part_def]; decide
  · rw [← mapXS_exampleB10Part]; exact symbolEquiv_mapXS exampleB10Part_isRigidSpecialTypeB

end Papers.arxiv_1708_07084
