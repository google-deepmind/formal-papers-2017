module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, "Studies on the Pea
   Pattern Sequence", arXiv:1708.06452 (v9), https://arxiv.org/abs/1708.06452. Original paper
   copyright (c) 2017–2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1708_06452.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Papers.arxiv_1708_06452.Convergence
import Papers.arxiv_1708_06452.CycleBounds

/-!
# Pea Pattern Sequence: Complete Fixed-Point Classification for Bases 2 through 6

This module lists and completely classifies all nonempty fixed points of the Pea Pattern
transformation `𝒫_k` over `Fin k` for bases `k = 2, 3, 4, 5, 6`, verifying Table 1 of
`arXiv:1708.06452v9` for `k = 2, 3, 4, 5` and identifying the omitted base-`6` fixed point
`15141211110`. All results are proved under standard Lean axioms by combining the length-trap bound
and the structural fixed-point decomposition (multi-digit-count classification and single-digit
multiplicity bounds) with small kernel-checked count-vector searches.

## Main declarations

- `Papers.arxiv_1708_06452.fixedPoints2`, `fixedPoints3`, `fixedPoints4`, `fixedPoints5`,
  `tableFixedPoints6`, `missingFixedPt6`, and `fixedPoints6`: explicit lists of nonempty fixed
  points for bases `2` through `6`, with exact lengths (`2, 7, 7, 12, 18, 19`) and `Nodup` proofs.
- `Papers.arxiv_1708_06452.isFixedPt_base2_iff`, `isFixedPt_base2_eq_or`,
  `isFixedPt_base3_iff`, `isFixedPt_base4_iff`, `isFixedPt_base5_iff`, and `isFixedPt_base6_iff`:
  complete classifications of all nonempty fixed points of `𝒫_k` for `k = 2, 3, 4, 5, 6`.
- `Papers.arxiv_1708_06452.tableFixedPoints6_all_valid` and `table1_base6_missing_fixedPt`:
  validity of all `18` listed base-`6` fixed points and verification of the omitted `19`th fixed
  point `[1, 5, 1, 4, 1, 2, 1, 1, 1, 1, 0]`.

## Source correspondence

- `main.tex` (`arXiv:1708.06452v9`), line 32 (introduction),
  and Table 1, lines 223–252 (fixed points for `Σ_k^*`, `k = 2, 3, 4, 5, 6`).
- All `18` printed base-`6` entries are valid (`tableFixedPoints6_all_valid`), while `15141211110`
  (`missingFixedPt6`, corresponding to omitting digit `3` in the multi-digit fixed-point family) is
  a `19`th nonempty fixed point absent from the published column (`table1_base6_missing_fixedPt`).
-/

public section

namespace Papers.arxiv_1708_06452

/-! ### Explicit fixed-point lists for bases `2` through `6` -/

/-- Complete list of the `2` nonempty fixed points of `𝒫₂` (base `2`). -/
@[expose] def fixedPoints2 : List (List (Fin 2)) :=
  [ [1, 1, 1],
    [1, 0, 0, 1, 1, 1, 0] ]

/-- Definitional unfolding of `fixedPoints2`. -/
lemma fixedPoints2_def :
    fixedPoints2 =
      [ [1, 1, 1],
        [1, 0, 0, 1, 1, 1, 0] ] :=
  rfl

/-- Complete list of the `7` nonempty fixed points of `𝒫₃` (base `3`). -/
@[expose] def fixedPoints3 : List (List (Fin 3)) :=
  [ [2, 2],
    [1, 1, 1, 1, 0],
    [1, 2, 1, 1, 1],
    [1, 0, 1, 1, 0, 0],
    [1, 0, 2, 2, 1, 2, 0],
    [2, 2, 1, 1, 1, 1, 0],
    [2, 2, 1, 0, 1, 1, 0, 0] ]

/-- Definitional unfolding of `fixedPoints3`. -/
lemma fixedPoints3_def :
    fixedPoints3 =
      [ [2, 2],
        [1, 1, 1, 1, 0],
        [1, 2, 1, 1, 1],
        [1, 0, 1, 1, 0, 0],
        [1, 0, 2, 2, 1, 2, 0],
        [2, 2, 1, 1, 1, 1, 0],
        [2, 2, 1, 0, 1, 1, 0, 0] ] :=
  rfl

/-- Complete list of the `7` nonempty fixed points of `𝒫₄` (base `4`). -/
@[expose] def fixedPoints4 : List (List (Fin 4)) :=
  [ [2, 2],
    [1, 2, 1, 1, 1, 1, 0],
    [1, 3, 1, 1, 1, 1, 0],
    [1, 3, 1, 2, 1, 1, 1],
    [2, 3, 3, 2, 2, 1, 1, 0],
    [3, 3, 1, 2, 3, 1, 1, 0],
    [1, 3, 2, 2, 1, 1, 1, 1, 0] ]

/-- Definitional unfolding of `fixedPoints4`. -/
lemma fixedPoints4_def :
    fixedPoints4 =
      [ [2, 2],
        [1, 2, 1, 1, 1, 1, 0],
        [1, 3, 1, 1, 1, 1, 0],
        [1, 3, 1, 2, 1, 1, 1],
        [2, 3, 3, 2, 2, 1, 1, 0],
        [3, 3, 1, 2, 3, 1, 1, 0],
        [1, 3, 2, 2, 1, 1, 1, 1, 0] ] :=
  rfl

/-- Complete list of the `12` nonempty fixed points of `𝒫₅` (base `5`). -/
@[expose] def fixedPoints5 : List (List (Fin 5)) :=
  [ [2, 2],
    [1, 4, 2, 3, 3, 2, 2, 1],
    [1, 4, 3, 3, 1, 2, 3, 1],
    [1, 4, 3, 3, 3, 1, 1, 0],
    [2, 3, 3, 2, 2, 1, 1, 0],
    [3, 3, 1, 2, 3, 1, 1, 0],
    [1, 3, 1, 2, 1, 1, 1, 1, 0],
    [1, 4, 1, 2, 1, 1, 1, 1, 0],
    [1, 4, 1, 3, 1, 1, 1, 1, 0],
    [1, 4, 1, 3, 1, 2, 1, 1, 1],
    [1, 4, 3, 3, 2, 2, 3, 1, 1, 0],
    [1, 4, 1, 3, 2, 2, 1, 1, 1, 1, 0] ]

/-- Definitional unfolding of `fixedPoints5`. -/
lemma fixedPoints5_def :
    fixedPoints5 =
      [ [2, 2],
        [1, 4, 2, 3, 3, 2, 2, 1],
        [1, 4, 3, 3, 1, 2, 3, 1],
        [1, 4, 3, 3, 3, 1, 1, 0],
        [2, 3, 3, 2, 2, 1, 1, 0],
        [3, 3, 1, 2, 3, 1, 1, 0],
        [1, 3, 1, 2, 1, 1, 1, 1, 0],
        [1, 4, 1, 2, 1, 1, 1, 1, 0],
        [1, 4, 1, 3, 1, 1, 1, 1, 0],
        [1, 4, 1, 3, 1, 2, 1, 1, 1],
        [1, 4, 3, 3, 2, 2, 3, 1, 1, 0],
        [1, 4, 1, 3, 2, 2, 1, 1, 1, 1, 0] ] :=
  rfl

/-- The `18` nonempty base-`6` fixed points listed in the summary table of the source paper. -/
@[expose] def tableFixedPoints6 : List (List (Fin 6)) :=
  [ [2, 2],
    [1, 4, 2, 3, 3, 2, 2, 1],
    [1, 4, 3, 3, 1, 2, 3, 1],
    [1, 4, 3, 3, 3, 1, 1, 0],
    [1, 5, 1, 4, 3, 3, 3, 1],
    [1, 5, 2, 3, 3, 2, 2, 1],
    [1, 5, 3, 3, 1, 2, 3, 1],
    [1, 5, 3, 3, 3, 1, 1, 0],
    [2, 3, 3, 2, 2, 1, 1, 0],
    [3, 3, 1, 2, 3, 1, 1, 0],
    [1, 4, 3, 3, 2, 2, 3, 1, 1, 0],
    [1, 5, 1, 4, 3, 3, 2, 2, 3, 1],
    [1, 5, 3, 3, 2, 2, 3, 1, 1, 0],
    [1, 4, 1, 3, 1, 2, 1, 1, 1, 1, 0],
    [1, 5, 1, 3, 1, 2, 1, 1, 1, 1, 0],
    [1, 5, 1, 4, 1, 3, 1, 1, 1, 1, 0],
    [1, 5, 1, 4, 1, 3, 1, 2, 1, 1, 1],
    [1, 5, 1, 4, 1, 3, 2, 2, 1, 1, 1, 1, 0] ]

/-- Definitional unfolding of `tableFixedPoints6`. -/
lemma tableFixedPoints6_def :
    tableFixedPoints6 =
      [ [2, 2],
        [1, 4, 2, 3, 3, 2, 2, 1],
        [1, 4, 3, 3, 1, 2, 3, 1],
        [1, 4, 3, 3, 3, 1, 1, 0],
        [1, 5, 1, 4, 3, 3, 3, 1],
        [1, 5, 2, 3, 3, 2, 2, 1],
        [1, 5, 3, 3, 1, 2, 3, 1],
        [1, 5, 3, 3, 3, 1, 1, 0],
        [2, 3, 3, 2, 2, 1, 1, 0],
        [3, 3, 1, 2, 3, 1, 1, 0],
        [1, 4, 3, 3, 2, 2, 3, 1, 1, 0],
        [1, 5, 1, 4, 3, 3, 2, 2, 3, 1],
        [1, 5, 3, 3, 2, 2, 3, 1, 1, 0],
        [1, 4, 1, 3, 1, 2, 1, 1, 1, 1, 0],
        [1, 5, 1, 3, 1, 2, 1, 1, 1, 1, 0],
        [1, 5, 1, 4, 1, 3, 1, 1, 1, 1, 0],
        [1, 5, 1, 4, 1, 3, 1, 2, 1, 1, 1],
        [1, 5, 1, 4, 1, 3, 2, 2, 1, 1, 1, 1, 0] ] :=
  rfl

/-- The valid nonempty base-`6` fixed point `15141211110` omitted from `tableFixedPoints6`. -/
@[expose] def missingFixedPt6 : List (Fin 6) :=
  [1, 5, 1, 4, 1, 2, 1, 1, 1, 1, 0]

/-- Definitional unfolding of `missingFixedPt6`. -/
lemma missingFixedPt6_def :
    missingFixedPt6 = [1, 5, 1, 4, 1, 2, 1, 1, 1, 1, 0] :=
  rfl

/-- Complete list of all `19` nonempty fixed points of `𝒫₆` (base `6`), adjoining
`missingFixedPt6` to `tableFixedPoints6`. -/
@[expose] def fixedPoints6 : List (List (Fin 6)) :=
  missingFixedPt6 :: tableFixedPoints6

/-- Definitional unfolding of `fixedPoints6`. -/
lemma fixedPoints6_def :
    fixedPoints6 = missingFixedPt6 :: tableFixedPoints6 :=
  rfl

/-! ### Exact lengths and duplicate-freeness of the fixed-point lists -/

/-- Base `2` has exactly `2` listed nonempty fixed points. -/
theorem card_fixedPoints2 : fixedPoints2.length = 2 := by decide

/-- The list `fixedPoints2` has no duplicate entries. -/
theorem nodup_fixedPoints2 : fixedPoints2.Nodup := by decide

/-- Base `3` has exactly `7` listed nonempty fixed points. -/
theorem card_fixedPoints3 : fixedPoints3.length = 7 := by decide

/-- The list `fixedPoints3` has no duplicate entries. -/
theorem nodup_fixedPoints3 : fixedPoints3.Nodup := by decide

/-- Base `4` has exactly `7` listed nonempty fixed points. -/
theorem card_fixedPoints4 : fixedPoints4.length = 7 := by decide

/-- The list `fixedPoints4` has no duplicate entries. -/
theorem nodup_fixedPoints4 : fixedPoints4.Nodup := by decide

/-- Base `5` has exactly `12` listed nonempty fixed points. -/
theorem card_fixedPoints5 : fixedPoints5.length = 12 := by decide

/-- The list `fixedPoints5` has no duplicate entries. -/
theorem nodup_fixedPoints5 : fixedPoints5.Nodup := by decide

/-- The published base-`6` fixed-point column contains `18` entries. -/
theorem card_tableFixedPoints6 : tableFixedPoints6.length = 18 := by decide

/-- The list `tableFixedPoints6` has no duplicate entries. -/
theorem nodup_tableFixedPoints6 : tableFixedPoints6.Nodup := by decide

/-- Base `6` has exactly `19` nonempty fixed points in total. -/
theorem card_fixedPoints6 : fixedPoints6.length = 19 := by decide

/-- The list `fixedPoints6` has no duplicate entries. -/
theorem nodup_fixedPoints6 : fixedPoints6.Nodup := by decide

/-! ### Private count-vector helpers -/

private lemma eq_peaFromCounts_of_isFixedPt {k : ℕ} {x : List (Fin k)}
    (hx : Function.IsFixedPt (peaPattern k) x) {c : Fin k → ℕ}
    (hc : ∀ b : Fin k, x.count b = c b) :
    x = peaFromCounts k c := by
  calc x = peaPattern k x := hx.eq.symm
    _ = peaFromCounts k (fun b ↦ x.count b) := peaPattern_def k x
    _ = peaFromCounts k c := by
      congr 1
      funext b
      exact hc b

private def counts2 (c₀ c₁ : ℕ) : Fin 2 → ℕ
  | ⟨0, _⟩ => c₀
  | ⟨1, _⟩ => c₁

private def counts3 (c₀ c₁ c₂ : ℕ) : Fin 3 → ℕ
  | ⟨0, _⟩ => c₀
  | ⟨1, _⟩ => c₁
  | ⟨2, _⟩ => c₂

private def counts4 (c₀ c₁ c₂ c₃ : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => c₀
  | ⟨1, _⟩ => c₁
  | ⟨2, _⟩ => c₂
  | ⟨3, _⟩ => c₃

private def counts5 (c₀ c₁ c₂ c₃ c₄ : ℕ) : Fin 5 → ℕ
  | ⟨0, _⟩ => c₀
  | ⟨1, _⟩ => c₁
  | ⟨2, _⟩ => c₂
  | ⟨3, _⟩ => c₃
  | ⟨4, _⟩ => c₄

private def counts6 (c₀ c₁ c₂ c₃ c₄ c₅ : ℕ) : Fin 6 → ℕ
  | ⟨0, _⟩ => c₀
  | ⟨1, _⟩ => c₁
  | ⟨2, _⟩ => c₂
  | ⟨3, _⟩ => c₃
  | ⟨4, _⟩ => c₄
  | ⟨5, _⟩ => c₅

/-! ### Complete fixed-point classification for base `2` -/

private lemma base2_check :
    ∀ (c₀ c₁ : Fin 9),
      c₀.val + c₁.val ≤ 8 →
      let c := counts2 c₀.val c₁.val
      let w := peaFromCounts 2 c
      (∀ b : Fin 2, w.count b = c b) → w ≠ [] → w ∈ fixedPoints2 := by
  decide

/-- Complete classification of nonempty fixed points of `𝒫₂`: a binary word is a nonempty fixed
point if and only if it belongs to `fixedPoints2`. -/
theorem isFixedPt_base2_iff {x : List (Fin 2)} :
    Function.IsFixedPt (peaPattern 2) x ∧ x ≠ [] ↔ x ∈ fixedPoints2 := by
  constructor
  · rintro ⟨hx, hne⟩
    have hlen : x.length ≤ 8 := by
      have h := length_le_lengthBoundFloor_of_isFixedPt (by omega) hx
      rwa [lengthBoundFloor_two] at h
    have hsum : x.count 0 + x.count 1 = x.length := by
      have h := sum_count_eq_length x
      rwa [Fin.sum_univ_two] at h
    let c₀ : Fin 9 := ⟨x.count 0, by omega⟩
    let c₁ : Fin 9 := ⟨x.count 1, by omega⟩
    have hc : ∀ b : Fin 2, x.count b = counts2 c₀.val c₁.val b := by
      intro b
      fin_cases b <;> rfl
    have hw : x = peaFromCounts 2 (counts2 c₀.val c₁.val) :=
      eq_peaFromCounts_of_isFixedPt hx hc
    rw [hw]
    refine base2_check c₀ c₁ (by change x.count 0 + x.count 1 ≤ 8; omega) ?_ ?_
    · intro b; rw [← hw]; exact hc b
    · rw [← hw]; exact hne
  · intro hx
    have hall : ∀ w ∈ fixedPoints2, Function.IsFixedPt (peaPattern 2) w ∧ w ≠ [] := by decide
    exact hall x hx

/-- Explicit two-element form of the base-`2` fixed-point classification: the only nonempty fixed
points of `𝒫₂` are `[1, 1, 1]` and `[1, 0, 0, 1, 1, 1, 0]`. -/
theorem isFixedPt_base2_eq_or {x : List (Fin 2)} :
    Function.IsFixedPt (peaPattern 2) x ∧ x ≠ [] ↔
      x = [1, 1, 1] ∨ x = [1, 0, 0, 1, 1, 1, 0] := by
  rw [isFixedPt_base2_iff, fixedPoints2_def]
  simp

/-! ### Complete fixed-point classification for base `3` -/

private lemma base3_check (c₀ : Fin 9) :
    ∀ (c₁ c₂ : Fin 9),
      c₀.val + c₁.val + c₂.val ≤ 9 →
      let c := counts3 c₀.val c₁.val c₂.val
      let w := peaFromCounts 3 c
      (∀ b : Fin 3, w.count b = c b) → w ≠ [] → w ∈ fixedPoints3 := by
  fin_cases c₀ <;> dsimp only <;> decide

/-- Complete classification of nonempty fixed points of `𝒫₃`: a base-`3` word is a nonempty fixed
point if and only if it belongs to `fixedPoints3`. -/
theorem isFixedPt_base3_iff {x : List (Fin 3)} :
    Function.IsFixedPt (peaPattern 3) x ∧ x ≠ [] ↔ x ∈ fixedPoints3 := by
  constructor
  · rintro ⟨hx, hne⟩
    have hlen : x.length ≤ 9 := by
      have h := length_le_lengthBoundFloor_of_isFixedPt (by omega) hx
      rwa [lengthBoundFloor_three] at h
    have hsum : x.count 0 + x.count 1 + x.count 2 = x.length := by
      have h := sum_count_eq_length x
      rwa [Fin.sum_univ_three] at h
    have h0 : x.count 0 < 9 := fixedPt_count_lt_sq (by omega) hx 0
    have h1 : x.count 1 < 9 := fixedPt_count_lt_sq (by omega) hx 1
    have h2 : x.count 2 < 9 := fixedPt_count_lt_sq (by omega) hx 2
    let c₀ : Fin 9 := ⟨x.count 0, h0⟩
    let c₁ : Fin 9 := ⟨x.count 1, h1⟩
    let c₂ : Fin 9 := ⟨x.count 2, h2⟩
    have hc : ∀ b : Fin 3, x.count b = counts3 c₀.val c₁.val c₂.val b := by
      intro b
      fin_cases b <;> rfl
    have hw : x = peaFromCounts 3 (counts3 c₀.val c₁.val c₂.val) :=
      eq_peaFromCounts_of_isFixedPt hx hc
    rw [hw]
    refine base3_check c₀ c₁ c₂ (by change x.count 0 + x.count 1 + x.count 2 ≤ 9; omega) ?_ ?_
    · intro b; rw [← hw]; exact hc b
    · rw [← hw]; exact hne
  · intro hx
    have hall : ∀ w ∈ fixedPoints3, Function.IsFixedPt (peaPattern 3) w ∧ w ≠ [] := by decide
    exact hall x hx

/-! ### Complete fixed-point classification for base `4` -/

private lemma base4_single_check :
    ∀ (c₀ : Fin 2) (c₁ c₂ c₃ : Fin 4),
      let c := counts4 c₀.val c₁.val c₂.val c₃.val
      let w := peaFromCounts 4 c
      (∀ b : Fin 4, w.count b = c b) → w ≠ [] → w ∈ fixedPoints4 := by
  decide

/-- Complete classification of nonempty fixed points of `𝒫₄`: a base-`4` word is a nonempty fixed
point if and only if it belongs to `fixedPoints4`. -/
theorem isFixedPt_base4_iff {x : List (Fin 4)} :
    Function.IsFixedPt (peaPattern 4) x ∧ x ≠ [] ↔ x ∈ fixedPoints4 := by
  constructor
  · rintro ⟨hx, hne⟩
    by_cases hge : ∃ b : Fin 4, 4 ≤ x.count b
    · rcases fixedPt_of_exists_ge_base (by omega) hx hge with ⟨d, hd, rfl⟩ | rfl
      · fin_cases d
        · decide
        · exact absurd rfl hd
        · decide
        · decide
      · decide
    · push Not at hge
      obtain ⟨hle3, h0, _⟩ := fixedPt_singleDigit_bounds (by omega) (by omega) hx hge
      have h0' : x.count 0 ≤ 1 := h0
      have h1' : x.count 1 ≤ 3 := hle3 1
      have h2' : x.count 2 ≤ 3 := hle3 2
      have h3' : x.count 3 ≤ 3 := hle3 3
      let c₀ : Fin 2 := ⟨x.count 0, by omega⟩
      let c₁ : Fin 4 := ⟨x.count 1, by omega⟩
      let c₂ : Fin 4 := ⟨x.count 2, by omega⟩
      let c₃ : Fin 4 := ⟨x.count 3, by omega⟩
      have hc : ∀ b : Fin 4, x.count b = counts4 c₀.val c₁.val c₂.val c₃.val b := by
        intro b
        fin_cases b <;> rfl
      have hw : x = peaFromCounts 4 (counts4 c₀.val c₁.val c₂.val c₃.val) :=
        eq_peaFromCounts_of_isFixedPt hx hc
      rw [hw]
      refine base4_single_check c₀ c₁ c₂ c₃ ?_ ?_
      · intro b; rw [← hw]; exact hc b
      · rw [← hw]; exact hne
  · intro hx
    have hall : ∀ w ∈ fixedPoints4, Function.IsFixedPt (peaPattern 4) w ∧ w ≠ [] := by decide
    exact hall x hx

/-! ### Complete fixed-point classification for base `5` -/

private lemma base5_single_check (c₄ : Fin 2) :
    ∀ (c₀ : Fin 2) (c₁ c₂ c₃ : Fin 4),
      let c := counts5 c₀.val c₁.val c₂.val c₃.val c₄.val
      let w := peaFromCounts 5 c
      (∀ b : Fin 5, w.count b = c b) → w ≠ [] → w ∈ fixedPoints5 := by
  fin_cases c₄ <;> dsimp only <;> decide

/-- Complete classification of nonempty fixed points of `𝒫₅`: a base-`5` word is a nonempty fixed
point if and only if it belongs to `fixedPoints5`. -/
theorem isFixedPt_base5_iff {x : List (Fin 5)} :
    Function.IsFixedPt (peaPattern 5) x ∧ x ≠ [] ↔ x ∈ fixedPoints5 := by
  constructor
  · rintro ⟨hx, hne⟩
    by_cases hge : ∃ b : Fin 5, 5 ≤ x.count b
    · rcases fixedPt_of_exists_ge_base (by omega) hx hge with ⟨d, hd, rfl⟩ | rfl
      · fin_cases d
        · decide
        · exact absurd rfl hd
        · decide
        · decide
        · decide
      · decide
    · push Not at hge
      obtain ⟨hle3, h0, hge4⟩ := fixedPt_singleDigit_bounds (by omega) (by omega) hx hge
      have h0' : x.count 0 ≤ 1 := h0
      have h1' : x.count 1 ≤ 3 := hle3 1
      have h2' : x.count 2 ≤ 3 := hle3 2
      have h3' : x.count 3 ≤ 3 := hle3 3
      have h4' : x.count 4 ≤ 1 := hge4 4 (by decide)
      let c₀ : Fin 2 := ⟨x.count 0, by omega⟩
      let c₁ : Fin 4 := ⟨x.count 1, by omega⟩
      let c₂ : Fin 4 := ⟨x.count 2, by omega⟩
      let c₃ : Fin 4 := ⟨x.count 3, by omega⟩
      let c₄ : Fin 2 := ⟨x.count 4, by omega⟩
      have hc : ∀ b : Fin 5, x.count b = counts5 c₀.val c₁.val c₂.val c₃.val c₄.val b := by
        intro b
        fin_cases b <;> rfl
      have hw : x = peaFromCounts 5 (counts5 c₀.val c₁.val c₂.val c₃.val c₄.val) :=
        eq_peaFromCounts_of_isFixedPt hx hc
      rw [hw]
      refine base5_single_check c₄ c₀ c₁ c₂ c₃ ?_ ?_
      · intro b; rw [← hw]; exact hc b
      · rw [← hw]; exact hne
  · intro hx
    have hall : ∀ w ∈ fixedPoints5, Function.IsFixedPt (peaPattern 5) w ∧ w ≠ [] := by decide
    exact hall x hx

/-! ### Complete fixed-point classification for base `6` and Table 1 completeness -/

private lemma base6_single_check (c₄ c₅ : Fin 2) :
    ∀ (c₀ : Fin 2) (c₁ c₂ c₃ : Fin 4),
      let c := counts6 c₀.val c₁.val c₂.val c₃.val c₄.val c₅.val
      let w := peaFromCounts 6 c
      (∀ b : Fin 6, w.count b = c b) → w ≠ [] → w ∈ fixedPoints6 := by
  fin_cases c₄ <;> fin_cases c₅ <;> dsimp only <;> decide

/-- Complete classification of nonempty fixed points of `𝒫₆`: a base-`6` word is a nonempty fixed
point if and only if it belongs to `fixedPoints6`. -/
theorem isFixedPt_base6_iff {x : List (Fin 6)} :
    Function.IsFixedPt (peaPattern 6) x ∧ x ≠ [] ↔ x ∈ fixedPoints6 := by
  constructor
  · rintro ⟨hx, hne⟩
    by_cases hge : ∃ b : Fin 6, 6 ≤ x.count b
    · rcases fixedPt_of_exists_ge_base (by omega) hx hge with ⟨d, hd, rfl⟩ | rfl
      · fin_cases d
        · decide
        · exact absurd rfl hd
        · decide
        · decide
        · decide
        · decide
      · decide
    · push Not at hge
      obtain ⟨hle3, h0, hge4⟩ := fixedPt_singleDigit_bounds (by omega) (by omega) hx hge
      have h0' : x.count 0 ≤ 1 := h0
      have h1' : x.count 1 ≤ 3 := hle3 1
      have h2' : x.count 2 ≤ 3 := hle3 2
      have h3' : x.count 3 ≤ 3 := hle3 3
      have h4' : x.count 4 ≤ 1 := hge4 4 (by decide)
      have h5' : x.count 5 ≤ 1 := hge4 5 (by decide)
      let c₀ : Fin 2 := ⟨x.count 0, by omega⟩
      let c₁ : Fin 4 := ⟨x.count 1, by omega⟩
      let c₂ : Fin 4 := ⟨x.count 2, by omega⟩
      let c₃ : Fin 4 := ⟨x.count 3, by omega⟩
      let c₄ : Fin 2 := ⟨x.count 4, by omega⟩
      let c₅ : Fin 2 := ⟨x.count 5, by omega⟩
      have hc : ∀ b : Fin 6,
          x.count b = counts6 c₀.val c₁.val c₂.val c₃.val c₄.val c₅.val b := by
        intro b
        fin_cases b <;> rfl
      have hw : x = peaFromCounts 6 (counts6 c₀.val c₁.val c₂.val c₃.val c₄.val c₅.val) :=
        eq_peaFromCounts_of_isFixedPt hx hc
      rw [hw]
      refine base6_single_check c₄ c₅ c₀ c₁ c₂ c₃ ?_ ?_
      · intro b; rw [← hw]; exact hc b
      · rw [← hw]; exact hne
  · intro hx
    have hall : ∀ w ∈ fixedPoints6, Function.IsFixedPt (peaPattern 6) w ∧ w ≠ [] := by decide
    exact hall x hx

/-- Every entry printed in the base-`6` column (`tableFixedPoints6`) is indeed a nonempty fixed
point of `𝒫₆`. -/
theorem tableFixedPoints6_all_valid :
    ∀ x ∈ tableFixedPoints6, Function.IsFixedPt (peaPattern 6) x ∧ x ≠ [] := by
  decide

/-- Counterexample showing that `tableFixedPoints6` omits one fixed point: the word
`missingFixedPt6 = [1, 5, 1, 4, 1, 2, 1, 1, 1, 1, 0]` is a valid nonempty fixed point of `𝒫₆`
that is absent from `tableFixedPoints6`. -/
theorem table1_base6_missing_fixedPt :
    Function.IsFixedPt (peaPattern 6) missingFixedPt6 ∧
      missingFixedPt6 ≠ [] ∧
      missingFixedPt6 ∉ tableFixedPoints6 := by
  decide

end Papers.arxiv_1708_06452
