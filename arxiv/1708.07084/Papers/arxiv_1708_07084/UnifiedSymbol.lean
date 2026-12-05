module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bao Shou, "Symbol Invariant of Partition
   and the Construction", arXiv:1708.07084, https://arxiv.org/abs/1708.07084. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   the package README.md.
-/

public import Papers.arxiv_1708_07084.Symbol

/-!
# Unified Classical Partition Symbols and Transposed Row Parities

This module defines the normalized symbol map (Definition 3 of `arXiv:1708.07084v2`) uniformly
across classical Lie types $B_n$, $C_n$, and $D_n$, computes its exact row lengths, and proves
the pairwise parity pattern of transposed Young-diagram row lengths (Propositions 4, 6, and 7).

## Main declarations

- `Papers.arxiv_1708_07084.paddedParts`, `Papers.arxiv_1708_07084.paddedPartsC`,
  `Papers.arxiv_1708_07084.paddedPartsD`: zero-padding of decreasing part lists in types $B_n$,
  $C_n$, and $D_n$.
- `Papers.arxiv_1708_07084.symbolB`, `Papers.arxiv_1708_07084.symbolC`,
  `Papers.arxiv_1708_07084.symbolD`, `Papers.arxiv_1708_07084.symbolOfSeries`: normalized
  symbols of classical partitions.
- `Papers.arxiv_1708_07084.symbolB_length`, `Papers.arxiv_1708_07084.symbolC_length`,
  `Papers.arxiv_1708_07084.symbolD_length`: exact top and bottom row lengths `m = (l + 1) / 2`
  and `m + t`.
- `Papers.arxiv_1708_07084.conjRowLen`, `Papers.arxiv_1708_07084.prop_Pb`,
  `Papers.arxiv_1708_07084.prop_Pc`, `Papers.arxiv_1708_07084.prop_Pd`: transposed row lengths
  and pairwise parity theorems in types $B_n$, $C_n$, and $D_n$.

## Source correspondence

- `main.tex` (Bao Shou, *Symbol Invariant of Partition and the
  Construction*, `arXiv:1708.07084v2`, CC0 1.0):
  - Section 2.2 (Definition 3, Eqs. (2.23)–(2.25), lines 710–743):
    normalized symbol definitions and row-length formulas.
  - Section 3.2–3.4 (Propositions 4, 6, and 7, lines 1040–1047, 1190–1197,
    1291–1294): parity patterns of transposed row lengths.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1708_07084

open Nat.Partition

/-! ### 1. Zero-padded part lists and normalized symbols (Definition 3) -/

/-- Zero-padding rule for a decreasing part list `l` according to `ClassicalSeries`:
type $B_n$ leaves `l` unchanged, type $C_n$ appends `0` if `l.length` is odd, and type $D_n$
always appends `0`. -/
def paddedParts (g : ClassicalSeries) (l : List ℕ) : List ℕ :=
  match g with
  | .B => l
  | .C => if l.length % 2 = 0 then l else l ++ [0]
  | .D => l ++ [0]

theorem paddedParts_def (g : ClassicalSeries) (l : List ℕ) :
    paddedParts g l =
      match g with
      | .B => l
      | .C => if l.length % 2 = 0 then l else l ++ [0]
      | .D => l ++ [0] :=
  rfl

@[simp]
theorem paddedParts_B (l : List ℕ) : paddedParts .B l = l := rfl

@[simp]
theorem paddedParts_C (l : List ℕ) :
    paddedParts .C l = if l.length % 2 = 0 then l else l ++ [0] := rfl

@[simp]
theorem paddedParts_D (l : List ℕ) : paddedParts .D l = l ++ [0] := rfl

/-- Zero-padded decreasing part list for a type-$C_n$ partition `μ`. -/
def paddedPartsC {n : ℕ} (μ : (2 * n).Partition) : List ℕ :=
  paddedParts .C (μ.parts.sort (· ≥ ·))

theorem paddedPartsC_def {n : ℕ} (μ : (2 * n).Partition) :
    paddedPartsC μ = paddedParts .C (μ.parts.sort (· ≥ ·)) := rfl

/-- Zero-padded decreasing part list for a type-$D_n$ partition `μ`. -/
def paddedPartsD {n : ℕ} (μ : (2 * n).Partition) : List ℕ :=
  paddedParts .D (μ.parts.sort (· ≥ ·))

theorem paddedPartsD_def {n : ℕ} (μ : (2 * n).Partition) :
    paddedPartsD μ = paddedParts .D (μ.parts.sort (· ≥ ·)) := rfl

/-- Appending `0` (if odd) makes the length of `paddedParts .C l` even. -/
theorem paddedParts_C_length_even (l : List ℕ) : Even (paddedParts .C l).length := by
  rw [paddedParts_C]
  rcases Nat.mod_two_eq_zero_or_one l.length with h | h
  · rw [ite_eq_left h]
    exact Nat.even_iff.mpr h
  · rw [ite_eq_right (by omega), List.length_append, List.length_singleton]
    exact Nat.even_iff.mpr (by omega)

/-- The length of `paddedParts .C l` equals `2 * ((l.length + 1) / 2)`. -/
theorem paddedParts_C_length (l : List ℕ) :
    (paddedParts .C l).length = 2 * ((l.length + 1) / 2) := by
  rw [paddedParts_C]
  split_ifs with h
  · omega
  · simp only [List.length_append, List.length_singleton]
    omega

/-- Normalized symbol associated to a decreasing list `l` in series `g`. -/
def symbolOfSeries (g : ClassicalSeries) (l : List ℕ) : PartitionSymbol :=
  rawSymbol (paddedParts g l)

theorem symbolOfSeries_def (g : ClassicalSeries) (l : List ℕ) :
    symbolOfSeries g l = rawSymbol (paddedParts g l) := rfl

/-- Normalized symbol of a partition `ν` in the $B_n$ theory. -/
def symbolB {n : ℕ} (ν : (2 * n + 1).Partition) : PartitionSymbol :=
  symbolOfSeries .B (ν.parts.sort (· ≥ ·))

theorem symbolB_def {n : ℕ} (ν : (2 * n + 1).Partition) :
    symbolB ν = symbolOfSeries .B (ν.parts.sort (· ≥ ·)) := rfl

/-- Normalized symbol of a partition `μ` in the $C_n$ theory. -/
def symbolC {n : ℕ} (μ : (2 * n).Partition) : PartitionSymbol :=
  symbolOfSeries .C (μ.parts.sort (· ≥ ·))

theorem symbolC_def {n : ℕ} (μ : (2 * n).Partition) :
    symbolC μ = symbolOfSeries .C (μ.parts.sort (· ≥ ·)) := rfl

/-- Normalized symbol of a partition `μ` in the $D_n$ theory. -/
def symbolD {n : ℕ} (μ : (2 * n).Partition) : PartitionSymbol :=
  symbolOfSeries .D (μ.parts.sort (· ≥ ·))

theorem symbolD_def {n : ℕ} (μ : (2 * n).Partition) :
    symbolD μ = symbolOfSeries .D (μ.parts.sort (· ≥ ·)) := rfl

private lemma rawOdds_cons (a : ℕ) (tail : List ℕ) :
    rawOdds (a :: tail) =
      rawOdds tail ++ [a + tail.length].filter (fun x ↦ x % 2 == 1) := by
  simp [rawOdds_def, shiftedSeq_cons, List.reverse_cons, List.filter_append]

private lemma rawEvens_cons (a : ℕ) (tail : List ℕ) :
    rawEvens (a :: tail) =
      rawEvens tail ++ [a + tail.length].filter (fun x ↦ x % 2 == 0) := by
  simp [rawEvens_def, shiftedSeq_cons, List.reverse_cons, List.filter_append]

private lemma rawOdds_sub_rawEvens_step (a : ℕ) (tail : List ℕ) :
    ((rawOdds (a :: tail)).length : ℤ) - (rawEvens (a :: tail)).length =
      ((rawOdds tail).length - (rawEvens tail).length) +
        (if (a + tail.length) % 2 = 1 then 1 else -1) := by
  rw [rawOdds_cons, rawEvens_cons, List.length_append, List.length_append]
  rcases Nat.mod_two_eq_zero_or_one (a + tail.length) with h | h <;>
    simp [h] <;> omega

private lemma diff_rawOdds_rawEvens_of_parity (p : ℕ) (hp : p < 2) (xs : List ℕ)
    (hsort : xs.SortedGE) (heven : ∀ k, k % 2 = p → Even (xs.count k)) :
    ((rawOdds xs).length : ℤ) - (rawEvens xs).length =
      if p = 0 then (xs.length % 2 : ℤ) else -(xs.length % 2 : ℤ) := by
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | ind m ih =>
    match xs with
    | [] => simp [rawOdds_def, rawEvens_def, shiftedSeq_nil, ← hlen]
    | [a] =>
      have ha : a % 2 ≠ p := by
        intro h
        have hc := heven a h
        simp only [List.count_singleton, beq_self_eq_true, ↓reduceIte] at hc
        exact Nat.not_even_one hc
      have ha1 : a % 2 = 1 - p := by omega
      rcases Nat.eq_zero_or_pos p with rfl | hp1
      · simp [rawOdds_def, rawEvens_def, shiftedSeq_cons, shiftedSeq_nil, ha1, ← hlen]
      · have hp_eq : p = 1 := by omega
        subst hp_eq
        simp [rawOdds_def, rawEvens_def, shiftedSeq_cons, shiftedSeq_nil, ha1, ← hlen]
    | a :: b :: rest =>
      by_cases ha : a % 2 = p
      · have hce := heven a ha
        have hbe : b = a := by
          by_contra hne
          have hlt : b < a := lt_of_le_of_ne
            ((List.pairwise_iff_getElem.mp hsort.pairwise) 0 1 (by simp) (by simp) (by omega))
            hne
          have hnot : a ∉ b :: rest := fun hm ↦ by
            rcases List.mem_cons.mp hm with rfl | hm
            · exact hlt.ne rfl
            · have := (List.pairwise_cons.mp hsort.pairwise.tail).1 a hm
              omega
          have hc1 : (a :: b :: rest).count a = 1 := by
            rw [List.count_cons_self, List.count_eq_zero.mpr hnot]
          rw [hc1] at hce
          exact Nat.not_even_one hce
        subst b
        have hrest_sort : rest.SortedGE := hsort.pairwise.tail.tail.sortedGE
        have hrest_ev : ∀ k, k % 2 = p → Even (rest.count k) := fun k hk ↦ by
          have htot := heven k hk
          by_cases hka : k = a
          · subst hka
            have hcnt : (k :: k :: rest).count k = rest.count k + 2 := by
              rw [List.count_cons_self, List.count_cons_self]
            rw [hcnt] at htot
            exact (Nat.even_add.mp htot).mpr (by decide)
          · have hcnt : (a :: a :: rest).count k = rest.count k := by
              rw [List.count_cons_of_ne (Ne.symm hka), List.count_cons_of_ne (Ne.symm hka)]
            rwa [hcnt] at htot
        have ih_rest := ih rest.length (by simp [← hlen]) rest hrest_sort hrest_ev rfl
        rw [rawOdds_sub_rawEvens_step, rawOdds_sub_rawEvens_step, ih_rest]
        simp only [List.length_cons, ← hlen]
        split_ifs <;> omega
      · have hrest_sort : (b :: rest).SortedGE := hsort.pairwise.tail.sortedGE
        have hrest_ev : ∀ k, k % 2 = p → Even ((b :: rest).count k) := fun k hk ↦ by
          have hka : k ≠ a := fun heq ↦ ha (heq ▸ hk)
          have htot := heven k hk
          rwa [List.count_cons_of_ne (Ne.symm hka)] at htot
        have ih_tail := ih (b :: rest).length (by simp [← hlen]) (b :: rest) hrest_sort
          hrest_ev rfl
        rw [rawOdds_sub_rawEvens_step, ih_tail]
        simp only [List.length_cons, ← hlen]
        rcases Nat.eq_zero_or_pos p with rfl | hp1
        · have ha1 : a % 2 = 1 := by omega
          simp only [↓reduceIte]
          split_ifs <;> omega
        · have hp_eq : p = 1 := by omega
          subst hp_eq
          have ha0 : a % 2 = 0 := by omega
          simp only [one_ne_zero, ↓reduceIte]
          split_ifs <;> omega

private lemma diff_rawOdds_rawEvens_evenMult {n : ℕ} (μ : n.Partition)
    (hμ : μ.IsEvenPartEvenMult) :
    ((rawOdds (μ.parts.sort (· ≥ ·))).length : ℤ) -
        (rawEvens (μ.parts.sort (· ≥ ·))).length =
      (μ.parts.sort (· ≥ ·)).length % 2 := by
  have h := diff_rawOdds_rawEvens_of_parity 0 (by decide) (μ.parts.sort (· ≥ ·))
    (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE fun k hk ↦ by
      rw [← Multiset.coe_count, Multiset.sort_eq]
      exact hμ k (Nat.even_iff.mpr hk)
  simpa using h

private lemma diff_rawOdds_rawEvens_oddMult {n : ℕ} (μ : n.Partition)
    (hμ : μ.IsOddPartEvenMult) :
    ((rawEvens (μ.parts.sort (· ≥ ·))).length : ℤ) -
        (rawOdds (μ.parts.sort (· ≥ ·))).length =
      (μ.parts.sort (· ≥ ·)).length % 2 := by
  have h := diff_rawOdds_rawEvens_of_parity 1 (by decide) (μ.parts.sort (· ≥ ·))
    (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE fun k hk ↦ by
      rw [← Multiset.coe_count, Multiset.sort_eq]
      exact hμ k (Nat.odd_iff.mpr hk)
  simp only [one_ne_zero, ↓reduceIte] at h
  omega

/-- Exact row lengths of the normalized type-$B_n$ symbol (`t = -1`). -/
theorem symbolB_length {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsEvenPartEvenMult) :
    (symbolB ν).top.length = ((ν.parts.sort (· ≥ ·)).length + 1) / 2 ∧
      (symbolB ν).bot.length = (ν.parts.sort (· ≥ ·)).length / 2 := by
  have hodd := odd_length_of_isEvenPartEvenMult hν
  have hsum := rawAlpha_length_add_rawBeta_length (ν.parts.sort (· ≥ ·))
  have hdiff := diff_rawOdds_rawEvens_evenMult ν hν
  simp only [symbolB_def, symbolOfSeries_def, paddedParts_B, rawSymbol_top, rawSymbol_bot,
    rawAlpha_length, rawBeta_length] at hsum hdiff ⊢
  obtain ⟨k, hk⟩ := hodd
  omega

/-- Exact row lengths of the normalized type-$C_n$ symbol (`t = 0`). -/
theorem symbolC_length {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsOddPartEvenMult) :
    (symbolC μ).top.length = ((μ.parts.sort (· ≥ ·)).length + 1) / 2 ∧
      (symbolC μ).bot.length = ((μ.parts.sort (· ≥ ·)).length + 1) / 2 := by
  have hdiff := diff_rawOdds_rawEvens_oddMult μ hμ
  have hsum := rawAlpha_length_add_rawBeta_length (μ.parts.sort (· ≥ ·))
  simp only [symbolC_def, symbolOfSeries_def, paddedParts_C, rawAlpha_length, rawBeta_length]
    at hsum hdiff ⊢
  rcases Nat.mod_two_eq_zero_or_one (μ.parts.sort (· ≥ ·)).length with hl | hl
  · rw [ite_eq_left hl]
    simp only [rawSymbol_top, rawSymbol_bot, rawAlpha_length, rawBeta_length]
    omega
  · rw [ite_eq_right (by omega), rawSymbol_snoc_zero]
    simp only [rawSymbol_top, rawSymbol_bot, rawAlpha_length, rawBeta_length, List.length_cons]
    omega

/-- Exact row lengths of the normalized type-$D_n$ symbol (`t = 1`). -/
theorem symbolD_length {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsEvenPartEvenMult) :
    (symbolD μ).top.length = (μ.parts.sort (· ≥ ·)).length / 2 ∧
      (symbolD μ).bot.length = (μ.parts.sort (· ≥ ·)).length / 2 + 1 := by
  have hev := even_length_of_isEvenPartEvenMult hμ
  have hsum := rawAlpha_length_add_rawBeta_length (μ.parts.sort (· ≥ ·))
  have hdiff := diff_rawOdds_rawEvens_evenMult μ hμ
  simp only [symbolD_def, symbolOfSeries_def, paddedParts_D, rawSymbol_snoc_zero, rawSymbol_top,
    rawSymbol_bot, rawAlpha_length, rawBeta_length, List.length_cons] at hsum hdiff ⊢
  obtain ⟨k, hk⟩ := hev
  omega

/-! ### 2. Transposed row lengths and pairwise parity (Propositions 4, 6, and 7) -/

/-- Length of the `i`-th row (0-indexed) of the transposed Young diagram of `μ` (i.e. the
`(i + 1)`-th column length of `μ`, `∑ k ≥ i + 1, n_k`). -/
def conjRowLen {n : ℕ} (μ : n.Partition) (i : ℕ) : ℕ :=
  (μ.conjugate.parts.sort (· ≥ ·)).getD i 0

theorem conjRowLen_def {n : ℕ} (μ : n.Partition) (i : ℕ) :
    conjRowLen μ i = (μ.conjugate.parts.sort (· ≥ ·)).getD i 0 := rfl

/-- `conjRowLen μ i` equals the number of parts of `μ` strictly greater than `i`. -/
theorem conjRowLen_eq_card_filter_lt {n : ℕ} (μ : n.Partition) (i : ℕ) :
    conjRowLen μ i = (μ.parts.filter (i < ·)).card :=
  conjugate_sort_getD_eq_card_filter_lt μ i

/-- Recurrence relating consecutive transposed row lengths:
`conjRowLen μ i = μ.parts.count (i + 1) + conjRowLen μ (i + 1)`. -/
theorem conjRowLen_eq_count_add_succ {n : ℕ} (μ : n.Partition) (i : ℕ) :
    conjRowLen μ i = μ.parts.count (i + 1) + conjRowLen μ (i + 1) := by
  rw [conjRowLen_eq_card_filter_lt, conjRowLen_eq_card_filter_lt]
  have hsplit : μ.parts.filter (i < ·) =
      μ.parts.filter (· = i + 1) + μ.parts.filter (i + 1 < ·) := by
    ext x
    simp only [Multiset.count_filter, Multiset.count_add]
    by_cases h1 : i < x <;> by_cases h2 : x = i + 1 <;> by_cases h3 : i + 1 < x <;>
      simp [h1, h2, h3] <;> omega
  rw [hsplit, Multiset.card_add]
  congr 1
  rw [Multiset.count_eq_card_filter_eq]
  congr 1
  ext x
  simp [eq_comm]

/-- `conjRowLen μ 0` equals the number of parts of `μ`. -/
@[simp]
theorem conjRowLen_zero {n : ℕ} (μ : n.Partition) :
    conjRowLen μ 0 = (μ.parts.sort (· ≥ ·)).length := by
  rw [conjRowLen_eq_card_filter_lt, Multiset.length_sort]
  congr 1
  exact μ.filter_pos_parts

/-- `conjRowLen μ i` vanishes for `i ≥ μ₁`. -/
theorem conjRowLen_eq_zero_of_max_le {n : ℕ} (μ : n.Partition) {i : ℕ}
    (hi : (μ.parts.sort (· ≥ ·)).getD 0 0 ≤ i) : conjRowLen μ i = 0 := by
  rw [conjRowLen_eq_card_filter_lt, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro a ha
  have hle : a ≤ (μ.parts.sort (· ≥ ·)).getD 0 0 := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr ha)
    have hsort : (μ.parts.sort (· ≥ ·)).SortedGE :=
      (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE
    rw [List.getD_eq_getElem _ 0 (Nat.zero_lt_of_lt hj)]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hsort.pairwise) 0 j (Nat.zero_lt_of_lt hj) hj hj0
  omega

/-- **Type-$B_n$ transposed-row parity pattern**:
for any orthogonal partition `ν` of `2 * n + 1`, the first transposed row has odd length,
consecutive rows `(2j + 1, 2j + 2)` (0-indexed) have matching parity, and if the number of
transposed rows `m = ν₁` is even (and positive) then the shortest row has even length. -/
theorem prop_Pb {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsEvenPartEvenMult) :
    Odd (conjRowLen ν 0) ∧
      (∀ j : ℕ, conjRowLen ν (2 * j + 1) % 2 = conjRowLen ν (2 * j + 2) % 2) ∧
      (let m := (ν.parts.sort (· ≥ ·)).getD 0 0
       1 ≤ m → Even m → Even (conjRowLen ν (m - 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [conjRowLen_zero]
    exact odd_length_of_isEvenPartEvenMult hν
  · intro j
    rw [conjRowLen_eq_count_add_succ, show 2 * j + 1 + 1 = 2 * j + 2 by omega]
    have hev : Even (ν.parts.count (2 * j + 2)) := hν (2 * j + 2) ⟨j + 1, by omega⟩
    obtain ⟨k, hk⟩ := hev
    omega
  · intro m hm hev
    have hsucc : conjRowLen ν m = 0 := conjRowLen_eq_zero_of_max_le ν le_rfl
    have hrec := conjRowLen_eq_count_add_succ ν (m - 1)
    rw [Nat.sub_add_cancel hm, hsucc, add_zero] at hrec
    rw [hrec]
    exact hν m hev

/-- **Type-$C_n$ transposed-row parity pattern**:
for any symplectic partition `μ` of `2 * n`, consecutive transposed rows `(2j, 2j + 1)`
(0-indexed) have matching parity, and if the number of transposed rows `m = μ₁` is odd then the
shortest row has even length. -/
theorem prop_Pc {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsOddPartEvenMult) :
    (∀ j : ℕ, conjRowLen μ (2 * j) % 2 = conjRowLen μ (2 * j + 1) % 2) ∧
      (let m := (μ.parts.sort (· ≥ ·)).getD 0 0
       Odd m → Even (conjRowLen μ (m - 1))) := by
  refine ⟨?_, ?_⟩
  · intro j
    rw [conjRowLen_eq_count_add_succ]
    have hev : Even (μ.parts.count (2 * j + 1)) := hμ (2 * j + 1) ⟨j, by omega⟩
    obtain ⟨k, hk⟩ := hev
    omega
  · intro m hm
    obtain ⟨r, hr⟩ := hm
    have hm_pos : 1 ≤ m := by omega
    have hsucc : conjRowLen μ m = 0 := conjRowLen_eq_zero_of_max_le μ le_rfl
    have hrec := conjRowLen_eq_count_add_succ μ (m - 1)
    rw [Nat.sub_add_cancel hm_pos, hsucc, add_zero] at hrec
    rw [hrec]
    exact hμ m ⟨r, hr⟩

/-- **Type-$D_n$ transposed-row parity pattern**:
for any orthogonal partition `μ` of `2 * n`, the first transposed row has even length, consecutive
rows `(2j + 1, 2j + 2)` (0-indexed) have matching parity, and if the number of transposed rows
`m = μ₁` is even (and positive) then the shortest row has even length. -/
theorem prop_Pd {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsEvenPartEvenMult) :
    Even (conjRowLen μ 0) ∧
      (∀ j : ℕ, conjRowLen μ (2 * j + 1) % 2 = conjRowLen μ (2 * j + 2) % 2) ∧
      (let m := (μ.parts.sort (· ≥ ·)).getD 0 0
       1 ≤ m → Even m → Even (conjRowLen μ (m - 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [conjRowLen_zero]
    exact even_length_of_isEvenPartEvenMult hμ
  · intro j
    rw [conjRowLen_eq_count_add_succ, show 2 * j + 1 + 1 = 2 * j + 2 by omega]
    have hev : Even (μ.parts.count (2 * j + 2)) := hμ (2 * j + 2) ⟨j + 1, by omega⟩
    obtain ⟨k, hk⟩ := hev
    omega
  · intro m hm hev
    have hsucc : conjRowLen μ m = 0 := conjRowLen_eq_zero_of_max_le μ le_rfl
    have hrec := conjRowLen_eq_count_add_succ μ (m - 1)
    rw [Nat.sub_add_cancel hm, hsucc, add_zero] at hrec
    rw [hrec]
    exact hμ m hev

end Papers.arxiv_1708_07084
