module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bao Shou, "Symbol Invariant of Partition
   and the Construction", arXiv:1708.07084, https://arxiv.org/abs/1708.07084. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   the package README.md.
-/

public import Papers.arxiv_1708_07084.UnifiedSymbol

import Mathlib.Tactic.IntervalCases

/-!
# Old and Alternative Symbol Definitions, Equivalences, and Formal Operations

This module formalizes the remaining Section 2 material of `arXiv:1708.07084v2`: the classical old
symbol definitions (Definition 1, Lemmas 2.2, 2.4, and 2.6), the intermediate
alternative symbol definitions (Definition 2), their equivalences
(Propositions 2 and 3, and equivalence to Definition 3), the paper's Section 2
worked examples ($B_{10}$, $C_{10}$, $C_{12}$, $D_{10}$), and the formal zero-appending /
part-prepending operations (Lemmas 2.10 and 2.12).

## Main declarations

- **Old and alternative definitions**:
  `Papers.arxiv_1708_07084.oldSymbolB`, `Papers.arxiv_1708_07084.oldSymbolC`,
  `Papers.arxiv_1708_07084.oldSymbolD`, `Papers.arxiv_1708_07084.altSymbolB`,
  `Papers.arxiv_1708_07084.altSymbolC`, `Papers.arxiv_1708_07084.altSymbolD`.
- **Length differences (Lemmas 2.2, 2.4, and 2.6)**:
  `Papers.arxiv_1708_07084.oldSymbolB_length`, `Papers.arxiv_1708_07084.oldSymbolC_length`,
  `Papers.arxiv_1708_07084.oldSymbolD_length`,
  `Papers.arxiv_1708_07084.oldSymbolD_length_of_isRigidTypeD`.
- **Equivalences (Propositions 2 and 3, Definition 3)**:
  `Papers.arxiv_1708_07084.altSymbolB_eq_oldSymbolB`,
  `Papers.arxiv_1708_07084.altSymbolC_eq_oldSymbolC`,
  `Papers.arxiv_1708_07084.altSymbolD_eq_oldSymbolD`,
  `Papers.arxiv_1708_07084.symbolB_eq_oldSymbolB`,
  `Papers.arxiv_1708_07084.symbolEquiv_symbolC_oldSymbolC`,
  `Papers.arxiv_1708_07084.symbolEquiv_symbolD_oldSymbolD`.
- **Formal operations (Lemmas 2.10 and 2.12)**:
  `Papers.arxiv_1708_07084.rawSymbol_cons`, `Papers.arxiv_1708_07084.lemma_Lem_one_zero`,
  `Papers.arxiv_1708_07084.lemma_Lem_two_zeros`,
  `Papers.arxiv_1708_07084.lemma_Lem_v_append_zeros`,
  `Papers.arxiv_1708_07084.lemma_Lem_v_prepend`.
- **Worked examples**:
  `Papers.arxiv_1708_07084.exampleB10Part`, `Papers.arxiv_1708_07084.exampleC10Part`,
  `Papers.arxiv_1708_07084.exampleC12Part`, `Papers.arxiv_1708_07084.exampleD10Part`, and
  their symbol checks.

## Source correspondence

- `main.tex` (Bao Shou, *Symbol Invariant of Partition and the
  Construction*, `arXiv:1708.07084v2`, CC0 1.0):
  - Section 2.1 (lines 374–519, Definition 1, Eqs. (2.2)–(2.4), Lemmas 2.2, 2.4, and 2.6).
  - Section 2.2 (lines 529–681, Definition 2, Propositions 2 and 3).
  - Section 2.3 (lines 751–801, Lemmas 2.10 and 2.12, Eqs. (2.27)–(2.30)).

## Formalization notes

None for Section 2. (The rigidity hypothesis `1 ∈ μ.parts` used in the old type-$D_n$ symbol
definition is stated explicitly in Definition 1 and Lemma 2.6.)
-/

@[expose] public section

namespace Papers.arxiv_1708_07084

open Nat.Partition

/-! ### 1. Old symbol definitions and length lemmas -/

/-- The old definition of the type-$B_n$ symbol of a partition `ν` of `2 * n + 1`. -/
def oldSymbolB {n : ℕ} (ν : (2 * n + 1).Partition) : PartitionSymbol :=
  rawSymbol (ν.parts.sort (· ≥ ·))

theorem oldSymbolB_def {n : ℕ} (ν : (2 * n + 1).Partition) :
    oldSymbolB ν = rawSymbol (ν.parts.sort (· ≥ ·)) := rfl

/-- The old definition of the type-$C_n$ symbol of a partition `μ` of `2 * n`: appends a trailing
`0` when the partition length is even, then swaps the `f`- and `g`-rows so `α` comes from `g` and
`β` comes from `f`. -/
def oldSymbolC {n : ℕ} (μ : (2 * n).Partition) : PartitionSymbol :=
  let l := μ.parts.sort (· ≥ ·)
  let p := if l.length % 2 = 0 then l ++ [0] else l
  let s := rawSymbol p
  ⟨s.bot, s.top⟩

theorem oldSymbolC_def {n : ℕ} (μ : (2 * n).Partition) :
    oldSymbolC μ =
      let l := μ.parts.sort (· ≥ ·)
      let p := if l.length % 2 = 0 then l ++ [0] else l
      let s := rawSymbol p
      ⟨s.bot, s.top⟩ := rfl

/-- The old definition of the type-$D_n$ symbol of a partition `μ` of `2 * n`: swaps the `f`- and
`g`-rows of `rawSymbol` and deletes the initial entry `β₁ = 0` from the bottom row. -/
def oldSymbolD {n : ℕ} (μ : (2 * n).Partition) : PartitionSymbol :=
  let s := rawSymbol (μ.parts.sort (· ≥ ·))
  ⟨s.bot, s.top.tail⟩

theorem oldSymbolD_def {n : ℕ} (μ : (2 * n).Partition) :
    oldSymbolD μ =
      let s := rawSymbol (μ.parts.sort (· ≥ ·))
      ⟨s.bot, s.top.tail⟩ := rfl

/-- The normalized type-$B_n$ symbol `symbolB` coincides with `oldSymbolB`. -/
theorem symbolB_eq_oldSymbolB {n : ℕ} (ν : (2 * n + 1).Partition) :
    symbolB ν = oldSymbolB ν := by
  rw [symbolB_def, symbolOfSeries_def, paddedParts_B, oldSymbolB_def]

/-- In type $B_n$, the top row of `oldSymbolB ν` has one more entry than the bottom row, and their
total length equals the number of parts of `ν`. -/
theorem oldSymbolB_length {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsEvenPartEvenMult) :
    (oldSymbolB ν).top.length = (oldSymbolB ν).bot.length + 1 ∧
      (oldSymbolB ν).top.length + (oldSymbolB ν).bot.length =
        (ν.parts.sort (· ≥ ·)).length := by
  rw [← symbolB_eq_oldSymbolB]
  obtain ⟨h1, h2⟩ := symbolB_length hν
  have hodd := odd_length_of_isEvenPartEvenMult hν
  obtain ⟨k, hk⟩ := hodd
  omega

/-- In type $C_n$, the top row of `oldSymbolC μ` has one more entry than the bottom row, and
their total length equals `l + 1` when `l` is even and `l` when `l` is odd. -/
theorem oldSymbolC_length {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsOddPartEvenMult) :
    (oldSymbolC μ).top.length = (oldSymbolC μ).bot.length + 1 ∧
      (oldSymbolC μ).top.length + (oldSymbolC μ).bot.length =
        if (μ.parts.sort (· ≥ ·)).length % 2 = 0 then
          (μ.parts.sort (· ≥ ·)).length + 1
        else (μ.parts.sort (· ≥ ·)).length := by
  have hclen := symbolC_length hμ
  rw [symbolC_def, symbolOfSeries_def, paddedParts_C] at hclen
  rw [oldSymbolC_def]
  dsimp only
  set l := μ.parts.sort (· ≥ ·)
  have hsum := rawAlpha_length_add_rawBeta_length l
  rw [rawAlpha_length, rawBeta_length] at hsum
  change (rawSymbol (if l.length % 2 = 0 then l else l ++ [0])).top.length = (l.length + 1) / 2 ∧
    (rawSymbol (if l.length % 2 = 0 then l else l ++ [0])).bot.length = (l.length + 1) / 2
    at hclen
  change (rawSymbol (if l.length % 2 = 0 then l ++ [0] else l)).bot.length =
      (rawSymbol (if l.length % 2 = 0 then l ++ [0] else l)).top.length + 1 ∧
    (rawSymbol (if l.length % 2 = 0 then l ++ [0] else l)).bot.length +
      (rawSymbol (if l.length % 2 = 0 then l ++ [0] else l)).top.length =
      if l.length % 2 = 0 then l.length + 1 else l.length
  rcases Nat.mod_two_eq_zero_or_one l.length with hl | hl
  · simp only [hl, ↓reduceIte] at hclen ⊢
    rw [rawSymbol_snoc_zero]
    simp only [rawSymbol_top, rawSymbol_bot, List.length_cons, rawAlpha_length,
      rawBeta_length] at hclen ⊢
    omega
  · have hne : l.length % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte] at hclen ⊢
    rw [rawSymbol_snoc_zero] at hclen
    simp only [rawSymbol_top, rawSymbol_bot, rawAlpha_length, rawBeta_length,
      List.length_cons] at hclen ⊢
    omega

private lemma head?_rawAlpha_eq_some_zero_of_getLast?_one {xs : List ℕ}
    (hlast : xs.getLast? = some 1) : (rawAlpha xs).head? = some 0 := by
  have hne : xs ≠ [] := List.ne_nil_of_mem (List.mem_of_getLast? hlast)
  have hgl : xs.getLast hne = 1 := by
    simpa [List.getLast?_eq_some_getLast hne] using hlast
  have hxs : xs = xs.dropLast ++ [1] := by
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    rw [hgl]
  have hsh : shiftedSeq xs = (shiftedSeq xs.dropLast).map (· + 1) ++ [1] := by
    conv_lhs => rw [hxs]
    clear hxs hlast hne hgl
    induction xs.dropLast with
    | nil => rfl
    | cons a t ih =>
      simp only [List.cons_append, shiftedSeq_cons, List.length_append, List.length_singleton,
        List.map_cons, ih]
      exact congrArg (· :: _) (by omega)
  have hrev : (shiftedSeq xs).reverse = 1 :: ((shiftedSeq xs.dropLast).map (· + 1)).reverse := by
    rw [hsh, List.reverse_append]
    rfl
  have hodds : ∃ t, rawOdds xs = 1 :: t := by
    rw [rawOdds_def, hrev, List.filter_cons_of_pos (by decide)]
    exact ⟨_, rfl⟩
  obtain ⟨t, ht⟩ := hodds
  rw [rawAlpha_def, ht]
  simp

private lemma getLast?_sort_parts_eq_some_one_of_one_mem {n : ℕ} {μ : n.Partition}
    (h1 : 1 ∈ μ.parts) : (μ.parts.sort (· ≥ ·)).getLast? = some 1 := by
  set l := μ.parts.sort (· ≥ ·)
  have hmem : 1 ∈ l := (Multiset.mem_sort (· ≥ ·)).mpr h1
  have hne : l ≠ [] := List.ne_nil_of_mem hmem
  have hsort : l.SortedGE := (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE
  have hlast_mem : l.getLast hne ∈ l := List.getLast_mem hne
  have hpos : 0 < l.getLast hne := μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hlast_mem)
  obtain ⟨i, hi, hi1⟩ := List.getElem_of_mem hmem
  have hle : l.getLast hne ≤ 1 := by
    rw [List.getLast_eq_getElem]
    calc
      l[l.length - 1] ≤ l[i] := by
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with heq | hlt
        · subst heq; exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hsort.pairwise) i (l.length - 1) hi (by omega) hlt
      _ = 1 := hi1
  have hge : 1 ≤ l.getLast hne := hpos
  have heq1 : l.getLast hne = 1 := le_antisymm hle hge
  rw [List.getLast?_eq_some_getLast hne, heq1]

/-- In type $D_n$, when `1 ∈ μ.parts` (which holds for every rigid partition of positive rank),
`oldSymbolD μ` has top row length one greater than bottom row length, and total length `l - 1`. -/
theorem oldSymbolD_length {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsEvenPartEvenMult)
    (h1 : 1 ∈ μ.parts) :
    (oldSymbolD μ).top.length = (oldSymbolD μ).bot.length + 1 ∧
      (oldSymbolD μ).top.length + (oldSymbolD μ).bot.length + 1 =
        (μ.parts.sort (· ≥ ·)).length := by
  have hdlen := symbolD_length hμ
  rw [symbolD_def, symbolOfSeries_def, paddedParts_D, rawSymbol_snoc_zero] at hdlen
  simp only [rawSymbol_top, rawSymbol_bot, List.length_cons] at hdlen
  rw [oldSymbolD_def]
  simp only [rawSymbol_bot, rawSymbol_top, List.length_tail]
  set l := μ.parts.sort (· ≥ ·)
  have hlast : l.getLast? = some 1 := getLast?_sort_parts_eq_some_one_of_one_mem h1
  have hhead : (rawAlpha l).head? = some 0 := head?_rawAlpha_eq_some_zero_of_getLast?_one hlast
  have hpos_alpha : 0 < (rawAlpha l).length := by
    cases h : rawAlpha l with
    | nil => rw [h] at hhead; simp at hhead
    | cons _ _ => simp
  have hsum := rawAlpha_length_add_rawBeta_length l
  change (rawBeta l).length = l.length / 2 ∧ (rawAlpha l).length + 1 = l.length / 2 + 1 at hdlen
  omega

/-- Specialization of `oldSymbolD_length` to any rigid type-$D_n$ partition of positive rank. -/
theorem oldSymbolD_length_of_isRigidTypeD {n : ℕ} (hn : 1 ≤ n) {μ : (2 * n).Partition}
    (hμ : IsRigidTypeD μ) :
    (oldSymbolD μ).top.length = (oldSymbolD μ).bot.length + 1 ∧
      (oldSymbolD μ).top.length + (oldSymbolD μ).bot.length + 1 =
        (μ.parts.sort (· ≥ ·)).length :=
  oldSymbolD_length hμ.1 (one_mem_parts_of_isRigidTypeD hn hμ)

/-! ### 2. Alternative symbols (Definition 2), Propositions 2 and 3, and Definition 3 -/

/-- Alternative type-$B_n$ symbol agreeing directly with `oldSymbolB`. -/
def altSymbolB {n : ℕ} (ν : (2 * n + 1).Partition) : PartitionSymbol :=
  rawSymbol (ν.parts.sort (· ≥ ·))

theorem altSymbolB_def {n : ℕ} (ν : (2 * n + 1).Partition) :
    altSymbolB ν = rawSymbol (ν.parts.sort (· ≥ ·)) := rfl

/-- Alternative type-$C_n$ symbol: for even length, prepends `0` on the left of the top row of
`rawSymbol`; for odd length, appends `0` to the partition, computes `rawSymbol`, and drops the
leading entry of the bottom row. -/
def altSymbolC {n : ℕ} (μ : (2 * n).Partition) : PartitionSymbol :=
  let l := μ.parts.sort (· ≥ ·)
  if l.length % 2 = 0 then
    let s := rawSymbol l
    ⟨0 :: s.top, s.bot⟩
  else
    let s := rawSymbol (l ++ [0])
    ⟨s.top, s.bot.tail⟩

theorem altSymbolC_def {n : ℕ} (μ : (2 * n).Partition) :
    altSymbolC μ =
      let l := μ.parts.sort (· ≥ ·)
      if l.length % 2 = 0 then
        let s := rawSymbol l
        ⟨0 :: s.top, s.bot⟩
      else
        let s := rawSymbol (l ++ [0])
        ⟨s.top, s.bot.tail⟩ := rfl

/-- Alternative type-$D_n$ symbol: appends `0` to the partition, computes `rawSymbol`, and drops
the first two entries of the bottom row. -/
def altSymbolD {n : ℕ} (μ : (2 * n).Partition) : PartitionSymbol :=
  let s := rawSymbol (μ.parts.sort (· ≥ ·) ++ [0])
  ⟨s.top, s.bot.drop 2⟩

theorem altSymbolD_def {n : ℕ} (μ : (2 * n).Partition) :
    altSymbolD μ =
      let s := rawSymbol (μ.parts.sort (· ≥ ·) ++ [0])
      ⟨s.top, s.bot.drop 2⟩ := rfl

/-- Equivalence in type $B_n$: `altSymbolB ν = oldSymbolB ν`. -/
theorem altSymbolB_eq_oldSymbolB {n : ℕ} (ν : (2 * n + 1).Partition) :
    altSymbolB ν = oldSymbolB ν := rfl

/-- Equivalence in type $C_n$: `altSymbolC μ = oldSymbolC μ`. -/
theorem altSymbolC_eq_oldSymbolC {n : ℕ} (μ : (2 * n).Partition) :
    altSymbolC μ = oldSymbolC μ := by
  rw [altSymbolC_def, oldSymbolC_def]
  dsimp only
  split_ifs with hl
  · rw [rawSymbol_snoc_zero]
  · rw [rawSymbol_snoc_zero]
    rfl

/-- Equivalence in type $D_n$: `altSymbolD μ = oldSymbolD μ` whenever `1 ∈ μ.parts` (or
`n = 0`). -/
theorem altSymbolD_eq_oldSymbolD {n : ℕ} {μ : (2 * n).Partition}
    (h1 : 1 ∈ μ.parts ∨ n = 0) : altSymbolD μ = oldSymbolD μ := by
  rw [altSymbolD_def, oldSymbolD_def]
  dsimp only
  rw [rawSymbol_snoc_zero]
  ext1
  · rfl
  · rcases h1 with h1 | rfl
    · have hhead : (rawAlpha (μ.parts.sort (· ≥ ·))).head? = some 0 :=
        head?_rawAlpha_eq_some_zero_of_getLast?_one (getLast?_sort_parts_eq_some_one_of_one_mem h1)
      cases h : rawAlpha (μ.parts.sort (· ≥ ·)) with
      | nil => rw [h] at hhead; simp at hhead
      | cons a t => simp [rawSymbol_top]
    · have hnil : μ.parts.sort (· ≥ ·) = [] := by
        have hsum : (μ.parts.sort (· ≥ ·)).sum = 0 := μ.sum_sort_parts.trans (Nat.mul_zero 2)
        cases hl : μ.parts.sort (· ≥ ·) with
        | nil => rfl
        | cons x xs =>
          have hx : 0 < x := μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (by rw [hl]; simp))
          rw [hl, List.sum_cons] at hsum
          omega
      rw [hnil]
      decide

/-- Equivalence between `altSymbolD` and `oldSymbolD` for every rigid type-$D_n$ partition. -/
theorem altSymbolD_eq_oldSymbolD_of_isRigidTypeD {n : ℕ} {μ : (2 * n).Partition}
    (hμ : IsRigidTypeD μ) : altSymbolD μ = oldSymbolD μ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact altSymbolD_eq_oldSymbolD (Or.inr rfl)
  · exact altSymbolD_eq_oldSymbolD (Or.inl (one_mem_parts_of_isRigidTypeD hn hμ))

/-- Equivalence up to leading zeros between the normalized symbol `symbolC μ` and the old symbol
`oldSymbolC μ`. -/
theorem symbolEquiv_symbolC_oldSymbolC {n : ℕ} (μ : (2 * n).Partition) :
    SymbolEquiv (symbolC μ) (oldSymbolC μ) := by
  rw [symbolC_def, symbolOfSeries_def, paddedParts_C, ← altSymbolC_eq_oldSymbolC, altSymbolC_def]
  dsimp only
  split_ifs with hl
  · rw [symbolEquiv_iff]
    simp
  · rw [symbolEquiv_iff, rawSymbol_snoc_zero]
    simp

/-- Equivalence up to leading zeros between the normalized symbol `symbolD μ` and the old symbol
`oldSymbolD μ` when `1 ∈ μ.parts` (or `n = 0`). -/
theorem symbolEquiv_symbolD_oldSymbolD {n : ℕ} {μ : (2 * n).Partition}
    (h1 : 1 ∈ μ.parts ∨ n = 0) : SymbolEquiv (symbolD μ) (oldSymbolD μ) := by
  rw [symbolD_def, symbolOfSeries_def, paddedParts_D, ← altSymbolD_eq_oldSymbolD h1, altSymbolD_def]
  dsimp only
  rw [symbolEquiv_iff, rawSymbol_snoc_zero]
  rcases h1 with h1 | rfl
  · have hhead : (rawAlpha (μ.parts.sort (· ≥ ·))).head? = some 0 :=
      head?_rawAlpha_eq_some_zero_of_getLast?_one (getLast?_sort_parts_eq_some_one_of_one_mem h1)
    cases h : rawAlpha (μ.parts.sort (· ≥ ·)) with
    | nil => rw [h] at hhead; simp at hhead
    | cons a t =>
      rw [h] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst a
      simp [rawSymbol_top, rawSymbol_bot, h]
  · have hnil : μ.parts.sort (· ≥ ·) = [] := by
      have hsum : (μ.parts.sort (· ≥ ·)).sum = 0 := μ.sum_sort_parts.trans (Nat.mul_zero 2)
      cases hl : μ.parts.sort (· ≥ ·) with
      | nil => rfl
      | cons x xs =>
        have hx : 0 < x := μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (by rw [hl]; simp))
        rw [hl, List.sum_cons] at hsum
        omega
    rw [hnil]
    decide

/-- Equivalence up to leading zeros between `symbolD μ` and `oldSymbolD μ` for every rigid
type-$D_n$ partition. -/
theorem symbolEquiv_symbolD_oldSymbolD_of_isRigidTypeD {n : ℕ} {μ : (2 * n).Partition}
    (hμ : IsRigidTypeD μ) : SymbolEquiv (symbolD μ) (oldSymbolD μ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact symbolEquiv_symbolD_oldSymbolD (Or.inr rfl)
  · exact symbolEquiv_symbolD_oldSymbolD (Or.inl (one_mem_parts_of_isRigidTypeD hn hμ))

/-! ### 3. Section 2 worked examples ($B_{10}$, $C_{10}$, $C_{12}$, $D_{10}$) -/

/-- The $B_{10}$ rigid special partition `3^3 2^4 1^4` of `21 = 2 * 10 + 1`. -/
def exampleB10Part : (2 * 10 + 1).Partition :=
  ofList [3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1] rfl

theorem exampleB10Part_def :
    exampleB10Part = ofList [3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1] rfl := rfl

/-- The $C_{10}$ rigid special partition `3^2 2^6 1^2` of `20 = 2 * 10`. -/
def exampleC10Part : (2 * 10).Partition :=
  ofList [3, 3, 2, 2, 2, 2, 2, 2, 1, 1] rfl

theorem exampleC10Part_def :
    exampleC10Part = ofList [3, 3, 2, 2, 2, 2, 2, 2, 1, 1] rfl := rfl

/-- The $C_{12}$ (rank `n = 6`, `2 * 6 = 12`) partition `3^2 2 1^4` of `12`. -/
def exampleC12Part : (2 * 6).Partition :=
  ofList [3, 3, 2, 1, 1, 1, 1] rfl

theorem exampleC12Part_def :
    exampleC12Part = ofList [3, 3, 2, 1, 1, 1, 1] rfl := rfl

/-- The $D_{10}$ rigid partition `4^2 3 2^2 1^5` of `20 = 2 * 10`. -/
def exampleD10Part : (2 * 10).Partition :=
  ofList [4, 4, 3, 2, 2, 1, 1, 1, 1, 1] rfl

theorem exampleD10Part_def :
    exampleD10Part = ofList [4, 4, 3, 2, 2, 1, 1, 1, 1, 1] rfl := rfl

private lemma sort_example_B10 :
    exampleB10Part.parts.sort (· ≥ ·) = [3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1] := by
  change (ofList [3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1] _).parts.sort (· ≥ ·) = _
  exact sort_ofList_of_sortedGE_pos _ (by decide) (by decide) _

private lemma sort_example_C10 :
    exampleC10Part.parts.sort (· ≥ ·) = [3, 3, 2, 2, 2, 2, 2, 2, 1, 1] := by
  change (ofList [3, 3, 2, 2, 2, 2, 2, 2, 1, 1] _).parts.sort (· ≥ ·) = _
  exact sort_ofList_of_sortedGE_pos _ (by decide) (by decide) _

private lemma sort_example_C12 :
    exampleC12Part.parts.sort (· ≥ ·) = [3, 3, 2, 1, 1, 1, 1] := by
  change (ofList [3, 3, 2, 1, 1, 1, 1] _).parts.sort (· ≥ ·) = _
  exact sort_ofList_of_sortedGE_pos _ (by decide) (by decide) _

private lemma sort_example_D10 :
    exampleD10Part.parts.sort (· ≥ ·) = [4, 4, 3, 2, 2, 1, 1, 1, 1, 1] := by
  change (ofList [4, 4, 3, 2, 2, 1, 1, 1, 1, 1] _).parts.sort (· ≥ ·) = _
  exact sort_ofList_of_sortedGE_pos _ (by decide) (by decide) _

private lemma conjugate_sort_length {n : ℕ} (μ : n.Partition) :
    (μ.conjugate.parts.sort (· ≥ ·)).length = (μ.parts.sort (· ≥ ·)).getD 0 0 := by
  rw [Multiset.length_sort, ← YoungDiagram.colLen_zero_ofPartition,
    YoungDiagram.ofPartition_conjugate, YoungDiagram.colLen_transpose,
    YoungDiagram.rowLen_ofPartition]

/-- `exampleB10Part` (`3^3 2^4 1^4`) is rigid special of type $B_{10}$. -/
theorem example_B10_isRigidSpecial : exampleB10Part.IsRigidSpecialTypeB := by
  have hparts : exampleB10Part.parts = ([3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1] : Multiset ℕ) := by
    change (ofList [3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1] _).parts = _
    exact ofList_parts_of_pos _ (by decide) _
  have hconj : exampleB10Part.conjugate.parts = ([11, 7, 3] : Multiset ℕ) := by
    have hsort : exampleB10Part.conjugate.parts.sort (· ≥ ·) = [11, 7, 3] := by
      refine List.ext_getElem (by
        rw [conjugate_sort_length, sort_example_B10]
        decide) fun i hi1 hi2 ↦ ?_
      have h0 : (exampleB10Part.conjugate.parts.sort (· ≥ ·)).getD i 0 =
          (exampleB10Part.parts.filter (i < ·)).card :=
        conjugate_sort_getD_eq_card_filter_lt exampleB10Part i
      rw [List.getD_eq_getElem _ _ hi1, hparts] at h0
      rw [h0]
      simp only [List.length_cons, List.length_nil] at hi2
      interval_cases i <;>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] <;> decide
    have hcoe : ((exampleB10Part.conjugate.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ) =
        (([11, 7, 3] : List ℕ) : Multiset ℕ) := congrArg (fun l : List ℕ ↦ (l : Multiset ℕ)) hsort
    rwa [Multiset.sort_eq] at hcoe
  refine ⟨⟨fun k hk ↦ ?_, fun i ↦ ?_, fun a ha ↦ ?_⟩,
    ⟨⟨10, rfl⟩, fun k hk ↦ ?_, fun k hk ↦ ?_⟩⟩
  · rw [hparts]
    rcases le_or_gt k 4 with hle | hgt
    · interval_cases k <;> first | decide | exact absurd hk (by decide)
    · have : Multiset.count k ([3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1] : Multiset ℕ) = 0 :=
        Multiset.count_eq_zero.mpr (by simp; omega)
      rw [this]; exact Even.zero
  · rw [sort_example_B10]
    rcases lt_or_ge i 11 with hi | hi
    · interval_cases i <;> decide
    · rw [List.getD_eq_default _ _ (by simp [hi])]; exact Nat.zero_le _
  · rw [hparts]
    have ha_mod := Nat.odd_iff.mp ha
    rcases le_or_gt a 4 with hle | hgt
    · rcases (by omega : a = 1 ∨ a = 3) with rfl | rfl <;> decide
    · have : Multiset.count a ([3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1] : Multiset ℕ) = 0 :=
        Multiset.count_eq_zero.mpr (by simp; omega)
      omega
  · rw [hparts]
    rcases le_or_gt k 4 with hle | hgt
    · interval_cases k <;> first | decide | exact absurd hk (by decide)
    · rw [Multiset.count_eq_zero.mpr (by simp; omega)]; exact Even.zero
  · rw [hconj]
    rcases le_or_gt k 12 with hle | hgt
    · interval_cases k <;> first | decide | exact absurd hk (by decide)
    · rw [Multiset.count_eq_zero.mpr (by simp; omega)]; exact Even.zero

/-- `exampleD10Part` (`4^2 3 2^2 1^5`) is rigid of type $D_{10}$. -/
theorem example_D10_isRigid : IsRigidTypeD exampleD10Part := by
  have hparts : exampleD10Part.parts = ([4, 4, 3, 2, 2, 1, 1, 1, 1, 1] : Multiset ℕ) := by
    change (ofList [4, 4, 3, 2, 2, 1, 1, 1, 1, 1] _).parts = _
    exact ofList_parts_of_pos _ (by decide) _
  refine ⟨fun k hk ↦ ?_, fun i ↦ ?_, fun a ha ↦ ?_⟩
  · rw [hparts]
    rcases le_or_gt k 5 with hle | hgt
    · interval_cases k <;> first | decide | exact absurd hk (by decide)
    · rw [Multiset.count_eq_zero.mpr (by simp; omega)]; exact Even.zero
  · rw [sort_example_D10]
    rcases lt_or_ge i 10 with hi | hi
    · interval_cases i <;> decide
    · rw [List.getD_eq_default _ _ (by simp [hi])]; exact Nat.zero_le _
  · rw [hparts]
    have ha_mod := Nat.odd_iff.mp ha
    rcases le_or_gt a 5 with hle | hgt
    · rcases (by omega : a = 1 ∨ a = 3 ∨ a = 5) with rfl | rfl | rfl <;> decide
    · rw [Multiset.count_eq_zero.mpr (by simp; omega)]; omega

/-- Exact symbol values for the $B_{10}$ example `3^3 2^4 1^4`. -/
theorem example_B10_symbol :
    symbolB exampleB10Part = ⟨[0, 0, 1, 1, 1, 1], [1, 1, 1, 1, 2]⟩ := by
  rw [symbolB_def, symbolOfSeries_def, paddedParts_B, sort_example_B10]
  decide

/-- Exact old/normalized symbol values and equivalence for the $C_{10}$ example `3^2 2^6 1^2`. -/
theorem example_C10_symbol :
    oldSymbolC exampleC10Part = ⟨[0, 0, 1, 1, 1, 1], [1, 1, 1, 1, 2]⟩ ∧
      symbolC exampleC10Part = ⟨[0, 1, 1, 1, 1], [1, 1, 1, 1, 2]⟩ ∧
      SymbolEquiv (oldSymbolC exampleC10Part) (symbolC exampleC10Part) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [oldSymbolC_def, sort_example_C10]; decide
  · rw [symbolC_def, symbolOfSeries_def, paddedParts_C, sort_example_C10]; decide
  · exact (symbolEquiv_symbolC_oldSymbolC exampleC10Part).symm

/-- Exact old/normalized symbol values and equivalence for the $C_{12}$ (`2 * 6 = 12`) example
`3^2 2 1^4`. -/
theorem example_C12_symbol :
    oldSymbolC exampleC12Part = ⟨[1, 1, 1, 1], [0, 0, 2]⟩ ∧
      symbolC exampleC12Part = ⟨[1, 1, 1, 1], [0, 0, 0, 2]⟩ ∧
      SymbolEquiv (oldSymbolC exampleC12Part) (symbolC exampleC12Part) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [oldSymbolC_def, sort_example_C12]; decide
  · rw [symbolC_def, symbolOfSeries_def, paddedParts_C, sort_example_C12]; decide
  · exact (symbolEquiv_symbolC_oldSymbolC exampleC12Part).symm

/-- Exact old/normalized symbol values and equivalence for the $D_{10}$ example `4^2 3 2^2 1^5`. -/
theorem example_D10_symbol :
    oldSymbolD exampleD10Part = ⟨[1, 1, 2, 2, 2], [0, 0, 0, 2]⟩ ∧
      symbolD exampleD10Part = ⟨[1, 1, 2, 2, 2], [0, 0, 0, 0, 0, 2]⟩ ∧
      SymbolEquiv (oldSymbolD exampleD10Part) (symbolD exampleD10Part) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [oldSymbolD_def, sort_example_D10]; decide
  · rw [symbolD_def, symbolOfSeries_def, paddedParts_D, sort_example_D10]; decide
  · exact (symbolEquiv_symbolD_oldSymbolD_of_isRigidTypeD example_D10_isRigid).symm

/-! ### 4. Formal operations on partitions (Lemmas 2.10 and 2.12) -/

/-- Appending one trailing zero to `paddedParts g l` swaps rows of `symbolOfSeries g l` and
prepends `0` to the bottom row. -/
theorem lemma_Lem_one_zero (g : ClassicalSeries) (l : List ℕ) :
    rawSymbol (paddedParts g l ++ [0]) =
      ⟨(symbolOfSeries g l).bot, 0 :: (symbolOfSeries g l).top⟩ := by
  rw [symbolOfSeries_def, rawSymbol_snoc_zero]

/-- Appending two trailing zeros to `paddedParts g l` prepends `0` to both rows of
`symbolOfSeries g l`. -/
theorem lemma_Lem_two_zeros (g : ClassicalSeries) (l : List ℕ) :
    rawSymbol (paddedParts g l ++ [0, 0]) =
      ⟨0 :: (symbolOfSeries g l).top, 0 :: (symbolOfSeries g l).bot⟩ := by
  rw [show paddedParts g l ++ [0, 0] = (paddedParts g l ++ [0]) ++ [0] by simp,
    rawSymbol_snoc_zero, lemma_Lem_one_zero]

/-- Appending `2 * a` trailing zeros to `paddedParts g l` prepends `a` zeros to both rows of
`symbolOfSeries g l`. -/
theorem lemma_Lem_v_append_zeros (g : ClassicalSeries) (l : List ℕ) (a : ℕ) :
    rawSymbol (paddedParts g l ++ List.replicate (2 * a) 0) =
      ⟨List.replicate a 0 ++ (symbolOfSeries g l).top,
        List.replicate a 0 ++ (symbolOfSeries g l).bot⟩ := by
  induction a with
  | zero =>
    rw [Nat.mul_zero, List.replicate_zero, List.append_nil, List.nil_append, List.nil_append]
    exact (symbolOfSeries_def g l).symm
  | succ a ih =>
    have happ : paddedParts g l ++ List.replicate (2 * (a + 1)) 0 =
        (paddedParts g l ++ List.replicate (2 * a) 0) ++ [0, 0] := by
      rw [Nat.mul_add, Nat.mul_one, List.replicate_add, ← List.append_assoc]
      rfl
    rw [happ, show (paddedParts g l ++ List.replicate (2 * a) 0) ++ [0, 0] =
        ((paddedParts g l ++ List.replicate (2 * a) 0) ++ [0]) ++ [0] by simp,
      rawSymbol_snoc_zero, rawSymbol_snoc_zero, ih]
    ext1 <;> simp [List.replicate_succ]

private lemma mapIdx_append_singleton {α β : Type*} (l : List α) (a : α) (f : ℕ → α → β) :
    (l ++ [a]).mapIdx f = l.mapIdx f ++ [f l.length a] := by
  induction l generalizing f with
  | nil => rfl
  | cons b t ih => simp [List.mapIdx_cons, ih]

/-- Effect of prepending a single part `x` on `rawSymbol xs`: appends one new entry to the top
row when `x + xs.length` is odd, and to the bottom row when `x + xs.length` is even. -/
theorem rawSymbol_cons (x : ℕ) (xs : List ℕ) :
    rawSymbol (x :: xs) =
      if (x + xs.length) % 2 = 1 then
        ⟨(rawSymbol xs).top ++ [(x + xs.length - 1) / 2 - (rawSymbol xs).top.length],
          (rawSymbol xs).bot⟩
      else
        ⟨(rawSymbol xs).top,
          (rawSymbol xs).bot ++ [(x + xs.length) / 2 - (rawSymbol xs).bot.length]⟩ := by
  have hodds : rawOdds (x :: xs) =
      if (x + xs.length) % 2 = 1 then rawOdds xs ++ [x + xs.length] else rawOdds xs := by
    rw [rawOdds_def, shiftedSeq_cons, List.reverse_cons, List.filter_append, rawOdds_def]
    split_ifs with hp
    · simp [hp]
    · simp [show (x + xs.length) % 2 = 0 by omega]
  have hevens : rawEvens (x :: xs) =
      if (x + xs.length) % 2 = 1 then rawEvens xs else rawEvens xs ++ [x + xs.length] := by
    rw [rawEvens_def, shiftedSeq_cons, List.reverse_cons, List.filter_append, rawEvens_def]
    split_ifs with hp
    · simp [hp]
    · simp [show (x + xs.length) % 2 = 0 by omega]
  split_ifs with hp
  · have hod : rawOdds (x :: xs) = rawOdds xs ++ [x + xs.length] := by rw [hodds, ite_eq_left hp]
    have hev : rawEvens (x :: xs) = rawEvens xs := by rw [hevens, ite_eq_left hp]
    rw [rawSymbol_def]
    ext1
    · rw [rawSymbol_top, rawAlpha_def, hod, mapIdx_append_singleton, ← rawAlpha_def,
        rawAlpha_length]
    · simp [rawBeta_def, hev]
  · have hod : rawOdds (x :: xs) = rawOdds xs := by rw [hodds, ite_eq_right hp]
    have hev : rawEvens (x :: xs) = rawEvens xs ++ [x + xs.length] := by
      rw [hevens, ite_eq_right hp]
    rw [rawSymbol_def]
    ext1
    · simp [rawAlpha_def, hod]
    · rw [rawSymbol_bot, rawBeta_def, hev, mapIdx_append_singleton, ← rawBeta_def,
        rawBeta_length]

/-- Prepending a leading copy `λ₀` (`l.headD 0`) to `paddedParts g l` appends one entry to the
right end of either the top row or the bottom row of `symbolOfSeries g l`. -/
theorem lemma_Lem_v_prepend (g : ClassicalSeries) (l : List ℕ) :
    let s := symbolOfSeries g l
    let s' := rawSymbol (l.headD 0 :: paddedParts g l)
    (∃ a : ℕ, s' = ⟨s.top ++ [a], s.bot⟩) ∨ (∃ b : ℕ, s' = ⟨s.top, s.bot ++ [b]⟩) := by
  dsimp only
  rw [symbolOfSeries_def, rawSymbol_cons]
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

end Papers.arxiv_1708_07084
