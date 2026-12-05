module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rene Ndoundam, Stephane Gael R. Ekodeck, "A
   Novel Approach of Pseudorandomly sorted list-based Steganography", arXiv:1703.02451,
   https://arxiv.org/abs/1703.02451. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Size

/-!
# Core Definitions for List-Based Permutation Steganography (`arXiv:1703.02451`)

This module formalizes Definitions 1–3 (`main.tex`, lines 157–178),
row/column permutation and sorting primitives, the control-bit binary block encoding
(`main.tex`, lines 195–199, 265–273, 312–316, 402–410) built on `Cslib.BitString.binaryValue`,
and the `GetIndexOf` lookup procedure (`main.tex`, lines 278–289).

## Main definitions

- `CoverList` / `StringCoverList`: `n × m` matrix of entries / strings (Definition 1).
- `HasDistinctColumns`: every column of a cover list contains pairwise distinct elements.
- `FunctionallyDetermines`: relational functional dependency `X → Y` (Definition 3).
- `HasNoPairwiseColumnFD`: schema-level absence of pairwise column functional dependencies
  (Definition 2).
- `encodeControlBlock` / `decodeControlBlock`: MSB control-bit `1` binary encoding/decoding.
- `splitMessageBlocks`: partitioning a bitstring into bounded-length blocks.
- `getIndexOf` / `getIndexOfSteps`: linear search matching `GetIndexOf` and its comparison count.

## Main results

- `functionallyDetermines_refl`, `functionallyDetermines_aug`, `functionallyDetermines_trans`:
  Armstrong's axioms for functional dependencies.
- `hasDistinctColumns_functionallyDetermines`: on a single snapshot table with distinct columns,
  every column trivially functionally determines every other column.
- `sortRowsByCol_permuteRows_eq`: sorting rows by an injective column cancels any row permutation.
- `decodeControlBlock_encodeControlBlock`, `encodeControlBlock_lt_factorial`: exact invertibility
  and factorial range bound for control-bit block encoding.
- `getIndexOf_apply_of_injective`, `getIndexOfSteps_le`: exact index recovery and worst-case
  comparison bound (`≤ n - 1`).
-/

public section

namespace Papers.arxiv_1703_02451

/-! ### Section 5: Cover Lists and Functional Dependencies (`main.tex:154-183`) -/

/-- Definition 1 (`main.tex:157-160`): a cover list `L` is an `n × m` matrix of entries
`L i j` (`0 ≤ i < n`, `0 ≤ j < m`). -/
abbrev CoverList (n m : ℕ) (α : Type*) := Matrix (Fin n) (Fin m) α

/-- Concrete specialization of Definition 1 to a matrix of character strings (`List Char`),
matching `main.tex:32, 159` ("sequences of characters" / "a string of characters"). -/
abbrev StringCoverList (n m : ℕ) := CoverList n m (List Char)

/-- Every column of a cover list `L` consists of `n` pairwise distinct entries
(`main.tex:32, 491`). -/
def HasDistinctColumns {n m : ℕ} {α : Type*} (L : CoverList n m α) : Prop :=
  ∀ j : Fin m, Function.Injective fun i : Fin n ↦ L i j

/-- Characterization of `HasDistinctColumns`. -/
theorem hasDistinctColumns_iff {n m : ℕ} {α : Type*} (L : CoverList n m α) :
    HasDistinctColumns L ↔ ∀ j : Fin m, Function.Injective fun i : Fin n ↦ L i j :=
  Iff.rfl

/-- Extract injectivity of column `j` from `HasDistinctColumns`. -/
theorem HasDistinctColumns.col_injective {n m : ℕ} {α : Type*} {L : CoverList n m α}
    (hL : HasDistinctColumns L) (j : Fin m) :
    Function.Injective fun i : Fin n ↦ L i j :=
  hL j

/-- Definition 3 (`main.tex:175-178`, Atzeni & De Antonellis 1993): in a relation `R`, attribute
set `X` functionally determines attribute set `Y` (`X → Y`) iff any two tuples in `R` agreeing
on all attributes in `X` also agree on all attributes in `Y`. -/
def FunctionallyDetermines {ι α : Type*} (R : Set (ι → α)) (X Y : Set ι) : Prop :=
  ∀ t₁ ∈ R, ∀ t₂ ∈ R, (∀ a ∈ X, t₁ a = t₂ a) → ∀ b ∈ Y, t₁ b = t₂ b

/-- Characterization of `FunctionallyDetermines`. -/
theorem functionallyDetermines_iff {ι α : Type*} (R : Set (ι → α)) (X Y : Set ι) :
    FunctionallyDetermines R X Y ↔
      ∀ t₁ ∈ R, ∀ t₂ ∈ R, (∀ a ∈ X, t₁ a = t₂ a) → ∀ b ∈ Y, t₁ b = t₂ b :=
  Iff.rfl

/-- Armstrong's reflexivity axiom: if `Y ⊆ X`, then `X → Y` holds in any relation `R`. -/
theorem functionallyDetermines_refl {ι α : Type*} (R : Set (ι → α)) {X Y : Set ι}
    (hYX : Y ⊆ X) : FunctionallyDetermines R X Y :=
  fun _ _ _ _ hEq b hb ↦ hEq b (hYX hb)

/-- Armstrong's augmentation axiom: `X → Y` implies `X ∪ Z → Y ∪ Z`. -/
theorem functionallyDetermines_aug {ι α : Type*} {R : Set (ι → α)} {X Y : Set ι}
    (hXY : FunctionallyDetermines R X Y) (Z : Set ι) :
    FunctionallyDetermines R (X ∪ Z) (Y ∪ Z) := by
  intro t₁ ht₁ t₂ ht₂ hEq b hb
  rcases hb with hbY | hbZ
  · exact hXY t₁ ht₁ t₂ ht₂ (fun a ha ↦ hEq a (Or.inl ha)) b hbY
  · exact hEq b (Or.inr hbZ)

/-- Armstrong's transitivity axiom: `X → Y` and `Y → Z` imply `X → Z`. -/
theorem functionallyDetermines_trans {ι α : Type*} {R : Set (ι → α)} {X Y Z : Set ι}
    (hXY : FunctionallyDetermines R X Y) (hYZ : FunctionallyDetermines R Y Z) :
    FunctionallyDetermines R X Z :=
  fun t₁ ht₁ t₂ ht₂ hEq ↦ hYZ t₁ ht₁ t₂ ht₂ (hXY t₁ ht₁ t₂ ht₂ hEq)

/-- The set of row tuples appearing in a cover list `L`. -/
def listRowRelation {n m : ℕ} {α : Type*} (L : CoverList n m α) : Set (Fin m → α) :=
  Set.range fun i : Fin n ↦ fun j : Fin m ↦ L i j

/-- Membership characterization for `listRowRelation`. -/
theorem mem_listRowRelation_iff {n m : ℕ} {α : Type*} (L : CoverList n m α) (t : Fin m → α) :
    t ∈ listRowRelation L ↔ ∃ i : Fin n, (fun j : Fin m ↦ L i j) = t :=
  Iff.rfl

/-- Definition 2 (`main.tex:164-167, 173-182`): a relational schema `R` has no pairwise
functional dependency between distinct columns. -/
def HasNoPairwiseColumnFD {m : ℕ} {α : Type*} (R : Set (Fin m → α)) : Prop :=
  ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → ¬ FunctionallyDetermines R {j₁} {j₂}

/-- Characterization of `HasNoPairwiseColumnFD`. -/
theorem hasNoPairwiseColumnFD_iff {m : ℕ} {α : Type*} (R : Set (Fin m → α)) :
    HasNoPairwiseColumnFD R ↔
      ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → ¬ FunctionallyDetermines R {j₁} {j₂} :=
  Iff.rfl

/-- On any single snapshot cover list `L` with distinct column entries, every column `{j₁}`
extensionally determines every column `{j₂}` in `listRowRelation L`. Consequently, the absence
of functional dependencies in Definition 2 (`main.tex:164-182`) is a schema-level property of
the ambient set of valid tuples rather than of a single key-unique table snapshot. -/
theorem hasDistinctColumns_functionallyDetermines {n m : ℕ} {α : Type*} {L : CoverList n m α}
    (hL : HasDistinctColumns L) (j₁ j₂ : Fin m) :
    FunctionallyDetermines (listRowRelation L) {j₁} {j₂} := by
  intro t₁ ht₁ t₂ ht₂ hEq b _
  rcases ht₁ with ⟨i₁, rfl⟩
  rcases ht₂ with ⟨i₂, rfl⟩
  have hcol : L i₁ j₁ = L i₂ j₁ := hEq j₁ (Set.mem_singleton j₁)
  have hi : i₁ = i₂ := hL.col_injective j₁ hcol
  subst hi
  rfl

/-- A Cartesian product schema whose column domains each contain at least two distinct values
has no pairwise functional dependency between distinct columns. -/
theorem hasNoPairwiseColumnFD_pi {m : ℕ} {α : Type*} (dom : Fin m → Set α)
    (hdom : ∀ j : Fin m, ∃ a b : α, a ≠ b ∧ a ∈ dom j ∧ b ∈ dom j) :
    HasNoPairwiseColumnFD (Set.pi Set.univ dom) := by
  classical
  intro j₁ j₂ hne hFD
  obtain ⟨a₂, b₂, hab₂, ha₂, hb₂⟩ := hdom j₂
  have hex : ∀ j : Fin m, ∃ x : α, x ∈ dom j := fun j ↦
    let ⟨a, _, _, ha, _⟩ := hdom j
    ⟨a, ha⟩
  choose f hf using hex
  let t₁ : Fin m → α := Function.update f j₂ a₂
  let t₂ : Fin m → α := Function.update f j₂ b₂
  have ht₁ : t₁ ∈ Set.pi Set.univ dom := by
    intro j _
    by_cases hj : j = j₂
    · subst hj; simpa [t₁] using ha₂
    · simpa [t₁, hj] using hf j
  have ht₂ : t₂ ∈ Set.pi Set.univ dom := by
    intro j _
    by_cases hj : j = j₂
    · subst hj; simpa [t₂] using hb₂
    · simpa [t₂, hj] using hf j
  have hAgree : ∀ a ∈ ({j₁} : Set (Fin m)), t₁ a = t₂ a := by
    intro a ha
    rw [Set.mem_singleton_iff.mp ha]
    simp [t₁, t₂, hne]
  have hEq₂ := hFD t₁ ht₁ t₂ ht₂ hAgree j₂ (Set.mem_singleton j₂)
  exact hab₂ (by simpa [t₁, t₂] using hEq₂)

/-! ### Row Permutations and Column Sorting Primitives -/

/-- Permute the rows of a cover list `L` by `ρ : Equiv.Perm (Fin n)`. -/
def permuteRows {n m : ℕ} {α : Type*} (ρ : Equiv.Perm (Fin n)) (L : CoverList n m α) :
    CoverList n m α :=
  L.submatrix ρ id

/-- Entrywise evaluation of `permuteRows`. -/
@[simp]
theorem permuteRows_apply {n m : ℕ} {α : Type*} (ρ : Equiv.Perm (Fin n)) (L : CoverList n m α)
    (i : Fin n) (j : Fin m) :
    permuteRows ρ L i j = L (ρ i) j := by
  rfl

/-- Permuting rows by the identity permutation leaves `L` unchanged. -/
@[simp]
theorem permuteRows_one {n m : ℕ} {α : Type*} (L : CoverList n m α) :
    permuteRows 1 L = L := by
  ext i j
  rfl

/-- Composing two row permutations multiplies them in reverse order. -/
theorem permuteRows_permuteRows {n m : ℕ} {α : Type*} (ρ₁ ρ₂ : Equiv.Perm (Fin n))
    (L : CoverList n m α) :
    permuteRows ρ₁ (permuteRows ρ₂ L) = permuteRows (ρ₂ * ρ₁) L := by
  ext i j
  rfl

/-- Row permutations preserve column injectivity. -/
theorem hasDistinctColumns_permuteRows_iff {n m : ℕ} {α : Type*} (ρ : Equiv.Perm (Fin n))
    (L : CoverList n m α) :
    HasDistinctColumns (permuteRows ρ L) ↔ HasDistinctColumns L := by
  constructor
  · intro hL j i₁ i₂ hEq
    have h := hL.col_injective j (a₁ := ρ⁻¹ i₁) (a₂ := ρ⁻¹ i₂) (by simpa using hEq)
    exact ρ.symm.injective h
  · intro hL j i₁ i₂ hEq
    exact ρ.injective (hL.col_injective j hEq)

/-- Sort a single column `col : Fin n → α` in ascending order using `Tuple.sort`. -/
def sortColumn {n : ℕ} {α : Type*} [LinearOrder α] (col : Fin n → α) : Fin n → α :=
  col ∘ Tuple.sort col

/-- Value of `sortColumn` at index `i`. -/
theorem sortColumn_apply {n : ℕ} {α : Type*} [LinearOrder α] (col : Fin n → α) (i : Fin n) :
    sortColumn col i = col (Tuple.sort col i) := by
  rfl

/-- `sortColumn col` is monotone (sorted in ascending order). -/
theorem sortColumn_monotone {n : ℕ} {α : Type*} [LinearOrder α] (col : Fin n → α) :
    Monotone (sortColumn col) :=
  Tuple.monotone_sort col

/-- `sortColumn` preserves injectivity. -/
theorem sortColumn_injective {n : ℕ} {α : Type*} [LinearOrder α] {col : Fin n → α}
    (hcol : Function.Injective col) :
    Function.Injective (sortColumn col) :=
  hcol.comp (Tuple.sort col).injective

/-- `sortColumn` of an injective column is strictly increasing. -/
theorem sortColumn_strictMono {n : ℕ} {α : Type*} [LinearOrder α] {col : Fin n → α}
    (hcol : Function.Injective col) :
    StrictMono (sortColumn col) :=
  (sortColumn_monotone col).strictMono_of_injective (sortColumn_injective hcol)

/-- Permuting a column before sorting yields the same sorted column. -/
theorem sortColumn_comp_perm {n : ℕ} {α : Type*} [LinearOrder α] (col : Fin n → α)
    (σ : Equiv.Perm (Fin n)) :
    sortColumn (col ∘ σ) = sortColumn col :=
  Tuple.comp_perm_comp_sort_eq_comp_sort

/-- Sorting an injective permuted column recovers `σ⁻¹ * Tuple.sort col`. -/
theorem tuple_sort_comp_perm_of_injective {n : ℕ} {α : Type*} [LinearOrder α]
    {col : Fin n → α} (hcol : Function.Injective col) (σ : Equiv.Perm (Fin n)) :
    Tuple.sort (col ∘ σ) = σ⁻¹ * Tuple.sort col := by
  symm
  rw [Tuple.eq_sort_iff]
  refine ⟨?_, ?_⟩
  · have hcomp :
        (col ∘ σ) ∘ (σ⁻¹ * Tuple.sort col : Equiv.Perm (Fin n)) = col ∘ Tuple.sort col := by
      ext i
      simp
    rw [hcomp]
    exact Tuple.monotone_sort col
  · intro i j _ hEq
    exact le_of_eq ((hcol.comp σ.injective) hEq)

/-- For an already-sorted injective column `col`, sorting `col ∘ σ` returns `σ⁻¹`. -/
theorem tuple_sort_comp_perm_of_monotone_injective {n : ℕ} {α : Type*} [LinearOrder α]
    {col : Fin n → α} (hmono : Monotone col) (hcol : Function.Injective col)
    (σ : Equiv.Perm (Fin n)) :
    Tuple.sort (col ∘ σ) = σ⁻¹ := by
  rw [tuple_sort_comp_perm_of_injective hcol σ]
  have h1 : Tuple.sort col = 1 := Tuple.sort_eq_refl_iff_monotone.mpr hmono
  simp [h1]

/-- Sort the rows of a cover list `L` in ascending order of column `j`. -/
def sortRowsByCol {n m : ℕ} {α : Type*} [LinearOrder α] (L : CoverList n m α) (j : Fin m) :
    CoverList n m α :=
  permuteRows (Tuple.sort fun i : Fin n ↦ L i j) L

/-- `sortRowsByCol` acts as a row permutation by `Tuple.sort` of column `j`. -/
theorem sortRowsByCol_eq_permuteRows {n m : ℕ} {α : Type*} [LinearOrder α]
    (L : CoverList n m α) (j : Fin m) :
    sortRowsByCol L j = permuteRows (Tuple.sort fun i : Fin n ↦ L i j) L := by
  rfl

/-- Entrywise evaluation of `sortRowsByCol`. -/
theorem sortRowsByCol_apply {n m : ℕ} {α : Type*} [LinearOrder α] (L : CoverList n m α)
    (j : Fin m) (i : Fin n) (k : Fin m) :
    sortRowsByCol L j i k = L (Tuple.sort (fun r : Fin n ↦ L r j) i) k := by
  rfl

/-- Sorting rows by column `j` makes column `j` equal to `sortColumn (fun i ↦ L i j)`. -/
theorem sortRowsByCol_self_col {n m : ℕ} {α : Type*} [LinearOrder α] (L : CoverList n m α)
    (j : Fin m) (i : Fin n) :
    sortRowsByCol L j i j = sortColumn (fun r : Fin n ↦ L r j) i := by
  rfl

/-- Sorting rows by column `j` preserves `HasDistinctColumns`. -/
theorem hasDistinctColumns_sortRowsByCol {n m : ℕ} {α : Type*} [LinearOrder α]
    {L : CoverList n m α} (hL : HasDistinctColumns L) (j : Fin m) :
    HasDistinctColumns (sortRowsByCol L j) :=
  (hasDistinctColumns_permuteRows_iff _ L).mpr hL

/-- Sorting rows by an injective column `j` completely cancels any prior row permutation `ρ`. -/
theorem sortRowsByCol_permuteRows_eq {n m : ℕ} {α : Type*} [LinearOrder α]
    {L : CoverList n m α} (j : Fin m) (hj : Function.Injective fun i : Fin n ↦ L i j)
    (ρ : Equiv.Perm (Fin n)) :
    sortRowsByCol (permuteRows ρ L) j = sortRowsByCol L j := by
  have hcol : (fun i : Fin n ↦ permuteRows ρ L i j) = (fun i : Fin n ↦ L i j) ∘ ρ := rfl
  change permuteRows (Tuple.sort fun i : Fin n ↦ permuteRows ρ L i j) (permuteRows ρ L) =
    permuteRows (Tuple.sort fun i : Fin n ↦ L i j) L
  rw [hcol, tuple_sort_comp_perm_of_injective hj ρ, permuteRows_permuteRows,
    ← mul_assoc, mul_inv_cancel, one_mul]

/-! ### Control-Bit Binary Block Encoding (`main.tex:195-199, 265-273, 312-316`) -/

/-- Maximum number of secret bits per column block: `⌊log₂(n!)⌋ - 1` (`main.tex:195, 298`). -/
@[expose]
def maxBlockBits (n : ℕ) : ℕ :=
  Nat.log 2 (Nat.factorial n) - 1

/-- Prepend the MSB control bit `1` (`true`) to a binary block `b` and evaluate its natural-number
value via `Cslib.BitString.binaryValue` (`main.tex:197, 314`). -/
@[expose]
def encodeControlBlock (b : List Bool) : ℕ :=
  Cslib.BitString.binaryValue (true :: b)

/-- Convert a positive natural number `v` to its canonical MSB-first binary sequence and remove
the leading control bit `1` (`main.tex:265-273, 402-410`). -/
@[expose]
def decodeControlBlock (v : ℕ) : List Bool :=
  v.bits.reverse.tail

private theorem binaryValue_cons (bit : Bool) (b : List Bool) :
    Cslib.BitString.binaryValue (bit :: b) =
      bit.toNat * 2 ^ b.length + Cslib.BitString.binaryValue b := by
  induction b using List.reverseRecOn with
  | nil =>
    simp [Cslib.BitString.binaryValue]
  | append_singleton w d ih =>
    have hcons : bit :: (w ++ [d]) = (bit :: w) ++ [d] := rfl
    rw [hcons, Cslib.BitString.binaryValue_snoc, Cslib.BitString.binaryValue_snoc, ih,
      List.length_append, List.length_singleton, Nat.pow_succ]
    cases bit <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

/-- Explicit formula for `encodeControlBlock`: `2 ^ b.length + binaryValue b`. -/
theorem encodeControlBlock_eq (b : List Bool) :
    encodeControlBlock b = 2 ^ b.length + Cslib.BitString.binaryValue b := by
  simpa [encodeControlBlock] using binaryValue_cons true b

/-- Every control-bit-encoded block is at least `2 ^ b.length`. -/
theorem two_pow_le_encodeControlBlock (b : List Bool) :
    2 ^ b.length ≤ encodeControlBlock b := by
  rw [encodeControlBlock_eq]
  exact Nat.le_add_right _ _

/-- Every control-bit-encoded block is strictly positive. -/
theorem encodeControlBlock_pos (b : List Bool) :
    0 < encodeControlBlock b :=
  lt_of_lt_of_le (Nat.two_pow_pos b.length) (two_pow_le_encodeControlBlock b)

/-- A control-bit-encoded block of payload length `k` is strictly less than `2 ^ (k + 1)`. -/
theorem encodeControlBlock_lt_two_pow (b : List Bool) :
    encodeControlBlock b < 2 ^ (b.length + 1) := by
  have h := Cslib.BitString.binaryValue_lt_two_pow (true :: b)
  simpa [encodeControlBlock] using h

/-- For `n ≥ 2` and any block `b` of length at most `maxBlockBits n = ⌊log₂(n!)⌋ - 1`, its
control-bit encoding lies strictly below `n!`. -/
theorem encodeControlBlock_lt_factorial {n : ℕ} {b : List Bool}
    (hn : 2 ≤ n) (hb : b.length ≤ maxBlockBits n) :
    encodeControlBlock b < Nat.factorial n := by
  have hfac : 2 ≤ Nat.factorial n := by
    calc
      2 = Nat.factorial 2 := rfl
      _ ≤ Nat.factorial n := Nat.factorial_le hn
  have hlog : 1 ≤ Nat.log 2 (Nat.factorial n) := by
    rw [Nat.le_log_iff_pow_le (by omega) (by omega)]
    simpa using hfac
  have hlen : b.length + 1 ≤ Nat.log 2 (Nat.factorial n) := by
    have : b.length ≤ Nat.log 2 (Nat.factorial n) - 1 := hb
    omega
  calc
    encodeControlBlock b < 2 ^ (b.length + 1) := encodeControlBlock_lt_two_pow b
    _ ≤ 2 ^ Nat.log 2 (Nat.factorial n) := Nat.pow_le_pow_right (by omega) hlen
    _ ≤ Nat.factorial n := Nat.pow_log_le_self 2 (Nat.factorial_ne_zero n)

/-- Canonical binary decoding followed by removing the leading control bit is a left inverse to
`encodeControlBlock`, preserving any leading `false` bits in `b`. -/
@[simp]
theorem decodeControlBlock_encodeControlBlock (b : List Bool) :
    decodeControlBlock (encodeControlBlock b) = b := by
  set v := encodeControlBlock b
  have hlo : 2 ^ b.length ≤ v := two_pow_le_encodeControlBlock b
  have hhi : v < 2 ^ (b.length + 1) := encodeControlBlock_lt_two_pow b
  have hlen_le : v.bits.length ≤ b.length + 1 := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hhi
  have hlen_ge : b.length + 1 ≤ v.bits.length := by
    by_contra hlt
    have hlt' : v.bits.length ≤ b.length := by omega
    have hvlt : v < 2 ^ b.length := by
      have hsz : v.size ≤ b.length := by
        rw [Nat.size_eq_bits_len] at *
        exact hlt'
      exact Nat.size_le.mp hsz
    omega
  have hlen : v.bits.reverse.length = (true :: b).length := by
    simp
    omega
  have hval : Cslib.BitString.binaryValue v.bits.reverse =
      Cslib.BitString.binaryValue (true :: b) := by
    rw [Cslib.BitString.binaryValue_reverse_bits]
    rfl
  have hrev : v.bits.reverse = true :: b :=
    Cslib.BitString.binaryValue_injective_of_length_eq hlen hval
  simp [decodeControlBlock, v, hrev]

/-- Partition a binary message `s` into `k` consecutive blocks of width at most `w`. -/
@[expose]
def splitMessageBlocks (k w : ℕ) (s : List Bool) : Fin k → List Bool :=
  fun j ↦ (s.drop (j.val * w)).take w

/-- Each block produced by `splitMessageBlocks` has length at most `w`. -/
theorem length_splitMessageBlocks_le (k w : ℕ) (s : List Bool) (j : Fin k) :
    (splitMessageBlocks k w s j).length ≤ w := by
  simp [splitMessageBlocks]

private theorem flatten_ofFn_drop_take (w : ℕ) :
    ∀ (k : ℕ) (s : List Bool),
      (List.ofFn fun j : Fin k ↦ (s.drop (j.val * w)).take w).flatten = s.take (k * w)
  | 0, s => by simp
  | k + 1, s => by
    rw [List.ofFn_succ, List.flatten_cons]
    have hshift :
        (fun j : Fin k ↦ (s.drop (j.succ.val * w)).take w) =
          (fun j : Fin k ↦ ((s.drop w).drop (j.val * w)).take w) := by
      funext j
      simp only [Fin.val_succ, Nat.add_mul, Nat.one_mul, List.drop_drop, Nat.add_comm]
    rw [hshift, flatten_ofFn_drop_take w k (s.drop w)]
    simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero]
    rw [← List.take_add, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Concatenating the `k` blocks of `splitMessageBlocks k w s` recovers `s` exactly whenever
`s.length ≤ k * w`. -/
theorem flatten_splitMessageBlocks {k w : ℕ} {s : List Bool} (hs : s.length ≤ k * w) :
    (List.ofFn (splitMessageBlocks k w s)).flatten = s := by
  unfold splitMessageBlocks
  rw [flatten_ofFn_drop_take w k s, List.take_of_length_le hs]

/-! ### `GetIndexOf` Linear Search (`main.tex:278-289`) -/

/-- Exact loop model of `GetIndexOf(a, T)` (`main.tex:278-287`): scans `i = 0, 1, ..., n - 2`
while `a ≠ T[i]`, returning `i` upon match or `n - 1` at loop termination. -/
@[expose]
def getIndexOfLoop {n : ℕ} {α : Type*} [DecidableEq α]
    (a : α) (T : Fin n → α) (hn : 0 < n) (i : ℕ) : Fin n :=
  if hi : i < n - 1 then
    if a = T ⟨i, by omega⟩ then ⟨i, by omega⟩
    else getIndexOfLoop a T hn (i + 1)
  else
    ⟨n - 1, by omega⟩
termination_by n - 1 - i

/-- `GetIndexOf(a, T)` starting from `i = 0` (`main.tex:278-287`). -/
@[expose]
def getIndexOf {n : ℕ} {α : Type*} [DecidableEq α]
    (a : α) (T : Fin n → α) (hn : 0 < n) : Fin n :=
  getIndexOfLoop a T hn 0

/-- Comparison count performed by `getIndexOfLoop` starting from index `i`. -/
@[expose]
def getIndexOfStepsLoop {n : ℕ} {α : Type*} [DecidableEq α]
    (a : α) (T : Fin n → α) (hn : 0 < n) (i : ℕ) : ℕ :=
  if hi : i < n - 1 then
    if a = T ⟨i, by omega⟩ then 1
    else 1 + getIndexOfStepsLoop a T hn (i + 1)
  else
    0
termination_by n - 1 - i

/-- Total number of element comparisons executed by `GetIndexOf(a, T)`. -/
@[expose]
def getIndexOfSteps {n : ℕ} {α : Type*} [DecidableEq α]
    (a : α) (T : Fin n → α) (hn : 0 < n) : ℕ :=
  getIndexOfStepsLoop a T hn 0

private theorem getIndexOfLoop_apply_of_injective {n : ℕ} {α : Type*} [DecidableEq α]
    {T : Fin n → α} (hT : Function.Injective T) (hn : 0 < n) (k : Fin n) :
    ∀ i : ℕ, i ≤ k.val → getIndexOfLoop (T k) T hn i = k := by
  intro i hik
  induction hrem : n - 1 - i generalizing i with
  | zero =>
    unfold getIndexOfLoop
    rw [dite_eq_right (by omega)]
    exact Fin.ext (by dsimp; omega)
  | succ d ih =>
    unfold getIndexOfLoop
    rw [dite_eq_left (by omega)]
    by_cases hEq : T k = T ⟨i, by omega⟩
    · rw [ite_eq_left hEq]
      exact (hT hEq).symm
    · rw [ite_eq_right hEq]
      have hne : k.val ≠ i := by
        intro hki
        apply hEq
        congr 1
        exact Fin.ext hki
      exact ih (i + 1) (by omega) (by omega)

/-- Correctness of `GetIndexOf`: if `T : Fin n → α` has pairwise distinct elements, then
`getIndexOf (T k) T` returns `k`. -/
theorem getIndexOf_apply_of_injective {n : ℕ} {α : Type*} [DecidableEq α]
    {T : Fin n → α} (hT : Function.Injective T) (hn : 0 < n) (k : Fin n) :
    getIndexOf (T k) T hn = k :=
  getIndexOfLoop_apply_of_injective hT hn k 0 (Nat.zero_le _)

private theorem getIndexOfStepsLoop_le {n : ℕ} {α : Type*} [DecidableEq α]
    (a : α) (T : Fin n → α) (hn : 0 < n) :
    ∀ i : ℕ, getIndexOfStepsLoop a T hn i ≤ n - 1 - i := by
  intro i
  induction hrem : n - 1 - i generalizing i with
  | zero =>
    unfold getIndexOfStepsLoop
    rw [dite_eq_right (by omega)]
  | succ d ih =>
    unfold getIndexOfStepsLoop
    rw [dite_eq_left (by omega)]
    split_ifs
    · omega
    · have hrec := ih (i + 1) (by omega)
      omega

/-- Worst-case comparison bound for `GetIndexOf` (`main.tex:289`): each call performs at most
`n - 1` (hence `< n`) element comparisons. -/
theorem getIndexOfSteps_le {n : ℕ} {α : Type*} [DecidableEq α]
    (a : α) (T : Fin n → α) (hn : 0 < n) :
    getIndexOfSteps a T hn ≤ n - 1 := by
  simpa [getIndexOfSteps] using getIndexOfStepsLoop_le a T hn 0

/-- Across `m` columns of `n` elements each, calling `GetIndexOf` once per entry takes at most
`m * n ^ 2` element comparisons (`main.tex:289`). -/
theorem total_getIndexOfSteps_le {n m : ℕ} {α : Type*} [DecidableEq α]
    (L : CoverList n m α) (T : Fin m → Fin n → α) (hn : 0 < n) :
    (∑ j : Fin m, ∑ i : Fin n, getIndexOfSteps (L i j) (T j) hn) ≤ m * n ^ 2 := by
  calc
    (∑ j : Fin m, ∑ i : Fin n, getIndexOfSteps (L i j) (T j) hn)
        ≤ ∑ _j : Fin m, ∑ _i : Fin n, n := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
          exact le_trans (getIndexOfSteps_le _ _ hn) (Nat.sub_le n 1)
    _ = m * n ^ 2 := by
          simp [sq]

end Papers.arxiv_1703_02451
