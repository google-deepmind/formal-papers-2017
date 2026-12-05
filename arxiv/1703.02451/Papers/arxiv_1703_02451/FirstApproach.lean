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

public import Papers.arxiv_1703_02451.Defs
public import Papers.arxiv_1703_02451.PermRank

import Mathlib.Tactic.FinCases

/-!
# First Approach: Column-Independent Permutation Steganography (`arXiv:1703.02451`, Section 6.1)

This module formalizes the First Approach hiding and recovery procedures from Section 6.1
(`main.tex`, lines 186–296), including exact round-trip message
recovery, distortion-free column preservation, vulnerability to adversary row sorting
(Remark 6.1.3, `main.tex:295`), the line-190 parenthesization note, and verification of the
Experiment 1 First Approach values (`main.tex:494-503`).

## Main definitions

- `firstApproachHideBlocks` / `firstApproachHide`: columnwise sorting and Myrvold–Ruskey unranking
  (`main.tex:189-232`).
- `recoverColRank`: exact model of Recovery Steps 2.1–2.4 (`T1`, `T2 = GetIndexOf`, `T3`, `rank`).
- `firstApproachRecoverBlocks` / `firstApproachRecover`: full recovery procedure
  (`main.tex:235-276`).

## Main results

- `firstApproachHideBlocks_col_perm` & `hasDistinctColumns_firstApproachHideBlocks`: hiding only
  permutes entries within each column (distortion-free) and preserves distinctness.
- `firstApproachRecoverBlocks_firstApproachHideBlocks` &
  `firstApproachRecover_firstApproachHide`: exact invertibility for every distinct-column cover
  list with `n ≥ 2` and every secret message `s` of length `≤ m * (⌊log₂(n!)⌋ - 1)`.
- `firstApproach_vulnerable_to_row_sort`: concrete proof of Remark 6.1.3 (`main.tex:295`) that
  sorting the stego-list rows by column 0 destroys the hidden message.
- `firstApproach_line190_bound_counterexample`: clarifies the parenthesization typo in
  `main.tex:190` (`m * ⌊log₂(n!)⌋ - 1` vs. `m * (⌊log₂(n!)⌋ - 1)`).
- `firstApproach_exp1_decimal_values`: verifies the five decimal ranks in Experiment 1
  (`main.tex:499-500`).
-/

public section

namespace Papers.arxiv_1703_02451

/-! ### Hiding Procedure (`main.tex:189-232`) -/

/-- First Approach hiding given an explicit tuple of `m` binary blocks (`main.tex:197-232`):
each column `j` is sorted ascending and then reordered according to
`unrankPerm n (encodeControlBlock (blocks j))`. -/
def firstApproachHideBlocks {n m : ℕ} {α : Type*} [LinearOrder α]
    (L : CoverList n m α) (blocks : Fin m → List Bool) : CoverList n m α :=
  fun i j ↦ sortColumn (fun r : Fin n ↦ L r j) (unrankPerm n (encodeControlBlock (blocks j)) i)

/-- Entrywise evaluation of `firstApproachHideBlocks`. -/
theorem firstApproachHideBlocks_apply {n m : ℕ} {α : Type*} [LinearOrder α]
    (L : CoverList n m α) (blocks : Fin m → List Bool) (i : Fin n) (j : Fin m) :
    firstApproachHideBlocks L blocks i j =
      sortColumn (fun r : Fin n ↦ L r j) (unrankPerm n (encodeControlBlock (blocks j)) i) := by
  rfl

/-- First Approach hiding of a binary secret message `s` (`main.tex:189-232`), splitting `s` into
`m` blocks of width at most `maxBlockBits n = ⌊log₂(n!)⌋ - 1`. -/
def firstApproachHide {n m : ℕ} {α : Type*} [LinearOrder α]
    (L : CoverList n m α) (s : List Bool) : CoverList n m α :=
  firstApproachHideBlocks L (splitMessageBlocks m (maxBlockBits n) s)

/-- Distortion-free property (`main.tex:81-86`): each column `j` of the First Approach stego-list
is obtained by applying a permutation of `Fin n` to column `j` of the original cover list `L`. -/
theorem firstApproachHideBlocks_col_perm {n m : ℕ} {α : Type*} [LinearOrder α]
    (L : CoverList n m α) (blocks : Fin m → List Bool) (j : Fin m) :
    ∃ τ : Equiv.Perm (Fin n),
      (fun i : Fin n ↦ firstApproachHideBlocks L blocks i j) = (fun i : Fin n ↦ L i j) ∘ τ := by
  refine ⟨Tuple.sort (fun r : Fin n ↦ L r j) * unrankPerm n (encodeControlBlock (blocks j)), ?_⟩
  funext i
  rw [firstApproachHideBlocks_apply, sortColumn_apply]
  rfl

/-- First Approach hiding preserves `HasDistinctColumns`. -/
theorem hasDistinctColumns_firstApproachHideBlocks {n m : ℕ} {α : Type*} [LinearOrder α]
    {L : CoverList n m α} (hL : HasDistinctColumns L) (blocks : Fin m → List Bool) :
    HasDistinctColumns (firstApproachHideBlocks L blocks) := by
  rw [hasDistinctColumns_iff]
  intro j
  obtain ⟨τ, hτ⟩ := firstApproachHideBlocks_col_perm L blocks j
  rw [hτ]
  exact (hL.col_injective j).comp τ.injective

/-- Message-level First Approach hiding preserves `HasDistinctColumns`. -/
theorem hasDistinctColumns_firstApproachHide {n m : ℕ} {α : Type*} [LinearOrder α]
    {L : CoverList n m α} (hL : HasDistinctColumns L) (s : List Bool) :
    HasDistinctColumns (firstApproachHide L s) :=
  hasDistinctColumns_firstApproachHideBlocks hL _

/-! ### Recovery Procedure (`main.tex:235-276`) -/

/-- Exact column-ranking routine for Recovery Steps 2.1–2.4 (`main.tex:244-263`):
sorts `col` ascending into `T1`, computes `T2[i] = GetIndexOf(col[i], T1)`, builds the inverse
index array `T3[k] = GetIndexOf(k, T2)`, and applies `rankArrayLoop n n (le_refl n) T2 T3`. -/
def recoverColRank {n : ℕ} {α : Type*} [LinearOrder α] (hn : 0 < n) (col : Fin n → α) : ℕ :=
  let T1 : Fin n → α := sortColumn col
  let T2 : Fin n → Fin n := fun i ↦ getIndexOf (col i) T1 hn
  let T3 : Fin n → Fin n := fun k ↦ getIndexOf k T2 hn
  rankArrayLoop n n (le_refl n) T2 T3

/-- If `col` equals `sorted ∘ σ` for a monotone injective column `sorted` and permutation `σ`, then
`recoverColRank` computes `rankPerm n σ`. -/
theorem recoverColRank_comp_perm {n : ℕ} {α : Type*} [LinearOrder α] (hn : 0 < n)
    {sorted : Fin n → α} (hmono : Monotone sorted) (hinj : Function.Injective sorted)
    (σ : Equiv.Perm (Fin n)) :
    recoverColRank hn (sorted ∘ σ) = rankPerm n σ := by
  have hsort_id : Tuple.sort sorted = 1 := Tuple.sort_eq_refl_iff_monotone.mpr hmono
  have hT1 : sortColumn (sorted ∘ σ) = sorted := by
    rw [sortColumn_comp_perm]
    funext i
    rw [sortColumn_apply, hsort_id]
    rfl
  have hT2 : (fun i : Fin n ↦ getIndexOf ((sorted ∘ σ) i) (sortColumn (sorted ∘ σ)) hn) = ⇑σ := by
    funext i
    rw [hT1]
    exact getIndexOf_apply_of_injective hinj hn (σ i)
  have hT3 :
      (fun k : Fin n ↦
        getIndexOf k (fun i : Fin n ↦ getIndexOf ((sorted ∘ σ) i) (sortColumn (sorted ∘ σ)) hn)
          hn) = ⇑(σ⁻¹) := by
    rw [hT2]
    funext k
    have hk : k = σ (σ⁻¹ k) := by simp
    conv_lhs => rw [hk]
    exact getIndexOf_apply_of_injective σ.injective hn (σ⁻¹ k)
  unfold recoverColRank
  dsimp only
  rw [hT3, hT2, rankArrayLoop_top_eq_rankPerm]

/-- First Approach block recovery (`main.tex:240-273`): extracts the rank of each column via
`recoverColRank` and strips the leading control bit via `decodeControlBlock`. -/
def firstApproachRecoverBlocks {n m : ℕ} {α : Type*} [LinearOrder α] (hn : 0 < n)
    (L : CoverList n m α) : Fin m → List Bool :=
  fun j ↦ decodeControlBlock (recoverColRank hn fun i : Fin n ↦ L i j)

/-- First Approach full message recovery (`main.tex:235-276`): concatenates the `m` recovered
blocks in column order. -/
def firstApproachRecover {n m : ℕ} {α : Type*} [LinearOrder α] (hn : 0 < n)
    (L : CoverList n m α) : List Bool :=
  (List.ofFn (firstApproachRecoverBlocks hn L)).flatten

/-- Block-level correctness of the First Approach (`main.tex:189-276`): for `n ≥ 2`, any cover
list `L` with distinct columns, and any `m` blocks of length at most `maxBlockBits n`, recovery
inverts hiding on every column. -/
theorem firstApproachRecoverBlocks_firstApproachHideBlocks {n m : ℕ} {α : Type*} [LinearOrder α]
    (hn : 2 ≤ n) {L : CoverList n m α} (hL : HasDistinctColumns L)
    (blocks : Fin m → List Bool) (hblocks : ∀ j : Fin m, (blocks j).length ≤ maxBlockBits n) :
    firstApproachRecoverBlocks (by omega) (firstApproachHideBlocks L blocks) = blocks := by
  funext j
  have hcol_eq :
      (fun i : Fin n ↦ firstApproachHideBlocks L blocks i j) =
        sortColumn (fun r : Fin n ↦ L r j) ∘ unrankPerm n (encodeControlBlock (blocks j)) := rfl
  unfold firstApproachRecoverBlocks
  rw [hcol_eq,
    recoverColRank_comp_perm (by omega) (sortColumn_monotone _)
      (sortColumn_injective (hL.col_injective j)) _,
    rankPerm_unrankPerm n _ (encodeControlBlock_lt_factorial hn (hblocks j)),
    decodeControlBlock_encodeControlBlock]

/-- Main correctness theorem for the First Approach (`main.tex:189-276`): for `n ≥ 2`, any
distinct-column cover list `L`, and any secret message `s` of bit length at most
`m * (⌊log₂(n!)⌋ - 1)`, `firstApproachRecover (firstApproachHide L s) = s`. -/
theorem firstApproachRecover_firstApproachHide {n m : ℕ} {α : Type*} [LinearOrder α]
    (hn : 2 ≤ n) {L : CoverList n m α} (hL : HasDistinctColumns L)
    {s : List Bool} (hs : s.length ≤ m * maxBlockBits n) :
    firstApproachRecover (by omega) (firstApproachHide L s) = s := by
  unfold firstApproachRecover firstApproachHide
  rw [firstApproachRecoverBlocks_firstApproachHideBlocks hn hL
      (splitMessageBlocks m (maxBlockBits n) s) (length_splitMessageBlocks_le m (maxBlockBits n) s),
    flatten_splitMessageBlocks hs]

/-! ### Remark 6.1.3 (Row-Sorting Vulnerability) & Line 190 Note -/

/-- Concrete non-degenerate `3 × 2` cover list witnessing Remark 6.1.3 (`main.tex:295`). -/
private def sampleCover3x2 : CoverList 3 2 ℕ :=
  Matrix.of fun i j ↦ 10 * j.val + i.val

private theorem sampleCover3x2_distinct : HasDistinctColumns sampleCover3x2 := by
  rw [hasDistinctColumns_iff]
  intro j i₁ i₂ hEq
  fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;> simp [sampleCover3x2] at hEq ⊢

/-- Remark 6.1.3 (`main.tex:295`): sorting the rows of a First Approach stego-list by its first
column destroys the embedded secret message. Here `s = [true, false]` is embedded in a `3 × 2`
distinct-column cover list (`maxBlockBits 3 = 1`), recovered cleanly before sorting, and
corrupted after sorting rows by column `0`. -/
theorem firstApproach_vulnerable_to_row_sort :
    ∃ (L : CoverList 3 2 ℕ) (s : List Bool),
      HasDistinctColumns L ∧
      s.length ≤ 2 * maxBlockBits 3 ∧
      firstApproachRecover (by omega) (firstApproachHide L s) = s ∧
      firstApproachRecover (by omega)
        (sortRowsByCol (firstApproachHide L s) 0) ≠ s := by
  refine ⟨sampleCover3x2, [true, false], sampleCover3x2_distinct, by decide, ?_, ?_⟩
  · exact firstApproachRecover_firstApproachHide (by omega) sampleCover3x2_distinct (by decide)
  · intro hEq
    set Lst := firstApproachHide sampleCover3x2 [true, false]
    have hLst : HasDistinctColumns Lst :=
      hasDistinctColumns_firstApproachHide sampleCover3x2_distinct [true, false]
    have hsort_col0 :
        (fun i : Fin 3 ↦ sortRowsByCol Lst 0 i 0) =
        sortColumn (fun i : Fin 3 ↦ Lst i 0) ∘ (1 : Equiv.Perm (Fin 3)) := by
      funext i
      rw [sortRowsByCol_self_col]
      rfl
    have hrank0 :
        recoverColRank (by omega) (fun i : Fin 3 ↦ sortRowsByCol Lst 0 i 0) = 5 := by
      rw [hsort_col0,
        recoverColRank_comp_perm (by omega) (sortColumn_monotone _)
          (sortColumn_injective (hLst.col_injective 0)) 1]
      decide
    have hblk0 :
        firstApproachRecoverBlocks (by omega) (sortRowsByCol Lst 0) 0 = [false, true] := by
      unfold firstApproachRecoverBlocks
      rw [hrank0]
      decide
    have hflat :
        firstApproachRecover (by omega) (sortRowsByCol Lst 0) =
        [false, true] ++
          firstApproachRecoverBlocks (by omega) (sortRowsByCol Lst 0) 1 := by
      unfold firstApproachRecover
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_cons,
        List.flatten_nil, List.append_nil, hblk0]
      rfl
    rw [hflat] at hEq
    exact Bool.false_ne_true (List.cons.inj hEq).1

/-- Parenthesization note for `main.tex:190`: the unparenthesized bound `m * ⌊log₂(n!)⌋ - 1`
strictly exceeds the actual block capacity `m * (⌊log₂(n!)⌋ - 1)` for `n = 3, m = 2`, and a
message of length `3` cannot be split into `2` control-bit blocks with both decimal values `< 3!`
when any block has length `≥ 2` with all `1` bits (`encodeControlBlock [true, true] = 7 ≥ 6`). -/
theorem firstApproach_line190_bound_counterexample :
    2 * maxBlockBits 3 < 2 * Nat.log 2 (Nat.factorial 3) - 1 ∧
      Nat.factorial 3 ≤ encodeControlBlock [true, true] := by
  decide

/-! ### Experiment 1 First Approach Verification (`main.tex:459, 498-501`) -/

/-- The 56-bit secret message `s` from Experiment 1 (`main.tex:459`). -/
@[expose]
def exp1SecretBits : List Bool :=
  [false, true, false, false, false, false, true, false,
   false, true, false, false, true, true, true, true,
   false, true, false, false, true, true, true, false,
   false, true, false, false, true, false, true, false,
   false, true, false, false, true, true, true, true,
   false, true, false, true, false, true, false, true,
   false, true, true, true, false, false, true, false]

/-- The 5 blocks used in Experiment 1 First Approach (`main.tex:499`, lengths `11, 11, 11, 11, 12`
before prepending the MSB control bit `1`). -/
@[expose]
def exp1FirstApproachBlocks : Fin 5 → List Bool
  | ⟨0, _⟩ => [false, true, false, false, false, false, true, false, false, true, false]
  | ⟨1, _⟩ => [false, true, true, true, true, false, true, false, false, true, true]
  | ⟨2, _⟩ => [true, false, false, true, false, false, true, false, true, false, false]
  | ⟨3, _⟩ => [true, false, false, true, true, true, true, false, true, false, true]
  | ⟨4, _⟩ => [false, true, false, true, false, true, true, true, false, false, true, false]

/-- Verification of Experiment 1 First Approach (`main.tex:498-500`): `exp1SecretBits` has length
`56`, partitions into `exp1FirstApproachBlocks`, and their control-bit encodings are exactly
`2578, 3027, 3220, 3317, 5490` (all `< 8! = 40320`), matching Table 2 (`tab:1stApproach`) on
column 0 (`Names`: `[Jean Kam, Menwick, Sarah Dong, Farid Al, Sly Dolce, Lyne Wirl, Eddy Eko,
Jack Fack]`, sorted indices `[3, 5, 6, 1, 7, 4, 0, 2]`). -/
theorem firstApproach_exp1_verification :
    exp1SecretBits.length = 56 ∧
    (List.ofFn exp1FirstApproachBlocks).flatten = exp1SecretBits ∧
    encodeControlBlock (exp1FirstApproachBlocks ⟨0, by omega⟩) = 2578 ∧
    encodeControlBlock (exp1FirstApproachBlocks ⟨1, by omega⟩) = 3027 ∧
    encodeControlBlock (exp1FirstApproachBlocks ⟨2, by omega⟩) = 3220 ∧
    encodeControlBlock (exp1FirstApproachBlocks ⟨3, by omega⟩) = 3317 ∧
    encodeControlBlock (exp1FirstApproachBlocks ⟨4, by omega⟩) = 5490 ∧
    (List.ofFn fun i : Fin 8 ↦ (unrankPerm 8 2578 i).val) = [3, 5, 6, 1, 7, 4, 0, 2] := by
  decide

end Papers.arxiv_1703_02451
