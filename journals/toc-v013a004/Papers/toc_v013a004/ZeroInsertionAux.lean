module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cody D. Murray and R. Ryan Williams, "On the
   (Non) NP-Hardness of Computing Circuit Complexity", toc-v013a004, DOI:
   https://doi.org/10.4086/toc.2017.v013a004. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v013a004.Defs
public import Papers.toc_v013a004.EncodingTools
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Insertion Padding for `PARITY` (Proposition 3.1)

This module proves the combinatorics and `O(log^2 n)`-time random-access Turing machine
construction for **Proposition 3.1** of Murray and Williams (2017):

1. Given a binary string `x` of length `n` and a finite set (or sorted list) `S` of prescribed
   zero positions within `{0, …, totLen - 1}` with `n + |S| ≤ totLen`, the string
   `insertZeros x S totLen` has `0` at every position in `S`, places the bits of `x` in order
   at the remaining positions (padded with trailing `0`s), and preserves membership in `PARITY`.
2. **Proposition 3.1**: given random access to `(x, S)` (where `S` is a sorted list of `p`
   `w`-bit indices and `x` has length `n`, with `n + p < 2 ^ w` and `w < 2 ^ b`), the fixed
   8-tape `RATM` `zeroInsertMachine` computes the `j`-th bit of `insertZeros x S (n + p)` in
   `O(w ^ 2)` steps via binary search over `S` with an amortized `O(w)`-step binary counter on
   the address register.

## Main definitions

* `Papers.«toc-v013a004».insertZerosAt`, `Papers.«toc-v013a004».insertZeros`,
  `Papers.«toc-v013a004».insertZerosFinset`: zero-insertion into a bitstring.
* `Papers.«toc-v013a004».packedZeroInsertOracle`, `Papers.«toc-v013a004».zeroInsertAux`:
  random-access oracle layout and auxiliary query encoding for `(x, S, j)`.
* `Papers.«toc-v013a004».zeroInsertMachine`: fixed 8-tape `RATM` implementing Proposition 3.1.
* `Papers.«toc-v013a004».list_eq_take_append_singleton`: prefix-take decomposition lemma.

## Main results

* `Papers.«toc-v013a004».insertZerosFinset_zero_of_mem`: inserted positions are `false`.
* `Papers.«toc-v013a004».insertZerosFinset_mem_PARITY_iff`,
  `Papers.«toc-v013a004».insertZeros_mem_PARITY_iff`: zero-insertion preserves `PARITY`.
* `Papers.«toc-v013a004».proposition_3_1_zero_insertion`: **Proposition 3.1** (`O(log^2 n)`-time
  `RATM` computing the `j`-th bit of `insertZeros x S (n + p)`).
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

/-! ### Part 1: Zero-insertion combinatorics and `PARITY` invariance -/

/-- The `j`-th bit of `x` with zeroes inserted at the positions in `S` (0-indexed). -/
@[expose] def insertZerosAt (x : List Bool) (S : List ℕ) (j : ℕ) : Bool :=
  if j ∈ S then false else x.getD (j - S.countP (· < j)) false

/-- The length-`totLen` string obtained by inserting zeroes at positions `S` into `x` (and
padding any remaining positions after `x.length + |S|` with `false`). -/
@[expose] def insertZeros (x : List Bool) (S : List ℕ) (totLen : ℕ) : List Bool :=
  List.ofFn fun j : Fin totLen => insertZerosAt x S j.val

/-- Finset version of `insertZeros`: zeroes at every `j ∈ S`, bits of `x` at `j ∉ S`. -/
@[expose] def insertZerosFinset (x : List Bool) (S : Finset ℕ) (totLen : ℕ) : List Bool :=
  List.ofFn fun j : Fin totLen =>
    if j.val ∈ S then false else x.getD (j.val - (S.filter (· < j.val)).card) false

@[simp] theorem length_insertZeros (x : List Bool) (S : List ℕ) (totLen : ℕ) :
    (insertZeros x S totLen).length = totLen := by
  simp [insertZeros]

@[simp] theorem length_insertZerosFinset (x : List Bool) (S : Finset ℕ) (totLen : ℕ) :
    (insertZerosFinset x S totLen).length = totLen := by
  simp [insertZerosFinset]

/-- Number of non-`S` indices strictly below `j`. -/
@[expose] def nonZeroRank (S : Finset ℕ) (j : ℕ) : ℕ :=
  ((Finset.range j) \ S).card

theorem nonZeroRank_eq_sub (S : Finset ℕ) (j : ℕ) :
    nonZeroRank S j = j - (S.filter (· < j)).card := by
  have hinter : Finset.range j ∩ S = S.filter (· < j) := by
    ext a; simp [and_comm]
  have hsum := Finset.card_sdiff_add_card_inter (Finset.range j) S
  rw [Finset.card_range, hinter] at hsum
  unfold nonZeroRank
  omega

theorem insertZeros_eq_insertZerosFinset (x : List Bool) {S : List ℕ} (hnd : S.Nodup)
    (totLen : ℕ) :
    insertZeros x S totLen = insertZerosFinset x S.toFinset totLen := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    have hlt : j < totLen := by simpa using hj1
    simp only [insertZeros, insertZerosFinset, insertZerosAt, List.getElem_ofFn, List.mem_toFinset]
    by_cases hmem : j ∈ S
    · simp [hmem]
    · simp only [hmem, ↓reduceIte]
      have hcnt : S.countP (· < j) = (S.toFinset.filter (· < j)).card := by
        rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
        congr 1
        ext a; simp
      rw [hcnt]

theorem insertZerosFinset_zero_of_mem (x : List Bool) {S : Finset ℕ} {totLen j : ℕ}
    (hj : j ∈ S) (hlt : j < totLen) :
    (insertZerosFinset x S totLen)[j]'(by simp [hlt]) = false := by
  simp [insertZerosFinset, hj]

theorem getElem?_insertZerosFinset (x : List Bool) (S : Finset ℕ) (totLen j : ℕ) :
    (insertZerosFinset x S totLen)[j]? =
      if j < totLen then
        some (if j ∈ S then false else x.getD (nonZeroRank S j) false)
      else none := by
  by_cases hlt : j < totLen
  · rw [List.getElem?_eq_getElem (by simp [hlt])]
    simp [insertZerosFinset, hlt, nonZeroRank_eq_sub]
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp [hlt]

/-- Folding XOR over a list gives `true` iff the number of `true` bits is odd. -/
private theorem foldl_bne_eq_decide_odd (w : List Bool) (init : Bool) :
    w.foldl bne init = bne init (decide (Odd (w.countP (· == true)))) := by
  induction w generalizing init with
  | nil => simp
  | cons b tl ih =>
    simp only [List.foldl_cons, List.countP_cons, ih]
    by_cases ho : Odd (tl.countP (· == true))
    · have hno : ¬ Odd (tl.countP (· == true) + 1) := by rw [Nat.odd_add_one]; exact not_not.2 ho
      cases b <;> cases init <;> simp only [beq_iff_eq, Bool.false_eq_true, ↓reduceIte, add_zero,
        Bool.bne_false, Bool.bne_true, ho, hno, decide_true, decide_false, Bool.not_false,
        Bool.not_true]
    · have ho1 : Odd (tl.countP (· == true) + 1) := Nat.odd_add_one.2 ho
      cases b <;> cases init <;> simp only [beq_iff_eq, Bool.false_eq_true, ↓reduceIte, add_zero,
        Bool.bne_false, Bool.bne_true, ho, ho1, decide_true, decide_false, Bool.not_false,
        Bool.not_true]

/-- Membership in `PARITY` is equivalent to having an odd count of `true` positions. -/
theorem mem_PARITY_iff_odd_card (w : List Bool) :
    w ∈ PARITY ↔ Odd ((Finset.range w.length).filter (fun i => w.getD i false = true)).card := by
  rw [mem_PARITY_iff_foldl_bne, foldl_bne_eq_decide_odd]
  simp only [Bool.false_bne, decide_eq_true_eq]
  have hcnt : w.countP (· == true) =
      ((Finset.range w.length).filter (fun i => w.getD i false = true)).card := by
    induction w with
    | nil => simp
    | cons b tl ih =>
      simp only [List.countP_cons, List.length_cons, ih]
      have hsplit : ((Finset.range (tl.length + 1)).filter
          (fun i => (b :: tl).getD i false = true)).card =
          (if b = true then 1 else 0) +
            ((Finset.range tl.length).filter (fun i => tl.getD i false = true)).card := by
        have hbij :
            ((Finset.range (tl.length + 1)).filter (fun i => (b :: tl).getD i false = true)).card =
            ((Finset.range (tl.length + 1)).filter
              (fun i => i = 0 ∧ (b :: tl).getD i false = true)).card +
            ((Finset.range (tl.length + 1)).filter
              (fun i => i ≠ 0 ∧ (b :: tl).getD i false = true)).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter]; tauto
          · rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h2.1 h1.1
        rw [hbij]
        congr 1
        · cases b
          · have h0 : (Finset.range (tl.length + 1)).filter
                (fun i => i = 0 ∧ (false :: tl).getD i false = true) = ∅ := by
              ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
              rintro ⟨_, rfl, h⟩; simp at h
            rw [h0]; simp
          · have h0 : (Finset.range (tl.length + 1)).filter
                (fun i => i = 0 ∧ (true :: tl).getD i false = true) = {0} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
              constructor
              · rintro ⟨_, rfl, _⟩; rfl
              · rintro rfl; simp
            rw [h0]; simp
        · refine Finset.card_bij (fun i _ => i - 1) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
            refine ⟨by omega, ?_⟩
            rcases hi with ⟨_, hne, hget⟩
            cases i with
            | zero => exact absurd rfl hne
            | succ r => simpa using hget
          · intro i₁ hi₁ i₂ hi₂ heq
            simp only [Finset.mem_filter] at hi₁ hi₂
            omega
          · intro r hr
            simp only [Finset.mem_filter, Finset.mem_range] at hr
            have hr2 : tl[r]'(hr.1) = true := by
              simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr.1] using hr.2
            exact ⟨r + 1, by simp [hr.1, hr2], by omega⟩
      rw [hsplit]
      cases b <;> simp [Nat.add_comm]
  rw [hcnt]

/-- `nonZeroRank S` maps `range totLen \ S` bijectively onto `range (totLen - S.card)` whenever
`S ⊆ range totLen`. -/
theorem bijOn_nonZeroRank {S : Finset ℕ} {totLen : ℕ} (hS : S ⊆ Finset.range totLen) :
    Set.BijOn (nonZeroRank S) ((Finset.range totLen \ S : Finset ℕ) : Set ℕ)
      ((Finset.range (totLen - S.card) : Finset ℕ) : Set ℕ) := by
  have hcard_dom : (Finset.range totLen \ S).card = totLen - S.card := by
    rw [Finset.card_sdiff_of_subset hS, Finset.card_range]
  have hmaps : Set.MapsTo (nonZeroRank S) ((Finset.range totLen \ S : Finset ℕ) : Set ℕ)
      ((Finset.range (totLen - S.card) : Finset ℕ) : Set ℕ) := by
    intro j hj
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_range] at hj ⊢
    rw [← hcard_dom]
    refine Finset.card_lt_card ⟨?_, ?_⟩
    · intro a ha
      simp only [Finset.mem_sdiff, Finset.mem_range] at ha ⊢
      exact ⟨lt_trans ha.1 hj.1, ha.2⟩
    · intro hsub
      have hmem := hsub (Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hj.1, hj.2⟩)
      simp at hmem
  have hinj : Set.InjOn (nonZeroRank S) ((Finset.range totLen \ S : Finset ℕ) : Set ℕ) := by
    have hlt_mono : ∀ a b, a ∈ Finset.range totLen \ S → b ∈ Finset.range totLen \ S →
        a < b → nonZeroRank S a < nonZeroRank S b := by
      intro a b ha hb hab
      simp only [Finset.mem_sdiff, Finset.mem_range] at ha hb
      refine Finset.card_lt_card ⟨?_, ?_⟩
      · intro c hc
        simp only [Finset.mem_sdiff, Finset.mem_range] at hc ⊢
        exact ⟨lt_trans hc.1 hab, hc.2⟩
      · intro hsub
        have hmem := hsub (Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hab, ha.2⟩)
        simp at hmem
    intro a ha b hb heq
    rcases lt_trichotomy a b with h | h | h
    · exact absurd heq (ne_of_lt (hlt_mono a b ha hb h))
    · exact h
    · exact absurd heq.symm (ne_of_lt (hlt_mono b a hb ha h))
  have hsurj : Set.SurjOn (nonZeroRank S) ((Finset.range totLen \ S : Finset ℕ) : Set ℕ)
      ((Finset.range (totLen - S.card) : Finset ℕ) : Set ℕ) :=
    Finset.surjOn_of_injOn_of_card_le (f := nonZeroRank S) hmaps hinj
      (by rw [Finset.card_range, hcard_dom])
  exact ⟨hmaps, hinj, hsurj⟩

/-- Inserting zeroes at any set `S ⊆ {0, …, totLen - 1}` with `x.length + |S| ≤ totLen`
preserves membership in `PARITY`. -/
theorem insertZerosFinset_mem_PARITY_iff (x : List Bool) {S : Finset ℕ} {totLen : ℕ}
    (hS : S ⊆ Finset.range totLen) (hlen : x.length + S.card ≤ totLen) :
    insertZerosFinset x S totLen ∈ PARITY ↔ x ∈ PARITY := by
  rw [mem_PARITY_iff_odd_card, mem_PARITY_iff_odd_card]
  have hbij := bijOn_nonZeroRank hS
  have hcard_eq :
      ((Finset.range (insertZerosFinset x S totLen).length).filter
        (fun i => (insertZerosFinset x S totLen).getD i false = true)).card =
      ((Finset.range x.length).filter (fun r => x.getD r false = true)).card := by
    rw [length_insertZerosFinset]
    have h1 : (Finset.range totLen).filter
        (fun i => (insertZerosFinset x S totLen).getD i false = true) =
        (Finset.range totLen \ S).filter (fun i => x.getD (nonZeroRank S i) false = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff]
      constructor
      · rintro ⟨hlt, hget⟩
        rw [List.getD_eq_getElem?_getD, getElem?_insertZerosFinset] at hget
        simp only [hlt, ↓reduceIte, Option.getD_some] at hget
        by_cases hiS : i ∈ S
        · simp [hiS] at hget
        · simp only [hiS, ↓reduceIte] at hget
          exact ⟨⟨hlt, hiS⟩, hget⟩
      · rintro ⟨⟨hlt, hiS⟩, hget⟩
        refine ⟨hlt, ?_⟩
        rw [List.getD_eq_getElem?_getD, getElem?_insertZerosFinset]
        simp only [hlt, ↓reduceIte, Option.getD_some, hiS]
        exact hget
    rw [h1]
    have h2 :
        ((Finset.range totLen \ S).filter (fun i => x.getD (nonZeroRank S i) false = true)).card =
        ((Finset.range (totLen - S.card)).filter (fun r => x.getD r false = true)).card := by
      refine Finset.card_bij (fun i _ => nonZeroRank S i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter] at hi ⊢
        exact ⟨hbij.mapsTo hi.1, hi.2⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_filter] at hi₁ hi₂
        exact hbij.injOn hi₁.1 hi₂.1 heq
      · intro r hr
        simp only [Finset.mem_filter] at hr
        obtain ⟨i, hi, rfl⟩ := hbij.surjOn hr.1
        exact ⟨i, Finset.mem_filter.2 ⟨hi, hr.2⟩, rfl⟩
    rw [h2]
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hget⟩
      refine ⟨?_, hget⟩
      by_contra hge
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hget
      simp at hget
    · rintro ⟨hr, hget⟩
      exact ⟨by omega, hget⟩
  rw [hcard_eq]

/-- List version of `insertZerosFinset_mem_PARITY_iff`. -/
theorem insertZeros_mem_PARITY_iff (x : List Bool) {S : List ℕ} (hnd : S.Nodup) {totLen : ℕ}
    (hS : ∀ a ∈ S, a < totLen) (hlen : x.length + S.length ≤ totLen) :
    insertZeros x S totLen ∈ PARITY ↔ x ∈ PARITY := by
  rw [insertZeros_eq_insertZerosFinset x hnd totLen]
  refine insertZerosFinset_mem_PARITY_iff x ?_ ?_
  · intro a ha
    exact Finset.mem_range.2 (hS a (List.mem_toFinset.1 ha))
  · rw [List.toFinset_card_of_nodup hnd]; exact hlen

/-! ### Part 2: `O(log^2 n)` binary-search `RATM` for zero-insertion (Proposition 3.1) -/

/-- Random-access oracle layout for Proposition 3.1:
- addresses `k * 2 ^ b + t` (`t < 2 ^ b`, `k < S.length`) store bit `t` of `S[k]`;
- addresses `2 ^ (w + b) + r` store bit `r` of `x`. -/
@[expose] def packedZeroInsertOracle (x : List Bool) (S : List ℕ) (w b : ℕ) : ℕ → Option Bool :=
  fun a =>
    if a < 2 ^ (w + b) then
      let k := a / 2 ^ b
      let t := a % 2 ^ b
      if h : k < S.length then some (S[k].testBit t) else none
    else
      x[a - 2 ^ (w + b)]?

/-- Auxiliary input tape string for `zeroInsertMachine`:
`1^w 0 1^b 0 (fixedBits w p) (fixedBits w j)`. -/
@[expose] def zeroInsertAux (w b p j : ℕ) : List Bool :=
  List.replicate w true ++ [false] ++ List.replicate b true ++ [false] ++
    fixedBits w p ++ fixedBits w j

/-- States of the 8-tape `O(w ^ 2)`-time binary-search `RATM` for Proposition 3.1.
Tape assignment:
- `0`: initial auxiliary input `zeroInsertAux w b p j`
- `1`: `1^w` (width marker)
- `2`: scratch unary counter for amortized `addr` binary-counter increment
- `3`: `fixedBits w j` (target index)
- `4`: `fixedBits w lo` (lower bound of binary search)
- `5`: `fixedBits w hi` (upper bound of binary search)
- `6`: `fixedBits w mid` (midpoint / `j - lo`)
- `7`: `1^b` (bit-shift marker) -/
inductive ZeroInsertState : Type
  | parseW
  | parseB
  | rewW1
  | rewB1
  | parseP
  | rewP
  | parseJ
  | rewJ
  | cmpLoHi (diff : Bool)
  | rewLoHi (diff : Bool)
  | addMid0
  | addMid (carry : Bool)
  | pushMid
  | pushBZeros
  | rewB2
  | cmpRead (ord : Ordering)
  | incPop (ord : Ordering)
  | incSet (ord : Ordering)
  | incPush (ord : Ordering)
  | clrAddr (ord : Ordering)
  | rewCmp (ord : Ordering)
  | updLo (carry : Bool)
  | rewUpdLo
  | updHi
  | rewUpdHi
  | subJLo (borrow : Bool)
  | pushXBZeros
  | pushXBits
  | queryX
  | finish (out : LocalOut)
  deriving DecidableEq

/-- `ZeroInsertState` is finite (49 states). -/
instance : Fintype ZeroInsertState :=
  Fintype.ofEquiv (Fin 49)
    { toFun := fun i =>
        match i.val with
        | 0 => .parseW | 1 => .parseB | 2 => .rewW1 | 3 => .rewB1
        | 4 => .parseP | 5 => .rewP | 6 => .parseJ | 7 => .rewJ
        | 8 => .cmpLoHi false | 9 => .cmpLoHi true
        | 10 => .rewLoHi false | 11 => .rewLoHi true
        | 12 => .addMid0 | 13 => .addMid false | 14 => .addMid true | 15 => .pushMid
        | 16 => .pushBZeros | 17 => .rewB2
        | 18 => .cmpRead .lt | 19 => .cmpRead .eq | 20 => .cmpRead .gt
        | 21 => .incPop .lt | 22 => .incPop .eq | 23 => .incPop .gt
        | 24 => .incSet .lt | 25 => .incSet .eq | 26 => .incSet .gt
        | 27 => .incPush .lt | 28 => .incPush .eq | 29 => .incPush .gt
        | 30 => .clrAddr .lt | 31 => .clrAddr .eq | 32 => .clrAddr .gt
        | 33 => .rewCmp .lt | 34 => .rewCmp .eq | 35 => .rewCmp .gt
        | 36 => .updLo false | 37 => .updLo true | 38 => .rewUpdLo
        | 39 => .updHi | 40 => .rewUpdHi
        | 41 => .subJLo false | 42 => .subJLo true
        | 43 => .pushXBZeros | 44 => .pushXBits | 45 => .queryX
        | 46 => .finish (.bit false) | 47 => .finish (.bit true) | _ => .finish .oob
      invFun := fun
        | .parseW => 0 | .parseB => 1 | .rewW1 => 2 | .rewB1 => 3
        | .parseP => 4 | .rewP => 5 | .parseJ => 6 | .rewJ => 7
        | .cmpLoHi false => 8 | .cmpLoHi true => 9
        | .rewLoHi false => 10 | .rewLoHi true => 11
        | .addMid0 => 12 | .addMid false => 13 | .addMid true => 14 | .pushMid => 15
        | .pushBZeros => 16 | .rewB2 => 17
        | .cmpRead .lt => 18 | .cmpRead .eq => 19 | .cmpRead .gt => 20
        | .incPop .lt => 21 | .incPop .eq => 22 | .incPop .gt => 23
        | .incSet .lt => 24 | .incSet .eq => 25 | .incSet .gt => 26
        | .incPush .lt => 27 | .incPush .eq => 28 | .incPush .gt => 29
        | .clrAddr .lt => 30 | .clrAddr .eq => 31 | .clrAddr .gt => 32
        | .rewCmp .lt => 33 | .rewCmp .eq => 34 | .rewCmp .gt => 35
        | .updLo false => 36 | .updLo true => 37 | .rewUpdLo => 38
        | .updHi => 39 | .rewUpdHi => 40
        | .subJLo false => 41 | .subJLo true => 42
        | .pushXBZeros => 43 | .pushXBits => 44 | .queryX => 45
        | .finish (.bit false) => 46 | .finish (.bit true) => 47 | .finish .oob => 48
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by
        intro s
        cases s with
        | cmpLoHi b | rewLoHi b | addMid b | updLo b | subJLo b => cases b <;> rfl
        | cmpRead o | incPop o | incSet o | incPush o | clrAddr o | rewCmp o => cases o <;> rfl
        | finish o =>
          cases o with
          | bit b => cases b <;> rfl
          | oob => rfl
        | _ => rfl }

/-- The 8-tape `RATMSub` implementing Proposition 3.1 (`O(w ^ 2)`-time binary search over `S`
with amortized `O(w)` binary-counter address increments). -/
@[expose, simps] def zeroInsertSub : RATMSub 8 ZeroInsertState LocalOut where
  start := .parseW
  done
    | .finish o => some o
    | _ => none
  wantsQuery
    | .cmpRead _ | .queryX => true
    | _ => false
  trans st syms aHead qbit :=
    match st with
    | .parseW =>
      match syms 0 with
      | some true =>
        (.parseW, Function.update (Function.update syms 1 (some true)) 4 (some false),
          fun t => if t = 0 ∨ t = 1 ∨ t = 4 then .right else .stay, .hold)
      | some false =>
        (.parseB, syms, fun t => if t = 0 then .right else .stay, .hold)
      | none => (.finish .oob, syms, fun _ => .stay, .hold)
    | .parseB =>
      match syms 0 with
      | some true =>
        (.parseB, Function.update syms 7 (some true),
          fun t => if t = 0 ∨ t = 7 then .right else .stay, .hold)
      | some false =>
        (.rewW1, syms,
          fun t => if t = 0 then .right else if t = 1 ∨ t = 4 then .left else .stay, .hold)
      | none => (.finish .oob, syms, fun _ => .stay, .hold)
    | .rewW1 =>
      match syms 1 with
      | some _ => (.rewW1, syms, fun t => if t = 1 ∨ t = 4 then .left else .stay, .hold)
      | none =>
        (.rewB1, syms,
          fun t => if t = 1 ∨ t = 4 then .right else if t = 7 then .left else .stay, .hold)
    | .rewB1 =>
      match syms 7 with
      | some _ => (.rewB1, syms, fun t => if t = 7 then .left else .stay, .hold)
      | none => (.parseP, syms, fun t => if t = 7 then .right else .stay, .hold)
    | .parseP =>
      match syms 1 with
      | some true =>
        (.parseP, Function.update syms 5 (syms 0),
          fun t => if t = 0 ∨ t = 1 ∨ t = 5 then .right else .stay, .hold)
      | _ => (.rewP, syms, fun t => if t = 1 ∨ t = 5 then .left else .stay, .hold)
    | .rewP =>
      match syms 1 with
      | some _ => (.rewP, syms, fun t => if t = 1 ∨ t = 5 then .left else .stay, .hold)
      | none => (.parseJ, syms, fun t => if t = 1 ∨ t = 5 then .right else .stay, .hold)
    | .parseJ =>
      match syms 1 with
      | some true =>
        (.parseJ, Function.update syms 3 (syms 0),
          fun t => if t = 0 ∨ t = 1 ∨ t = 3 then .right else .stay, .hold)
      | _ => (.rewJ, syms, fun t => if t = 1 ∨ t = 3 then .left else .stay, .hold)
    | .rewJ =>
      match syms 1 with
      | some _ => (.rewJ, syms, fun t => if t = 1 ∨ t = 3 then .left else .stay, .hold)
      | none => (.cmpLoHi false, syms, fun t => if t = 1 ∨ t = 3 then .right else .stay, .hold)
    | .cmpLoHi diff =>
      match syms 1 with
      | some true =>
        let diff' := diff || ((syms 4).getD false != (syms 5).getD false)
        (.cmpLoHi diff', syms, fun t => if t = 1 ∨ t = 4 ∨ t = 5 then .right else .stay, .hold)
      | _ => (.rewLoHi diff, syms, fun t => if t = 1 ∨ t = 4 ∨ t = 5 then .left else .stay, .hold)
    | .rewLoHi diff =>
      match syms 1 with
      | some _ =>
        (.rewLoHi diff, syms, fun t => if t = 1 ∨ t = 4 ∨ t = 5 then .left else .stay, .hold)
      | none =>
        (if diff then .addMid0 else .subJLo false, syms,
          fun t => if t = 1 ∨ t = 4 ∨ t = 5 then .right else .stay, .hold)
    | .addMid0 =>
      let c := (syms 4).getD false && (syms 5).getD false
      (.addMid c, syms, fun t => if t = 1 ∨ t = 4 ∨ t = 5 then .right else .stay, .hold)
    | .addMid carry =>
      match syms 1 with
      | some true =>
        let a := (syms 4).getD false
        let b := (syms 5).getD false
        let s := xor (xor a b) carry
        let c' := (a && b) || (carry && (a || b))
        (.addMid c', Function.update syms 6 (some s),
          fun t => if t = 1 ∨ t = 4 ∨ t = 5 ∨ t = 6 then .right else .stay, .hold)
      | _ =>
        (.pushMid, Function.update syms 6 (some carry),
          fun t => if t = 1 ∨ t = 4 ∨ t = 5 then .left else .stay, .hold)
    | .pushMid =>
      match syms 1 with
      | some true =>
        (.pushMid, syms, fun t => if t = 1 ∨ t = 4 ∨ t = 5 ∨ t = 6 then .left else .stay,
          .push ((syms 6).getD false))
      | _ =>
        (.pushBZeros, syms,
          fun t => if t = 1 ∨ t = 4 ∨ t = 5 ∨ t = 6 then .right else .stay, .hold)
    | .pushBZeros =>
      match syms 7 with
      | some true => (.pushBZeros, syms, fun t => if t = 7 then .right else .stay, .push false)
      | _ => (.rewB2, syms, fun t => if t = 7 then .left else .stay, .hold)
    | .rewB2 =>
      match syms 7 with
      | some _ => (.rewB2, syms, fun t => if t = 7 then .left else .stay, .hold)
      | none => (.cmpRead .eq, syms, fun t => if t = 7 then .right else .stay, .hold)
    | .cmpRead ord =>
      match syms 1 with
      | some true =>
        let sb := qbit.getD false
        let jb := (syms 3).getD false
        let ord' := if sb = jb then ord else if jb then .lt else .gt
        (.incPop ord', syms, fun t => if t = 1 ∨ t = 3 then .right else .stay, .hold)
      | _ => (.clrAddr ord, syms, fun t => if t = 1 ∨ t = 3 then .left else .stay, .hold)
    | .incPop ord =>
      match aHead with
      | some true =>
        (.incPop ord, Function.update syms 2 (some true),
          fun t => if t = 2 then .right else .stay, .pop)
      | some false => (.incSet ord, syms, fun _ => .stay, .pop)
      | none => (.finish .oob, syms, fun _ => .stay, .hold)
    | .incSet ord =>
      (.incPush ord, syms, fun t => if t = 2 then .left else .stay, .push true)
    | .incPush ord =>
      match syms 2 with
      | some true =>
        (.incPush ord, Function.update syms 2 none,
          fun t => if t = 2 then .left else .stay, .push false)
      | _ => (.cmpRead ord, syms, fun t => if t = 2 then .right else .stay, .hold)
    | .clrAddr ord =>
      match aHead with
      | some _ => (.clrAddr ord, syms, fun _ => .stay, .pop)
      | none => (.rewCmp ord, syms, fun _ => .stay, .hold)
    | .rewCmp ord =>
      match syms 1 with
      | some _ => (.rewCmp ord, syms, fun t => if t = 1 ∨ t = 3 then .left else .stay, .hold)
      | none =>
        let nxt := match ord with
          | .eq => .finish (.bit false)
          | .lt => .updLo true
          | .gt => .updHi
        (nxt, syms, fun t => if t = 1 ∨ t = 3 then .right else .stay, .hold)
    | .updLo carry =>
      match syms 1 with
      | some true =>
        let m := (syms 6).getD false
        (.updLo (m && carry), Function.update syms 4 (some (xor m carry)),
          fun t => if t = 1 ∨ t = 4 ∨ t = 6 then .right else .stay, .hold)
      | _ => (.rewUpdLo, syms, fun t => if t = 1 ∨ t = 4 ∨ t = 6 then .left else .stay, .hold)
    | .rewUpdLo =>
      match syms 1 with
      | some _ => (.rewUpdLo, syms, fun t => if t = 1 ∨ t = 4 ∨ t = 6 then .left else .stay, .hold)
      | none =>
        (.cmpLoHi false, syms, fun t => if t = 1 ∨ t = 4 ∨ t = 6 then .right else .stay, .hold)
    | .updHi =>
      match syms 1 with
      | some true =>
        (.updHi, Function.update syms 5 (syms 6),
          fun t => if t = 1 ∨ t = 5 ∨ t = 6 then .right else .stay, .hold)
      | _ => (.rewUpdHi, syms, fun t => if t = 1 ∨ t = 5 ∨ t = 6 then .left else .stay, .hold)
    | .rewUpdHi =>
      match syms 1 with
      | some _ => (.rewUpdHi, syms, fun t => if t = 1 ∨ t = 5 ∨ t = 6 then .left else .stay, .hold)
      | none =>
        (.cmpLoHi false, syms, fun t => if t = 1 ∨ t = 5 ∨ t = 6 then .right else .stay, .hold)
    | .subJLo borrow =>
      match syms 1 with
      | some true =>
        let jb := (syms 3).getD false
        let lb := (syms 4).getD false
        let d := xor (xor jb lb) borrow
        let b' := (!jb && lb) || (!jb && borrow) || (lb && borrow)
        (.subJLo b', Function.update syms 6 (some d),
          fun t => if t = 1 ∨ t = 3 ∨ t = 4 ∨ t = 6 then .right else .stay, .hold)
      | _ =>
        (.pushXBZeros, syms,
          fun t => if t = 1 ∨ t = 3 ∨ t = 4 ∨ t = 6 then .left else .stay, .push true)
    | .pushXBZeros =>
      match syms 7 with
      | some true => (.pushXBZeros, syms, fun t => if t = 7 then .right else .stay, .push false)
      | _ => (.pushXBits, syms, fun _ => .stay, .hold)
    | .pushXBits =>
      match syms 1 with
      | some true =>
        (.pushXBits, syms, fun t => if t = 1 ∨ t = 3 ∨ t = 4 ∨ t = 6 then .left else .stay,
          .push ((syms 6).getD false))
      | _ => (.queryX, syms, fun _ => .stay, .hold)
    | .queryX =>
      (.finish (.bit (qbit.getD false)), syms, fun _ => .stay, .hold)
    | .finish o => (.finish o, syms, fun _ => .stay, .hold)

/-- The fixed 8-tape `RATM` for Proposition 3.1. -/
@[expose] def zeroInsertMachine : RATM 8 ZeroInsertState :=
  zeroInsertSub.toRATM

/-! ### Bit-level and tape helpers for `zeroInsertMachine` -/

/-- Number of trailing `1`-bits in binary representation of `n`. -/
@[expose] def trailingOnes : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 1 then trailingOnes ((n + 1) / 2) + 1 else 0

private def popcount : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + popcount ((n + 1) / 2)

private theorem trailingOnes_add_popcount_succ (n : ℕ) :
    trailingOnes n + popcount (n + 1) = popcount n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | m
    · simp [trailingOnes, popcount]
    · by_cases hodd : (m + 1) % 2 = 1
      · have h1 : trailingOnes (m + 1) = trailingOnes ((m + 1) / 2) + 1 := by
          rw [trailingOnes]; simp [hodd]
        have h2 : popcount (m + 1) = 1 + popcount ((m + 1) / 2) := by
          rw [popcount]; simp [hodd]
        have h3 : popcount (m + 1 + 1) = popcount ((m + 1) / 2 + 1) := by
          rw [popcount]
          have hev : (m + 1 + 1) % 2 = 0 := by omega
          have hdiv : (m + 1 + 1) / 2 = (m + 1) / 2 + 1 := by omega
          simp [hev, hdiv]
        have hih := ih ((m + 1) / 2) (by omega)
        omega
      · have hev : (m + 1) % 2 = 0 := by omega
        have h1 : trailingOnes (m + 1) = 0 := by rw [trailingOnes]; simp [hev]
        have h2 : popcount (m + 1) = popcount ((m + 1) / 2) := by rw [popcount]; simp [hev]
        have h3 : popcount (m + 1 + 1) = 1 + popcount ((m + 1) / 2) := by
          rw [popcount]
          have ho : (m + 1 + 1) % 2 = 1 := by omega
          have hdiv : (m + 1 + 1) / 2 = (m + 1) / 2 := by omega
          simp [ho, hdiv]
        omega

/-- Amortized sum of trailing ones over `0, …, w - 1` is at most `w`. -/
theorem sum_trailingOnes_le (w : ℕ) :
    ∑ t ∈ Finset.range w, trailingOnes t ≤ w := by
  have hsum : ∑ t ∈ Finset.range w, trailingOnes t + popcount w = w := by
    induction w with
    | zero => simp [popcount]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have h := trailingOnes_add_popcount_succ m
      omega
  omega

private theorem exists_mul_two_pow_trailingOnes (t : ℕ) :
    ∃ q : ℕ, t + 1 = 2 ^ trailingOnes t * (2 * q + 1) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rcases t with _ | m
    · exact ⟨0, by simp [trailingOnes]⟩
    · by_cases hodd : (m + 1) % 2 = 1
      · have h1 : trailingOnes (m + 1) = trailingOnes ((m + 1) / 2) + 1 := by
          rw [trailingOnes]; simp [hodd]
        obtain ⟨q, hq⟩ := ih ((m + 1) / 2) (by omega)
        refine ⟨q, ?_⟩
        rw [h1, pow_succ', mul_assoc, ← hq]; omega
      · have hev : (m + 1) % 2 = 0 := by omega
        have h1 : trailingOnes (m + 1) = 0 := by rw [trailingOnes]; simp [hev]
        exact ⟨(m + 1) / 2, by rw [h1, pow_zero, one_mul]; omega⟩

private theorem trailingOnes_lt_of_succ_lt_two_pow {b t : ℕ} (ht : t + 1 < 2 ^ b) :
    trailingOnes t < b := by
  obtain ⟨q, hq⟩ := exists_mul_two_pow_trailingOnes t
  have hle : 2 ^ trailingOnes t ≤ t + 1 := by
    rw [hq]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hlt : 2 ^ trailingOnes t < 2 ^ b := lt_of_le_of_lt hle ht
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 hlt

private theorem testBit_of_trailingOnes {t k : ℕ} :
    (k < trailingOnes t → t.testBit k = true ∧ (t + 1).testBit k = false) ∧
    (k = trailingOnes t → t.testBit k = false ∧ (t + 1).testBit k = true) ∧
    (trailingOnes t < k → (t + 1).testBit k = t.testBit k) := by
  obtain ⟨q, hq⟩ := exists_mul_two_pow_trailingOnes t
  set tz := trailingOnes t
  have hpow_pos : 0 < 2 ^ tz := Nat.two_pow_pos tz
  have ht1_eq : t + 1 = 2 ^ tz + 2 ^ (tz + 1) * q := by
    rw [hq, pow_succ]; ring
  have ht_eq : t = (2 ^ tz - 1) + 2 ^ (tz + 1) * q := by omega
  have hlt_pow : ∀ a b c : ℕ, a < 2 ^ c → (a + 2 ^ c * b) / 2 ^ k =
      if k < c then a / 2 ^ k + 2 ^ (c - k) * b else b / 2 ^ (k - c) := by
    intro a b c ha
    split_ifs with hkc
    · have hpow : 2 ^ c = 2 ^ k * 2 ^ (c - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hkc.le]
      rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
    · have hpow : 2 ^ k = 2 ^ c * 2 ^ (k - c) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos c),
        Nat.div_eq_of_lt ha, zero_add]
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  · have h1 : t / 2 ^ k = (2 ^ tz - 1) / 2 ^ k + 2 ^ (tz + 1 - k) * q := by
      rw [ht_eq, hlt_pow (2 ^ tz - 1) q (tz + 1) (by rw [pow_succ]; omega)]
      simp [show k < tz + 1 by omega]
    have h2 : (t + 1) / 2 ^ k = 2 ^ tz / 2 ^ k + 2 ^ (tz + 1 - k) * q := by
      rw [ht1_eq, hlt_pow (2 ^ tz) q (tz + 1) (by rw [pow_succ]; omega)]
      simp [show k < tz + 1 by omega]
    have hdiv1 : (2 ^ tz - 1) / 2 ^ k = 2 ^ (tz - k) - 1 := by
      have hp : 2 ^ tz = 2 ^ k * 2 ^ (tz - k) := by rw [← pow_add, Nat.add_sub_cancel' hk.le]
      have hpos : 0 < 2 ^ (tz - k) := Nat.two_pow_pos _
      have hkp : 0 < 2 ^ k := Nat.two_pow_pos _
      have hprod : 2 ^ k * (2 ^ (tz - k) - 1) + 2 ^ k = 2 ^ tz := by
        rw [hp, ← Nat.mul_add_one, Nat.sub_add_cancel hpos]
      have hsplit : 2 ^ tz - 1 = (2 ^ k - 1) + 2 ^ k * (2 ^ (tz - k) - 1) := by omega
      rw [hsplit, Nat.add_mul_div_left _ _ hkp, Nat.div_eq_of_lt (by omega), zero_add]
    have hdiv2 : 2 ^ tz / 2 ^ k = 2 ^ (tz - k) := by
      rw [show 2 ^ tz = 2 ^ k * 2 ^ (tz - k) by rw [← pow_add, Nat.add_sub_cancel' hk.le],
        Nat.mul_div_right _ (Nat.two_pow_pos k)]
    have hev1 : 2 ∣ 2 ^ (tz - k) := dvd_pow_self 2 (by omega)
    have hev2 : 2 ∣ 2 ^ (tz + 1 - k) := dvd_pow_self 2 (by omega)
    have hpos1 : 1 ≤ 2 ^ (tz - k) := Nat.one_le_two_pow
    simp only [Nat.testBit_eq_decide_div_mod_eq, h1, h2, hdiv1, hdiv2, decide_eq_true_eq,
      decide_eq_false_iff_not]
    obtain ⟨u, hu⟩ := hev1; obtain ⟨v, hv⟩ := hev2
    rw [hu, hv, mul_assoc]; constructor <;> omega
  · subst hk
    have h1 : t / 2 ^ tz = 2 * q := by
      rw [ht_eq, hlt_pow (2 ^ tz - 1) q (tz + 1) (by rw [pow_succ]; omega)]
      simp only [lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, Nat.add_sub_cancel_left, pow_one,
        Nat.div_eq_of_lt (by omega : 2 ^ tz - 1 < 2 ^ tz), zero_add]
    have h2 : (t + 1) / 2 ^ tz = 1 + 2 * q := by
      rw [ht1_eq, hlt_pow (2 ^ tz) q (tz + 1) (by rw [pow_succ]; omega)]
      simp only [lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, Nat.add_sub_cancel_left, pow_one,
        Nat.div_self hpow_pos]
    simp only [Nat.testBit_eq_decide_div_mod_eq, h1, h2, decide_eq_true_eq,
      decide_eq_false_iff_not]
    constructor <;> omega
  · have h1 : t / 2 ^ k = q / 2 ^ (k - (tz + 1)) := by
      rw [ht_eq, hlt_pow (2 ^ tz - 1) q (tz + 1) (by rw [pow_succ]; omega)]
      simp [show ¬ (k < tz + 1) by omega]
    have h2 : (t + 1) / 2 ^ k = q / 2 ^ (k - (tz + 1)) := by
      rw [ht1_eq, hlt_pow (2 ^ tz) q (tz + 1) (by rw [pow_succ]; omega)]
      simp [show ¬ (k < tz + 1) by omega]
    simp only [Nat.testBit_eq_decide_div_mod_eq, h1, h2]

/-- Decomposition of `fixedBits b t` and `fixedBits b (t + 1)` at `trailingOnes t`. -/
theorem fixedBits_split_trailingOnes {b t : ℕ} (ht : t + 1 < 2 ^ b) :
    fixedBits b t = List.replicate (trailingOnes t) true ++ [false] ++
      (fixedBits b t).drop (trailingOnes t + 1) ∧
    fixedBits b (t + 1) = List.replicate (trailingOnes t) false ++ [true] ++
      (fixedBits b t).drop (trailingOnes t + 1) := by
  have htz : trailingOnes t < b := trailingOnes_lt_of_succ_lt_two_pow ht
  constructor
  · apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      have hkb : k < b := by simpa using hk1
      simp only [fixedBits_eq_ofFn, List.getElem_ofFn, List.append_assoc, List.cons_append,
        List.nil_append]
      by_cases h1 : k < trailingOnes t
      · rw [List.getElem_append_left (by simp [h1]), List.getElem_replicate]
        exact (testBit_of_trailingOnes.1 h1).1
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate]
        by_cases h2 : k = trailingOnes t
        · subst h2; simp [(testBit_of_trailingOnes.2.1 rfl).1]
        · apply Option.some.inj
          rw [← List.getElem?_eq_getElem,
            show k - trailingOnes t = (k - trailingOnes t - 1) + 1 by omega,
            List.getElem?_cons_succ, List.getElem?_drop, List.getElem?_ofFn]
          simp [show trailingOnes t + 1 + (k - trailingOnes t - 1) = k by omega, hkb]
  · apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      have hkb : k < b := by simpa using hk1
      simp only [fixedBits_eq_ofFn, List.getElem_ofFn, List.append_assoc, List.cons_append,
        List.nil_append]
      by_cases h1 : k < trailingOnes t
      · rw [List.getElem_append_left (by simp [h1]), List.getElem_replicate]
        exact (testBit_of_trailingOnes.1 h1).2
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate]
        by_cases h2 : k = trailingOnes t
        · subst h2; simp [(testBit_of_trailingOnes.2.1 rfl).2]
        · have hgt : trailingOnes t < k := by omega
          apply Option.some.inj
          rw [← List.getElem?_eq_getElem,
            show k - trailingOnes t = (k - trailingOnes t - 1) + 1 by omega,
            List.getElem?_cons_succ, List.getElem?_drop, List.getElem?_ofFn]
          simp [show trailingOnes t + 1 + (k - trailingOnes t - 1) = k by omega, hkb,
            testBit_of_trailingOnes.2.2 hgt]

/-- Inductive step for `a % 2 ^ (k + 1)` in terms of `a.testBit k`. -/
theorem mod_two_pow_succ_eq (a k : ℕ) :
    a % 2 ^ (k + 1) = a % 2 ^ k + if a.testBit k then 2 ^ k else 0 := by
  have h1 : a = a % 2 ^ k + 2 ^ k * (a / 2 ^ k) := by
    have := Nat.mod_add_div a (2 ^ k); omega
  have h2 : a / 2 ^ k = (a / 2 ^ k) % 2 + 2 * (a / 2 ^ (k + 1)) := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    have := Nat.mod_add_div (a / 2 ^ k) 2; omega
  have h3 : a = (a % 2 ^ k + 2 ^ k * ((a / 2 ^ k) % 2)) + 2 ^ (k + 1) * (a / 2 ^ (k + 1)) := by
    calc a = a % 2 ^ k + 2 ^ k * (a / 2 ^ k) := h1
      _ = a % 2 ^ k + 2 ^ k * ((a / 2 ^ k) % 2 + 2 * (a / 2 ^ (k + 1))) := by
          conv_lhs => rw [h2]
      _ = (a % 2 ^ k + 2 ^ k * ((a / 2 ^ k) % 2)) + 2 ^ (k + 1) * (a / 2 ^ (k + 1)) := by
        rw [pow_succ]; ring
  have hlt : a % 2 ^ k + 2 ^ k * ((a / 2 ^ k) % 2) < 2 ^ (k + 1) := by
    have hm1 := Nat.mod_lt a (Nat.two_pow_pos k)
    have hm2 : (a / 2 ^ k) % 2 ≤ 1 := by
      have := Nat.mod_lt (a / 2 ^ k) (by norm_num : 0 < 2); omega
    rw [pow_succ]
    calc a % 2 ^ k + 2 ^ k * ((a / 2 ^ k) % 2) ≤ a % 2 ^ k + 2 ^ k * 1 := by gcongr
      _ < 2 ^ k * 2 := by omega
  have hmod : a % 2 ^ (k + 1) = a % 2 ^ k + 2 ^ k * ((a / 2 ^ k) % 2) := by
    conv_lhs => rw [h3]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hmod, Nat.testBit_eq_decide_div_mod_eq]
  have hm2 : (a / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  split_ifs with h
  · simp only [decide_eq_true_eq] at h; rw [h]; ring
  · simp only [decide_eq_true_eq] at h
    have h0 : (a / 2 ^ k) % 2 = 0 := by omega
    rw [h0]; ring

/-- Ripple carry bit at position `k` when adding `lo` and `hi`. -/
@[expose] def addCarry (lo hi k : ℕ) : Bool :=
  decide (2 ^ k ≤ lo % 2 ^ k + hi % 2 ^ k)

/-- Carry at bit 1 is `lo.testBit 0 && hi.testBit 0`. -/
theorem addCarry_one (lo hi : ℕ) :
    addCarry lo hi 1 = (lo.testBit 0 && hi.testBit 0) := by
  simp only [addCarry, pow_one, Nat.testBit_zero]
  have h1 : lo % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h2 : hi % 2 < 2 := Nat.mod_lt _ (by norm_num)
  cases hlo : lo % 2 == 1 <;> cases hhi : hi % 2 == 1 <;> simp_all

/-- Full-adder step for `lo + hi` and `addCarry`. -/
theorem addCarry_step (lo hi k : ℕ) :
    (lo + hi).testBit k = xor (xor (lo.testBit k) (hi.testBit k)) (addCarry lo hi k) ∧
    addCarry lo hi (k + 1) =
      ((lo.testBit k && hi.testBit k) ||
        (addCarry lo hi k && (lo.testBit k || hi.testBit k))) := by
  have hlo := mod_two_pow_succ_eq lo k
  have hhi := mod_two_pow_succ_eq hi k
  have hrl : lo % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hrh : hi % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hadd_div : (lo + hi) / 2 ^ k = lo / 2 ^ k + hi / 2 ^ k +
      (lo % 2 ^ k + hi % 2 ^ k) / 2 ^ k := by
    have h1 : lo = lo % 2 ^ k + 2 ^ k * (lo / 2 ^ k) := (Nat.mod_add_div lo (2 ^ k)).symm
    have h2 : hi = hi % 2 ^ k + 2 ^ k * (hi / 2 ^ k) := (Nat.mod_add_div hi (2 ^ k)).symm
    have h3 : lo + hi = (lo % 2 ^ k + hi % 2 ^ k) + 2 ^ k * (lo / 2 ^ k + hi / 2 ^ k) := by
      linarith
    rw [h3, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]; omega
  have hc_div : (lo % 2 ^ k + hi % 2 ^ k) / 2 ^ k = if addCarry lo hi k then 1 else 0 := by
    unfold addCarry
    split_ifs with h
    · simp only [decide_eq_true_eq] at h
      exact le_antisymm
        (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).2 (by omega)))
        ((Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).2 (by omega))
    · simp only [decide_eq_true_eq] at h
      exact Nat.div_eq_of_lt (by omega)
  constructor
  · simp only [Nat.testBit_eq_decide_div_mod_eq, hadd_div, hc_div]
    have hml : (lo / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hmh : (hi / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    cases addCarry lo hi k <;>
      by_cases h1 : (lo / 2 ^ k) % 2 = 1 <;> by_cases h2 : (hi / 2 ^ k) % 2 = 1 <;>
      simp_all <;> omega
  · rw [addCarry, hlo, hhi, pow_succ]
    cases hb1 : lo.testBit k <;> cases hb2 : hi.testBit k <;>
      cases hc : addCarry lo hi k <;>
      simp_all [addCarry] <;> omega

/-- Top carry bit `addCarry lo hi w` equals `((lo + hi) / 2).testBit (w - 1)`. -/
theorem addCarry_top {lo hi w : ℕ} (hlo : lo < 2 ^ w) (hhi : hi < 2 ^ w) (hw : 1 ≤ w) :
    addCarry lo hi w = ((lo + hi) / 2).testBit (w - 1) := by
  have h1 : ((lo + hi) / 2).testBit (w - 1) = (lo + hi).testBit w := by
    rw [Nat.testBit_div_two, Nat.sub_add_cancel hw]
  rw [h1, Nat.testBit_eq_decide_div_mod_eq, addCarry, Nat.mod_eq_of_lt hlo, Nat.mod_eq_of_lt hhi]
  by_cases h : 2 ^ w ≤ lo + hi
  · have hdiv : (lo + hi) / 2 ^ w = 1 :=
      le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).2 (by omega)))
        ((Nat.le_div_iff_mul_le (Nat.two_pow_pos w)).2 (by omega))
    simp [h, hdiv]
  · have hdiv : (lo + hi) / 2 ^ w = 0 := Nat.div_eq_of_lt (by omega)
    simp [h, hdiv]

/-- Ripple carry bit at position `k` when incrementing `m`. -/
@[expose] def incCarry (m k : ℕ) : Bool :=
  decide (2 ^ k ≤ m % 2 ^ k + 1)

/-- Half-adder step for `m + 1` and `incCarry`. -/
theorem incCarry_step (m k : ℕ) :
    (m + 1).testBit k = xor (m.testBit k) (incCarry m k) ∧
    incCarry m (k + 1) = (m.testBit k && incCarry m k) := by
  have h := addCarry_step m 1 k
  rcases k with _ | r
  · rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
      simp [incCarry, Nat.testBit_zero, hm, Nat.add_mod]
  · have h1m : 1 % 2 ^ (r + 1) = 1 := Nat.mod_eq_of_lt (by
      have : 2 ≤ 2 ^ (r + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
    have h1b : (1 : ℕ).testBit (r + 1) = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have : 2 ≤ 2 ^ (r + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp [Nat.div_eq_of_lt (by omega : 1 < 2 ^ (r + 1))]
    have h1m2 : 1 % 2 ^ (r + 2) = 1 := Nat.mod_eq_of_lt (by
      have : 2 ≤ 2 ^ (r + 2) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
    have hac : addCarry m 1 (r + 1) = incCarry m (r + 1) := by simp [addCarry, incCarry, h1m]
    have hac2 : addCarry m 1 (r + 2) = incCarry m (r + 2) := by simp [addCarry, incCarry, h1m2]
    rw [h1b, hac, hac2] at h
    simpa [Bool.xor_false, Bool.and_false, Bool.or_false, Bool.false_or, Bool.and_comm] using h

/-- Ripple borrow bit at position `k` when subtracting `lo` from `j`. -/
@[expose] def subBorrow (j lo k : ℕ) : Bool :=
  decide (j % 2 ^ k < lo % 2 ^ k)

/-- Full-subtractor step for `j - lo` and `subBorrow`. -/
theorem subBorrow_step {j lo : ℕ} (hle : lo ≤ j) (k : ℕ) :
    (j - lo).testBit k = xor (xor (j.testBit k) (lo.testBit k)) (subBorrow j lo k) ∧
    subBorrow j lo (k + 1) =
      ((!j.testBit k && lo.testBit k) || (!j.testBit k && subBorrow j lo k) ||
        (lo.testBit k && subBorrow j lo k)) := by
  set d := j - lo
  have hsum : d + lo = j := Nat.sub_add_cancel hle
  have hadd := addCarry_step d lo k
  rw [hsum] at hadd
  have hc_eq : ∀ t : ℕ, addCarry d lo t = subBorrow j lo t := by
    intro t
    have hd_mod : d % 2 ^ t < 2 ^ t := Nat.mod_lt _ (Nat.two_pow_pos t)
    have hl_mod : lo % 2 ^ t < 2 ^ t := Nat.mod_lt _ (Nat.two_pow_pos t)
    have hmod_sum : j % 2 ^ t = (d % 2 ^ t + lo % 2 ^ t) % 2 ^ t := by
      rw [← hsum, Nat.add_mod]
    simp only [addCarry, subBorrow, hmod_sum]
    by_cases hc : 2 ^ t ≤ d % 2 ^ t + lo % 2 ^ t
    · have hm : (d % 2 ^ t + lo % 2 ^ t) % 2 ^ t = d % 2 ^ t + lo % 2 ^ t - 2 ^ t := by
        rw [Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega)]
      rw [hm, decide_eq_true hc, eq_comm, decide_eq_true_iff]; omega
    · have hm : (d % 2 ^ t + lo % 2 ^ t) % 2 ^ t = d % 2 ^ t + lo % 2 ^ t :=
        Nat.mod_eq_of_lt (by omega)
      rw [hm, decide_eq_false hc, eq_comm, decide_eq_false_iff_not]; omega
  rw [hc_eq k, hc_eq (k + 1)] at hadd
  rcases hadd with ⟨h1, h2⟩
  cases hd : d.testBit k <;> cases hl : lo.testBit k <;> cases hb : subBorrow j lo k <;>
    simp_all

/-- Ordering of `a % 2 ^ t` and `b % 2 ^ t`. -/
@[expose] def cmpMod (a b t : ℕ) : Ordering :=
  compare (a % 2 ^ t) (b % 2 ^ t)

/-- Inductive step for LSB-to-MSB comparison `cmpMod`. -/
theorem cmpMod_succ (a b t : ℕ) :
    cmpMod a b (t + 1) =
      if a.testBit t = b.testBit t then cmpMod a b t else if b.testBit t then .lt else .gt := by
  simp only [cmpMod, mod_two_pow_succ_eq]
  have ha : a % 2 ^ t < 2 ^ t := Nat.mod_lt _ (Nat.two_pow_pos t)
  have hb : b % 2 ^ t < 2 ^ t := Nat.mod_lt _ (Nat.two_pow_pos t)
  cases hba : a.testBit t <;> cases hbb : b.testBit t <;>
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, add_zero]
  · exact Nat.compare_eq_lt.2 (by omega)
  · exact Nat.compare_eq_gt.2 (by omega)
  · rcases lt_trichotomy (a % 2 ^ t) (b % 2 ^ t) with h | h | h
    · rw [Nat.compare_eq_lt.2 h, Nat.compare_eq_lt.2 (by omega)]
    · rw [h, Nat.compare_eq_eq.2 rfl, Nat.compare_eq_eq.2 rfl]
    · rw [Nat.compare_eq_gt.2 h, Nat.compare_eq_gt.2 (by omega)]

/-- Tape `old` overwritten on `[0, pref.length)` by `pref`. -/
@[expose] def overwriteTape (old pref : List Bool) : ℤ → Option Bool :=
  fun z => if 0 ≤ z ∧ z < pref.length then pref[z.toNat]? else tapeOfList old z

/-- Overwriting with `[]` leaves `tapeOfList old` unchanged. -/
theorem overwriteTape_nil (old : List Bool) : overwriteTape old [] = tapeOfList old := by
  funext z; simp [overwriteTape]

/-- Writing one bit extends `overwriteTape` by one symbol. -/
theorem overwriteTape_update (old pref : List Bool) (b : Bool) :
    (fun z => if z = (pref.length : ℤ) then some b else overwriteTape old pref z) =
      overwriteTape old (pref ++ [b]) := by
  funext z
  simp only [overwriteTape, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
  by_cases hz : z = (pref.length : ℤ)
  · subst hz; simp
  · simp only [hz, ↓reduceIte]
    by_cases h1 : 0 ≤ z ∧ z < (pref.length : ℤ)
    · have h2 : 0 ≤ z ∧ z < (pref.length : ℤ) + 1 := by omega
      have hlt : z.toNat < pref.length := by omega
      simp only [h1, h2, List.getElem?_append_left hlt]
    · have h2 : ¬ (0 ≤ z ∧ z < (pref.length : ℤ) + 1) := by omega
      simp only [h1, h2, ↓reduceIte]

/-- Once `old.length ≤ pref.length`, `overwriteTape old pref = tapeOfList pref`. -/
theorem overwriteTape_eq_tapeOfList {old pref : List Bool} (h : old.length ≤ pref.length) :
    overwriteTape old pref = tapeOfList pref := by
  funext z
  simp only [overwriteTape, tapeOfList_apply_eq]
  by_cases h0 : 0 ≤ z
  · by_cases hlt : z < pref.length
    · simp [h0, hlt]
    · have hge : old.length ≤ z.toNat := by omega
      simp [h0, hlt, List.getElem?_eq_none hge]
  · simp [h0]

/-- Erasing cell `r` of `1^(r + 1)` yields `1^r`. -/
theorem tapeOfList_replicate_erase (r : ℕ) :
    (fun z => if z = (r : ℤ) then none else tapeOfList (List.replicate (r + 1) true) z) =
      tapeOfList (List.replicate r true) := by
  funext z
  by_cases hz : z = (r : ℤ)
  · subst hz; simp [tapeOfList_of_ge]
  · simp only [hz, ↓reduceIte, tapeOfList_apply_eq]
    by_cases h0 : 0 ≤ z
    · simp only [h0, ↓reduceIte]
      by_cases hlt : z.toNat < r
      · have hlt2 : z.toNat < r + 1 := by omega
        simp [hlt, hlt2]
      · have hge : ¬ (z.toNat < r + 1) := by omega
        simp [hlt, hge]
    · simp [h0]

/-- Concatenation formula for LSB-first `addrVal`. -/
theorem addrVal_append (l₁ l₂ : List Bool) :
    addrVal (l₁ ++ l₂) = addrVal l₁ + 2 ^ l₁.length * addrVal l₂ := by
  induction l₁ with
  | nil => simp
  | cons b tl ih =>
    simp only [List.cons_append, addrVal_cons, List.length_cons, pow_succ', ih]
    cases b <;> simp <;> ring

/-- `addrVal (fixedBits w x) = x` when `x < 2 ^ w`. -/
theorem addrVal_fixedBits_of_lt {w x : ℕ} (hx : x < 2 ^ w) :
    addrVal (fixedBits w x) = x := by
  rw [addrVal_fixedBits, Nat.mod_eq_of_lt hx]

/-- `addrVal` of all-false list is `0`. -/
theorem addrVal_replicate_false (b : ℕ) : addrVal (List.replicate b false) = 0 := by
  induction b with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ih]

/-- `l.take (k + 1) = l.take k ++ [l[k]]`. -/
theorem list_eq_take_append_singleton {α : Type*} (l : List α) {k : ℕ} (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]; simp

/-! ### Phase correctness proofs for `zeroInsertSub` -/

/-- Canonical loop-entry tape configuration for `zeroInsertSub`. -/
@[expose] def ziTapes (w b p j lo hi : ℕ) (l6 : List Bool) : Fin 8 → ℤ → Option Bool
  | ⟨0, _⟩ => tapeOfList (zeroInsertAux w b p j)
  | ⟨1, _⟩ => tapeOfList (List.replicate w true)
  | ⟨2, _⟩ => tapeOfList []
  | ⟨3, _⟩ => tapeOfList (fixedBits w j)
  | ⟨4, _⟩ => tapeOfList (fixedBits w lo)
  | ⟨5, _⟩ => tapeOfList (fixedBits w hi)
  | ⟨6, _⟩ => tapeOfList l6
  | ⟨7, _⟩ => tapeOfList (List.replicate b true)

/-- Canonical loop-entry head positions for `zeroInsertSub`. -/
@[expose] def ziHeads (h0 : ℤ) : Fin 8 → ℤ :=
  Function.update (fun _ => 0) 0 h0

@[simp] theorem ziTapes_0 (w b p j lo hi : ℕ) (l6 : List Bool) :
    ziTapes w b p j lo hi l6 0 = tapeOfList (zeroInsertAux w b p j) := rfl
@[simp] theorem ziTapes_1 (w b p j lo hi : ℕ) (l6 : List Bool) :
    ziTapes w b p j lo hi l6 1 = tapeOfList (List.replicate w true) := rfl
@[simp] theorem ziTapes_2 (w b p j lo hi : ℕ) (l6 : List Bool) :
    ziTapes w b p j lo hi l6 2 = tapeOfList [] := rfl
@[simp] theorem ziTapes_3 (w b p j lo hi : ℕ) (l6 : List Bool) :
    ziTapes w b p j lo hi l6 3 = tapeOfList (fixedBits w j) := rfl
@[simp] theorem ziTapes_4 (w b p j lo hi : ℕ) (l6 : List Bool) :
    ziTapes w b p j lo hi l6 4 = tapeOfList (fixedBits w lo) := rfl
@[simp] theorem ziTapes_5 (w b p j lo hi : ℕ) (l6 : List Bool) :
    ziTapes w b p j lo hi l6 5 = tapeOfList (fixedBits w hi) := rfl
@[simp] theorem ziTapes_6 (w b p j lo hi : ℕ) (l6 : List Bool) :
    ziTapes w b p j lo hi l6 6 = tapeOfList l6 := rfl
@[simp] theorem ziTapes_7 (w b p j lo hi : ℕ) (l6 : List Bool) :
    ziTapes w b p j lo hi l6 7 = tapeOfList (List.replicate b true) := rfl

@[simp] theorem ziHeads_zero (h0 : ℤ) : ziHeads h0 0 = h0 := rfl

@[simp] theorem ziHeads_of_ne_zero (h0 : ℤ) {i : Fin 8} (hi : i ≠ 0) :
    ziHeads h0 i = 0 := Function.update_of_ne hi _ _

theorem ziHeads_eq_update (h0 : ℤ) : ziHeads h0 = Function.update (fun _ => 0) 0 h0 := rfl

theorem zeroInsertAux_eq (w b p j : ℕ) :
    zeroInsertAux w b p j =
      List.replicate w true ++ [false] ++ List.replicate b true ++ [false] ++
        fixedBits w p ++ fixedBits w j := rfl

theorem insertZerosAt_eq (x : List Bool) (S : List ℕ) (j : ℕ) :
    insertZerosAt x S j =
      if j ∈ S then false else x.getD (j - S.countP (· < j)) false := rfl

theorem cmpMod_eq (a b t : ℕ) : cmpMod a b t = compare (a % 2 ^ t) (b % 2 ^ t) := rfl

theorem packedZeroInsertOracle_eq (x : List Bool) (S : List ℕ) (w b a : ℕ) :
    packedZeroInsertOracle x S w b a =
      if a < 2 ^ (w + b) then
        let k := a / 2 ^ b
        let t := a % 2 ^ b
        if h : k < S.length then some (S[k].testBit t) else none
      else x[a - 2 ^ (w + b)]? := rfl

theorem incCarry_eq (m k : ℕ) : incCarry m k = decide (2 ^ k ≤ m % 2 ^ k + 1) := rfl

theorem subBorrow_eq (j lo k : ℕ) : subBorrow j lo k = decide (j % 2 ^ k < lo % 2 ^ k) := rfl

/-- Generic tape-update simplification for `zeroInsertSub.step`. -/
theorem zi_tapes_upd1 {tapes : Fin 8 → ℤ → Option Bool} {heads : Fin 8 → ℤ}
    {idx : Fin 8} {val : Option Bool} :
    (fun t z => if z = heads t then
        Function.update (fun s => tapes s (heads s)) idx val t else tapes t z) =
      Function.update tapes idx (fun z => if z = heads idx then val else tapes idx z) := by
  funext t z
  by_cases ht : t = idx
  · subst ht; simp
  · simp only [Function.update_of_ne ht]; split_ifs with hz
    · rw [hz]
    · rfl

/-- Double-tape update simplification for `zeroInsertSub.step`. -/
theorem zi_tapes_upd2 {tapes : Fin 8 → ℤ → Option Bool} {heads : Fin 8 → ℤ}
    {i1 i2 : Fin 8} (hne : i1 ≠ i2) {v1 v2 : Option Bool} :
    (fun t z => if z = heads t then
        Function.update (Function.update (fun s => tapes s (heads s)) i1 v1) i2 v2 t
      else tapes t z) =
      Function.update
        (Function.update tapes i1 (fun z => if z = heads i1 then v1 else tapes i1 z))
        i2 (fun z => if z = heads i2 then v2 else tapes i2 z) := by
  funext t z
  by_cases h2 : t = i2
  · subst h2; simp
  · by_cases h1 : t = i1
    · subst h1; simp [hne]
    · simp only [Function.update_of_ne h2, Function.update_of_ne h1]
      split_ifs with hz
      · rw [hz]
      · rfl

end Papers.toc_v013a004
