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

public import CslibFrontier.Computability.Circuit.Boolean.Word
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pippenger–Fischer Oblivious Hierarchical Stack

This module formalizes the 6-slot hierarchical block stack used in Pippenger and Fischer's
`O(T log T)` circuit simulation of multitape Turing machines (used in Section 3 of Murray and
Williams, 2017).

A `LevelStack b L` maintains `L` levels `0, …, L - 1`, where level `i` stores up to `6` blocks of
`2 ^ i` elements of `BitVec b`. Every push/pop acts locally at level `0`, and at time step `t`
(`1`-indexed), adjacent levels `(i, i + 1)` are rebalanced only when `2 ^ i ∣ t`. Across `T` steps
(`T < 2 ^ (L - 1)`), the count invariant keeps every level in `[1, 4]` (and in `[2, 3]` right
after rebalancing), preserves the logical list semantics identically, and synthesizes in
`O(b * L * T)` De Morgan gates.

## Main definitions

* `Papers.«toc-v013a004».StackOp`: stack operation (`nop`, `push x`, `pop`).
* `Papers.«toc-v013a004».LevelStack`: `L`-level 6-slot hierarchical stack of `BitVec b` entries.
* `Papers.«toc-v013a004».LevelStack.step`: one oblivious step at 1-indexed time `t`.

## Main results

* `Papers.«toc-v013a004».LevelStack.step_spec`: semantic correctness and preservation of the
  `Balanced` invariant across oblivious steps.
* `Papers.«toc-v013a004».synthesis_levelStack_step`: exact De Morgan circuit synthesis bound for
  one oblivious step at time `t`, summing to `O(b * L * T)` over `t = 1, …, T`.
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

/-! ### Operations and hierarchical block structure -/

/-- Atomic operation on a stack of elements of type `α`. -/
inductive StackOp (α : Type) : Type
  /-- Leave the stack unchanged. -/
  | nop
  /-- Push `x` onto the top of the stack. -/
  | push (x : α)
  /-- Pop the top element from the stack. -/
  | pop
  deriving DecidableEq

/-- Semantic action of a `StackOp` on a plain `List` (defaulting to `0` on empty pop). -/
@[expose] def StackOp.applyList {b : ℕ} : StackOp (BitVec b) → List (BitVec b) → List (BitVec b)
  | .nop, xs => xs
  | .push x, xs => x :: xs
  | .pop, xs => xs.tail

@[simp] theorem StackOp.applyList_nop {b : ℕ} (xs : List (BitVec b)) :
    StackOp.nop.applyList xs = xs := rfl

@[simp] theorem StackOp.applyList_push {b : ℕ} (x : BitVec b) (xs : List (BitVec b)) :
    (StackOp.push x).applyList xs = x :: xs := rfl

@[simp] theorem StackOp.applyList_pop {b : ℕ} (xs : List (BitVec b)) :
    StackOp.pop.applyList xs = xs.tail := rfl

/-- Level `i` of a 6-slot hierarchical stack: `cnt ∈ {0, …, 6}` occupied blocks, each of size
`2 ^ i` entries of `BitVec b`. -/
structure Level (b i : ℕ) : Type where
  /-- Number of currently occupied block slots (`0 ≤ cnt ≤ 6`). -/
  cnt : Fin 7
  /-- Contents of the 6 block slots (topmost occupied block is slot `0`). -/
  blk : Fin 6 → Fin (2 ^ i) → BitVec b

/-- Concatenation of all occupied blocks at level `i`, ordered from slot `0` to `cnt - 1`. -/
@[expose] def Level.toList {b i : ℕ} (lv : Level b i) : List (BitVec b) :=
  ((List.finRange 6).take lv.cnt.val).flatMap fun s => List.ofFn (lv.blk s)

/-- An `L`-level hierarchical block stack of `BitVec b` elements. -/
abbrev LevelStack (b L : ℕ) : Type :=
  ∀ i : Fin L, Level b i.val

/-- Logical list contents of a `LevelStack`, reading levels `0, 1, …, L - 1` top-to-bottom. -/
@[expose] def LevelStack.toList {b L : ℕ} (S : LevelStack b L) : List (BitVec b) :=
  (List.finRange L).flatMap fun i => (S i).toList

/-- Initial balanced `LevelStack` containing `initVal 0, initVal 1, …` in `2` blocks per level
(total `2 * (2 ^ L - 1)` preloaded entries, with `cnt = 2` at every level). -/
@[expose] def LevelStack.init {b L : ℕ} (initVal : ℕ → BitVec b) : LevelStack b L :=
  fun i =>
    { cnt := ⟨2, by decide⟩
      blk := fun s p =>
        if s.val < 2 then initVal (2 * (2 ^ i.val - 1) + s.val * 2 ^ i.val + p.val) else 0 }

/-- The logical contents of `LevelStack.init initVal` are the first `2 * (2 ^ L - 1)` values
of `initVal`. -/
theorem LevelStack.toList_init {b L : ℕ} (initVal : ℕ → BitVec b) :
    (LevelStack.init (L := L) initVal).toList =
      List.ofFn fun j : Fin (2 * (2 ^ L - 1)) => initVal j.val := by
  have hlv : ∀ (i : ℕ),
      (Level.toList (b := b) (i := i)
        { cnt := ⟨2, by decide⟩
          blk := fun s p =>
            if s.val < 2 then initVal (2 * (2 ^ i - 1) + s.val * 2 ^ i + p.val) else 0 }) =
        List.ofFn fun j : Fin (2 * 2 ^ i) => initVal (2 * (2 ^ i - 1) + j.val) := by
    intro i
    simp only [Level.toList]
    have htake2 : (List.finRange 6).take 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := by decide
    rw [htake2, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      simp only [List.getElem_ofFn]
      by_cases hk : k < 2 ^ i
      · rw [List.getElem_append_left (by simp [hk])]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_ofFn, List.getElem_ofFn, show (1 : ℕ) < 2 by decide, ↓reduceIte,
          one_mul]
        congr 1; omega
  have hgen : ∀ (m : ℕ),
      ((List.finRange m).flatMap fun i : Fin m =>
        List.ofFn fun j : Fin (2 * 2 ^ i.val) => initVal (2 * (2 ^ i.val - 1) + j.val)) =
      List.ofFn fun j : Fin (2 * (2 ^ m - 1)) => initVal j.val := by
    intro m
    induction m with
    | zero => simp
    | succ r ih =>
      have hfin : List.finRange (r + 1) =
          (List.finRange r).map Fin.castSucc ++ [Fin.last r] := by
        apply List.ext_getElem
        · simp
        · intro k hk1 hk2
          by_cases hk : k < r
          · rw [List.getElem_append_left (by simp [hk])]
            simp
          · have hkeq : k = r := by simp at hk1; omega
            subst hkeq
            rw [List.getElem_append_right (by simp)]
            simp [Fin.ext_iff]
      rw [hfin, List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      apply List.ext_getElem
      · simp only [List.length_append, List.length_ofFn]
        have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        rw [pow_succ']; omega
      · intro k hk1 hk2
        simp only [List.getElem_ofFn]
        by_cases hk : k < 2 * (2 ^ r - 1)
        · rw [List.getElem_append_left (by simp [hk])]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_ofFn, List.getElem_ofFn]
          congr 1; omega
  simpa only [LevelStack.toList, LevelStack.init, hlv] using hgen L

/-! ### Level-0 local step and pairwise rebalancing -/

/-- Execute `op` locally at level `0` (returning the new level `0` and the top element before the
operation). Requires `1 ≤ lv.cnt.val ≤ 5` for exact list semantics. -/
@[expose] def levelZeroStep {b : ℕ} (op : StackOp (BitVec b)) (lv : Level b 0) :
    Level b 0 × BitVec b :=
  let top := lv.blk 0 0
  match op with
  | .nop => (lv, top)
  | .push x =>
    let cnt' : Fin 7 := if h : lv.cnt.val + 1 < 7 then ⟨lv.cnt.val + 1, h⟩ else lv.cnt
    let blk' : Fin 6 → Fin 1 → BitVec b := fun s =>
      if s.val = 0 then fun _ => x else lv.blk ⟨s.val - 1, by omega⟩
    (⟨cnt', blk'⟩, top)
  | .pop =>
    let cnt' : Fin 7 := ⟨lv.cnt.val - 1, by omega⟩
    let blk' : Fin 6 → Fin 1 → BitVec b := fun s =>
      if h : s.val + 1 < 6 then lv.blk ⟨s.val + 1, h⟩ else fun _ => 0
    (⟨cnt', blk'⟩, top)

theorem levelZeroStep_snd {b : ℕ} (op : StackOp (BitVec b)) (lv : Level b 0) :
    (levelZeroStep op lv).2 = lv.blk 0 0 := by cases op <;> rfl

/-- Helper: `toList` of a level-0 block list equals the list of its first `cnt` slot values. -/
private theorem levelZero_toList {b : ℕ} (lv : Level b 0) :
    lv.toList = List.ofFn fun s : Fin lv.cnt.val => lv.blk ⟨s.val, by omega⟩ 0 := by
  have hlen : lv.cnt.val ≤ 6 := by omega
  have htake : (List.finRange 6).take lv.cnt.val =
      List.ofFn fun s : Fin lv.cnt.val => (⟨s.val, by omega⟩ : Fin 6) := by
    apply List.ext_getElem <;> simp [hlen]
  have hsing : ∀ (s : Fin 6), List.ofFn (lv.blk s) = [lv.blk s 0] := fun s => by
    simp [List.ofFn_succ]
  have hfm : ∀ (ls : List (Fin 6)), (ls.flatMap fun s => [lv.blk s 0]) =
      ls.map (lv.blk · 0) := by
    intro ls; induction ls with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  simp only [Level.toList, hsing, htake, hfm, List.map_ofFn]
  rfl

/-- Exact list semantics of `levelZeroStep` when `1 ≤ lv.cnt.val ≤ 5`. -/
theorem levelZeroStep_spec {b : ℕ} (op : StackOp (BitVec b)) (lv : Level b 0)
    (hlo : 1 ≤ lv.cnt.val) (hhi : lv.cnt.val ≤ 5) :
    let (lv', top) := levelZeroStep op lv
    lv'.toList = op.applyList lv.toList ∧
      (lv.toList.head? = some top) ∧
      lv.cnt.val - 1 ≤ lv'.cnt.val ∧ lv'.cnt.val ≤ lv.cnt.val + 1 := by
  have hhead : lv.toList.head? = some (lv.blk 0 0) := by
    rw [levelZero_toList]
    have hpos : 0 < lv.cnt.val := by omega
    rw [List.head?_eq_getElem?, List.getElem?_ofFn]
    simp [hpos]
  cases op with
  | nop =>
    exact ⟨rfl, hhead, by omega, by omega⟩
  | push x =>
    have hlt7 : lv.cnt.val + 1 < 7 := by omega
    refine ⟨?_, hhead, by dsimp [levelZeroStep]; simp [hlt7]; omega,
      by dsimp [levelZeroStep]; simp [hlt7]⟩
    dsimp only [levelZeroStep, StackOp.applyList]
    rw [levelZero_toList, levelZero_toList]
    apply List.ext_getElem
    · simp [hlt7]
    · intro k hk1 hk2
      cases k with
      | zero => simp [hlt7]
      | succ m => simp [hlt7]
  | pop =>
    refine ⟨?_, hhead, by dsimp [levelZeroStep]; omega, by dsimp [levelZeroStep]; omega⟩
    dsimp only [levelZeroStep, StackOp.applyList]
    rw [levelZero_toList, levelZero_toList]
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_ofFn, List.getElem_tail]
      have hlt : k + 1 < 6 := by simp at hk1; omega
      simp [hlt]

/-- Local rebalance of adjacent levels `(lo, hi)` at indices `(i, i + 1)`.
- If `4 ≤ lo.cnt.val`: merge the bottom 2 occupied blocks of `lo` into one block pushed onto slot
  `0` of `hi` (`cnt_lo ↦ cnt_lo - 2`, `cnt_hi ↦ cnt_hi + 1`).
- If `lo.cnt.val ≤ 1` and `1 ≤ hi.cnt.val`: split slot `0` of `hi` into 2 blocks appended to `lo`
  (`cnt_lo ↦ cnt_lo + 2`, `cnt_hi ↦ cnt_hi - 1`).
- Otherwise: leave `(lo, hi)` unchanged. -/
@[expose] def rebalancePair {b i : ℕ} (lo : Level b i) (hi : Level b (i + 1)) :
    Level b i × Level b (i + 1) :=
  if hpush : 4 ≤ lo.cnt.val then
    let k := lo.cnt.val - 2
    let comb : Fin (2 ^ (i + 1)) → BitVec b := fun p =>
      if h : p.val < 2 ^ i then
        lo.blk ⟨k, by omega⟩ ⟨p.val, h⟩
      else
        lo.blk ⟨k + 1, by omega⟩ ⟨p.val - 2 ^ i, by rw [pow_succ'] at p; omega⟩
    let lo' : Level b i := { cnt := ⟨k, by omega⟩, blk := lo.blk }
    let hi' : Level b (i + 1) :=
      { cnt := if h : hi.cnt.val + 1 < 7 then ⟨hi.cnt.val + 1, h⟩ else hi.cnt
        blk := fun s => if s.val = 0 then comb else hi.blk ⟨s.val - 1, by omega⟩ }
    (lo', hi')
  else if hpull : lo.cnt.val ≤ 1 ∧ 1 ≤ hi.cnt.val then
    let leftBlk : Fin (2 ^ i) → BitVec b := fun p =>
      hi.blk 0 ⟨p.val, lt_trans p.isLt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self i))⟩
    let rightBlk : Fin (2 ^ i) → BitVec b := fun p =>
      hi.blk 0 ⟨2 ^ i + p.val, by rw [pow_succ']; omega⟩
    let lo' : Level b i :=
      { cnt := ⟨lo.cnt.val + 2, by omega⟩
        blk := fun s =>
          if s.val = lo.cnt.val then leftBlk
          else if s.val = lo.cnt.val + 1 then rightBlk
          else lo.blk s }
    let hi' : Level b (i + 1) :=
      { cnt := ⟨hi.cnt.val - 1, by omega⟩
        blk := fun s => if h : s.val + 1 < 6 then hi.blk ⟨s.val + 1, h⟩ else fun _ => 0 }
    (lo', hi')
  else
    (lo, hi)

/-- Helper: splitting `List.ofFn f` of length `2 ^ (i + 1)` into two halves of length `2 ^ i`. -/
private theorem ofFn_two_pow_succ_eq_append {b i : ℕ} (f : Fin (2 ^ (i + 1)) → BitVec b) :
    List.ofFn f =
      (List.ofFn fun p : Fin (2 ^ i) =>
        f ⟨p.val, lt_trans p.isLt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self i))⟩) ++
      (List.ofFn fun p : Fin (2 ^ i) =>
        f ⟨2 ^ i + p.val, by rw [pow_succ']; omega⟩) := by
  apply List.ext_getElem
  · simp [pow_succ']; omega
  · intro k hk1 hk2
    simp only [List.getElem_ofFn]
    by_cases hk : k < 2 ^ i
    · rw [List.getElem_append_left (by simp [hk])]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_ofFn, List.getElem_ofFn]
      congr 1; exact Fin.ext (by simp; omega)

/-- Helper: `take (m + 1)` of `finRange 6` splits off `⟨m, _⟩`. -/
private theorem take_finRange_succ {n m : ℕ} (hm : m < n) :
    (List.finRange n).take (m + 1) = (List.finRange n).take m ++ [⟨m, hm⟩] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hm]), List.getElem_finRange,
    Option.toList_some]
  simp

/-- Helper: `flatMap` over the first `m` slots of `Fin 6` for a shifted block function. -/
private theorem flatMap_take_cons_shift {α : Type} {m : ℕ} (hm : m ≤ 5) (f₀ : List α)
    (g : Fin 6 → List α) :
    ((List.finRange 6).take (m + 1)).flatMap
        (fun s => if s.val = 0 then f₀ else g ⟨s.val - 1, by omega⟩) =
      f₀ ++ ((List.finRange 6).take m).flatMap g := by
  have htake : ∀ r ≤ 5,
      ((List.finRange 6).take (r + 1)).flatMap
          (fun s => if s.val = 0 then f₀ else g ⟨s.val - 1, by omega⟩) =
        f₀ ++ ((List.finRange 6).take r).flatMap g := by
    intro r hr
    induction r with
    | zero =>
      have h1 : (List.finRange 6).take 1 = [⟨0, by decide⟩] := by decide
      simp [h1]
    | succ k ih =>
      rw [take_finRange_succ (by omega), List.flatMap_append, List.flatMap_singleton,
        ih (by omega), take_finRange_succ (by omega), List.flatMap_append,
        List.flatMap_singleton, List.append_assoc]
      simp
  exact htake m hm

/-- Helper: `flatMap` over the first `m` slots of `Fin 6` for a left-shifted block function. -/
private theorem flatMap_take_tail_shift {α : Type} {m : ℕ} (hm : m ≤ 5) (g : Fin 6 → List α) :
    g ⟨0, by decide⟩ ++
      ((List.finRange 6).take m).flatMap
        (fun s => if h : s.val + 1 < 6 then g ⟨s.val + 1, h⟩ else []) =
      ((List.finRange 6).take (m + 1)).flatMap g := by
  have htake : ∀ r ≤ 5,
      g ⟨0, by decide⟩ ++
        ((List.finRange 6).take r).flatMap
          (fun s => if h : s.val + 1 < 6 then g ⟨s.val + 1, h⟩ else []) =
        ((List.finRange 6).take (r + 1)).flatMap g := by
    intro r hr
    induction r with
    | zero =>
      have h1 : (List.finRange 6).take 1 = [⟨0, by decide⟩] := by decide
      simp [h1]
    | succ k ih =>
      rw [take_finRange_succ (by omega), List.flatMap_append, List.flatMap_singleton,
        ← List.append_assoc, ih (by omega), take_finRange_succ (n := 6) (m := k + 1) (by omega),
        List.flatMap_append, List.flatMap_singleton]
      simp [show k + 1 < 6 by omega]
  exact htake m hm

/-- Exact preservation of logical list contents and balance bounds under `rebalancePair`. -/
theorem rebalancePair_spec {b i : ℕ} (lo : Level b i) (hi : Level b (i + 1))
    (hlo : lo.cnt.val ≤ 5) (hhi1 : 1 ≤ hi.cnt.val) (hhi5 : hi.cnt.val ≤ 5) :
    let (lo', hi') := rebalancePair lo hi
    lo'.toList ++ hi'.toList = lo.toList ++ hi.toList ∧
      2 ≤ lo'.cnt.val ∧ lo'.cnt.val ≤ 3 ∧
      hi.cnt.val - 1 ≤ hi'.cnt.val ∧ hi'.cnt.val ≤ hi.cnt.val + 1 := by
  by_cases hpush : 4 ≤ lo.cnt.val
  · -- Push down 2 blocks from `lo` to `hi`
    set k := lo.cnt.val - 2
    have hlo_cnt : lo.cnt.val = k + 2 := by omega
    have hhi_lt : hi.cnt.val + 1 < 7 := by omega
    simp only [rebalancePair, hpush, ↓reduceDIte, hhi_lt]
    refine ⟨?_, by omega, by omega, by omega, by omega⟩
    simp only [Level.toList]
    have htake_lo : (List.finRange 6).take lo.cnt.val =
        (List.finRange 6).take k ++ [⟨k, by omega⟩, ⟨k + 1, by omega⟩] := by
      rw [hlo_cnt, take_finRange_succ (by omega), take_finRange_succ (by omega),
        List.append_assoc, List.singleton_append]
    let comb : Fin (2 ^ (i + 1)) → BitVec b := fun p =>
      if h : p.val < 2 ^ i then lo.blk ⟨k, by omega⟩ ⟨p.val, h⟩
      else lo.blk ⟨k + 1, by omega⟩ ⟨p.val - 2 ^ i, by rw [pow_succ'] at p; omega⟩
    have hcomb : List.ofFn comb =
        List.ofFn (lo.blk ⟨k, by omega⟩) ++ List.ofFn (lo.blk ⟨k + 1, by omega⟩) := by
      rw [ofFn_two_pow_succ_eq_append]
      congr 1
      · apply List.ext_getElem <;> simp [comb]
      · apply List.ext_getElem
        · simp
        · intro m hm1 hm2
          have hlt : m < 2 ^ i := by simpa using hm1
          simp [comb]
    have hhi_eq :
        ((List.finRange 6).take (hi.cnt.val + 1)).flatMap
            (fun s => List.ofFn (if s.val = 0 then comb else hi.blk ⟨s.val - 1, by omega⟩)) =
          List.ofFn comb ++ ((List.finRange 6).take hi.cnt.val).flatMap
            (fun s => List.ofFn (hi.blk s)) := by
      have hfn : (fun s : Fin 6 =>
            List.ofFn (if s.val = 0 then comb else hi.blk ⟨s.val - 1, by omega⟩)) =
          (fun s : Fin 6 =>
            if s.val = 0 then List.ofFn comb else List.ofFn (hi.blk ⟨s.val - 1, by omega⟩)) := by
        funext s; split_ifs <;> rfl
      rw [hfn]
      exact flatMap_take_cons_shift hhi5 (List.ofFn comb) (fun s => List.ofFn (hi.blk s))
    change ((List.finRange 6).take k).flatMap (fun s => List.ofFn (lo.blk s)) ++
        ((List.finRange 6).take (hi.cnt.val + 1)).flatMap
          (fun s => List.ofFn (if s.val = 0 then comb else hi.blk ⟨s.val - 1, by omega⟩)) =
      ((List.finRange 6).take lo.cnt.val).flatMap (fun s => List.ofFn (lo.blk s)) ++
        ((List.finRange 6).take hi.cnt.val).flatMap (fun s => List.ofFn (hi.blk s))
    rw [hhi_eq, htake_lo, List.flatMap_append, List.flatMap_cons, List.flatMap_singleton,
      hcomb]
    simp only [List.append_assoc]
  · by_cases hpull : lo.cnt.val ≤ 1 ∧ 1 ≤ hi.cnt.val
    · -- Pull up 1 block from `hi` to `lo`
      have hlo1 : lo.cnt.val ≤ 1 := hpull.1
      simp only [rebalancePair, hpush, hpull, and_self, ↓reduceDIte]
      refine ⟨?_, by omega, by omega, by omega, by omega⟩
      simp only [Level.toList]
      let leftBlk : Fin (2 ^ i) → BitVec b := fun p =>
        hi.blk 0 ⟨p.val, lt_trans p.isLt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self i))⟩
      let rightBlk : Fin (2 ^ i) → BitVec b := fun p =>
        hi.blk 0 ⟨2 ^ i + p.val, by rw [pow_succ']; omega⟩
      have hsplit : List.ofFn (hi.blk 0) = List.ofFn leftBlk ++ List.ofFn rightBlk :=
        ofFn_two_pow_succ_eq_append (hi.blk 0)
      have hlo'_eq :
          ((List.finRange 6).take (lo.cnt.val + 2)).flatMap
              (fun s => List.ofFn (if s.val = lo.cnt.val then leftBlk
                else if s.val = lo.cnt.val + 1 then rightBlk else lo.blk s)) =
            ((List.finRange 6).take lo.cnt.val).flatMap (fun s => List.ofFn (lo.blk s)) ++
              (List.ofFn leftBlk ++ List.ofFn rightBlk) := by
        rw [take_finRange_succ (by omega), take_finRange_succ (by omega),
          List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.flatMap_singleton,
          List.append_assoc]
        congr 1
        · refine List.flatMap_congr fun s hs => ?_
          have hslt : s.val < lo.cnt.val := by
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hs
            simp only [List.length_take, List.length_finRange] at hidx
            simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast]
            omega
          simp [show s.val ≠ lo.cnt.val by omega, show s.val ≠ lo.cnt.val + 1 by omega]
        · simp
      have hhi_eq :
          List.ofFn (hi.blk 0) ++
            ((List.finRange 6).take (hi.cnt.val - 1)).flatMap
              (fun s => List.ofFn (if h : s.val + 1 < 6 then hi.blk ⟨s.val +
                1, h⟩ else fun _ => 0)) =
            ((List.finRange 6).take hi.cnt.val).flatMap (fun s => List.ofFn (hi.blk s)) := by
        have hsub : hi.cnt.val - 1 + 1 = hi.cnt.val := by omega
        have hfn : ∀ s ∈ (List.finRange 6).take (hi.cnt.val - 1),
            List.ofFn (if h : s.val + 1 < 6 then hi.blk ⟨s.val + 1, h⟩ else fun _ => 0) =
              if h : s.val + 1 < 6 then List.ofFn (hi.blk ⟨s.val + 1, h⟩) else [] := by
          intro s hs
          have hslt : s.val < hi.cnt.val - 1 := by
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hs
            simp only [List.length_take, List.length_finRange] at hidx
            simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast]; omega
          simp [show s.val + 1 < 6 by omega]
        rw [List.flatMap_congr hfn]
        simpa [hsub] using flatMap_take_tail_shift (m := hi.cnt.val - 1) (by omega)
          (fun s => List.ofFn (hi.blk s))
      rw [hlo'_eq, List.append_assoc, ← hsplit, hhi_eq]
    · -- Already balanced (`2 ≤ lo.cnt.val ≤ 3`)
      simp only [rebalancePair, hpush, hpull, ↓reduceDIte]
      exact ⟨trivial, by omega, by omega, by omega, by omega⟩

/-! ### Full `L`-level oblivious rebalance sweep and `Balanced` invariant -/

/-- Update levels `(i, i + 1)` of `S` in place by `rebalancePair (S i) (S (i + 1))`. -/
@[expose] def LevelStack.rebalanceAt {b L : ℕ} (i : ℕ) (hi : i + 1 < L) (S : LevelStack b L) :
    LevelStack b L :=
  let pair := rebalancePair (S ⟨i, by omega⟩ : Level b i) (S ⟨i + 1, hi⟩ : Level b (i + 1))
  fun j =>
    if h0 : j.val = i then h0 ▸ pair.1
    else if h1 : j.val = i + 1 then h1 ▸ pair.2
    else S j

/-- Oblivious sweep over levels `0, 1, …, m - 1`: rebalance `(i, i + 1)` iff `2 ^ i ∣ t`. -/
@[expose] def LevelStack.sweep {b L : ℕ} (t : ℕ) : (m : ℕ) → m < L → LevelStack b L → LevelStack b L
  | 0, _, S => S
  | m + 1, hm, S =>
    let S₁ := S.sweep t m (by omega)
    if 2 ^ m ∣ t then S₁.rebalanceAt m hm else S₁

/-- One full oblivious step of a `LevelStack b L` at 1-indexed time `t ≥ 1` (`L ≥ 2`). -/
@[expose] def LevelStack.step {b L : ℕ} (hL : 2 ≤ L) (t : ℕ) (op : StackOp (BitVec b))
    (S : LevelStack b L) : LevelStack b L × BitVec b :=
  let (lv0', top) := levelZeroStep op (S ⟨0, by omega⟩)
  let S₀ : LevelStack b L := fun j => if h0 : j.val = 0 then h0 ▸ lv0' else S j
  (S₀.sweep t (L - 1) (by omega), top)

theorem LevelStack.step_snd {b L : ℕ} (hL : 2 ≤ L) (t : ℕ) (op : StackOp (BitVec b))
    (S : LevelStack b L) : (S.step hL t op).2 = (levelZeroStep op (S ⟨0, by omega⟩)).2 := rfl

/-- Balance invariant after `t` oblivious steps (`t < 2 ^ (L - 1)`):
at every level `i`, `cnt i ∈ [2, 3]` if `i = 0` or `t % 2 ^ i < 2 ^ (i - 1)`, and
`cnt i ∈ [1, 4]` otherwise. -/
@[expose] def LevelStack.Balanced {b L : ℕ} (t : ℕ) (S : LevelStack b L) : Prop :=
  ∀ i : Fin L,
    if i.val = 0 ∨ t % 2 ^ i.val < 2 ^ (i.val - 1) then
      2 ≤ (S i).cnt.val ∧ (S i).cnt.val ≤ 3
    else
      1 ≤ (S i).cnt.val ∧ (S i).cnt.val ≤ 4

/-- `LevelStack.init` satisfies `Balanced 0`. -/
theorem LevelStack.balanced_init {b L : ℕ} (initVal : ℕ → BitVec b) :
    (LevelStack.init (L := L) initVal).Balanced 0 := by
  intro i
  split_ifs <;> simp [LevelStack.init]

/-- Helper: `rebalanceAt i` preserves `LevelStack.toList` whenever level `i` has `cnt ≤ 5` and
level `i + 1` has `1 ≤ cnt ≤ 5`. -/
private theorem LevelStack.toList_rebalanceAt {b L : ℕ} {i : ℕ} (hi : i + 1 < L)
    (S : LevelStack b L)
    (hlo : (S ⟨i, by omega⟩).cnt.val ≤ 5)
    (hhi1 : 1 ≤ (S ⟨i + 1, hi⟩).cnt.val)
    (hhi5 : (S ⟨i + 1, hi⟩).cnt.val ≤ 5) :
    (S.rebalanceAt i hi).toList = S.toList := by
  have hspec := rebalancePair_spec (S ⟨i, by omega⟩) (S ⟨i + 1, hi⟩) hlo hhi1 hhi5
  have hsplit : List.finRange L =
      (List.finRange L).take i ++ [⟨i, by omega⟩, ⟨i + 1, hi⟩] ++ (List.finRange L).drop (i +
        2) := by
    have h1 := List.take_append_drop i (List.finRange L)
    have h2 : (List.finRange L).drop i =
        ⟨i, by omega⟩ :: ⟨i + 1, hi⟩ :: (List.finRange L).drop (i + 2) := by
      rw [List.drop_eq_getElem_cons (by simp; omega),
        List.drop_eq_getElem_cons (by simp; omega)]
      simp
    rw [h2] at h1
    simpa [List.append_assoc] using h1.symm
  simp only [LevelStack.toList]
  rw [hsplit]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hpref :
      ((List.finRange L).take i).flatMap (fun j => (S.rebalanceAt i hi j).toList) =
        ((List.finRange L).take i).flatMap (fun j => (S j).toList) := by
    refine List.flatMap_congr fun j hj => ?_
    have hjlt : j.val < i := by
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hj
      simp only [List.length_take, List.length_finRange] at hidx
      simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast]; omega
    have h1 : j.val ≠ i := by omega
    have h2 : j.val ≠ i + 1 := by omega
    simp only [LevelStack.rebalanceAt, h1, h2, ↓reduceDIte]
  have hsuff :
      ((List.finRange L).drop (i + 2)).flatMap (fun j => (S.rebalanceAt i hi j).toList) =
        ((List.finRange L).drop (i + 2)).flatMap (fun j => (S j).toList) := by
    refine List.flatMap_congr fun j hj => ?_
    have hjge : i + 2 ≤ j.val := by
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hj
      simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast]; omega
    have h1 : j.val ≠ i := by omega
    have h2 : j.val ≠ i + 1 := by omega
    simp only [LevelStack.rebalanceAt, h1, h2, ↓reduceDIte]
  have hmid :
      (S.rebalanceAt i hi ⟨i, by omega⟩).toList ++ (S.rebalanceAt i hi ⟨i + 1, hi⟩).toList =
        (S ⟨i, by omega⟩).toList ++ (S ⟨i + 1, hi⟩).toList := by
    simp only [LevelStack.rebalanceAt, ↓reduceDIte, show i + 1 ≠ i by omega]
    exact hspec.1
  rw [hpref, hsuff, hmid]

/-- Exact modular arithmetic transition for one step `t ↦ t + 1` in `LevelStack.step`. -/
theorem LevelStack.step_spec {b L : ℕ} (hL : 2 ≤ L) {t : ℕ} (ht : t + 1 < 2 ^ (L - 1))
    (op : StackOp (BitVec b)) (S : LevelStack b L) (hbal : S.Balanced t) :
    let (S', top) := S.step hL (t + 1) op
    S'.toList = op.applyList S.toList ∧
      (S.toList.head? = some top) ∧
      S'.Balanced (t + 1) := by
  have h0 := hbal ⟨0, by omega⟩
  simp only [true_or, ↓reduceIte] at h0
  have hstep0 := levelZeroStep_spec op (S ⟨0, by omega⟩) (by omega) (by omega)
  let lv0' := (levelZeroStep op (S ⟨0, by omega⟩)).1
  let top := (levelZeroStep op (S ⟨0, by omega⟩)).2
  let S₀ : LevelStack b L := fun j => if h : j.val = 0 then h ▸ lv0' else S j
  have hS0_toList : S₀.toList = op.applyList S.toList ∧ S.toList.head? = some top := by
    have hfr : List.finRange L = ⟨0, by omega⟩ :: (List.finRange L).tail := by
      cases h : List.finRange L with
      | nil =>
        have := congrArg List.length h
        simp at this; omega
      | cons a tl =>
        have ha : a = ⟨0, by omega⟩ := by
          have h0' := congrArg (·[0]?) h
          rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_finRange] at h0'
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h0'
          exact h0'.symm
        rw [ha]; rfl
    have htail_eq : (List.finRange L).tail.flatMap (fun j => (S₀ j).toList) =
        (List.finRange L).tail.flatMap (fun j => (S j).toList) := by
      refine List.flatMap_congr fun j hj => ?_
      have hjne : j.val ≠ 0 := by
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hj
        simp only [List.getElem_tail, List.getElem_finRange, Fin.val_cast]; omega
      simp [S₀, hjne]
    have hS0_0 : S₀ ⟨0, by omega⟩ = lv0' := by simp [S₀]
    have hne : (S ⟨0, by omega⟩).toList ≠ [] := by
      intro hnil; rw [hnil] at hstep0; simp at hstep0
    simp only [LevelStack.toList]
    rw [hfr, List.flatMap_cons, List.flatMap_cons, htail_eq, hS0_0]
    constructor
    · have h1 : lv0'.toList = op.applyList (S ⟨0, by omega⟩).toList := hstep0.1
      rw [h1]
      cases op with
      | nop => rfl
      | push x => rfl
      | pop =>
        simp only [StackOp.applyList]
        cases hl : (S ⟨0, by omega⟩).toList with
        | nil => exact absurd hl hne
        | cons a tl => simp
    · cases hl : (S ⟨0, by omega⟩).toList with
      | nil => exact absurd hl hne
      | cons a tl =>
        have htop : (S ⟨0, by omega⟩).toList.head? = some top := hstep0.2.1
        rw [hl] at htop
        simpa [hl] using htop
  -- Invariant after sweeping levels `0, …, m - 1` (`0 ≤ m ≤ L - 1`):
  have hsweep : ∀ m (hm : m ≤ L - 1),
      let Sm := S₀.sweep (t + 1) m (by omega)
      Sm.toList = S₀.toList ∧
      (∀ j : Fin L, j.val < m →
        if j.val = 0 ∨ (t + 1) % 2 ^ j.val < 2 ^ (j.val - 1) then
          2 ≤ (Sm j).cnt.val ∧ (Sm j).cnt.val ≤ 3
        else
          1 ≤ (Sm j).cnt.val ∧ (Sm j).cnt.val ≤ 4) ∧
      (∀ j : Fin L, j.val = m →
        if 2 ^ m ∣ t + 1 then (Sm j).cnt.val ≤ 5
        else if j.val = 0 ∨ (t + 1) % 2 ^ j.val < 2 ^ (j.val - 1) then
          2 ≤ (Sm j).cnt.val ∧ (Sm j).cnt.val ≤ 3
        else
          1 ≤ (Sm j).cnt.val ∧ (Sm j).cnt.val ≤ 4) ∧
      (∀ j : Fin L, m < j.val → Sm j = S j) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨rfl, fun j hj => absurd hj (by omega), fun j hj => ?_, fun j hj => ?_⟩
      · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
        rw [hj0]
        simp only [LevelStack.sweep, pow_zero, one_dvd, ↓reduceIte, S₀, ↓reduceDIte]
        have hle : lv0'.cnt.val ≤ (S ⟨0, by omega⟩).cnt.val + 1 := hstep0.2.2.2
        omega
      · simp [LevelStack.sweep, S₀, show j.val ≠ 0 by omega]
    | succ r ih =>
      obtain ⟨htoL, hlt, heq, hgt⟩ := ih (by omega)
      set Sr := S₀.sweep (t + 1) r (by omega)
      have hSr_r1 : Sr ⟨r + 1, by omega⟩ = S ⟨r + 1, by omega⟩ := hgt ⟨r + 1, by omega⟩ (by simp)
      -- Analyze whether `2 ^ r ∣ t + 1`
      by_cases hdiv : 2 ^ r ∣ t + 1
      · -- Rebalance `(r, r + 1)` fires!
        have hr_le5 : (Sr ⟨r, by omega⟩).cnt.val ≤ 5 := by
          have := heq ⟨r, by omega⟩ rfl
          simpa [hdiv] using this
        -- Show `1 ≤ cnt (r + 1) ≤ 4` BEFORE rebalancing (from `S.Balanced t`)!
        have hbal_r1 := hbal ⟨r + 1, by omega⟩
        have hr1_bounds : 1 ≤ (Sr ⟨r + 1, by omega⟩).cnt.val ∧
            (Sr ⟨r + 1, by omega⟩).cnt.val ≤ 4 := by
          rw [hSr_r1]
          split_ifs at hbal_r1 <;> omega
        have hpair := rebalancePair_spec (Sr ⟨r, by omega⟩) (Sr ⟨r + 1, by omega⟩)
          hr_le5 hr1_bounds.1 (by omega)
        have htoL' : (Sr.rebalanceAt r (by omega)).toList = S₀.toList :=
          (Sr.toList_rebalanceAt (by omega) hr_le5 hr1_bounds.1 (by omega)).trans htoL
        have hstep_eq : S₀.sweep (t + 1) (r + 1) (by omega) = Sr.rebalanceAt r (by omega) := by
          simp [LevelStack.sweep, Sr, hdiv]
        rw [hstep_eq]
        refine ⟨htoL', ?_, ?_, ?_⟩
        · intro j hj
          by_cases hjr : j.val = r
          · have hjeq : j = ⟨r, by omega⟩ := Fin.ext hjr
            rw [hjeq]
            have hcnt : (Sr.rebalanceAt r (by omega) ⟨r, by omega⟩).cnt.val =
                (rebalancePair (Sr ⟨r, by omega⟩) (Sr ⟨r + 1, by omega⟩)).1.cnt.val := by
              simp [LevelStack.rebalanceAt]
            rw [hcnt]
            split_ifs <;> omega
          · have hne1 : j.val ≠ r + 1 := by omega
            have hsame : Sr.rebalanceAt r (by omega) j = Sr j := by
              simp only [LevelStack.rebalanceAt, hjr, hne1, ↓reduceDIte]
            rw [hsame]
            exact hlt j (by omega)
        · intro j hj
          have hjeq : j = ⟨r + 1, by omega⟩ := Fin.ext hj
          rw [hjeq]
          have hcnt : (Sr.rebalanceAt r (by omega) ⟨r + 1, by omega⟩).cnt.val =
              (rebalancePair (Sr ⟨r, by omega⟩) (Sr ⟨r + 1, by omega⟩)).2.cnt.val := by
            simp [LevelStack.rebalanceAt]
          rw [hcnt]
          by_cases hdiv1 : 2 ^ (r + 1) ∣ t + 1
          · simp only [hdiv1, ↓reduceIte]
            omega
          · have hmod_t1 : (t + 1) % 2 ^ (r + 1) = 2 ^ r := by
              obtain ⟨q, hq⟩ := hdiv
              have hqodd : q % 2 = 1 := by
                rcases Nat.mod_two_eq_zero_or_one q with h0' | h1'
                · exfalso; apply hdiv1
                  refine ⟨q / 2, ?_⟩
                  rw [hq, pow_succ, mul_assoc, show 2 * (q / 2) = q by omega]
                · exact h1'
              rw [hq, pow_succ, Nat.mul_mod_mul_left, hqodd, mul_one]
            have hmod_t : t % 2 ^ (r + 1) < 2 ^ r := by
              have hpos : 0 < 2 ^ r := by positivity
              have hlt1 : 2 ^ r < 2 ^ (r + 1) :=
                Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self r)
              have h1lt : 1 < 2 ^ (r + 1) := Nat.one_lt_pow (Nat.succ_ne_zero r) (by norm_num)
              have : (t + 1) % 2 ^ (r + 1) = (t % 2 ^ (r + 1) + 1) % 2 ^ (r + 1) := by
                rw [Nat.add_mod, Nat.mod_eq_of_lt h1lt]
              have hlt2 : t % 2 ^ (r + 1) < 2 ^ (r + 1) := Nat.mod_lt _ (by positivity)
              rw [hmod_t1] at this
              by_cases hwrap : t % 2 ^ (r + 1) + 1 = 2 ^ (r + 1)
              · rw [hwrap, Nat.mod_self] at this; omega
              · have hlt3 : t % 2 ^ (r + 1) + 1 < 2 ^ (r + 1) := by omega
                rw [Nat.mod_eq_of_lt hlt3] at this; omega
            have hbal_prev : 2 ≤ (Sr ⟨r + 1, by omega⟩).cnt.val ∧
                (Sr ⟨r + 1, by omega⟩).cnt.val ≤ 3 := by
              rw [hSr_r1]
              simpa [hmod_t] using hbal_r1
            simp only [hdiv1, ↓reduceIte, Nat.add_sub_cancel, hmod_t1, lt_self_iff_false,
              Nat.add_eq_zero_iff, one_ne_zero, and_false, or_self]
            omega
        · intro j hj
          have h1 : j.val ≠ r := by omega
          have h2 : j.val ≠ r + 1 := by omega
          simp only [LevelStack.rebalanceAt, h1, h2, ↓reduceDIte]
          exact hgt j (by omega)
      · -- Rebalance `(r, r + 1)` does not fire (`¬ 2 ^ r ∣ t + 1`, hence `¬ 2 ^ (r + 1) ∣ t + 1`)
        have hstep_eq : S₀.sweep (t + 1) (r + 1) (by omega) = Sr := by
          simp [LevelStack.sweep, Sr, hdiv]
        rw [hstep_eq]
        have hndiv1 : ¬ (2 ^ (r + 1) ∣ t + 1) := fun h =>
          hdiv (dvd_trans (pow_dvd_pow 2 (Nat.le_succ r)) h)
        have hhalf_iff : (t + 1) % 2 ^ (r + 1) < 2 ^ r ↔ t % 2 ^ (r + 1) < 2 ^ r := by
          have hmod_r_ne : (t + 1) % 2 ^ r ≠ 0 := fun h => hdiv (Nat.dvd_of_mod_eq_zero h)
          have hmod_r1_ne0 : (t + 1) % 2 ^ (r + 1) ≠ 0 := fun h => hndiv1 (Nat.dvd_of_mod_eq_zero h)
          have hmod_r1_ne : (t + 1) % 2 ^ (r + 1) ≠ 2 ^ r := by
            intro h
            apply hmod_r_ne
            have h1 : (t + 1) % 2 ^ r = ((t + 1) % 2 ^ (r + 1)) % 2 ^ r := by
              rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ r))]
            rw [h1, h, Nat.mod_self]
          have hlt2 : t % 2 ^ (r + 1) < 2 ^ (r + 1) := Nat.mod_lt _ (by positivity)
          have h1lt : 1 < 2 ^ (r + 1) := Nat.one_lt_pow (Nat.succ_ne_zero r) (by norm_num)
          have hstep_mod : (t + 1) % 2 ^ (r + 1) = (t % 2 ^ (r + 1) + 1) % 2 ^ (r + 1) := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt h1lt]
          by_cases hwrap : t % 2 ^ (r + 1) + 1 = 2 ^ (r + 1)
          · rw [hwrap, Nat.mod_self] at hstep_mod
            exact absurd hstep_mod hmod_r1_ne0
          · have hlt3 : t % 2 ^ (r + 1) + 1 < 2 ^ (r + 1) := by omega
            rw [Nat.mod_eq_of_lt hlt3] at hstep_mod
            omega
        refine ⟨htoL, ?_, ?_, fun j hj => hgt j (by omega)⟩
        · intro j hj
          by_cases hjr : j.val = r
          · have hjeq : j = ⟨r, by omega⟩ := Fin.ext hjr
            rw [hjeq]
            have := heq ⟨r, by omega⟩ rfl
            simpa [hdiv] using this
          · exact hlt j (by omega)
        · intro j hj
          have hjeq : j = ⟨r + 1, by omega⟩ := Fin.ext hj
          rw [hjeq]
          have hbal_r1 := hbal ⟨r + 1, by omega⟩
          rw [hSr_r1]
          simp only [hndiv1, ↓reduceIte, Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, false_or] at hbal_r1 ⊢
          simpa only [hhalf_iff] using hbal_r1
  obtain ⟨htoL, hlt, heq, _⟩ := hsweep (L - 1) le_rfl
  refine ⟨htoL.trans hS0_toList.1, hS0_toList.2, fun j => ?_⟩
  by_cases hj : j.val < L - 1
  · exact hlt j hj
  · have hjeq : j.val = L - 1 := by omega
    have hndiv : ¬ (2 ^ (L - 1) ∣ t + 1) := by
      intro h
      have hle := Nat.le_of_dvd (Nat.succ_pos t) h
      omega
    have := heq j hjeq
    simp only [hndiv, ↓reduceIte] at this
    exact this

/-! ### De Morgan circuit synthesis of `LevelStack` steps (`O(b * L * T)` total gates) -/

/-- The wire set representing all bits of a `Level b i` parameterized by an input `x : BitString n`:
3 bits for `cnt.val` plus `6 * 2 ^ i * b` bits for `blk`. -/
@[expose] def levelWires {n b i : ℕ} (lv : BitString n → Level b i) : Set (BooleanFunction n) :=
  (Set.range fun c : Fin 3 => fun x => (lv x).cnt.val.testBit c.val) ∪
  (Set.range fun t : Fin 6 × Fin (2 ^ i) × Fin b =>
    fun x => ((lv x).blk t.1 t.2.1).getLsbD t.2.2.val)

/-- The wire set representing all bits of a `LevelStack b L`. -/
@[expose] def stackWires {n b L : ℕ} (S : BitString n → LevelStack b L) :
    Set (BooleanFunction n) :=
  ⋃ i : Fin L, levelWires (fun x => S x i)

/-- The 2-bit encoding of a `StackOp (BitVec b)` tag (`00 = nop`, `01 = push`, `10 = pop`)
together with the `b` bits of the pushed payload. -/
@[expose] def opWires {n b : ℕ} (op : BitString n → StackOp (BitVec b)) :
    Set (BooleanFunction n) :=
  {fun x => match op x with | .push _ => true | _ => false,
   fun x => match op x with | .pop => true | _ => false} ∪
  (Set.range fun q : Fin b => fun x =>
    match op x with | .push v => v.getLsbD q.val | _ => false)

/-- Helper: synthesize ANY Boolean function `h : BitString n → Bool` that factors through `m`
available wires `w : Fin m → BooleanFunction n` in `2 ^ m * (2 * m + 2) + 1` De Morgan gates. -/
theorem synthesis_of_factors {n m : ℕ} {s : Set (BooleanFunction n)}
    (w : Fin m → BooleanFunction n) (hw : ∀ j, w j ∈ s) (φ : BitString m → Bool) :
    Synthesis interpretation s {fun x => φ (fun j => w j x)} (2 ^ m * (2 * m + 2) + 1) := by
  let D : List (List (BooleanFunction n × Bool)) :=
    ((Finset.univ : Finset (BitString m)).toList.filter (fun v => φ v = true)).map fun v =>
      (List.finRange m).map fun j => (w j, v j)
  have hD_len : D.length ≤ 2 ^ m := by
    calc D.length ≤ (Finset.univ : Finset (BitString m)).toList.length := by
          simp only [D, List.length_map]; exact List.length_filter_le _ _
      _ = Fintype.card (BitString m) := by simp
      _ = 2 ^ m := by simp
  have hD_w : ∀ c ∈ D, c.length ≤ m := by
    intro c hc; simp only [D, List.mem_map] at hc
    rcases hc with ⟨v, _, rfl⟩; simp
  have hD_mem : ∀ c ∈ D, ∀ l ∈ c, l.1 ∈ s := by
    intro c hc l hl
    simp only [D, List.mem_map] at hc
    rcases hc with ⟨v, _, rfl⟩
    simp only [List.mem_map] at hl
    rcases hl with ⟨j, _, rfl⟩
    exact hw j
  have hsyn := Synthesis.any_all_literal (s := s) hD_w hD_mem
  refine (Synthesis.congr_iff hsyn fun x => ?_).mono Set.Subset.rfl Set.Subset.rfl
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hD_len) 1)
  simp only [D, List.any_map, List.any_eq_true, List.mem_filter, Finset.mem_toList,
    Finset.mem_univ, true_and, decide_eq_true_eq, Function.comp_apply, List.all_map,
    List.all_eq_true, List.mem_finRange, forall_true_left]
  constructor
  · rintro ⟨v, hv, hxv⟩
    have heq : (fun j => w j x) = v := funext hxv
    rwa [heq]
  · intro hx
    exact ⟨fun j => w j x, hx, fun _ => rfl⟩

/-- Helper: 3-bit test `BitVec` extraction from `Fin 7`. -/
private def decodeFin7 (b0 b1 b2 : Bool) : Fin 7 :=
  let v := b0.toNat + 2 * b1.toNat + 4 * b2.toNat
  if h : v < 7 then ⟨v, h⟩ else ⟨0, by decide⟩

private theorem decodeFin7_testBit (k : Fin 7) :
    decodeFin7 (k.val.testBit 0) (k.val.testBit 1) (k.val.testBit 2) = k := by
  fin_cases k <;> decide

/-- Synthesis of `levelZeroStep` in `O(b)` De Morgan gates (constant independent of `L` and `T`). -/
theorem synthesis_levelZeroStep {n b : ℕ} {s : Set (BooleanFunction n)}
    (op : BitString n → StackOp (BitVec b)) (lv : BitString n → Level b 0)
    (hop : opWires op ⊆ s) (hlv : levelWires lv ⊆ s) :
    Synthesis interpretation s
      (levelWires (fun x => (levelZeroStep (op x) (lv x)).1) ∪
        wordWires (fun x => (levelZeroStep (op x) (lv x)).2))
      (1500 + 48 * b) := by
  have hpush_mem : (fun x => match op x with | .push _ => true | _ => false) ∈ s :=
    hop (Or.inl (Set.mem_insert _ _))
  have hpop_mem : (fun x => match op x with | .pop => true | _ => false) ∈ s :=
    hop (Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hval_mem : ∀ q : Fin b, (fun x =>
      match op x with | .push v => v.getLsbD q.val | _ => false) ∈ s :=
    fun q => hop (Or.inr ⟨q, rfl⟩)
  have hcnt_mem : ∀ c : Fin 3, (fun x => (lv x).cnt.val.testBit c.val) ∈ s :=
    fun c => hlv (Or.inl ⟨c, rfl⟩)
  have hblk_mem : ∀ (sl : Fin 6) (q : Fin b),
      (fun x => ((lv x).blk sl 0).getLsbD q.val) ∈ s :=
    fun sl q => hlv (Or.inr ⟨(sl, 0, q), rfl⟩)
  -- 1. Synthesize the 3 bits of `cnt'` from `(isPush, isPop, cntBit 0..2)` (5 wires!)
  let w5 : Fin 5 → BooleanFunction n := fun
    | ⟨0, _⟩ => fun x => match op x with | .push _ => true | _ => false
    | ⟨1, _⟩ => fun x => match op x with | .pop => true | _ => false
    | ⟨2, _⟩ => fun x => (lv x).cnt.val.testBit 0
    | ⟨3, _⟩ => fun x => (lv x).cnt.val.testBit 1
    | ⟨4, _⟩ => fun x => (lv x).cnt.val.testBit 2
  have hw5 : ∀ j, w5 j ∈ s := fun j => by
    fin_cases j
    · exact hpush_mem
    · exact hpop_mem
    · exact hcnt_mem 0
    · exact hcnt_mem 1
    · exact hcnt_mem 2
  let cntFn (c : Fin 3) (v : BitString 5) : Bool :=
    let k := decodeFin7 (v 2) (v 3) (v 4)
    let k' : ℕ :=
      if v 0 then (if k.val + 1 < 7 then k.val + 1 else k.val)
      else if v 1 then k.val - 1
      else k.val
    k'.testBit c.val
  have hcnt_syn : Synthesis interpretation s
      (Set.range fun c : Fin 3 => fun x => (levelZeroStep (op x) (lv x)).1.cnt.val.testBit c.val)
      (3 * (2 ^ 5 * (2 * 5 + 2) + 1)) := by
    refine (Synthesis.family (I := interpretation) (s := s)
      (fun c : Fin 3 => fun x => (levelZeroStep (op x) (lv x)).1.cnt.val.testBit c.val)
      (fun _ => 2 ^ 5 * (2 * 5 + 2) + 1) fun c => ?_).mono Set.Subset.rfl Set.Subset.rfl (by simp)
    convert synthesis_of_factors w5 hw5 (cntFn c) using 2
    funext x
    simp only [cntFn, w5, decodeFin7_testBit]
    cases op x <;> simp [levelZeroStep]
    split_ifs <;> rfl
  -- 2. Synthesize `false` constant (1 gate) + each output block bit via 2 muxes (8 gates per bit!)
  have hblk_syn : Synthesis interpretation s
      (Set.range fun t : Fin 6 × Fin (2 ^ 0) × Fin b =>
        fun x => ((levelZeroStep (op x) (lv x)).1.blk t.1 t.2.1).getLsbD t.2.2.val)
      (1 + 6 * b * 8) := by
    have hconst := Synthesis.const (n := n) (s := s) false
    have hfam := Synthesis.family (I := interpretation) (s := s ∪ {fun _ => false})
      (fun t : Fin 6 × Fin (2 ^ 0) × Fin b =>
        fun x => ((levelZeroStep (op x) (lv x)).1.blk t.1 t.2.1).getLsbD t.2.2.val)
      (fun _ => 8) fun ⟨sl, p, q⟩ => by
        have hp : p = 0 := Fin.eq_zero p
        subst hp
        let pushSrc : BooleanFunction n :=
          if sl.val = 0 then fun x => match op x with | .push v => v.getLsbD q.val | _ => false
          else fun x => ((lv x).blk ⟨sl.val - 1, by omega⟩ 0).getLsbD q.val
        let popSrc : BooleanFunction n :=
          if h : sl.val + 1 < 6 then fun x => ((lv x).blk ⟨sl.val + 1, h⟩ 0).getLsbD q.val
          else fun _ => false
        have hps_mem : pushSrc ∈ s ∪ {fun _ => false} := by
          dsimp only [pushSrc]; split_ifs
          · exact Or.inl (hval_mem q)
          · exact Or.inl (hblk_mem _ q)
        have hpo_mem : popSrc ∈ s ∪ {fun _ => false} := by
          dsimp only [popSrc]; split_ifs
          · exact Or.inl (hblk_mem _ q)
          · exact Or.inr rfl
        have hstay_mem : (fun x => ((lv x).blk sl 0).getLsbD q.val) ∈ s ∪ {fun _ => false} :=
          Or.inl (hblk_mem sl q)
        have hm1 := Synthesis.mux (Or.inl hpop_mem) hpo_mem hstay_mem
        have hm2 := Synthesis.mux (s := (s ∪ {fun _ => false}) ∪
          {fun x => if (match op x with | .pop => true | _ => false) then popSrc x
            else ((lv x).blk sl 0).getLsbD q.val})
          (Or.inl (Or.inl hpush_mem)) (Or.inl hps_mem) (Or.inr rfl)
        have hcomb := hm1.trans hm2
        refine hcomb.mono Set.Subset.rfl ?_ (by omega)
        rw [Set.singleton_subset_iff]
        have heq : (fun x => ((levelZeroStep (op x) (lv x)).1.blk sl 0).getLsbD q.val) =
            (fun x => if (match op x with | .push _ => true | _ => false) then pushSrc x
              else if (match op x with | .pop => true | _ => false) then popSrc x
              else ((lv x).blk sl 0).getLsbD q.val) := by
          funext x
          cases hopx : op x with
          | nop => simp [levelZeroStep]
          | push v =>
            by_cases hsl : sl = 0 <;> simp [levelZeroStep, pushSrc, hopx, hsl]
          | pop => simp [levelZeroStep, popSrc]; split_ifs <;> simp
        rw [heq]; exact Set.mem_singleton _
    exact (hconst.trans hfam).mono Set.Subset.rfl Set.Subset.rfl
      (by simp [Fintype.card_prod])
  -- 3. `top` bits are already in `s` (`wordWires top ⊆ s`, cost 0!)
  have htop_sub : wordWires (fun x => (levelZeroStep (op x) (lv x)).2) ⊆ s := by
    rintro _ ⟨q, rfl⟩
    dsimp only
    have heq : (fun x => (levelZeroStep (op x) (lv x)).2.getLsbD q.val) =
        fun x => ((lv x).blk 0 0).getLsbD q.val := by
      funext x; cases op x <;> rfl
    rw [heq]; exact hblk_mem 0 q
  have htot := (hcnt_syn.union hblk_syn).union (Synthesis.of_subset htop_sub)
  refine htot.mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Synthesis of `rebalancePair (lo x) (hi x)` at level `(i, i + 1)` in at most
`5000 + 288 * b * 2 ^ i` De Morgan gates (strictly linear in `b * 2 ^ i`!). -/
theorem synthesis_rebalancePair {n b i : ℕ} {s : Set (BooleanFunction n)}
    (lo : BitString n → Level b i) (hi : BitString n → Level b (i + 1))
    (hlo : levelWires lo ⊆ s) (hhi : levelWires hi ⊆ s) :
    Synthesis interpretation s
      (levelWires (fun x => (rebalancePair (lo x) (hi x)).1) ∪
        levelWires (fun x => (rebalancePair (lo x) (hi x)).2))
      (9000 + 300 * b * 2 ^ i) := by
  -- 1. Synthesize the 6 new count bits + 4 control flags (`isPush`, `isPull`, `isFour`, `isZero`)
  --    from the 6 current count bits `(lo.cnt, hi.cnt)` (each uses `≤ 2^6 * 14 + 1 = 897` gates).
  let w6 : Fin 6 → BooleanFunction n := fun
    | ⟨0, _⟩ => fun x => (lo x).cnt.val.testBit 0
    | ⟨1, _⟩ => fun x => (lo x).cnt.val.testBit 1
    | ⟨2, _⟩ => fun x => (lo x).cnt.val.testBit 2
    | ⟨3, _⟩ => fun x => (hi x).cnt.val.testBit 0
    | ⟨4, _⟩ => fun x => (hi x).cnt.val.testBit 1
    | ⟨5, _⟩ => fun x => (hi x).cnt.val.testBit 2
  have hw6 : ∀ j, w6 j ∈ s := fun j => by
    fin_cases j
    · exact hlo (Or.inl ⟨0, rfl⟩)
    · exact hlo (Or.inl ⟨1, rfl⟩)
    · exact hlo (Or.inl ⟨2, rfl⟩)
    · exact hhi (Or.inl ⟨0, rfl⟩)
    · exact hhi (Or.inl ⟨1, rfl⟩)
    · exact hhi (Or.inl ⟨2, rfl⟩)
  let isPush : BooleanFunction n := fun x => decide (4 ≤ (lo x).cnt.val)
  let isPull : BooleanFunction n := fun x => decide ((lo x).cnt.val ≤ 1 ∧ 1 ≤ (hi x).cnt.val)
  let isFour : BooleanFunction n := fun x => decide ((lo x).cnt.val = 4)
  let isZero : BooleanFunction n := fun x => decide ((lo x).cnt.val = 0)
  let ctrlSet : Set (BooleanFunction n) :=
    (Set.range fun c : Fin 3 => fun x => (rebalancePair (lo x) (hi x)).1.cnt.val.testBit c.val) ∪
    (Set.range fun c : Fin 3 => fun x => (rebalancePair (lo x) (hi x)).2.cnt.val.testBit c.val) ∪
    {isPush, isPull, isFour, isZero, fun _ => false}
  have hctrl_syn : Synthesis interpretation s ctrlSet 8980 := by
    let idxFn : Fin 10 → BooleanFunction n := fun
      | ⟨0, _⟩ => fun x => (rebalancePair (lo x) (hi x)).1.cnt.val.testBit 0
      | ⟨1, _⟩ => fun x => (rebalancePair (lo x) (hi x)).1.cnt.val.testBit 1
      | ⟨2, _⟩ => fun x => (rebalancePair (lo x) (hi x)).1.cnt.val.testBit 2
      | ⟨3, _⟩ => fun x => (rebalancePair (lo x) (hi x)).2.cnt.val.testBit 0
      | ⟨4, _⟩ => fun x => (rebalancePair (lo x) (hi x)).2.cnt.val.testBit 1
      | ⟨5, _⟩ => fun x => (rebalancePair (lo x) (hi x)).2.cnt.val.testBit 2
      | ⟨6, _⟩ => isPush
      | ⟨7, _⟩ => isPull
      | ⟨8, _⟩ => isFour
      | ⟨9, _⟩ => isZero
    have h10 : Synthesis interpretation s (Set.range idxFn) (10 * (2 ^ 6 * (2 * 6 + 2) + 1)) := by
      refine (Synthesis.family (I := interpretation) (s := s) idxFn
        (fun _ => 2 ^ 6 * (2 * 6 + 2) + 1) fun j => ?_).mono Set.Subset.rfl Set.Subset.rfl
        (by simp)
      let evalLo (v : BitString 6) : ℕ :=
        let a := (decodeFin7 (v 0) (v 1) (v 2)).val
        let b' := (decodeFin7 (v 3) (v 4) (v 5)).val
        if 4 ≤ a then a - 2 else if a ≤ 1 ∧ 1 ≤ b' then a + 2 else a
      let evalHi (v : BitString 6) : ℕ :=
        let a := (decodeFin7 (v 0) (v 1) (v 2)).val
        let b' := (decodeFin7 (v 3) (v 4) (v 5)).val
        if 4 ≤ a then (if b' + 1 < 7 then b' + 1 else b')
        else if a ≤ 1 ∧ 1 ≤ b' then b' - 1 else b'
      fin_cases j
      · convert synthesis_of_factors w6 hw6 (fun v => (evalLo v).testBit 0) using 2
        funext x; simp only [idxFn, evalLo, w6, decodeFin7_testBit, rebalancePair]
        split_ifs <;> rfl
      · convert synthesis_of_factors w6 hw6 (fun v => (evalLo v).testBit 1) using 2
        funext x; simp only [idxFn, evalLo, w6, decodeFin7_testBit, rebalancePair]
        split_ifs <;> rfl
      · convert synthesis_of_factors w6 hw6 (fun v => (evalLo v).testBit 2) using 2
        funext x; simp only [idxFn, evalLo, w6, decodeFin7_testBit, rebalancePair]
        split_ifs <;> rfl
      · convert synthesis_of_factors w6 hw6 (fun v => (evalHi v).testBit 0) using 2
        funext x; simp only [idxFn, evalHi, w6, decodeFin7_testBit, rebalancePair]
        split_ifs <;> rfl
      · convert synthesis_of_factors w6 hw6 (fun v => (evalHi v).testBit 1) using 2
        funext x; simp only [idxFn, evalHi, w6, decodeFin7_testBit, rebalancePair]
        split_ifs <;> rfl
      · convert synthesis_of_factors w6 hw6 (fun v => (evalHi v).testBit 2) using 2
        funext x; simp only [idxFn, evalHi, w6, decodeFin7_testBit, rebalancePair]
        split_ifs <;> rfl
      · convert synthesis_of_factors w6 hw6
          (fun v => decide (4 ≤ (decodeFin7 (v 0) (v 1) (v 2)).val)) using 2
        funext x; simp only [idxFn, isPush, w6, decodeFin7_testBit]
      · convert synthesis_of_factors w6 hw6
          (fun v => decide ((decodeFin7 (v 0) (v 1) (v 2)).val ≤ 1 ∧
            1 ≤ (decodeFin7 (v 3) (v 4) (v 5)).val)) using 2
        funext x; simp only [idxFn, isPull, w6, decodeFin7_testBit]
      · convert synthesis_of_factors w6 hw6
          (fun v => decide ((decodeFin7 (v 0) (v 1) (v 2)).val = 4)) using 2
        funext x; simp only [idxFn, isFour, w6, decodeFin7_testBit]
      · convert synthesis_of_factors w6 hw6
          (fun v => decide ((decodeFin7 (v 0) (v 1) (v 2)).val = 0)) using 2
        funext x; simp only [idxFn, isZero, w6, decodeFin7_testBit]
    have htot := h10.comp (Synthesis.const (n := n) (s := s ∪ Set.range idxFn) false)
    refine htot.mono Set.Subset.rfl ?_ (by omega)
    rintro f ((⟨c, rfl⟩ | ⟨c, rfl⟩) | hf)
    · exact Or.inl ⟨⟨c.val, by omega⟩, by fin_cases c <;> rfl⟩
    · exact Or.inl ⟨⟨c.val + 3, by omega⟩, by fin_cases c <;> rfl⟩
    · rcases hf with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨6, rfl⟩
      · exact Or.inl ⟨7, rfl⟩
      · exact Or.inl ⟨8, rfl⟩
      · exact Or.inl ⟨9, rfl⟩
      · exact Or.inr rfl
  -- 2. Synthesize every bit of `lo'.blk` (`6 * 2^i * b` bits, `≤ 12` gates each = `72 * b * 2^i`)
  --    and `hi'.blk` (`6 * 2^(i+1) * b = 12 * 2^i * b` bits, `≤ 16` gates each = `192 * b * 2^i`).
  set s₁ := s ∪ ctrlSet
  have hPush_m : isPush ∈ s₁ := Or.inr (Or.inr (Set.mem_insert _ _))
  have hPull_m : isPull ∈ s₁ := Or.inr (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hFour_m : isFour ∈ s₁ :=
    Or.inr (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  have hZero_m : isZero ∈ s₁ :=
    Or.inr (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
  have hFalse_m : (fun _ : BitString n => false) ∈ s₁ :=
    Or.inr (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))))
  have hlo_m : ∀ (sl : Fin 6) (p : Fin (2 ^ i)) (q : Fin b),
      (fun x => ((lo x).blk sl p).getLsbD q.val) ∈ s₁ :=
    fun sl p q => Or.inl (hlo (Or.inr ⟨(sl, p, q), rfl⟩))
  have hhi_m : ∀ (sl : Fin 6) (p : Fin (2 ^ (i + 1))) (q : Fin b),
      (fun x => ((hi x).blk sl p).getLsbD q.val) ∈ s₁ :=
    fun sl p q => Or.inl (hhi (Or.inr ⟨(sl, p, q), rfl⟩))
  -- 2a. `lo'.blk`
  have hloBlk_syn : Synthesis interpretation s₁
      (Set.range fun t : Fin 6 × Fin (2 ^ i) × Fin b =>
        fun x => ((rebalancePair (lo x) (hi x)).1.blk t.1 t.2.1).getLsbD t.2.2.val)
      (6 * 2 ^ i * b * 12) := by
    refine (Synthesis.family (I := interpretation) (s := s₁)
      (fun t : Fin 6 × Fin (2 ^ i) × Fin b =>
        fun x => ((rebalancePair (lo x) (hi x)).1.blk t.1 t.2.1).getLsbD t.2.2.val)
      (fun _ => 12) fun ⟨sl, p, q⟩ => ?_).mono Set.Subset.rfl Set.Subset.rfl
      (by simp [Fintype.card_prod]; ring_nf; omega)
    let pL : Fin (2 ^ (i + 1)) :=
      ⟨p.val, lt_trans p.isLt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self i))⟩
    let pR : Fin (2 ^ (i + 1)) := ⟨2 ^ i + p.val, by rw [pow_succ']; omega⟩
    let orig : BooleanFunction n := fun x => ((lo x).blk sl p).getLsbD q.val
    let hiL : BooleanFunction n := fun x => ((hi x).blk 0 pL).getLsbD q.val
    let hiR : BooleanFunction n := fun x => ((hi x).blk 0 pR).getLsbD q.val
    let pullVal : BooleanFunction n :=
      if sl.val = 0 then fun x => if isZero x then hiL x else orig x
      else if sl.val = 1 then fun x => if isZero x then hiR x else hiL x
      else if sl.val = 2 then fun x => if isZero x then orig x else hiR x
      else orig
    have hpull_syn : Synthesis interpretation s₁ {pullVal} 4 := by
      dsimp only [pullVal]
      split_ifs
      · exact Synthesis.mux hZero_m (hhi_m 0 pL q) (hlo_m sl p q)
      · exact Synthesis.mux hZero_m (hhi_m 0 pR q) (hhi_m 0 pL q)
      · exact Synthesis.mux hZero_m (hlo_m sl p q) (hhi_m 0 pR q)
      · exact (Synthesis.of_mem (hlo_m sl p q)).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le 4)
    have hm := hpull_syn.trans (Synthesis.mux (Or.inl hPull_m) (Or.inr rfl) (Or.inl (hlo_m sl p q)))
    refine hm.mono Set.Subset.rfl ?_ (by omega)
    rw [Set.singleton_subset_iff]
    have heq : (fun x => ((rebalancePair (lo x) (hi x)).1.blk sl p).getLsbD q.val) =
        (fun x => if isPull x then pullVal x else orig x) := by
      funext x
      simp only [rebalancePair, isPull, pullVal, isZero, orig, hiL, hiR]
      by_cases h4 : 4 ≤ (lo x).cnt.val
      · have hnp : ¬ ((lo x).cnt.val ≤ 1 ∧ 1 ≤ (hi x).cnt.val) := by omega
        simp [h4, hnp]
      · by_cases hp : (lo x).cnt.val ≤ 1 ∧ 1 ≤ (hi x).cnt.val
        · simp only [h4, ↓reduceDIte, hp, and_self, decide_true, ↓reduceIte]
          have h01 : (lo x).cnt.val = 0 ∨ (lo x).cnt.val = 1 := by omega
          rcases h01 with h | h <;> fin_cases sl <;> simp [h, pL, pR]
        · simp [h4, hp]
    rw [heq]; exact Set.mem_singleton _
  -- 2b. `hi'.blk`
  have hhiBlk_syn : Synthesis interpretation s₁
      (Set.range fun t : Fin 6 × Fin (2 ^ (i + 1)) × Fin b =>
        fun x => ((rebalancePair (lo x) (hi x)).2.blk t.1 t.2.1).getLsbD t.2.2.val)
      (6 * 2 ^ (i + 1) * b * 16) := by
    refine (Synthesis.family (I := interpretation) (s := s₁)
      (fun t : Fin 6 × Fin (2 ^ (i + 1)) × Fin b =>
        fun x => ((rebalancePair (lo x) (hi x)).2.blk t.1 t.2.1).getLsbD t.2.2.val)
      (fun _ => 16) fun ⟨sl, p, q⟩ => ?_).mono Set.Subset.rfl Set.Subset.rfl
      (by simp [Fintype.card_prod]; ring_nf; omega)
    let orig : BooleanFunction n := fun x => ((hi x).blk sl p).getLsbD q.val
    let popVal : BooleanFunction n :=
      if h : sl.val + 1 < 6 then fun x => ((hi x).blk ⟨sl.val + 1, h⟩ p).getLsbD q.val
      else fun _ => false
    have hpop_m : popVal ∈ s₁ := by
      dsimp only [popVal]; split_ifs
      · exact hhi_m _ p q
      · exact hFalse_m
    let loPushVal : BooleanFunction n :=
      if sl.val = 0 then
        if hp : p.val < 2 ^ i then
          fun x =>
            if (lo x).cnt.val.testBit 1 then ((lo x).blk 4 ⟨p.val, hp⟩).getLsbD q.val
            else if (lo x).cnt.val.testBit 0 then ((lo x).blk 3 ⟨p.val, hp⟩).getLsbD q.val
            else ((lo x).blk 2 ⟨p.val, hp⟩).getLsbD q.val
        else
          let p' : Fin (2 ^ i) := ⟨p.val - 2 ^ i, by rw [pow_succ'] at p; omega⟩
          fun x =>
            if (lo x).cnt.val.testBit 1 then ((lo x).blk 5 p').getLsbD q.val
            else if (lo x).cnt.val.testBit 0 then ((lo x).blk 4 p').getLsbD q.val
            else ((lo x).blk 3 p').getLsbD q.val
      else fun x => ((hi x).blk ⟨sl.val - 1, by omega⟩ p).getLsbD q.val
    have hloPush_syn : Synthesis interpretation s₁ {loPushVal} 8 := by
      dsimp only [loPushVal]
      split_ifs with hsl hp
      · have hm1 := Synthesis.mux (Or.inl (hlo (Or.inl ⟨0, rfl⟩)))
          (hlo_m 3 ⟨p.val, hp⟩ q) (hlo_m 2 ⟨p.val, hp⟩ q)
        have hm := hm1.trans (Synthesis.mux (Or.inl (Or.inl (hlo (Or.inl ⟨1, rfl⟩))))
          (Or.inl (hlo_m 4 ⟨p.val, hp⟩ q)) (Or.inr rfl))
        exact hm.mono Set.Subset.rfl Set.Subset.rfl (by omega)
      · let p' : Fin (2 ^ i) := ⟨p.val - 2 ^ i, by rw [pow_succ'] at p; omega⟩
        have hm1 := Synthesis.mux (Or.inl (hlo (Or.inl ⟨0, rfl⟩)))
          (hlo_m 4 p' q) (hlo_m 3 p' q)
        have hm := hm1.trans (Synthesis.mux (Or.inl (Or.inl (hlo (Or.inl ⟨1, rfl⟩))))
          (Or.inl (hlo_m 5 p' q)) (Or.inr rfl))
        exact hm.mono Set.Subset.rfl Set.Subset.rfl (by omega)
      · exact (Synthesis.of_mem (hhi_m _ p q)).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le 8)
    have hmPull := Synthesis.mux hPull_m hpop_m (hhi_m sl p q)
    have hstep2 := hmPull.comp (hloPush_syn.mono Set.subset_union_left Set.Subset.rfl le_rfl)
    have hstep3 := hstep2.trans
      (Synthesis.mux (Or.inl hPush_m) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)))
    refine hstep3.mono Set.Subset.rfl ?_ (by omega)
    rw [Set.singleton_subset_iff]
    have heq : (fun x => ((rebalancePair (lo x) (hi x)).2.blk sl p).getLsbD q.val) =
        (fun x => if isPush x then loPushVal x else if isPull x then popVal x else orig x) := by
      funext x
      simp only [rebalancePair, isPush, isPull, loPushVal, popVal, orig]
      by_cases h4 : 4 ≤ (lo x).cnt.val
      · simp only [h4, ↓reduceDIte, ↓reduceIte, decide_true]
        by_cases hsl : sl.val = 0
        · simp only [hsl, ↓reduceIte]
          have h456 : (lo x).cnt.val = 4 ∨ (lo x).cnt.val = 5 ∨ (lo x).cnt.val = 6 := by
            have := (lo x).cnt.isLt; omega
          have htb : Nat.testBit 4 1 = false ∧ Nat.testBit 4 0 = false ∧
              Nat.testBit 5 1 = false ∧ Nat.testBit 5 0 = true ∧
              Nat.testBit 6 1 = true := by decide
          by_cases hp : p.val < 2 ^ i
          · simp only [hp, ↓reduceDIte]
            rcases h456 with h | h | h <;> simp [h, htb]
          · simp only [hp, ↓reduceDIte]
            rcases h456 with h | h | h <;> simp [h, htb]
        · simp only [hsl, ↓reduceIte]
      · simp only [h4, ↓reduceDIte, ↓reduceIte, decide_false, Bool.false_eq_true]
        by_cases hp : (lo x).cnt.val ≤ 1 ∧ 1 ≤ (hi x).cnt.val
        · simp only [hp, and_self, ↓reduceDIte, ↓reduceIte, decide_true]
          by_cases hsl : sl.val + 1 < 6
          · simp only [hsl, ↓reduceDIte]
          · simp [hsl]
        · simp only [hp, ↓reduceDIte, ↓reduceIte, decide_false, Bool.false_eq_true]
    rw [heq]; exact Set.mem_singleton _
  have hstep12 := hctrl_syn.comp hloBlk_syn
  have hstep123 := hstep12.comp
    (hhiBlk_syn.mono (Set.union_subset_union_right s Set.subset_union_left) Set.Subset.rfl le_rfl)
  refine hstep123.mono Set.Subset.rfl ?_ (by rw [pow_succ']; ring_nf; omega)
  rintro f ((hf | hf) | (hf | hf))
  · exact Or.inl (Or.inl (Or.inl (Or.inl hf)))
  · exact Or.inl (Or.inr hf)
  · exact Or.inl (Or.inl (Or.inl (Or.inr hf)))
  · exact Or.inr hf

/-- Gate budget of one oblivious `LevelStack.step` at 1-indexed time `t`. -/
@[expose] def levelStackStepCost (b L t : ℕ) : ℕ :=
  1500 + 48 * b +
    ∑ i ∈ Finset.range (L - 1), if 2 ^ i ∣ t then 9000 + 300 * b * 2 ^ i else 0

/-- Synthesis of `LevelStack.rebalanceAt i hi` in `9000 + 300 * b * 2 ^ i` gates. -/
theorem synthesis_rebalanceAt {n b L : ℕ} {s : Set (BooleanFunction n)}
    (S : BitString n → LevelStack b L) (i : ℕ) (hi : i + 1 < L) (hS : stackWires S ⊆ s) :
    Synthesis interpretation s (stackWires (fun x => (S x).rebalanceAt i hi))
      (9000 + 300 * b * 2 ^ i) := by
  have hlo : levelWires (fun x => S x ⟨i, by omega⟩) ⊆ s :=
    (Set.subset_iUnion (fun j : Fin L => levelWires (fun x => S x j)) ⟨i, by omega⟩).trans hS
  have hhi : levelWires (fun x => S x ⟨i + 1, hi⟩) ⊆ s :=
    (Set.subset_iUnion (fun j : Fin L => levelWires (fun x => S x j)) ⟨i + 1, hi⟩).trans hS
  have hpair := synthesis_rebalancePair (fun x => S x ⟨i, by omega⟩)
    (fun x => S x ⟨i + 1, hi⟩) hlo hhi
  have hcomb := (Synthesis.of_subset (I := interpretation) Set.Subset.rfl).comp
    (hpair.mono Set.subset_union_left Set.Subset.rfl le_rfl)
  refine hcomb.mono Set.Subset.rfl ?_ (by omega)
  rintro f hf
  rcases Set.mem_iUnion.1 hf with ⟨j, hj⟩
  by_cases hj0 : j.val = i
  · have hjeq : j = ⟨i, by omega⟩ := Fin.ext hj0
    rw [hjeq] at hj
    have heq : (fun x => (S x).rebalanceAt i hi ⟨i, by omega⟩) =
        (fun x => (rebalancePair (S x ⟨i, by omega⟩) (S x ⟨i + 1, hi⟩)).1) := by
      funext x; simp [LevelStack.rebalanceAt]
    rw [heq] at hj
    exact Or.inr (Or.inl hj)
  · by_cases hj1 : j.val = i + 1
    · have hjeq : j = ⟨i + 1, hi⟩ := Fin.ext hj1
      rw [hjeq] at hj
      have heq : (fun x => (S x).rebalanceAt i hi ⟨i + 1, hi⟩) =
          (fun x => (rebalancePair (S x ⟨i, by omega⟩) (S x ⟨i + 1, hi⟩)).2) := by
        funext x; simp [LevelStack.rebalanceAt]
      rw [heq] at hj
      exact Or.inr (Or.inr hj)
    · have heq : (fun x => (S x).rebalanceAt i hi j) = (fun x => S x j) := by
        funext x; simp only [LevelStack.rebalanceAt, hj0, hj1, ↓reduceDIte]
      rw [heq] at hj
      exact Or.inl (hS (Set.mem_iUnion.2 ⟨j, hj⟩))

/-- Synthesis of `LevelStack.sweep t m hm` in `∑ i < m, if 2^i ∣ t then 9000 + 300*b*2^i else 0`
gates. -/
theorem synthesis_sweep {n b L : ℕ} {s : Set (BooleanFunction n)}
    (S : BitString n → LevelStack b L) (t m : ℕ) (hm : m < L) (hS : stackWires S ⊆ s) :
    Synthesis interpretation s (stackWires (fun x => (S x).sweep t m hm))
      (∑ i ∈ Finset.range m, if 2 ^ i ∣ t then 9000 + 300 * b * 2 ^ i else 0) := by
  induction m with
  | zero =>
    simpa [LevelStack.sweep] using Synthesis.of_subset (I := interpretation) hS
  | succ r ih =>
    have hprev := ih (by omega)
    rw [Finset.sum_range_succ]
    by_cases hd : 2 ^ r ∣ t
    · simp only [hd, ↓reduceIte]
      have hreb := synthesis_rebalanceAt
        (s := s ∪ stackWires (fun x => (S x).sweep t r (by omega)))
        (fun x => (S x).sweep t r (by omega)) r hm Set.subset_union_right
      have hstep := hprev.trans hreb
      have heq : (fun x => (S x).sweep t (r + 1) hm) =
          (fun x => ((S x).sweep t r (by omega)).rebalanceAt r hm) := by
        funext x; simp [LevelStack.sweep, hd]
      rwa [heq]
    · simp only [hd, ↓reduceIte, Nat.add_zero]
      have heq : (fun x => (S x).sweep t (r + 1) hm) =
          (fun x => (S x).sweep t r (by omega)) := by
        funext x; simp [LevelStack.sweep, hd]
      rwa [heq]

/-- Synthesis of one full oblivious step `LevelStack.step hL t op S` in `levelStackStepCost b L t`
De Morgan gates. -/
theorem synthesis_levelStack_step {n b L : ℕ} (hL : 2 ≤ L) {s : Set (BooleanFunction n)}
    (t : ℕ) (op : BitString n → StackOp (BitVec b)) (S : BitString n → LevelStack b L)
    (hop : opWires op ⊆ s) (hS : stackWires S ⊆ s) :
    Synthesis interpretation s
      (stackWires (fun x => (LevelStack.step hL t (op x) (S x)).1) ∪
        wordWires (fun x => (LevelStack.step hL t (op x) (S x)).2))
      (levelStackStepCost b L t) := by
  have hlv0 : levelWires (fun x => S x ⟨0, by omega⟩) ⊆ s :=
    (Set.subset_iUnion (fun j : Fin L => levelWires (fun x => S x j)) ⟨0, by omega⟩).trans hS
  have h0 := synthesis_levelZeroStep op (fun x => S x ⟨0, by omega⟩) hop hlv0
  let S₀ : BitString n → LevelStack b L := fun x j =>
    if h0' : j.val = 0 then h0' ▸ (levelZeroStep (op x) (S x ⟨0, by omega⟩)).1 else S x j
  have hS₀_sub : stackWires S₀ ⊆ s ∪ (levelWires (fun x => (levelZeroStep (op x)
      (S x ⟨0, by omega⟩)).1) ∪ wordWires (fun x => (levelZeroStep (op x)
      (S x ⟨0, by omega⟩)).2)) := by
    rintro f hf
    rcases Set.mem_iUnion.1 hf with ⟨j, hj⟩
    by_cases hj0 : j.val = 0
    · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hjeq] at hj
      have heq : (fun x => S₀ x ⟨0, by omega⟩) =
          (fun x => (levelZeroStep (op x) (S x ⟨0, by omega⟩)).1) := by
        funext x; simp [S₀]
      rw [heq] at hj
      exact Or.inr (Or.inl hj)
    · have heq : (fun x => S₀ x j) = (fun x => S x j) := by
        funext x; simp [S₀, hj0]
      rw [heq] at hj
      exact Or.inl (hS (Set.mem_iUnion.2 ⟨j, hj⟩))
  have hsw := synthesis_sweep S₀ t (L - 1) (by omega) hS₀_sub
  have hcomb := h0.comp hsw
  refine hcomb.mono Set.Subset.rfl ?_ (by simp [levelStackStepCost])
  rintro f (hf | hf)
  · exact Or.inr hf
  · exact Or.inl (Or.inr hf)

/-- Zero-gate initialization of `LevelStack.init` when `false`, `true`, and all initial cell bits
are already available in `s`. -/
theorem stackWires_init_subset {n b L : ℕ} {s : Set (BooleanFunction n)}
    (initVal : BitString n → ℕ → BitVec b)
    (hfalse : (fun _ : BitString n => false) ∈ s)
    (htrue : (fun _ : BitString n => true) ∈ s)
    (hval : ∀ (m : ℕ) (q : Fin b), (fun x => (initVal x m).getLsbD q.val) ∈ s) :
    stackWires (fun x => LevelStack.init (L := L) (initVal x)) ⊆ s := by
  rintro f hf
  rcases Set.mem_iUnion.1 hf with ⟨i, hi⟩
  rcases hi with ⟨c, rfl⟩ | ⟨⟨sl, p, q⟩, rfl⟩
  · fin_cases c
    · simpa [LevelStack.init, show Nat.testBit 2 0 = false by decide] using hfalse
    · simpa [LevelStack.init, show Nat.testBit 2 1 = true by decide] using htrue
    · simpa [LevelStack.init, show Nat.testBit 2 2 = false by decide] using hfalse
  · dsimp only [LevelStack.init]
    split_ifs
    · exact hval _ q
    · simpa using hfalse

/-- Amortized sum bound over `T` steps: `∑_{t=1}^T levelStackStepCost b L t = O(b * L * T)`. -/
theorem sum_levelStackStepCost_le (b L T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, levelStackStepCost b L t ≤
      (1500 + 48 * b + (9000 + 300 * b) * L) * T := by
  simp only [levelStackStepCost, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, smul_eq_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ i ∈ Finset.range (L - 1),
      (∑ t ∈ Finset.Icc 1 T, if 2 ^ i ∣ t then 9000 + 300 * b * 2 ^ i else 0) ≤
        (9000 + 300 * b) * T := by
    intro i _
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hcard : ((Finset.Icc 1 T).filter (fun t => 2 ^ i ∣ t)).card ≤ T / 2 ^ i := by
      have hinj : Set.InjOn (fun t : ℕ => t / 2 ^ i)
          ((Finset.Icc 1 T).filter (fun t => 2 ^ i ∣ t) : Set ℕ) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
        rcases hx.2 with ⟨a, rfl⟩
        rcases hy.2 with ⟨b, rfl⟩
        have hpos : 0 < 2 ^ i := by positivity
        simp only [Nat.mul_div_cancel_left _ hpos] at hxy
        rw [hxy]
      have hmaps : Set.MapsTo (fun t : ℕ => t / 2 ^ i)
          ((Finset.Icc 1 T).filter (fun t => 2 ^ i ∣ t) : Set ℕ)
          (Finset.Icc 1 (T / 2 ^ i) : Set ℕ) := by
        intro t ht
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ht ⊢
        refine ⟨?_, Nat.div_le_div_right ht.1.2⟩
        rcases ht.2 with ⟨k, rfl⟩
        have hpos : 0 < 2 ^ i := by positivity
        have hk : 1 ≤ k := by
          by_contra hk0
          have hk' : k = 0 := by omega
          subst hk'; simp at ht
        rwa [Nat.mul_div_cancel_left _ hpos]
      have hle := Finset.card_le_card_of_injOn (fun t : ℕ => t / 2 ^ i) hmaps hinj
      simpa using hle
    have hmul : (T / 2 ^ i) * (2 ^ i) ≤ T := Nat.div_mul_le_self T (2 ^ i)
    have hdiv : T / 2 ^ i ≤ T := Nat.div_le_self T (2 ^ i)
    calc
      ((Finset.Icc 1 T).filter (fun t => 2 ^ i ∣ t)).card * (9000 + 300 * b * 2 ^ i)
          ≤ (T / 2 ^ i) * (9000 + 300 * b * 2 ^ i) := Nat.mul_le_mul_right _ hcard
      _ = 9000 * (T / 2 ^ i) + 300 * b * ((T / 2 ^ i) * 2 ^ i) := by ring
      _ ≤ 9000 * T + 300 * b * T := by
        exact Nat.add_le_add (Nat.mul_le_mul_left _ hdiv) (Nat.mul_le_mul_left _ hmul)
      _ = (9000 + 300 * b) * T := by ring
  have hsum := Finset.sum_le_sum hinner
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  have hLsub : (L - 1) * ((9000 + 300 * b) * T) ≤ L * ((9000 + 300 * b) * T) :=
    Nat.mul_le_mul_right _ (Nat.sub_le L 1)
  nlinarith

end Papers.toc_v013a004

