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

public import Papers.toc_v013a004.EncodingTools
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auxiliary RATM Subroutines for Binary-to-Unary MCSP Reduction (Proposition 2.2 / A.1)

This module implements `readBoundedSub` (bounded prefix oracle reader for constant-length inputs)
and `readKSub` (`O(ℓ^2)` reader of the binary threshold suffix `y.drop (2 ^ ℓ)` onto tape `3`).
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### Bounded prefix oracle reader for constant-length inputs -/

/-- Reconstruct a list of length `< m` from its oracle values on `0, …, m - 1`. -/
@[expose] def reconstructPrefix : (m : ℕ) → (Fin m → Option Bool) → List Bool
  | 0, _ => []
  | m + 1, v =>
    match v 0 with
    | none => []
    | some b => b :: reconstructPrefix m (fun j => v j.succ)

/-- `reconstructPrefix` recovers any list of length `< B` from its oracle values. -/
theorem reconstructPrefix_listOracle {B : ℕ} {y : List Bool} (hy : y.length < B) :
    reconstructPrefix B (fun j : Fin B => listOracle y j.val) = y := by
  induction B generalizing y with
  | zero => omega
  | succ m ih =>
    cases y with
    | nil =>
      simp [reconstructPrefix, listOracle_eq_getElem?]
    | cons b tl =>
      simp only [reconstructPrefix, Fin.val_zero, listOracle_eq_getElem?, List.getElem?_cons_zero]
      congr 1
      have htl : tl.length < m := by simp at hy; omega
      simpa [listOracle_eq_getElem?] using ih htl

/-- States for `readBoundedSub`. -/
inductive ReadBoundedState (B wB : ℕ) : Type
  | push (j : Fin B) (b : Fin wB) (acc : Fin B → Option Bool)
  | query (j : Fin B) (acc : Fin B → Option Bool)
  | clear (j : Fin B) (acc : Fin B → Option Bool)
  | finish (acc : Fin B → Option Bool)
  deriving DecidableEq

instance {B wB : ℕ} : Fintype (ReadBoundedState B wB) :=
  Fintype.ofEquiv
    ((Fin B × Fin wB × (Fin B → Option Bool)) ⊕
     (Fin B × (Fin B → Option Bool)) ⊕
     (Fin B × (Fin B → Option Bool)) ⊕
     (Fin B → Option Bool))
    { toFun := fun
        | .inl (j, b, a) => .push j b a
        | .inr (.inl (j, a)) => .query j a
        | .inr (.inr (.inl (j, a))) => .clear j a
        | .inr (.inr (.inr a)) => .finish a
      invFun := fun
        | .push j b a => .inl (j, b, a)
        | .query j a => .inr (.inl (j, a))
        | .clear j a => .inr (.inr (.inl (j, a)))
        | .finish a => .inr (.inr (.inr a))
      left_inv := by rintro (⟨j, b, a⟩ | ⟨j, a⟩ | ⟨j, a⟩ | a) <;> rfl
      right_inv := by rintro (_ | _ | _ | _) <;> rfl }

/-- Reads `inp 0, …, inp (B - 1)` into a finite table without touching work tapes or heads,
using address width `wB` (`0 < B`, `0 < wB`, `B ≤ 2 ^ wB`). -/
@[expose] def readBoundedSub (B wB : ℕ) (hB : 0 < B) (hwB : 0 < wB) :
    RATMSub 4 (ReadBoundedState B wB) (Fin B → Option Bool) where
  start := .push ⟨0, hB⟩ ⟨0, hwB⟩ (fun _ => none)
  done
    | .finish acc => some acc
    | _ => none
  wantsQuery
    | .query _ _ => true
    | _ => false
  trans st syms aHead qbit :=
    match st with
    | .push j b acc =>
      let bit := j.val.testBit (wB - 1 - b.val)
      if h : b.val + 1 < wB then
        (.push j ⟨b.val + 1, h⟩ acc, syms, fun _ => .stay, .push bit)
      else
        (.query j acc, syms, fun _ => .stay, .push bit)
    | .query j acc =>
      (.clear j (Function.update acc j qbit), syms, fun _ => .stay, .hold)
    | .clear j acc =>
      match aHead with
      | some _ => (.clear j acc, syms, fun _ => .stay, .pop)
      | none =>
        if h : j.val + 1 < B then
          (.push ⟨j.val + 1, h⟩ ⟨0, hwB⟩ acc, syms, fun _ => .stay, .hold)
        else
          (.finish acc, syms, fun _ => .stay, .hold)
    | .finish acc => (.finish acc, syms, fun _ => .stay, .hold)

/-- Operational specification of `readBoundedSub`. -/
theorem computes_readBoundedSub {B wB : ℕ} (hB : 0 < B) (hwB : 0 < wB)
    (hBw : B ≤ 2 ^ wB) (inp : ℕ → Option Bool)
    (tapes : Fin 4 → ℤ → Option Bool) (heads : Fin 4 → ℤ) :
    (readBoundedSub B wB hB hwB).Computes inp tapes heads [] (B * (2 * wB + 2))
      (fun j : Fin B => inp j.val) tapes heads [] := by
  let M := readBoundedSub B wB hB hwB
  -- Clearing any address list of length `L`
  have hclear : ∀ (j : Fin B) (acc : Fin B → Option Bool) (a : List Bool),
      Reaches M inp ⟨.clear j acc, tapes, heads, a⟩ ⟨.clear j acc, tapes, heads, []⟩ a.length := by
    intro j acc a
    induction a with
    | nil => exact Reaches.refl M inp _
    | cons b rest ih =>
      have hs := Reaches.step M inp ⟨.clear j acc, tapes, heads, b :: rest⟩
      have hst : M.step inp ⟨.clear j acc, tapes, heads, b :: rest⟩ =
          ⟨.clear j acc, tapes, heads, rest⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [M, readBoundedSub, List.head?_cons, applyAddrOp_pop_cons, tape_write_self]
        exact cfg_mk_eq rfl rfl (by funext t; simp) rfl
      rw [hst] at hs
      exact (hs.trans ih).mono (by simp; omega)
  -- Pushing all `wB` bits of `j`
  have hpush : ∀ (j : Fin B) (acc : Fin B → Option Bool) (b : ℕ) (hb : b < wB),
      Reaches M inp
        ⟨.push j ⟨b, hb⟩ acc, tapes, heads, (fixedBits wB j.val).drop (wB - b)⟩
        ⟨.query j acc, tapes, heads, fixedBits wB j.val⟩ (wB - b) := by
    intro j acc b hb
    generalize hrem : wB - b = rem
    induction rem generalizing b with
    | zero => omega
    | succ r ih =>
      have hidx_lt : wB - 1 - b < (fixedBits wB j.val).length := by
        simp; omega
      have hdrop : j.val.testBit (wB - 1 - b) :: (fixedBits wB j.val).drop (wB - b) =
          (fixedBits wB j.val).drop (wB - 1 - b) := by
        have hsub : wB - 1 - b + 1 = wB - b := by omega
        rw [← hsub, List.drop_eq_getElem_cons hidx_lt]
        simp
      by_cases hnext : b + 1 < wB
      · have hs := Reaches.step M inp
          ⟨.push j ⟨b, hb⟩ acc, tapes, heads, (fixedBits wB j.val).drop (wB - b)⟩
        have hst : M.step inp
            ⟨.push j ⟨b, hb⟩ acc, tapes, heads, (fixedBits wB j.val).drop (wB - b)⟩ =
            ⟨.push j ⟨b + 1, hnext⟩ acc, tapes, heads,
              (fixedBits wB j.val).drop (wB - (b + 1))⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [M, readBoundedSub, hnext, ↓reduceDIte, applyAddrOp_push,
            tape_write_self]
          exact cfg_mk_eq rfl rfl (by funext t; simp)
            (by rw [hdrop, show wB - 1 - b = wB - (b + 1) by omega])
        rw [hst] at hs
        have hrec := ih (b + 1) hnext (by omega)
        rw [hrem, show wB - (b + 1) = r by omega] at hs
        exact (hs.trans hrec).mono (by omega)
      · have hb_eq : wB - 1 - b = 0 := by omega
        have hs := Reaches.step M inp
          ⟨.push j ⟨b, hb⟩ acc, tapes, heads, (fixedBits wB j.val).drop (wB - b)⟩
        have hst : M.step inp
            ⟨.push j ⟨b, hb⟩ acc, tapes, heads, (fixedBits wB j.val).drop (wB - b)⟩ =
            ⟨.query j acc, tapes, heads, fixedBits wB j.val⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [M, readBoundedSub, hnext, ↓reduceDIte, applyAddrOp_push,
            tape_write_self]
          exact cfg_mk_eq rfl rfl (by funext t; simp)
            (by rw [hdrop, hb_eq, List.drop_zero])
        rw [hst, hrem] at hs
        exact hs.mono (by omega)
  -- One full entry `j` from `push j 0 acc` to either `push (j+1) 0 acc'` or `finish acc'`
  let accAt (m : ℕ) : Fin B → Option Bool := fun t => if t.val < m then inp t.val else none
  have hiter : ∀ m (hm : m < B),
      Reaches M inp ⟨.push ⟨m, hm⟩ ⟨0, hwB⟩ (accAt m), tapes, heads, []⟩
        (if h : m + 1 < B then ⟨.push ⟨m + 1, h⟩ ⟨0, hwB⟩ (accAt (m + 1)), tapes, heads, []⟩
         else ⟨.finish (accAt (m + 1)), tapes, heads, []⟩)
        (2 * wB + 2) := by
    intro m hm
    have hj_lt : m < 2 ^ wB := lt_of_lt_of_le hm hBw
    have hp := hpush ⟨m, hm⟩ (accAt m) 0 hwB
    simp only [Nat.sub_zero,
      show (fixedBits wB m).drop wB = [] by simp [length_fixedBits]] at hp
    have hq_upd : Function.update (accAt m) ⟨m, hm⟩ (inp m) = accAt (m + 1) := by
      funext t
      by_cases ht : t = ⟨m, hm⟩
      · subst ht; simp [accAt]
      · have hne : t.val ≠ m := fun h => ht (Fin.ext h)
        simp only [Function.update_of_ne ht, accAt]
        have hiff : t.val < m ↔ t.val < m + 1 := by omega
        simp [hiff]
    have hq_s := Reaches.step M inp ⟨.query ⟨m, hm⟩ (accAt m), tapes, heads, fixedBits wB m⟩
    have hq_st : M.step inp ⟨.query ⟨m, hm⟩ (accAt m), tapes, heads, fixedBits wB m⟩ =
        ⟨.clear ⟨m, hm⟩ (accAt (m + 1)), tapes, heads, fixedBits wB m⟩ := by
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [M, readBoundedSub, ↓reduceIte, addrVal_fixedBits, Nat.mod_eq_of_lt hj_lt,
        hq_upd, applyAddrOp_hold, tape_write_self]
      exact cfg_mk_eq rfl rfl (by funext t; simp) rfl
    rw [hq_st] at hq_s
    have hcl := hclear ⟨m, hm⟩ (accAt (m + 1)) (fixedBits wB m)
    simp only [length_fixedBits] at hcl
    have hdone_s := Reaches.step M inp ⟨.clear ⟨m, hm⟩ (accAt (m + 1)), tapes, heads, []⟩
    have hdone_st : M.step inp ⟨.clear ⟨m, hm⟩ (accAt (m + 1)), tapes, heads, []⟩ =
        (if h : m + 1 < B then ⟨.push ⟨m + 1, h⟩ ⟨0, hwB⟩ (accAt (m + 1)), tapes, heads, []⟩
         else ⟨.finish (accAt (m + 1)), tapes, heads, []⟩) := by
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [M, readBoundedSub, List.head?_nil]
      split_ifs with hnext
      · simp only [applyAddrOp_hold, tape_write_self]
        exact cfg_mk_eq rfl rfl (by funext t; simp) rfl
      · simp only [applyAddrOp_hold, tape_write_self]
        exact cfg_mk_eq rfl rfl (by funext t; simp) rfl
    rw [hdone_st] at hdone_s
    exact (((hp.trans hq_s).trans hcl).trans hdone_s).mono (by omega)
  -- Run `m = 0 .. B - 1`
  have hall : ∀ m (hm : m < B),
      Reaches M inp ⟨.push ⟨m, hm⟩ ⟨0, hwB⟩ (accAt m), tapes, heads, []⟩
        ⟨.finish (accAt B), tapes, heads, []⟩ ((B - m) * (2 * wB + 2)) := by
    intro m hm
    generalize hrem : B - 1 - m = rem
    induction rem generalizing m with
    | zero =>
      have hmeq : m + 1 = B := by omega
      have hnot : ¬ (m + 1 < B) := by omega
      have h1 := hiter m hm
      simp only [hnot, ↓reduceDIte] at h1
      rw [hmeq] at h1
      rw [show B - m = 1 by omega, Nat.one_mul]
      exact h1
    | succ r ih =>
      have hnext : m + 1 < B := by omega
      have h1 := hiter m hm
      simp only [hnext, ↓reduceDIte] at h1
      have h2 := ih (m + 1) hnext (by omega)
      have hsub : B - m = 1 + (B - (m + 1)) := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul]
      exact (h1.trans h2).mono (by omega)
  have hacc0 : accAt 0 = fun _ => none := by funext t; simp [accAt]
  have haccB : accAt B = fun j : Fin B => inp j.val := by funext j; simp [accAt, j.isLt]
  have hmain := hall 0 hB
  simp only [Nat.sub_zero, hacc0, haccB] at hmain
  exact hmain.toComputes rfl

/-! ### Reading the binary threshold suffix `kBits` onto tape `3` (`readKSub`) -/

/-- Outcome of reading the binary threshold suffix `kBits = y.drop (2 ^ ℓ)`. -/
inductive ReadKRes : Type
  | leadingFalse
  | tooLong
  | short
  deriving DecidableEq

/-- States for `readKSub`. -/
inductive ReadKState : Type
  | init2
  | rew12
  | seek2 (first : Bool)
  | push2 (first : Bool)
  | qry (first : Bool)
  | clearAddr
  | inc2
  | rew2
  | finishClear (res : ReadKRes)
  | rew1End (res : ReadKRes)
  | finish (res : ReadKRes)
  deriving DecidableEq

instance : Fintype ReadKState :=
  Fintype.ofEquiv (Fin 20)
    { toFun := fun i =>
        match i.val with
        | 0 => .init2 | 1 => .rew12 | 2 => .seek2 false | 3 => .seek2 true
        | 4 => .push2 false | 5 => .push2 true | 6 => .qry false | 7 => .qry true
        | 8 => .clearAddr | 9 => .inc2 | 10 => .rew2
        | 11 => .finishClear .leadingFalse | 12 => .finishClear .tooLong | 13 => .finishClear .short
        | 14 => .rew1End .leadingFalse | 15 => .rew1End .tooLong | 16 => .rew1End .short
        | 17 => .finish .leadingFalse | 18 => .finish .tooLong | _ => .finish .short
      invFun := fun
        | .init2 => 0 | .rew12 => 1 | .seek2 false => 2 | .seek2 true => 3
        | .push2 false => 4 | .push2 true => 5 | .qry false => 6 | .qry true => 7
        | .clearAddr => 8 | .inc2 => 9 | .rew2 => 10
        | .finishClear .leadingFalse => 11 | .finishClear .tooLong => 12
        | .finishClear .short => 13
        | .rew1End .leadingFalse => 14 | .rew1End .tooLong => 15 | .rew1End .short => 16
        | .finish .leadingFalse => 17 | .finish .tooLong => 18 | .finish .short => 19
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by
        rintro (_ | _ | b | b | b | _ | _ | _ | r | r | r)
        · rfl
        · rfl
        · cases b <;> rfl
        · cases b <;> rfl
        · cases b <;> rfl
        · rfl
        · rfl
        · rfl
        · cases r <;> rfl
        · cases r <;> rfl
        · cases r <;> rfl }

/-- Given `tapes 1 = tapeOfList (List.replicate ℓ true)` (`ℓ ≥ 2`), blank `tapes 2` and `tapes 3`,
reads `y.drop (2 ^ ℓ)` up to `ℓ + 1` bits in `O(ℓ^2)` steps, returning:
- `.leadingFalse` if `y[2 ^ ℓ] = false`;
- `.tooLong` if `y[2 ^ ℓ] = true` and `(y.drop (2 ^ ℓ)).length ≥ ℓ + 1`;
- `.short` if `y[2 ^ ℓ] = true` and `1 ≤ kBits.length ≤ ℓ`, leaving `tapes 3 = tapeOfList kBits`,
  `heads 3 = kBits.length - 1`, `heads 1 = 0`, `addr = []`, and `tapes 0, 1` unchanged. -/
@[expose] def readKSub : RATMSub 4 ReadKState ReadKRes where
  start := .init2
  done
    | .finish r => some r
    | _ => none
  wantsQuery
    | .qry _ => true
    | _ => false
  trans st syms aHead qbit :=
    match st with
    | .init2 =>
      match syms 1 with
      | some true =>
        (.init2, Function.update syms 2 (some false),
          fun t => if t = 1 ∨ t = 2 then .right else .stay, .hold)
      | _ => (.rew12, syms, fun t => if t = 1 ∨ t = 2 then .left else .stay, .hold)
    | .rew12 =>
      match syms 1 with
      | some true => (.rew12, syms, fun t => if t = 1 ∨ t = 2 then .left else .stay, .hold)
      | _ => (.seek2 true, syms, fun t => if t = 1 ∨ t = 2 then .right else .stay, .hold)
    | .seek2 first =>
      match syms 2 with
      | some _ => (.seek2 first, syms, fun t => if t = 2 then .right else .stay, .hold)
      | none => (.push2 first, syms, fun t => if t = 2 then .left else .stay, .push true)
    | .push2 first =>
      match syms 2 with
      | some b => (.push2 first, syms, fun t => if t = 2 then .left else .stay, .push b)
      | none => (.qry first, syms, fun t => if t = 2 then .right else .stay, .hold)
    | .qry first =>
      match qbit with
      | none => (.finishClear .short, syms, fun t => if t = 3 then .left else .stay, .hold)
      | some b =>
        if first && !b then
          (.finishClear .leadingFalse, syms, fun _ => .stay, .hold)
        else
          match syms 1 with
          | none => (.finishClear .tooLong, syms, fun _ => .stay, .hold)
          | some _ =>
            (.clearAddr, Function.update syms 3 (some b),
              fun t => if t = 1 ∨ t = 3 then .right else .stay, .hold)
    | .clearAddr =>
      match aHead with
      | some _ => (.clearAddr, syms, fun _ => .stay, .pop)
      | none => (.inc2, syms, fun _ => .stay, .hold)
    | .inc2 =>
      match syms 2 with
      | some true =>
        (.inc2, Function.update syms 2 (some false),
          fun t => if t = 2 then .right else .stay, .hold)
      | some false =>
        (.rew2, Function.update syms 2 (some true),
          fun t => if t = 2 then .left else .stay, .hold)
      | none => (.rew2, syms, fun t => if t = 2 then .left else .stay, .hold)
    | .rew2 =>
      match syms 2 with
      | some _ => (.rew2, syms, fun t => if t = 2 then .left else .stay, .hold)
      | none => (.seek2 false, syms, fun t => if t = 2 then .right else .stay, .hold)
    | .finishClear res =>
      match aHead with
      | some _ => (.finishClear res, syms, fun _ => .stay, .pop)
      | none => (.rew1End res, syms, fun t => if t = 1 then .left else .stay, .hold)
    | .rew1End res =>
      match syms 1 with
      | some true => (.rew1End res, syms, fun t => if t = 1 then .left else .stay, .hold)
      | _ => (.finish res, syms, fun t => if t = 1 then .right else .stay, .hold)
    | .finish res => (.finish res, syms, fun _ => .stay, .hold)

private theorem trailingOnes_lt_of_lt_two_pow {ℓ c : ℕ} (hc : c + 1 < 2 ^ ℓ) :
    ∃ z < ℓ, c.testBit z = false ∧ ∀ j < z, c.testBit j = true := by
  have hex : ∃ z < ℓ, c.testBit z = false := by
    by_contra hall
    push Not at hall
    have hallT : ∀ j < ℓ, c.testBit j = true := fun j hj => by
      cases hb : c.testBit j
      · exact absurd hb (hall j hj)
      · rfl
    have hval : c % 2 ^ ℓ = 2 ^ ℓ - 1 := by
      have hfb : fixedBits ℓ c = List.replicate ℓ true := by
        apply List.ext_getElem
        · simp
        · intro j hj1 _
          simp only [fixedBits_eq_ofFn, List.getElem_ofFn, List.getElem_replicate]
          exact hallT j (by simpa using hj1)
      have haddr : addrVal (List.replicate ℓ true) = 2 ^ ℓ - 1 := by
        clear hall hallT hfb hc
        induction ℓ with
        | zero => simp
        | succ m ih =>
          rw [List.replicate_succ, addrVal_cons, ih, pow_succ']
          have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          simp; omega
      rw [← addrVal_fixedBits, hfb, haddr]
    rw [Nat.mod_eq_of_lt (by omega)] at hval
    omega
  classical
  let z := Nat.find hex
  have hz := Nat.find_spec hex
  refine ⟨z, hz.1, hz.2, fun j hj => ?_⟩
  have hnot := Nat.find_min hex hj
  push Not at hnot
  cases hb : c.testBit j
  · exact absurd hb (hnot (lt_trans hj hz.1))
  · rfl

private theorem fixedBits_inc_eq {ℓ c z : ℕ} (hz : z < ℓ) (hz0 : c.testBit z = false)
    (hlow : ∀ j < z, c.testBit j = true) :
    fixedBits ℓ (c + 1) =
      List.replicate z false ++ [true] ++ (fixedBits ℓ c).drop (z + 1) := by
  have hmod : c % 2 ^ z = 2 ^ z - 1 := by
    have hfb : fixedBits z c = List.replicate z true := by
      apply List.ext_getElem
      · simp
      · intro j hj1 _
        simp only [fixedBits_eq_ofFn, List.getElem_ofFn, List.getElem_replicate]
        exact hlow j (by simpa using hj1)
    have haddr : addrVal (List.replicate z true) = 2 ^ z - 1 := by
      clear hz hz0 hlow hfb
      induction z with
      | zero => simp
      | succ m ih =>
        rw [List.replicate_succ, addrVal_cons, ih, pow_succ']
        have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        simp; omega
    rw [← addrVal_fixedBits, hfb, haddr]
  have hdiv_even : (c / 2 ^ z) % 2 = 0 := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at hz0
    rcases Nat.mod_two_eq_zero_or_one (c / 2 ^ z) with h | h
    · exact h
    · exfalso
      have : (1 &&& c / 2 ^ z != 0) = true := by
        rw [Nat.and_comm, Nat.and_one_is_mod, h]; rfl
      exact Bool.noConfusion (this.symm.trans hz0)
  have hc_eq : c = 2 ^ (z + 1) * (c / 2 ^ (z + 1)) + (2 ^ z - 1) := by
    have h1 := Nat.div_add_mod c (2 ^ z)
    have h2 := Nat.div_add_mod (c / 2 ^ z) 2
    rw [hdiv_even, Nat.add_zero] at h2
    rw [Nat.div_div_eq_div_mul, ← pow_succ] at h2
    have hpow : 2 ^ (z + 1) = 2 ^ z * 2 := pow_succ _ _
    rw [hmod, ← h2, ← Nat.mul_assoc, ← hpow] at h1
    exact h1.symm
  have hc1_eq : c + 1 = 2 ^ (z + 1) * (c / 2 ^ (z + 1)) + 2 ^ z := by
    have : 1 ≤ 2 ^ z := Nat.one_le_two_pow; omega
  apply List.ext_getElem
  · simp; omega
  · intro j hj1 hj2
    have hjℓ : j < ℓ := by simpa using hj1
    simp only [fixedBits_eq_ofFn, List.getElem_ofFn]
    by_cases hjz : j < z
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_replicate]
      rw [hc1_eq, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv : (2 ^ (z + 1) * (c / 2 ^ (z + 1)) + 2 ^ z) / 2 ^ j =
          2 * (2 ^ (z - j) * (c / 2 ^ (z + 1)) + 2 ^ (z - 1 - j)) := by
        have h1 : 2 ^ (z + 1) = 2 ^ j * (2 * 2 ^ (z - j)) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        have h2 : 2 ^ z = 2 ^ j * (2 * 2 ^ (z - 1 - j)) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        rw [h1, h2, Nat.mul_assoc, ← Nat.mul_add, Nat.mul_div_cancel_left _ (by positivity),
          Nat.mul_assoc, ← Nat.mul_add]
      rw [hdiv]
      change (1 &&& (2 * _) != 0) = false
      rw [Nat.and_comm, Nat.and_one_is_mod, Nat.mul_mod_right]; rfl
    · by_cases hjeq : j = z
      · subst hjeq
        rw [List.getElem_append_left (by simp),
          List.getElem_append_right (by simp)]
        simp only [List.length_replicate, Nat.sub_self, List.getElem_cons_zero]
        rw [hc1_eq, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hdiv : (2 ^ (j + 1) * (c / 2 ^ (j + 1)) + 2 ^ j) / 2 ^ j =
            2 * (c / 2 ^ (j + 1)) + 1 := by
          rw [show 2 ^ (j + 1) * (c / 2 ^ (j + 1)) + 2 ^ j =
                2 ^ j * (2 * (c / 2 ^ (j + 1)) + 1) by rw [pow_succ]; ring,
            Nat.mul_div_cancel_left _ (by positivity)]
        rw [hdiv]
        change (1 &&& (2 * _ + 1) != 0) = true
        rw [Nat.and_comm, Nat.and_one_is_mod, Nat.mul_add_mod]; rfl
      · have hjgt : z + 1 ≤ j := by omega
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_replicate, List.length_singleton,
          List.getElem_drop, List.getElem_ofFn]
        rw [show z + 1 + (j - (z + 1)) = j by omega]
        have hdiv_eq : (c + 1) / 2 ^ j = c / 2 ^ j := by
          have hpow : 2 ^ j = 2 ^ (z + 1) * 2 ^ (j - (z + 1)) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          congr 1
          have h1 : (c + 1) / 2 ^ (z + 1) = c / 2 ^ (z + 1) := by
            rw [hc1_eq, Nat.mul_add_div (by positivity),
              Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self z)),
              Nat.add_zero]
          exact h1
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdiv_eq]

private theorem ite_write_self {α : Type*} (f : ℤ → α) (h z : ℤ) :
    (if z = h then f h else f z) = f z := by
  by_cases hz : z = h <;> simp [hz]

/-- Operational specification of `readKSub`. -/
theorem computes_readKSub (y : List Bool) {ℓ : ℕ}
    (hy2 : 2 ≤ y.length) (hℓ : ℓ = Nat.log 2 (y.length - 1)) (hℓ2 : 2 ≤ ℓ)
    (tapes : Fin 4 → ℤ → Option Bool) (heads : Fin 4 → ℤ)
    (ht1 : tapes 1 = tapeOfList (List.replicate ℓ true))
    (ht2 : tapes 2 = tapeOfList []) (ht3 : tapes 3 = tapeOfList [])
    (hh1 : heads 1 = 0) (hh2 : heads 2 = 0) (hh3 : heads 3 = 0) :
    let kBits := y.drop (2 ^ ℓ)
    let res : ReadKRes :=
      if kBits.head? = some false then .leadingFalse
      else if ℓ + 1 ≤ kBits.length then .tooLong
      else .short
    ∃ t2' t3' h2' h3',
      readKSub.Computes (listOracle y) tapes heads [] (10 * ℓ ^ 2 + 30 * ℓ + 25) res
        (Function.update (Function.update tapes 2 t2') 3 t3')
        (Function.update (Function.update heads 2 h2') 3 h3') [] ∧
      (res = .short → t3' = tapeOfList kBits ∧ h3' = (kBits.length : ℤ) - 1) := by
  intro kBits res
  have hℓ_lt_pow : ℓ + 1 < 2 ^ ℓ := by
    have haux : ∀ m, 2 ≤ m → m + 1 < 2 ^ m := by
      intro m hm; induction m with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_or_lt_of_le hm with h2 | hgt
        · cases h2; decide
        · have := ih (by omega); rw [pow_succ']; omega
    exact haux ℓ hℓ2
  have h2pow_lt : 2 ^ ℓ < y.length := by
    have := prefixPow2_lt hy2
    simp only [prefixPow2_eq] at this
    rwa [← hℓ] at this
  have hk_pos : 1 ≤ kBits.length := by
    simp only [kBits, List.length_drop]; omega
  -- Helper: finishClear + rew1End from any `c ≤ ℓ`, `a` of length `ℓ + 1`
  have hfinClear : ∀ (r : ReadKRes) (t2 t3 : ℤ → Option Bool) (c : ℕ) (hc : c ≤ ℓ)
      (h2 h3 : ℤ) (a : List Bool),
      Reaches readKSub (listOracle y)
        ⟨.finishClear r, Function.update (Function.update tapes 2 t2) 3 t3,
          Function.update (Function.update (Function.update heads 1 (c : ℤ)) 2 h2) 3 h3, a⟩
        ⟨.finish r, Function.update (Function.update tapes 2 t2) 3 t3,
          Function.update (Function.update heads 2 h2) 3 h3, []⟩
        (a.length + c + 2) := by
    intro r t2 t3 c hc h2 h3 a
    set T := Function.update (Function.update tapes 2 t2) 3 t3
    set H := Function.update (Function.update (Function.update heads 1 (c : ℤ)) 2 h2) 3 h3
    have hpop : ∀ l : List Bool,
        Reaches readKSub (listOracle y) ⟨.finishClear r, T, H, l⟩
          ⟨.finishClear r, T, H, []⟩ l.length := by
      intro l; induction l with
      | nil => exact Reaches.refl _ _ _
      | cons b tl ih =>
        have hs := Reaches.step readKSub (listOracle y) ⟨.finishClear r, T, H, b :: tl⟩
        have hst : readKSub.step (listOracle y) ⟨.finishClear r, T, H, b :: tl⟩ =
            ⟨.finishClear r, T, H, tl⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [readKSub, List.head?_cons, applyAddrOp_pop_cons, tape_write_self]
          exact cfg_mk_eq rfl rfl (by funext t; simp) rfl
        rw [hst] at hs
        exact (hs.trans ih).mono (by simp; omega)
    have hstep1 : readKSub.step (listOracle y) ⟨.finishClear r, T, H, []⟩ =
        ⟨.rew1End r, T,
          Function.update (Function.update (Function.update heads 1 ((c : ℤ) - 1)) 2 h2) 3 h3,
          []⟩ := by
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [readKSub, List.head?_nil, applyAddrOp_hold, tape_write_self]
      refine cfg_mk_eq rfl rfl ?_ rfl
      funext t; fin_cases t <;> simp [H]
    have hrew1 : ∀ p ≤ ℓ,
        Reaches readKSub (listOracle y)
          ⟨.rew1End r, T,
            Function.update (Function.update (Function.update heads 1 ((p : ℤ) - 1)) 2 h2) 3 h3,
            []⟩
          ⟨.rew1End r, T,
            Function.update (Function.update (Function.update heads 1 (-1)) 2 h2) 3 h3, []⟩ p := by
      intro p hp
      induction p with
      | zero => simpa using Reaches.refl readKSub (listOracle y) _
      | succ m ih =>
        have hcast : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
        rw [hcast]
        have hr1 : T 1 (m : ℤ) = some true := by
          simp [T, ht1, tapeOfList_ofNat, show m < ℓ by omega]
        have hs := Reaches.step readKSub (listOracle y)
          ⟨.rew1End r, T,
            Function.update (Function.update (Function.update heads 1 (m : ℤ)) 2 h2) 3 h3, []⟩
        have hst : readKSub.step (listOracle y)
            ⟨.rew1End r, T,
              Function.update (Function.update (Function.update heads 1 (m : ℤ)) 2 h2) 3 h3, []⟩ =
            ⟨.rew1End r, T,
              Function.update (Function.update (Function.update heads 1 ((m : ℤ) - 1)) 2 h2) 3 h3,
              []⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [readKSub, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
            Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2), Function.update_self,
            hr1, applyAddrOp_hold, tape_write_self]
          refine cfg_mk_eq rfl rfl ?_ rfl
          funext t; fin_cases t <;> simp
        rw [hst] at hs
        exact (hs.trans (ih (by omega))).mono (by omega)
    have hstepEnd : readKSub.step (listOracle y)
        ⟨.rew1End r, T,
          Function.update (Function.update (Function.update heads 1 (-1)) 2 h2) 3 h3, []⟩ =
        ⟨.finish r, T, Function.update (Function.update heads 2 h2) 3 h3, []⟩ := by
      have hr1 : T 1 (-1) = none := by
        simp only [T, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
          Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2), ht1]
        exact tapeOfList_of_neg (by omega)
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [readKSub, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
        Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2), Function.update_self,
        hr1, applyAddrOp_hold, tape_write_self]
      refine cfg_mk_eq rfl rfl ?_ rfl
      funext t; fin_cases t <;> simp [hh1]
    have hs1 := Reaches.step readKSub (listOracle y) ⟨.finishClear r, T, H, []⟩
    rw [hstep1] at hs1
    have hsEnd := Reaches.step readKSub (listOracle y)
      ⟨.rew1End r, T,
        Function.update (Function.update (Function.update heads 1 (-1)) 2 h2) 3 h3, []⟩
    rw [hstepEnd] at hsEnd
    exact ((((hpop a).trans hs1).trans (hrew1 c hc)).trans hsEnd).mono (by omega)
  -- Phase 0: `init2` + `rew12` initializes tape `2` to `List.replicate ℓ false = fixedBits ℓ 0`
  have hinit2 : ∀ p ≤ ℓ,
      Reaches readKSub (listOracle y)
        ⟨.init2, Function.update tapes 2 (tapeOfList (List.replicate p false)),
          Function.update (Function.update heads 1 (p : ℤ)) 2 (p : ℤ), []⟩
        ⟨.init2, Function.update tapes 2 (tapeOfList (List.replicate ℓ false)),
          Function.update (Function.update heads 1 (ℓ : ℤ)) 2 (ℓ : ℤ), []⟩ (ℓ - p) := by
    intro p hp
    generalize hrem : ℓ - p = rem
    induction rem generalizing p with
    | zero =>
      have : p = ℓ := by omega
      subst p; exact Reaches.refl _ _ _
    | succ m ih =>
      have hplt : p < ℓ := by omega
      have hr1 : Function.update tapes 2 (tapeOfList (List.replicate p false)) 1 (p : ℤ) =
          some true := by
        simp [ht1, tapeOfList_ofNat, hplt]
      have hs := Reaches.step readKSub (listOracle y)
        ⟨.init2, Function.update tapes 2 (tapeOfList (List.replicate p false)),
          Function.update (Function.update heads 1 (p : ℤ)) 2 (p : ℤ), []⟩
      have hst : readKSub.step (listOracle y)
          ⟨.init2, Function.update tapes 2 (tapeOfList (List.replicate p false)),
            Function.update (Function.update heads 1 (p : ℤ)) 2 (p : ℤ), []⟩ =
          ⟨.init2, Function.update tapes 2 (tapeOfList (List.replicate (p + 1) false)),
            Function.update (Function.update heads 1 ((p + 1 : ℕ) : ℤ)) 2 ((p + 1 : ℕ) : ℤ),
            []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [readKSub, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
          Function.update_self, hr1, applyAddrOp_hold]
        refine cfg_mk_eq rfl ?_ ?_ rfl
        · funext t z; fin_cases t
          · simp [ite_write_self]
          · simp [ite_write_self]
          · have hwr := tapeOfList_update_end (List.replicate p false) false
            rw [List.length_replicate, ← List.replicate_succ'] at hwr
            simpa using congrFun hwr z
          · simp [ite_write_self]
        · funext t; fin_cases t <;> simp
      rw [hst] at hs
      exact (hs.trans (ih (p + 1) (by omega) (by omega))).mono (by omega)
  have hturn12 : readKSub.step (listOracle y)
      ⟨.init2, Function.update tapes 2 (tapeOfList (List.replicate ℓ false)),
        Function.update (Function.update heads 1 (ℓ : ℤ)) 2 (ℓ : ℤ), []⟩ =
      ⟨.rew12, Function.update tapes 2 (tapeOfList (List.replicate ℓ false)),
        Function.update (Function.update heads 1 ((ℓ : ℤ) - 1)) 2 ((ℓ : ℤ) - 1), []⟩ := by
    have hr1 : Function.update tapes 2 (tapeOfList (List.replicate ℓ false)) 1 (ℓ : ℤ) = none := by
      simp only [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2), ht1]
      exact tapeOfList_of_ge (by simp)
    rw [RATMSub.step_of_not_done _ _ rfl]
    simp only [readKSub, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
      Function.update_self, hr1, applyAddrOp_hold, tape_write_self]
    refine cfg_mk_eq rfl rfl ?_ rfl
    funext t; fin_cases t <;> simp
  have hrew12 : ∀ p ≤ ℓ,
      Reaches readKSub (listOracle y)
        ⟨.rew12, Function.update tapes 2 (tapeOfList (List.replicate ℓ false)),
          Function.update (Function.update heads 1 ((p : ℤ) - 1)) 2 ((p : ℤ) - 1), []⟩
        ⟨.rew12, Function.update tapes 2 (tapeOfList (List.replicate ℓ false)),
          Function.update (Function.update heads 1 (-1)) 2 (-1), []⟩ p := by
    intro p hp
    induction p with
    | zero => simpa using Reaches.refl readKSub (listOracle y) _
    | succ m ih =>
      have hcast : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      rw [hcast]
      have hr1 : Function.update tapes 2 (tapeOfList (List.replicate ℓ false)) 1 (m : ℤ) =
          some true := by simp [ht1, tapeOfList_ofNat, show m < ℓ by omega]
      have hs := Reaches.step readKSub (listOracle y)
        ⟨.rew12, Function.update tapes 2 (tapeOfList (List.replicate ℓ false)),
          Function.update (Function.update heads 1 (m : ℤ)) 2 (m : ℤ), []⟩
      have hst : readKSub.step (listOracle y)
          ⟨.rew12, Function.update tapes 2 (tapeOfList (List.replicate ℓ false)),
            Function.update (Function.update heads 1 (m : ℤ)) 2 (m : ℤ), []⟩ =
          ⟨.rew12, Function.update tapes 2 (tapeOfList (List.replicate ℓ false)),
            Function.update (Function.update heads 1 ((m : ℤ) - 1)) 2 ((m : ℤ) - 1), []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [readKSub, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
          Function.update_self, hr1, applyAddrOp_hold, tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext t; fin_cases t <;> simp
      rw [hst] at hs
      exact (hs.trans (ih (by omega))).mono (by omega)
  have hdone12 : readKSub.step (listOracle y)
      ⟨.rew12, Function.update tapes 2 (tapeOfList (List.replicate ℓ false)),
        Function.update (Function.update heads 1 (-1)) 2 (-1), []⟩ =
      ⟨.seek2 true, Function.update tapes 2 (tapeOfList (fixedBits ℓ 0)), heads, []⟩ := by
    have hr1 : Function.update tapes 2 (tapeOfList (List.replicate ℓ false)) 1 (-1) = none := by
      simp only [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2), ht1]
      exact tapeOfList_of_neg (by omega)
    have hfb0 : fixedBits ℓ 0 = List.replicate ℓ false := by
      apply List.ext_getElem <;> simp
    rw [RATMSub.step_of_not_done _ _ rfl]
    simp only [readKSub, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
      Function.update_self, hr1, applyAddrOp_hold, tape_write_self, hfb0]
    refine cfg_mk_eq rfl rfl ?_ rfl
    funext t; fin_cases t <;> simp [hh1, hh2]
  have hphase0 : Reaches readKSub (listOracle y) ⟨.init2, tapes, heads, []⟩
      ⟨.seek2 true, Function.update tapes 2 (tapeOfList (fixedBits ℓ 0)), heads, []⟩ (2 * ℓ +
        2) := by
    have h0 := hinit2 0 (Nat.zero_le ℓ)
    have ht0 : Function.update tapes 2 (tapeOfList (List.replicate 0 false)) = tapes := by
      funext t z; fin_cases t <;> simp [ht2]
    have hh0 : Function.update (Function.update heads 1 (0 : ℤ)) 2 0 = heads := by
      funext t; fin_cases t <;> simp [hh1, hh2]
    simp only [Nat.cast_zero, Nat.sub_zero, ht0, hh0] at h0
    have h1 := Reaches.step readKSub (listOracle y)
      ⟨.init2, Function.update tapes 2 (tapeOfList (List.replicate ℓ false)),
        Function.update (Function.update heads 1 (ℓ : ℤ)) 2 (ℓ : ℤ), []⟩
    rw [hturn12] at h1
    have h2 := hrew12 ℓ le_rfl
    have h3 := Reaches.step readKSub (listOracle y)
      ⟨.rew12, Function.update tapes 2 (tapeOfList (List.replicate ℓ false)),
        Function.update (Function.update heads 1 (-1)) 2 (-1), []⟩
    rw [hdone12] at h3
    exact (((h0.trans h1).trans h2).trans h3).mono (by omega)
  -- Helper: from `.seek2 first` at counter `c ≤ ℓ`, reach `.qry first` with `addr = fixedBits ℓ c
  -- ++ [true]`
  have hseekPush : ∀ (first : Bool) (c : ℕ) (t3 : ℤ → Option Bool) (h1 h3 : ℤ),
      let T := Function.update (Function.update tapes 2 (tapeOfList (fixedBits ℓ c))) 3 t3
      let H := Function.update (Function.update (Function.update heads 1 h1) 2 0) 3 h3
      Reaches readKSub (listOracle y) ⟨.seek2 first, T, H, []⟩
        ⟨.qry first, T, H, fixedBits ℓ c ++ [true]⟩ (2 * ℓ + 2) := by
    intro first c t3 h1 h3 T H
    have hsk : ∀ p ≤ ℓ,
        Reaches readKSub (listOracle y)
          ⟨.seek2 first, T, Function.update H 2 (p : ℤ), []⟩
          ⟨.seek2 first, T, Function.update H 2 (ℓ : ℤ), []⟩ (ℓ - p) := by
      intro p hp
      generalize hrem : ℓ - p = rem
      induction rem generalizing p with
      | zero =>
        have : p = ℓ := by omega
        subst p; exact Reaches.refl _ _ _
      | succ m ih =>
        have hplt : p < ℓ := by omega
        have hr2 : T 2 (p : ℤ) = some (c.testBit p) := by
          simp [T, tapeOfList_ofNat, hplt]
        have hs := Reaches.step readKSub (listOracle y)
          ⟨.seek2 first, T, Function.update H 2 (p : ℤ), []⟩
        have hst : readKSub.step (listOracle y)
            ⟨.seek2 first, T, Function.update H 2 (p : ℤ), []⟩ =
            ⟨.seek2 first, T, Function.update H 2 ((p + 1 : ℕ) : ℤ), []⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [readKSub, Function.update_self, hr2, applyAddrOp_hold, tape_write_self]
          refine cfg_mk_eq rfl rfl ?_ rfl
          funext t; fin_cases t <;> simp
        rw [hst] at hs
        exact (hs.trans (ih (p + 1) (by omega) (by omega))).mono (by omega)
    have hturn : readKSub.step (listOracle y) ⟨.seek2 first, T, Function.update H 2 (ℓ : ℤ), []⟩ =
        ⟨.push2 first, T, Function.update H 2 ((ℓ : ℤ) - 1), [true]⟩ := by
      have hr2 : T 2 (ℓ : ℤ) = none := by
        simp only [T, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3), Function.update_self]
        exact tapeOfList_of_ge (by simp)
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [readKSub, Function.update_self, hr2, applyAddrOp_push,
        tape_write_self]
      refine cfg_mk_eq rfl rfl ?_ rfl
      funext t; fin_cases t <;> simp
    have hpsh : ∀ p ≤ ℓ,
        Reaches readKSub (listOracle y)
          ⟨.push2 first, T, Function.update H 2 ((p : ℤ) - 1), (fixedBits ℓ c).drop p ++ [true]⟩
          ⟨.push2 first, T, Function.update H 2 (-1), fixedBits ℓ c ++ [true]⟩ p := by
      intro p hp
      induction p with
      | zero => simpa using Reaches.refl readKSub (listOracle y) _
      | succ m ih =>
        have hmlt : m < ℓ := by omega
        have hcast : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
        rw [hcast]
        have hr2 : T 2 (m : ℤ) = some (c.testBit m) := by
          simp [T, tapeOfList_ofNat, hmlt]
        have hdrop : c.testBit m :: ((fixedBits ℓ c).drop (m + 1) ++ [true]) =
            (fixedBits ℓ c).drop m ++ [true] := by
          rw [← List.cons_append]
          congr 1
          symm
          rw [List.drop_eq_getElem_cons (by simp [hmlt])]
          simp
        have hs := Reaches.step readKSub (listOracle y)
          ⟨.push2 first, T, Function.update H 2 (m : ℤ), (fixedBits ℓ c).drop (m + 1) ++ [true]⟩
        have hst : readKSub.step (listOracle y)
            ⟨.push2 first, T, Function.update H 2 (m : ℤ), (fixedBits ℓ c).drop (m + 1) ++ [true]⟩ =
            ⟨.push2 first, T, Function.update H 2 ((m : ℤ) - 1),
              (fixedBits ℓ c).drop m ++ [true]⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [readKSub, Function.update_self, hr2, applyAddrOp_push,
            tape_write_self, hdrop]
          refine cfg_mk_eq rfl rfl ?_ rfl
          funext t; fin_cases t <;> simp
        rw [hst] at hs
        exact (hs.trans (ih (by omega))).mono (by omega)
    have hback : readKSub.step (listOracle y)
        ⟨.push2 first, T, Function.update H 2 (-1), fixedBits ℓ c ++ [true]⟩ =
        ⟨.qry first, T, H, fixedBits ℓ c ++ [true]⟩ := by
      have hr2 : T 2 (-1) = none := by
        simp only [T, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3), Function.update_self]
        exact tapeOfList_of_neg (by omega)
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [readKSub, Function.update_self, hr2, applyAddrOp_hold, tape_write_self]
      refine cfg_mk_eq rfl rfl ?_ rfl
      funext t; fin_cases t <;> simp [H]
    have hs0 := hsk 0 (Nat.zero_le ℓ)
    have hH0 : Function.update H 2 (0 : ℤ) = H := by funext t; fin_cases t <;> simp [H]
    simp only [Nat.cast_zero, Nat.sub_zero, hH0] at hs0
    have hs1 := Reaches.step readKSub (listOracle y) ⟨.seek2 first, T, Function.update H 2 (ℓ : ℤ),
      []⟩
    rw [hturn] at hs1
    have hs2 := hpsh ℓ le_rfl
    simp only [show (fixedBits ℓ c).drop ℓ = [] by simp [length_fixedBits],
      List.nil_append] at hs2
    have hs3 := Reaches.step readKSub (listOracle y)
      ⟨.push2 first, T, Function.update H 2 (-1), fixedBits ℓ c ++ [true]⟩
    rw [hback] at hs3
    exact (((hs0.trans hs1).trans hs2).trans hs3).mono (by omega)
  -- Helper: `.clearAddr` + `.inc2` + `.rew2` advances `c` to `c + 1` (for `c < ℓ`, so `c + 1 < 2 ^
  -- ℓ`)
  have hclearInc : ∀ (c : ℕ) (hc : c < ℓ) (t3 : ℤ → Option Bool) (h1 h3 : ℤ) (a : List Bool),
      Reaches readKSub (listOracle y)
        ⟨.clearAddr, Function.update (Function.update tapes 2 (tapeOfList (fixedBits ℓ c))) 3 t3,
          Function.update (Function.update (Function.update heads 1 h1) 2 0) 3 h3, a⟩
        ⟨.seek2 false,
          Function.update (Function.update tapes 2 (tapeOfList (fixedBits ℓ (c + 1)))) 3 t3,
          Function.update (Function.update (Function.update heads 1 h1) 2 0) 3 h3, []⟩
        (a.length + 2 * ℓ + 4) := by
    intro c hc t3 h1 h3 a
    set H := Function.update (Function.update (Function.update heads 1 h1) 2 0) 3 h3
    let MkT (bs : List Bool) := Function.update (Function.update tapes 2 (tapeOfList bs)) 3 t3
    have hpop : ∀ l : List Bool,
        Reaches readKSub (listOracle y) ⟨.clearAddr, MkT (fixedBits ℓ c), H, l⟩
          ⟨.clearAddr, MkT (fixedBits ℓ c), H, []⟩ l.length := by
      intro l; induction l with
      | nil => exact Reaches.refl _ _ _
      | cons b tl ih =>
        have hs := Reaches.step readKSub (listOracle y) ⟨.clearAddr, MkT (fixedBits ℓ c), H,
          b :: tl⟩
        have hst : readKSub.step (listOracle y) ⟨.clearAddr, MkT (fixedBits ℓ c), H, b :: tl⟩ =
            ⟨.clearAddr, MkT (fixedBits ℓ c), H, tl⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [readKSub, List.head?_cons, applyAddrOp_pop_cons, tape_write_self]
          exact cfg_mk_eq rfl rfl (by funext t; simp) rfl
        rw [hst] at hs
        exact (hs.trans ih).mono (by simp; omega)
    have htoInc : readKSub.step (listOracle y) ⟨.clearAddr, MkT (fixedBits ℓ c), H, []⟩ =
        ⟨.inc2, MkT (fixedBits ℓ c), H, []⟩ := by
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [readKSub, List.head?_nil, applyAddrOp_hold, tape_write_self]
      exact cfg_mk_eq rfl rfl (by funext t; simp) rfl
    obtain ⟨z, hzℓ, hz0, hlow⟩ := trailingOnes_lt_of_lt_two_pow (by omega : c + 1 < 2 ^ ℓ)
    have hflip : ∀ p ≤ z,
        Reaches readKSub (listOracle y)
          ⟨.inc2, MkT (List.replicate p false ++ (fixedBits ℓ c).drop p),
            Function.update H 2 (p : ℤ), []⟩
          ⟨.inc2, MkT (List.replicate z false ++ (fixedBits ℓ c).drop z),
            Function.update H 2 (z : ℤ), []⟩ (z - p) := by
      intro p hp
      generalize hrem : z - p = rem
      induction rem generalizing p with
      | zero =>
        have hpz : p = z := by omega
        subst p; exact Reaches.refl _ _ _
      | succ m ih =>
        have hpz : p < z := by omega
        have hpℓ : p < ℓ := lt_trans hpz hzℓ
        have hread : MkT (List.replicate p false ++ (fixedBits ℓ c).drop p) 2 (p : ℤ) =
            some true := by
          simp only [MkT, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3), Function.update_self,
            tapeOfList_ofNat]
          rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
            List.getElem?_drop, Nat.add_zero]
          simp [hpℓ, hlow p hpz]
        have hwr_eq :
            (fun x => if x = (p : ℤ) then some false
              else tapeOfList (List.replicate p false ++ (fixedBits ℓ c).drop p) x) =
            tapeOfList (List.replicate (p + 1) false ++ (fixedBits ℓ c).drop (p + 1)) := by
          have hset := tapeOfList_update_set
            (List.replicate p false ++ (fixedBits ℓ c).drop p)
            (i := p) (by simp; omega) false
          have hlist : (List.replicate p false ++ (fixedBits ℓ c).drop p).set p false =
              List.replicate (p + 1) false ++ (fixedBits ℓ c).drop (p + 1) := by
            rw [List.set_append, ite_eq_right_iff.2 (fun h => by simp at h), List.length_replicate,
              Nat.sub_self,
              List.drop_eq_getElem_cons (by simp [hpℓ]), List.set_cons_zero,
              List.replicate_succ', List.append_assoc, List.singleton_append]
          rwa [hlist] at hset
        have hs := Reaches.step readKSub (listOracle y)
          ⟨.inc2, MkT (List.replicate p false ++ (fixedBits ℓ c).drop p),
            Function.update H 2 (p : ℤ), []⟩
        have hst : readKSub.step (listOracle y)
            ⟨.inc2, MkT (List.replicate p false ++ (fixedBits ℓ c).drop p),
              Function.update H 2 (p : ℤ), []⟩ =
            ⟨.inc2, MkT (List.replicate (p + 1) false ++ (fixedBits ℓ c).drop (p + 1)),
              Function.update H 2 ((p + 1 : ℕ) : ℤ), []⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [readKSub, Function.update_self, hread, applyAddrOp_hold]
          refine cfg_mk_eq rfl ?_ ?_ rfl
          · funext t x; fin_cases t
            · simp [MkT, ite_write_self]
            · simp [MkT, ite_write_self]
            · simpa [MkT] using congrFun hwr_eq x
            · simp [MkT, ite_write_self]
          · funext t; fin_cases t <;> simp
        rw [hst] at hs
        exact (hs.trans (ih (p + 1) (by omega) (by omega))).mono (by omega)
    have hsetZ : readKSub.step (listOracle y)
        ⟨.inc2, MkT (List.replicate z false ++ (fixedBits ℓ c).drop z),
          Function.update H 2 (z : ℤ), []⟩ =
        ⟨.rew2, MkT (fixedBits ℓ (c + 1)), Function.update H 2 ((z : ℤ) - 1), []⟩ := by
      have hread : MkT (List.replicate z false ++ (fixedBits ℓ c).drop z) 2 (z : ℤ) =
          some false := by
        simp only [MkT, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3), Function.update_self,
          tapeOfList_ofNat]
        rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
          List.getElem?_drop, Nat.add_zero]
        simp [hzℓ, hz0]
      have hwr_eq :
          (fun x => if x = (z : ℤ) then some true
            else tapeOfList (List.replicate z false ++ (fixedBits ℓ c).drop z) x) =
          tapeOfList (fixedBits ℓ (c + 1)) := by
        have hset := tapeOfList_update_set
          (List.replicate z false ++ (fixedBits ℓ c).drop z)
          (i := z) (by simp; omega) true
        have hlist : (List.replicate z false ++ (fixedBits ℓ c).drop z).set z true =
            fixedBits ℓ (c + 1) := by
          rw [fixedBits_inc_eq hzℓ hz0 hlow, List.set_append,
            ite_eq_right_iff.2 (fun h => by simp at h),
            List.length_replicate, Nat.sub_self,
            List.drop_eq_getElem_cons (by simp [hzℓ]), List.set_cons_zero,
            List.append_assoc, List.singleton_append]
        rwa [hlist] at hset
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [readKSub, Function.update_self, hread, applyAddrOp_hold]
      refine cfg_mk_eq rfl ?_ ?_ rfl
      · funext t x; fin_cases t
        · simp [MkT, ite_write_self]
        · simp [MkT, ite_write_self]
        · simpa [MkT] using congrFun hwr_eq x
        · simp [MkT, ite_write_self]
      · funext t; fin_cases t <;> simp
    have hrew : ∀ p ≤ ℓ,
        Reaches readKSub (listOracle y)
          ⟨.rew2, MkT (fixedBits ℓ (c + 1)), Function.update H 2 ((p : ℤ) - 1), []⟩
          ⟨.rew2, MkT (fixedBits ℓ (c + 1)), Function.update H 2 (-1), []⟩ p := by
      intro p hp
      induction p with
      | zero => simpa using Reaches.refl readKSub (listOracle y) _
      | succ m ih =>
        have hcast : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
        rw [hcast]
        have hr2 : MkT (fixedBits ℓ (c + 1)) 2 (m : ℤ) = some ((c + 1).testBit m) := by
          simp [MkT, tapeOfList_ofNat, show m < ℓ by omega]
        have hs := Reaches.step readKSub (listOracle y)
          ⟨.rew2, MkT (fixedBits ℓ (c + 1)), Function.update H 2 (m : ℤ), []⟩
        have hst : readKSub.step (listOracle y)
            ⟨.rew2, MkT (fixedBits ℓ (c + 1)), Function.update H 2 (m : ℤ), []⟩ =
            ⟨.rew2, MkT (fixedBits ℓ (c + 1)), Function.update H 2 ((m : ℤ) - 1), []⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [readKSub, Function.update_self, hr2, applyAddrOp_hold, tape_write_self]
          refine cfg_mk_eq rfl rfl ?_ rfl
          funext t; fin_cases t <;> simp
        rw [hst] at hs
        exact (hs.trans (ih (by omega))).mono (by omega)
    have hrewEnd : readKSub.step (listOracle y)
        ⟨.rew2, MkT (fixedBits ℓ (c + 1)), Function.update H 2 (-1), []⟩ =
        ⟨.seek2 false, MkT (fixedBits ℓ (c + 1)), H, []⟩ := by
      have hr2 : MkT (fixedBits ℓ (c + 1)) 2 (-1) = none := by
        simp only [MkT, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3), Function.update_self]
        exact tapeOfList_of_neg (by omega)
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [readKSub, Function.update_self, hr2, applyAddrOp_hold, tape_write_self]
      refine cfg_mk_eq rfl rfl ?_ rfl
      funext t; fin_cases t <;> simp [H]
    have hH0 : Function.update H 2 (0 : ℤ) = H := by funext t; fin_cases t <;> simp [H]
    have hs1 := Reaches.step readKSub (listOracle y) ⟨.clearAddr, MkT (fixedBits ℓ c), H, []⟩
    rw [htoInc] at hs1
    have hs2 := hflip 0 (Nat.zero_le z)
    simp only [Nat.cast_zero, Nat.sub_zero, List.replicate_zero, List.drop_zero,
      List.nil_append, hH0] at hs2
    have hs3 := Reaches.step readKSub (listOracle y)
      ⟨.inc2, MkT (List.replicate z false ++ (fixedBits ℓ c).drop z),
        Function.update H 2 (z : ℤ), []⟩
    rw [hsetZ] at hs3
    have hs4 := hrew z hzℓ.le
    have hs5 := Reaches.step readKSub (listOracle y)
      ⟨.rew2, MkT (fixedBits ℓ (c + 1)), Function.update H 2 (-1), []⟩
    rw [hrewEnd] at hs5
    exact ((((((hpop a).trans hs1).trans hs2).trans hs3).trans hs4).trans hs5).mono (by omega)
  -- Helper: address value of `fixedBits ℓ c ++ [true]` is `2 ^ ℓ + c` when `c < 2 ^ ℓ`
  have haddrVal : ∀ c < 2 ^ ℓ, addrVal (fixedBits ℓ c ++ [true]) = 2 ^ ℓ + c := by
    intro c hc
    have haux : ∀ (l : List Bool), addrVal (l ++ [true]) = addrVal l + 2 ^ l.length := by
      intro l; induction l with
      | nil => simp
      | cons b tl ih =>
        rw [List.cons_append, addrVal_cons, addrVal_cons, ih, List.length_cons, pow_succ']
        omega
    rw [haux, addrVal_fixedBits, Nat.mod_eq_of_lt hc]
    simp; omega
  -- Case split on `kBits.head?`
  cases hkb0 : kBits with
  | nil =>
    rw [hkb0] at hk_pos; simp at hk_pos
  | cons b0 ktl =>
    have hb0_qry : listOracle y (2 ^ ℓ) = some b0 := by
      rw [listOracle_eq_getElem?, List.getElem?_eq_getElem h2pow_lt]
      have h0 : kBits[0]? = some b0 := by simp [hkb0]
      rw [show kBits = y.drop (2 ^ ℓ) from rfl, List.getElem?_drop, Nat.add_zero,
        List.getElem?_eq_getElem h2pow_lt] at h0
      exact h0
    cases b0
    · -- Case 1: `kBits.head? = some false` → `.leadingFalse`
      have hres_eq : res = .leadingFalse := by simp [res, hkb0]
      rw [hres_eq]
      have hsp := hseekPush true 0 (tapeOfList []) 0 0
      have hT0 : Function.update (Function.update tapes 2 (tapeOfList (fixedBits ℓ 0))) 3
          (tapeOfList []) = Function.update tapes 2 (tapeOfList (fixedBits ℓ 0)) := by
        funext t z; fin_cases t <;> simp [ht3]
      have hH0 : Function.update (Function.update (Function.update heads 1 0) 2 0) 3 0 = heads := by
        funext t; fin_cases t <;> simp [hh1, hh2, hh3]
      rw [hT0, hH0] at hsp
      have hqStep := Reaches.step readKSub (listOracle y)
        ⟨.qry true, Function.update tapes 2 (tapeOfList (fixedBits ℓ 0)), heads,
          fixedBits ℓ 0 ++ [true]⟩
      have hqEq : readKSub.step (listOracle y)
          ⟨.qry true, Function.update tapes 2 (tapeOfList (fixedBits ℓ 0)), heads,
            fixedBits ℓ 0 ++ [true]⟩ =
          ⟨.finishClear .leadingFalse, Function.update tapes 2 (tapeOfList (fixedBits ℓ 0)),
            heads, fixedBits ℓ 0 ++ [true]⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [readKSub, ↓reduceIte, haddrVal 0 (by positivity), Nat.add_zero, hb0_qry,
          Bool.not_false, Bool.and_self, applyAddrOp_hold, tape_write_self]
        exact cfg_mk_eq rfl rfl (by funext t; simp) rfl
      rw [hqEq] at hqStep
      have hfc := hfinClear .leadingFalse (tapeOfList (fixedBits ℓ 0)) (tapeOfList []) 0
        (Nat.zero_le ℓ) 0 0 (fixedBits ℓ 0 ++ [true])
      have hH0' : Function.update (Function.update heads 2 0) 3 0 = heads := by
        funext t; fin_cases t <;> simp [hh2, hh3]
      simp only [Nat.cast_zero, hT0, hH0] at hfc
      rw [← hT0] at hfc
      refine ⟨tapeOfList (fixedBits ℓ 0), tapeOfList [], 0, 0, ?_, by intro h; cases h⟩
      have hlen_a : (fixedBits ℓ 0 ++ [true]).length = ℓ + 1 := by simp
      rw [hlen_a] at hfc
      have hall := ((hphase0.trans hsp).trans hqStep).trans (by simpa [hT0] using hfc)
      have hall' := hall.mono (T₂ := 10 * ℓ ^ 2 + 30 * ℓ + 25) (by nlinarith)
      rw [hT0]
      exact hall'.toComputes rfl
    · -- Case 2: `kBits.head? = some true`
      -- Loop invariant: for `0 ≤ c ≤ min kBits.length ℓ`, reach `.seek2 (c == 0)` with
      -- `tapes 2 = fixedBits ℓ c`, `tapes 3 = kBits.take c`, `heads 1 = c`, `heads 2 = 0`, `heads 3
      -- = c`.
      have hloop : ∀ c ≤ min kBits.length ℓ,
          Reaches readKSub (listOracle y)
            ⟨.seek2 true, Function.update tapes 2 (tapeOfList (fixedBits ℓ 0)), heads, []⟩
            ⟨.seek2 (decide (c = 0)),
              Function.update (Function.update tapes 2 (tapeOfList (fixedBits ℓ c))) 3
                (tapeOfList (kBits.take c)),
              Function.update (Function.update (Function.update heads 1 (c : ℤ)) 2 0) 3 (c : ℤ),
              []⟩
            (c * (5 * ℓ + 10)) := by
        intro c hc
        induction c with
        | zero =>
          have hT0 : Function.update (Function.update tapes 2 (tapeOfList (fixedBits ℓ 0))) 3
              (tapeOfList (kBits.take 0)) =
              Function.update tapes 2 (tapeOfList (fixedBits ℓ 0)) := by
            funext t z; fin_cases t <;> simp [ht3]
          have hH0 : Function.update (Function.update (Function.update heads 1 (0 : ℤ)) 2 0) 3 0 =
              heads := by funext t; fin_cases t <;> simp [hh1, hh2, hh3]
          simp only [Nat.cast_zero, Nat.zero_mul, decide_true, hT0, hH0]
          exact Reaches.refl readKSub (listOracle y) _
        | succ m ih =>
          have hm_le : m ≤ min kBits.length ℓ := by omega
          have hm_k : m < kBits.length := by omega
          have hm_ℓ : m < ℓ := by omega
          have hm_pow : m < 2 ^ ℓ := lt_trans hm_ℓ (by omega)
          have hprev := ih hm_le
          have hsp := hseekPush (decide (m = 0)) m (tapeOfList (kBits.take m)) (m : ℤ) (m : ℤ)
          have hbit_y : listOracle y (2 ^ ℓ + m) = some kBits[m] := by
            have hlt : 2 ^ ℓ + m < y.length := by
              simp only [kBits, List.length_drop] at hm_k; omega
            rw [listOracle_eq_getElem?, List.getElem?_eq_getElem hlt]
            congr 1
            simp [kBits]
          have hnot_lf : (decide (m = 0) && !kBits[m]) = false := by
            cases m with
            | zero => simp [hkb0]
            | succ _ => simp
          have hr1 : Function.update (Function.update tapes 2 (tapeOfList (fixedBits ℓ m))) 3
              (tapeOfList (kBits.take m)) 1 (m : ℤ) = some true := by
            simp [ht1, tapeOfList_ofNat, hm_ℓ]
          have htake_succ : kBits.take m ++ [kBits[m]] = kBits.take (m + 1) := by
            rw [List.take_add_one, List.getElem?_eq_getElem hm_k, Option.toList_some]
          have hqStep := Reaches.step readKSub (listOracle y)
            ⟨.qry (decide (m = 0)),
              Function.update (Function.update tapes 2 (tapeOfList (fixedBits ℓ m))) 3
                (tapeOfList (kBits.take m)),
              Function.update (Function.update (Function.update heads 1 (m : ℤ)) 2 0) 3 (m : ℤ),
              fixedBits ℓ m ++ [true]⟩
          have hqEq : readKSub.step (listOracle y)
              ⟨.qry (decide (m = 0)),
                Function.update (Function.update tapes 2 (tapeOfList (fixedBits ℓ m))) 3
                  (tapeOfList (kBits.take m)),
                Function.update (Function.update (Function.update heads 1 (m : ℤ)) 2 0) 3 (m : ℤ),
                fixedBits ℓ m ++ [true]⟩ =
              ⟨.clearAddr,
                Function.update (Function.update tapes 2 (tapeOfList (fixedBits ℓ m))) 3
                  (tapeOfList (kBits.take (m + 1))),
                Function.update (Function.update (Function.update heads 1 ((m + 1 : ℕ) : ℤ)) 2 0) 3
                  ((m + 1 : ℕ) : ℤ),
                fixedBits ℓ m ++ [true]⟩ := by
            rw [RATMSub.step_of_not_done _ _ rfl]
            simp only [readKSub, ↓reduceIte, haddrVal m hm_pow, hbit_y, hnot_lf,
              Bool.false_eq_true, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
              Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2), Function.update_self,
              hr1, applyAddrOp_hold]
            refine cfg_mk_eq rfl ?_ ?_ rfl
            · funext t z; fin_cases t
              · simp [ite_write_self]
              · simp [ite_write_self]
              · simp [ite_write_self]
              · have hwr := tapeOfList_update_end (kBits.take m) kBits[m]
                rw [List.length_take_of_le hm_k.le, htake_succ] at hwr
                simpa using congrFun hwr z
            · funext t; fin_cases t <;> simp
          rw [hqEq] at hqStep
          have hci := hclearInc m hm_ℓ (tapeOfList (kBits.take (m + 1)))
            ((m + 1 : ℕ) : ℤ) ((m + 1 : ℕ) : ℤ) (fixedBits ℓ m ++ [true])
          have hlen_a : (fixedBits ℓ m ++ [true]).length = ℓ + 1 := by simp
          rw [hlen_a] at hci
          have hne0 : decide (m + 1 = 0) = false := by simp
          rw [hne0]
          exact (((hprev.trans hsp).trans hqStep).trans hci).mono (by nlinarith)
      by_cases hlong : ℓ + 1 ≤ kBits.length
      · -- Case 2a: `ℓ + 1 ≤ kBits.length` → `.tooLong`
        have hres_eq : res = .tooLong := by
          have hh : kBits.head? ≠ some false := by simp [hkb0]
          simp [res, hh, hlong]
        rw [hres_eq]
        have hl := hloop ℓ (by omega)
        have hsp := hseekPush (decide (ℓ = 0)) ℓ (tapeOfList (kBits.take ℓ)) (ℓ : ℤ) (ℓ : ℤ)
        have hℓ_pow : ℓ < 2 ^ ℓ := by omega
        have hbit_y : listOracle y (2 ^ ℓ + ℓ) = some kBits[ℓ] := by
          have hlt : 2 ^ ℓ + ℓ < y.length := by
            simp only [kBits, List.length_drop] at hlong; omega
          rw [listOracle_eq_getElem?, List.getElem?_eq_getElem hlt]
          congr 1; simp [kBits]
        have hnot_lf : (decide (ℓ = 0) && !kBits[ℓ]) = false := by
          have : ℓ ≠ 0 := by omega
          simp [this]
        have hr1 : Function.update (Function.update tapes 2 (tapeOfList (fixedBits ℓ ℓ))) 3
            (tapeOfList (kBits.take ℓ)) 1 (ℓ : ℤ) = none := by
          simp only [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
            Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2), ht1]
          exact tapeOfList_of_ge (by simp)
        have hqStep := Reaches.step readKSub (listOracle y)
          ⟨.qry (decide (ℓ = 0)),
            Function.update (Function.update tapes 2 (tapeOfList (fixedBits ℓ ℓ))) 3
              (tapeOfList (kBits.take ℓ)),
            Function.update (Function.update (Function.update heads 1 (ℓ : ℤ)) 2 0) 3 (ℓ : ℤ),
            fixedBits ℓ ℓ ++ [true]⟩
        have hqEq : readKSub.step (listOracle y)
            ⟨.qry (decide (ℓ = 0)),
              Function.update (Function.update tapes 2 (tapeOfList (fixedBits ℓ ℓ))) 3
                (tapeOfList (kBits.take ℓ)),
              Function.update (Function.update (Function.update heads 1 (ℓ : ℤ)) 2 0) 3 (ℓ : ℤ),
              fixedBits ℓ ℓ ++ [true]⟩ =
            ⟨.finishClear .tooLong,
              Function.update (Function.update tapes 2 (tapeOfList (fixedBits ℓ ℓ))) 3
                (tapeOfList (kBits.take ℓ)),
              Function.update (Function.update (Function.update heads 1 (ℓ : ℤ)) 2 0) 3 (ℓ : ℤ),
              fixedBits ℓ ℓ ++ [true]⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [readKSub, ↓reduceIte, haddrVal ℓ hℓ_pow, hbit_y, hnot_lf,
            Bool.false_eq_true, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
            Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2), Function.update_self,
            hr1, applyAddrOp_hold, tape_write_self]
          exact cfg_mk_eq rfl rfl (by funext t; simp) rfl
        rw [hqEq] at hqStep
        have hfc := hfinClear .tooLong (tapeOfList (fixedBits ℓ ℓ)) (tapeOfList (kBits.take ℓ))
          ℓ le_rfl 0 (ℓ : ℤ) (fixedBits ℓ ℓ ++ [true])
        have hlen_a : (fixedBits ℓ ℓ ++ [true]).length = ℓ + 1 := by simp
        rw [hlen_a] at hfc
        refine ⟨tapeOfList (fixedBits ℓ ℓ), tapeOfList (kBits.take ℓ), 0, (ℓ : ℤ), ?_,
          by intro h; cases h⟩
        exact ((((hphase0.trans hl).trans hsp).trans hqStep).trans hfc).mono
          (by nlinarith) |>.toComputes rfl
      · -- Case 2b: `1 ≤ kBits.length ≤ ℓ` → `.short`
        have hk_le : kBits.length ≤ ℓ := by omega
        have hres_eq : res = .short := by
          have hh : kBits.head? ≠ some false := by simp [hkb0]
          simp [res, hh, hlong]
        rw [hres_eq]
        set c := kBits.length
        have hl := hloop c (by omega)
        simp only [show kBits.take c = kBits from List.take_length] at hl
        have hsp := hseekPush (decide (c = 0)) c (tapeOfList kBits) (c : ℤ) (c : ℤ)
        have hc_pow : c < 2 ^ ℓ := by omega
        have hnone_y : listOracle y (2 ^ ℓ + c) = none := by
          have hlen_y : y.length ≤ 2 ^ ℓ + c := by simp only [c, kBits, List.length_drop]; omega
          rw [listOracle_eq_getElem?, List.getElem?_eq_none hlen_y]
        have hqStep := Reaches.step readKSub (listOracle y)
          ⟨.qry (decide (c = 0)),
            Function.update (Function.update tapes 2 (tapeOfList (fixedBits ℓ c))) 3
              (tapeOfList kBits),
            Function.update (Function.update (Function.update heads 1 (c : ℤ)) 2 0) 3 (c : ℤ),
            fixedBits ℓ c ++ [true]⟩
        have hqEq : readKSub.step (listOracle y)
            ⟨.qry (decide (c = 0)),
              Function.update (Function.update tapes 2 (tapeOfList (fixedBits ℓ c))) 3
                (tapeOfList kBits),
              Function.update (Function.update (Function.update heads 1 (c : ℤ)) 2 0) 3 (c : ℤ),
              fixedBits ℓ c ++ [true]⟩ =
            ⟨.finishClear .short,
              Function.update (Function.update tapes 2 (tapeOfList (fixedBits ℓ c))) 3
                (tapeOfList kBits),
              Function.update (Function.update (Function.update heads 1 (c : ℤ)) 2 0) 3
                ((c : ℤ) - 1),
              fixedBits ℓ c ++ [true]⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [readKSub, ↓reduceIte, haddrVal c hc_pow, hnone_y, applyAddrOp_hold,
            tape_write_self]
          refine cfg_mk_eq rfl rfl ?_ rfl
          funext t; fin_cases t <;> simp
        rw [hqEq] at hqStep
        have hfc := hfinClear .short (tapeOfList (fixedBits ℓ c)) (tapeOfList kBits)
          c hk_le 0 ((c : ℤ) - 1) (fixedBits ℓ c ++ [true])
        have hlen_a : (fixedBits ℓ c ++ [true]).length = ℓ + 1 := by simp
        rw [hlen_a] at hfc
        refine ⟨tapeOfList (fixedBits ℓ c), tapeOfList kBits, 0, ((c : ℤ) - 1), ?_,
          fun _ => ⟨by rw [hkb0], by simp [c, hkb0]⟩⟩
        have hbound : 2 * ℓ + 2 + c * (5 * ℓ + 10) + (2 * ℓ + 2) + 1 + (ℓ + 1 + c + 2) ≤
            10 * ℓ ^ 2 + 30 * ℓ + 25 := by nlinarith
        exact (((((hphase0.trans hl).trans hsp).trans hqStep).trans hfc).mono hbound).toComputes rfl


end Papers.toc_v013a004
