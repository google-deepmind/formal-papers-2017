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
# Auxiliary RATM Subroutines for Unary-to-Binary MCSP Reduction (Proposition 2.2 / A.1)

This module implements `findDiffBitsSub` (binary search for the `ℓ`-bit offset `y.length - 1 - 2^ℓ`)
and `incAndTrimSub` (binary increment and leading-zero trimming to `toMsbBits k`).
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### Direction 1: `MCSPUnary → MCSPBinary` in `TIME(O(log^2 n))` -/

/-- States for `findDiffBitsSub`. -/
inductive FindDiffState : Type
  | checkDone
  | pushPref
  | pushZeros
  | queryBit
  | rewind1
  | rewind2
  | clearA
  | restore1
  | finish
  deriving DecidableEq

instance : Fintype FindDiffState :=
  Fintype.ofEquiv (Fin 9)
    { toFun := fun i =>
        match i.val with
        | 0 => .checkDone | 1 => .pushPref | 2 => .pushZeros | 3 => .queryBit
        | 4 => .rewind1 | 5 => .rewind2 | 6 => .clearA | 7 => .restore1 | _ => .finish
      invFun := fun
        | .checkDone => 0 | .pushPref => 1 | .pushZeros => 2 | .queryBit => 3
        | .rewind1 => 4 | .rewind2 => 5 | .clearA => 6 | .restore1 => 7 | .finish => 8
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl }

/-- Given `tapes 1 = tapeOfList (List.replicate ℓ true)` and blank `tapes 2`, computes the `ℓ`-bit
MSB-first binary representation of `d = y.length - 1 - 2 ^ ℓ` on `tapes 2` in `O(ℓ^2)` steps. -/
@[expose] def findDiffBitsSub : RATMSub 4 FindDiffState Unit where
  start := .checkDone
  done
    | .finish => some ()
    | _ => none
  wantsQuery
    | .queryBit => true
    | _ => false
  trans st syms aHead qbit :=
    match st with
    | .checkDone =>
      match syms 1 with
      | some true =>
        (.pushPref, Function.update syms 1 (some false),
          fun t => if t = 1 then .right else .stay, .push true)
      | _ =>
        (.restore1, syms, fun t => if t = 1 then .left else .stay, .hold)
    | .pushPref =>
      match syms 2 with
      | some b => (.pushPref, syms, fun t => if t = 2 then .right else .stay, .push b)
      | none => (.pushZeros, syms, fun _ => .stay, .push true)
    | .pushZeros =>
      match syms 1 with
      | some true => (.pushZeros, syms, fun t => if t = 1 then .right else .stay, .push false)
      | _ => (.queryBit, syms, fun t => if t = 1 then .left else .stay, .hold)
    | .queryBit =>
      (.rewind1, Function.update syms 2 (some qbit.isSome), fun _ => .stay, .hold)
    | .rewind1 =>
      match syms 1 with
      | some true => (.rewind1, syms, fun t => if t = 1 then .left else .stay, .hold)
      | _ => (.rewind2, syms, fun t => if t = 1 then .right else .stay, .hold)
    | .rewind2 =>
      match syms 2 with
      | some _ => (.rewind2, syms, fun t => if t = 2 then .left else .stay, .hold)
      | none => (.clearA, syms, fun t => if t = 2 then .right else .stay, .hold)
    | .clearA =>
      match aHead with
      | some _ => (.clearA, syms, fun _ => .stay, .pop)
      | none => (.checkDone, syms, fun _ => .stay, .hold)
    | .restore1 =>
      match syms 1 with
      | some false =>
        (.restore1, Function.update syms 1 (some true),
          fun t => if t = 1 then .left else .stay, .hold)
      | _ => (.finish, syms, fun t => if t = 1 then .right else .stay, .hold)
    | .finish => (.finish, syms, fun _ => .stay, .hold)

/-- Leading `m` MSB-first bits of an `ℓ`-bit natural number `d`. -/
@[expose] def msbPrefix (ℓ d m : ℕ) : List Bool :=
  List.ofFn fun j : Fin m => d.testBit (ℓ - 1 - j.val)

@[simp] theorem length_msbPrefix (ℓ d m : ℕ) : (msbPrefix ℓ d m).length = m := by
  simp [msbPrefix]

@[simp] theorem getElem_msbPrefix (ℓ d m k : ℕ) (hk : k < (msbPrefix ℓ d m).length) :
    (msbPrefix ℓ d m)[k] = d.testBit (ℓ - 1 - k) := by
  simp [msbPrefix]

theorem msbPrefix_eq_ofFn (ℓ d m : ℕ) :
    msbPrefix ℓ d m = List.ofFn fun j : Fin m => d.testBit (ℓ - 1 - j.val) := rfl

/-- Full `ℓ`-bit `msbPrefix` decodes back to `d` when `d < 2 ^ ℓ`. -/
theorem msbNat_msbPrefix (ℓ d : ℕ) (hd : d < 2 ^ ℓ) :
    msbNat (msbPrefix ℓ d ℓ) = d := by
  induction ℓ generalizing d with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hd
    subst hd; simp [msbPrefix, msbNat_nil]
  | succ m ih =>
    have hsplit : msbPrefix (m + 1) d (m + 1) =
        msbPrefix m (d / 2) m ++ [d.testBit 0] := by
      apply List.ext_getElem
      · simp [msbPrefix]
      · intro idx hi1 hi2
        by_cases hidx : idx < m
        · rw [List.getElem_append_left (by simp [msbPrefix, hidx])]
          simp only [msbPrefix, List.getElem_ofFn]
          have hsub : m + 1 - 1 - idx = (m - 1 - idx) + 1 := by omega
          rw [hsub, Nat.testBit_succ]
        · have heq : idx = m := by simp [msbPrefix] at hi1; omega
          subst idx
          rw [List.getElem_append_right (by simp [msbPrefix])]
          simp only [msbPrefix, List.getElem_ofFn, List.length_ofFn, Nat.sub_self,
            List.getElem_cons_zero, Nat.add_sub_cancel]
    rw [hsplit, msbNat_append, ih (d / 2) (by rw [pow_succ'] at hd; omega),
      List.length_singleton, pow_one]
    have htb : msbNat [d.testBit 0] = d % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one d with h | h <;> simp [h, msbNat_nil, msbNat_cons]
    rw [htb]; omega

private theorem msbPrefix_succ {ℓ d m : ℕ} (_hm : m < ℓ) :
    msbPrefix ℓ d (m + 1) = msbPrefix ℓ d m ++ [d.testBit (ℓ - 1 - m)] := by
  apply List.ext_getElem
  · simp [msbPrefix]
  · intro idx hi1 hi2
    by_cases hidx : idx < m
    · rw [List.getElem_append_left (by simp [msbPrefix, hidx])]
      simp only [msbPrefix, List.getElem_ofFn]
    · have heq : idx = m := by simp [msbPrefix] at hi1; omega
      subst idx
      rw [List.getElem_append_right (by simp [msbPrefix])]
      simp only [msbPrefix, List.getElem_ofFn, List.length_ofFn, Nat.sub_self,
        List.getElem_cons_zero]

private theorem msbNat_msbPrefix_eq_div {ℓ d m : ℕ} (hd : d < 2 ^ ℓ) (hm : m ≤ ℓ) :
    msbNat (msbPrefix ℓ d m) = d / 2 ^ (ℓ - m) := by
  induction m with
  | zero =>
    simp only [msbPrefix, List.ofFn_zero, msbNat_nil, Nat.sub_zero]
    exact (Nat.div_eq_of_lt hd).symm
  | succ r ih =>
    rw [msbPrefix_succ (by omega), msbNat_append, ih (by omega), List.length_singleton, pow_one]
    have htb : msbNat [d.testBit (ℓ - 1 - r)] = (d / 2 ^ (ℓ - 1 - r)) % 2 := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one (d / 2 ^ (ℓ - 1 - r)) with h | h <;> simp [h, msbNat_nil,
        msbNat_cons]
    rw [htb]
    have hpow : ℓ - r = (ℓ - 1 - r) + 1 := by omega
    have hpow2 : 2 ^ (ℓ - r) = 2 ^ (ℓ - 1 - r) * 2 := by rw [hpow, pow_succ]
    rw [hpow2, ← Nat.div_div_eq_div_mul, show ℓ - (r + 1) = ℓ - 1 - r by omega]
    omega

private theorem ite_write_self {α : Type*} (f : ℤ → α) (h z : ℤ) :
    (if z = h then f h else f z) = f z := by
  by_cases hz : z = h <;> simp [hz]

/-- Operational specification of `findDiffBitsSub`. -/
theorem computes_findDiffBitsSub (y : List Bool) (hy : 2 ≤ y.length)
    (tapes : Fin 4 → ℤ → Option Bool) (heads : Fin 4 → ℤ)
    (ht1 : tapes 1 = tapeOfList (List.replicate (Nat.log 2 (y.length - 1)) true))
    (ht2 : tapes 2 = tapeOfList []) (hh1 : heads 1 = 0) (hh2 : heads 2 = 0) :
    let ℓ := Nat.log 2 (y.length - 1)
    let d := y.length - 1 - 2 ^ ℓ
    findDiffBitsSub.Computes (listOracle y) tapes heads []
      (10 * ℓ ^ 2 + 20 * ℓ + 10) ()
      (Function.update tapes 2 (tapeOfList (msbPrefix ℓ d ℓ))) heads [] := by
  intro ℓ d
  have hlog : 2 ^ ℓ ≤ y.length - 1 ∧ y.length - 1 < 2 ^ (ℓ + 1) :=
    ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) (y.length - 1)⟩
  have hd_lt : d < 2 ^ ℓ := by rw [pow_succ'] at hlog; omega
  let T1 (m : ℕ) : ℤ → Option Bool :=
    tapeOfList (List.replicate m false ++ List.replicate (ℓ - m) true)
  let T2 (m : ℕ) : ℤ → Option Bool := tapeOfList (msbPrefix ℓ d m)
  let MkTapes (m : ℕ) := Function.update (Function.update tapes 1 (T1 m)) 2 (T2 m)
  -- One iteration from `m < ℓ` to `m + 1`
  have hiter : ∀ m < ℓ,
      Reaches findDiffBitsSub (listOracle y)
        ⟨.checkDone, MkTapes m, Function.update (Function.update heads 1 (m : ℤ)) 2 0, []⟩
        ⟨.checkDone, MkTapes (m + 1),
          Function.update (Function.update heads 1 ((m + 1 : ℕ) : ℤ)) 2 0, []⟩
        (6 * ℓ + 10) := by
    intro m hm
    -- Step 1: checkDone -> pushPref (flip cell m of tape 1 to false, move 1 right, push true)
    have hr1_m : MkTapes m 1 (m : ℤ) = some true := by
      simp only [MkTapes, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2), Function.update_self,
        T1, tapeOfList_ofNat]
      rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
      simp [show 0 < ℓ - m by omega]
    have hT1_flip : (fun z => if z = (m : ℤ) then some false else T1 m z) = T1 (m + 1) := by
      have hset := tapeOfList_update_set
        (List.replicate m false ++ List.replicate (ℓ - m) true) (i := m) (by simp; omega) false
      have hlist : (List.replicate m false ++ List.replicate (ℓ - m) true).set m false =
          List.replicate (m + 1) false ++ List.replicate (ℓ - (m + 1)) true := by
        rw [List.set_append, ite_eq_right_iff.2 (fun h => by simp at h),
          List.length_replicate, Nat.sub_self]
        cases hrem : ℓ - m with
        | zero => omega
        | succ k =>
          have hk : ℓ - (m + 1) = k := by omega
          rw [hk, List.replicate_succ, List.set_cons_zero, List.replicate_succ', List.append_assoc,
            List.singleton_append]
      rw [hlist] at hset
      exact hset
    have hstep1 : findDiffBitsSub.step (listOracle y)
        ⟨.checkDone, MkTapes m, Function.update (Function.update heads 1 (m : ℤ)) 2 0, []⟩ =
        ⟨.pushPref, Function.update (Function.update tapes 1 (T1 (m + 1))) 2 (T2 m),
          Function.update (Function.update heads 1 ((m + 1 : ℕ) : ℤ)) 2 0, [true]⟩ := by
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [findDiffBitsSub, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
        Function.update_self, hr1_m, applyAddrOp_push]
      refine cfg_mk_eq rfl ?_ ?_ rfl
      · funext t z; fin_cases t
        · simp [MkTapes, ite_write_self]
        · simpa [MkTapes] using congrFun hT1_flip z
        · simp [MkTapes, ite_write_self]
        · simp [MkTapes, ite_write_self]
      · funext t; fin_cases t <;> simp
    set tMid := Function.update (Function.update tapes 1 (T1 (m + 1))) 2 (T2 m)
    -- Step 2: pushPref loop (m steps pushing `msbPrefix ℓ d m` onto `[true]`, then 1 step push
    -- true)
    have hpushP : ∀ p ≤ m,
        Reaches findDiffBitsSub (listOracle y)
          ⟨.pushPref, tMid,
            Function.update (Function.update heads 1 ((m + 1 : ℕ) : ℤ)) 2 (p : ℤ),
            ((msbPrefix ℓ d m).take p).reverse ++ [true]⟩
          ⟨.pushPref, tMid,
            Function.update (Function.update heads 1 ((m + 1 : ℕ) : ℤ)) 2 (m : ℤ),
            (msbPrefix ℓ d m).reverse ++ [true]⟩
          (m - p) := by
      intro p hp
      generalize hrem : m - p = rem
      induction rem generalizing p with
      | zero =>
        have hpm : p = m := by omega
        subst p
        have hlen : (msbPrefix ℓ d m).length = m := by simp [msbPrefix]
        simp only [List.take_of_length_le hlen.le]
        exact Reaches.refl findDiffBitsSub (listOracle y) _
      | succ r ih =>
        have hplt : p < m := by omega
        have hr2 : tMid 2 (p : ℤ) = some ((msbPrefix ℓ d m)[p]'(by simp [msbPrefix, hplt])) := by
          simp only [tMid, Function.update_self, T2, tapeOfList_ofNat]
          exact List.getElem?_eq_getElem (by simp [msbPrefix, hplt])
        have hs := Reaches.step findDiffBitsSub (listOracle y)
          ⟨.pushPref, tMid,
            Function.update (Function.update heads 1 ((m + 1 : ℕ) : ℤ)) 2 (p : ℤ),
            ((msbPrefix ℓ d m).take p).reverse ++ [true]⟩
        have htk : ((msbPrefix ℓ d m)[p]'(by simp [msbPrefix, hplt])) ::
            (((msbPrefix ℓ d m).take p).reverse ++ [true]) =
            ((msbPrefix ℓ d m).take (p + 1)).reverse ++ [true] := by
          rw [List.take_succ_eq_append_getElem (by simp [msbPrefix, hplt]), List.reverse_append,
            List.reverse_singleton, List.singleton_append, List.cons_append]
        have hst : findDiffBitsSub.step (listOracle y)
            ⟨.pushPref, tMid,
              Function.update (Function.update heads 1 ((m + 1 : ℕ) : ℤ)) 2 (p : ℤ),
              ((msbPrefix ℓ d m).take p).reverse ++ [true]⟩ =
            ⟨.pushPref, tMid,
              Function.update (Function.update heads 1 ((m + 1 : ℕ) : ℤ)) 2 ((p + 1 : ℕ) : ℤ),
              ((msbPrefix ℓ d m).take (p + 1)).reverse ++ [true]⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [findDiffBitsSub, Function.update_self, hr2, applyAddrOp_push, tape_write_self,
            htk]
          refine cfg_mk_eq rfl rfl ?_ rfl
          funext t; fin_cases t <;> simp
        rw [hst] at hs
        exact (hs.trans (ih (p + 1) (by omega) (by omega))).mono (by omega)
    have hstep2b : findDiffBitsSub.step (listOracle y)
        ⟨.pushPref, tMid,
          Function.update (Function.update heads 1 ((m + 1 : ℕ) : ℤ)) 2 (m : ℤ),
          (msbPrefix ℓ d m).reverse ++ [true]⟩ =
        ⟨.pushZeros, tMid,
          Function.update (Function.update heads 1 ((m + 1 : ℕ) : ℤ)) 2 (m : ℤ),
          true :: ((msbPrefix ℓ d m).reverse ++ [true])⟩ := by
      have hr2 : tMid 2 (m : ℤ) = none := by
        simpa [tMid, T2] using tapeOfList_of_ge (by simp [msbPrefix])
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [findDiffBitsSub, Function.update_self, hr2, applyAddrOp_push,
        tape_write_self]
      refine cfg_mk_eq rfl rfl ?_ rfl
      funext t; simp
    -- Step 3: pushZeros loop (`ℓ - (m + 1)` zeros) + transition to queryBit
    let aBase := true :: ((msbPrefix ℓ d m).reverse ++ [true])
    have hpushZ : ∀ q, m + 1 ≤ q → q ≤ ℓ →
        Reaches findDiffBitsSub (listOracle y)
          ⟨.pushZeros, tMid,
            Function.update (Function.update heads 1 (q : ℤ)) 2 (m : ℤ),
            List.replicate (q - (m + 1)) false ++ aBase⟩
          ⟨.pushZeros, tMid,
            Function.update (Function.update heads 1 (ℓ : ℤ)) 2 (m : ℤ),
            List.replicate (ℓ - (m + 1)) false ++ aBase⟩
          (ℓ - q) := by
      intro q hq1 hq2
      generalize hrem : ℓ - q = rem
      induction rem generalizing q with
      | zero =>
        have : q = ℓ := by omega
        subst this; exact Reaches.refl _ _ _
      | succ r ih =>
        have hqlt : q < ℓ := by omega
        have hr1 : tMid 1 (q : ℤ) = some true := by
          simp only [tMid, Function.update_of_ne (by decide : (1 : Fin 4) ≠
            2), Function.update_self,
            T1, tapeOfList_ofNat]
          rw [List.getElem?_append_right (by simp; omega), List.length_replicate]
          simp [show q - (m + 1) < ℓ - (m + 1) by omega]
        have hs := Reaches.step findDiffBitsSub (listOracle y)
          ⟨.pushZeros, tMid,
            Function.update (Function.update heads 1 (q : ℤ)) 2 (m : ℤ),
            List.replicate (q - (m + 1)) false ++ aBase⟩
        have hrep : false :: (List.replicate (q - (m + 1)) false ++ aBase) =
            List.replicate (q + 1 - (m + 1)) false ++ aBase := by
          rw [show q + 1 - (m + 1) = (q - (m + 1)) + 1 by omega, List.replicate_succ,
            List.cons_append]
        have hst : findDiffBitsSub.step (listOracle y)
            ⟨.pushZeros, tMid,
              Function.update (Function.update heads 1 (q : ℤ)) 2 (m : ℤ),
              List.replicate (q - (m + 1)) false ++ aBase⟩ =
            ⟨.pushZeros, tMid,
              Function.update (Function.update heads 1 ((q + 1 : ℕ) : ℤ)) 2 (m : ℤ),
              List.replicate (q + 1 - (m + 1)) false ++ aBase⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [findDiffBitsSub, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
            Function.update_self, hr1, applyAddrOp_push, tape_write_self, hrep]
          refine cfg_mk_eq rfl rfl ?_ rfl
          funext t; fin_cases t <;> simp
        rw [hst] at hs
        exact (hs.trans (ih (q + 1) (by omega) (by omega) (by omega))).mono (by omega)
    let aFull := List.replicate (ℓ - (m + 1)) false ++ aBase
    have hstep3b : findDiffBitsSub.step (listOracle y)
        ⟨.pushZeros, tMid, Function.update (Function.update heads 1 (ℓ : ℤ)) 2 (m : ℤ), aFull⟩ =
        ⟨.queryBit, tMid,
          Function.update (Function.update heads 1 ((ℓ : ℤ) - 1)) 2 (m : ℤ), aFull⟩ := by
      have hr1 : tMid 1 (ℓ : ℤ) = none := by
        simpa [tMid, T1] using tapeOfList_of_ge (by simp; omega)
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [findDiffBitsSub, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
        Function.update_self, hr1, applyAddrOp_hold, tape_write_self]
      refine cfg_mk_eq rfl rfl ?_ rfl
      funext t; fin_cases t <;> simp
    -- Step 4: queryBit — compute exact `addrVal aFull` and match `d.testBit (ℓ - 1 - m)`
    have haddrFull : addrVal aFull =
        2 ^ ℓ + (d / 2 ^ (ℓ - m)) * 2 ^ (ℓ - m) + 2 ^ (ℓ - 1 - m) := by
      have hrev_eq : aFull = ([true] ++ msbPrefix ℓ d m ++ [true] ++
          List.replicate (ℓ - (m + 1)) false).reverse := by
        simp [aFull, aBase, List.append_assoc]
      rw [hrev_eq, addrVal_reverse, msbNat_append, msbNat_append, msbNat_append,
        msbNat_msbPrefix_eq_div hd_lt hm.le]
      have hz : msbNat (List.replicate (ℓ - (m + 1)) false) = 0 := by
        induction (ℓ - (m + 1)) with
        | zero => simp [msbNat_nil]
        | succ k ih => rw [List.replicate_succ', msbNat_append, ih]; rfl
      have ht1' : msbNat [true] = 1 := rfl
      have hlen_m : (msbPrefix ℓ d m).length = m := by simp [msbPrefix]
      simp only [hz, ht1', hlen_m, List.length_replicate, List.length_singleton, Nat.add_zero,
        Nat.one_mul, pow_one]
      have he1 : ℓ - (m + 1) = ℓ - 1 - m := by omega
      have he2 : ℓ - m = 1 + (ℓ - 1 - m) := by omega
      have he3 : ℓ = m + (ℓ - m) := by omega
      rw [he1]
      calc ((2 ^ m + d / 2 ^ (ℓ - m)) * 2 + 1) * 2 ^ (ℓ - 1 - m)
          = 2 ^ m * (2 * 2 ^ (ℓ - 1 - m)) + (d / 2 ^ (ℓ - m)) * (2 * 2 ^ (ℓ - 1 - m)) +
              2 ^ (ℓ - 1 - m) := by ring
        _ = 2 ^ ℓ + (d / 2 ^ (ℓ - m)) * 2 ^ (ℓ - m) + 2 ^ (ℓ - 1 - m) := by
            rw [← pow_succ', ← show ℓ - m = (ℓ - 1 - m) + 1 by omega, ← pow_add,
              show m + (ℓ - m) = ℓ by omega]
    have hqbit_eq : ((listOracle y (addrVal aFull)).isSome) = d.testBit (ℓ - 1 - m) := by
      rw [haddrFull, listOracle_eq_getElem?, Bool.eq_iff_iff]
      simp only [Option.isSome_iff_ne_none, ne_eq, List.getElem?_eq_none_iff, not_le]
      have hyl : y.length = 2 ^ ℓ + d + 1 := by omega
      rw [hyl]
      have hbit_iff : d.testBit (ℓ - 1 - m) = true ↔
          (d / 2 ^ (ℓ - m)) * 2 ^ (ℓ - m) + 2 ^ (ℓ - 1 - m) ≤ d := by
        have hstep : ℓ - m = (ℓ - 1 - m) + 1 := by omega
        have hpow : 2 ^ (ℓ - m) = 2 ^ (ℓ - 1 - m) * 2 := by rw [hstep, pow_succ]
        have hdiv : d / 2 ^ (ℓ - m) = (d / 2 ^ (ℓ - 1 - m)) / 2 := by
          rw [hpow, Nat.div_div_eq_div_mul]
        have htb : d.testBit (ℓ - 1 - m) = true ↔ (d / 2 ^ (ℓ - 1 - m)) % 2 = 1 := by
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
          rcases Nat.mod_two_eq_zero_or_one (d / 2 ^ (ℓ - 1 - m)) with h | h <;> simp [h]
        rw [htb, hdiv, hpow]
        set q := d / 2 ^ (ℓ - 1 - m)
        set rem := d % 2 ^ (ℓ - 1 - m)
        have hd_eq : d = q * 2 ^ (ℓ - 1 - m) + rem := by
          rw [Nat.mul_comm]; exact (Nat.div_add_mod d (2 ^ (ℓ - 1 - m))).symm
        have hrem_lt : rem < 2 ^ (ℓ - 1 - m) := Nat.mod_lt _ (by positivity)
        have hq_eq : q = 2 * (q / 2) + q % 2 := (Nat.div_add_mod q 2).symm
        have hmod_le : q % 2 = 0 ∨ q % 2 = 1 := Nat.mod_two_eq_zero_or_one q
        have hpos : 0 < 2 ^ (ℓ - 1 - m) := by positivity
        rcases hmod_le with h0 | h1
        · constructor
          · intro h; omega
          · intro hle
            have : q * 2 ^ (ℓ - 1 - m) = q / 2 * (2 ^ (ℓ - 1 - m) * 2) := by
              conv_lhs => rw [hq_eq, h0]
              ring
            omega
        · constructor
          · intro _
            have : q * 2 ^ (ℓ - 1 - m) = q / 2 * (2 ^ (ℓ - 1 - m) * 2) + 2 ^ (ℓ - 1 - m) := by
              conv_lhs => rw [hq_eq, h1]
              ring
            omega
          · intro _; exact h1
      rw [hbit_iff]; omega
    have hT2_next : (fun z => if z = (m : ℤ) then some (d.testBit (ℓ - 1 - m)) else T2 m z) =
        T2 (m + 1) := by
      have hlen : (m : ℤ) = ((msbPrefix ℓ d m).length : ℤ) := by simp [msbPrefix]
      rw [hlen]
      simpa [T2, msbPrefix_succ hm] using tapeOfList_update_end (msbPrefix ℓ d m) (d.testBit (ℓ -
        1 - m))
    have hstep4 : findDiffBitsSub.step (listOracle y)
        ⟨.queryBit, tMid, Function.update (Function.update heads 1 ((ℓ : ℤ) -
          1)) 2 (m : ℤ), aFull⟩ =
        ⟨.rewind1, MkTapes (m + 1),
          Function.update (Function.update heads 1 ((ℓ : ℤ) - 1)) 2 (m : ℤ), aFull⟩ := by
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [findDiffBitsSub, ↓reduceIte, hqbit_eq, applyAddrOp_hold]
      refine cfg_mk_eq rfl ?_ ?_ rfl
      · funext t z; fin_cases t
        · simp [tMid, MkTapes, ite_write_self]
        · simp [tMid, MkTapes, ite_write_self]
        · simpa [tMid, MkTapes] using congrFun hT2_next z
        · simp [tMid, MkTapes, ite_write_self]
      · funext t; simp
    -- Step 5: rewind1 from `ℓ - 1` down to `m` (stops at `some false`), then move right to `m + 1`
    have hrew1 : ∀ q, m ≤ q → q ≤ ℓ - 1 →
        Reaches findDiffBitsSub (listOracle y)
          ⟨.rewind1, MkTapes (m + 1),
            Function.update (Function.update heads 1 (q : ℤ)) 2 (m : ℤ), aFull⟩
          ⟨.rewind1, MkTapes (m + 1),
            Function.update (Function.update heads 1 (m : ℤ)) 2 (m : ℤ), aFull⟩
          (q - m) := by
      intro q hq1 hq2
      generalize hrem : q - m = rem
      induction rem generalizing q with
      | zero =>
        have : q = m := by omega
        subst this; exact Reaches.refl _ _ _
      | succ r ih =>
        have hqgt : m + 1 ≤ q := by omega
        have hr1 : MkTapes (m + 1) 1 (q : ℤ) = some true := by
          simp only [MkTapes, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
            Function.update_self, T1, tapeOfList_ofNat]
          rw [List.getElem?_append_right (by simp; omega), List.length_replicate]
          simp [show q - (m + 1) < ℓ - (m + 1) by omega]
        have hs := Reaches.step findDiffBitsSub (listOracle y)
          ⟨.rewind1, MkTapes (m + 1),
            Function.update (Function.update heads 1 (q : ℤ)) 2 (m : ℤ), aFull⟩
        have hst : findDiffBitsSub.step (listOracle y)
            ⟨.rewind1, MkTapes (m + 1),
              Function.update (Function.update heads 1 (q : ℤ)) 2 (m : ℤ), aFull⟩ =
            ⟨.rewind1, MkTapes (m + 1),
              Function.update (Function.update heads 1 (((q - 1 : ℕ) : ℤ))) 2 (m : ℤ), aFull⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [findDiffBitsSub, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
            Function.update_self, hr1, applyAddrOp_hold, tape_write_self]
          refine cfg_mk_eq rfl rfl ?_ rfl
          funext t; fin_cases t <;> simp; omega
        rw [hst] at hs
        exact (hs.trans (ih (q - 1) (by omega) (by omega) (by omega))).mono (by omega)
    have hstep5b : findDiffBitsSub.step (listOracle y)
        ⟨.rewind1, MkTapes (m + 1),
          Function.update (Function.update heads 1 (m : ℤ)) 2 (m : ℤ), aFull⟩ =
        ⟨.rewind2, MkTapes (m + 1),
          Function.update (Function.update heads 1 ((m + 1 : ℕ) : ℤ)) 2 (m : ℤ), aFull⟩ := by
      have hr1 : MkTapes (m + 1) 1 (m : ℤ) = some false := by
        simp only [MkTapes, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
          Function.update_self, T1, tapeOfList_ofNat]
        rw [List.getElem?_append_left (by simp)]
        simp
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [findDiffBitsSub, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
        Function.update_self, hr1, applyAddrOp_hold, tape_write_self]
      refine cfg_mk_eq rfl rfl ?_ rfl
      funext t; fin_cases t <;> simp
    -- Step 6: rewind2 from `m` down to `-1`, then move right to `0`
    have hrew2 : ∀ p ≤ m + 1,
        Reaches findDiffBitsSub (listOracle y)
          ⟨.rewind2, MkTapes (m + 1),
            Function.update (Function.update heads 1 ((m + 1 : ℕ) : ℤ)) 2 ((p : ℤ) - 1), aFull⟩
          ⟨.rewind2, MkTapes (m + 1),
            Function.update (Function.update heads 1 ((m + 1 : ℕ) : ℤ)) 2 (-1), aFull⟩
          p := by
      intro p hp
      induction p with
      | zero => simpa using Reaches.refl findDiffBitsSub (listOracle y) _
      | succ r ih =>
        have hrlt : r < m + 1 := by omega
        have hr2 : MkTapes (m + 1) 2 (r : ℤ) =
            some ((msbPrefix ℓ d (m + 1))[r]'(by simp [msbPrefix, hrlt])) := by
          simp only [MkTapes, Function.update_self, T2, tapeOfList_ofNat]
          exact List.getElem?_eq_getElem (by simp [msbPrefix, hrlt])
        have hcast : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by omega
        rw [hcast]
        have hs := Reaches.step findDiffBitsSub (listOracle y)
          ⟨.rewind2, MkTapes (m + 1),
            Function.update (Function.update heads 1 ((m + 1 : ℕ) : ℤ)) 2 (r : ℤ), aFull⟩
        have hst : findDiffBitsSub.step (listOracle y)
            ⟨.rewind2, MkTapes (m + 1),
              Function.update (Function.update heads 1 ((m + 1 : ℕ) : ℤ)) 2 (r : ℤ), aFull⟩ =
            ⟨.rewind2, MkTapes (m + 1),
              Function.update (Function.update heads 1 ((m + 1 : ℕ) : ℤ)) 2 ((r : ℤ) - 1),
              aFull⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [findDiffBitsSub, Function.update_self, hr2, applyAddrOp_hold,
            tape_write_self]
          refine cfg_mk_eq rfl rfl ?_ rfl
          funext t; fin_cases t <;> simp
        rw [hst] at hs
        exact (hs.trans (ih (by omega))).mono (by omega)
    have hstep6b : findDiffBitsSub.step (listOracle y)
        ⟨.rewind2, MkTapes (m + 1),
          Function.update (Function.update heads 1 ((m + 1 : ℕ) : ℤ)) 2 (-1), aFull⟩ =
        ⟨.clearA, MkTapes (m + 1),
          Function.update (Function.update heads 1 ((m + 1 : ℕ) : ℤ)) 2 0, aFull⟩ := by
      have hr2 : MkTapes (m + 1) 2 (-1) = none := by
        simpa [MkTapes, T2] using tapeOfList_of_neg (by omega)
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [findDiffBitsSub, Function.update_self, hr2, applyAddrOp_hold, tape_write_self]
      refine cfg_mk_eq rfl rfl ?_ rfl
      funext t; fin_cases t <;> simp
    -- Step 7: clearA pops `aFull` to `[]`, then enters `checkDone`
    have hclearA : ∀ a : List Bool,
        Reaches findDiffBitsSub (listOracle y)
          ⟨.clearA, MkTapes (m + 1),
            Function.update (Function.update heads 1 ((m + 1 : ℕ) : ℤ)) 2 0, a⟩
          ⟨.checkDone, MkTapes (m + 1),
            Function.update (Function.update heads 1 ((m + 1 : ℕ) : ℤ)) 2 0, []⟩
          (a.length + 1) := by
      intro a
      induction a with
      | nil =>
        have hs := Reaches.step findDiffBitsSub (listOracle y)
          ⟨.clearA, MkTapes (m + 1),
            Function.update (Function.update heads 1 ((m + 1 : ℕ) : ℤ)) 2 0, []⟩
        have hst : findDiffBitsSub.step (listOracle y)
            ⟨.clearA, MkTapes (m + 1),
              Function.update (Function.update heads 1 ((m + 1 : ℕ) : ℤ)) 2 0, []⟩ =
            ⟨.checkDone, MkTapes (m + 1),
              Function.update (Function.update heads 1 ((m + 1 : ℕ) : ℤ)) 2 0, []⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [findDiffBitsSub, List.head?_nil, applyAddrOp_hold, tape_write_self]
          refine cfg_mk_eq rfl rfl ?_ rfl
          funext t; simp
        rw [hst] at hs; exact hs
      | cons b tl ih =>
        have hs := Reaches.step findDiffBitsSub (listOracle y)
          ⟨.clearA, MkTapes (m + 1),
            Function.update (Function.update heads 1 ((m + 1 : ℕ) : ℤ)) 2 0, b :: tl⟩
        have hst : findDiffBitsSub.step (listOracle y)
            ⟨.clearA, MkTapes (m + 1),
              Function.update (Function.update heads 1 ((m + 1 : ℕ) : ℤ)) 2 0, b :: tl⟩ =
            ⟨.clearA, MkTapes (m + 1),
              Function.update (Function.update heads 1 ((m + 1 : ℕ) : ℤ)) 2 0, tl⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [findDiffBitsSub, List.head?_cons, applyAddrOp_pop_cons, tape_write_self]
          refine cfg_mk_eq rfl rfl ?_ rfl
          funext t; simp
        rw [hst] at hs
        exact (hs.trans ih).mono (by simp; omega)
    -- Chain steps 1..7
    have hs1 := Reaches.step findDiffBitsSub (listOracle y)
      ⟨.checkDone, MkTapes m, Function.update (Function.update heads 1 (m : ℤ)) 2 0, []⟩
    rw [hstep1] at hs1
    have hs2 := hpushP 0 (Nat.zero_le m)
    simp only [Nat.cast_zero, List.take_zero, List.reverse_nil, List.nil_append,
      Nat.sub_zero] at hs2
    have hs2b := Reaches.step findDiffBitsSub (listOracle y)
      ⟨.pushPref, tMid, Function.update (Function.update heads 1 ((m + 1 : ℕ) : ℤ)) 2 (m : ℤ),
        (msbPrefix ℓ d m).reverse ++ [true]⟩
    rw [hstep2b] at hs2b
    have hs3 := hpushZ (m + 1) le_rfl (by omega)
    simp only [Nat.sub_self, List.replicate_zero, List.nil_append] at hs3
    have hs3b := Reaches.step findDiffBitsSub (listOracle y)
      ⟨.pushZeros, tMid, Function.update (Function.update heads 1 (ℓ : ℤ)) 2 (m : ℤ), aFull⟩
    rw [hstep3b] at hs3b
    have hs4 := Reaches.step findDiffBitsSub (listOracle y)
      ⟨.queryBit, tMid, Function.update (Function.update heads 1 ((ℓ : ℤ) - 1)) 2 (m : ℤ), aFull⟩
    rw [hstep4] at hs4
    have hℓ_cast : ((ℓ - 1 : ℕ) : ℤ) = (ℓ : ℤ) - 1 := by omega
    have hs5 := hrew1 (ℓ - 1) (by omega) le_rfl
    rw [hℓ_cast] at hs5
    have hs5b := Reaches.step findDiffBitsSub (listOracle y)
      ⟨.rewind1, MkTapes (m + 1),
        Function.update (Function.update heads 1 (m : ℤ)) 2 (m : ℤ), aFull⟩
    rw [hstep5b] at hs5b
    have hs6 := hrew2 (m + 1) le_rfl
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega] at hs6
    have hs6b := Reaches.step findDiffBitsSub (listOracle y)
      ⟨.rewind2, MkTapes (m + 1),
        Function.update (Function.update heads 1 ((m + 1 : ℕ) : ℤ)) 2 (-1), aFull⟩
    rw [hstep6b] at hs6b
    have hs7 := hclearA aFull
    have haFull_len : aFull.length = ℓ + 1 := by
      simp [aFull, aBase, msbPrefix]; omega
    rw [haFull_len] at hs7
    exact ((((((((((hs1.trans hs2).trans hs2b).trans hs3).trans hs3b).trans hs4).trans hs5).trans
      hs5b).trans hs6).trans hs6b).trans hs7).mono (by omega)
  -- Run all `ℓ` iterations
  have hall_iter : ∀ m ≤ ℓ,
      Reaches findDiffBitsSub (listOracle y)
        ⟨.checkDone, MkTapes m, Function.update (Function.update heads 1 (m : ℤ)) 2 0, []⟩
        ⟨.checkDone, MkTapes ℓ, Function.update (Function.update heads 1 (ℓ : ℤ)) 2 0, []⟩
        ((ℓ - m) * (6 * ℓ + 10)) := by
    intro m hm
    generalize hrem : ℓ - m = rem
    induction rem generalizing m with
    | zero =>
      have : m = ℓ := by omega
      subst this; simpa using Reaches.refl findDiffBitsSub (listOracle y) _
    | succ r ih =>
      exact ((hiter m (by omega)).trans (ih (m + 1) (by omega) (by omega))).mono (by nlinarith)
  -- Transition from `checkDone` at `ℓ` to `restore1`, restore `T1 ℓ` -> `T1 0`, finish
  have hdone_step : findDiffBitsSub.step (listOracle y)
      ⟨.checkDone, MkTapes ℓ, Function.update (Function.update heads 1 (ℓ : ℤ)) 2 0, []⟩ =
      ⟨.restore1, MkTapes ℓ,
        Function.update (Function.update heads 1 ((ℓ : ℤ) - 1)) 2 0, []⟩ := by
    have hr1 : MkTapes ℓ 1 (ℓ : ℤ) = none := by
      simpa [MkTapes, T1] using tapeOfList_of_ge (by simp)
    rw [RATMSub.step_of_not_done _ _ rfl]
    simp only [findDiffBitsSub, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
      Function.update_self, hr1, applyAddrOp_hold, tape_write_self]
    refine cfg_mk_eq rfl rfl ?_ rfl
    funext t; fin_cases t <;> simp
  have hrest : ∀ q ≤ ℓ,
      Reaches findDiffBitsSub (listOracle y)
        ⟨.restore1, Function.update (Function.update tapes 1 (T1 q)) 2 (T2 ℓ),
          Function.update (Function.update heads 1 ((q : ℤ) - 1)) 2 0, []⟩
        ⟨.restore1, Function.update (Function.update tapes 1 (T1 0)) 2 (T2 ℓ),
          Function.update (Function.update heads 1 (-1)) 2 0, []⟩
        q := by
    intro q hq
    induction q with
    | zero => simpa using Reaches.refl findDiffBitsSub (listOracle y) _
    | succ r ih =>
      have hrlt : r < ℓ := by omega
      have hcast : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by omega
      rw [hcast]
      have hr1 : Function.update (Function.update tapes 1 (T1 (r + 1))) 2 (T2 ℓ) 1 (r : ℤ) =
          some false := by
        simp only [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2), Function.update_self,
          T1, tapeOfList_ofNat]
        rw [List.getElem?_append_left (by simp)]
        simp
      have hT1_back : (fun z => if z = (r : ℤ) then some true else T1 (r + 1) z) = T1 r := by
        have hset := tapeOfList_update_set
          (List.replicate (r + 1) false ++ List.replicate (ℓ - (r + 1)) true) (i := r)
          (by simp; omega) true
        have hlist :
            (List.replicate (r + 1) false ++ List.replicate (ℓ - (r + 1)) true).set r true =
            List.replicate r false ++ List.replicate (ℓ - r) true := by
          rw [List.set_append, ite_eq_left_iff.2 (fun h => by simp at h),
            List.replicate_succ', List.set_append, ite_eq_right_iff.2 (fun h => by simp at h),
            List.length_replicate, Nat.sub_self, List.set_cons_zero, List.append_assoc,
            List.singleton_append, show ℓ - r = (ℓ - (r + 1)) + 1 by omega, List.replicate_succ]
        rw [hlist] at hset
        exact hset
      have hs := Reaches.step findDiffBitsSub (listOracle y)
        ⟨.restore1, Function.update (Function.update tapes 1 (T1 (r + 1))) 2 (T2 ℓ),
          Function.update (Function.update heads 1 (r : ℤ)) 2 0, []⟩
      have hst : findDiffBitsSub.step (listOracle y)
          ⟨.restore1, Function.update (Function.update tapes 1 (T1 (r + 1))) 2 (T2 ℓ),
            Function.update (Function.update heads 1 (r : ℤ)) 2 0, []⟩ =
          ⟨.restore1, Function.update (Function.update tapes 1 (T1 r)) 2 (T2 ℓ),
            Function.update (Function.update heads 1 ((r : ℤ) - 1)) 2 0, []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [findDiffBitsSub, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
          Function.update_self, hr1, applyAddrOp_hold]
        refine cfg_mk_eq rfl ?_ ?_ rfl
        · funext t z; fin_cases t
          · simp [ite_write_self]
          · exact congrFun hT1_back z
          · simp [ite_write_self]
          · simp [ite_write_self]
        · funext t; fin_cases t <;> simp
      rw [hst] at hs
      exact (hs.trans (ih (by omega))).mono (by omega)
  have hfin : findDiffBitsSub.step (listOracle y)
      ⟨.restore1, Function.update (Function.update tapes 1 (T1 0)) 2 (T2 ℓ),
        Function.update (Function.update heads 1 (-1)) 2 0, []⟩ =
      ⟨.finish, Function.update tapes 2 (T2 ℓ), heads, []⟩ := by
    have hr1 : Function.update (Function.update tapes 1 (T1 0)) 2 (T2 ℓ) 1 (-1) = none := by
      simpa [T1] using tapeOfList_of_neg (by omega)
    rw [RATMSub.step_of_not_done _ _ rfl]
    simp only [findDiffBitsSub, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
      Function.update_self, hr1, applyAddrOp_hold, tape_write_self]
    refine cfg_mk_eq rfl ?_ ?_ rfl
    · funext t z; fin_cases t <;> simp [T1, ht1, ℓ]
    · funext t; fin_cases t <;> simp [hh1, hh2]
  have ht0_eq : MkTapes 0 = tapes := by
    funext t z; fin_cases t <;> simp [MkTapes, T1, T2, msbPrefix, ht1, ht2, ℓ]
  have hh0_eq : Function.update (Function.update heads 1 (0 : ℤ)) 2 0 = heads := by
    funext t; fin_cases t <;> simp [hh1, hh2]
  have hmain := hall_iter 0 (Nat.zero_le ℓ)
  simp only [Nat.cast_zero, Nat.sub_zero, ht0_eq, hh0_eq] at hmain
  have hdone := Reaches.step findDiffBitsSub (listOracle y)
    ⟨.checkDone, MkTapes ℓ, Function.update (Function.update heads 1 (ℓ : ℤ)) 2 0, []⟩
  rw [hdone_step] at hdone
  have hrest_ℓ := hrest ℓ le_rfl
  have hfin_s := Reaches.step findDiffBitsSub (listOracle y)
    ⟨.restore1, Function.update (Function.update tapes 1 (T1 0)) 2 (T2 ℓ),
      Function.update (Function.update heads 1 (-1)) 2 0, []⟩
  rw [hfin] at hfin_s
  exact ((((hmain.trans hdone).trans hrest_ℓ).trans hfin_s).mono (by nlinarith)).toComputes rfl

/-- States for `incAndTrimSub`. -/
inductive IncTrimState : Type
  | seekEnd
  | incLeft
  | rew2
  | skipZeros
  | copyTo3
  | rew3
  | finish
  deriving DecidableEq

instance : Fintype IncTrimState :=
  Fintype.ofEquiv (Fin 7)
    { toFun := fun i =>
        match i.val with
        | 0 => .seekEnd | 1 => .incLeft | 2 => .rew2 | 3 => .skipZeros
        | 4 => .copyTo3 | 5 => .rew3 | _ => .finish
      invFun := fun
        | .seekEnd => 0 | .incLeft => 1 | .rew2 => 2 | .skipZeros => 3
        | .copyTo3 => 4 | .rew3 => 5 | .finish => 6
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by rintro (_ | _ | _ | _ | _ | _ | _) <;> rfl }

/-- Given `tapes 2 = tapeOfList dBits` (MSB-first of `d < 2 ^ ℓ`) and blank `tapes 3`, writes
`toMsbBits (d + 1)` onto `tapes 3` (rewound to `0`) in `O(ℓ)` steps. -/
@[expose] def incAndTrimSub : RATMSub 4 IncTrimState Unit where
  start := .seekEnd
  done
    | .finish => some ()
    | _ => none
  wantsQuery _ := false
  trans st syms _ _ :=
    match st with
    | .seekEnd =>
      match syms 2 with
      | some _ => (.seekEnd, syms, fun t => if t = 2 then .right else .stay, .hold)
      | none => (.incLeft, syms, fun t => if t = 2 then .left else .stay, .hold)
    | .incLeft =>
      match syms 2 with
      | some true =>
        (.incLeft, Function.update syms 2 (some false),
          fun t => if t = 2 then .left else .stay, .hold)
      | some false =>
        (.rew2, Function.update syms 2 (some true),
          fun t => if t = 2 then .left else .stay, .hold)
      | none =>
        (.copyTo3, Function.update syms 3 (some true),
          fun t => if t = 2 ∨ t = 3 then .right else .stay, .hold)
    | .rew2 =>
      match syms 2 with
      | some _ => (.rew2, syms, fun t => if t = 2 then .left else .stay, .hold)
      | none => (.skipZeros, syms, fun t => if t = 2 then .right else .stay, .hold)
    | .skipZeros =>
      match syms 2 with
      | some false => (.skipZeros, syms, fun t => if t = 2 then .right else .stay, .hold)
      | _ => (.copyTo3, syms, fun _ => .stay, .hold)
    | .copyTo3 =>
      match syms 2 with
      | some b =>
        (.copyTo3, Function.update syms 3 (some b),
          fun t => if t = 2 ∨ t = 3 then .right else .stay, .hold)
      | none => (.rew3, syms, fun t => if t = 3 then .left else .stay, .hold)
    | .rew3 =>
      match syms 3 with
      | some _ => (.rew3, syms, fun t => if t = 3 then .left else .stay, .hold)
      | none => (.finish, syms, fun t => if t = 3 then .right else .stay, .hold)
    | .finish => (.finish, syms, fun _ => .stay, .hold)

/-- Operational specification of `incAndTrimSub`. -/
theorem computes_incAndTrimSub (inp : ℕ → Option Bool)
    (tapes : Fin 4 → ℤ → Option Bool) (heads : Fin 4 → ℤ) (addr : List Bool)
    (dBits : List Bool) (ht2 : tapes 2 = tapeOfList dBits) (ht3 : tapes 3 = tapeOfList [])
    (hh2 : heads 2 = 0) (hh3 : heads 3 = 0) :
    ∃ t2' h2', incAndTrimSub.Computes inp tapes heads addr (8 * dBits.length + 20) ()
      (Function.update (Function.update tapes 2 t2') 3 (tapeOfList (toMsbBits (msbNat dBits + 1))))
      (Function.update heads 2 h2') addr := by
  -- Helper: from `copyTo3` with `tapes 2 = tapeOfList src`, head 2 at `p ≤ src.length`,
  -- `tapes 3 = tapeOfList dst`, head 3 at `dst.length`, copies `src.drop p` onto `dst` and rewinds
  -- 3.
  have hcopy_rew : ∀ (src dst : List Bool) (p : ℕ), p ≤ src.length →
      Reaches incAndTrimSub inp
        ⟨.copyTo3, Function.update (Function.update tapes 2 (tapeOfList src)) 3 (tapeOfList dst),
          Function.update (Function.update heads 2 (p : ℤ)) 3 (dst.length : ℤ), addr⟩
        ⟨.finish,
          Function.update (Function.update tapes 2 (tapeOfList src)) 3
            (tapeOfList (dst ++ src.drop p)),
          Function.update heads 2 (src.length : ℤ), addr⟩
        (2 * (dst.length + src.length) + 4) := by
    intro src dst p hp
    -- First copy loop
    have hcopy : ∀ (d : List Bool) (q : ℕ), q ≤ src.length →
        Reaches incAndTrimSub inp
          ⟨.copyTo3, Function.update (Function.update tapes 2 (tapeOfList src)) 3 (tapeOfList d),
            Function.update (Function.update heads 2 (q : ℤ)) 3 (d.length : ℤ), addr⟩
          ⟨.rew3,
            Function.update (Function.update tapes 2 (tapeOfList src)) 3
              (tapeOfList (d ++ src.drop q)),
            Function.update (Function.update heads 2 (src.length : ℤ)) 3
              (((d ++ src.drop q).length : ℤ) - 1), addr⟩
          (src.length - q + 1) := by
      intro d q hq
      generalize hrem : src.length - q = rem
      induction rem generalizing d q with
      | zero =>
        have : q = src.length := by omega
        subst this
        have hr2 : Function.update (Function.update tapes 2 (tapeOfList src)) 3 (tapeOfList d) 2
            (src.length : ℤ) = none := by
          simpa using tapeOfList_of_ge le_rfl
        have hs := Reaches.step incAndTrimSub inp
          ⟨.copyTo3, Function.update (Function.update tapes 2 (tapeOfList src)) 3 (tapeOfList d),
            Function.update (Function.update heads 2 (src.length : ℤ)) 3 (d.length : ℤ), addr⟩
        have hst : incAndTrimSub.step inp
            ⟨.copyTo3, Function.update (Function.update tapes 2 (tapeOfList src)) 3 (tapeOfList d),
              Function.update (Function.update heads 2 (src.length : ℤ)) 3 (d.length : ℤ), addr⟩ =
            ⟨.rew3,
              Function.update (Function.update tapes 2 (tapeOfList src)) 3 (tapeOfList d),
              Function.update (Function.update heads 2 (src.length : ℤ)) 3 ((d.length : ℤ) - 1),
              addr⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [incAndTrimSub, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3),
            Function.update_self, hr2, applyAddrOp_hold, tape_write_self]
          refine cfg_mk_eq rfl rfl ?_ rfl
          funext t; fin_cases t <;> simp
        rw [hst] at hs
        simpa [List.drop_length] using hs
      | succ r ih =>
        have hqlt : q < src.length := by omega
        have hr2 : Function.update (Function.update tapes 2 (tapeOfList src)) 3 (tapeOfList d) 2
            (q : ℤ) = some src[q] := by
          simp [tapeOfList_ofNat, hqlt]
        have hs := Reaches.step incAndTrimSub inp
          ⟨.copyTo3, Function.update (Function.update tapes 2 (tapeOfList src)) 3 (tapeOfList d),
            Function.update (Function.update heads 2 (q : ℤ)) 3 (d.length : ℤ), addr⟩
        have hst : incAndTrimSub.step inp
            ⟨.copyTo3, Function.update (Function.update tapes 2 (tapeOfList src)) 3 (tapeOfList d),
              Function.update (Function.update heads 2 (q : ℤ)) 3 (d.length : ℤ), addr⟩ =
            ⟨.copyTo3,
              Function.update (Function.update tapes 2 (tapeOfList src)) 3
                (tapeOfList (d ++ [src[q]])),
              Function.update (Function.update heads 2 ((q + 1 : ℕ) : ℤ)) 3
                ((d ++ [src[q]]).length : ℤ), addr⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [incAndTrimSub, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3),
            Function.update_self, hr2, applyAddrOp_hold]
          refine cfg_mk_eq rfl ?_ ?_ rfl
          · funext t z; fin_cases t
            · simp [ite_write_self]
            · simp [ite_write_self]
            · simp [ite_write_self]
            · exact congrFun (tapeOfList_update_end d src[q]) z
          · funext t; fin_cases t <;> simp
        rw [hst] at hs
        have hrec := ih (d ++ [src[q]]) (q + 1) (by omega) (by omega)
        have heq_l : (d ++ [src[q]]) ++ src.drop (q + 1) = d ++ src.drop q := by
          rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hqlt]
        rw [heq_l] at hrec
        exact (hs.trans hrec).mono (by omega)
    -- Then rewind tape 3
    let out := dst ++ src.drop p
    have hrew3 : ∀ m ≤ out.length,
        Reaches incAndTrimSub inp
          ⟨.rew3, Function.update (Function.update tapes 2 (tapeOfList src)) 3 (tapeOfList out),
            Function.update (Function.update heads 2 (src.length : ℤ)) 3 ((m : ℤ) - 1), addr⟩
          ⟨.finish, Function.update (Function.update tapes 2 (tapeOfList src)) 3 (tapeOfList out),
            Function.update heads 2 (src.length : ℤ), addr⟩
          (m + 1) := by
      intro m hm
      induction m with
      | zero =>
        have hr3 : Function.update (Function.update tapes 2 (tapeOfList src)) 3 (tapeOfList out) 3
            (-1) = none := by
          simpa using tapeOfList_of_neg (by omega)
        have hs := Reaches.step incAndTrimSub inp
          ⟨.rew3, Function.update (Function.update tapes 2 (tapeOfList src)) 3 (tapeOfList out),
            Function.update (Function.update heads 2 (src.length : ℤ)) 3 (-1), addr⟩
        have hst : incAndTrimSub.step inp
            ⟨.rew3, Function.update (Function.update tapes 2 (tapeOfList src)) 3 (tapeOfList out),
              Function.update (Function.update heads 2 (src.length : ℤ)) 3 (-1), addr⟩ =
            ⟨.finish, Function.update (Function.update tapes 2 (tapeOfList src)) 3 (tapeOfList out),
              Function.update heads 2 (src.length : ℤ), addr⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [incAndTrimSub, Function.update_self, hr3, applyAddrOp_hold, tape_write_self]
          refine cfg_mk_eq rfl rfl ?_ rfl
          funext t; fin_cases t <;> simp [hh3]
        rw [hst] at hs; simpa using hs
      | succ r ih =>
        have hrlt : r < out.length := by omega
        have hr3 : Function.update (Function.update tapes 2 (tapeOfList src)) 3 (tapeOfList out) 3
            (r : ℤ) = some out[r] := by simp [tapeOfList_ofNat, hrlt]
        have hcast : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by omega
        rw [hcast]
        have hs := Reaches.step incAndTrimSub inp
          ⟨.rew3, Function.update (Function.update tapes 2 (tapeOfList src)) 3 (tapeOfList out),
            Function.update (Function.update heads 2 (src.length : ℤ)) 3 (r : ℤ), addr⟩
        have hst : incAndTrimSub.step inp
            ⟨.rew3, Function.update (Function.update tapes 2 (tapeOfList src)) 3 (tapeOfList out),
              Function.update (Function.update heads 2 (src.length : ℤ)) 3 (r : ℤ), addr⟩ =
            ⟨.rew3, Function.update (Function.update tapes 2 (tapeOfList src)) 3 (tapeOfList out),
              Function.update (Function.update heads 2 (src.length : ℤ)) 3 ((r : ℤ) -
                1), addr⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [incAndTrimSub, Function.update_self, hr3, applyAddrOp_hold, tape_write_self]
          refine cfg_mk_eq rfl rfl ?_ rfl
          funext t; fin_cases t <;> simp
        rw [hst] at hs
        exact (hs.trans (ih (by omega))).mono (by omega)
    have h1 := hcopy dst p hp
    have h2 := hrew3 out.length le_rfl
    have hout_len : out.length ≤ dst.length + src.length := by simp [out]
    exact (h1.trans h2).mono (by omega)
  -- Phase 1: seekEnd on tape 2 from 0 to dBits.length, then move left 1 into incLeft
  have hseek : ∀ p ≤ dBits.length,
      Reaches incAndTrimSub inp
        ⟨.seekEnd, tapes, Function.update heads 2 (p : ℤ), addr⟩
        ⟨.incLeft, tapes, Function.update heads 2 ((dBits.length : ℤ) - 1), addr⟩
        (dBits.length - p + 1) := by
    intro p hp
    generalize hrem : dBits.length - p = rem
    induction rem generalizing p with
    | zero =>
      have : p = dBits.length := by omega
      subst this
      have hr2 : tapes 2 (Function.update heads 2 (dBits.length : ℤ) 2) = none := by
        simpa [ht2] using tapeOfList_of_ge le_rfl
      have hs := Reaches.step incAndTrimSub inp
        ⟨.seekEnd, tapes, Function.update heads 2 (dBits.length : ℤ), addr⟩
      have hst : incAndTrimSub.step inp
          ⟨.seekEnd, tapes, Function.update heads 2 (dBits.length : ℤ), addr⟩ =
          ⟨.incLeft, tapes, Function.update heads 2 ((dBits.length : ℤ) - 1), addr⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [incAndTrimSub, hr2, applyAddrOp_hold, tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext t; fin_cases t <;> simp
      rw [hst] at hs; exact hs
    | succ r ih =>
      have hplt : p < dBits.length := by omega
      have hr2 : tapes 2 (Function.update heads 2 (p : ℤ) 2) = some dBits[p] := by
        simp [ht2, tapeOfList_ofNat, hplt]
      have hs := Reaches.step incAndTrimSub inp
        ⟨.seekEnd, tapes, Function.update heads 2 (p : ℤ), addr⟩
      have hst : incAndTrimSub.step inp
          ⟨.seekEnd, tapes, Function.update heads 2 (p : ℤ), addr⟩ =
          ⟨.seekEnd, tapes, Function.update heads 2 ((p + 1 : ℕ) : ℤ), addr⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [incAndTrimSub, hr2, applyAddrOp_hold, tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext t; fin_cases t <;> simp
      rw [hst] at hs
      exact (hs.trans (ih (p + 1) (by omega) (by omega))).mono (by omega)
  -- Phase 2: split `dBits` by whether it has a `false` bit (find rightmost `false`!)
  -- Helper: flipping `t` trailing `true`s to `false` in `incLeft`
  have hflip : ∀ (pref : List Bool) (k : ℕ),
      Reaches incAndTrimSub inp
        ⟨.incLeft, Function.update tapes 2 (tapeOfList (pref ++ List.replicate k true)),
          Function.update heads 2 (((pref.length + k : ℕ) : ℤ) - 1), addr⟩
        ⟨.incLeft, Function.update tapes 2 (tapeOfList (pref ++ List.replicate k false)),
          Function.update heads 2 ((pref.length : ℤ) - 1), addr⟩
        k := by
    intro pref k
    induction k with
    | zero => simpa using Reaches.refl incAndTrimSub inp _
    | succ m ih =>
      have hpos : ((pref.length + (m + 1) : ℕ) : ℤ) - 1 = ((pref.length + m : ℕ) : ℤ) := by omega
      rw [hpos]
      clear ih
      suffices hgen : ∀ (j : ℕ) (m : ℕ),
          Reaches incAndTrimSub inp
            ⟨.incLeft,
              Function.update tapes 2
                (tapeOfList (pref ++ List.replicate m true ++ List.replicate j false)),
              Function.update heads 2 (((pref.length + m : ℕ) : ℤ) - 1), addr⟩
            ⟨.incLeft,
              Function.update tapes 2
                (tapeOfList (pref ++ List.replicate (m + j) false)),
              Function.update heads 2 ((pref.length : ℤ) - 1), addr⟩
            m by
        have h0 := hgen 0 (m + 1)
        simp only [List.replicate_zero, List.append_nil, Nat.add_zero] at h0
        rwa [← hpos]
      intro j m
      induction m generalizing j with
      | zero => simpa using Reaches.refl incAndTrimSub inp _
      | succ r ihr =>
        have hpos' : ((pref.length + (r + 1) : ℕ) : ℤ) - 1 = ((pref.length + r : ℕ) : ℤ) := by
          omega
        rw [hpos']
        have hidx_lt : pref.length + r <
            (pref ++ List.replicate (r + 1) true ++ List.replicate j false).length := by
          simp; omega
        have hr2' : Function.update tapes 2
            (tapeOfList (pref ++ List.replicate (r + 1) true ++ List.replicate j false)) 2
            ((pref.length + r : ℕ) : ℤ) = some true := by
          simp only [Function.update_self, tapeOfList_ofNat]
          rw [List.getElem?_append_left (by simp),
            List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
            List.getElem?_replicate]
          simp
        have hset := tapeOfList_update_set
          (pref ++ List.replicate (r + 1) true ++ List.replicate j false)
          (i := pref.length + r) hidx_lt false
        have hlist_set :
            (pref ++ List.replicate (r + 1) true ++ List.replicate j false).set
              (pref.length + r) false =
            pref ++ List.replicate r true ++ List.replicate (j + 1) false := by
          rw [List.set_append, ite_eq_left_iff.2 (fun h => by simp at h),
            List.set_append, ite_eq_right_iff.2 (fun h => by omega),
            Nat.add_sub_cancel_left, List.replicate_succ',
            List.set_append, ite_eq_right_iff.2 (fun h => by simp at h),
            List.length_replicate, Nat.sub_self, List.set_cons_zero, List.append_assoc,
            List.append_assoc, List.singleton_append, ← List.replicate_succ, ← List.append_assoc]
        rw [hlist_set] at hset
        have hs := Reaches.step incAndTrimSub inp
          ⟨.incLeft,
            Function.update tapes 2
              (tapeOfList (pref ++ List.replicate (r + 1) true ++ List.replicate j false)),
            Function.update heads 2 ((pref.length + r : ℕ) : ℤ), addr⟩
        have hst : incAndTrimSub.step inp
            ⟨.incLeft,
              Function.update tapes 2
                (tapeOfList (pref ++ List.replicate (r + 1) true ++ List.replicate j false)),
              Function.update heads 2 ((pref.length + r : ℕ) : ℤ), addr⟩ =
            ⟨.incLeft,
              Function.update tapes 2
                (tapeOfList (pref ++ List.replicate r true ++ List.replicate (j + 1) false)),
              Function.update heads 2 (((pref.length + r : ℕ) : ℤ) - 1), addr⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [incAndTrimSub, Function.update_self, hr2', applyAddrOp_hold]
          refine cfg_mk_eq rfl ?_ ?_ rfl
          · funext t z; fin_cases t
            · simp [ite_write_self]
            · simp [ite_write_self]
            · exact congrFun hset z
            · simp [ite_write_self]
          · funext t; fin_cases t <;> simp
        rw [hst] at hs
        have hrec := ihr (j + 1)
        rw [show r + (j + 1) = r + 1 + j by omega] at hrec
        exact (hs.trans hrec).mono (by omega)
  -- Split `dBits` into either all-`true` or `u ++ [false] ++ List.replicate k true`
  have hdecomp : dBits = List.replicate dBits.length true ∨
      ∃ u k, dBits = u ++ [false] ++ List.replicate k true := by
    clear ht2 hseek
    induction dBits using List.reverseRecOn with
    | nil => left; simp
    | append_singleton xs b ih =>
      cases b
      · right; exact ⟨xs, 0, by simp⟩
      · rcases ih with hrep | ⟨u, k, hEq⟩
        · left
          rw [List.length_append, List.length_singleton, List.replicate_succ']
          congr 1
        · right
          refine ⟨u, k + 1, ?_⟩
          rw [hEq, List.append_assoc, List.append_assoc, ← List.replicate_succ',
            ← List.append_assoc]
  have hstart_hh : Function.update heads 2 (0 : ℤ) = heads :=
    Function.update_eq_self_iff.2 hh2.symm
  have hstart_t2 : Function.update tapes 2 (tapeOfList dBits) = tapes :=
    Function.update_eq_self_iff.2 ht2.symm
  have h1 := hseek 0 (Nat.zero_le _)
  simp only [Nat.cast_zero, Nat.sub_zero, hstart_hh] at h1
  rcases hdecomp with hallTrue | ⟨u, k, hEq⟩
  · -- Overflow case: `dBits = List.replicate dBits.length true`
    -- (`msbNat dBits + 1 = 2 ^ dBits.length`)
    set L := dBits.length
    have hfl := hflip [] L
    simp only [List.nil_append, List.length_nil, Nat.zero_add, Nat.cast_zero, zero_sub] at hfl
    have hfl' : Reaches incAndTrimSub inp
        ⟨.incLeft, tapes, Function.update heads 2 ((L : ℤ) - 1), addr⟩
        ⟨.incLeft, Function.update tapes 2 (tapeOfList (List.replicate L false)),
          Function.update heads 2 (-1), addr⟩ L := by
      simpa [← hallTrue, hstart_t2] using hfl
    have hstep_ov : incAndTrimSub.step inp
        ⟨.incLeft, Function.update tapes 2 (tapeOfList (List.replicate L false)),
          Function.update heads 2 (-1), addr⟩ =
        ⟨.copyTo3,
          Function.update (Function.update tapes 2 (tapeOfList (List.replicate L false))) 3
            (tapeOfList [true]),
          Function.update (Function.update heads 2 0) 3 1, addr⟩ := by
      have hr2 : Function.update tapes 2 (tapeOfList (List.replicate L false)) 2 (-1) = none := by
        simpa using tapeOfList_of_neg (by omega)
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [incAndTrimSub, Function.update_self, hr2, applyAddrOp_hold]
      refine cfg_mk_eq rfl ?_ ?_ rfl
      · funext t z; fin_cases t
        · simp [ite_write_self]
        · simp [ite_write_self]
        · simp [ite_write_self]
        · simpa [hh3, ht3] using congrFun (tapeOfList_update_end [] true) z
      · funext t; fin_cases t <;> simp [hh3]
    have hov := Reaches.step incAndTrimSub inp
      ⟨.incLeft, Function.update tapes 2 (tapeOfList (List.replicate L false)),
        Function.update heads 2 (-1), addr⟩
    rw [hstep_ov] at hov
    have hcp := hcopy_rew (List.replicate L false) [true] 0 (Nat.zero_le _)
    simp only [Nat.cast_zero, List.length_singleton, Nat.cast_one, List.drop_zero,
      List.length_replicate, List.singleton_append] at hcp
    have hmsb_eq : true :: List.replicate L false = toMsbBits (msbNat dBits + 1) := by
      have h1' := msbNat_inc_carry (bs := dBits) hallTrue
      rw [← h1']
      have hpos : 0 < msbNat (true :: List.replicate L false) := by
        rw [h1']; omega
      rw [toMsbBits_eq_dropWhile_false hpos]
      simp
    rw [hmsb_eq] at hcp
    exact ⟨tapeOfList (List.replicate L false), (L : ℤ),
      ((((h1.trans hfl').trans hov).trans hcp).mono (by omega)).toComputes rfl⟩
  · -- Non-overflow case: `dBits = u ++ [false] ++ List.replicate k true`
    have hlen_d : dBits.length = (u ++ [false]).length + k := by
      rw [hEq]; simp; omega
    have hfl := hflip (u ++ [false]) k
    rw [← hEq, ← hlen_d, hstart_t2] at hfl
    -- Flip cell `u.length` from `false` to `true`, enter `rew2`
    set flipped := u ++ [true] ++ List.replicate k false
    have hr2_f : Function.update tapes 2 (tapeOfList (u ++ [false] ++ List.replicate k false)) 2
        (((u ++ [false]).length : ℤ) - 1) = some false := by
      have hpos : ((u ++ [false]).length : ℤ) - 1 = (u.length : ℤ) := by simp
      rw [hpos, Function.update_self, tapeOfList_ofNat,
        List.getElem?_append_left (by simp), List.getElem?_append_right le_rfl]
      simp
    have hset_t : (fun z => if z = (((u ++ [false]).length : ℤ) - 1) then some true
          else tapeOfList (u ++ [false] ++ List.replicate k false) z) = tapeOfList flipped := by
      have hpos : ((u ++ [false]).length : ℤ) - 1 = (u.length : ℤ) := by simp
      rw [hpos]
      have hset := tapeOfList_update_set (u ++ [false] ++ List.replicate k false)
        (i := u.length) (by simp) true
      have hl : (u ++ [false] ++ List.replicate k false).set u.length true = flipped := by
        rw [List.set_append, ite_eq_left_iff.2 (fun h => by simp at h),
          List.set_append, ite_eq_right_iff.2 (fun h => by omega), Nat.sub_self,
          List.set_cons_zero]
      rw [hl] at hset; exact hset
    have hstep_f : incAndTrimSub.step inp
        ⟨.incLeft, Function.update tapes 2 (tapeOfList (u ++ [false] ++ List.replicate k false)),
          Function.update heads 2 (((u ++ [false]).length : ℤ) - 1), addr⟩ =
        ⟨.rew2, Function.update tapes 2 (tapeOfList flipped),
          Function.update heads 2 ((u.length : ℤ) - 1), addr⟩ := by
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [incAndTrimSub, Function.update_self, hr2_f, applyAddrOp_hold]
      refine cfg_mk_eq rfl ?_ ?_ rfl
      · funext t z; fin_cases t
        · simp [ite_write_self]
        · simp [ite_write_self]
        · exact congrFun hset_t z
        · simp [ite_write_self]
      · funext t; fin_cases t <;> simp
    have hsf := Reaches.step incAndTrimSub inp
      ⟨.incLeft, Function.update tapes 2 (tapeOfList (u ++ [false] ++ List.replicate k false)),
        Function.update heads 2 (((u ++ [false]).length : ℤ) - 1), addr⟩
    rw [hstep_f] at hsf
    -- Rewind tape 2 from `u.length - 1` down to `-1`, then move right to `0` into `skipZeros`
    have hrew2 : ∀ p ≤ flipped.length,
        Reaches incAndTrimSub inp
          ⟨.rew2, Function.update tapes 2 (tapeOfList flipped),
            Function.update heads 2 ((p : ℤ) - 1), addr⟩
          ⟨.skipZeros, Function.update tapes 2 (tapeOfList flipped),
            Function.update heads 2 0, addr⟩
          (p + 1) := by
      intro p hp
      induction p with
      | zero =>
        have hr2 : Function.update tapes 2 (tapeOfList flipped) 2 (-1) = none := by
          simpa using tapeOfList_of_neg (by omega)
        have hs := Reaches.step incAndTrimSub inp
          ⟨.rew2, Function.update tapes 2 (tapeOfList flipped),
            Function.update heads 2 (-1), addr⟩
        have hst : incAndTrimSub.step inp
            ⟨.rew2, Function.update tapes 2 (tapeOfList flipped),
              Function.update heads 2 (-1), addr⟩ =
            ⟨.skipZeros, Function.update tapes 2 (tapeOfList flipped),
              Function.update heads 2 0, addr⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [incAndTrimSub, Function.update_self, hr2, applyAddrOp_hold, tape_write_self]
          refine cfg_mk_eq rfl rfl ?_ rfl
          funext t; fin_cases t <;> simp
        rw [hst] at hs; simpa using hs
      | succ r ih =>
        have hrlt : r < flipped.length := by omega
        have hr2 : Function.update tapes 2 (tapeOfList flipped) 2 (r : ℤ) = some flipped[r] := by
          simp [tapeOfList_ofNat, hrlt]
        rw [show ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) by omega]
        have hs := Reaches.step incAndTrimSub inp
          ⟨.rew2, Function.update tapes 2 (tapeOfList flipped),
            Function.update heads 2 (r : ℤ), addr⟩
        have hst : incAndTrimSub.step inp
            ⟨.rew2, Function.update tapes 2 (tapeOfList flipped),
              Function.update heads 2 (r : ℤ), addr⟩ =
            ⟨.rew2, Function.update tapes 2 (tapeOfList flipped),
              Function.update heads 2 ((r : ℤ) - 1), addr⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [incAndTrimSub, Function.update_self, hr2, applyAddrOp_hold, tape_write_self]
          refine cfg_mk_eq rfl rfl ?_ rfl
          funext t; fin_cases t <;> simp
        rw [hst] at hs
        exact (hs.trans (ih (by omega))).mono (by omega)
    -- Skip leading `false`s on `flipped`
    have hskip : ∀ p ≤ flipped.length,
        ∃ q, p ≤ q ∧ q ≤ flipped.length ∧
          flipped.drop q = (flipped.drop p).dropWhile (!·) ∧
          Reaches incAndTrimSub inp
            ⟨.skipZeros, Function.update tapes 2 (tapeOfList flipped),
              Function.update heads 2 (p : ℤ), addr⟩
            ⟨.copyTo3, Function.update tapes 2 (tapeOfList flipped),
              Function.update heads 2 (q : ℤ), addr⟩
            (flipped.length - p + 1) := by
      intro p hp
      generalize hrem : flipped.length - p = rem
      induction rem generalizing p with
      | zero =>
        have : p = flipped.length := by omega
        subst this
        refine ⟨flipped.length, le_rfl, le_rfl, by simp, ?_⟩
        have hr2 : Function.update tapes 2 (tapeOfList flipped) 2 (flipped.length : ℤ) = none := by
          simpa using tapeOfList_of_ge le_rfl
        have hs := Reaches.step incAndTrimSub inp
          ⟨.skipZeros, Function.update tapes 2 (tapeOfList flipped),
            Function.update heads 2 (flipped.length : ℤ), addr⟩
        have hst : incAndTrimSub.step inp
            ⟨.skipZeros, Function.update tapes 2 (tapeOfList flipped),
              Function.update heads 2 (flipped.length : ℤ), addr⟩ =
            ⟨.copyTo3, Function.update tapes 2 (tapeOfList flipped),
              Function.update heads 2 (flipped.length : ℤ), addr⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [incAndTrimSub, Function.update_self, hr2, applyAddrOp_hold, tape_write_self]
          refine cfg_mk_eq rfl rfl ?_ rfl
          funext t; simp
        rw [hst] at hs; exact hs
      | succ r ih =>
        have hplt : p < flipped.length := by omega
        have hr2 : Function.update tapes 2 (tapeOfList flipped) 2 (p : ℤ) = some flipped[p] := by
          simp [tapeOfList_ofNat, hplt]
        cases hb : flipped[p]
        · have hs := Reaches.step incAndTrimSub inp
            ⟨.skipZeros, Function.update tapes 2 (tapeOfList flipped),
              Function.update heads 2 (p : ℤ), addr⟩
          have hst : incAndTrimSub.step inp
              ⟨.skipZeros, Function.update tapes 2 (tapeOfList flipped),
                Function.update heads 2 (p : ℤ), addr⟩ =
              ⟨.skipZeros, Function.update tapes 2 (tapeOfList flipped),
                Function.update heads 2 ((p + 1 : ℕ) : ℤ), addr⟩ := by
            rw [RATMSub.step_of_not_done _ _ rfl]
            simp only [incAndTrimSub, Function.update_self, hr2, hb, applyAddrOp_hold,
              tape_write_self]
            refine cfg_mk_eq rfl rfl ?_ rfl
            funext t; fin_cases t <;> simp
          rw [hst] at hs
          obtain ⟨q, hq1, hq2, hqdrop, hrec⟩ := ih (p + 1) (by omega) (by omega)
          refine ⟨q, by omega, hq2, ?_, (hs.trans hrec).mono (by omega)⟩
          rw [List.drop_eq_getElem_cons hplt, hb, List.dropWhile_cons]
          simpa using hqdrop
        · refine ⟨p, le_rfl, hp, ?_, ?_⟩
          · rw [List.drop_eq_getElem_cons hplt, hb, List.dropWhile_cons]; simp
          · have hs := Reaches.step incAndTrimSub inp
              ⟨.skipZeros, Function.update tapes 2 (tapeOfList flipped),
                Function.update heads 2 (p : ℤ), addr⟩
            have hst : incAndTrimSub.step inp
                ⟨.skipZeros, Function.update tapes 2 (tapeOfList flipped),
                  Function.update heads 2 (p : ℤ), addr⟩ =
                ⟨.copyTo3, Function.update tapes 2 (tapeOfList flipped),
                  Function.update heads 2 (p : ℤ), addr⟩ := by
              rw [RATMSub.step_of_not_done _ _ rfl]
              simp only [incAndTrimSub, Function.update_self, hr2, hb, applyAddrOp_hold,
                tape_write_self]
              refine cfg_mk_eq rfl rfl ?_ rfl
              funext t; simp
            rw [hst] at hs; exact hs.mono (by omega)
    have hfl_len : flipped.length = dBits.length := by rw [hEq]; simp [flipped]
    have hmsb_fl : msbNat flipped = msbNat dBits + 1 := by
      have ht_rep : ∀ n, msbNat (List.replicate n true) = 2 ^ n - 1 := by
        intro n; induction n with
        | zero => simp [msbNat_nil]
        | succ m ih =>
          rw [List.replicate_succ', msbNat_append, ih, List.length_singleton, pow_one, pow_succ]
          have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          have ht : msbNat [true] = 1 := rfl
          rw [ht]; omega
      have hf_rep : ∀ n, msbNat (List.replicate n false) = 0 := by
        intro n; induction n with
        | zero => simp [msbNat_nil]
        | succ m ih => rw [List.replicate_succ', msbNat_append, ih]; rfl
      rw [hEq, show flipped = u ++ [true] ++ List.replicate k false from rfl]
      rw [msbNat_append, msbNat_append, msbNat_append, msbNat_append, ht_rep k, hf_rep k]
      simp only [List.length_replicate, List.length_singleton, pow_one, Nat.add_zero]
      have h0 : msbNat [false] = 0 := rfl
      have h1' : msbNat [true] = 1 := rfl
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [h0, h1']
      have hmul : (msbNat u * 2 + 1) * 2 ^ k = (msbNat u * 2 + 0) * 2 ^ k + 2 ^ k := by ring
      omega
    obtain ⟨q, _, hq2, hqdrop, hsk⟩ := hskip 0 (Nat.zero_le _)
    simp only [Nat.cast_zero, List.drop_zero, Nat.sub_zero] at hqdrop hsk
    have htoMsb : flipped.drop q = toMsbBits (msbNat dBits + 1) := by
      rw [hqdrop, ← hmsb_fl, toMsbBits_eq_dropWhile_false (by omega)]
    have hcp := hcopy_rew flipped [] q hq2
    simp only [List.length_nil, Nat.cast_zero, List.nil_append, Nat.zero_add, htoMsb] at hcp
    have ht3_upd :
        Function.update (Function.update tapes 2 (tapeOfList flipped)) 3 (tapeOfList []) =
        Function.update tapes 2 (tapeOfList flipped) := by
      funext t z; fin_cases t <;> simp [ht3]
    have hh3_upd : Function.update (Function.update heads 2 (q : ℤ)) 3 0 =
        Function.update heads 2 (q : ℤ) := by
      funext t; fin_cases t <;> simp [hh3]
    rw [ht3_upd, hh3_upd] at hcp
    have hrew := hrew2 u.length (by simp [flipped])
    exact ⟨tapeOfList flipped, (flipped.length : ℤ),
      ((((((h1.trans hfl).trans hsf).trans hrew).trans hsk).trans hcp).mono
        (by rw [hfl_len] at *; have : u.length ≤ dBits.length := by rw [hEq]; simp
            omega)).toComputes rfl⟩


end Papers.toc_v013a004
