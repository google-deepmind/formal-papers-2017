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

public import Papers.toc_v013a004.EncodingUnaryAux
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polylogarithmic-Time Reduction from Unary to Binary MCSP (Proposition 2.2 / A.1)

This module proves the first half of **Proposition 2.2** / **Proposition A.1** of Murray and
Williams (2017): there is a `TIME(O((Nat.clog 2 (n + 2)) ^ 2))` random-access Turing machine
reduction from `MCSPUnary` to `MCSPBinary`.

## Main results

* `Papers.«toc-v013a004».unary_to_binary_reduction`: `TIME(O(log^2 n))` reduction from `MCSPUnary`
  to `MCSPBinary`.
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

private theorem ite_write_self_u {α : Type} (f : ℤ → α) (h : ℤ) :
    (fun z => if z = h then f h else f z) = f := by
  funext z; by_cases hz : z = h <;> simp [hz]

private inductive IndexKState : Type
  | checkK
  | checkZero (b : Bool)
  | rewBoth
  | dec0
  | rew0
  | finish (out : LocalOut)
  deriving DecidableEq

private instance : Fintype IndexKState :=
  Fintype.ofEquiv (Fin 9)
    { toFun := fun i =>
        match i.val with
        | 0 => .checkK | 1 => .rewBoth | 2 => .dec0 | 3 => .rew0
        | 4 => .checkZero false | 5 => .checkZero true
        | 6 => .finish (.bit false) | 7 => .finish (.bit true) | _ => .finish .oob
      invFun := fun
        | .checkK => 0 | .rewBoth => 1 | .dec0 => 2 | .rew0 => 3
        | .checkZero false => 4 | .checkZero true => 5
        | .finish (.bit false) => 6 | .finish (.bit true) => 7 | .finish .oob => 8
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by
        rintro (_ | b | _ | _ | _ | o)
        · rfl
        · cases b <;> rfl
        · rfl
        · rfl
        · rfl
        · cases o with
          | bit b => cases b <;> rfl
          | oob => rfl }

/-- Given `tapes 0 = tapeOfList (fixedBits w i)` (`2 ^ ℓ ≤ i < 2 ^ (ℓ + 1)`), `tapes 1 =
tapeOfList (List.replicate ℓ true)`, and `tapes 3 = tapeOfList kBits`, returns
`(kBits[i - 2 ^ ℓ]?).elim .oob .bit` in `O((kBits.length + 1) * (ℓ + 1))` steps. -/
private def indexKSub : RATMSub 4 IndexKState LocalOut where
  start := .checkK
  done
    | .finish o => some o
    | _ => none
  wantsQuery _ := false
  trans st syms _ _ :=
    match st with
    | .checkK =>
      match syms 3 with
      | none => (.finish .oob, syms, fun _ => .stay, .hold)
      | some b => (.checkZero b, syms, fun _ => .stay, .hold)
    | .checkZero b =>
      match syms 1 with
      | none => (.finish (.bit b), syms, fun _ => .stay, .hold)
      | some _ =>
        match syms 0 with
        | some true => (.rewBoth, syms, fun _ => .stay, .hold)
        | _ => (.checkZero b, syms, fun t => if t = 0 ∨ t = 1 then .right else .stay, .hold)
    | .rewBoth =>
      match syms 1 with
      | some _ => (.rewBoth, syms, fun t => if t = 0 ∨ t = 1 then .left else .stay, .hold)
      | none => (.dec0, syms, fun t => if t = 0 ∨ t = 1 then .right else .stay, .hold)
    | .dec0 =>
      match syms 0 with
      | some false =>
        (.dec0, Function.update syms 0 (some true),
          fun t => if t = 0 then .right else .stay, .hold)
      | _ =>
        (.rew0, Function.update syms 0 (some false),
          fun t => if t = 0 then .left else .stay, .hold)
    | .rew0 =>
      match syms 0 with
      | some _ => (.rew0, syms, fun t => if t = 0 then .left else .stay, .hold)
      | none => (.checkK, syms, fun t => if t = 0 ∨ t = 3 then .right else .stay, .hold)
    | .finish o => (.finish o, syms, fun _ => .stay, .hold)

private theorem computes_indexKSub (inp : ℕ → Option Bool)
    (tapes : Fin 4 → ℤ → Option Bool) (heads : Fin 4 → ℤ) (addr : List Bool)
    {w ℓ r : ℕ} (hr : r < 2 ^ ℓ) (_ : ℓ ≤ w) (tail0 : List Bool)
    (kBits : List Bool)
    (ht0 : tapes 0 = tapeOfList (fixedBits ℓ r ++ tail0))
    (ht1 : tapes 1 = tapeOfList (List.replicate ℓ true))
    (ht3 : tapes 3 = tapeOfList kBits)
    (hh0 : heads 0 = 0) (hh1 : heads 1 = 0) (hh3 : heads 3 = 0) :
    ∃ t0' h', indexKSub.Computes inp tapes heads addr
      ((kBits.length + 1) * (4 * ℓ + 10))
      (match kBits[r]? with | some b => .bit b | none => .oob)
      (Function.update tapes 0 t0') h' addr := by
  -- Prove generalized reachability starting at `(r, pos)` with `kBits` on tape 3
  suffices ∀ (j : ℕ) (rv : ℕ), j ≤ kBits.length → rv < 2 ^ ℓ →
      ∃ t0' h',
        Reaches indexKSub inp
          ⟨.checkK, Function.update tapes 0 (tapeOfList (fixedBits ℓ rv ++ tail0)),
            Function.update heads 3 (j : ℤ), addr⟩
          ⟨.finish (match kBits[j + rv]? with | some b => .bit b | none => .oob),
            Function.update tapes 0 t0', h', addr⟩
          ((kBits.length - j + 1) * (4 * ℓ + 10)) by
    obtain ⟨t0', h', hreach⟩ := this 0 r (Nat.zero_le _) hr
    have ht0_eq : Function.update tapes 0 (tapeOfList (fixedBits ℓ r ++ tail0)) = tapes :=
      Function.update_eq_self_iff.2 ht0.symm
    have hh3_eq : Function.update heads 3 (0 : ℤ) = heads :=
      Function.update_eq_self_iff.2 hh3.symm
    simp only [Nat.cast_zero, Nat.zero_add, Nat.sub_zero, ht0_eq, hh3_eq] at hreach
    exact ⟨t0', h', hreach.toComputes rfl⟩
  intro j rv hj hrv
  generalize hrem : kBits.length - j = rem
  induction rem generalizing j rv with
  | zero =>
    have hjeq : j = kBits.length := by omega
    subst hjeq
    have hr3 : Function.update tapes 0 (tapeOfList (fixedBits ℓ rv ++ tail0)) 3
        (Function.update heads 3 (kBits.length : ℤ) 3) = none := by
      rw [Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0), Function.update_self, ht3]
      exact tapeOfList_of_ge le_rfl
    have hs := Reaches.step indexKSub inp
      ⟨.checkK, Function.update tapes 0 (tapeOfList (fixedBits ℓ rv ++ tail0)),
        Function.update heads 3 (kBits.length : ℤ), addr⟩
    have hst : indexKSub.step inp
        ⟨.checkK, Function.update tapes 0 (tapeOfList (fixedBits ℓ rv ++ tail0)),
          Function.update heads 3 (kBits.length : ℤ), addr⟩ =
        ⟨.finish .oob, Function.update tapes 0 (tapeOfList (fixedBits ℓ rv ++ tail0)),
          Function.update heads 3 (kBits.length : ℤ), addr⟩ := by
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [indexKSub, hr3, applyAddrOp_hold, tape_write_self]
      refine cfg_mk_eq rfl rfl ?_ rfl
      funext t; simp
    rw [hst] at hs
    have hnone : kBits[kBits.length + rv]? = none := List.getElem?_eq_none (by omega)
    rw [hnone]
    exact ⟨_, _, hs.mono (by omega)⟩
  | succ m ih =>
    have hjlt : j < kBits.length := by omega
    set b := kBits[j]
    set tCur := Function.update tapes 0 (tapeOfList (fixedBits ℓ rv ++ tail0))
    set hCur := Function.update heads 3 (j : ℤ)
    have hr3 : tCur 3 (hCur 3) = some b := by simp [tCur, hCur, ht3, tapeOfList_ofNat, hjlt, b]
    have hstep1 : indexKSub.step inp ⟨.checkK, tCur, hCur, addr⟩ =
        ⟨.checkZero b, tCur, hCur, addr⟩ := by
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [indexKSub, hr3, applyAddrOp_hold, tape_write_self]
      refine cfg_mk_eq rfl rfl ?_ rfl
      funext t; simp
    have hs1 := Reaches.step indexKSub inp ⟨.checkK, tCur, hCur, addr⟩
    rw [hstep1] at hs1
    by_cases hrv0 : rv = 0
    · -- `rv = 0`: walk `ℓ` cells seeing all `false`, then hit `syms 1 = none` -> `.finish (.bit b)`
      subst hrv0
      have hwalk0 : ∀ p ≤ ℓ,
          Reaches indexKSub inp
            ⟨.checkZero b, tCur,
              Function.update (Function.update hCur 0 (p : ℤ)) 1 (p : ℤ), addr⟩
            ⟨.finish (.bit b), tCur,
              Function.update (Function.update hCur 0 (ℓ : ℤ)) 1 (ℓ : ℤ), addr⟩
            (ℓ - p + 1) := by
        intro p hp
        generalize hd : ℓ - p = d
        induction d generalizing p with
        | zero =>
          have hpℓ : p = ℓ := by omega
          rw [hpℓ]
          have hr1 : tCur 1 (Function.update (Function.update hCur 0 (ℓ : ℤ)) 1 (ℓ : ℤ) 1) =
              none := by
            rw [show tCur 1 = tapeOfList (List.replicate ℓ true) from by simp [tCur, ht1],
              Function.update_self]
            exact tapeOfList_of_ge (by simp)
          have hs := Reaches.step indexKSub inp
            ⟨.checkZero b, tCur,
              Function.update (Function.update hCur 0 (ℓ : ℤ)) 1 (ℓ : ℤ), addr⟩
          have hst : indexKSub.step inp
              ⟨.checkZero b, tCur,
                Function.update (Function.update hCur 0 (ℓ : ℤ)) 1 (ℓ : ℤ), addr⟩ =
              ⟨.finish (.bit b), tCur,
                Function.update (Function.update hCur 0 (ℓ : ℤ)) 1 (ℓ : ℤ), addr⟩ := by
            rw [RATMSub.step_of_not_done _ _ rfl]
            simp only [indexKSub, hr1, applyAddrOp_hold, tape_write_self]
            refine cfg_mk_eq rfl rfl ?_ rfl
            funext t; simp
          rw [hst] at hs; exact hs
        | succ s ihs =>
          have hplt : p < ℓ := by omega
          have hr1 : tCur 1 (Function.update (Function.update hCur 0 (p : ℤ)) 1 (p : ℤ) 1) =
              some true := by simp [tCur, ht1, tapeOfList_ofNat, hplt]
          have hr0 : tCur 0 (Function.update (Function.update hCur 0 (p : ℤ)) 1 (p : ℤ) 0) =
              some false := by
            simp only [tCur, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
              Function.update_self, tapeOfList_ofNat]
            rw [List.getElem?_append_left (by simp [hplt]),
              List.getElem?_eq_getElem (by simp [hplt])]
            simp
          have hs := Reaches.step indexKSub inp
            ⟨.checkZero b, tCur,
              Function.update (Function.update hCur 0 (p : ℤ)) 1 (p : ℤ), addr⟩
          have hst : indexKSub.step inp
              ⟨.checkZero b, tCur,
                Function.update (Function.update hCur 0 (p : ℤ)) 1 (p : ℤ), addr⟩ =
              ⟨.checkZero b, tCur,
                Function.update (Function.update hCur 0 ((p + 1 : ℕ) : ℤ)) 1 ((p + 1 : ℕ) : ℤ),
                addr⟩ := by
            rw [RATMSub.step_of_not_done _ _ rfl]
            simp only [indexKSub, hr1, hr0, applyAddrOp_hold, tape_write_self]
            refine cfg_mk_eq rfl rfl ?_ rfl
            funext t; fin_cases t <;> simp
          rw [hst] at hs
          exact (hs.trans (ihs (p + 1) (by omega) (by omega))).mono (by omega)
      have hh01 : Function.update (Function.update hCur 0 (0 : ℤ)) 1 (0 : ℤ) = hCur := by
        funext t; fin_cases t <;> simp [hCur, hh0, hh1]
      have hw := hwalk0 0 (Nat.zero_le ℓ)
      simp only [Nat.cast_zero, Nat.sub_zero, hh01] at hw
      have hget : kBits[j + 0]? = some b := by simp [hjlt, b]
      rw [hget]
      exact ⟨_, _, (hs1.trans hw).mono (by nlinarith)⟩
    · -- `rv > 0`: find least index `tz < ℓ` where `rv.testBit tz = true`
      have hpos_rv : 0 < rv := Nat.pos_of_ne_zero hrv0
      have hlog_tb : rv.testBit (Nat.log 2 rv) = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have h1 : 2 ^ Nat.log 2 rv ≤ rv := Nat.pow_log_le_self 2 hrv0
        have h2 : rv < 2 ^ (Nat.log 2 rv + 1) := Nat.lt_pow_succ_log_self (by norm_num) rv
        have hdiv : rv / 2 ^ Nat.log 2 rv = 1 := by
          have hpos2 : 0 < 2 ^ Nat.log 2 rv := by positivity
          have hlt2 : rv < 2 ^ Nat.log 2 rv * 2 := by rw [pow_succ] at h2; exact h2
          exact Nat.le_antisymm (Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul hlt2))
            (Nat.div_pos h1 hpos2)
        rw [hdiv]; decide
      have hex : ∃ t, rv.testBit t = true := ⟨Nat.log 2 rv, hlog_tb⟩
      let tz := Nat.find hex
      have htz_true : rv.testBit tz = true := Nat.find_spec hex
      have htz_min : ∀ p < tz, rv.testBit p = false := fun p hp =>
        Bool.eq_false_iff.2 (Nat.find_min hex hp)
      have htz_lt : tz < ℓ := by
        by_contra hge
        have hf : rv.testBit tz = false := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hrv (Nat.pow_le_pow_right (by norm_num) (by omega)))
        rw [hf] at htz_true; exact Bool.noConfusion htz_true
      -- Walk right `tz` steps on `0` & `1`, then enter `rewBoth` at `tz`
      have hfind_walk : ∀ p ≤ tz,
          Reaches indexKSub inp
            ⟨.checkZero b, tCur,
              Function.update (Function.update hCur 0 (p : ℤ)) 1 (p : ℤ), addr⟩
            ⟨.rewBoth, tCur,
              Function.update (Function.update hCur 0 (tz : ℤ)) 1 (tz : ℤ), addr⟩
            (tz - p + 1) := by
        intro p hp
        generalize hd : tz - p = d
        induction d generalizing p with
        | zero =>
          obtain rfl : p = tz := by omega
          have hr1 : tCur 1 (Function.update (Function.update hCur 0 (tz : ℤ)) 1 (tz : ℤ) 1) =
              some true := by simp [tCur, ht1, tapeOfList_ofNat, htz_lt]
          have hr0 : tCur 0 (Function.update (Function.update hCur 0 (tz : ℤ)) 1 (tz : ℤ) 0) =
              some true := by
            simp only [tCur, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
              Function.update_self, tapeOfList_ofNat]
            rw [List.getElem?_append_left (by simp [htz_lt]),
              List.getElem?_eq_getElem (by simp [htz_lt])]
            simp [htz_true]
          have hs := Reaches.step indexKSub inp
            ⟨.checkZero b, tCur,
              Function.update (Function.update hCur 0 (tz : ℤ)) 1 (tz : ℤ), addr⟩
          have hst : indexKSub.step inp
              ⟨.checkZero b, tCur,
                Function.update (Function.update hCur 0 (tz : ℤ)) 1 (tz : ℤ), addr⟩ =
              ⟨.rewBoth, tCur,
                Function.update (Function.update hCur 0 (tz : ℤ)) 1 (tz : ℤ), addr⟩ := by
            rw [RATMSub.step_of_not_done _ _ rfl]
            simp only [indexKSub, hr1, hr0, applyAddrOp_hold, tape_write_self]
            refine cfg_mk_eq rfl rfl ?_ rfl
            funext t; simp
          rw [hst] at hs; exact hs
        | succ s ihs =>
          have hplt : p < tz := by omega
          have hpl : p < ℓ := lt_trans hplt htz_lt
          have hr1 : tCur 1 (Function.update (Function.update hCur 0 (p : ℤ)) 1 (p : ℤ) 1) =
              some true := by simp [tCur, ht1, tapeOfList_ofNat, hpl]
          have hr0 : tCur 0 (Function.update (Function.update hCur 0 (p : ℤ)) 1 (p : ℤ) 0) =
              some false := by
            simp only [tCur, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
              Function.update_self, tapeOfList_ofNat]
            rw [List.getElem?_append_left (by simp [hpl]),
              List.getElem?_eq_getElem (by simp [hpl])]
            simp [htz_min p hplt]
          have hs := Reaches.step indexKSub inp
            ⟨.checkZero b, tCur,
              Function.update (Function.update hCur 0 (p : ℤ)) 1 (p : ℤ), addr⟩
          have hst : indexKSub.step inp
              ⟨.checkZero b, tCur,
                Function.update (Function.update hCur 0 (p : ℤ)) 1 (p : ℤ), addr⟩ =
              ⟨.checkZero b, tCur,
                Function.update (Function.update hCur 0 ((p + 1 : ℕ) : ℤ)) 1 ((p + 1 : ℕ) : ℤ),
                addr⟩ := by
            rw [RATMSub.step_of_not_done _ _ rfl]
            simp only [indexKSub, hr1, hr0, applyAddrOp_hold, tape_write_self]
            refine cfg_mk_eq rfl rfl ?_ rfl
            funext t; fin_cases t <;> simp
          rw [hst] at hs
          exact (hs.trans (ihs (p + 1) (by omega) (by omega))).mono (by omega)
      -- Rewind both `0` & `1` from `tz` down to `-1` then step right to `0` into `dec0`
      have hrewB : ∀ p ≤ ℓ,
          Reaches indexKSub inp
            ⟨.rewBoth, tCur,
              Function.update (Function.update hCur 0 ((p : ℤ) - 1)) 1 ((p : ℤ) - 1), addr⟩
            ⟨.dec0, tCur, hCur, addr⟩ (p + 1) := by
        intro p hp
        induction p with
        | zero =>
          have hr1 : tCur 1 (Function.update (Function.update hCur 0 (-1)) 1 (-1) 1) = none := by
            rw [show tCur 1 = tapeOfList (List.replicate ℓ true) from by simp [tCur, ht1],
              Function.update_self]
            exact tapeOfList_of_neg (by omega)
          have hs := Reaches.step indexKSub inp
            ⟨.rewBoth, tCur, Function.update (Function.update hCur 0 (-1)) 1 (-1), addr⟩
          have hst : indexKSub.step inp
              ⟨.rewBoth, tCur, Function.update (Function.update hCur 0 (-1)) 1 (-1), addr⟩ =
              ⟨.dec0, tCur, hCur, addr⟩ := by
            rw [RATMSub.step_of_not_done _ _ rfl]
            simp only [indexKSub, hr1, applyAddrOp_hold, tape_write_self]
            refine cfg_mk_eq rfl rfl ?_ rfl
            funext t; fin_cases t <;> simp [hCur, hh0, hh1]
          rw [hst] at hs; simpa using hs
        | succ s ihs =>
          have hslt : s < ℓ := by omega
          have hr1 : tCur 1 (Function.update (Function.update hCur 0 (s : ℤ)) 1 (s : ℤ) 1) =
              some true := by simp [tCur, ht1, tapeOfList_ofNat, hslt]
          rw [show ((s + 1 : ℕ) : ℤ) - 1 = (s : ℤ) by omega]
          have hs := Reaches.step indexKSub inp
            ⟨.rewBoth, tCur, Function.update (Function.update hCur 0 (s : ℤ)) 1 (s : ℤ), addr⟩
          have hst : indexKSub.step inp
              ⟨.rewBoth, tCur, Function.update (Function.update hCur 0 (s : ℤ)) 1 (s : ℤ), addr⟩ =
              ⟨.rewBoth, tCur,
                Function.update (Function.update hCur 0 ((s : ℤ) - 1)) 1 ((s : ℤ) - 1), addr⟩ := by
            rw [RATMSub.step_of_not_done _ _ rfl]
            simp only [indexKSub, hr1, applyAddrOp_hold, tape_write_self]
            refine cfg_mk_eq rfl rfl ?_ rfl
            funext t; fin_cases t <;> simp
          rw [hst] at hs
          exact (hs.trans (ihs (by omega))).mono (by omega)
      -- Decrement: flip bits `0 .. tz - 1` (`false -> true`) and bit `tz` (`true -> false`)
      have hdec_bits : fixedBits ℓ (rv - 1) =
          List.replicate tz true ++ [false] ++ (fixedBits ℓ rv).drop (tz + 1) := by
        -- Prove bitwise: `rv - 1` flips `0 .. tz - 1` to `true`, `tz` to `false`, leaves `> tz`
        have hdiv_pow : 2 ^ tz ∣ rv := by
          have hmod : rv % 2 ^ tz = 0 := by
            apply Nat.eq_of_testBit_eq
            intro q
            rw [Nat.zero_testBit, Nat.testBit_mod_two_pow]
            by_cases hq : q < tz
            · simp [hq, htz_min q hq]
            · simp [hq]
          exact Nat.dvd_of_mod_eq_zero hmod
        have htb_mod : ∀ a u : ℕ, a.testBit u = decide ((a / 2 ^ u) % 2 = 1) := by
          intro a u
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
          rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ u) with h | h <;> simp [h]
        obtain ⟨q, hq⟩ := hdiv_pow
        have hq_odd : q % 2 = 1 := by
          have htb := htz_true
          rw [hq, htb_mod, Nat.mul_div_cancel_left _ (by positivity)] at htb
          simpa using htb
        have hq_pos : 1 ≤ q := by omega
        have hrv_sub : rv - 1 = (q - 1) * 2 ^ tz + (2 ^ tz - 1) := by
          have h2pos : 1 ≤ 2 ^ tz := Nat.one_le_two_pow
          rw [hq, Nat.mul_comm]
          have : q * 2 ^ tz = (q - 1) * 2 ^ tz + 2 ^ tz := by
            rw [Nat.sub_mul,
              Nat.one_mul]; exact (Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hq_pos)).symm
          omega
        apply List.ext_getElem
        · simp; omega
        · intro idx hi1 hi2
          have hidx_lt : idx < ℓ := by simpa using hi1
          simp only [fixedBits_eq_ofFn, List.getElem_ofFn]
          by_cases h1 : idx < tz
          · rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega)]
            simp only [List.getElem_replicate]
            rw [hrv_sub, htb_mod]
            have hpow : 2 ^ tz = 2 ^ idx * 2 ^ (tz - idx) := by
              rw [← pow_add, Nat.add_sub_cancel' (by omega)]
            have hdiv : ((q - 1) * 2 ^ tz + (2 ^ tz - 1)) / 2 ^ idx =
                (q - 1) * 2 ^ (tz - idx) + (2 ^ (tz - idx) - 1) := by
              have h1' : 1 ≤ 2 ^ idx := Nat.one_le_two_pow
              have h2' : 1 ≤ 2 ^ (tz - idx) := Nat.one_le_two_pow
              have hsplit : (q - 1) * 2 ^ tz + (2 ^ tz - 1) =
                  (2 ^ idx - 1) + ((q - 1) * 2 ^ (tz - idx) + (2 ^ (tz - idx) - 1)) * 2 ^ idx := by
                have hmul : (2 ^ (tz - idx) - 1) * 2 ^ idx + 2 ^ idx = 2 ^ tz := by
                  rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ h2'),
                    Nat.mul_comm, ← hpow]
                have hmul2 : (q - 1) * 2 ^ tz = (q - 1) * 2 ^ (tz - idx) * 2 ^ idx := by
                  rw [hpow]; ring
                rw [Nat.add_mul, ← hmul2]
                omega
              rw [hsplit, Nat.add_mul_div_right _ _ (by positivity),
                Nat.div_eq_of_lt (by omega : 2 ^ idx - 1 < 2 ^ idx), Nat.zero_add]
            rw [hdiv]
            have heven : 2 ∣ 2 ^ (tz - idx) := by
              rw [show tz - idx = (tz - idx - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 2 _
            obtain ⟨c, hc⟩ := heven
            have hc1 : 1 ≤ c := by
              have : 1 ≤ 2 ^ (tz - idx) := Nat.one_le_two_pow; omega
            rw [hc]
            have hmod : ((q - 1) * (2 * c) + (2 * c - 1)) % 2 = 1 := by
              rw [Nat.add_mod, Nat.mul_mod, show (2 * c) % 2 = 0 by omega, mul_zero,
                Nat.zero_mod, zero_add, Nat.mod_mod]
              omega
            simp [hmod]
          · by_cases h2 : idx = tz
            · subst h2
              rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
              simp only [List.length_replicate, Nat.sub_self, List.getElem_singleton]
              rw [hrv_sub, htb_mod, Nat.add_comm ((q - 1) * 2 ^ tz) (2 ^ tz - 1),
                Nat.add_mul_div_right _ _ (by positivity),
                Nat.div_eq_of_lt (by have : 1 ≤ 2 ^ tz := Nat.one_le_two_pow; omega),
                Nat.zero_add]
              have : (q - 1) % 2 = 0 := by omega
              simp [this]
            · have hgt : tz + 1 ≤ idx := by omega
              rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_append, List.length_replicate, List.length_singleton,
                List.getElem_drop, List.getElem_ofFn]
              rw [show tz + 1 + (idx - (tz + 1)) = idx by omega]
              rw [hrv_sub, hq, htb_mod, htb_mod]
              have hpow : 2 ^ idx = 2 ^ tz * 2 ^ (idx - tz) := by
                rw [← pow_add, Nat.add_sub_cancel' (by omega)]
              have h1' : ((q - 1) * 2 ^ tz + (2 ^ tz - 1)) / 2 ^ idx =
                (q - 1) / 2 ^ (idx - tz) := by
                rw [hpow, ← Nat.div_div_eq_div_mul]
                congr 1
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
                  Nat.div_eq_of_lt (by have : 1 ≤ 2 ^ tz :=
                    Nat.one_le_two_pow; omega), Nat.zero_add]
              have h2' : 2 ^ tz * q / 2 ^ idx = q / 2 ^ (idx - tz) := by
                rw [hpow, Nat.mul_div_mul_left _ _ (by positivity)]
              have hdiv_eq : (q - 1) / 2 ^ (idx - tz) = q / 2 ^ (idx - tz) := by
                have hev : 2 ∣ 2 ^ (idx - tz) := by
                  rw [show idx - tz =
                    (idx - tz - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 2 _
                obtain ⟨c, hc⟩ := hev
                rw [hc]
                have hq2 : q = 2 * (q / 2) + 1 := by omega
                have hq1 : q - 1 = 2 * (q / 2) := by omega
                rw [hq1, hq2, Nat.mul_div_mul_left _ _ (by norm_num)]
                rw [← Nat.div_div_eq_div_mul, show (2 * (q / 2) + 1) / 2 = q / 2 by omega]
              rw [h1', h2', hdiv_eq]
      let MkDec (p : ℕ) : List Bool :=
        List.replicate p true ++ (fixedBits ℓ rv).drop p ++ tail0
      have hdec_loop : ∀ p ≤ tz,
          Reaches indexKSub inp
            ⟨.dec0, Function.update tapes 0 (tapeOfList (MkDec p)),
              Function.update hCur 0 (p : ℤ), addr⟩
            ⟨.rew0, Function.update tapes 0 (tapeOfList (fixedBits ℓ (rv - 1) ++ tail0)),
              Function.update hCur 0 ((tz : ℤ) - 1), addr⟩
            (tz - p + 1) := by
        intro p hp
        generalize hd : tz - p = d
        induction d generalizing p with
        | zero =>
          have : p = tz := by omega
          subst this
          have hidx_lt : tz < (MkDec tz).length := by simp [MkDec]; omega
          have hr0 : Function.update tapes 0 (tapeOfList (MkDec tz)) 0
              (Function.update hCur 0 (tz : ℤ) 0) = some true := by
            simp only [Function.update_self, tapeOfList_ofNat, MkDec]
            rw [List.getElem?_append_left (by simp; omega),
              List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
              List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem (by simp [htz_lt])]
            simp [htz_true]
          have hset := tapeOfList_update_set (MkDec tz) (i := tz) hidx_lt false
          have hl : (MkDec tz).set tz false = fixedBits ℓ (rv - 1) ++ tail0 := by
            simp only [MkDec]
            rw [List.set_append, ite_eq_left_iff.2 (fun h => by simp at h; omega),
              List.set_append, ite_eq_right_iff.2 (fun h => by simp at h),
              List.length_replicate, Nat.sub_self,
              List.drop_eq_getElem_cons (by simp [htz_lt]), List.set_cons_zero, hdec_bits]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          rw [hl] at hset
          have hs := Reaches.step indexKSub inp
            ⟨.dec0, Function.update tapes 0 (tapeOfList (MkDec tz)),
              Function.update hCur 0 (tz : ℤ), addr⟩
          have hst : indexKSub.step inp
              ⟨.dec0, Function.update tapes 0 (tapeOfList (MkDec tz)),
                Function.update hCur 0 (tz : ℤ), addr⟩ =
              ⟨.rew0, Function.update tapes 0 (tapeOfList (fixedBits ℓ (rv - 1) ++ tail0)),
                Function.update hCur 0 ((tz : ℤ) - 1), addr⟩ := by
            rw [RATMSub.step_of_not_done _ _ rfl]
            simp only [indexKSub, hr0, applyAddrOp_hold]
            refine cfg_mk_eq rfl ?_ ?_ rfl
            · funext t z; fin_cases t
              · simpa using congrFun hset z
              · split_ifs with h <;> simp [h]
              · split_ifs with h <;> simp [h]
              · split_ifs with h <;> simp [h]
            · funext t; fin_cases t <;> simp
          rw [hst] at hs; exact hs
        | succ s ihs =>
          have hplt : p < tz := by omega
          have hpl : p < ℓ := lt_trans hplt htz_lt
          have hidx_lt : p < (MkDec p).length := by simp [MkDec]; omega
          have hr0 : Function.update tapes 0 (tapeOfList (MkDec p)) 0
              (Function.update hCur 0 (p : ℤ) 0) = some false := by
            simp only [Function.update_self, tapeOfList_ofNat, MkDec]
            rw [List.getElem?_append_left (by simp; omega),
              List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
              List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem (by simp [hpl])]
            simp [htz_min p hplt]
          have hset := tapeOfList_update_set (MkDec p) (i := p) hidx_lt true
          have hl : (MkDec p).set p true = MkDec (p + 1) := by
            simp only [MkDec]
            rw [List.set_append, ite_eq_left_iff.2 (fun h => by simp at h; omega),
              List.set_append, ite_eq_right_iff.2 (fun h => by simp at h),
              List.length_replicate, Nat.sub_self,
              List.drop_eq_getElem_cons (by simp [hpl]), List.set_cons_zero,
              List.replicate_succ']
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          rw [hl] at hset
          have hs := Reaches.step indexKSub inp
            ⟨.dec0, Function.update tapes 0 (tapeOfList (MkDec p)),
              Function.update hCur 0 (p : ℤ), addr⟩
          have hst : indexKSub.step inp
              ⟨.dec0, Function.update tapes 0 (tapeOfList (MkDec p)),
                Function.update hCur 0 (p : ℤ), addr⟩ =
              ⟨.dec0, Function.update tapes 0 (tapeOfList (MkDec (p + 1))),
                Function.update hCur 0 ((p + 1 : ℕ) : ℤ), addr⟩ := by
            rw [RATMSub.step_of_not_done _ _ rfl]
            simp only [indexKSub, hr0, applyAddrOp_hold]
            refine cfg_mk_eq rfl ?_ ?_ rfl
            · funext t z; fin_cases t
              · simpa using congrFun hset z
              · split_ifs with h <;> simp [h]
              · split_ifs with h <;> simp [h]
              · split_ifs with h <;> simp [h]
            · funext t; fin_cases t <;> simp
          rw [hst] at hs
          exact (hs.trans (ihs (p + 1) (by omega) (by omega))).mono (by omega)
      -- Rewind tape 0 from `tz - 1` down to `-1`, then step right on `0` and `3` into `checkK`
      set tNext := Function.update tapes 0 (tapeOfList (fixedBits ℓ (rv - 1) ++ tail0))
      have hrew0 : ∀ p ≤ ℓ,
          Reaches indexKSub inp
            ⟨.rew0, tNext, Function.update hCur 0 ((p : ℤ) - 1), addr⟩
            ⟨.checkK, tNext, Function.update heads 3 ((j + 1 : ℕ) : ℤ), addr⟩
            (p + 1) := by
        intro p hp
        induction p with
        | zero =>
          have hr0 : tNext 0 (Function.update hCur 0 (-1) 0) = none := by
            rw [show tNext 0 = tapeOfList (fixedBits ℓ (rv - 1) ++ tail0) from by simp [tNext],
              Function.update_self]
            exact tapeOfList_of_neg (by omega)
          have hs := Reaches.step indexKSub inp
            ⟨.rew0, tNext, Function.update hCur 0 (-1), addr⟩
          have hst : indexKSub.step inp
              ⟨.rew0, tNext, Function.update hCur 0 (-1), addr⟩ =
              ⟨.checkK, tNext, Function.update heads 3 ((j + 1 : ℕ) : ℤ), addr⟩ := by
            rw [RATMSub.step_of_not_done _ _ rfl]
            simp only [indexKSub, hr0, applyAddrOp_hold, tape_write_self]
            refine cfg_mk_eq rfl rfl ?_ rfl
            funext t; fin_cases t <;> simp [hCur, hh0]
          rw [hst] at hs; simpa using hs
        | succ s ihs =>
          have hslt : s < (fixedBits ℓ (rv - 1) ++ tail0).length := by simp; omega
          have hr0 : tNext 0 (Function.update hCur 0 (s : ℤ) 0) =
              some (fixedBits ℓ (rv - 1) ++ tail0)[s] := by simp [tNext, tapeOfList_ofNat]
          rw [show ((s + 1 : ℕ) : ℤ) - 1 = (s : ℤ) by omega]
          have hs := Reaches.step indexKSub inp
            ⟨.rew0, tNext, Function.update hCur 0 (s : ℤ), addr⟩
          have hst : indexKSub.step inp
              ⟨.rew0, tNext, Function.update hCur 0 (s : ℤ), addr⟩ =
              ⟨.rew0, tNext, Function.update hCur 0 ((s : ℤ) - 1), addr⟩ := by
            rw [RATMSub.step_of_not_done _ _ rfl]
            simp only [indexKSub, hr0, applyAddrOp_hold, tape_write_self]
            refine cfg_mk_eq rfl rfl ?_ rfl
            funext t; fin_cases t <;> simp
          rw [hst] at hs
          exact (hs.trans (ihs (by omega))).mono (by omega)
      -- Chain and invoke IH on `(j + 1, rv - 1)`
      have hh01 : Function.update (Function.update hCur 0 (0 : ℤ)) 1 (0 : ℤ) = hCur := by
        funext t; fin_cases t <;> simp [hCur, hh0, hh1]
      have hfw := hfind_walk 0 (Nat.zero_le _)
      simp only [Nat.cast_zero, Nat.sub_zero, hh01] at hfw
      have hrb := hrewB (tz + 1) (by omega)
      rw [show ((tz + 1 : ℕ) : ℤ) - 1 = (tz : ℤ) by omega] at hrb
      have hdl := hdec_loop 0 (Nat.zero_le _)
      have hMk0 : MkDec 0 = fixedBits ℓ rv ++ tail0 := by simp [MkDec]
      have hh0_c : Function.update hCur 0 (0 : ℤ) = hCur := by
        funext t; fin_cases t <;> simp [hCur, hh0]
      simp only [Nat.cast_zero, Nat.sub_zero, hMk0, hh0_c] at hdl
      have hrw := hrew0 tz htz_lt.le
      obtain ⟨t0', h', hrec⟩ := ih (j + 1) (rv - 1) (by omega) (by omega) (by omega)
      rw [show j + 1 + (rv - 1) = j + rv by omega] at hrec
      exact ⟨t0', h',
        ((((((hs1.trans hfw).trans hrb).trans hdl).trans hrw).trans hrec).mono (by nlinarith))⟩

/-- Full 4-tape `RATM` subroutine reducing `MCSPUnary` to `MCSPBinary` in `O(log^2 n)` time. -/
private def unaryToBinarySub :=
  (addrOpSub 4 (.push true)).bind fun _ =>
    (queryAddrSub 4).branchOpt
      (RATMSub.pure LocalOut.oob)
      (fun _ =>
        (doublingSearchSub (1 : Fin 4)).bind fun _ =>
          classifyIndexSub.branchOpt
            (RATMSub.pure LocalOut.oob)
            (fun isHigh =>
              if isHigh then
                (findDiffBitsSub.bind fun _ =>
                  incAndTrimSub.bind fun _ => indexKSub).liftLeft
              else
                queryLowPrefixSub.liftRight))

private abbrev subState {k : ℕ} {S R : Type} (_ : RATMSub k S R) : Type := S

private theorem utb_time_le_low {ℓ c : ℕ} (hℓ : ℓ ≤ c) :
    1 + 1 + (1 + 1 + (2 * 1 + 10 * ℓ + 25 + 1 + (4 * (4 * c) + 4 * ℓ + 25 + 1 + (2 * ℓ + 5)))) ≤
      600 * c ^ 2 + 600 := by
  have hc_sq : c ≤ c ^ 2 := Nat.le_self_pow (by norm_num) c
  omega

private theorem utb_time_le_high {ℓ klen c : ℕ} (hℓ : ℓ ≤ c) (hk : klen ≤ ℓ + 1) :
    1 + 1 + (1 + 1 + (2 * 1 + 10 * ℓ + 25 + 1 + (4 * (4 * c) + 4 * ℓ + 25 + 1 +
      (10 * ℓ ^ 2 + 20 * ℓ + 10 + 1 + (8 * ℓ + 20 + 1 + (klen + 1) * (4 * ℓ + 10)))))) ≤
      600 * c ^ 2 + 600 := by
  have hc_sq : c ≤ c ^ 2 := Nat.le_self_pow (by norm_num) c
  have hℓsq : ℓ ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hℓ 2
  have hmul : (klen + 1) * (4 * ℓ + 10) ≤ (c + 2) * (4 * c + 10) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hexp : (c + 2) * (4 * c + 10) = 4 * c ^ 2 + 18 * c + 20 := by ring
  omega

private theorem utb_time_le_oob {ℓ c : ℕ} (hℓ : ℓ ≤ c) :
    1 + 1 + (1 + 1 + (2 * 1 + 10 * ℓ + 25 + 1 + (4 * (4 * c) + 4 * ℓ + 25 + 1 + 0))) ≤
      600 * c ^ 2 + 600 := by
  have hc_sq : c ≤ c ^ 2 := Nat.le_self_pow (by norm_num) c
  omega

/-- **Proposition 2.2 / A.1 (first direction)**: there is a `TIME(O((Nat.clog 2 (n + 2)) ^ 2))`
reduction from `MCSPUnary` to `MCSPBinary`. -/
theorem unary_to_binary_reduction :
    IsTimeReduction (fun n => (Nat.clog 2 (n + 2)) ^ 2) MCSPUnary MCSPBinary := by
  classical
  have : Fintype (subState (doublingSearchSub (1 : Fin 4))) := inferInstance
  have : Fintype (subState classifyIndexSub) := inferInstance
  refine ⟨⟨4, _, unaryToBinarySub.toRATM, 2, by norm_num, 600,
    fun y => if y.length < 2 then 0 else prefixPow2 y.length +
      (toMsbBits (y.length - prefixPow2 y.length)).length,
    ?_, ?_, ?_⟩⟩
  · -- Polynomial length bound `outLen y ≤ y.length ^ 2 + 2`
    intro y
    split_ifs with hy
    · omega
    · have hy2 : 2 ≤ y.length := by omega
      set ℓ := Nat.log 2 (y.length - 1)
      have hpref_eq : prefixPow2 y.length = 2 ^ ℓ := rfl
      have hp_lt : 2 ^ ℓ < y.length := hpref_eq ▸ prefixPow2_lt hy2
      have h2p : y.length ≤ 2 * 2 ^ ℓ := hpref_eq ▸ le_two_mul_prefixPow2 hy2
      have hk_le : y.length - prefixPow2 y.length ≤ 2 ^ ℓ := by rw [hpref_eq]; omega
      have hlen_le : (toMsbBits (y.length - prefixPow2 y.length)).length ≤ 2 ^ ℓ :=
        (length_toMsbBits_le hk_le).trans (add_one_le_two_pow ℓ)
      change 2 ^ ℓ + (toMsbBits (y.length - prefixPow2 y.length)).length ≤ y.length ^ 2 + 2
      have hsq : 2 * y.length ≤ y.length ^ 2 + 2 := by nlinarith
      omega
  · -- Halting specification for all `(y, i)` with `i < 2 ^ indexWidth 2 y.length`
    intro y i hi
    set w := indexWidth 2 y.length
    set T := 600 * (Nat.clog 2 (y.length + 2)) ^ 2 + 600
    set initT := (unaryToBinarySub.toRATM.initCfg (fixedBits w i)).tapes
    set initH := (unaryToBinarySub.toRATM.initCfg (fixedBits w i)).heads
    have hinit_t : ∀ j : Fin 4, initT j =
        if j = 0 then tapeOfList (fixedBits w i) else tapeOfList [] := by
      intro j; funext z
      fin_cases j <;> simp [initT, tapeOfList_apply_eq]
    have hinit_h : initH = fun _ => 0 := rfl
    have hw_eq : w = 4 * Nat.clog 2 (y.length + 2) := by simp only [w, indexWidth_eq]
    have hp1 := computes_addrOpSub (k := 4) (.push true) (listOracle y) initT initH []
    have hq1 := computes_queryAddrSub (k := 4) (listOracle y) initT initH [true]
    have hval1 : addrVal [true] = 1 := rfl
    by_cases hy : y.length < 2
    · have hnone : listOracle y (addrVal [true]) = none := by
        rw [hval1, listOracle_eq_getElem?, List.getElem?_eq_none (by omega)]
      rw [hnone] at hq1
      have hcomp : unaryToBinarySub.Computes (listOracle y) initT initH []
          (1 + 1 + (1 + 1 + 0)) LocalOut.oob initT initH [true] := by
        dsimp only [unaryToBinarySub]
        exact hp1.bind (hq1.branchOpt_none (RATMSub.computes_pure LocalOut.oob _ _ _ _))
      have hhalt := toRATM_halt_of_computes unaryToBinarySub (listOracle y) (fixedBits w i)
        (T' := T) (by omega) hcomp
      simp [hy, hhalt]
    · have hy2 : 2 ≤ y.length := by omega
      set ℓ := Nat.log 2 (y.length - 1)
      set k := y.length - 2 ^ ℓ
      set kBits := toMsbBits k
      have hlog_le : ℓ ≤ Nat.clog 2 (y.length + 2) := by
        have h1 : 2 ^ ℓ ≤ y.length - 1 := Nat.pow_log_le_self 2 (by omega)
        have h2 : y.length - 1 ≤ y.length + 2 := by omega
        have h3 : y.length + 2 ≤ 2 ^ Nat.clog 2 (y.length + 2) := Nat.le_pow_clog (by norm_num) _
        exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (h1.trans (h2.trans h3))
      have hclog_ge : 2 ≤ Nat.clog 2 (y.length + 2) := by
        have h2 : 2 ≤ Nat.clog 2 4 := by decide
        exact h2.trans (Nat.clog_mono_right 2 (by omega))
      have hw_ge : ℓ + 1 ≤ w := by omega
      have hsome1 : listOracle y (addrVal [true]) = some y[1] := by
        rw [hval1, listOracle_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      rw [hsome1] at hq1
      have hds := computes_doublingSearchSub (1 : Fin 4) y hy2 initT initH [true]
        (by simpa using hinit_t 1) rfl
      set t1 := Function.update initT 1 (tapeOfList (List.replicate ℓ true))
      have hcl := computes_classifyIndexSub (listOracle y) t1 initH [] hi hw_ge
        (by simp only [t1, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
          hinit_t 0, ↓reduceIte])
        (by simp [t1]) rfl rfl
      have hpref_eq : prefixPow2 y.length = 2 ^ ℓ := rfl
      have hp_lt : 2 ^ ℓ < y.length := hpref_eq ▸ prefixPow2_lt hy2
      have h2p : y.length ≤ 2 * 2 ^ ℓ := hpref_eq ▸ le_two_mul_prefixPow2 hy2
      have hk_pos : 0 < k := by omega
      have hk_le : k ≤ 2 ^ ℓ := by omega
      have hkBits_len : kBits.length ≤ ℓ + 1 := length_toMsbBits_le hk_le
      have hkBits_le_pow : kBits.length ≤ 2 ^ ℓ := hkBits_len.trans (add_one_le_two_pow ℓ)
      by_cases hi1 : i < 2 ^ ℓ
      · -- Case `i < 2 ^ ℓ`: output `.bit y[i]`
        simp only [hi1, ↓reduceIte] at hcl
        have hql := computes_queryLowPrefixSub (w := w) (listOracle y) t1 initH hi1 (by omega)
          (by simp only [t1, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
            hinit_t 0, ↓reduceIte])
          (by simp [t1]) rfl rfl
        have hlt_y : i < y.length := lt_trans hi1 hp_lt
        have horacle : listOracle y i = some y[i] := by
          rw [listOracle_eq_getElem?, List.getElem?_eq_getElem hlt_y]
        rw [horacle] at hql
        have hcomp : unaryToBinarySub.Computes (listOracle y) initT initH []
            (1 + 1 + (1 + 1 + (2 * 1 + 10 * ℓ + 25 + 1 + (4 * w + 4 * ℓ + 25 + 1 +
              (2 * ℓ + 5)))))
            (.bit y[i]) t1 initH (fixedBits ℓ i) := by
          dsimp only [unaryToBinarySub]
          exact hp1.bind (hq1.branchOpt_some (hds.bind (hcl.branchOpt_some (by
            simp only [Bool.false_eq_true, ↓reduceIte]; exact hql.liftRight))))
        have htime : 1 + 1 + (1 + 1 + (2 * 1 + 10 * ℓ + 25 + 1 + (4 * w + 4 * ℓ + 25 + 1 +
            (2 * ℓ + 5)))) ≤ T := by
          rw [hw_eq]; exact utb_time_le_low hlog_le
        have hhalt := toRATM_halt_of_computes unaryToBinarySub (listOracle y) (fixedBits w i)
          (T' := T) htime hcomp
        have hlt_out : i < 2 ^ ℓ + kBits.length := by omega
        simp [hy, hpref_eq, hhalt, show i < 2 ^ ℓ +
          (toMsbBits (y.length - 2 ^ ℓ)).length from hlt_out]
      · by_cases hi2 : i < 2 ^ (ℓ + 1)
        · -- Case `2 ^ ℓ ≤ i < 2 ^ (ℓ + 1)`: compute `d`, `kBits`, and index `kBits[i - 2 ^ ℓ]?`
          simp only [hi1, hi2, ↓reduceIte] at hcl
          have hfd := computes_findDiffBitsSub y hy2 t1 initH
            (by simp only [t1, Function.update_self]; rfl)
            (by simp only [t1, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
              hinit_t 2]; rfl) rfl rfl
          set d := y.length - 1 - 2 ^ ℓ
          set t2 := Function.update t1 2 (tapeOfList (msbPrefix ℓ d ℓ))
          obtain ⟨t2', h2', hinc⟩ := computes_incAndTrimSub (listOracle y) t2 initH []
            (msbPrefix ℓ d ℓ) (by simp [t2])
            (by simp only [t2, t1, Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2),
              Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1), hinit_t 3]; rfl) rfl rfl
          have hd_lt : d < 2 ^ ℓ := by omega
          have hmsb_d : msbNat (msbPrefix ℓ d ℓ) + 1 = k := by
            rw [msbNat_msbPrefix ℓ d hd_lt]; omega
          rw [hmsb_d] at hinc
          set t3 := Function.update (Function.update t2 2 t2') 3 (tapeOfList kBits)
          set h3 := Function.update initH 2 h2'
          set r := i - 2 ^ ℓ
          have hr_lt : r < 2 ^ ℓ := by rw [pow_succ'] at hi2; omega
          have hi_eq : i = 2 ^ ℓ + r := by omega
          have hfb_split : fixedBits w i =
              fixedBits ℓ r ++ (fixedBits w i).drop ℓ := by
            have htk : (fixedBits w i).take ℓ = fixedBits ℓ r := by
              rw [hi_eq]
              apply List.ext_getElem
              · simp; omega
              · intro idx h1 h2
                simp only [List.getElem_take, fixedBits_eq_ofFn, List.getElem_ofFn]
                exact Nat.testBit_two_pow_add_gt (by simpa using h2) r
            rw [← htk, List.take_append_drop]
          obtain ⟨t0', h', hidx⟩ := computes_indexKSub (listOracle y) t3 h3 [] hr_lt (by omega)
            ((fixedBits w i).drop ℓ) kBits
            (by rw [show t3 0 = initT 0 from by simp [t3, t2, t1], hinit_t 0]
                simp only [↓reduceIte]; conv_lhs => rw [hfb_split])
            (by simp only [t3, t2, t1, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
              Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2), Function.update_self])
            (by simp [t3])
            (by simp only [h3, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2), hinit_h])
            (by simp only [h3, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2), hinit_h])
            (by simp only [h3, Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2), hinit_h])
          have hcomp : unaryToBinarySub.Computes (listOracle y) initT initH []
              (1 + 1 + (1 + 1 + (2 * 1 + 10 * ℓ + 25 + 1 + (4 * w + 4 * ℓ + 25 + 1 +
                (10 * ℓ ^ 2 + 20 * ℓ + 10 + 1 + (8 * (msbPrefix ℓ d ℓ).length + 20 + 1 +
                  (kBits.length + 1) * (4 * ℓ + 10)))))))
              (match kBits[r]? with | some b => LocalOut.bit b | none => LocalOut.oob)
              (Function.update t3 0 t0') h' [] := by
            dsimp only [unaryToBinarySub]
            exact hp1.bind (hq1.branchOpt_some (hds.bind (hcl.branchOpt_some (by
              simp only [↓reduceIte]; exact (hfd.bind (hinc.bind hidx)).liftLeft))))
          have hmsblen : (msbPrefix ℓ d ℓ).length = ℓ := by simp [msbPrefix_eq_ofFn]
          have htime :
              1 + 1 + (1 + 1 + (2 * 1 + 10 * ℓ + 25 + 1 + (4 * w + 4 * ℓ + 25 + 1 +
                (10 * ℓ ^ 2 + 20 * ℓ + 10 + 1 + (8 * (msbPrefix ℓ d ℓ).length + 20 + 1 +
                  (kBits.length + 1) * (4 * ℓ + 10)))))) ≤ T := by
            rw [hmsblen, hw_eq]; exact utb_time_le_high hlog_le hkBits_len
          have hhalt := toRATM_halt_of_computes unaryToBinarySub (listOracle y) (fixedBits w i)
            (T' := T) htime hcomp
          have hklen_eq : (toMsbBits (y.length - 2 ^ ℓ)).length = kBits.length := rfl
          by_cases hr_k : r < kBits.length
          · have hlt_out : i < 2 ^ ℓ + (toMsbBits (y.length - 2 ^ ℓ)).length := by omega
            have hget : kBits[r]? = some kBits[r] := List.getElem?_eq_getElem hr_k
            rw [hget] at hhalt
            simp [hy, hpref_eq, hhalt, hlt_out]
          · have hge_out : ¬ (i < 2 ^ ℓ + (toMsbBits (y.length - 2 ^ ℓ)).length) := by omega
            have hget : kBits[r]? = none := List.getElem?_eq_none (by omega)
            rw [hget] at hhalt
            simp [hy, hpref_eq, hhalt, hge_out]
        · -- Case `2 ^ (ℓ + 1) ≤ i`: output `.oob`
          simp only [hi1, hi2, ↓reduceIte] at hcl
          have hcomp : unaryToBinarySub.Computes (listOracle y) initT initH []
              (1 + 1 + (1 + 1 + (2 * 1 + 10 * ℓ + 25 + 1 + (4 * w + 4 * ℓ + 25 + 1 + 0))))
              .oob t1 initH [] := by
            dsimp only [unaryToBinarySub]
            exact hp1.bind (hq1.branchOpt_some (hds.bind
              (hcl.branchOpt_none (RATMSub.computes_pure LocalOut.oob _ _ _ _))))
          have htime : 1 + 1 + (1 + 1 + (2 * 1 + 10 * ℓ + 25 + 1 + (4 * w + 4 * ℓ + 25 + 1 + 0))) ≤
              T := by
            rw [hw_eq]; exact utb_time_le_oob hlog_le
          have hhalt := toRATM_halt_of_computes unaryToBinarySub (listOracle y) (fixedBits w i)
            (T' := T) htime hcomp
          have hklen_eq : (toMsbBits (y.length - 2 ^ ℓ)).length = kBits.length := rfl
          have hge_out : ¬ (i < 2 ^ ℓ + (toMsbBits (y.length - 2 ^ ℓ)).length) := by
            rw [pow_succ'] at hi2; omega
          simp [hy, hpref_eq, hhalt, hge_out]
  · -- Membership equivalence `y ∈ MCSPUnary ↔ outputWord ∈ MCSPBinary`
    intro y
    set w := indexWidth 2 y.length
    set T := 600 * (Nat.clog 2 (y.length + 2)) ^ 2 + 600
    by_cases hy : y.length < 2
    · have hout : unaryToBinarySub.toRATM.outputWord (listOracle y) [] w T 0 = [] := rfl
      simp only [hy, ↓reduceIte, hout]
      constructor
      · intro h; exact absurd h.1 (by omega)
      · intro h; exact absurd h nil_notMem_MCSPBinary
    · have hy2 : 2 ≤ y.length := by omega
      set ℓ := Nat.log 2 (y.length - 1)
      set k := y.length - 2 ^ ℓ
      set kBits := toMsbBits k
      have hpref_eq : prefixPow2 y.length = 2 ^ ℓ := rfl
      have hp_lt : 2 ^ ℓ < y.length := hpref_eq ▸ prefixPow2_lt hy2
      have h2p : y.length ≤ 2 * 2 ^ ℓ := hpref_eq ▸ le_two_mul_prefixPow2 hy2
      have hk_pos : 0 < k := by omega
      have hk_le : k ≤ 2 ^ ℓ := by omega
      have hkBits_pos : 1 ≤ kBits.length := length_toMsbBits_pos hk_pos
      have hkBits_len : kBits.length ≤ ℓ + 1 := length_toMsbBits_le hk_le
      have hkBits_le_pow : kBits.length ≤ 2 ^ ℓ := hkBits_len.trans (add_one_le_two_pow ℓ)
      have hT_len : (y.take (2 ^ ℓ)).length = 2 ^ ℓ := by
        rw [List.length_take]; exact Nat.min_eq_left hp_lt.le
      have hw_eq : w = 4 * Nat.clog 2 (y.length + 2) := by simp only [w, indexWidth_eq]
      -- Show the output word is exactly `y.take (2 ^ ℓ) ++ kBits`
      have hout_eq :
          unaryToBinarySub.toRATM.outputWord (listOracle y) [] w T (2 ^ ℓ + kBits.length) =
            y.take (2 ^ ℓ) ++ kBits := by
        have hlog_le : ℓ ≤ Nat.clog 2 (y.length + 2) := by
          have h1 : 2 ^ ℓ ≤ y.length - 1 := Nat.pow_log_le_self 2 (by omega)
          have h2 : y.length - 1 ≤ y.length + 2 := by omega
          have h3 : y.length + 2 ≤ 2 ^ Nat.clog 2 (y.length + 2) := Nat.le_pow_clog (by norm_num) _
          exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (h1.trans (h2.trans h3))
        have hclog_ge : 2 ≤ Nat.clog 2 (y.length + 2) := by
          have h2 : 2 ≤ Nat.clog 2 4 := by decide
          exact h2.trans (Nat.clog_mono_right 2 (by omega))
        have hw_ge : ℓ + 1 ≤ w := by omega
        apply List.ext_getElem
        · simp [hT_len]
        · intro idx hi1 hi2
          have hidx_lt : idx < 2 ^ ℓ + kBits.length := by simpa using hi1
          have hidx_w : idx < 2 ^ w :=
            lt_of_lt_of_le (by rw [pow_succ'] at *; omega : idx < 2 ^ (ℓ + 1))
              (Nat.pow_le_pow_right (by norm_num) hw_ge)
          simp only [RATM.outputWord_eq_ofFn, List.nil_append, List.getElem_ofFn]
          set initT := (unaryToBinarySub.toRATM.initCfg (fixedBits w idx)).tapes
          set initH := (unaryToBinarySub.toRATM.initCfg (fixedBits w idx)).heads
          have hinit_t : ∀ j : Fin 4, initT j =
              if j = 0 then tapeOfList (fixedBits w idx) else tapeOfList [] := by
            intro j; funext z; fin_cases j <;> simp [initT, tapeOfList_apply_eq]
          have hinit_h : initH = fun _ => 0 := rfl
          have hp1 := computes_addrOpSub (k := 4) (.push true) (listOracle y) initT initH []
          have hq1 := computes_queryAddrSub (k := 4) (listOracle y) initT initH [true]
          have hsome1 : listOracle y (addrVal [true]) = some y[1] := by
            rw [show addrVal [true] = 1 from rfl, listOracle_eq_getElem?,
              List.getElem?_eq_getElem (by omega)]
          rw [hsome1] at hq1
          have hds := computes_doublingSearchSub (1 : Fin 4) y hy2 initT initH [true]
            (by simpa using hinit_t 1) rfl
          set t1 := Function.update initT 1 (tapeOfList (List.replicate ℓ true))
          have hcl := computes_classifyIndexSub (listOracle y) t1 initH [] hidx_w hw_ge
            (by simp only [t1, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
              hinit_t 0, ↓reduceIte])
            (by simp [t1]) rfl rfl
          by_cases h1 : idx < 2 ^ ℓ
          · simp only [h1, ↓reduceIte] at hcl
            have hql := computes_queryLowPrefixSub (w := w) (listOracle y) t1 initH h1 (by omega)
              (by simp only [t1, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
                hinit_t 0, ↓reduceIte])
              (by simp [t1]) rfl rfl
            have hlt_y : idx < y.length := lt_trans h1 hp_lt
            rw [show listOracle y idx =
              some y[idx] by rw [listOracle_eq_getElem?, List.getElem?_eq_getElem hlt_y]] at hql
            have hcomp : unaryToBinarySub.Computes (listOracle y) initT initH []
                (1 + 1 + (1 + 1 + (2 * 1 + 10 * ℓ + 25 + 1 + (4 * w + 4 * ℓ + 25 + 1 +
                  (2 * ℓ + 5)))))
                (.bit y[idx]) t1 initH (fixedBits ℓ idx) := by
              dsimp only [unaryToBinarySub]
              exact hp1.bind (hq1.branchOpt_some (hds.bind (hcl.branchOpt_some (by
                simp only [Bool.false_eq_true, ↓reduceIte]; exact hql.liftRight))))
            have htime : 1 + 1 + (1 + 1 + (2 * 1 + 10 * ℓ + 25 + 1 + (4 * w + 4 * ℓ + 25 + 1 +
                (2 * ℓ + 5)))) ≤ T := by
              rw [hw_eq]; exact utb_time_le_low hlog_le
            have hhalt := toRATM_halt_of_computes unaryToBinarySub (listOracle y) (fixedBits w idx)
              (T' := T) htime hcomp
            rw [hhalt, List.getElem_append_left (by rw [hT_len]; exact h1), List.getElem_take]
          · have h2 : idx < 2 ^ (ℓ + 1) := by rw [pow_succ']; omega
            simp only [h1, h2, ↓reduceIte] at hcl
            have hfd := computes_findDiffBitsSub y hy2 t1 initH
              (by simp only [t1, Function.update_self]; rfl)
              (by simp only [t1, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
                hinit_t 2]; rfl) rfl rfl
            set d := y.length - 1 - 2 ^ ℓ
            set t2 := Function.update t1 2 (tapeOfList (msbPrefix ℓ d ℓ))
            obtain ⟨t2', h2', hinc⟩ := computes_incAndTrimSub (listOracle y) t2 initH []
              (msbPrefix ℓ d ℓ) (by simp [t2])
              (by simp only [t2, t1, Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2),
                Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1), hinit_t 3]; rfl) rfl rfl
            have hd_lt : d < 2 ^ ℓ := by omega
            have hmsb_d : msbNat (msbPrefix ℓ d ℓ) + 1 = k := by
              rw [msbNat_msbPrefix ℓ d hd_lt]; omega
            rw [hmsb_d] at hinc
            set t3 := Function.update (Function.update t2 2 t2') 3 (tapeOfList kBits)
            set h3 := Function.update initH 2 h2'
            set r := idx - 2 ^ ℓ
            have hr_lt : r < 2 ^ ℓ := by rw [pow_succ'] at h2; omega
            have hr_k : r < kBits.length := by omega
            have hi_eq : idx = 2 ^ ℓ + r := by omega
            have hfb_split : fixedBits w idx = fixedBits ℓ r ++ (fixedBits w idx).drop ℓ := by
              have htk : (fixedBits w idx).take ℓ = fixedBits ℓ r := by
                rw [hi_eq]
                apply List.ext_getElem
                · simp; omega
                · intro j hj1 hj2
                  simp only [List.getElem_take, fixedBits_eq_ofFn, List.getElem_ofFn]
                  exact Nat.testBit_two_pow_add_gt (by simpa using hj2) r
              rw [← htk, List.take_append_drop]
            obtain ⟨t0', h', hidx⟩ := computes_indexKSub (listOracle y) t3 h3 [] hr_lt (by omega)
              ((fixedBits w idx).drop ℓ) kBits
              (by rw [show t3 0 = initT 0 from by simp [t3, t2, t1], hinit_t 0]
                  simp only [↓reduceIte]; conv_lhs => rw [hfb_split])
              (by simp only [t3, t2, t1, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
                Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2), Function.update_self])
              (by simp [t3])
              (by simp only [h3, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2), hinit_h])
              (by simp only [h3, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2), hinit_h])
              (by simp only [h3, Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2), hinit_h])
            have hcomp : unaryToBinarySub.Computes (listOracle y) initT initH []
                (1 + 1 + (1 + 1 + (2 * 1 + 10 * ℓ + 25 + 1 + (4 * w + 4 * ℓ + 25 + 1 +
                  (10 * ℓ ^ 2 + 20 * ℓ + 10 + 1 + (8 * (msbPrefix ℓ d ℓ).length + 20 + 1 +
                    (kBits.length + 1) * (4 * ℓ + 10)))))))
                (match kBits[r]? with | some b => LocalOut.bit b | none => LocalOut.oob)
                (Function.update t3 0 t0') h' [] := by
              dsimp only [unaryToBinarySub]
              exact hp1.bind (hq1.branchOpt_some (hds.bind (hcl.branchOpt_some (by
                simp only [↓reduceIte]; exact (hfd.bind (hinc.bind hidx)).liftLeft))))
            have hmsblen : (msbPrefix ℓ d ℓ).length = ℓ := by simp [msbPrefix_eq_ofFn]
            have htime :
                1 + 1 + (1 + 1 + (2 * 1 + 10 * ℓ + 25 + 1 + (4 * w + 4 * ℓ + 25 + 1 +
                  (10 * ℓ ^ 2 + 20 * ℓ + 10 + 1 + (8 * (msbPrefix ℓ d ℓ).length + 20 + 1 +
                    (kBits.length + 1) * (4 * ℓ + 10)))))) ≤ T := by
              rw [hmsblen, hw_eq]; exact utb_time_le_high hlog_le hkBits_len
            have hhalt := toRATM_halt_of_computes unaryToBinarySub (listOracle y) (fixedBits w idx)
              (T' := T) htime hcomp
            rw [List.getElem?_eq_getElem hr_k] at hhalt
            rw [hhalt, List.getElem_append_right (by rw [hT_len]; omega)]
            simp [hT_len, r]
      simp only [hy, ↓reduceIte, hpref_eq]
      rw [hout_eq]
      have hp_out := prefixPow2_append_kBits hT_len hkBits_pos hkBits_le_pow
      have hlen_out : 2 ≤ (y.take (2 ^ ℓ) ++ kBits).length := by
        rw [List.length_append, hT_len]; have : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow; omega
      have htake_out : (y.take (2 ^ ℓ) ++ kBits).take (2 ^ ℓ) = y.take (2 ^ ℓ) := by
        rw [List.take_append_of_le_length hT_len.ge, List.take_of_length_le hT_len.le]
      have hdrop_out : (y.take (2 ^ ℓ) ++ kBits).drop (2 ^ ℓ) = kBits := by
        rw [List.drop_append_of_le_length hT_len.ge, List.drop_of_length_le hT_len.le,
          List.nil_append]
      change (2 ≤ y.length ∧
          stringCC (y.take (prefixPow2 y.length)) ≤ y.length - prefixPow2 y.length) ↔
        (2 ≤ (y.take (2 ^ ℓ) ++ kBits).length ∧
          ((y.take (2 ^ ℓ) ++ kBits).drop (prefixPow2 (y.take (2 ^ ℓ) ++ kBits).length)).head? =
            some true ∧
          stringCC ((y.take (2 ^ ℓ) ++ kBits).take (prefixPow2 (y.take (2 ^ ℓ) ++ kBits).length)) ≤
            msbNat ((y.take (2 ^ ℓ) ++ kBits).drop (prefixPow2 (y.take (2 ^ ℓ) ++ kBits).length)))
      simp only [hpref_eq, hp_out, htake_out, hdrop_out, hy2, hlen_out, true_and]
      have hk_hd : kBits.head? = some true := head?_toMsbBits_of_pos hk_pos
      have hk_val : msbNat kBits = y.length - 2 ^ ℓ := msbNat_toMsbBits k
      simp only [hk_hd, hk_val, true_and]

end Papers.toc_v013a004
