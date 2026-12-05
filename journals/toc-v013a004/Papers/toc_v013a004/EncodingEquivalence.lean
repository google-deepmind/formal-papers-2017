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

public import Papers.toc_v013a004.EncodingBinaryAux
public import Papers.toc_v013a004.EncodingUnaryToBinary
public import Papers.toc_v013a004.SubstringAndEncodings
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Encoding Equivalence Between Unary and Binary MCSP (Proposition 2.2 / A.1)

This module completes **Proposition 2.2** / **Proposition A.1** of Murray and Williams (2017) by
proving the converse `TIME(O((Nat.clog 2 (n + 2)) ^ 2))` reduction from `MCSPBinary` to
`MCSPUnary`, using the Lupanov upper bound (`exists_lupanov_le_two_pow`) to handle large thresholds
(`k ≥ 2 ^ ℓ`) on inputs of length at least `2 ^ (m₀ + 1)` and a constant-size finite lookup on
bounded-length inputs.

## Main results

* `Papers.«toc-v013a004».binary_to_unary_reduction`: `TIME(O(log^2 n))` reduction from `MCSPBinary`
  to `MCSPUnary`.
* `Papers.«toc-v013a004».proposition_2_2_encoding_equivalence`: Proposition 2.2 (`MCSPUnary` and
  `MCSPBinary` are interreducible in `TIME(O(log^2 n))`).
* `Papers.«toc-v013a004».proposition_A_1_encoding_equivalence`: Proposition A.1 (same statement in
  Appendix A).
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### LSB-to-MSB comparison of `r = i - 2 ^ ℓ` against `msbNat kBits` (`compareRevSub`) -/

private inductive CompareRevState : Type
  | scan (lt : Bool)
  | finish (out : LocalOut)
  deriving DecidableEq

private instance : Fintype CompareRevState :=
  Fintype.ofEquiv (Fin 5)
    { toFun := fun i =>
        match i.val with
        | 0 => .scan false | 1 => .scan true
        | 2 => .finish (.bit false) | 3 => .finish (.bit true) | _ => .finish .oob
      invFun := fun
        | .scan false => 0 | .scan true => 1
        | .finish (.bit false) => 2 | .finish (.bit true) => 3 | .finish .oob => 4
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by
        rintro (b | o)
        · cases b <;> rfl
        · cases o with
          | bit b => cases b <;> rfl
          | oob => rfl }

/-- Given `tapes 0 = tapeOfList (fixedBits w i)` (`2 ^ ℓ ≤ i < 2 ^ (ℓ + 1)`),
`tapes 1 = tapeOfList (List.replicate ℓ true)`, `tapes 3 = tapeOfList kBits`
(`1 ≤ kBits.length ≤ ℓ`), `heads 0 = 0`, `heads 1 = 0`, `heads 3 = kBits.length - 1`,
returns `.bit false` if `i - 2 ^ ℓ < msbNat kBits` and `.oob` otherwise, in `ℓ + 1` steps. -/
private def compareRevSub : RATMSub 4 CompareRevState LocalOut where
  start := .scan false
  done
    | .finish o => some o
    | _ => none
  wantsQuery _ := false
  trans st syms _ _ :=
    match st with
    | .scan lt =>
      match syms 1 with
      | some true =>
        let rb := (syms 0).getD false
        let kb := (syms 3).getD false
        let lt' := if rb = kb then lt else !rb
        (.scan lt', syms,
          fun t => if t = 0 ∨ t = 1 then .right else if t = 3 then .left else .stay, .hold)
      | _ => (.finish (if lt then .bit false else .oob), syms, fun _ => .stay, .hold)
    | .finish o => (.finish o, syms, fun _ => .stay, .hold)

private theorem computes_compareRevSub (inp : ℕ → Option Bool)
    (tapes : Fin 4 → ℤ → Option Bool) (heads : Fin 4 → ℤ) (addr : List Bool)
    {w ℓ i : ℕ} (hi_ge : 2 ^ ℓ ≤ i) (hi_lt : i < 2 ^ (ℓ + 1)) (hℓw : ℓ ≤ w)
    (kBits : List Bool) (_ : 1 ≤ kBits.length) (hk2 : kBits.length ≤ ℓ)
    (ht0 : tapes 0 = tapeOfList (fixedBits w i))
    (ht1 : tapes 1 = tapeOfList (List.replicate ℓ true))
    (ht3 : tapes 3 = tapeOfList kBits)
    (hh0 : heads 0 = 0) (hh1 : heads 1 = 0) (hh3 : heads 3 = (kBits.length : ℤ) - 1) :
    ∃ h', compareRevSub.Computes inp tapes heads addr (ℓ + 1)
      (if i - 2 ^ ℓ < msbNat kBits then .bit false else .oob) tapes h' addr := by
  set r := i - 2 ^ ℓ
  have hr_lt : r < 2 ^ ℓ := by rw [pow_succ'] at hi_lt; omega
  have hi_eq : i = 2 ^ ℓ + r := by omega
  let step (j : ℕ) (lt : Bool) : Bool :=
    let rb := r.testBit j
    let kb := if j < kBits.length then kBits[kBits.length - 1 - j]! else false
    if rb = kb then lt else !rb
  let acc (j : ℕ) : Bool := (List.range j).foldl (fun lt t => step t lt) false
  let H (j : ℕ) : Fin 4 → ℤ :=
    Function.update
      (Function.update (Function.update heads 0 (j : ℤ)) 1 (j : ℤ)) 3
      ((kBits.length : ℤ) - 1 - (j : ℤ))
  have hwalk : ∀ p ≤ ℓ,
      Reaches compareRevSub inp ⟨.scan (acc 0), tapes, H 0, addr⟩
        ⟨.scan (acc p), tapes, H p, addr⟩ p := by
    intro p hp
    induction p with
    | zero => exact Reaches.refl _ _ _
    | succ m ih =>
      have hmℓ : m < ℓ := by omega
      have hmw : m < w := lt_of_lt_of_le hmℓ hℓw
      have hprev := ih (by omega)
      have hr1 : tapes 1 (H m 1) = some true := by
        simp [H, ht1, tapeOfList_ofNat, hmℓ]
      have hr0 : tapes 0 (H m 0) = some (r.testBit m) := by
        simp only [H, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
          Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1), Function.update_self,
          ht0, tapeOfList_ofNat, fixedBits_eq_ofFn, List.getElem?_ofFn, hmw, ↓reduceDIte]
        rw [hi_eq, Nat.testBit_two_pow_add_gt hmℓ]
      have hr3 : (tapes 3 (H m 3)).getD false =
          if m < kBits.length then kBits[kBits.length - 1 - m]! else false := by
        simp only [H, Function.update_self, ht3]
        by_cases hmk : m < kBits.length
        · have hpos : ((kBits.length : ℤ) - 1 - (m : ℤ)) = ((kBits.length - 1 - m : ℕ) : ℤ) := by
            omega
          simp only [hpos, tapeOfList_ofNat, hmk, ↓reduceIte, List.getElem!_eq_getElem?_getD]; rfl
        · rw [tapeOfList_of_neg (by omega)]; simp [hmk]
      have hacc_succ : acc (m + 1) =
          (if r.testBit m = (tapes 3 (H m 3)).getD false then acc m else !(r.testBit m)) := by
        simp only [acc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          step, hr3]
      have hs := Reaches.step compareRevSub inp ⟨.scan (acc m), tapes, H m, addr⟩
      have hst : compareRevSub.step inp ⟨.scan (acc m), tapes, H m, addr⟩ =
          ⟨.scan (acc (m + 1)), tapes, H (m + 1), addr⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [compareRevSub, hr1, hr0, Option.getD_some, hacc_succ, applyAddrOp_hold,
          tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext t; fin_cases t
        · simp [H]
        · simp [H]
        · simp [H]
        · simp [H]; omega
      rw [hst] at hs
      exact (hprev.trans hs).mono (by omega)
  have hfin : compareRevSub.step inp ⟨.scan (acc ℓ), tapes, H ℓ, addr⟩ =
      ⟨.finish (if acc ℓ then .bit false else .oob), tapes, H ℓ, addr⟩ := by
    have hr1 : tapes 1 (H ℓ 1) = none := by
      simp only [H, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3), Function.update_self, ht1]
      exact tapeOfList_of_ge (by simp)
    rw [RATMSub.step_of_not_done _ _ rfl]
    simp only [compareRevSub, hr1, applyAddrOp_hold, tape_write_self]
    exact cfg_mk_eq rfl rfl (by funext t; simp) rfl
  have hH0 : H 0 = heads := by funext t; fin_cases t <;> simp [H, hh0, hh1, hh3]
  have hacc_eq : acc ℓ = decide (r < msbNat kBits) := lsbCompare_step r kBits hr_lt hk2
  have hw := hwalk ℓ le_rfl
  simp only [acc, List.range_zero, List.foldl_nil, hH0] at hw
  have hsEnd := Reaches.step compareRevSub inp ⟨.scan (acc ℓ), tapes, H ℓ, addr⟩
  rw [hfin] at hsEnd
  refine ⟨H ℓ, ?_⟩
  have htot := (hw.trans hsEnd).toComputes rfl
  simpa [hacc_eq, r] using htot

/-! ### Direction 2: `MCSPBinary → MCSPUnary` in `TIME(O(log^2 n))` -/

/-- Full 4-tape `RATM` subroutine reducing `MCSPBinary` to `MCSPUnary` in `O(log^2 n)` time,
parameterized by the Lupanov threshold `m₀ ≥ 2` (`B = 2 ^ (m₀ + 1)`, `wB = m₀ + 2`). -/
private noncomputable def binaryToUnarySub (m₀ : ℕ) :=
  let B := 2 ^ (m₀ + 1)
  let wB := m₀ + 2
  let hB : 0 < B := by positivity
  let hwB : 0 < wB := by positivity
  (readBoundedSub B wB hB hwB).bind fun v =>
    match v ⟨B - 1, Nat.sub_lt hB Nat.one_pos⟩ with
    | none =>
      let _ := Classical.propDecidable
      (if reconstructPrefix B v ∈ MCSPBinary then checkLtTwoSub.liftLeft
      else (RATMSub.pure LocalOut.oob).liftRight).liftLeft
    | some _ =>
      ((doublingSearchSub (1 : Fin 4)).bind fun _ =>
        readKSub.bind fun r =>
          match r with
          | .leadingFalse => (RATMSub.pure LocalOut.oob).liftLeft
          | .tooLong => checkLtTwoSub.liftLeft.liftRight
          | .short =>
            (classifyIndexSub.branchOpt
              (RATMSub.pure LocalOut.oob)
              (fun isHigh =>
                if isHigh then compareRevSub.liftLeft
                else queryLowPrefixSub.liftRight)).liftRight.liftRight).liftRight

private abbrev subStateBin {k : ℕ} {S R : Type} (_ : RATMSub k S R) : Type := S

private theorem btu_time_short {A c C : ℕ} (hC : A + 800 = C) (hsq : c ≤ c ^ 2) :
    A + 1 + (4 * c + 2) ≤ C * c ^ 2 + C := by
  have h1 : 4 * c ≤ 4 * c ^ 2 := Nat.mul_le_mul_left 4 hsq
  have h2 : 4 * c ^ 2 ≤ C * c ^ 2 := Nat.mul_le_mul_right (c ^ 2) (by omega)
  omega

private theorem btu_time_long {A ℓ c C : ℕ} (hC : A + 800 = C) (hℓc : ℓ ≤ c) (hsq : c ≤ c ^ 2)
    (hℓsq : ℓ ^ 2 ≤ c ^ 2) :
    A + 1 + (2 * 0 + 10 * ℓ + 25 + 1 +
      (10 * ℓ ^ 2 + 30 * ℓ + 25 + 1 + (4 * (4 * c) + 4 * ℓ + 25 + 1 + (2 * ℓ + 5)))) ≤
      C * c ^ 2 + C := by
  have h1 : 62 * c ≤ 62 * c ^ 2 := Nat.mul_le_mul_left 62 hsq
  have h2 : 72 * c ^ 2 ≤ C * c ^ 2 := Nat.mul_le_mul_right (c ^ 2) (by omega)
  omega

/-- **Proposition 2.2 / A.1 (converse direction)**: there is a `TIME(O((Nat.clog 2 (n + 2)) ^ 2))`
reduction from `MCSPBinary` to `MCSPUnary`. -/
theorem binary_to_unary_reduction :
    IsTimeReduction (fun n => (Nat.clog 2 (n + 2)) ^ 2) MCSPBinary MCSPUnary := by
  obtain ⟨m₀, hm₀2, hlup⟩ := exists_lupanov_le_two_pow
  let B := 2 ^ (m₀ + 1)
  let wB := m₀ + 2
  have hB : 0 < B := by positivity
  have hwB : 0 < wB := by positivity
  have hBw : B ≤ 2 ^ wB := Nat.pow_le_pow_right (by norm_num) (by omega)
  let C : ℕ := B * (2 * wB + 2) + 800
  classical
  have : Fintype ReadKRes :=
    Fintype.ofEquiv (Fin 3)
      { toFun := fun i =>
          match i.val with
          | 0 => .leadingFalse | 1 => .tooLong | _ => .short
        invFun := fun
          | .leadingFalse => 0 | .tooLong => 1 | .short => 2
        left_inv := by intro i; fin_cases i <;> rfl
        right_inv := by intro r; cases r <;> rfl }
  have : Fintype (Fin B → Option Bool) := inferInstance
  have : Fintype (subStateBin (readBoundedSub B wB hB hwB)) := inferInstance
  have : Fintype (subStateBin (doublingSearchSub (1 : Fin 4))) := inferInstance
  have : Fintype (subStateBin classifyIndexSub) := inferInstance
  have : Fintype (subStateBin readKSub) := inferInstance
  have : Fintype (subStateBin (classifyIndexSub.branchOpt (RATMSub.pure LocalOut.oob)
      (fun isHigh => if isHigh then compareRevSub.liftLeft else queryLowPrefixSub.liftRight))) :=
    inferInstance
  have : Fintype (subStateBin (binaryToUnarySub m₀)) := by
    dsimp only [binaryToUnarySub, subStateBin]
    infer_instance
  let outLen (y : List Bool) : ℕ :=
    if y.length < B then
      if y ∈ MCSPBinary then 2 else 0
    else
      let ℓ := Nat.log 2 (y.length - 1)
      let kBits := y.drop (2 ^ ℓ)
      if kBits.head? = some false then 0
      else if ℓ + 1 ≤ kBits.length then 2
      else 2 ^ ℓ + msbNat kBits
  refine ⟨⟨4, _, (binaryToUnarySub m₀).toRATM, 2, by norm_num, C, outLen, ?_, ?_, ?_⟩⟩
  · -- Polynomial output length bound `outLen y ≤ y.length ^ 2 + 2`
    intro y
    dsimp only [outLen]
    split_ifs with hlt hmem hlf hlong
    · omega
    · omega
    · omega
    · omega
    · have hy2 : 2 ≤ y.length := by
        have : 8 ≤ B := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (m₀ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      set ℓ := Nat.log 2 (y.length - 1)
      set kBits := y.drop (2 ^ ℓ)
      have hk_le : kBits.length ≤ ℓ := by omega
      have hmsb_lt : msbNat kBits < 2 ^ ℓ :=
        lt_of_lt_of_le (msbNat_lt_two_pow kBits) (Nat.pow_le_pow_right (by norm_num) hk_le)
      have hp_lt : 2 ^ ℓ < y.length := by
        have := prefixPow2_lt hy2; simp only [prefixPow2_eq] at this; exact this
      have hsq : 2 * y.length ≤ y.length ^ 2 + 2 := by nlinarith
      omega
  · -- Halting specification for all `(y, i)` with `i < 2 ^ indexWidth 2 y.length`
    intro y i hi
    set w := indexWidth 2 y.length
    set T := C * (Nat.clog 2 (y.length + 2)) ^ 2 + C
    have hw_ge2 : 2 ≤ w := by
      have h1 : 1 ≤ Nat.clog 2 (y.length + 2) := by
        have : 1 ≤ Nat.clog 2 2 := by decide
        exact this.trans (Nat.clog_mono_right 2 (by omega))
      change 2 ≤ 2 * 2 * Nat.clog 2 (y.length + 2); omega
    set initT := ((binaryToUnarySub m₀).toRATM.initCfg (fixedBits w i)).tapes
    set initH := ((binaryToUnarySub m₀).toRATM.initCfg (fixedBits w i)).heads
    have hinit_t : ∀ j : Fin 4, initT j =
        if j = 0 then tapeOfList (fixedBits w i) else tapeOfList [] := by
      intro j; funext z; fin_cases j <;> simp [initT, tapeOfList_apply_eq]
    have hinit_h : initH = fun _ => 0 := rfl
    have hrb := computes_readBoundedSub hB hwB hBw (listOracle y) initT initH
    by_cases hlt : y.length < B
    · have hv_last : listOracle y (2 ^ (m₀ + 1) - 1) = none := by
        rw [listOracle_eq_getElem?, List.getElem?_eq_none (by omega)]
      have hrec : reconstructPrefix (2 ^ (m₀ + 1))
          (fun j : Fin (2 ^ (m₀ + 1)) => listOracle y j.val) = y :=
        reconstructPrefix_listOracle hlt
      by_cases hmem : y ∈ MCSPBinary
      · obtain ⟨pos, _, hck⟩ := computes_checkLtTwoSub (listOracle y) initT initH []
          hi hw_ge2 (by simpa using hinit_t 0) rfl
        have hcomp : (binaryToUnarySub m₀).Computes (listOracle y) initT initH []
            (B * (2 * wB + 2) + 1 + (w + 2))
            (if i < 2 then LocalOut.bit false else LocalOut.oob)
            initT (Function.update initH 0 (pos : ℤ)) [] := by
          dsimp only [binaryToUnarySub]
          exact hrb.bind (by
            dsimp only; rw [hv_last]; dsimp only
            have hite : (let _ := Classical.propDecidable
                if reconstructPrefix (2 ^ (m₀ + 1)) (fun j => listOracle y j.val) ∈ MCSPBinary then
                  checkLtTwoSub.liftLeft
                else (RATMSub.pure LocalOut.oob).liftRight) = checkLtTwoSub.liftLeft := by
              simp [hrec, hmem]
            rw [hite]; exact hck.liftLeft.liftLeft)
        have htime : B * (2 * wB + 2) + 1 + (w + 2) ≤ T := by
          have hsq : Nat.clog 2 (y.length + 2) ≤ (Nat.clog 2 (y.length + 2)) ^ 2 :=
            Nat.le_self_pow (by norm_num) _
          have hw_eq : w = 4 * Nat.clog 2 (y.length + 2) := by simp only [w, indexWidth_eq]
          rw [hw_eq]
          exact btu_time_short rfl hsq
        have hhalt := toRATM_halt_of_computes (binaryToUnarySub m₀) (listOracle y) (fixedBits w i)
          (T' := T) htime hcomp
        simp only [outLen, hlt, hmem, ↓reduceIte, hhalt]
        split_ifs <;> simp
      · have hcomp : (binaryToUnarySub m₀).Computes (listOracle y) initT initH []
            (B * (2 * wB + 2) + 1 + 0) LocalOut.oob initT initH [] := by
          dsimp only [binaryToUnarySub]
          exact hrb.bind (by
            dsimp only; rw [hv_last]; dsimp only
            split_ifs with hc
            · rw [hrec] at hc; exact absurd hc hmem
            · exact (RATMSub.computes_pure LocalOut.oob (listOracle y) initT initH []).liftRight
                |>.liftLeft)
        have htime : B * (2 * wB + 2) + 1 + 0 ≤ T := by omega
        have hhalt := toRATM_halt_of_computes (binaryToUnarySub m₀) (listOracle y) (fixedBits w i)
          (T' := T) htime hcomp
        simp [outLen, hlt, hmem, hhalt]
    · have hge : B ≤ y.length := by omega
      have hB_ge8 : 8 ≤ B := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (m₀ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hy2 : 2 ≤ y.length := by omega
      have hv_last : listOracle y (2 ^ (m₀ + 1) - 1) = some y[B - 1] := by
        rw [listOracle_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      set ℓ := Nat.log 2 (y.length - 1)
      have hℓ_ge_m0 : m₀ ≤ ℓ := by
        have h1 : 2 ^ m₀ ≤ y.length - 1 := by
          have hB_eq : B = 2 * 2 ^ m₀ := by simp [B, pow_succ']
          have : 1 ≤ 2 ^ m₀ := Nat.one_le_two_pow
          omega
        exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 h1
      have hℓ2 : 2 ≤ ℓ := le_trans hm₀2 hℓ_ge_m0
      have hlog_le : ℓ ≤ Nat.clog 2 (y.length + 2) := by
        have h1 : 2 ^ ℓ ≤ y.length - 1 := Nat.pow_log_le_self 2 (by omega)
        have h2 : y.length + 2 ≤ 2 ^ Nat.clog 2 (y.length + 2) := Nat.le_pow_clog (by norm_num) _
        exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (by omega)
      have hw_ge : ℓ + 1 ≤ w := by
        change ℓ + 1 ≤ 2 * 2 * Nat.clog 2 (y.length + 2); omega
      have hds := computes_doublingSearchSub (1 : Fin 4) y hy2 initT initH []
        (by simpa using hinit_t 1) rfl
      set t1 := Function.update initT 1 (tapeOfList (List.replicate ℓ true))
      obtain ⟨t2', t3', h2', h3', hrk, hshort⟩ := computes_readKSub y hy2 rfl hℓ2 t1 initH
        (by simp only [t1, Function.update_self]; rfl)
        (by simp [t1, hinit_t 2]) (by simp [t1, hinit_t 3]) rfl rfl rfl
      set kBits := y.drop (2 ^ ℓ)
      set tK := Function.update (Function.update t1 2 t2') 3 t3'
      set hK := Function.update (Function.update initH 2 h2') 3 h3'
      have hsq : Nat.clog 2 (y.length + 2) ≤ (Nat.clog 2 (y.length + 2)) ^ 2 :=
        Nat.le_self_pow (by norm_num) _
      have hℓsq : ℓ ^ 2 ≤ (Nat.clog 2 (y.length + 2)) ^ 2 := Nat.pow_le_pow_left hlog_le 2
      have hw_eq : w = 4 * Nat.clog 2 (y.length + 2) := by simp only [w, indexWidth_eq]
      have hℓ_def : Nat.log 2 (y.length - 1) = ℓ := rfl
      have hk_def : y.drop (2 ^ ℓ) = kBits := rfl
      have hT_big :
          B * (2 * wB + 2) + 1 + (2 * 0 + 10 * ℓ + 25 + 1 +
            (10 * ℓ ^ 2 + 30 * ℓ + 25 + 1 + (4 * w + 4 * ℓ + 25 + 1 + (2 * ℓ + 5)))) ≤ T := by
        rw [hw_eq]; exact btu_time_long rfl hlog_le hsq hℓsq
      by_cases hlf : kBits.head? = some false
      · simp only [hℓ_def, hlf, ↓reduceIte] at hrk
        have hcomp : (binaryToUnarySub m₀).Computes (listOracle y) initT initH []
            (B * (2 * wB + 2) + 1 + (2 * 0 + 10 * ℓ + 25 + 1 + (10 * ℓ ^ 2 + 30 * ℓ + 25 + 1 + 0)))
            LocalOut.oob tK hK [] := by
          dsimp only [binaryToUnarySub]
          exact hrb.bind (by
            dsimp only; rw [hv_last]; dsimp only
            exact (hds.bind (hrk.bind
              (RATMSub.computes_pure LocalOut.oob _ _ _ _).liftLeft)).liftRight)
        have htime :
            B * (2 * wB + 2) + 1 + (2 * 0 + 10 * ℓ + 25 + 1 + (10 * ℓ ^ 2 + 30 * ℓ + 25 + 1 + 0)) ≤
              T := by omega
        have hhalt := toRATM_halt_of_computes (binaryToUnarySub m₀) (listOracle y) (fixedBits w i)
          (T' := T) htime hcomp
        have hout0 : outLen y = 0 := by simp only [outLen, hlt, ↓reduceIte, hℓ_def, hk_def, hlf]
        simp [hout0, hhalt]
      · by_cases hlong : ℓ + 1 ≤ kBits.length
        · simp only [hℓ_def, hlf, hlong, ↓reduceIte] at hrk
          obtain ⟨pos, _, hck⟩ := computes_checkLtTwoSub (listOracle y) tK hK []
            hi hw_ge2 (by simp [tK, t1, hinit_t 0]) (by simp [hK, hinit_h])
          have hcomp : (binaryToUnarySub m₀).Computes (listOracle y) initT initH []
              (B * (2 * wB + 2) + 1 + (2 * 0 + 10 * ℓ + 25 + 1 +
                (10 * ℓ ^ 2 + 30 * ℓ + 25 + 1 + (w + 2))))
              (if i < 2 then LocalOut.bit false else LocalOut.oob)
              tK (Function.update hK 0 (pos : ℤ)) [] := by
            dsimp only [binaryToUnarySub]
            exact hrb.bind (by
              dsimp only; rw [hv_last]; dsimp only
              exact (hds.bind (hrk.bind hck.liftLeft.liftRight)).liftRight)
          have htime :
              B * (2 * wB + 2) + 1 + (2 * 0 + 10 * ℓ + 25 + 1 +
                (10 * ℓ ^ 2 + 30 * ℓ + 25 + 1 + (w + 2))) ≤ T := by omega
          have hhalt := toRATM_halt_of_computes (binaryToUnarySub m₀) (listOracle y) (fixedBits w i)
            (T' := T) htime hcomp
          have hout2 : outLen y = 2 := by
            simp only [outLen, hlt, ↓reduceIte, hℓ_def, hk_def, hlf, hlong]
          simp only [hout2, hhalt]
          split_ifs <;> simp
        · simp only [hℓ_def, hlf, hlong, ↓reduceIte] at hrk hshort
          obtain ⟨ht3_eq, hh3_eq⟩ := hshort trivial
          have hk_pos : 1 ≤ kBits.length := by
            have hp_lt := prefixPow2_lt hy2
            simp only [prefixPow2_eq] at hp_lt
            rw [hℓ_def] at hp_lt
            simp only [kBits, List.length_drop]; omega
          have hk_le : kBits.length ≤ ℓ := by omega
          have hmsb_lt : msbNat kBits < 2 ^ ℓ :=
            lt_of_lt_of_le (msbNat_lt_two_pow kBits) (Nat.pow_le_pow_right (by norm_num) hk_le)
          have hcl := computes_classifyIndexSub (listOracle y) tK hK [] hi hw_ge
            (by simp [tK, t1, hinit_t 0]) (by simp [tK, t1])
            (by simp [hK, hinit_h]) (by simp [hK, hinit_h])
          have hout_s : outLen y = 2 ^ ℓ + msbNat kBits := by
            simp only [outLen, hlt, ↓reduceIte, hℓ_def, hk_def, hlf, hlong]
          by_cases hi1 : i < 2 ^ ℓ
          · simp only [hi1, ↓reduceIte] at hcl
            have hql := computes_queryLowPrefixSub (w := w) (listOracle y) tK hK hi1 (by omega)
              (by simp [tK, t1, hinit_t 0]) (by simp [tK, t1])
              (by simp [hK, hinit_h]) (by simp [hK, hinit_h])
            have hlt_y : i < y.length := lt_trans hi1 (prefixPow2_lt hy2)
            rw [show listOracle y i = some y[i] by
              rw [listOracle_eq_getElem?, List.getElem?_eq_getElem hlt_y]] at hql
            have hcomp : (binaryToUnarySub m₀).Computes (listOracle y) initT initH []
                (B * (2 * wB + 2) + 1 + (2 * 0 + 10 * ℓ + 25 + 1 +
                  (10 * ℓ ^ 2 + 30 * ℓ + 25 + 1 + (4 * w + 4 * ℓ + 25 + 1 + (2 * ℓ + 5)))))
                (LocalOut.bit y[i]) tK hK (fixedBits ℓ i) := by
              dsimp only [binaryToUnarySub]
              exact hrb.bind (by
                dsimp only; rw [hv_last]; dsimp only
                exact (hds.bind (hrk.bind
                  ((hcl.branchOpt_some
                    (by simpa using hql.liftRight)).liftRight.liftRight))).liftRight)
            have hhalt := toRATM_halt_of_computes (binaryToUnarySub m₀) (listOracle y)
              (fixedBits w i) (T' := T) hT_big hcomp
            have hi_out : i < 2 ^ ℓ + msbNat kBits := by omega
            simp [hout_s, hi_out, hhalt]
          · by_cases hi2 : i < 2 ^ (ℓ + 1)
            · simp only [hi1, hi2, ↓reduceIte] at hcl
              obtain ⟨hF', hcmp⟩ := computes_compareRevSub (w := w) (listOracle y) tK hK []
                (by omega) hi2 (by omega) kBits hk_pos hk_le
                (by simp [tK, t1, hinit_t 0]) (by simp [tK, t1]) (by simp [tK, ht3_eq])
                (by simp [hK, hinit_h]) (by simp [hK, hinit_h]) (by simp [hK, hh3_eq])
              have hcomp : (binaryToUnarySub m₀).Computes (listOracle y) initT initH []
                  (B * (2 * wB + 2) + 1 + (2 * 0 + 10 * ℓ + 25 + 1 +
                    (10 * ℓ ^ 2 + 30 * ℓ + 25 + 1 + (4 * w + 4 * ℓ + 25 + 1 + (ℓ + 1)))))
                  (if i - 2 ^ ℓ < msbNat kBits then LocalOut.bit false else LocalOut.oob)
                  tK hF' [] := by
                dsimp only [binaryToUnarySub]
                exact hrb.bind (by
                  dsimp only; rw [hv_last]; dsimp only
                  exact (hds.bind (hrk.bind
                    ((hcl.branchOpt_some
                      (by simpa using hcmp.liftLeft)).liftRight.liftRight))).liftRight)
              have htime :
                  B * (2 * wB + 2) + 1 + (2 * 0 + 10 * ℓ + 25 + 1 +
                    (10 * ℓ ^ 2 + 30 * ℓ + 25 + 1 + (4 * w + 4 * ℓ + 25 + 1 + (ℓ + 1)))) ≤ T := by
                omega
              have hhalt := toRATM_halt_of_computes (binaryToUnarySub m₀) (listOracle y)
                (fixedBits w i) (T' := T) htime hcomp
              have hiff_lt : i - 2 ^ ℓ < msbNat kBits ↔ i < 2 ^ ℓ + msbNat kBits := by omega
              simp only [hout_s, hhalt, hiff_lt]
              split_ifs <;> simp
            · simp only [hi1, hi2, ↓reduceIte] at hcl
              have hcomp : (binaryToUnarySub m₀).Computes (listOracle y) initT initH []
                  (B * (2 * wB + 2) + 1 + (2 * 0 + 10 * ℓ + 25 + 1 +
                    (10 * ℓ ^ 2 + 30 * ℓ + 25 + 1 + (4 * w + 4 * ℓ + 25 + 1 + 0))))
                  LocalOut.oob tK hK [] := by
                dsimp only [binaryToUnarySub]
                exact hrb.bind (by
                  dsimp only; rw [hv_last]; dsimp only
                  exact (hds.bind (hrk.bind
                    (hcl.branchOpt_none
                      (RATMSub.computes_pure LocalOut.oob _ _ _ _)).liftRight.liftRight)).liftRight)
              have htime :
                  B * (2 * wB + 2) + 1 + (2 * 0 + 10 * ℓ + 25 + 1 +
                    (10 * ℓ ^ 2 + 30 * ℓ + 25 + 1 + (4 * w + 4 * ℓ + 25 + 1 + 0))) ≤ T := by
                omega
              have hhalt := toRATM_halt_of_computes (binaryToUnarySub m₀) (listOracle y)
                (fixedBits w i) (T' := T) htime hcomp
              have hge_out : ¬ (i < 2 ^ ℓ + msbNat kBits) := by rw [pow_succ'] at hi2; omega
              simp [hout_s, hge_out, hhalt]
  · -- Membership equivalence `y ∈ MCSPBinary ↔ outputWord ∈ MCSPUnary`
    intro y
    set w := indexWidth 2 y.length
    set T := C * (Nat.clog 2 (y.length + 2)) ^ 2 + C
    have hw_ge2 : 2 ≤ w := by
      have h1 : 1 ≤ Nat.clog 2 (y.length + 2) := by
        have : 1 ≤ Nat.clog 2 2 := by decide
        exact this.trans (Nat.clog_mono_right 2 (by omega))
      change 2 ≤ 2 * 2 * Nat.clog 2 (y.length + 2); omega
    have hsq : Nat.clog 2 (y.length + 2) ≤ (Nat.clog 2 (y.length + 2)) ^ 2 :=
      Nat.le_self_pow (by norm_num) _
    have hw_eq : w = 4 * Nat.clog 2 (y.length + 2) := by simp only [w, indexWidth_eq]
    have hinit_t : ∀ i (j : Fin 4),
        ((binaryToUnarySub m₀).toRATM.initCfg (fixedBits w i)).tapes j =
        if j = 0 then tapeOfList (fixedBits w i) else tapeOfList [] := by
      intro i j; funext z; fin_cases j <;> simp [tapeOfList_apply_eq]
    have hinit_h : ∀ i, ((binaryToUnarySub m₀).toRATM.initCfg (fixedBits w i)).heads =
        fun _ => 0 := fun _ => rfl
    -- Helper: when every index `idx < 2` gives `.bit false`, `outputWord ... 2 = [false, false]`
    have hout_ff :
        (∀ idx < 2, (binaryToUnarySub m₀).toRATM.halt
          ((binaryToUnarySub m₀).toRATM.run (listOracle y) (fixedBits w idx) T).state =
            some (.bit false)) →
        (binaryToUnarySub m₀).toRATM.outputWord (listOracle y) [] w T 2 = [false, false] := by
      intro h
      apply List.ext_getElem
      · simp [RATM.outputWord_eq_ofFn]
      · intro idx hi1 hi2
        have hlt2 : idx < 2 := by simpa [RATM.outputWord_eq_ofFn] using hi1
        simp only [RATM.outputWord_eq_ofFn, List.nil_append, List.getElem_ofFn, h idx hlt2]
        match idx, hlt2 with
        | 0, _ => rfl
        | 1, _ => rfl
    by_cases hlt : y.length < B
    · have hv_last : listOracle y (2 ^ (m₀ + 1) - 1) = none := by
        rw [listOracle_eq_getElem?, List.getElem?_eq_none (by omega)]
      have hrec : reconstructPrefix (2 ^ (m₀ + 1))
          (fun j : Fin (2 ^ (m₀ + 1)) => listOracle y j.val) = y :=
        reconstructPrefix_listOracle hlt
      by_cases hmem : y ∈ MCSPBinary
      · have h2 : (binaryToUnarySub m₀).toRATM.outputWord (listOracle y) [] w T 2 =
            [false, false] := by
          apply hout_ff
          intro idx hidx
          have hidx_w : idx < 2 ^ w := lt_of_lt_of_le hidx
            (by calc 2 = 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega))
          set initT := ((binaryToUnarySub m₀).toRATM.initCfg (fixedBits w idx)).tapes
          set initH := ((binaryToUnarySub m₀).toRATM.initCfg (fixedBits w idx)).heads
          have hrb := computes_readBoundedSub hB hwB hBw (listOracle y) initT initH
          obtain ⟨pos, _, hck⟩ := computes_checkLtTwoSub (listOracle y) initT initH []
            hidx_w hw_ge2 (by simpa [initT] using hinit_t idx 0) rfl
          have hcomp : (binaryToUnarySub m₀).Computes (listOracle y) initT initH []
              (B * (2 * wB + 2) + 1 + (w + 2))
              (if idx < 2 then LocalOut.bit false else LocalOut.oob)
              initT (Function.update initH 0 (pos : ℤ)) [] := by
            dsimp only [binaryToUnarySub]
            exact hrb.bind (by
              dsimp only; rw [hv_last]; dsimp only
              have hite : (let _ := Classical.propDecidable
                  if reconstructPrefix (2 ^ (m₀ + 1)) (fun j => listOracle y j.val) ∈ MCSPBinary
                  then checkLtTwoSub.liftLeft
                  else (RATMSub.pure LocalOut.oob).liftRight) = checkLtTwoSub.liftLeft := by
                simp [hrec, hmem]
              rw [hite]; exact hck.liftLeft.liftLeft)
          have htime : B * (2 * wB + 2) + 1 + (w + 2) ≤ T := by
            rw [hw_eq]; exact btu_time_short rfl hsq
          have hhalt := toRATM_halt_of_computes (binaryToUnarySub m₀) (listOracle y)
            (fixedBits w idx) (T' := T) htime hcomp
          simpa [hidx] using hhalt
        have hout_len : outLen y = 2 := by simp only [outLen, hlt, hmem, ↓reduceIte]
        rw [hout_len, h2]
        exact ⟨fun _ => false_false_mem_MCSPUnary, fun _ => hmem⟩
      · have h0 : (binaryToUnarySub m₀).toRATM.outputWord (listOracle y) [] w T 0 = [] := rfl
        have hout_len : outLen y = 0 := by simp only [outLen, hlt, hmem, ↓reduceIte]
        rw [hout_len, h0]
        exact ⟨fun h => absurd h hmem, fun h => absurd h nil_notMem_MCSPUnary⟩
    · have hge : B ≤ y.length := by omega
      have hB_ge8 : 8 ≤ B := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (m₀ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hy2 : 2 ≤ y.length := by omega
      have hv_last : listOracle y (2 ^ (m₀ + 1) - 1) = some y[B - 1] := by
        rw [listOracle_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      set ℓ := Nat.log 2 (y.length - 1)
      have hℓ_ge_m0 : m₀ ≤ ℓ := by
        have h1 : 2 ^ m₀ ≤ y.length - 1 := by
          have hB_eq : B = 2 * 2 ^ m₀ := by simp [B, pow_succ']
          have : 1 ≤ 2 ^ m₀ := Nat.one_le_two_pow
          omega
        exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 h1
      have hℓ2 : 2 ≤ ℓ := le_trans hm₀2 hℓ_ge_m0
      have hlog_le : ℓ ≤ Nat.clog 2 (y.length + 2) := by
        have h1 : 2 ^ ℓ ≤ y.length - 1 := Nat.pow_log_le_self 2 (by omega)
        have h2 : y.length + 2 ≤ 2 ^ Nat.clog 2 (y.length + 2) := Nat.le_pow_clog (by norm_num) _
        exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (by omega)
      have hℓsq : ℓ ^ 2 ≤ (Nat.clog 2 (y.length + 2)) ^ 2 := Nat.pow_le_pow_left hlog_le 2
      have hw_ge : ℓ + 1 ≤ w := by
        change ℓ + 1 ≤ 2 * 2 * Nat.clog 2 (y.length + 2); omega
      have hT_big :
          B * (2 * wB + 2) + 1 + (2 * 0 + 10 * ℓ + 25 + 1 +
            (10 * ℓ ^ 2 + 30 * ℓ + 25 + 1 + (4 * w + 4 * ℓ + 25 + 1 + (2 * ℓ + 5)))) ≤ T := by
        rw [hw_eq]; exact btu_time_long rfl hlog_le hsq hℓsq
      set kBits := y.drop (2 ^ ℓ)
      have hℓ_def : Nat.log 2 (y.length - 1) = ℓ := rfl
      have hk_def : y.drop (2 ^ ℓ) = kBits := rfl
      have hpref_eq : prefixPow2 y.length = 2 ^ ℓ := rfl
      have hk_pos : 1 ≤ kBits.length := by
        have hp_lt := prefixPow2_lt hy2; rw [hpref_eq] at hp_lt
        simp only [kBits, List.length_drop]; omega
      by_cases hlf : kBits.head? = some false
      · have h0 : (binaryToUnarySub m₀).toRATM.outputWord (listOracle y) [] w T 0 = [] := rfl
        have hout_len : outLen y = 0 := by simp only [outLen, hlt, ↓reduceIte, hℓ_def, hk_def, hlf]
        rw [hout_len, h0]
        refine ⟨fun h => ?_, fun h => absurd h nil_notMem_MCSPUnary⟩
        have hh := h.2.1
        rw [hpref_eq] at hh
        change kBits.head? = some true at hh
        rw [hlf] at hh
        cases hh
      · have hhead_true : kBits.head? = some true := by
          cases hkb : kBits with
          | nil => rw [hkb] at hk_pos; simp at hk_pos
          | cons b tl =>
            cases b
            · exfalso; exact hlf (by simp [hkb])
            · simp
        by_cases hlong : ℓ + 1 ≤ kBits.length
        · have h2 : (binaryToUnarySub m₀).toRATM.outputWord (listOracle y) [] w T 2 =
              [false, false] := by
            apply hout_ff
            intro idx hidx
            have hidx_w : idx < 2 ^ w := lt_of_lt_of_le hidx
              (by calc 2 = 2 ^ 1 := by norm_num
                    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega))
            set initT := ((binaryToUnarySub m₀).toRATM.initCfg (fixedBits w idx)).tapes
            set initH := ((binaryToUnarySub m₀).toRATM.initCfg (fixedBits w idx)).heads
            have hrb := computes_readBoundedSub hB hwB hBw (listOracle y) initT initH
            have hds := computes_doublingSearchSub (1 : Fin 4) y hy2 initT initH []
              (by simpa [initT] using hinit_t idx 1) rfl
            set t1 := Function.update initT 1 (tapeOfList (List.replicate ℓ true))
            obtain ⟨t2', t3', h2', h3', hrk, _⟩ := computes_readKSub y hy2 rfl hℓ2 t1 initH
              (by simp only [t1, Function.update_self]; rfl)
              (by simp [t1, initT, hinit_t idx 2]) (by simp [t1, initT, hinit_t idx 3]) rfl rfl rfl
            simp only [hℓ_def, hk_def, hlf, hlong, ↓reduceIte] at hrk
            set tK := Function.update (Function.update t1 2 t2') 3 t3'
            set hK := Function.update (Function.update initH 2 h2') 3 h3'
            obtain ⟨pos, _, hck⟩ := computes_checkLtTwoSub (listOracle y) tK hK []
              hidx_w hw_ge2 (by simp [tK, t1, initT, hinit_t idx 0]) (by simp [hK, initH,
                hinit_h idx])
            have hcomp : (binaryToUnarySub m₀).Computes (listOracle y) initT initH []
                (B * (2 * wB + 2) + 1 + (2 * 0 + 10 * ℓ + 25 + 1 +
                  (10 * ℓ ^ 2 + 30 * ℓ + 25 + 1 + (w + 2))))
                (if idx < 2 then LocalOut.bit false else LocalOut.oob)
                tK (Function.update hK 0 (pos : ℤ)) [] := by
              dsimp only [binaryToUnarySub]
              exact hrb.bind (by
                dsimp only; rw [hv_last]; dsimp only
                exact (hds.bind (hrk.bind hck.liftLeft.liftRight)).liftRight)
            have htime :
                B * (2 * wB + 2) + 1 + (2 * 0 + 10 * ℓ + 25 + 1 +
                  (10 * ℓ ^ 2 + 30 * ℓ + 25 + 1 + (w + 2))) ≤ T := by omega
            have hhalt := toRATM_halt_of_computes (binaryToUnarySub m₀) (listOracle y)
              (fixedBits w idx) (T' := T) htime hcomp
            simpa [hidx] using hhalt
          have hout_len : outLen y = 2 := by
            simp only [outLen, hlt, ↓reduceIte, hℓ_def, hk_def, hlf, hlong]
          rw [hout_len, h2]
          refine ⟨fun _ => false_false_mem_MCSPUnary, fun _ => ?_⟩
          -- Lupanov bound guarantees `y ∈ MCSPBinary` since `ℓ ≥ m₀` and `msbNat kBits ≥ 2 ^ ℓ`
          refine ⟨hy2, ?_, ?_⟩
          · rw [hpref_eq]; exact hhead_true
          · rw [hpref_eq]
            have hT_len : (y.take (2 ^ ℓ)).length = 2 ^ ℓ :=
              List.length_take_of_le (prefixPow2_lt hy2).le
            have hclog : Nat.clog 2 (y.take (2 ^ ℓ)).length = ℓ := by
              rw [hT_len, Nat.clog_pow _ _ (by norm_num)]
            have hcc_le : stringCC (y.take (2 ^ ℓ)) ≤ 2 ^ ℓ := by
              simp only [stringCC_eq_complexity]
              exact (hlup _ (by rw [hclog]; exact hℓ_ge_m0) (padFunction (y.take (2 ^ ℓ)))).trans_eq
                (by rw [hclog])
            have hmsb_ge : 2 ^ ℓ ≤ msbNat kBits :=
              (Nat.pow_le_pow_right (by norm_num) (by omega)).trans
                (two_pow_le_msbNat_of_head?_true hhead_true)
            exact hcc_le.trans hmsb_ge
        · -- Short threshold case: `1 ≤ kBits.length ≤ ℓ`
          have hk_le : kBits.length ≤ ℓ := by omega
          have hmsb_pos : 1 ≤ msbNat kBits :=
            (Nat.one_le_two_pow).trans (two_pow_le_msbNat_of_head?_true hhead_true)
          have hmsb_lt : msbNat kBits < 2 ^ ℓ :=
            lt_of_lt_of_le (msbNat_lt_two_pow kBits) (Nat.pow_le_pow_right (by norm_num) hk_le)
          have hT_len : (y.take (2 ^ ℓ)).length = 2 ^ ℓ :=
            List.length_take_of_le (prefixPow2_lt hy2).le
          have hout_eq :
              (binaryToUnarySub m₀).toRATM.outputWord (listOracle y) [] w T
                (2 ^ ℓ + msbNat kBits) =
                y.take (2 ^ ℓ) ++ List.replicate (msbNat kBits) false := by
            apply List.ext_getElem
            · simp [RATM.outputWord_eq_ofFn, hT_len]
            · intro idx hi1 hi2
              have hidx_lt : idx < 2 ^ ℓ + msbNat kBits := by
                simpa [RATM.outputWord_eq_ofFn] using hi1
              have hidx_w : idx < 2 ^ w :=
                lt_of_lt_of_le (by rw [pow_succ'] at *; omega : idx < 2 ^ (ℓ + 1))
                  (Nat.pow_le_pow_right (by norm_num) hw_ge)
              simp only [RATM.outputWord_eq_ofFn, List.nil_append, List.getElem_ofFn]
              set initT := ((binaryToUnarySub m₀).toRATM.initCfg (fixedBits w idx)).tapes
              set initH := ((binaryToUnarySub m₀).toRATM.initCfg (fixedBits w idx)).heads
              have hrb := computes_readBoundedSub hB hwB hBw (listOracle y) initT initH
              have hds := computes_doublingSearchSub (1 : Fin 4) y hy2 initT initH []
                (by simpa [initT] using hinit_t idx 1) rfl
              set t1 := Function.update initT 1 (tapeOfList (List.replicate ℓ true))
              obtain ⟨t2', t3', h2', h3', hrk, hshort⟩ := computes_readKSub y hy2 rfl hℓ2 t1 initH
                (by simp only [t1, Function.update_self]; rfl)
                (by simp [t1, initT, hinit_t idx 2]) (by simp [t1, initT, hinit_t idx 3])
                rfl rfl rfl
              simp only [hℓ_def, hk_def, hlf, hlong, ↓reduceIte] at hrk hshort
              obtain ⟨ht3_eq, hh3_eq⟩ := hshort trivial
              set tK := Function.update (Function.update t1 2 t2') 3 t3'
              set hK := Function.update (Function.update initH 2 h2') 3 h3'
              have hcl := computes_classifyIndexSub (listOracle y) tK hK [] hidx_w hw_ge
                (by simp [tK, t1, initT, hinit_t idx 0]) (by simp [tK, t1])
                (by simp [hK, initH, hinit_h idx]) (by simp [hK, initH, hinit_h idx])
              by_cases h1 : idx < 2 ^ ℓ
              · simp only [h1, ↓reduceIte] at hcl
                have hql := computes_queryLowPrefixSub (w := w) (listOracle y) tK hK h1 (by omega)
                  (by simp [tK, t1, initT, hinit_t idx 0]) (by simp [tK, t1])
                  (by simp [hK, initH, hinit_h idx]) (by simp [hK, initH, hinit_h idx])
                have hlt_y : idx < y.length := lt_trans h1 (prefixPow2_lt hy2)
                rw [show listOracle y idx = some y[idx] by
                  rw [listOracle_eq_getElem?, List.getElem?_eq_getElem hlt_y]] at hql
                have hcomp : (binaryToUnarySub m₀).Computes (listOracle y) initT initH []
                    (B * (2 * wB + 2) + 1 + (2 * 0 + 10 * ℓ + 25 + 1 +
                      (10 * ℓ ^ 2 + 30 * ℓ + 25 + 1 + (4 * w + 4 * ℓ + 25 + 1 + (2 * ℓ + 5)))))
                    (LocalOut.bit y[idx]) tK hK (fixedBits ℓ idx) := by
                  dsimp only [binaryToUnarySub]
                  exact hrb.bind (by
                    dsimp only; rw [hv_last]; dsimp only
                    exact (hds.bind (hrk.bind
                      ((hcl.branchOpt_some
                        (by simpa using hql.liftRight)).liftRight.liftRight))).liftRight)
                have hhalt := toRATM_halt_of_computes (binaryToUnarySub m₀) (listOracle y)
                  (fixedBits w idx) (T' := T) hT_big hcomp
                rw [hhalt, List.getElem_append_left (by rw [hT_len]; exact h1), List.getElem_take]
              · have h2 : idx < 2 ^ (ℓ + 1) := by rw [pow_succ']; omega
                simp only [h1, h2, ↓reduceIte] at hcl
                obtain ⟨hF', hcmp⟩ := computes_compareRevSub (w := w) (listOracle y) tK hK []
                  (by omega) h2 (by omega) kBits hk_pos hk_le
                  (by simp [tK, t1, initT, hinit_t idx 0]) (by simp [tK, t1]) (by simp [tK, ht3_eq])
                  (by simp [hK, initH, hinit_h idx]) (by simp [hK, initH, hinit_h idx])
                  (by simp [hK, hh3_eq])
                have hcomp : (binaryToUnarySub m₀).Computes (listOracle y) initT initH []
                    (B * (2 * wB + 2) + 1 + (2 * 0 + 10 * ℓ + 25 + 1 +
                      (10 * ℓ ^ 2 + 30 * ℓ + 25 + 1 + (4 * w + 4 * ℓ + 25 + 1 + (ℓ + 1)))))
                    (if idx - 2 ^ ℓ < msbNat kBits then LocalOut.bit false else LocalOut.oob)
                    tK hF' [] := by
                  dsimp only [binaryToUnarySub]
                  exact hrb.bind (by
                    dsimp only; rw [hv_last]; dsimp only
                    exact (hds.bind (hrk.bind
                      ((hcl.branchOpt_some
                        (by simpa using hcmp.liftLeft)).liftRight.liftRight))).liftRight)
                have htime :
                    B * (2 * wB + 2) + 1 + (2 * 0 + 10 * ℓ + 25 + 1 +
                      (10 * ℓ ^ 2 + 30 * ℓ + 25 + 1 + (4 * w + 4 * ℓ + 25 + 1 + (ℓ + 1)))) ≤ T := by
                  omega
                have hhalt := toRATM_halt_of_computes (binaryToUnarySub m₀) (listOracle y)
                  (fixedBits w idx) (T' := T) htime hcomp
                have hsub_lt : idx - 2 ^ ℓ < msbNat kBits := by omega
                simp only [hsub_lt, ↓reduceIte] at hhalt
                rw [hhalt, List.getElem_append_right (by rw [hT_len]; omega),
                  List.getElem_replicate]
          have hout_len : outLen y = 2 ^ ℓ + msbNat kBits := by
            simp only [outLen, hlt, ↓reduceIte, hℓ_def, hk_def, hlf, hlong]
          rw [hout_len, hout_eq]
          have hp_out := prefixPow2_append_kBits (kBits :=
            List.replicate (msbNat kBits) false) hT_len
            (by rw [List.length_replicate]; exact hmsb_pos)
            (by rw [List.length_replicate]; exact hmsb_lt.le)
          have hlen_out : 2 ≤ (y.take (2 ^ ℓ) ++ List.replicate (msbNat kBits) false).length := by
            rw [List.length_append, hT_len, List.length_replicate]
            have : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow; omega
          have htake_out :
              (y.take (2 ^ ℓ) ++ List.replicate (msbNat kBits) false).take (2 ^ ℓ) =
                y.take (2 ^ ℓ) := by
            rw [List.take_append_of_le_length hT_len.ge, List.take_of_length_le hT_len.le]
          have hsub_out :
              (y.take (2 ^ ℓ) ++ List.replicate (msbNat kBits) false).length - 2 ^ ℓ =
                msbNat kBits := by
            rw [List.length_append, hT_len, List.length_replicate, Nat.add_sub_cancel_left]
          change (2 ≤ y.length ∧
              (y.drop (prefixPow2 y.length)).head? = some true ∧
              stringCC (y.take (prefixPow2 y.length)) ≤ msbNat (y.drop (prefixPow2 y.length))) ↔
            (2 ≤ (y.take (2 ^ ℓ) ++ List.replicate (msbNat kBits) false).length ∧
              stringCC ((y.take (2 ^ ℓ) ++ List.replicate (msbNat kBits) false).take
                (prefixPow2 (y.take (2 ^ ℓ) ++ List.replicate (msbNat kBits) false).length)) ≤
                (y.take (2 ^ ℓ) ++ List.replicate (msbNat kBits) false).length -
                  prefixPow2 (y.take (2 ^ ℓ) ++ List.replicate (msbNat kBits) false).length)
          simp only [hpref_eq, hp_out, htake_out, hsub_out, hy2, hlen_out, hhead_true, true_and,
            hk_def]

/-! ### Proposition 2.2 and Proposition A.1 -/

/-- **Proposition 2.2** (Murray and Williams, Section 2): `MCSPUnary` and `MCSPBinary` are
interreducible under `TIME(O((Nat.clog 2 (n + 2)) ^ 2))` random-access Turing machine reductions. -/
theorem proposition_2_2_encoding_equivalence :
    IsTimeReduction (fun n => (Nat.clog 2 (n + 2)) ^ 2) MCSPUnary MCSPBinary ∧
    IsTimeReduction (fun n => (Nat.clog 2 (n + 2)) ^ 2) MCSPBinary MCSPUnary :=
  ⟨unary_to_binary_reduction, binary_to_unary_reduction⟩

/-- **Proposition A.1** (Murray and Williams, Appendix A): `MCSPUnary` and `MCSPBinary` are
interreducible in `TIME(O(log^2 n))`. -/
theorem proposition_A_1_encoding_equivalence :
    IsTimeReduction (fun n => (Nat.clog 2 (n + 2)) ^ 2) MCSPUnary MCSPBinary ∧
    IsTimeReduction (fun n => (Nat.clog 2 (n + 2)) ^ 2) MCSPBinary MCSPUnary :=
  proposition_2_2_encoding_equivalence

end Papers.toc_v013a004
