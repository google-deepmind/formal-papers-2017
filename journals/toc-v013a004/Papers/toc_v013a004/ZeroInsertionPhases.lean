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


public import Papers.toc_v013a004.ZeroInsertionAux
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-Insertion Machine Phases 0–3 (Proposition 3.1 Helper)

Internal phase reachability lemmas (`reaches_phase0`, `reaches_cmpLoHi`, `reaches_addMid_push`,
`reaches_incAddr`) for the 8-tape binary-search `RATM` `zeroInsertSub` of Proposition 3.1.
-/

public section

namespace Papers.toc_v013a004

private theorem tapeOfList_append_singleton (l : List Bool) (b : Bool) :
    (fun z => if z = (l.length : ℤ) then some b else tapeOfList l z) =
      tapeOfList (l ++ [b]) := by
  have h1 := overwriteTape_update [] l b
  rw [overwriteTape_eq_tapeOfList (by simp), overwriteTape_eq_tapeOfList (by simp)] at h1
  exact h1

/-- Phase 0: parsing `zeroInsertAux w b p j` initializes all work tapes in `6 * w + 2 * b + 8`
steps. -/
theorem reaches_phase0 (inp : ℕ → Option Bool) {w b p j : ℕ} (hw : 1 ≤ w) (hb : 1 ≤ b) :
    Reaches zeroInsertSub inp
      ⟨.parseW,
        fun t => if t = 0 then tapeOfList (zeroInsertAux w b p j) else tapeOfList [],
        fun _ => 0, []⟩
      ⟨.cmpLoHi false, ziTapes w b p j 0 p [], ziHeads ((3 * w + b + 2 : ℕ) : ℤ), []⟩
      (6 * w + 2 * b + 8) := by
  set aux := zeroInsertAux w b p j
  set t0 : Fin 8 → ℤ → Option Bool :=
    fun t => if t = 0 then tapeOfList aux else tapeOfList []
  have haux_w : ∀ r < w, aux[r]? = some true := fun r hr => by
    simp only [aux, zeroInsertAux_eq, List.append_assoc, List.cons_append, List.nil_append]
    rw [List.getElem?_append_left (by simp [hr])]
    simp [hr]
  have haux_sep1 : aux[w]? = some false := by
    simp only [aux, zeroInsertAux_eq, List.append_assoc, List.cons_append, List.nil_append]
    rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]; rfl
  have haux_b : ∀ r < b, aux[w + 1 + r]? = some true := fun r hr => by
    simp only [aux, zeroInsertAux_eq, List.append_assoc, List.cons_append, List.nil_append]
    rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
      show w + 1 + r - w = r + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_left (by simp [hr])]
    simp [hr]
  have haux_sep2 : aux[w + 1 + b]? = some false := by
    simp only [aux, zeroInsertAux_eq, List.append_assoc, List.cons_append, List.nil_append]
    rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
      show w + 1 + b - w = b + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]; rfl
  have haux_p : ∀ r < w, aux[w + b + 2 + r]? = some (p.testBit r) := fun r hr => by
    simp only [aux, zeroInsertAux_eq, List.append_assoc, List.cons_append, List.nil_append]
    rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
      show w + b + 2 + r - w = (b + 1 + r) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by simp; omega), List.length_replicate,
      show b + 1 + r - b = r + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_left (by simp [hr]), getElem?_fixedBits]; simp [hr]
  have haux_j : ∀ r < w, aux[2 * w + b + 2 + r]? = some (j.testBit r) := fun r hr => by
    simp only [aux, zeroInsertAux_eq, List.append_assoc, List.cons_append, List.nil_append]
    rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
      show 2 * w + b + 2 + r - w = (w + b + 1 + r) + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_append_right (by simp; omega), List.length_replicate,
      show w + b + 1 + r - b = (w + r) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by simp), length_fixedBits,
      show w + r - w = r by omega, getElem?_fixedBits]; simp [hr]
  -- Step 1: `parseW` (`w + 1` steps)
  let tW (r : ℕ) : Fin 8 → ℤ → Option Bool :=
    Function.update (Function.update t0 1 (tapeOfList (List.replicate r true))) 4
      (tapeOfList (List.replicate r false))
  let hW (r : ℕ) : Fin 8 → ℤ :=
    fun t => if t = 0 ∨ t = 1 ∨ t = 4 then (r : ℤ) else 0
  have h1 : ∀ r ≤ w, Reaches zeroInsertSub inp ⟨.parseW, t0, fun _ => 0, []⟩
      ⟨.parseW, tW r, hW r, []⟩ r := by
    intro r hr; induction r with
    | zero =>
      have ht : tW 0 = t0 := by funext t z; fin_cases t <;> simp [tW, t0]
      have hh : hW 0 = fun _ => 0 := by funext t; simp [hW]
      rw [ht, hh]; exact Reaches.refl _ _ _
    | succ m ih =>
      have hm : m < w := by omega
      have hr0 : tW m 0 (hW m 0) = some true := by
        simp [tW, hW, t0, tapeOfList_ofNat, haux_w m hm]
      have hupd1 : (fun z => if z =
        (m : ℤ) then some true else tapeOfList (List.replicate m true) z)
          = tapeOfList (List.replicate (m + 1) true) := by
        simpa [List.length_replicate, List.replicate_succ'] using
          tapeOfList_append_singleton (List.replicate m true) true
      have hupd4 : (fun z => if z = (m : ℤ) then some false
            else tapeOfList (List.replicate m false) z)
          = tapeOfList (List.replicate (m + 1) false) := by
        simpa [List.length_replicate, List.replicate_succ'] using
          tapeOfList_append_singleton (List.replicate m false) false
      have hst : zeroInsertSub.step inp ⟨.parseW, tW m, hW m, []⟩ =
          ⟨.parseW, tW (m + 1), hW (m + 1), []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr0, applyAddrOp_hold,
          zi_tapes_upd2 (by decide : (1 : Fin 8) ≠ 4)]
        refine cfg_mk_eq rfl ?_ ?_ rfl
        · funext t z; fin_cases t <;> simp [tW, hW, hupd1, hupd4]
        · funext t; fin_cases t <;> simp [hW]
      have hs := Reaches.step zeroInsertSub inp ⟨.parseW, tW m, hW m, []⟩
      rw [hst] at hs
      exact (ih (by omega)).trans hs
  have h1_end : Reaches zeroInsertSub inp ⟨.parseW, tW w, hW w, []⟩
      ⟨.parseB, tW w, Function.update (hW w) 0 ((w + 1 : ℕ) : ℤ), []⟩ 1 := by
    have hr0 : tW w 0 (hW w 0) = some false := by simp [tW, hW, t0, tapeOfList_ofNat, haux_sep1]
    have hst : zeroInsertSub.step inp ⟨.parseW, tW w, hW w, []⟩ =
        ⟨.parseB, tW w, Function.update (hW w) 0 ((w + 1 : ℕ) : ℤ), []⟩ := by
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr0, applyAddrOp_hold,
        tape_write_self]
      refine cfg_mk_eq rfl rfl ?_ rfl
      funext t; fin_cases t <;> simp [hW]
    have hs := Reaches.step zeroInsertSub inp ⟨.parseW, tW w, hW w, []⟩
    rwa [hst] at hs
  -- Step 2: `parseB` (`b + 1` steps)
  let tB (r : ℕ) : Fin 8 → ℤ → Option Bool :=
    Function.update (tW w) 7 (tapeOfList (List.replicate r true))
  let hB (r : ℕ) : Fin 8 → ℤ :=
    Function.update (Function.update (hW w) 0 ((w + 1 + r : ℕ) : ℤ)) 7 (r : ℤ)
  have h2 : ∀ r ≤ b, Reaches zeroInsertSub inp
      ⟨.parseB, tW w, Function.update (hW w) 0 ((w + 1 : ℕ) : ℤ), []⟩
      ⟨.parseB, tB r, hB r, []⟩ r := by
    intro r hr; induction r with
    | zero =>
      have ht : tB 0 = tW w := by funext t z; fin_cases t <;> simp [tB, tW, t0]
      have hh : hB 0 = Function.update (hW w) 0 ((w + 1 : ℕ) : ℤ) := by
        funext t; fin_cases t <;> simp [hB, hW]
      rw [ht, hh]; exact Reaches.refl _ _ _
    | succ m ih =>
      have hm : m < b := by omega
      have hr0 : tB m 0 (hB m 0) = some true := by
        have ht0eq : tB m 0 = tapeOfList aux := by simp [tB, tW, t0]
        have hh0eq : hB m 0 = ((w + 1 + m : ℕ) : ℤ) := by simp [hB]
        rw [ht0eq, hh0eq, tapeOfList_ofNat]; exact haux_b m hm
      have hupd7 : (fun z => if z =
        (m : ℤ) then some true else tapeOfList (List.replicate m true) z)
          = tapeOfList (List.replicate (m + 1) true) := by
        simpa [List.length_replicate, List.replicate_succ'] using
          tapeOfList_append_singleton (List.replicate m true) true
      have hst : zeroInsertSub.step inp ⟨.parseB, tB m, hB m, []⟩ =
          ⟨.parseB, tB (m + 1), hB (m + 1), []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr0, applyAddrOp_hold,
          zi_tapes_upd1]
        refine cfg_mk_eq rfl ?_ ?_ rfl
        · funext t z; fin_cases t <;> simp [tB, hB, hupd7]
        · funext t; fin_cases t <;> simp [hB]; omega
      have hs := Reaches.step zeroInsertSub inp ⟨.parseB, tB m, hB m, []⟩
      rw [hst] at hs
      exact (ih (by omega)).trans hs
  set tBEnd := tB b
  let hRew1 (r : ℕ) : Fin 8 → ℤ :=
    fun t => if t = 0 then ((w + b + 2 : ℕ) : ℤ)
      else if t = 1 ∨ t = 4 then (r : ℤ) - 1
      else if t = 7 then (b : ℤ) else 0
  have h2_end : Reaches zeroInsertSub inp ⟨.parseB, tBEnd, hB b, []⟩
      ⟨.rewW1, tBEnd, hRew1 w, []⟩ 1 := by
    have hr0 : tBEnd 0 (hB b 0) = some false := by
      have ht0eq : tBEnd 0 = tapeOfList aux := by simp [tBEnd, tB, tW, t0]
      have hh0eq : hB b 0 = ((w + 1 + b : ℕ) : ℤ) := by simp [hB]
      rw [ht0eq, hh0eq, tapeOfList_ofNat]; exact haux_sep2
    have hst : zeroInsertSub.step inp ⟨.parseB, tBEnd, hB b, []⟩ =
        ⟨.rewW1, tBEnd, hRew1 w, []⟩ := by
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr0, applyAddrOp_hold,
        tape_write_self]
      refine cfg_mk_eq rfl rfl ?_ rfl
      funext t; fin_cases t <;> simp [hB, hW, hRew1]; omega
    have hs := Reaches.step zeroInsertSub inp ⟨.parseB, tBEnd, hB b, []⟩
    rwa [hst] at hs
  -- Step 3: `rewW1` (`w + 1` steps) and `rewB1` (`b + 1` steps)
  let hRewB (r : ℕ) : Fin 8 → ℤ :=
    fun t => if t = 0 then ((w + b + 2 : ℕ) : ℤ) else if t = 7 then (r : ℤ) - 1 else 0
  have h3 : ∀ r ≤ w, Reaches zeroInsertSub inp ⟨.rewW1, tBEnd, hRew1 r, []⟩
      ⟨.rewB1, tBEnd, hRewB b, []⟩ (r + 1) := by
    intro r hr; induction r with
    | zero =>
      have hr1 : tBEnd 1 (hRew1 0 1) = none := by
        have ht1 : tBEnd 1 = tapeOfList (List.replicate w true) := by simp [tBEnd, tB, tW]
        have hh1 : hRew1 0 1 = -1 := by simp [hRew1]
        rw [ht1, hh1]; exact tapeOfList_of_neg (by omega)
      have hst : zeroInsertSub.step inp ⟨.rewW1, tBEnd, hRew1 0, []⟩ =
          ⟨.rewB1, tBEnd, hRewB b, []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr1, applyAddrOp_hold,
          tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext t; fin_cases t <;> simp [hRew1, hRewB]
      have hs := Reaches.step zeroInsertSub inp ⟨.rewW1, tBEnd, hRew1 0, []⟩
      rwa [hst] at hs
    | succ m ih =>
      have hr1 : tBEnd 1 (hRew1 (m + 1) 1) = some true := by
        have ht1 : tBEnd 1 = tapeOfList (List.replicate w true) := by simp [tBEnd, tB, tW]
        have hh1 : hRew1 (m + 1) 1 = (m : ℤ) := by simp [hRew1]
        rw [ht1, hh1, tapeOfList_ofNat]; simp [show m < w by omega]
      have hst : zeroInsertSub.step inp ⟨.rewW1, tBEnd, hRew1 (m + 1), []⟩ =
          ⟨.rewW1, tBEnd, hRew1 m, []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr1, applyAddrOp_hold,
          tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext t; fin_cases t <;> simp [hRew1]
      have hs := Reaches.step zeroInsertSub inp ⟨.rewW1, tBEnd, hRew1 (m + 1), []⟩
      rw [hst] at hs
      exact (hs.trans (ih (by omega))).mono (by omega)
  have h4 : ∀ r ≤ b, Reaches zeroInsertSub inp ⟨.rewB1, tBEnd, hRewB r, []⟩
      ⟨.parseP, tBEnd, ziHeads ((w + b + 2 : ℕ) : ℤ), []⟩ (r + 1) := by
    intro r hr; induction r with
    | zero =>
      have hr7 : tBEnd 7 (hRewB 0 7) = none := by
        have ht7 : tBEnd 7 = tapeOfList (List.replicate b true) := by simp [tBEnd, tB]
        have hh7 : hRewB 0 7 = -1 := by simp [hRewB]
        rw [ht7, hh7]; exact tapeOfList_of_neg (by omega)
      have hst : zeroInsertSub.step inp ⟨.rewB1, tBEnd, hRewB 0, []⟩ =
          ⟨.parseP, tBEnd, ziHeads ((w + b + 2 : ℕ) : ℤ), []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr7, applyAddrOp_hold,
          tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext t; fin_cases t <;> simp [hRewB]
      have hs := Reaches.step zeroInsertSub inp ⟨.rewB1, tBEnd, hRewB 0, []⟩
      rwa [hst] at hs
    | succ m ih =>
      have hr7 : tBEnd 7 (hRewB (m + 1) 7) = some true := by
        have ht7 : tBEnd 7 = tapeOfList (List.replicate b true) := by simp [tBEnd, tB]
        have hh7 : hRewB (m + 1) 7 = (m : ℤ) := by simp [hRewB]
        rw [ht7, hh7, tapeOfList_ofNat]; simp [show m < b by omega]
      have hst : zeroInsertSub.step inp ⟨.rewB1, tBEnd, hRewB (m + 1), []⟩ =
          ⟨.rewB1, tBEnd, hRewB m, []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr7, applyAddrOp_hold,
          tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext t; fin_cases t <;> simp [hRewB]
      have hs := Reaches.step zeroInsertSub inp ⟨.rewB1, tBEnd, hRewB (m + 1), []⟩
      rw [hst] at hs
      exact (hs.trans (ih (by omega))).mono (by omega)
  -- Step 4: `parseP` (`w + 1` steps) + `rewP` (`w + 1` steps)
  let tP (r : ℕ) : Fin 8 → ℤ → Option Bool :=
    Function.update tBEnd 5 (tapeOfList ((fixedBits w p).take r))
  let hP (r : ℕ) : Fin 8 → ℤ :=
    fun t => if t = 0 then ((w + b + 2 + r : ℕ) : ℤ) else if t = 1 ∨ t = 5 then (r : ℤ) else 0
  have h5 : ∀ r ≤ w, Reaches zeroInsertSub inp
      ⟨.parseP, tBEnd, ziHeads ((w + b + 2 : ℕ) : ℤ), []⟩ ⟨.parseP, tP r, hP r, []⟩ r := by
    intro r hr; induction r with
    | zero =>
      have ht : tP 0 = tBEnd := by funext t z; fin_cases t <;> simp [tP, tBEnd, tB, tW, t0]
      have hh : hP 0 = ziHeads ((w + b + 2 : ℕ) : ℤ) := by
        funext t; fin_cases t <;> simp [hP]
      rw [ht, hh]; exact Reaches.refl _ _ _
    | succ m ih =>
      have hm : m < w := by omega
      have hr1 : tP m 1 (hP m 1) = some true := by
        have ht1 : tP m 1 = tapeOfList (List.replicate w true) := by simp [tP, tBEnd, tB, tW]
        have hh1 : hP m 1 = (m : ℤ) := by simp [hP]
        rw [ht1, hh1, tapeOfList_ofNat]; simp [hm]
      have hr0 : tP m 0 (hP m 0) = some (p.testBit m) := by
        have ht0eq : tP m 0 = tapeOfList aux := by simp [tP, tBEnd, tB, tW, t0]
        have hh0eq : hP m 0 = ((w + b + 2 + m : ℕ) : ℤ) := by simp [hP]
        rw [ht0eq, hh0eq, tapeOfList_ofNat]; exact haux_p m hm
      have hupd5 : (fun z => if z = (m : ℤ) then some (p.testBit m)
            else tapeOfList ((fixedBits w p).take m) z) =
          tapeOfList ((fixedBits w p).take (m + 1)) := by
        have hlen : ((fixedBits w p).take m).length = m := by simp; omega
        have h1 := tapeOfList_append_singleton ((fixedBits w p).take m) (p.testBit m)
        have htk : (fixedBits w p).take (m + 1) = (fixedBits w p).take m ++ [p.testBit m] := by
          rw [list_eq_take_append_singleton (fixedBits w p) (k := m) (by simp [hm])]
          congr 2; simp [fixedBits_eq_ofFn]
        rwa [hlen, ← htk] at h1
      have hst : zeroInsertSub.step inp ⟨.parseP, tP m, hP m, []⟩ =
          ⟨.parseP, tP (m + 1), hP (m + 1), []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr1, hr0, applyAddrOp_hold,
          zi_tapes_upd1]
        refine cfg_mk_eq rfl ?_ ?_ rfl
        · funext t z; fin_cases t <;> simp [tP, hP, hupd5]
        · funext t; fin_cases t <;> simp [hP]; omega
      have hs := Reaches.step zeroInsertSub inp ⟨.parseP, tP m, hP m, []⟩
      rw [hst] at hs
      exact (ih (by omega)).trans hs
  set tPEnd := Function.update tBEnd 5 (tapeOfList (fixedBits w p))
  have htPw : tP w = tPEnd := by
    have htk : (fixedBits w p).take w = fixedBits w p := List.take_of_length_le (by simp)
    simp [tP, tPEnd, htk]
  let hRewP (r : ℕ) : Fin 8 → ℤ :=
    fun t => if t = 0 then ((2 * w + b + 2 : ℕ) : ℤ)
      else if t = 1 ∨ t = 5 then (r : ℤ) - 1 else 0
  have h5_end : Reaches zeroInsertSub inp ⟨.parseP, tPEnd, hP w, []⟩
      ⟨.rewP, tPEnd, hRewP w, []⟩ 1 := by
    have hr1 : tPEnd 1 (hP w 1) = none := by
      have ht1 : tPEnd 1 = tapeOfList (List.replicate w true) := by simp [tPEnd, tBEnd, tB, tW]
      have hh1 : hP w 1 = (w : ℤ) := by simp [hP]
      rw [ht1, hh1]; exact tapeOfList_of_ge (by simp)
    have hst : zeroInsertSub.step inp ⟨.parseP, tPEnd, hP w, []⟩ =
        ⟨.rewP, tPEnd, hRewP w, []⟩ := by
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr1, applyAddrOp_hold,
        tape_write_self]
      refine cfg_mk_eq rfl rfl ?_ rfl
      funext t; fin_cases t <;> simp [hP, hRewP]; omega
    have hs := Reaches.step zeroInsertSub inp ⟨.parseP, tPEnd, hP w, []⟩
    rwa [hst] at hs
  have h6 : ∀ r ≤ w, Reaches zeroInsertSub inp ⟨.rewP, tPEnd, hRewP r, []⟩
      ⟨.parseJ, tPEnd, ziHeads ((2 * w + b + 2 : ℕ) : ℤ), []⟩ (r + 1) := by
    intro r hr; induction r with
    | zero =>
      have hr1 : tPEnd 1 (hRewP 0 1) = none := by
        have ht1 : tPEnd 1 = tapeOfList (List.replicate w true) := by simp [tPEnd, tBEnd, tB, tW]
        have hh1 : hRewP 0 1 = -1 := by simp [hRewP]
        rw [ht1, hh1]; exact tapeOfList_of_neg (by omega)
      have hst : zeroInsertSub.step inp ⟨.rewP, tPEnd, hRewP 0, []⟩ =
          ⟨.parseJ, tPEnd, ziHeads ((2 * w + b + 2 : ℕ) : ℤ), []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr1, applyAddrOp_hold,
          tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext t; fin_cases t <;> simp [hRewP]
      have hs := Reaches.step zeroInsertSub inp ⟨.rewP, tPEnd, hRewP 0, []⟩
      rwa [hst] at hs
    | succ m ih =>
      have hr1 : tPEnd 1 (hRewP (m + 1) 1) = some true := by
        have ht1 : tPEnd 1 = tapeOfList (List.replicate w true) := by simp [tPEnd, tBEnd, tB, tW]
        have hh1 : hRewP (m + 1) 1 = (m : ℤ) := by simp [hRewP]
        rw [ht1, hh1, tapeOfList_ofNat]; simp [show m < w by omega]
      have hst : zeroInsertSub.step inp ⟨.rewP, tPEnd, hRewP (m + 1), []⟩ =
          ⟨.rewP, tPEnd, hRewP m, []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr1, applyAddrOp_hold,
          tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext t; fin_cases t <;> simp [hRewP]
      have hs := Reaches.step zeroInsertSub inp ⟨.rewP, tPEnd, hRewP (m + 1), []⟩
      rw [hst] at hs
      exact (hs.trans (ih (by omega))).mono (by omega)
  -- Step 5: `parseJ` (`w + 1` steps) + `rewJ` (`w + 1` steps)
  let tJ (r : ℕ) : Fin 8 → ℤ → Option Bool :=
    Function.update tPEnd 3 (tapeOfList ((fixedBits w j).take r))
  let hJ (r : ℕ) : Fin 8 → ℤ :=
    fun t => if t = 0 then ((2 * w + b + 2 + r : ℕ) : ℤ) else if t = 1 ∨ t = 3 then (r : ℤ) else 0
  have h7 : ∀ r ≤ w, Reaches zeroInsertSub inp
      ⟨.parseJ, tPEnd, ziHeads ((2 * w + b + 2 : ℕ) : ℤ), []⟩ ⟨.parseJ, tJ r, hJ r, []⟩ r := by
    intro r hr; induction r with
    | zero =>
      have ht : tJ 0 = tPEnd := by funext t z; fin_cases t <;> simp [tJ, tPEnd, tBEnd, tB, tW, t0]
      have hh : hJ 0 = ziHeads ((2 * w + b + 2 : ℕ) : ℤ) := by
        funext t; fin_cases t <;> simp [hJ]
      rw [ht, hh]; exact Reaches.refl _ _ _
    | succ m ih =>
      have hm : m < w := by omega
      have hr1 : tJ m 1 (hJ m 1) = some true := by
        have ht1 : tJ m 1 = tapeOfList (List.replicate w true) := by simp [tJ, tPEnd, tBEnd, tB, tW]
        have hh1 : hJ m 1 = (m : ℤ) := by simp [hJ]
        rw [ht1, hh1, tapeOfList_ofNat]; simp [hm]
      have hr0 : tJ m 0 (hJ m 0) = some (j.testBit m) := by
        have ht0eq : tJ m 0 = tapeOfList aux := by simp [tJ, tPEnd, tBEnd, tB, tW, t0]
        have hh0eq : hJ m 0 = ((2 * w + b + 2 + m : ℕ) : ℤ) := by simp [hJ]
        rw [ht0eq, hh0eq, tapeOfList_ofNat]; exact haux_j m hm
      have hupd3 : (fun z => if z = (m : ℤ) then some (j.testBit m)
            else tapeOfList ((fixedBits w j).take m) z) =
          tapeOfList ((fixedBits w j).take (m + 1)) := by
        have hlen : ((fixedBits w j).take m).length = m := by simp; omega
        have h1 := tapeOfList_append_singleton ((fixedBits w j).take m) (j.testBit m)
        have htk : (fixedBits w j).take (m + 1) = (fixedBits w j).take m ++ [j.testBit m] := by
          rw [list_eq_take_append_singleton (fixedBits w j) (k := m) (by simp [hm])]
          congr 2; simp [fixedBits_eq_ofFn]
        rwa [hlen, ← htk] at h1
      have hst : zeroInsertSub.step inp ⟨.parseJ, tJ m, hJ m, []⟩ =
          ⟨.parseJ, tJ (m + 1), hJ (m + 1), []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr1, hr0, applyAddrOp_hold,
          zi_tapes_upd1]
        refine cfg_mk_eq rfl ?_ ?_ rfl
        · funext t z; fin_cases t <;> simp [tJ, hJ, hupd3]
        · funext t; fin_cases t <;> simp [hJ]; omega
      have hs := Reaches.step zeroInsertSub inp ⟨.parseJ, tJ m, hJ m, []⟩
      rw [hst] at hs
      exact (ih (by omega)).trans hs
  have htJw : tJ w = ziTapes w b p j 0 p [] := by
    have h0bits : fixedBits w 0 = List.replicate w false := by
      apply List.ext_getElem <;> simp
    have htk : (fixedBits w j).take w = fixedBits w j := List.take_of_length_le (by simp)
    funext t z; fin_cases t <;> simp [tJ, tPEnd, tBEnd, tB, tW, t0, h0bits, htk, aux]
  set tFinal := ziTapes w b p j 0 p []
  let hRewJ (r : ℕ) : Fin 8 → ℤ :=
    fun t => if t = 0 then ((3 * w + b + 2 : ℕ) : ℤ)
      else if t = 1 ∨ t = 3 then (r : ℤ) - 1 else 0
  have h7_end : Reaches zeroInsertSub inp ⟨.parseJ, tFinal, hJ w, []⟩
      ⟨.rewJ, tFinal, hRewJ w, []⟩ 1 := by
    have hr1 : tFinal 1 (hJ w 1) = none := by
      have ht1 : tFinal 1 = tapeOfList (List.replicate w true) := rfl
      have hh1 : hJ w 1 = (w : ℤ) := by simp [hJ]
      rw [ht1, hh1]; exact tapeOfList_of_ge (by simp)
    have hst : zeroInsertSub.step inp ⟨.parseJ, tFinal, hJ w, []⟩ =
        ⟨.rewJ, tFinal, hRewJ w, []⟩ := by
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr1, applyAddrOp_hold,
        tape_write_self]
      refine cfg_mk_eq rfl rfl ?_ rfl
      funext t; fin_cases t <;> simp [hJ, hRewJ]; omega
    have hs := Reaches.step zeroInsertSub inp ⟨.parseJ, tFinal, hJ w, []⟩
    rwa [hst] at hs
  have h8 : ∀ r ≤ w, Reaches zeroInsertSub inp ⟨.rewJ, tFinal, hRewJ r, []⟩
      ⟨.cmpLoHi false, tFinal, ziHeads ((3 * w + b + 2 : ℕ) : ℤ), []⟩ (r + 1) := by
    intro r hr; induction r with
    | zero =>
      have hr1 : tFinal 1 (hRewJ 0 1) = none := by
        have ht1 : tFinal 1 = tapeOfList (List.replicate w true) := rfl
        have hh1 : hRewJ 0 1 = -1 := by simp [hRewJ]
        rw [ht1, hh1]; exact tapeOfList_of_neg (by omega)
      have hst : zeroInsertSub.step inp ⟨.rewJ, tFinal, hRewJ 0, []⟩ =
          ⟨.cmpLoHi false, tFinal, ziHeads ((3 * w + b + 2 : ℕ) : ℤ), []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr1, applyAddrOp_hold,
          tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext t; fin_cases t <;> simp [hRewJ]
      have hs := Reaches.step zeroInsertSub inp ⟨.rewJ, tFinal, hRewJ 0, []⟩
      rwa [hst] at hs
    | succ m ih =>
      have hr1 : tFinal 1 (hRewJ (m + 1) 1) = some true := by
        have ht1 : tFinal 1 = tapeOfList (List.replicate w true) := rfl
        have hh1 : hRewJ (m + 1) 1 = (m : ℤ) := by simp [hRewJ]
        rw [ht1, hh1, tapeOfList_ofNat]; simp [show m < w by omega]
      have hst : zeroInsertSub.step inp ⟨.rewJ, tFinal, hRewJ (m + 1), []⟩ =
          ⟨.rewJ, tFinal, hRewJ m, []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr1, applyAddrOp_hold,
          tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext t; fin_cases t <;> simp [hRewJ]
      have hs := Reaches.step zeroInsertSub inp ⟨.rewJ, tFinal, hRewJ (m + 1), []⟩
      rw [hst] at hs
      exact (hs.trans (ih (by omega))).mono (by omega)
  have h5' := h5 w le_rfl; rw [htPw] at h5'
  have h7' := h7 w le_rfl; rw [htJw] at h7'
  exact (((((((((h1 w le_rfl).trans h1_end).trans (h2 b le_rfl)).trans h2_end).trans
    (h3 w le_rfl)).trans (h4 b le_rfl)).trans h5').trans h5_end).trans
    (((h6 w le_rfl).trans h7').trans (h7_end.trans (h8 w le_rfl)))).mono (by omega)

/-- Phase 1: compare `lo` and `hi` (`2 * w + 2` steps). -/
theorem reaches_cmpLoHi (inp : ℕ → Option Bool) {w b p j lo hi : ℕ} {l6 : List Bool}
    {h0 : ℤ} (hlo : lo < 2 ^ w) (hhi : hi < 2 ^ w) :
    Reaches zeroInsertSub inp
      ⟨.cmpLoHi false, ziTapes w b p j lo hi l6, ziHeads h0, []⟩
      ⟨if lo = hi then .subJLo false else .addMid0, ziTapes w b p j lo hi l6, ziHeads h0, []⟩
      (2 * w + 2) := by
  set T := ziTapes w b p j lo hi l6
  let diffAt (r : ℕ) : Bool := decide (lo % 2 ^ r ≠ hi % 2 ^ r)
  let hScan (r : ℕ) : Fin 8 → ℤ :=
    fun t => if t = 0 then h0 else if t = 1 ∨ t = 4 ∨ t = 5 then (r : ℤ) else 0
  have h1 : ∀ r ≤ w, Reaches zeroInsertSub inp ⟨.cmpLoHi false, T, ziHeads h0, []⟩
      ⟨.cmpLoHi (diffAt r), T, hScan r, []⟩ r := by
    intro r hr; induction r with
    | zero =>
      have hh : hScan 0 = ziHeads h0 := by funext t; fin_cases t <;> simp [hScan]
      have hd0 : diffAt 0 = false := by simp [diffAt]; omega
      rw [hh, hd0]; exact Reaches.refl zeroInsertSub inp _
    | succ m ih =>
      have hm : m < w := by omega
      have hr1 : T 1 (hScan m 1) = some true := by simp [T, hScan, tapeOfList_ofNat, hm]
      have hr4 : T 4 (hScan m 4) = some (lo.testBit m) := by
        simp [T, hScan, tapeOfList_ofNat, hm]
      have hr5 : T 5 (hScan m 5) = some (hi.testBit m) := by
        simp [T, hScan, tapeOfList_ofNat, hm]
      have hdiff : (diffAt m || (lo.testBit m != hi.testBit m)) = diffAt (m + 1) := by
        simp only [diffAt, mod_two_pow_succ_eq]
        have hlm := Nat.mod_lt lo (Nat.two_pow_pos m)
        have hhm := Nat.mod_lt hi (Nat.two_pow_pos m)
        cases lo.testBit m <;> cases hi.testBit m <;> simp <;> omega
      have hst : zeroInsertSub.step inp ⟨.cmpLoHi (diffAt m), T, hScan m, []⟩ =
          ⟨.cmpLoHi (diffAt (m + 1)), T, hScan (m + 1), []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr1, hr4, hr5, Option.getD_some,
          hdiff, applyAddrOp_hold, tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext t; fin_cases t <;> simp [hScan]
      have hs := Reaches.step zeroInsertSub inp ⟨.cmpLoHi (diffAt m), T, hScan m, []⟩
      rw [hst] at hs
      exact (ih (by omega)).trans hs
  let hRew (r : ℕ) : Fin 8 → ℤ :=
    fun t => if t = 0 then h0 else if t = 1 ∨ t = 4 ∨ t = 5 then (r : ℤ) - 1 else 0
  have h1_end : Reaches zeroInsertSub inp ⟨.cmpLoHi (diffAt w), T, hScan w, []⟩
      ⟨.rewLoHi (diffAt w), T, hRew w, []⟩ 1 := by
    have hr1 : T 1 (hScan w 1) = none := by
      have hh1 : hScan w 1 = (w : ℤ) := by simp [hScan]
      rw [hh1]; exact tapeOfList_of_ge (by simp)
    have hst : zeroInsertSub.step inp ⟨.cmpLoHi (diffAt w), T, hScan w, []⟩ =
        ⟨.rewLoHi (diffAt w), T, hRew w, []⟩ := by
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr1, applyAddrOp_hold,
        tape_write_self]
      refine cfg_mk_eq rfl rfl ?_ rfl
      funext t; fin_cases t <;> simp [hScan, hRew]
    have hs := Reaches.step zeroInsertSub inp ⟨.cmpLoHi (diffAt w), T, hScan w, []⟩
    rwa [hst] at hs
  have h2 : ∀ r ≤ w, Reaches zeroInsertSub inp ⟨.rewLoHi (diffAt w), T, hRew r, []⟩
      ⟨if diffAt w then .addMid0 else .subJLo false, T, ziHeads h0, []⟩ (r + 1) := by
    intro r hr; induction r with
    | zero =>
      have hr1 : T 1 (hRew 0 1) = none := by
        have hh1 : hRew 0 1 = -1 := by simp [hRew]
        rw [hh1]; exact tapeOfList_of_neg (by omega)
      have hst : zeroInsertSub.step inp ⟨.rewLoHi (diffAt w), T, hRew 0, []⟩ =
          ⟨if diffAt w then .addMid0 else .subJLo false, T, ziHeads h0, []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr1, applyAddrOp_hold,
          tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext t; fin_cases t <;> simp [hRew]
      have hs := Reaches.step zeroInsertSub inp ⟨.rewLoHi (diffAt w), T, hRew 0, []⟩
      rwa [hst] at hs
    | succ m ih =>
      have hr1 : T 1 (hRew (m + 1) 1) = some true := by
        have hh1 : hRew (m + 1) 1 = (m : ℤ) := by simp [hRew]
        rw [hh1]; change tapeOfList (List.replicate w true) (m : ℤ) = some true
        rw [tapeOfList_ofNat]; simp [show m < w by omega]
      have hst : zeroInsertSub.step inp ⟨.rewLoHi (diffAt w), T, hRew (m + 1), []⟩ =
          ⟨.rewLoHi (diffAt w), T, hRew m, []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr1, applyAddrOp_hold,
          tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext t; fin_cases t <;> simp [hRew]
      have hs := Reaches.step zeroInsertSub inp ⟨.rewLoHi (diffAt w), T, hRew (m + 1), []⟩
      rw [hst] at hs
      exact (hs.trans (ih (by omega))).mono (by omega)
  have hdw : (if diffAt w then ZeroInsertState.addMid0 else .subJLo false) =
      if lo = hi then .subJLo false else .addMid0 := by
    simp only [diffAt, Nat.mod_eq_of_lt hlo, Nat.mod_eq_of_lt hhi]
    by_cases h : lo = hi <;> simp [h]
  have hall := ((h1 w le_rfl).trans h1_end).trans (h2 w le_rfl)
  rw [hdw] at hall
  exact hall.mono (by omega)

/-- Phase 2 + 3: compute `mid = (lo + hi) / 2` onto tape `6` and load `fixedBits b 0 ++
fixedBits w mid` into `addr` (`2 * w + 2 * b + 4` steps). -/
theorem reaches_addMid_push (inp : ℕ → Option Bool) {w b p j lo hi : ℕ} {l6 : List Bool}
    {h0 : ℤ} (hw : 1 ≤ w) (hlo : lo < 2 ^ w) (hhi : hi < 2 ^ w) (hl6 : l6.length ≤ w) :
    let mid := (lo + hi) / 2
    Reaches zeroInsertSub inp
      ⟨.addMid0, ziTapes w b p j lo hi l6, ziHeads h0, []⟩
      ⟨.cmpRead .eq, ziTapes w b p j lo hi (fixedBits w mid), ziHeads h0,
        fixedBits b 0 ++ fixedBits w mid⟩
      (2 * w + 2 * b + 4) := by
  intro mid
  set T0 := ziTapes w b p j lo hi l6
  let tM (r : ℕ) : Fin 8 → ℤ → Option Bool :=
    Function.update T0 6 (overwriteTape l6 ((fixedBits w mid).take r))
  let hM (r : ℕ) : Fin 8 → ℤ :=
    fun t => if t = 0 then h0
      else if t = 1 ∨ t = 4 ∨ t = 5 then ((r + 1 : ℕ) : ℤ)
      else if t = 6 then (r : ℤ) else 0
  have hstep0 : Reaches zeroInsertSub inp ⟨.addMid0, T0, ziHeads h0, []⟩
      ⟨.addMid (addCarry lo hi 1), tM 0, hM 0, []⟩ 1 := by
    have hr4 : T0 4 (ziHeads h0 4) = some (lo.testBit 0) := by
      have hh4 : ziHeads h0 4 = ((0 : ℕ) : ℤ) := by simp
      rw [hh4]; change tapeOfList (fixedBits w lo) ((0 : ℕ) : ℤ) = some (lo.testBit 0)
      rw [tapeOfList_ofNat]; simp [show 0 < w by omega]
    have hr5 : T0 5 (ziHeads h0 5) = some (hi.testBit 0) := by
      have hh5 : ziHeads h0 5 = ((0 : ℕ) : ℤ) := by simp
      rw [hh5]; change tapeOfList (fixedBits w hi) ((0 : ℕ) : ℤ) = some (hi.testBit 0)
      rw [tapeOfList_ofNat]; simp [show 0 < w by omega]
    have ht0 : tM 0 = T0 := by
      funext t z; fin_cases t <;> simp [tM, overwriteTape_nil, T0]
    have hst : zeroInsertSub.step inp ⟨.addMid0, T0, ziHeads h0, []⟩ =
        ⟨.addMid (addCarry lo hi 1), tM 0, hM 0, []⟩ := by
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr4, hr5, Option.getD_some,
        ← addCarry_one, applyAddrOp_hold, tape_write_self, ht0]
      refine cfg_mk_eq rfl rfl ?_ rfl
      funext t; fin_cases t <;> simp [hM]
    have hs := Reaches.step zeroInsertSub inp ⟨.addMid0, T0, ziHeads h0, []⟩
    rwa [hst] at hs
  have h1 : ∀ r ≤ w - 1, Reaches zeroInsertSub inp
      ⟨.addMid (addCarry lo hi 1), tM 0, hM 0, []⟩
      ⟨.addMid (addCarry lo hi (r + 1)), tM r, hM r, []⟩ r := by
    intro r hr; induction r with
    | zero => exact Reaches.refl _ _ _
    | succ m ih =>
      have hm1 : m + 1 < w := by omega
      have hr1 : tM m 1 (hM m 1) = some true := by
        have ht1 : tM m 1 = tapeOfList (List.replicate w true) := by simp [tM, T0]
        have hh1 : hM m 1 = ((m + 1 : ℕ) : ℤ) := by simp [hM]
        rw [ht1, hh1, tapeOfList_ofNat]; simp [hm1]
      have hr4 : tM m 4 (hM m 4) = some (lo.testBit (m + 1)) := by
        have ht4 : tM m 4 = tapeOfList (fixedBits w lo) := by simp [tM, T0]
        have hh4 : hM m 4 = ((m + 1 : ℕ) : ℤ) := by simp [hM]
        rw [ht4, hh4, tapeOfList_ofNat]; simp [hm1]
      have hr5 : tM m 5 (hM m 5) = some (hi.testBit (m + 1)) := by
        have ht5 : tM m 5 = tapeOfList (fixedBits w hi) := by simp [tM, T0]
        have hh5 : hM m 5 = ((m + 1 : ℕ) : ℤ) := by simp [hM]
        rw [ht5, hh5, tapeOfList_ofNat]; simp [hm1]
      have hstep := addCarry_step lo hi (m + 1)
      have hbit : (lo + hi).testBit (m + 1) = mid.testBit m := by
        dsimp only [mid]; rw [Nat.testBit_div_two]
      have hupd6 : (fun z => if z = (m : ℤ) then some (mid.testBit m)
            else overwriteTape l6 ((fixedBits w mid).take m) z) =
          overwriteTape l6 ((fixedBits w mid).take (m + 1)) := by
        have hlen : ((fixedBits w mid).take m).length = m := by simp; omega
        have hu := overwriteTape_update l6 ((fixedBits w mid).take m) (mid.testBit m)
        rw [hlen] at hu
        have htk : (fixedBits w mid).take (m + 1) =
            (fixedBits w mid).take m ++ [mid.testBit m] := by
          rw [list_eq_take_append_singleton (fixedBits w mid) (k := m) (by simp; omega)]
          congr 2; simp [fixedBits_eq_ofFn]
        rwa [← htk] at hu
      have hst : zeroInsertSub.step inp ⟨.addMid (addCarry lo hi (m + 1)), tM m, hM m, []⟩ =
          ⟨.addMid (addCarry lo hi (m + 2)), tM (m + 1), hM (m + 1), []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr1, hr4, hr5, Option.getD_some,
          ← hstep.1, ← hstep.2, hbit,
          applyAddrOp_hold, zi_tapes_upd1]
        refine cfg_mk_eq rfl ?_ ?_ rfl
        · funext t z; fin_cases t <;> simp [tM, hM, hupd6]
        · funext t; fin_cases t <;> simp [hM]
      have hs := Reaches.step zeroInsertSub inp ⟨.addMid (addCarry lo hi (m + 1)), tM m, hM m, []⟩
      rw [hst] at hs
      exact (ih (by omega)).trans hs
  set T1 := ziTapes w b p j lo hi (fixedBits w mid)
  let hPush (r : ℕ) : Fin 8 → ℤ :=
    fun t => if t = 0 then h0 else if t = 1 ∨ t = 4 ∨ t = 5 ∨ t = 6 then (r : ℤ) - 1 else 0
  have h1_end : Reaches zeroInsertSub inp
      ⟨.addMid (addCarry lo hi w), tM (w - 1), hM (w - 1), []⟩
      ⟨.pushMid, T1, hPush w, []⟩ 1 := by
    have hr1 : tM (w - 1) 1 (hM (w - 1) 1) = none := by
      have ht1 : tM (w - 1) 1 = tapeOfList (List.replicate w true) := by simp [tM, T0]
      have hh1 : hM (w - 1) 1 = (w : ℤ) := by simp [hM]; omega
      rw [ht1, hh1]; exact tapeOfList_of_ge (by simp)
    have htop : addCarry lo hi w = mid.testBit (w - 1) := addCarry_top hlo hhi hw
    have hupd6 : (fun z => if z = ((w - 1 : ℕ) : ℤ) then some (mid.testBit (w - 1))
          else overwriteTape l6 ((fixedBits w mid).take (w - 1)) z) =
        tapeOfList (fixedBits w mid) := by
      have hlen : ((fixedBits w mid).take (w - 1)).length = w - 1 := by simp
      have hu := overwriteTape_update l6 ((fixedBits w mid).take (w - 1)) (mid.testBit (w - 1))
      rw [hlen] at hu
      have hwm : w - 1 < (fixedBits w mid).length := by rw [length_fixedBits]; omega
      have htk : (fixedBits w mid).take w =
          (fixedBits w mid).take (w - 1) ++ [mid.testBit (w - 1)] := by
        have h0 := list_eq_take_append_singleton (fixedBits w mid) hwm
        rw [Nat.sub_add_cancel hw] at h0
        simpa using h0
      have htw : (fixedBits w mid).take w = fixedBits w mid := List.take_of_length_le (by simp)
      rw [← htk, htw] at hu
      exact hu.trans (overwriteTape_eq_tapeOfList (by simp [hl6]))
    have hst : zeroInsertSub.step inp
        ⟨.addMid (addCarry lo hi w), tM (w - 1), hM (w - 1), []⟩ =
        ⟨.pushMid, T1, hPush w, []⟩ := by
      have hh6 : hM (w - 1) 6 = ((w - 1 : ℕ) : ℤ) := by simp [hM]
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr1, htop, applyAddrOp_hold,
        zi_tapes_upd1]
      refine cfg_mk_eq rfl ?_ ?_ rfl
      · funext t z; fin_cases t <;> simp [tM, T0, T1, hh6, hupd6]
      · funext t; fin_cases t <;> simp [hM, hPush] <;> omega
    have hs := Reaches.step zeroInsertSub inp
      ⟨.addMid (addCarry lo hi w), tM (w - 1), hM (w - 1), []⟩
    rwa [hst] at hs
  -- `pushMid`: pushes bits `w - 1, …, 0` of `mid` onto `addr`, producing `fixedBits w mid`
  have h2 : ∀ r ≤ w, Reaches zeroInsertSub inp
      ⟨.pushMid, T1, hPush r, (fixedBits w mid).drop r⟩
      ⟨.pushBZeros, T1, ziHeads h0, fixedBits w mid⟩ (r + 1) := by
    intro r hr; induction r with
    | zero =>
      have hr1 : T1 1 (hPush 0 1) = none := by
        have hh1 : hPush 0 1 = -1 := by simp [hPush]
        rw [hh1]; exact tapeOfList_of_neg (by omega)
      have hst : zeroInsertSub.step inp ⟨.pushMid, T1, hPush 0, fixedBits w mid⟩ =
          ⟨.pushBZeros, T1, ziHeads h0, fixedBits w mid⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr1, applyAddrOp_hold,
          tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext t; fin_cases t <;> simp [hPush]
      have hs := Reaches.step zeroInsertSub inp ⟨.pushMid, T1, hPush 0, fixedBits w mid⟩
      simpa using (by rwa [hst] at hs)
    | succ m ih =>
      have hm : m < w := by omega
      have hr1 : T1 1 (hPush (m + 1) 1) = some true := by
        have hh1 : hPush (m + 1) 1 = (m : ℤ) := by simp [hPush]
        rw [hh1]; change tapeOfList (List.replicate w true) (m : ℤ) = some true
        rw [tapeOfList_ofNat]; simp [hm]
      have hr6 : T1 6 (hPush (m + 1) 6) = some (mid.testBit m) := by
        have hh6 : hPush (m + 1) 6 = (m : ℤ) := by simp [hPush]
        rw [hh6]; change tapeOfList (fixedBits w mid) (m : ℤ) = some (mid.testBit m)
        rw [tapeOfList_ofNat]; simp [hm]
      have hcons : mid.testBit m :: (fixedBits w mid).drop (m + 1) = (fixedBits w mid).drop m := by
        have hlt : m < (fixedBits w mid).length := by rw [length_fixedBits]; exact hm
        rw [List.drop_eq_getElem_cons hlt]
        simp
      have hst : zeroInsertSub.step inp ⟨.pushMid, T1, hPush (m + 1), (fixedBits w mid).drop (m +
        1)⟩
          = ⟨.pushMid, T1, hPush m, (fixedBits w mid).drop m⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr1, hr6, Option.getD_some,
          applyAddrOp_push, hcons,
          tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext t; fin_cases t <;> simp [hPush]
      have hs := Reaches.step zeroInsertSub inp
        ⟨.pushMid, T1, hPush (m + 1), (fixedBits w mid).drop (m + 1)⟩
      rw [hst] at hs
      exact (hs.trans (ih (by omega))).mono (by omega)
  -- `pushBZeros` + `rewB2`
  let hPB (r : ℕ) : Fin 8 → ℤ := Function.update (ziHeads h0) 7 (r : ℤ)
  have h3 : ∀ r ≤ b, Reaches zeroInsertSub inp
      ⟨.pushBZeros, T1, ziHeads h0, fixedBits w mid⟩
      ⟨.pushBZeros, T1, hPB r, List.replicate r false ++ fixedBits w mid⟩ r := by
    intro r hr; induction r with
    | zero =>
      have hh : hPB 0 = ziHeads h0 := by funext t; fin_cases t <;> simp [hPB]
      rw [hh]; simpa using Reaches.refl zeroInsertSub inp _
    | succ m ih =>
      have hm : m < b := by omega
      have hr7 : T1 7 (hPB m 7) = some true := by simp [T1, hPB, tapeOfList_ofNat, hm]
      have hst : zeroInsertSub.step inp
          ⟨.pushBZeros, T1, hPB m, List.replicate m false ++ fixedBits w mid⟩ =
          ⟨.pushBZeros, T1, hPB (m + 1), List.replicate (m + 1) false ++ fixedBits w mid⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr7, applyAddrOp_push,
          tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ (by simp [List.replicate_succ])
        funext t; fin_cases t <;> simp [hPB]
      have hs := Reaches.step zeroInsertSub inp
        ⟨.pushBZeros, T1, hPB m, List.replicate m false ++ fixedBits w mid⟩
      rw [hst] at hs
      exact (ih (by omega)).trans hs
  let hRB (r : ℕ) : Fin 8 → ℤ := Function.update (ziHeads h0) 7 ((r : ℤ) - 1)
  have hfb0 : List.replicate b false = fixedBits b 0 := by
    apply List.ext_getElem <;> simp
  have h3_end : Reaches zeroInsertSub inp
      ⟨.pushBZeros, T1, hPB b, fixedBits b 0 ++ fixedBits w mid⟩
      ⟨.rewB2, T1, hRB b, fixedBits b 0 ++ fixedBits w mid⟩ 1 := by
    have hr7 : T1 7 (hPB b 7) = none := by
      simp only [T1, ziTapes_7, hPB, Function.update_self]; exact tapeOfList_of_ge (by simp)
    have hst : zeroInsertSub.step inp ⟨.pushBZeros, T1, hPB b, fixedBits b 0 ++ fixedBits w mid⟩ =
        ⟨.rewB2, T1, hRB b, fixedBits b 0 ++ fixedBits w mid⟩ := by
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr7, applyAddrOp_hold,
        tape_write_self]
      refine cfg_mk_eq rfl rfl ?_ rfl
      funext t; fin_cases t <;> simp [hPB, hRB]
    have hs := Reaches.step zeroInsertSub inp
      ⟨.pushBZeros, T1, hPB b, fixedBits b 0 ++ fixedBits w mid⟩
    rwa [hst] at hs
  have h4 : ∀ r ≤ b, Reaches zeroInsertSub inp
      ⟨.rewB2, T1, hRB r, fixedBits b 0 ++ fixedBits w mid⟩
      ⟨.cmpRead .eq, T1, ziHeads h0, fixedBits b 0 ++ fixedBits w mid⟩ (r + 1) := by
    intro r hr; induction r with
    | zero =>
      have hr7 : T1 7 (hRB 0 7) = none := by
        simp only [T1, ziTapes_7, hRB, Function.update_self]; exact tapeOfList_of_neg (by omega)
      have hst : zeroInsertSub.step inp ⟨.rewB2, T1, hRB 0, fixedBits b 0 ++ fixedBits w mid⟩ =
          ⟨.cmpRead .eq, T1, ziHeads h0, fixedBits b 0 ++ fixedBits w mid⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr7, applyAddrOp_hold,
          tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext t; fin_cases t <;> simp [hRB]
      have hs := Reaches.step zeroInsertSub inp
        ⟨.rewB2, T1, hRB 0, fixedBits b 0 ++ fixedBits w mid⟩
      rwa [hst] at hs
    | succ m ih =>
      have hr7 : T1 7 (hRB (m + 1) 7) = some true := by
        have hh7 : hRB (m + 1) 7 = (m : ℤ) := by simp [hRB]
        rw [hh7]; change tapeOfList (List.replicate b true) (m : ℤ) = some true
        rw [tapeOfList_ofNat]; simp [show m < b by omega]
      have hst : zeroInsertSub.step inp
          ⟨.rewB2, T1, hRB (m + 1), fixedBits b 0 ++ fixedBits w mid⟩ =
          ⟨.rewB2, T1, hRB m, fixedBits b 0 ++ fixedBits w mid⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr7, applyAddrOp_hold,
          tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext t; fin_cases t <;> simp [hRB]
      have hs := Reaches.step zeroInsertSub inp
        ⟨.rewB2, T1, hRB (m + 1), fixedBits b 0 ++ fixedBits w mid⟩
      rw [hst] at hs
      exact (hs.trans (ih (by omega))).mono (by omega)
  have h1' := h1 (w - 1) le_rfl
  rw [Nat.sub_add_cancel hw] at h1'
  have h2' := h2 w le_rfl
  rw [List.drop_of_length_le (by simp)] at h2'
  have h3' := h3 b le_rfl
  rw [hfb0] at h3'
  exact (((((hstep0.trans h1').trans h1_end).trans h2').trans h3').trans
    (h3_end.trans (h4 b le_rfl))).mono (by omega)

/-- Amortized binary-counter increment of the low `b` bits of `addr` in `2 * trailingOnes t + 3`
steps (`t + 1 < 2 ^ b`). -/
theorem reaches_incAddr (inp : ℕ → Option Bool) (ord : Ordering)
    {tapes : Fin 8 → ℤ → Option Bool} {heads : Fin 8 → ℤ} (ht2 : tapes 2 = tapeOfList [])
    (hh2 : heads 2 = 0) {b t : ℕ} (ht : t + 1 < 2 ^ b) (rest : List Bool) :
    Reaches zeroInsertSub inp
      ⟨.incPop ord, tapes, heads, fixedBits b t ++ rest⟩
      ⟨.cmpRead ord, tapes, heads, fixedBits b (t + 1) ++ rest⟩
      (2 * trailingOnes t + 3) := by
  set tz := trailingOnes t
  set tail := (fixedBits b t).drop (tz + 1) ++ rest
  obtain ⟨hsplit1, hsplit2⟩ := fixedBits_split_trailingOnes ht
  have ha1 : fixedBits b t ++ rest = List.replicate tz true ++ [false] ++ tail := by
    rw [hsplit1]; simp only [tz, tail, List.append_assoc]
  have ha2 : fixedBits b (t + 1) ++ rest = List.replicate tz false ++ [true] ++ tail := by
    rw [hsplit2]; simp only [tz, tail, List.append_assoc]
  rw [ha1, ha2]
  -- Pop `tz` ones onto tape `2`
  have hpop : ∀ r ≤ tz, Reaches zeroInsertSub inp
      ⟨.incPop ord, tapes, heads, List.replicate tz true ++ [false] ++ tail⟩
      ⟨.incPop ord, Function.update tapes 2 (tapeOfList (List.replicate r true)),
        Function.update heads 2 (r : ℤ), List.replicate (tz - r) true ++ [false] ++ tail⟩ r := by
    intro r hr; induction r with
    | zero =>
      have ht' : Function.update tapes 2 (tapeOfList []) = tapes := by
        funext s z; by_cases hs : s = 2
        · subst hs; simp [ht2]
        · simp [hs]
      have hh' : Function.update heads 2 0 = heads := by
        funext s; by_cases hs : s = 2
        · subst hs; simp [hh2]
        · simp [hs]
      simpa [ht', hh'] using Reaches.refl zeroInsertSub inp _
    | succ m ih =>
      have hrep : List.replicate (tz - m) true ++ [false] ++ tail =
          true :: (List.replicate (tz - (m + 1)) true ++ [false] ++ tail) := by
        rw [show tz - m = (tz - (m + 1)) + 1 by omega, List.replicate_succ]; rfl
      have hupd2 : (fun z => if z =
        (m : ℤ) then some true else tapeOfList (List.replicate m true) z)
          = tapeOfList (List.replicate (m + 1) true) := by
        simpa [List.length_replicate, List.replicate_succ'] using
          tapeOfList_append_singleton (List.replicate m true) true
      have hst : zeroInsertSub.step inp
          ⟨.incPop ord, Function.update tapes 2 (tapeOfList (List.replicate m true)),
            Function.update heads 2 (m : ℤ),
            List.replicate (tz - m) true ++ [false] ++ tail⟩ =
          ⟨.incPop ord, Function.update tapes 2 (tapeOfList (List.replicate (m + 1) true)),
            Function.update heads 2 ((m + 1 : ℕ) : ℤ),
            List.replicate (tz - (m + 1)) true ++ [false] ++ tail⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hrep, List.head?_cons,
          applyAddrOp_pop_cons,
          zi_tapes_upd1]
        refine cfg_mk_eq rfl ?_ ?_ rfl
        · funext s z; by_cases hs : s = 2
          · subst hs; simp [hupd2]
          · simp [hs]
        · funext s; by_cases hs : s = 2
          · subst hs; simp
          · simp [hs]
      have hs := Reaches.step zeroInsertSub inp
        ⟨.incPop ord, Function.update tapes 2 (tapeOfList (List.replicate m true)),
          Function.update heads 2 (m : ℤ),
          List.replicate (tz - m) true ++ [false] ++ tail⟩
      rw [hst] at hs
      exact (ih (by omega)).trans hs
  -- Pop `false` -> `incSet`, push `true` -> `incPush`
  set tTz := Function.update tapes 2 (tapeOfList (List.replicate tz true))
  have hflip : Reaches zeroInsertSub inp
      ⟨.incPop ord, tTz, Function.update heads 2 (tz : ℤ), [false] ++ tail⟩
      ⟨.incSet ord, tTz, Function.update heads 2 (tz : ℤ), tail⟩ 1 := by
    have hst : zeroInsertSub.step inp
        ⟨.incPop ord, tTz, Function.update heads 2 (tz : ℤ), false :: tail⟩ =
        ⟨.incSet ord, tTz, Function.update heads 2 (tz : ℤ), tail⟩ := by
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, List.head?_cons,
        applyAddrOp_pop_cons, tape_write_self]
      exact cfg_mk_eq rfl rfl (by funext s; simp) rfl
    have hs := Reaches.step zeroInsertSub inp
      ⟨.incPop ord, tTz, Function.update heads 2 (tz : ℤ), false :: tail⟩
    rwa [hst] at hs
  have hset : Reaches zeroInsertSub inp
      ⟨.incSet ord, tTz, Function.update heads 2 (tz : ℤ), tail⟩
      ⟨.incPush ord, tTz, Function.update heads 2 ((tz : ℤ) - 1), [true] ++ tail⟩ 1 := by
    have hst : zeroInsertSub.step inp
        ⟨.incSet ord, tTz, Function.update heads 2 (tz : ℤ), tail⟩ =
        ⟨.incPush ord, tTz, Function.update heads 2 ((tz : ℤ) - 1), true :: tail⟩ := by
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, applyAddrOp_push,
        tape_write_self]
      refine cfg_mk_eq rfl rfl ?_ rfl
      funext s; by_cases hs : s = 2
      · subst hs; simp
      · simp [hs]
    have hs := Reaches.step zeroInsertSub inp
      ⟨.incSet ord, tTz, Function.update heads 2 (tz : ℤ), tail⟩
    rwa [hst] at hs
  -- Push `tz` zeros while erasing tape `2`
  have hpush : ∀ r ≤ tz, Reaches zeroInsertSub inp
      ⟨.incPush ord, Function.update tapes 2 (tapeOfList (List.replicate r true)),
        Function.update heads 2 ((r : ℤ) - 1), List.replicate (tz - r) false ++ [true] ++ tail⟩
      ⟨.cmpRead ord, tapes, heads, List.replicate tz false ++ [true] ++ tail⟩ (r + 1) := by
    intro r hr; induction r with
    | zero =>
      have ht' : Function.update tapes 2 (tapeOfList (List.replicate 0 true)) = tapes := by
        funext s z; by_cases hs : s = 2
        · subst hs; simp [ht2]
        · simp [hs]
      have hr2 : tapes 2 (Function.update heads 2 (((0 : ℕ) : ℤ) - 1) 2) = none := by
        simp only [Function.update_self, ht2]; exact tapeOfList_of_neg (by omega)
      have hst : zeroInsertSub.step inp
          ⟨.incPush ord, Function.update tapes 2 (tapeOfList (List.replicate 0 true)),
            Function.update heads 2 (((0 : ℕ) : ℤ) - 1),
            List.replicate tz false ++ [true] ++ tail⟩ =
          ⟨.cmpRead ord, tapes, heads, List.replicate tz false ++ [true] ++ tail⟩ := by
        rw [ht']
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr2, applyAddrOp_hold,
          tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext s; by_cases hs : s = 2
        · subst hs; simp [hh2]
        · simp [hs]
      have hs := Reaches.step zeroInsertSub inp
        ⟨.incPush ord, Function.update tapes 2 (tapeOfList (List.replicate 0 true)),
          Function.update heads 2 (((0 : ℕ) : ℤ) - 1),
          List.replicate tz false ++ [true] ++ tail⟩
      rw [Nat.sub_zero]
      rwa [hst] at hs
    | succ m ih =>
      have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      have hr2 : Function.update tapes 2 (tapeOfList (List.replicate (m + 1) true)) 2
          (Function.update heads 2 (((m + 1 : ℕ) : ℤ) - 1) 2) = some true := by
        simp only [Function.update_self, hsub, tapeOfList_ofNat, List.getElem?_replicate,
          lt_add_iff_pos_right, zero_lt_one, ↓reduceIte]
      have hrep : false :: (List.replicate (tz - (m + 1)) false ++ [true] ++ tail) =
          List.replicate (tz - m) false ++ [true] ++ tail := by
        rw [show tz - m = (tz - (m + 1)) + 1 by omega, List.replicate_succ]; rfl
      have hst : zeroInsertSub.step inp
          ⟨.incPush ord, Function.update tapes 2 (tapeOfList (List.replicate (m + 1) true)),
            Function.update heads 2 (((m + 1 : ℕ) : ℤ) - 1),
            List.replicate (tz - (m + 1)) false ++ [true] ++ tail⟩ =
          ⟨.incPush ord, Function.update tapes 2 (tapeOfList (List.replicate m true)),
            Function.update heads 2 ((m : ℤ) - 1),
            List.replicate (tz - m) false ++ [true] ++ tail⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr2, applyAddrOp_push, hrep,
          zi_tapes_upd1]
        refine cfg_mk_eq rfl ?_ ?_ rfl
        · funext s z; by_cases hs : s = 2
          · subst hs; simp only [Function.update_self, hsub]
            exact congrFun (tapeOfList_replicate_erase m) z
          · simp [hs]
        · funext s; by_cases hs : s = 2
          · subst hs; simp
          · simp [hs]
      have hs := Reaches.step zeroInsertSub inp
        ⟨.incPush ord, Function.update tapes 2 (tapeOfList (List.replicate (m + 1) true)),
          Function.update heads 2 (((m + 1 : ℕ) : ℤ) - 1),
          List.replicate (tz - (m + 1)) false ++ [true] ++ tail⟩
      rw [hst] at hs
      exact (hs.trans (ih (by omega))).mono (by omega)
  have hpop' := hpop tz le_rfl; simp only [Nat.sub_self, List.replicate_zero,
    List.nil_append] at hpop'
  have hpush' := hpush tz le_rfl
  simp only [Nat.sub_self, List.replicate_zero, List.nil_append] at hpush'
  exact (((hpop'.trans hflip).trans hset).trans hpush').mono (by omega)

end Papers.toc_v013a004
