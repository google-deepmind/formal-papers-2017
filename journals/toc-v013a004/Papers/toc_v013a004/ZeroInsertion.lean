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
import Papers.toc_v013a004.ZeroInsertionPhases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-Insertion Padding for `PARITY` (Proposition 3.1)

This module completes the `O(log^2 n)`-time random-access Turing machine correctness proof for
**Proposition 3.1** of Murray and Williams (2017), re-exporting all definitions and `PARITY`
invariance theorems from `Papers.«toc-v013a004».ZeroInsertionAux`.

## Main results

* `Papers.«toc-v013a004».proposition_3_1_zero_insertion`: **Proposition 3.1** (`O((w + b) ^ 2)`-time
  `RATM` computing `insertZerosAt x S j`).
* `Papers.«toc-v013a004».proposition_3_1_log_sq`: canonical `O(log^2 (n + p))` specialization.
-/

public section

namespace Papers.toc_v013a004

/-- Single tape-preserving, address-holding step of `zeroInsertSub`. -/
private theorem reaches_zi_hold_step (inp : ℕ → Option Bool) {st st' : ZeroInsertState}
    {T : Fin 8 → ℤ → Option Bool} {h h' : Fin 8 → ℤ} {a : List Bool}
    (hd : zeroInsertSub.done st = none)
    (htr : (zeroInsertSub.trans st (fun t => T t (h t)) a.head?
        (if zeroInsertSub.wantsQuery st then inp (addrVal a) else none)).1 = st' ∧
      (zeroInsertSub.trans st (fun t => T t (h t)) a.head?
        (if zeroInsertSub.wantsQuery st then inp (addrVal a) else none)).2.1 =
        (fun t => T t (h t)) ∧
      (zeroInsertSub.trans st (fun t => T t (h t)) a.head?
        (if zeroInsertSub.wantsQuery st then inp (addrVal a) else none)).2.2.2 = .hold)
    (hmv : ∀ t, moveHead (h t)
      ((zeroInsertSub.trans st (fun t => T t (h t)) a.head?
        (if zeroInsertSub.wantsQuery st then inp (addrVal a) else none)).2.2.1 t) = h' t) :
    Reaches zeroInsertSub inp ⟨st, T, h, a⟩ ⟨st', T, h', a⟩ 1 := by
  have hst : zeroInsertSub.step inp ⟨st, T, h, a⟩ = ⟨st', T, h', a⟩ := by
    rw [RATMSub.step_of_not_done _ _ hd]
    simp only [htr.1, htr.2.1, htr.2.2, applyAddrOp_hold, tape_write_self]
    exact cfg_mk_eq rfl rfl (funext hmv) rfl
  have hs := Reaches.step zeroInsertSub inp ⟨st, T, h, a⟩
  rwa [hst] at hs

/-- Generic `w + 1`-step rewind loop on tape 1 for `zeroInsertSub`. -/
private theorem reaches_zi_rewind (inp : ℕ → Option Bool) {st stNext : ZeroInsertState}
    {T : Fin 8 → ℤ → Option Bool} {h0 : ℤ} {w : ℕ} {hRew : ℕ → Fin 8 → ℤ}
    (hd : zeroInsertSub.done st = none) (hq : zeroInsertSub.wantsQuery st = false)
    (hT1 : T 1 = tapeOfList (List.replicate w true))
    (hh0 : hRew 0 1 = -1) (hhS : ∀ m, hRew (m + 1) 1 = (m : ℤ))
    (h0_tr : T 1 (hRew 0 1) = none →
      (zeroInsertSub.trans st (fun t => T t (hRew 0 t)) none none).1 = stNext ∧
      (zeroInsertSub.trans st (fun t => T t (hRew 0 t)) none none).2.1 =
        (fun t => T t (hRew 0 t)) ∧
      (zeroInsertSub.trans st (fun t => T t (hRew 0 t)) none none).2.2.2 = .hold ∧
      (∀ t, moveHead (hRew 0 t)
        ((zeroInsertSub.trans st (fun t => T t (hRew 0 t)) none none).2.2.1 t) = ziHeads h0 t))
    (hs_tr : ∀ m < w, T 1 (hRew (m + 1) 1) = some true →
      (zeroInsertSub.trans st (fun t => T t (hRew (m + 1) t)) none none).1 = st ∧
      (zeroInsertSub.trans st (fun t => T t (hRew (m + 1) t)) none none).2.1 =
        (fun t => T t (hRew (m + 1) t)) ∧
      (zeroInsertSub.trans st (fun t => T t (hRew (m + 1) t)) none none).2.2.2 = .hold ∧
      (∀ t, moveHead (hRew (m + 1) t)
        ((zeroInsertSub.trans st (fun t => T t (hRew (m + 1) t)) none none).2.2.1 t) = hRew m t)) :
    ∀ r ≤ w, Reaches zeroInsertSub inp ⟨st, T, hRew r, []⟩ ⟨stNext, T, ziHeads h0, []⟩ (r + 1) := by
  intro r hr
  induction r with
  | zero =>
    have hr1 : T 1 (hRew 0 1) = none := by rw [hT1, hh0]; exact tapeOfList_of_neg (by omega)
    obtain ⟨h1, h2, h3, h4⟩ := h0_tr hr1
    exact reaches_zi_hold_step inp hd
      (by simp only [hq, Bool.false_eq_true, ↓reduceIte]; exact ⟨h1, h2, h3⟩)
      (by simp only [hq, Bool.false_eq_true, ↓reduceIte]; exact h4)
  | succ m ih =>
    have hr1 : T 1 (hRew (m + 1) 1) = some true := by
      rw [hT1, hhS m, tapeOfList_ofNat]; simp [show m < w by omega]
    obtain ⟨h1, h2, h3, h4⟩ := hs_tr m (by omega) hr1
    have hs : Reaches zeroInsertSub inp ⟨st, T, hRew (m + 1), []⟩ ⟨st, T, hRew m, []⟩ 1 :=
      reaches_zi_hold_step inp hd
        (by simp only [hq, Bool.false_eq_true, ↓reduceIte]; exact ⟨h1, h2, h3⟩)
        (by simp only [hq, Bool.false_eq_true, ↓reduceIte]; exact h4)
    exact (hs.trans (ih (by omega))).mono (by omega)

/-- Phase 4: compare `S[mid]` against `j` bit-by-bit (`≤ 6 * w + 1` steps), then clear `addr`
and rewind (`2 * w + b + 2` steps). -/
private theorem reaches_cmpS (x : List Bool) {S : List ℕ} {w b lo hi mid j : ℕ} {h0 : ℤ}
    (hmidS : mid < S.length) (hmidW : mid < 2 ^ w) (hSmid : S[mid] < 2 ^ w)
    (hj : j < 2 ^ w) (hwb : w < 2 ^ b) :
    let T := ziTapes w b S.length j lo hi (fixedBits w mid)
    Reaches zeroInsertSub (packedZeroInsertOracle x S w b)
      ⟨.cmpRead .eq, T, ziHeads h0, fixedBits b 0 ++ fixedBits w mid⟩
      ⟨match compare S[mid] j with
        | .eq => .finish (.bit false)
        | .lt => .updLo true
        | .gt => .updHi, T, ziHeads h0, []⟩
      (8 * w + b + 3) := by
  intro T
  let inp := packedZeroInsertOracle x S w b
  let hScan (t : ℕ) : Fin 8 → ℤ :=
    fun s => if s = 0 then h0 else if s = 1 ∨ s = 3 then (t : ℤ) else 0
  have hwalk : ∀ t ≤ w, Reaches zeroInsertSub inp
      ⟨.cmpRead .eq, T, ziHeads h0, fixedBits b 0 ++ fixedBits w mid⟩
      ⟨.cmpRead (cmpMod S[mid] j t), T, hScan t, fixedBits b t ++ fixedBits w mid⟩
      (4 * t + 2 * ∑ r ∈ Finset.range t, trailingOnes r) := by
    intro t ht; induction t with
    | zero =>
      have hh : hScan 0 = ziHeads h0 := by funext s; fin_cases s <;> simp [hScan]
      have hc0 : cmpMod S[mid] j 0 = .eq := by simp [cmpMod_eq] ; omega
      rw [hh, hc0]; exact Reaches.refl zeroInsertSub inp _
    | succ m ih =>
      have hm : m < w := by omega
      have hmb : m < 2 ^ b := lt_trans hm hwb
      have hr1 : T 1 (hScan m 1) = some true := by simp [T, hScan, tapeOfList_ofNat, hm]
      have hr3 : T 3 (hScan m 3) = some (j.testBit m) := by
        simp [T, hScan, tapeOfList_ofNat, hm]
      have haddr : addrVal (fixedBits b m ++ fixedBits w mid) = m + 2 ^ b * mid := by
        rw [addrVal_append, length_fixedBits, addrVal_fixedBits_of_lt hmb,
          addrVal_fixedBits_of_lt hmidW]
      have hlt_tot : m + 2 ^ b * mid < 2 ^ (w + b) := by
        rw [pow_add]
        have h1 : 2 ^ b * mid + 2 ^ b = 2 ^ b * (mid + 1) := by ring
        have h2 : 2 ^ b * (mid + 1) ≤ 2 ^ b * 2 ^ w := Nat.mul_le_mul_left _ (by omega)
        have h3 : 2 ^ b * 2 ^ w = 2 ^ w * 2 ^ b := Nat.mul_comm _ _
        omega
      have hq : inp (addrVal (fixedBits b m ++ fixedBits w mid)) = some (S[mid].testBit m) := by
        rw [haddr]
        simp only [inp, packedZeroInsertOracle_eq, hlt_tot, ↓reduceIte]
        have hdiv : (m + 2 ^ b * mid) / 2 ^ b = mid := by
          rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos b), Nat.div_eq_of_lt hmb, zero_add]
        have hmod : (m + 2 ^ b * mid) % 2 ^ b = m := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmb]
        simp [hdiv, hmod, hmidS]
      have hstep_read : zeroInsertSub.step inp
          ⟨.cmpRead (cmpMod S[mid] j m), T, hScan m, fixedBits b m ++ fixedBits w mid⟩ =
          ⟨.incPop (cmpMod S[mid] j (m + 1)), T, hScan (m + 1),
            fixedBits b m ++ fixedBits w mid⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, ↓reduceIte, hq, hr1, hr3,
          Option.getD_some, cmpMod_succ,
          applyAddrOp_hold, tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext s; fin_cases s <;> simp [hScan]
      have hs := Reaches.step zeroInsertSub inp
        ⟨.cmpRead (cmpMod S[mid] j m), T, hScan m, fixedBits b m ++ fixedBits w mid⟩
      rw [hstep_read] at hs
      have hinc := reaches_incAddr inp (cmpMod S[mid] j (m + 1)) (tapes := T) (heads :=
        hScan (m + 1)) (b := b) (t := m)
        rfl rfl (by omega) (fixedBits w mid)
      have hsum : ∑ r ∈ Finset.range (m + 1), trailingOnes r =
          (∑ r ∈ Finset.range m, trailingOnes r) + trailingOnes m := Finset.sum_range_succ _ _
      exact ((ih (by omega)).trans (hs.trans hinc)).mono (by omega)
  set ord := compare S[mid] j
  have hord : cmpMod S[mid] j w = ord := by
    simp [cmpMod_eq, ord, Nat.mod_eq_of_lt hSmid, Nat.mod_eq_of_lt hj]
  let hRew (r : ℕ) : Fin 8 → ℤ :=
    fun s => if s = 0 then h0 else if s = 1 ∨ s = 3 then (r : ℤ) - 1 else 0
  have hwalk_end : Reaches zeroInsertSub inp
      ⟨.cmpRead ord, T, hScan w, fixedBits b w ++ fixedBits w mid⟩
      ⟨.clrAddr ord, T, hRew w, fixedBits b w ++ fixedBits w mid⟩ 1 := by
    have hr1 : T 1 (hScan w 1) = none := by
      have hh1 : hScan w 1 = (w : ℤ) := by simp [hScan]
      rw [hh1]; exact tapeOfList_of_ge (by simp)
    exact reaches_zi_hold_step inp rfl (by simp [zeroInsertSub_trans, hr1])
      (fun s => by simp only [zeroInsertSub_trans, hr1]; fin_cases s <;> simp [hScan, hRew])
  have hclr : ∀ l : List Bool, Reaches zeroInsertSub inp
      ⟨.clrAddr ord, T, hRew w, l⟩ ⟨.rewCmp ord, T, hRew w, []⟩ (l.length + 1) := by
    intro l; induction l with
    | nil =>
      have hst : zeroInsertSub.step inp ⟨.clrAddr ord, T, hRew w, []⟩ =
          ⟨.rewCmp ord, T, hRew w, []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, List.head?_nil, applyAddrOp_hold,
          tape_write_self]
        exact cfg_mk_eq rfl rfl (by funext s; simp) rfl
      have hs := Reaches.step zeroInsertSub inp ⟨.clrAddr ord, T, hRew w, []⟩
      simpa using (by rwa [hst] at hs)
    | cons a tl ih =>
      have hst : zeroInsertSub.step inp ⟨.clrAddr ord, T, hRew w, a :: tl⟩ =
          ⟨.clrAddr ord, T, hRew w, tl⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, List.head?_cons,
          applyAddrOp_pop_cons,
          tape_write_self]
        exact cfg_mk_eq rfl rfl (by funext s; simp) rfl
      have hs := Reaches.step zeroInsertSub inp ⟨.clrAddr ord, T, hRew w, a :: tl⟩
      rw [hst] at hs
      exact (hs.trans ih).mono (by simp; omega)
  let cmpNext : Ordering → ZeroInsertState := fun o =>
    match o with | .eq => .finish (.bit false) | .lt => .updLo true | .gt => .updHi
  have hrew : ∀ r ≤ w, Reaches zeroInsertSub inp ⟨.rewCmp ord, T, hRew r, []⟩
      ⟨cmpNext ord, T, ziHeads h0, []⟩ (r + 1) :=
    reaches_zi_rewind inp rfl rfl (by simp [T]) (by simp [hRew]) (fun m => by simp [hRew])
      (fun hr1 => by
        cases ord <;>
          (simp only [zeroInsertSub_trans, hr1, cmpNext]
           exact ⟨trivial, trivial, trivial, fun s => by fin_cases s <;> simp [hRew]⟩))
      (fun _ _ hr1 => by
        simp only [zeroInsertSub_trans, hr1]
        exact ⟨trivial, trivial, trivial, fun s => by fin_cases s <;> simp [hRew]⟩)
  have hw_step := hwalk w le_rfl; rw [hord] at hw_step
  have htsum := sum_trailingOnes_le w
  have hlen : (fixedBits b w ++ fixedBits w mid).length = b + w := by simp
  exact (((hw_step.trans hwalk_end).trans (hclr _)).trans (hrew w le_rfl)).mono
    (by rw [hlen]; omega)

/-- Phase 5a: update `lo := mid + 1` (`2 * w + 2` steps). -/
private theorem reaches_updLo (inp : ℕ → Option Bool) {w b p j lo hi mid : ℕ} {h0 : ℤ} :
    Reaches zeroInsertSub inp
      ⟨.updLo true, ziTapes w b p j lo hi (fixedBits w mid), ziHeads h0, []⟩
      ⟨.cmpLoHi false, ziTapes w b p j (mid + 1) hi (fixedBits w mid), ziHeads h0, []⟩
      (2 * w + 2) := by
  set T0 := ziTapes w b p j lo hi (fixedBits w mid)
  let tU (r : ℕ) : Fin 8 → ℤ → Option Bool :=
    Function.update T0 4 (overwriteTape (fixedBits w lo) ((fixedBits w (mid + 1)).take r))
  let hU (r : ℕ) : Fin 8 → ℤ :=
    fun s => if s = 0 then h0 else if s = 1 ∨ s = 4 ∨ s = 6 then (r : ℤ) else 0
  have h1 : ∀ r ≤ w, Reaches zeroInsertSub inp ⟨.updLo true, T0, ziHeads h0, []⟩
      ⟨.updLo (incCarry mid r), tU r, hU r, []⟩ r := by
    intro r hr; induction r with
    | zero =>
      have ht : tU 0 = T0 := by
        funext s z; fin_cases s <;> simp [tU, overwriteTape_nil, T0]
      have hh : hU 0 = ziHeads h0 := by funext s; fin_cases s <;> simp [hU]
      rw [ht, hh]; simpa [incCarry_eq] using Reaches.refl zeroInsertSub inp _
    | succ m ih =>
      have hm : m < w := by omega
      have hr1 : tU m 1 (hU m 1) = some true := by simp [tU, T0, hU, tapeOfList_ofNat, hm]
      have hr6 : tU m 6 (hU m 6) = some (mid.testBit m) := by
        simp [tU, T0, hU, tapeOfList_ofNat, hm]
      have hinc := incCarry_step mid m
      have hupd4 : (fun z => if z = (m : ℤ) then some ((mid + 1).testBit m)
            else overwriteTape (fixedBits w lo) ((fixedBits w (mid + 1)).take m) z) =
          overwriteTape (fixedBits w lo) ((fixedBits w (mid + 1)).take (m + 1)) := by
        have hlen : ((fixedBits w (mid + 1)).take m).length = m := by simp; omega
        have hu := overwriteTape_update (fixedBits w lo) ((fixedBits w (mid + 1)).take m)
          ((mid + 1).testBit m)
        rw [hlen] at hu
        have htk : (fixedBits w (mid + 1)).take (m + 1) =
            (fixedBits w (mid + 1)).take m ++ [(mid + 1).testBit m] := by
          rw [list_eq_take_append_singleton (fixedBits w (mid + 1)) (k := m) (by simp [hm])]
          congr 2; simp [fixedBits_eq_ofFn]
        rwa [← htk] at hu
      have hst : zeroInsertSub.step inp ⟨.updLo (incCarry mid m), tU m, hU m, []⟩ =
          ⟨.updLo (incCarry mid (m + 1)), tU (m + 1), hU (m + 1), []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr1, hr6, Option.getD_some,
          ← hinc.1, ← hinc.2, applyAddrOp_hold, zi_tapes_upd1]
        refine cfg_mk_eq rfl ?_ ?_ rfl
        · funext s z; fin_cases s <;> simp [tU, hU, hupd4]
        · funext s; fin_cases s <;> simp [hU]
      have hs := Reaches.step zeroInsertSub inp ⟨.updLo (incCarry mid m), tU m, hU m, []⟩
      rw [hst] at hs
      exact (ih (by omega)).trans hs
  set T1 := ziTapes w b p j (mid + 1) hi (fixedBits w mid)
  have htUw : tU w = T1 := by
    have heq := overwriteTape_eq_tapeOfList (old := fixedBits w lo) (pref := fixedBits w (mid + 1))
      (by simp)
    have htk : (fixedBits w (mid + 1)).take w = fixedBits w (mid + 1) :=
      List.take_of_length_le (by simp)
    funext s z; fin_cases s <;> simp [tU, T0, T1, htk, heq]
  let hRew (r : ℕ) : Fin 8 → ℤ :=
    fun s => if s = 0 then h0 else if s = 1 ∨ s = 4 ∨ s = 6 then (r : ℤ) - 1 else 0
  have h1_end : Reaches zeroInsertSub inp ⟨.updLo (incCarry mid w), T1, hU w, []⟩
      ⟨.rewUpdLo, T1, hRew w, []⟩ 1 := by
    have hr1 : T1 1 (hU w 1) = none := by
      have hh1 : hU w 1 = (w : ℤ) := by simp [hU]
      rw [hh1]; exact tapeOfList_of_ge (by simp)
    exact reaches_zi_hold_step inp rfl (by simp [zeroInsertSub_trans, hr1])
      (fun s => by simp only [zeroInsertSub_trans, hr1]; fin_cases s <;> simp [hU, hRew])
  have h2 : ∀ r ≤ w, Reaches zeroInsertSub inp ⟨.rewUpdLo, T1, hRew r, []⟩
      ⟨.cmpLoHi false, T1, ziHeads h0, []⟩ (r + 1) :=
    reaches_zi_rewind inp rfl rfl (by simp [T1]) (by simp [hRew]) (fun m => by simp [hRew])
      (fun hr1 => by
        simp only [zeroInsertSub_trans, hr1]
        exact ⟨trivial, trivial, trivial, fun s => by fin_cases s <;> simp [hRew]⟩)
      (fun _ _ hr1 => by
        simp only [zeroInsertSub_trans, hr1]
        exact ⟨trivial, trivial, trivial, fun s => by fin_cases s <;> simp [hRew]⟩)
  have h1' := h1 w le_rfl; rw [htUw] at h1'
  exact ((h1'.trans h1_end).trans (h2 w le_rfl)).mono (by omega)

/-- Phase 5b: update `hi := mid` (`2 * w + 2` steps). -/
private theorem reaches_updHi (inp : ℕ → Option Bool) {w b p j lo hi mid : ℕ} {h0 : ℤ} :
    Reaches zeroInsertSub inp
      ⟨.updHi, ziTapes w b p j lo hi (fixedBits w mid), ziHeads h0, []⟩
      ⟨.cmpLoHi false, ziTapes w b p j lo mid (fixedBits w mid), ziHeads h0, []⟩
      (2 * w + 2) := by
  set T0 := ziTapes w b p j lo hi (fixedBits w mid)
  let tU (r : ℕ) : Fin 8 → ℤ → Option Bool :=
    Function.update T0 5 (overwriteTape (fixedBits w hi) ((fixedBits w mid).take r))
  let hU (r : ℕ) : Fin 8 → ℤ :=
    fun s => if s = 0 then h0 else if s = 1 ∨ s = 5 ∨ s = 6 then (r : ℤ) else 0
  have h1 : ∀ r ≤ w, Reaches zeroInsertSub inp ⟨.updHi, T0, ziHeads h0, []⟩
      ⟨.updHi, tU r, hU r, []⟩ r := by
    intro r hr; induction r with
    | zero =>
      have ht : tU 0 = T0 := by
        funext s z; fin_cases s <;> simp [tU, overwriteTape_nil, T0]
      have hh : hU 0 = ziHeads h0 := by funext s; fin_cases s <;> simp [hU]
      rw [ht, hh]; exact Reaches.refl _ _ _
    | succ m ih =>
      have hm : m < w := by omega
      have hr1 : tU m 1 (hU m 1) = some true := by simp [tU, T0, hU, tapeOfList_ofNat, hm]
      have hr6 : tU m 6 (hU m 6) = some (mid.testBit m) := by
        simp [tU, T0, hU, tapeOfList_ofNat, hm]
      have hupd5 : (fun z => if z = (m : ℤ) then some (mid.testBit m)
            else overwriteTape (fixedBits w hi) ((fixedBits w mid).take m) z) =
          overwriteTape (fixedBits w hi) ((fixedBits w mid).take (m + 1)) := by
        have hlen : ((fixedBits w mid).take m).length = m := by simp; omega
        have hu := overwriteTape_update (fixedBits w hi) ((fixedBits w mid).take m) (mid.testBit m)
        rw [hlen] at hu
        have htk : (fixedBits w mid).take (m + 1) =
            (fixedBits w mid).take m ++ [mid.testBit m] := by
          rw [list_eq_take_append_singleton (fixedBits w mid) (k := m) (by simp [hm])]
          congr 2; simp [fixedBits_eq_ofFn]
        rwa [← htk] at hu
      have hst : zeroInsertSub.step inp ⟨.updHi, tU m, hU m, []⟩ =
          ⟨.updHi, tU (m + 1), hU (m + 1), []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr1, hr6, applyAddrOp_hold,
          zi_tapes_upd1]
        refine cfg_mk_eq rfl ?_ ?_ rfl
        · funext s z; fin_cases s <;> simp [tU, hU, hupd5]
        · funext s; fin_cases s <;> simp [hU]
      have hs := Reaches.step zeroInsertSub inp ⟨.updHi, tU m, hU m, []⟩
      rw [hst] at hs
      exact (ih (by omega)).trans hs
  set T1 := ziTapes w b p j lo mid (fixedBits w mid)
  have htUw : tU w = T1 := by
    have heq := overwriteTape_eq_tapeOfList (old := fixedBits w hi) (pref := fixedBits w mid)
      (by simp)
    have htk : (fixedBits w mid).take w = fixedBits w mid := List.take_of_length_le (by simp)
    funext s z; fin_cases s <;> simp [tU, T0, T1, htk, heq]
  let hRew (r : ℕ) : Fin 8 → ℤ :=
    fun s => if s = 0 then h0 else if s = 1 ∨ s = 5 ∨ s = 6 then (r : ℤ) - 1 else 0
  have h1_end : Reaches zeroInsertSub inp ⟨.updHi, T1, hU w, []⟩
      ⟨.rewUpdHi, T1, hRew w, []⟩ 1 := by
    have hr1 : T1 1 (hU w 1) = none := by
      have hh1 : hU w 1 = (w : ℤ) := by simp [hU]
      rw [hh1]; exact tapeOfList_of_ge (by simp)
    exact reaches_zi_hold_step inp rfl (by simp [zeroInsertSub_trans, hr1])
      (fun s => by simp only [zeroInsertSub_trans, hr1]; fin_cases s <;> simp [hU, hRew])
  have h2 : ∀ r ≤ w, Reaches zeroInsertSub inp ⟨.rewUpdHi, T1, hRew r, []⟩
      ⟨.cmpLoHi false, T1, ziHeads h0, []⟩ (r + 1) :=
    reaches_zi_rewind inp rfl rfl (by simp [T1]) (by simp [hRew]) (fun m => by simp [hRew])
      (fun hr1 => by
        simp only [zeroInsertSub_trans, hr1]
        exact ⟨trivial, trivial, trivial, fun s => by fin_cases s <;> simp [hRew]⟩)
      (fun _ _ hr1 => by
        simp only [zeroInsertSub_trans, hr1]
        exact ⟨trivial, trivial, trivial, fun s => by fin_cases s <;> simp [hRew]⟩)
  have h1' := h1 w le_rfl; rw [htUw] at h1'
  exact ((h1'.trans h1_end).trans (h2 w le_rfl)).mono (by omega)

/-- Phase 6: compute `j - lo`, build address `2 ^ (w + b) + (j - lo)`, and query `x[j - lo]`
(`2 * w + b + 4` steps). -/
private theorem reaches_sub_query (x : List Bool) {S : List ℕ} {w b lo hi j : ℕ} {l6 : List Bool}
    {h0 : ℤ} (hloj : lo ≤ j) (hj : j < 2 ^ w) (hl6 : l6.length ≤ w) :
    ∃ t' h' a', Reaches zeroInsertSub (packedZeroInsertOracle x S w b)
      ⟨.subJLo false, ziTapes w b S.length j lo hi l6, ziHeads h0, []⟩
      ⟨.finish (.bit (x.getD (j - lo) false)), t', h', a'⟩
      (2 * w + b + 4) := by
  set inp := packedZeroInsertOracle x S w b
  set T0 := ziTapes w b S.length j lo hi l6
  let tS (r : ℕ) : Fin 8 → ℤ → Option Bool :=
    Function.update T0 6 (overwriteTape l6 ((fixedBits w (j - lo)).take r))
  let hS (r : ℕ) : Fin 8 → ℤ :=
    fun s => if s = 0 then h0 else if s = 1 ∨ s = 3 ∨ s = 4 ∨ s = 6 then (r : ℤ) else 0
  have h1 : ∀ r ≤ w, Reaches zeroInsertSub inp ⟨.subJLo false, T0, ziHeads h0, []⟩
      ⟨.subJLo (subBorrow j lo r), tS r, hS r, []⟩ r := by
    intro r hr; induction r with
    | zero =>
      have ht : tS 0 = T0 := by
        funext s z; fin_cases s <;> simp [tS, overwriteTape_nil, T0]
      have hh : hS 0 = ziHeads h0 := by funext s; fin_cases s <;> simp [hS]
      have hs0 : subBorrow j lo 0 = false := by simp [subBorrow_eq] ; omega
      rw [ht, hh, hs0]; exact Reaches.refl zeroInsertSub inp _
    | succ m ih =>
      have hm : m < w := by omega
      have hr1 : tS m 1 (hS m 1) = some true := by simp [tS, T0, hS, tapeOfList_ofNat, hm]
      have hr3 : tS m 3 (hS m 3) = some (j.testBit m) := by
        simp [tS, T0, hS, tapeOfList_ofNat, hm]
      have hr4 : tS m 4 (hS m 4) = some (lo.testBit m) := by
        simp [tS, T0, hS, tapeOfList_ofNat, hm]
      have hsub := subBorrow_step hloj m
      have hupd6 : (fun z => if z = (m : ℤ) then some ((j - lo).testBit m)
            else overwriteTape l6 ((fixedBits w (j - lo)).take m) z) =
          overwriteTape l6 ((fixedBits w (j - lo)).take (m + 1)) := by
        have hlen : ((fixedBits w (j - lo)).take m).length = m := by simp; omega
        have hu := overwriteTape_update l6 ((fixedBits w (j - lo)).take m) ((j - lo).testBit m)
        rw [hlen] at hu
        have htk : (fixedBits w (j - lo)).take (m + 1) =
            (fixedBits w (j - lo)).take m ++ [(j - lo).testBit m] := by
          rw [list_eq_take_append_singleton (fixedBits w (j - lo)) (k := m) (by simp [hm])]
          congr 2; simp [fixedBits_eq_ofFn]
        rwa [← htk] at hu
      have hst : zeroInsertSub.step inp ⟨.subJLo (subBorrow j lo m), tS m, hS m, []⟩ =
          ⟨.subJLo (subBorrow j lo (m + 1)), tS (m + 1), hS (m + 1), []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr1, hr3, hr4, Option.getD_some,
          ← hsub.1, ← hsub.2,
          applyAddrOp_hold, zi_tapes_upd1]
        refine cfg_mk_eq rfl ?_ ?_ rfl
        · funext s z; fin_cases s <;> simp [tS, hS, hupd6]
        · funext s; fin_cases s <;> simp [hS]
      have hs := Reaches.step zeroInsertSub inp ⟨.subJLo (subBorrow j lo m), tS m, hS m, []⟩
      rw [hst] at hs
      exact (ih (by omega)).trans hs
  set T1 := ziTapes w b S.length j lo hi (fixedBits w (j - lo))
  have htSw : tS w = T1 := by
    have heq := overwriteTape_eq_tapeOfList (old := l6) (pref := fixedBits w (j - lo))
      (by simp [hl6])
    have htk : (fixedBits w (j - lo)).take w = fixedBits w (j - lo) :=
      List.take_of_length_le (by simp)
    funext s z; fin_cases s <;> simp [tS, T0, T1, htk, heq]
  let hPB (r : ℕ) : Fin 8 → ℤ :=
    fun s => if s = 0 then h0
      else if s = 1 ∨ s = 3 ∨ s = 4 ∨ s = 6 then (w : ℤ) - 1
      else if s = 7 then (r : ℤ) else 0
  have h1_end : Reaches zeroInsertSub inp ⟨.subJLo (subBorrow j lo w), T1, hS w, []⟩
      ⟨.pushXBZeros, T1, hPB 0, [true]⟩ 1 := by
    have hr1 : T1 1 (hS w 1) = none := by
      have hh1 : hS w 1 = (w : ℤ) := by simp [hS]
      rw [hh1]; exact tapeOfList_of_ge (by simp)
    have hst : zeroInsertSub.step inp ⟨.subJLo (subBorrow j lo w), T1, hS w, []⟩ =
        ⟨.pushXBZeros, T1, hPB 0, [true]⟩ := by
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr1, applyAddrOp_push,
        tape_write_self]
      refine cfg_mk_eq rfl rfl ?_ rfl
      funext s; fin_cases s <;> simp [hS, hPB]
    have hs := Reaches.step zeroInsertSub inp ⟨.subJLo (subBorrow j lo w), T1, hS w, []⟩
    rwa [hst] at hs
  have h2 : ∀ r ≤ b, Reaches zeroInsertSub inp ⟨.pushXBZeros, T1, hPB 0, [true]⟩
      ⟨.pushXBZeros, T1, hPB r, List.replicate r false ++ [true]⟩ r := by
    intro r hr; induction r with
    | zero => simpa using Reaches.refl zeroInsertSub inp _
    | succ m ih =>
      have hm : m < b := by omega
      have hr7 : T1 7 (hPB m 7) = some true := by simp [T1, hPB, tapeOfList_ofNat, hm]
      have hst : zeroInsertSub.step inp ⟨.pushXBZeros, T1, hPB m, List.replicate m false ++ [true]⟩
          = ⟨.pushXBZeros, T1, hPB (m + 1), List.replicate (m + 1) false ++ [true]⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr7, applyAddrOp_push,
          tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ (by simp [List.replicate_succ])
        funext s; fin_cases s <;> simp [hPB]
      have hs := Reaches.step zeroInsertSub inp
        ⟨.pushXBZeros, T1, hPB m, List.replicate m false ++ [true]⟩
      rw [hst] at hs
      exact (ih (by omega)).trans hs
  let hPX (r : ℕ) : Fin 8 → ℤ :=
    fun s => if s = 0 then h0
      else if s = 1 ∨ s = 3 ∨ s = 4 ∨ s = 6 then (r : ℤ) - 1
      else if s = 7 then (b : ℤ) else 0
  have h2_end : Reaches zeroInsertSub inp
      ⟨.pushXBZeros, T1, hPB b, List.replicate b false ++ [true]⟩
      ⟨.pushXBits, T1, hPX w, List.replicate b false ++ [true]⟩ 1 := by
    have hr7 : T1 7 (hPB b 7) = none := by
      have hh7 : hPB b 7 = (b : ℤ) := by simp [hPB]
      rw [hh7]; exact tapeOfList_of_ge (by simp)
    have hst : zeroInsertSub.step inp ⟨.pushXBZeros, T1, hPB b, List.replicate b false ++ [true]⟩
        = ⟨.pushXBits, T1, hPX w, List.replicate b false ++ [true]⟩ := by
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr7, applyAddrOp_hold,
        tape_write_self]
      refine cfg_mk_eq rfl rfl ?_ rfl
      funext s; fin_cases s <;> simp [hPB, hPX]
    have hs := Reaches.step zeroInsertSub inp
      ⟨.pushXBZeros, T1, hPB b, List.replicate b false ++ [true]⟩
    rwa [hst] at hs
  set tailB := List.replicate b false ++ [true]
  have h3 : ∀ r ≤ w, Reaches zeroInsertSub inp
      ⟨.pushXBits, T1, hPX r, (fixedBits w (j - lo)).drop r ++ tailB⟩
      ⟨.queryX, T1, hPX 0, fixedBits w (j - lo) ++ tailB⟩ (r + 1) := by
    intro r hr; induction r with
    | zero =>
      have hr1 : T1 1 (hPX 0 1) = none := by
        have hh1 : hPX 0 1 = -1 := by simp [hPX]
        rw [hh1]; exact tapeOfList_of_neg (by omega)
      have hst : zeroInsertSub.step inp ⟨.pushXBits, T1, hPX 0, fixedBits w (j - lo) ++ tailB⟩ =
          ⟨.queryX, T1, hPX 0, fixedBits w (j - lo) ++ tailB⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr1, applyAddrOp_hold,
          tape_write_self]
        exact cfg_mk_eq rfl rfl (by funext s; simp) rfl
      have hs := Reaches.step zeroInsertSub inp
        ⟨.pushXBits, T1, hPX 0, fixedBits w (j - lo) ++ tailB⟩
      simpa using (by rwa [hst] at hs)
    | succ m ih =>
      have hm : m < w := by omega
      have hr1 : T1 1 (hPX (m + 1) 1) = some true := by
        have hh1 : hPX (m + 1) 1 = (m : ℤ) := by simp [hPX]
        rw [hh1]; change tapeOfList (List.replicate w true) (m : ℤ) = some true
        rw [tapeOfList_ofNat]; simp [hm]
      have hr6 : T1 6 (hPX (m + 1) 6) = some ((j - lo).testBit m) := by
        have hh6 : hPX (m + 1) 6 = (m : ℤ) := by simp [hPX]
        rw [hh6]; change tapeOfList (fixedBits w (j - lo)) (m : ℤ) = some ((j - lo).testBit m)
        rw [tapeOfList_ofNat]; simp [hm]
      have hcons : (j - lo).testBit m :: ((fixedBits w (j - lo)).drop (m + 1) ++ tailB) =
          (fixedBits w (j - lo)).drop m ++ tailB := by
        have hlt : m < (fixedBits w (j - lo)).length := by rw [length_fixedBits]; exact hm
        rw [← List.cons_append, List.drop_eq_getElem_cons hlt]
        simp
      have hst : zeroInsertSub.step inp
          ⟨.pushXBits, T1, hPX (m + 1), (fixedBits w (j - lo)).drop (m + 1) ++ tailB⟩ =
          ⟨.pushXBits, T1, hPX m, (fixedBits w (j - lo)).drop m ++ tailB⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, hr1, hr6, Option.getD_some,
          applyAddrOp_push, hcons,
          tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext s; fin_cases s <;> simp [hPX]
      have hs := Reaches.step zeroInsertSub inp
        ⟨.pushXBits, T1, hPX (m + 1), (fixedBits w (j - lo)).drop (m + 1) ++ tailB⟩
      rw [hst] at hs
      exact (hs.trans (ih (by omega))).mono (by omega)
  have haddr : addrVal (fixedBits w (j - lo) ++ tailB) = (j - lo) + 2 ^ (w + b) := by
    rw [addrVal_append, length_fixedBits, addrVal_fixedBits_of_lt (by omega),
      show tailB = List.replicate b false ++ [true] from rfl, addrVal_append, List.length_replicate,
      addrVal_replicate_false, zero_add, show addrVal [true] = 1 from rfl, mul_one, pow_add]
  have hq : inp (addrVal (fixedBits w (j - lo) ++ tailB)) = x[j - lo]? := by
    rw [haddr]
    simp [inp, packedZeroInsertOracle_eq]
  have hfin : Reaches zeroInsertSub inp ⟨.queryX, T1, hPX 0, fixedBits w (j - lo) ++ tailB⟩
      ⟨.finish (.bit (x.getD (j - lo) false)), T1, hPX 0, fixedBits w (j - lo) ++ tailB⟩ 1 := by
    have hst : zeroInsertSub.step inp ⟨.queryX, T1, hPX 0, fixedBits w (j - lo) ++ tailB⟩ =
        ⟨.finish (.bit (x.getD (j - lo) false)), T1, hPX 0, fixedBits w (j - lo) ++ tailB⟩ := by
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [zeroInsertSub_wantsQuery, zeroInsertSub_trans, ↓reduceIte, hq,
        ← List.getD_eq_getElem?_getD, applyAddrOp_hold, tape_write_self]
      exact cfg_mk_eq rfl rfl (by funext s; simp) rfl
    have hs := Reaches.step zeroInsertSub inp ⟨.queryX, T1, hPX 0, fixedBits w (j - lo) ++ tailB⟩
    rwa [hst] at hs
  have h1' := h1 w le_rfl; rw [htSw] at h1'
  have h3' := h3 w le_rfl; rw [List.drop_of_length_le (by simp), List.nil_append] at h3'
  exact ⟨T1, hPX 0, fixedBits w (j - lo) ++ tailB,
    ((((h1'.trans h1_end).trans (h2 b le_rfl)).trans h2_end).trans (h3'.trans hfin)).mono
      (by omega)⟩

/-! ### Binary search correctness and Proposition 3.1 -/

private theorem countP_lt_of_partition {S : List ℕ} (hsort : S.Pairwise (· < ·)) {lo j : ℕ}
    (hlo : lo ≤ S.length)
    (hlt : ∀ i (hi : i < S.length), i < lo → S[i] < j)
    (hgt : ∀ i (hi : i < S.length), lo ≤ i → j < S[i]) :
    j ∉ S ∧ S.countP (· < j) = lo ∧ lo ≤ j := by
  have hnotmem : j ∉ S := by
    intro hmem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    by_cases h : i < lo
    · exact Nat.lt_irrefl _ (hlt i hi h)
    · exact Nat.lt_irrefl _ (hgt i hi (by omega))
  have hcnt : S.countP (· < j) = lo := by
    have htake : (S.take lo).countP (· < j) = lo := by
      rw [List.countP_eq_length.2]
      · simp [hlo]
      · intro a ha
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
        have hilt : i < lo := by simp [List.length_take] at hi; omega
        have his : i < S.length := by omega
        simp only [List.getElem_take, decide_eq_true_eq]
        exact hlt i his hilt
    have hdrop : (S.drop lo).countP (· < j) = 0 := by
      rw [List.countP_eq_zero]
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have his : lo + i < S.length := by simp [List.length_drop] at hi; omega
      simp only [List.getElem_drop, decide_eq_true_eq, not_lt]
      exact (hgt (lo + i) his (by omega)).le
    rw [← List.take_append_drop lo S, List.countP_append, htake, hdrop, add_zero]
  have hloj : lo ≤ j := by
    rcases lo with _ | m
    · exact Nat.zero_le _
    · have hmono : ∀ a (ha : a < S.length), a ≤ S[a] := by
        intro a; induction a with
        | zero => intro _; exact Nat.zero_le _
        | succ k ih =>
          intro hk
          have hlt' : S[k] < S[k + 1] :=
            (List.pairwise_iff_getElem.1 hsort) k (k + 1) (by omega) hk (by omega)
          have := ih (by omega)
          omega
      have h1 := hmono m (by omega)
      have h2 := hlt m (by omega) (by omega)
      omega
  exact ⟨hnotmem, hcnt, hloj⟩

/-- **Proposition 3.1** (Murray and Williams, Section 3): for any binary string `x`, strictly sorted
list `S` of prescribed zero positions, and bit-widths `w, b ≥ 1` with `S.length < 2 ^ w`,
`w < 2 ^ b`, `j < 2 ^ w`, and every `a ∈ S` satisfying `a < 2 ^ w`, the fixed 8-tape `RATM`
`zeroInsertMachine` computes `insertZerosAt x S j` in at most `25 * (w + b) ^ 2 + 25` steps. -/
theorem proposition_3_1_zero_insertion (x : List Bool) {S : List ℕ} (hsort : S.Pairwise (· < ·))
    {w b j : ℕ} (hw : 1 ≤ w) (hb : 1 ≤ b) (hp : S.length < 2 ^ w) (hwb : w < 2 ^ b)
    (hj : j < 2 ^ w) (hS : ∀ a ∈ S, a < 2 ^ w) :
    zeroInsertMachine.halt
      (zeroInsertMachine.run (packedZeroInsertOracle x S w b) (zeroInsertAux w b S.length j)
        (25 * (w + b) ^ 2 + 25)).state =
      some (.bit (insertZerosAt x S j)) := by
  set inp := packedZeroInsertOracle x S w b
  have hloop : ∀ rem lo hi (l6 : List Bool),
      lo ≤ hi → hi ≤ S.length → hi - lo < 2 ^ rem → l6.length ≤ w →
      (∀ i (h : i < S.length), i < lo → S[i] < j) →
      (∀ i (h : i < S.length), hi ≤ i → j < S[i]) →
      ∃ t' h' a', Reaches zeroInsertSub inp
        ⟨.cmpLoHi false, ziTapes w b S.length j lo hi l6, ziHeads ((3 * w + b + 2 : ℕ) : ℤ), []⟩
        ⟨.finish (.bit (insertZerosAt x S j)), t', h', a'⟩
        (rem * (14 * w + 3 * b + 11) + (4 * w + b + 6)) := by
    intro rem; induction rem with
    | zero =>
      intro lo hi l6 hle hhi hdiff hl6 hlt hgt
      have heq : lo = hi := by simp at hdiff; omega
      subst heq
      obtain ⟨hnotmem, hcnt, hloj⟩ := countP_lt_of_partition hsort hhi hlt hgt
      have hcmp := reaches_cmpLoHi inp (w := w) (b := b) (p := S.length) (j := j)
        (lo := lo) (hi := lo) (l6 := l6) (h0 := ((3 * w + b + 2 : ℕ) : ℤ)) (by omega) (by omega)
      simp only [↓reduceIte] at hcmp
      obtain ⟨t', h', a', hsub⟩ := reaches_sub_query x (S := S) (w := w) (b := b) (lo := lo)
        (hi := lo) (j := j) (l6 := l6) (h0 := ((3 * w + b + 2 : ℕ) : ℤ)) hloj hj hl6
      have hres : insertZerosAt x S j = x.getD (j - lo) false := by
        simp [insertZerosAt_eq, hnotmem, hcnt]
      rw [hres]
      exact ⟨t', h', a', (hcmp.trans hsub).mono (by omega)⟩
    | succ m ih =>
      intro lo hi l6 hle hhi hdiff hl6 hlt hgt
      by_cases heq : lo = hi
      · subst heq
        obtain ⟨hnotmem, hcnt, hloj⟩ := countP_lt_of_partition hsort hhi hlt hgt
        have hcmp := reaches_cmpLoHi inp (w := w) (b := b) (p := S.length) (j := j)
          (lo := lo) (hi := lo) (l6 := l6) (h0 := ((3 * w + b + 2 : ℕ) : ℤ)) (by omega) (by omega)
        simp only [↓reduceIte] at hcmp
        obtain ⟨t', h', a', hsub⟩ := reaches_sub_query x (S := S) (w := w) (b := b) (lo := lo)
          (hi := lo) (j := j) (l6 := l6) (h0 := ((3 * w + b + 2 : ℕ) : ℤ)) hloj hj hl6
        have hres : insertZerosAt x S j = x.getD (j - lo) false := by
          simp [insertZerosAt_eq, hnotmem, hcnt]
        rw [hres]
        exact ⟨t', h', a', (hcmp.trans hsub).mono (by omega)⟩
      · have hcmp := reaches_cmpLoHi inp (w := w) (b := b) (p := S.length) (j := j)
          (lo := lo) (hi := hi) (l6 := l6) (h0 := ((3 * w + b + 2 : ℕ) : ℤ)) (by omega) (by omega)
        simp only [heq, ↓reduceIte] at hcmp
        have hmid_step := reaches_addMid_push inp (w := w) (b := b) (p := S.length) (j := j)
          (lo := lo) (hi := hi) (l6 := l6) (h0 := ((3 * w + b + 2 : ℕ) : ℤ)) hw (by omega)
          (by omega) hl6
        set mid := (lo + hi) / 2
        have hmid_ge : lo ≤ mid := by omega
        have hmid_lt : mid < hi := by omega
        have hmidS : mid < S.length := by omega
        have hSmid : S[mid] < 2 ^ w := hS S[mid] (List.getElem_mem hmidS)
        have hcmpS := reaches_cmpS x (S := S) (w := w) (b := b) (lo := lo) (hi := hi) (mid := mid)
          (j := j) (h0 := ((3 * w + b + 2 : ℕ) : ℤ)) hmidS (by omega) hSmid hj hwb
        have hprefix := (hcmp.trans hmid_step).trans hcmpS
        cases hord : compare S[mid] j with
        | eq =>
          rw [hord] at hprefix
          have hjeq : S[mid] = j := Nat.compare_eq_eq.1 hord
          have hmem : j ∈ S := hjeq ▸ List.getElem_mem hmidS
          have hres : insertZerosAt x S j = false := by simp [insertZerosAt_eq, hmem]
          rw [hres]
          exact ⟨_, _, _, hprefix.mono (by ring_nf; omega)⟩
        | lt =>
          rw [hord] at hprefix
          have hSm_lt : S[mid] < j := Nat.compare_eq_lt.1 hord
          have hupd := reaches_updLo inp (w := w) (b := b) (p := S.length) (j := j) (lo := lo)
            (hi := hi) (mid := mid) (h0 := ((3 * w + b + 2 : ℕ) : ℤ))
          have hdiff' : hi - (mid + 1) < 2 ^ m := by rw [pow_succ'] at hdiff; omega
          have hlt' : ∀ i (h : i < S.length), i < mid + 1 → S[i] < j := by
            intro i hiS him
            by_cases hieq : i = mid
            · subst hieq; exact hSm_lt
            · exact lt_trans ((List.pairwise_iff_getElem.1 hsort) i mid hiS hmidS (by omega)) hSm_lt
          obtain ⟨t', h', a', hrec⟩ := ih (mid + 1) hi (fixedBits w mid) (by omega) hhi hdiff'
            (by simp) hlt' hgt
          exact ⟨t', h', a', ((hprefix.trans hupd).trans hrec).mono (by ring_nf; omega)⟩
        | gt =>
          rw [hord] at hprefix
          have hSm_gt : j < S[mid] := Nat.compare_eq_gt.1 hord
          have hupd := reaches_updHi inp (w := w) (b := b) (p := S.length) (j := j) (lo := lo)
            (hi := hi) (mid := mid) (h0 := ((3 * w + b + 2 : ℕ) : ℤ))
          have hdiff' : mid - lo < 2 ^ m := by rw [pow_succ'] at hdiff; omega
          have hgt' : ∀ i (h : i < S.length), mid ≤ i → j < S[i] := by
            intro i hiS him
            by_cases hieq : i = mid
            · subst hieq; exact hSm_gt
            · exact lt_trans hSm_gt ((List.pairwise_iff_getElem.1 hsort) mid i hmidS hiS (by omega))
          obtain ⟨t', h', a', hrec⟩ := ih lo mid (fixedBits w mid) hmid_ge (by omega) hdiff'
            (by simp) hlt hgt'
          exact ⟨t', h', a', ((hprefix.trans hupd).trans hrec).mono (by ring_nf; omega)⟩
  have hp0 := reaches_phase0 inp (w := w) (b := b) (p := S.length) (j := j) hw hb
  obtain ⟨t', h', a', hlp⟩ := hloop w 0 S.length [] (Nat.zero_le _) le_rfl (by omega) (by simp)
    (fun _ _ h => absurd h (Nat.not_lt_zero _)) (fun _ h1 h2 => absurd h1 (not_lt.2 h2))
  have hcomp : zeroInsertSub.Computes inp
      (zeroInsertSub.toRATM.initCfg (zeroInsertAux w b S.length j)).tapes
      (zeroInsertSub.toRATM.initCfg (zeroInsertAux w b S.length j)).heads []
      ((6 * w + 2 * b + 8) + (w * (14 * w + 3 * b + 11) + (4 * w + b + 6)))
      (.bit (insertZerosAt x S j)) t' h' a' := by
    have htinit : (zeroInsertSub.toRATM.initCfg (zeroInsertAux w b S.length j)).tapes =
        fun t => if t = 0 then tapeOfList (zeroInsertAux w b S.length j) else tapeOfList [] := by
      funext t z; fin_cases t <;> simp [tapeOfList_apply_eq]
    have hhinit : (zeroInsertSub.toRATM.initCfg (zeroInsertAux w b S.length j)).heads =
        fun _ => 0 := rfl
    rw [htinit, hhinit]
    exact (hp0.trans hlp).toComputes rfl
  have htime : (6 * w + 2 * b + 8) + (w * (14 * w + 3 * b + 11) + (4 * w + b + 6)) ≤
      25 * (w + b) ^ 2 + 25 := by
    have hwb2 : 2 ≤ w + b := by omega
    have hlin : 2 * (w + b) ≤ (w + b) ^ 2 := by
      calc 2 * (w + b) ≤ (w + b) * (w + b) := Nat.mul_le_mul_right (w + b) hwb2
        _ = (w + b) ^ 2 := (sq (w + b)).symm
    have hmul : w * (14 * w + 3 * b + 11) ≤ (w + b) * (14 * (w + b) + 11) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hexp : (w + b) * (14 * (w + b) + 11) = 14 * (w + b) ^ 2 + 11 * (w + b) := by ring
    have h22 : 22 * (w + b) ≤ 11 * (w + b) ^ 2 := by
      calc 22 * (w + b) = 11 * (2 * (w + b)) := by ring
        _ ≤ 11 * (w + b) ^ 2 := Nat.mul_le_mul_left 11 hlin
    omega
  exact toRATM_halt_of_computes zeroInsertSub inp (zeroInsertAux w b S.length j) htime hcomp

/-- Corollary of Proposition 3.1 with canonical bit-widths `w = Nat.clog 2 (n + p + 2)` and
`b = Nat.clog 2 (w + 1)`: running time is at most `100 * (Nat.clog 2 (n + p + 2)) ^ 2 + 25 =
O(log^2 (n + p))`. -/
theorem proposition_3_1_log_sq (x : List Bool) {S : List ℕ} (hsort : S.Pairwise (· < ·))
    (hS : ∀ a ∈ S, a < x.length + S.length) {j : ℕ} (hj : j < x.length + S.length) :
    let w := Nat.clog 2 (x.length + S.length + 2)
    let b := Nat.clog 2 (w + 1)
    zeroInsertMachine.halt
      (zeroInsertMachine.run (packedZeroInsertOracle x S w b) (zeroInsertAux w b S.length j)
        (100 * w ^ 2 + 25)).state =
      some (.bit (insertZerosAt x S j)) := by
  intro w b
  have hpowW : x.length + S.length + 2 ≤ 2 ^ w := Nat.le_pow_clog (by norm_num) _
  have hw1 : 1 ≤ w := by
    by_contra h0; rw [show w = 0 by omega] at hpowW; omega
  have hpowB : w + 1 ≤ 2 ^ b := Nat.le_pow_clog (by norm_num) _
  have hb1 : 1 ≤ b := by
    by_contra h0; rw [show b = 0 by omega] at hpowB; omega
  have hbw : b ≤ w := by
    refine (Nat.clog_le_iff_le_pow (by norm_num)).2 ?_
    exact add_one_le_two_pow w
  have hrun := proposition_3_1_zero_insertion x (S := S) (w := w) (b := b) (j := j) hsort hw1 hb1
    (by omega) (by omega) (by omega) (fun a ha => lt_of_lt_of_le (hS a ha) (by omega))
  have hle : 25 * (w + b) ^ 2 + 25 ≤ 100 * w ^ 2 + 25 := by
    have h2 : (w + b) ^ 2 ≤ (2 * w) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h4 : (2 * w) ^ 2 = 4 * w ^ 2 := by ring
    omega
  rw [show 100 * w ^ 2 + 25 = (25 * (w + b) ^ 2 + 25) +
      (100 * w ^ 2 + 25 - (25 * (w + b) ^ 2 + 25)) by omega,
    RATM.run_eq_runFrom, RATM.runFrom_add]
  rw [RATM.run_eq_runFrom] at hrun
  rw [RATM.runFrom_of_halt _ _ hrun]
  exact hrun

end Papers.toc_v013a004
