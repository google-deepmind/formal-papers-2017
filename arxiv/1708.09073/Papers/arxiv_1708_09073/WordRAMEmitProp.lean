module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arlen Cox, Jason Leasure, "Model Checking
   Regular Language Constraints", arXiv:1708.09073, https://arxiv.org/abs/1708.09073. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1708_09073.RPN
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Word-RAM Safety-Property and Symbol-Guard Output Emitters

This module implements and verifies the three Word-RAM output-streaming subroutines for
**Theorem 1 (`polynomial_time_encoding`)** of Cox and Leasure, *Model Checking Regular Language
Constraints* (`arXiv:1708.09073`):

* `emitPropCode`: streams `[propLen] ++ formulaToRPN T.prop` from the global `accept` bit array.
* `emitTransRhsCode`: streams the transition right-hand side `rpnOrChain` over `a < d` of
  `rpnSymEq M (Nat.clog 2 d) a ++ nextRPN(q, a) ++ [3]` for a fixed state `q`.
* `emitTransCode`: streams `[transLen] ++ formulaToRPN T.trans` by invoking `emitTransRhsCode`
  twice per state `q < M` to form `rpnFormulaIff [5 + q] (rhsRPN q)`.

## Main definitions

* `Papers.arxiv_1708_09073.emitPropCode`
* `Papers.arxiv_1708_09073.emitTransRhsCode`
* `Papers.arxiv_1708_09073.emitTransCode`

## Main results

* `Papers.arxiv_1708_09073.exec_emitProp`
* `Papers.arxiv_1708_09073.exec_emitTransRhs`
* `Papers.arxiv_1708_09073.exec_emitTrans`
-/

public section

namespace Papers.arxiv_1708_09073

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.WordRAM

/-- Helper bound `Nat.clog 2 d ≤ d`. -/
theorem clog_two_le (d : ℕ) : Nat.clog 2 d ≤ d := by
  rcases Nat.eq_zero_or_pos d with rfl | _
  · simp
  · exact (Nat.clog_le_iff_le_pow (by decide)).2 (Nat.le_of_lt Nat.lt_two_pow_self)

private theorem shiftRight_land_one_eq_testBit (a j : ℕ) :
    ((a >>> j) &&& 1) = (a.testBit j).toNat := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  cases Nat.mod_two_eq_zero_or_one (a / 2 ^ j) with
  | inl h => simp [h]
  | inr h => simp [h]

/-- Length bound for `rpnOrStream` given a per-item length bound `B`. -/
theorem rpnOrStream_length_le_of_le {ls : List (List ℕ)} {B : ℕ}
    (h : ∀ x ∈ ls, x.length ≤ B) :
    (rpnOrStream ls).length ≤ ls.length * (B + 1) := by
  cases ls with
  | nil => simp only [rpnOrStream_nil, List.length_nil, Nat.zero_mul, le_rfl]
  | cons a t =>
    simp only [rpnOrStream_cons, List.length_append, List.length_cons]
    have ha : a.length ≤ B := h a (by simp)
    have hfm : ∀ l : List (List ℕ), (∀ x ∈ l, x.length ≤ B) →
        (l.flatMap fun x => x ++ [4]).length ≤ l.length * (B + 1) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons b rest ih =>
        intro hl
        have hb : b.length ≤ B := hl b (by simp)
        have hrest : ∀ x ∈ rest, x.length ≤ B := fun x hx => hl x (by simp [hx])
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
        have := ih hrest
        nlinarith
    have ht := hfm t (fun x hx => h x (by simp [hx]))
    nlinarith

/-- Length bound for `rpnAndStream` given a per-item length bound `B`. -/
theorem rpnAndStream_length_le_of_le {ls : List (List ℕ)} {B : ℕ}
    (h : ∀ x ∈ ls, x.length ≤ B) :
    (rpnAndStream ls).length ≤ ls.length * (B + 1) := by
  cases ls with
  | nil => simp only [rpnAndStream_nil, List.length_nil, Nat.zero_mul, le_rfl]
  | cons a t =>
    simp only [rpnAndStream_cons, List.length_append, List.length_cons]
    have ha : a.length ≤ B := h a (by simp)
    have hfm : ∀ l : List (List ℕ), (∀ x ∈ l, x.length ≤ B) →
        (l.flatMap fun x => x ++ [3]).length ≤ l.length * (B + 1) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons b rest ih =>
        intro hl
        have hb : b.length ≤ B := hl b (by simp)
        have hrest : ∀ x ∈ rest, x.length ≤ B := fun x hx => hl x (by simp [hx])
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
        have := ih hrest
        nlinarith
    have ht := hfm t (fun x hx => h x (by simp [hx]))
    nlinarith

/-- Length bound for `rpnOrChain` given a per-item length bound `B`. -/
theorem rpnOrChain_length_le_of_le {ls : List (List ℕ)} {B : ℕ}
    (h : ∀ x ∈ ls, x.length ≤ B) :
    (rpnOrChain ls).length ≤ ls.length * (B + 1) + 1 := by
  rw [rpnOrChain_eq_stream]
  cases ls with
  | nil => simp
  | cons a t =>
    have := rpnOrStream_length_le_of_le h
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    omega

/-- Length bound for `rpnAndChain` given a per-item length bound `B`. -/
theorem rpnAndChain_length_le_of_le {ls : List (List ℕ)} {B : ℕ}
    (h : ∀ x ∈ ls, x.length ≤ B) :
    (rpnAndChain ls).length ≤ ls.length * (B + 1) + 1 := by
  rw [rpnAndChain_eq_stream]
  cases ls with
  | nil => simp
  | cons a t =>
    have := rpnAndStream_length_le_of_le h
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    omega

/-- Length bound for `rpnSymEq m k a`. -/
theorem rpnSymEq_length_le (m k a : ℕ) :
    (rpnSymEq m k a).length ≤ 3 * k + 1 := by
  rw [rpnSymEq_eq_andChain]
  have h := rpnAndChain_length_le_of_le (B := 2) (ls := (List.range k).map fun j =>
    if a.testBit j then [5 + (m + j)] else [5 + (m + j), 2]) (by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨j, _, rfl⟩
    by_cases hb : a.testBit j = true <;> simp [hb])
  simp only [List.length_map, List.length_range] at h
  omega

/-- Updating the length-header cell at `base` preserves `HoldsList (base + 1) l`. -/
theorem holdsList_update_header {base : ℕ} {l : List ℕ} {mem : ℕ → ℕ}
    (h : Block.HoldsList (base + 1) l mem) (val : ℕ) :
    Block.HoldsList (base + 1) l (Function.update mem base val) := by
  apply Block.HoldsList.frame h
  intro a ha1 _
  rw [Function.update_of_ne (by omega)]

/-- Combine prefix, length header, and tail into
`HoldsList outBase0 (pref ++ [tail.length] ++ tail)`. -/
theorem holdsList_concat_header {outBase0 : ℕ} {pref tail : List ℕ} {mem : ℕ → ℕ}
    (hpref : Block.HoldsList outBase0 pref mem)
    (hhdr : mem (outBase0 + pref.length) = tail.length)
    (htail : Block.HoldsList (outBase0 + pref.length + 1) tail mem) :
    Block.HoldsList outBase0 (pref ++ [tail.length] ++ tail) mem := by
  intro i
  change mem (outBase0 + i.val) = (pref ++ [tail.length] ++ tail)[i.val]
  by_cases h1 : i.val < pref.length
  · have hlt : i.val < (pref ++ [tail.length]).length := by simp; omega
    rw [List.getElem_append_left hlt, List.getElem_append_left h1]
    exact hpref ⟨i.val, h1⟩
  · by_cases h2 : i.val = pref.length
    · have hlt : i.val < (pref ++ [tail.length]).length := by simp; omega
      rw [List.getElem_append_left hlt, List.getElem_append_right (by omega : pref.length ≤ i.val)]
      simp only [h2, Nat.sub_self, List.getElem_cons_zero]
      exact hhdr
    · have hge : (pref ++ [tail.length]).length ≤ i.val := by simp; omega
      have h3 : i.val - (pref ++ [tail.length]).length < tail.length := by
        have := i.isLt
        simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
        omega
      rw [List.getElem_append_right hge]
      have hlen : (pref ++ [tail.length]).length = pref.length + 1 := by simp
      have ht := htail ⟨i.val - (pref ++ [tail.length]).length, h3⟩
      have hidx : outBase0 + pref.length + 1 + (i.val - (pref ++ [tail.length]).length) =
          outBase0 + i.val := by omega
      change mem (outBase0 + pref.length + 1 + (i.val - (pref ++ [tail.length]).length)) = _ at ht
      rw [hidx] at ht
      exact ht

/-! ### Subroutine 7: `emitPropCode` -/

/-- Word-RAM subroutine emitting `[propLen] ++ formulaToRPN T.prop` at `rOutPos` from the global
`accept` bit array on `[0, rNextSt)`. -/
def emitPropCode : Code .standard 26 :=
  ram[
    rLo ← rOutPos;
    rT1 ← #1;
    rOutPos ← rOutPos + rT1;
    rT2 ← #0;
    if rNextSt = rT2 then [
      *rOutPos ← rT2;
      rOutPos ← rOutPos + rT1
    ] else [
      rU ← #0;
      while rU < rNextSt do [
        rT2 ← #5;
        rT2 ← rT2 + rU;
        *rOutPos ← rT2;
        rT1 ← #1;
        rOutPos ← rOutPos + rT1;
        rT2 ← rAcc + rU;
        rT2 ← *rT2;
        if rT2 = rT1 then [
          rT2 ← #2;
          *rOutPos ← rT2;
          rOutPos ← rOutPos + rT1
        ] else [ rT2 ← #0 ];
        rT2 ← #0;
        if rT2 < rU then [
          rT2 ← #4;
          *rOutPos ← rT2;
          rOutPos ← rOutPos + rT1
        ] else [ rT2 ← #0 ];
        rU ← rU + rT1
      ]
    ];
    rT1 ← #1;
    rT2 ← rOutPos - rLo;
    rT2 ← rT2 - rT1;
    *rLo ← rT2
  ]

/-- Specification of `emitPropCode`: emits `[propRPN.length] ++ propRPN` at `rOutPos` within
`24 * M + 20` instructions, preserving all memory below `outBase0 + pref.length`. -/
theorem exec_emitProp {d L w M outBase0 : ℕ} {acc : ℕ → Bool} {pref : List ℕ} {x : Data 26}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L)) (hregs : RegsOk d L x)
    (hM : x.regs rNextSt = M) (hMS : M ≤ stride L)
    (houtBase : baseOut d L ≤ outBase0)
    (houtPos : x.regs rOutPos = outBase0 + pref.length)
    (houtFit : outBase0 + pref.length + 3 * M + 6 ≤ maxVal d L)
    (hpref : Block.HoldsList outBase0 pref x.mem)
    (hacc : ∀ q < M, x.mem (baseAcc L + q) = (acc q).toNat) :
    let propRPN := rpnOrChain ((List.range M).map fun q =>
      if acc q then [5 + q, 2] else [5 + q])
    ∃ y, ExecWithin w emitPropCode x y (24 * M + 20) ∧
      PreservesExceptOutPos x y ∧
      y.regs rOutPos = outBase0 + (pref ++ [propRPN.length] ++ propRPN).length ∧
      Block.HoldsList outBase0 (pref ++ [propRPN.length] ++ propRPN) y.mem ∧
      (∀ a, a < outBase0 + pref.length → y.mem a = x.mem a) := by
  let item (q : ℕ) : List ℕ := if acc q then [5 + q, 2] else [5 + q]
  let items (j : ℕ) : List (List ℕ) := (List.range j).map item
  have hlen_stream : ∀ j, j ≤ M → (rpnOrStream (items j)).length ≤ 3 * j := by
    intro j _
    have h := rpnOrStream_length_le_of_le (B := 2) (ls := items j) (by
      intro s hs
      rw [List.mem_map] at hs
      rcases hs with ⟨q, _, rfl⟩
      by_cases hq : acc q = true <;> simp [item, hq])
    simp only [items, List.length_map, List.length_range] at h
    linarith
  have h1fit : Fits w 1 := fits_of_le_200 hfit (by decide)
  have h2fit : Fits w 2 := fits_of_le_200 hfit (by decide)
  have h4fit : Fits w 4 := fits_of_le_200 hfit (by decide)
  have h5fit : Fits w 5 := fits_of_le_200 hfit (by decide)
  have hf_hdr1 : Fits w (outBase0 + pref.length + 1) := fits_of_le_maxVal hfit (by omega)
  have hacc_lt_out : ∀ q < M, baseAcc L + q < outBase0 + pref.length := fun q hq => by
    have h1 := acc_lt_nStart (d := d) (by omega : q < stride L)
    have h2 : baseNStart d L ≤ baseOut d L := by
      have := baseNTrans_eq_add_stride d L
      have := baseOut_eq_add_trans d L
      omega
    omega
  unfold emitPropCode
  by_cases hM0 : M = 0
  · -- Branch M = 0
    subst hM0
    have hf_hdr2 : Fits w (outBase0 + pref.length + 1 + 1) := fits_of_le_maxVal hfit (by omega)
    wram_exec [hM, houtPos, h1fit, hf_hdr1, hf_hdr2]
    wram_simp
    refine ⟨fun r hr hne => ?_, ?_, ?_, ?_⟩
    · have h1 : r ≠ rLo := reg_ne_of_lt hr (by decide)
      have h2 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
      have h3 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
      simp [h1, h2, h3, hne]
    · simp [rpnOrChain_nil]; omega
    · have hprop : rpnOrChain ((List.range 0).map fun q =>
          if acc q then [5 + q, 2] else [5 + q]) = [0] := rfl
      rw [hprop]
      have hpref' : Block.HoldsList outBase0 pref
          (Function.update (Function.update x.mem (outBase0 + pref.length + 1) 0)
            (outBase0 + pref.length)
            (outBase0 + pref.length + 1 + 1 - (outBase0 + pref.length) - 1)) := by
        apply Block.HoldsList.frame hpref
        intro a _ ha2
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have htail : Block.HoldsList (outBase0 + pref.length + 1) [0]
          (Function.update (Function.update x.mem (outBase0 + pref.length + 1) 0)
            (outBase0 + pref.length)
            (outBase0 + pref.length + 1 + 1 - (outBase0 + pref.length) - 1)) := by
        rintro ⟨iv, hiv⟩
        change iv < 1 at hiv
        obtain rfl : iv = 0 := by omega
        change (Function.update (Function.update x.mem (outBase0 + pref.length + 1) 0)
            (outBase0 + pref.length) _) (outBase0 + pref.length + 1 + 0) = 0
        rw [Nat.add_zero, Function.update_of_ne (by omega), Function.update_self]
      have hhdr : (Function.update (Function.update x.mem (outBase0 + pref.length + 1) 0)
          (outBase0 + pref.length)
          (outBase0 + pref.length + 1 + 1 - (outBase0 + pref.length) - 1))
          (outBase0 + pref.length) = [0].length := by
        rw [Function.update_self]; simp only [List.length_singleton]; omega
      exact holdsList_concat_header hpref' hhdr htail
    · intro a ha
      simp only [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · -- Branch M > 0
    have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
    wram_exec [hM, houtPos, h1fit, hf_hdr1, hM0]
    let hdr := outBase0 + pref.length
    let P (j : ℕ) (y : Data 26) : Prop :=
      j ≤ M ∧ PreservesExceptOutPos x y ∧ y.regs rLo = hdr ∧
      y.regs rOutPos = hdr + 1 + (rpnOrStream (items j)).length ∧
      Block.HoldsList (hdr + 1) (rpnOrStream (items j)) y.mem ∧
      (∀ a, a < hdr + 1 → y.mem a = x.mem a)
    refine WP.of_spec (ExecWithin.loop_count (T := 21) (index := rU) (limit := rNextSt) P
      (fun y hP => (hP.2.1 rNextSt (by decide) (by decide)).trans hM) ?_
      (by wram_simp; exact Nat.zero_le M) ?_) ?_
    · intro y hP hlt
      rcases hP with ⟨hjM, hpres, hyLo, hyOut, hhold, hframe⟩
      set u := y.regs rU with hu_def
      have hu_lt : u < M := hlt
      have hu_S : u < stride L := by omega
      have hry := hregs.of_preserves (fun r hr =>
        hpres r (by omega) (reg_ne_of_val_lt hr (by decide)))
      have hlen_u := hlen_stream u (by omega)
      have hacc_eq : y.mem (baseAcc L + u) = (acc u).toNat := by
        rw [hframe _ (by have := hacc_lt_out u hu_lt; omega)]
        exact hacc u hu_lt
      have hf_5u : Fits w (5 + u) := fits_of_le_maxVal hfit (by
        have := baseOut_le_maxVal d L hL
        have : stride L = 2 * L := rfl
        omega)
      have hf_acc : Fits w (baseAcc L + u) := fits_of_le_maxVal hfit (addr_acc_le hL hu_S)
      have hf_accv : Fits w (y.mem (baseAcc L + u)) := fits_of_le_200 hfit (by
        rw [hacc_eq]; have := Bool.toNat_le (acc u); omega)
      have hf_o1 : Fits w (hdr + 1 + (rpnOrStream (items u)).length + 1) :=
        fits_of_le_maxVal hfit (by omega)
      have hf_o2 : Fits w (hdr + 1 + (rpnOrStream (items u)).length + 1 + 1) :=
        fits_of_le_maxVal hfit (by omega)
      have hf_o3 : Fits w (hdr + 1 + (rpnOrStream (items u)).length + 1 + 1 + 1) :=
        fits_of_le_maxVal hfit (by omega)
      have hf_u1 : Fits w (u + 1) := fits_of_le_maxVal hfit (u_add_one_le_maxVal hL hu_S)
      have hitems_succ : items (u + 1) = items u ++ [item u] := by
        simp only [items, List.range_succ, List.map_append, List.map_singleton]
      have hne_acc : baseAcc L + u ≠ hdr + 1 + (rpnOrStream (items u)).length := by
        have := hacc_lt_out u hu_lt; omega
      have hmem_acc : (Function.update y.mem (hdr + 1 + (rpnOrStream (items u)).length) (5 + u))
          (baseAcc L + u) = (acc u).toNat := by
        rw [Function.update_of_ne hne_acc, hacc_eq]
      cases ha_b : acc u
      · -- acc u = false
        have hmem0 : (Function.update y.mem (hdr + 1 + (rpnOrStream (items u)).length) (5 + u))
            (baseAcc L + u) = 0 := by simpa [ha_b] using hmem_acc
        by_cases hu0 : u = 0
        · have hlt0 : ¬ (0 < u) := by omega
          wram_exec [hry.hAcc, hyOut, h1fit, h2fit, h4fit, h5fit, hf_5u, hf_acc, hf_accv,
            hf_o1, hf_o2, hf_o3, hf_u1, hmem0, hlt0, ← hu_def]
          dsimp only [P]
          wram_simp [hyLo, ← hu_def]
          refine ⟨by omega, fun r hr hne => ?_, ?_, ?_, ?_⟩
          · have h1 : r ≠ rU := reg_ne_of_lt hr (by decide)
            have h2 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
            have h3 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
            rw [← hpres r hr hne]; simp [h1, h2, h3, hne]
          · rw [hu0] at ha_b ⊢; simp [items, item, rpnOrStream_singleton, ha_b]
          · rw [hu0] at hhold ha_b ⊢
            have h1 := (by simpa [items, rpnOrStream_nil] using hhold :
              Block.HoldsList (hdr + 1) [] y.mem).append_one (5 + 0)
            simpa [Data.set_mem, Data.write_mem, items, item, rpnOrStream_singleton, ha_b] using h1
          · intro a ha
            simp only [Data.set_mem, Data.write_mem]
            rw [Function.update_of_ne (by omega), hframe a ha]
        · have hu_pos : 0 < u := Nat.pos_of_ne_zero hu0
          have hemp : (items u).isEmpty = false := by
            simp only [items, List.isEmpty_eq_false_iff_exists_mem, List.mem_map, List.mem_range]
            exact ⟨item 0, 0, hu_pos, rfl⟩
          wram_exec [hry.hAcc, hyOut, h1fit, h2fit, h4fit, h5fit, hf_5u, hf_acc, hf_accv,
            hf_o1, hf_o2, hf_o3, hf_u1, hmem0, hu_pos, ← hu_def]
          dsimp only [P]
          wram_simp [hyLo, ← hu_def]
          refine ⟨by omega, fun r hr hne => ?_, ?_, ?_, ?_⟩
          · have h1 : r ≠ rU := reg_ne_of_lt hr (by decide)
            have h2 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
            have h3 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
            rw [← hpres r hr hne]; simp [h1, h2, h3, hne]
          · rw [hitems_succ, rpnOrStream_append_singleton, hemp]
            simp [item, ha_b]; omega
          · rw [hitems_succ, rpnOrStream_append_singleton, hemp]
            simp only [Bool.false_eq_true, ↓reduceIte, item, ha_b]
            have h1 := hhold.append_one (5 + u)
            have h2 := h1.append_one 4
            simpa [Data.set_mem, Data.write_mem, List.append_assoc, Nat.add_assoc] using h2
          · intro a ha
            simp only [Data.set_mem, Data.write_mem]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hframe a ha]
      · -- acc u = true
        have hmem1 : (Function.update y.mem (hdr + 1 + (rpnOrStream (items u)).length) (5 + u))
            (baseAcc L + u) = 1 := by simpa [ha_b] using hmem_acc
        by_cases hu0 : u = 0
        · have hlt0 : ¬ (0 < u) := by omega
          wram_exec [hry.hAcc, hyOut, h1fit, h2fit, h4fit, h5fit, hf_5u, hf_acc, hf_accv,
            hf_o1, hf_o2, hf_o3, hf_u1, hmem1, hlt0, ← hu_def]
          dsimp only [P]
          wram_simp [hyLo, ← hu_def]
          refine ⟨by omega, fun r hr hne => ?_, ?_, ?_, ?_⟩
          · have h1 : r ≠ rU := reg_ne_of_lt hr (by decide)
            have h2 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
            have h3 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
            rw [← hpres r hr hne]; simp [h1, h2, h3, hne]
          · rw [hu0] at ha_b ⊢; simp [items, item, rpnOrStream_singleton, ha_b]
          · rw [hu0] at hhold ha_b ⊢
            have h1 := (by simpa [items, rpnOrStream_nil] using hhold :
              Block.HoldsList (hdr + 1) [] y.mem).append_one (5 + 0)
            have h2 := h1.append_one 2
            simpa [Data.set_mem, Data.write_mem, items, item, rpnOrStream_singleton, ha_b] using h2
          · intro a ha
            simp only [Data.set_mem, Data.write_mem]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hframe a ha]
        · have hu_pos : 0 < u := Nat.pos_of_ne_zero hu0
          have hemp : (items u).isEmpty = false := by
            simp only [items, List.isEmpty_eq_false_iff_exists_mem, List.mem_map, List.mem_range]
            exact ⟨item 0, 0, hu_pos, rfl⟩
          wram_exec [hry.hAcc, hyOut, h1fit, h2fit, h4fit, h5fit, hf_5u, hf_acc, hf_accv,
            hf_o1, hf_o2, hf_o3, hf_u1, hmem1, hu_pos, ← hu_def]
          dsimp only [P]
          wram_simp [hyLo, ← hu_def]
          refine ⟨by omega, fun r hr hne => ?_, ?_, ?_, ?_⟩
          · have h1 : r ≠ rU := reg_ne_of_lt hr (by decide)
            have h2 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
            have h3 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
            rw [← hpres r hr hne]; simp [h1, h2, h3, hne]
          · rw [hitems_succ, rpnOrStream_append_singleton, hemp]
            simp [item, ha_b]; omega
          · rw [hitems_succ, rpnOrStream_append_singleton, hemp]
            simp only [Bool.false_eq_true, ↓reduceIte, item, ha_b]
            have h1 := hhold.append_one (5 + u)
            have h2 := h1.append_one 2
            have h3 := h2.append_one 4
            simpa [Data.set_mem, Data.write_mem, List.append_assoc, Nat.add_assoc] using h3
          · intro a ha
            simp only [Data.set_mem, Data.write_mem]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), hframe a ha]
    · dsimp only [P]
      wram_simp [houtPos, hdr]
      refine ⟨Nat.zero_le M, fun r hr hne => ?_, by simp [items, rpnOrStream_nil],
        by intro i; exact Fin.elim0 i, fun _ _ => trivial⟩
      have h1 : r ≠ rLo := reg_ne_of_lt hr (by decide)
      have h2 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
      have h3 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
      have h4 : r ≠ rU := reg_ne_of_lt hr (by decide)
      simp [h1, h2, h3, h4, hne]
    · rintro y ⟨⟨_, hpres, hyLo, hyOut, hhold, hframe⟩, _⟩
      have hlen_M := hlen_stream M le_rfl
      have hstream_eq : rpnOrStream (items M) =
          rpnOrChain ((List.range M).map fun q => if acc q then [5 + q, 2] else [5 + q]) := by
        rw [rpnOrChain_eq_stream]
        have hemp : (items M).isEmpty = false := by
          simp only [items, List.isEmpty_eq_false_iff_exists_mem, List.mem_map, List.mem_range]
          exact ⟨item 0, 0, hMpos, rfl⟩
        simp only [items, item, hemp, Bool.false_eq_true, ↓reduceIte]
      have hf_diff1 : Fits w (hdr + 1 + (rpnOrStream (items M)).length - hdr) :=
        fits_of_le_maxVal hfit (by omega)
      have hf_diff2 : Fits w (hdr + 1 + (rpnOrStream (items M)).length - hdr - 1) :=
        fits_of_le_maxVal hfit (by omega)
      wram_exec [hyLo, hyOut, h1fit, hf_diff1, hf_diff2]
      wram_simp [hyOut]
      refine ⟨fun r hr hne => ?_, ?_, ?_, ?_⟩
      · have h1 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
        have h2 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
        rw [← hpres r hr hne]; simp [h1, h2]
      · rw [← hstream_eq]; simp [hdr, List.length_append]; omega
      · rw [← hstream_eq]
        have hpref' : Block.HoldsList outBase0 pref
            (Function.update y.mem hdr (hdr + 1 + (rpnOrStream (items M)).length - hdr - 1)) := by
          apply Block.HoldsList.frame hpref
          intro a _ ha2
          rw [Function.update_of_ne (by omega), hframe a (by omega)]
        have hval : hdr + 1 + (rpnOrStream (items M)).length - hdr - 1 =
            (rpnOrStream (items M)).length := by omega
        have hhdr : (Function.update y.mem hdr (hdr + 1 + (rpnOrStream (items M)).length - hdr - 1))
            (outBase0 + pref.length) = (rpnOrStream (items M)).length := by
          change (Function.update y.mem hdr _) hdr = _
          rw [Function.update_self, hval]
        exact holdsList_concat_header hpref' hhdr (holdsList_update_header hhold _)
      · intro a ha
        simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (by omega), hframe a (by omega)]

/-! ### Subroutine 8: `emitTransRhsCode` -/

/-- Transition RHS RPN token list for state `q` over alphabet `Fin d`, state count `M`,
and transition matrix `nt : ℕ → ℕ → ℕ → Bool`. -/
@[expose] def transRhsRPN (d M q : ℕ) (nt : ℕ → ℕ → ℕ → Bool) : List ℕ :=
  rpnOrChain ((List.range d).map fun a =>
    rpnSymEq M (Nat.clog 2 d) a ++
      rpnOrChain (((List.range M).filter fun q' => nt q a q').map fun q' =>
        [5 + (M + Nat.clog 2 d + q')]) ++ [3])

/-- Expansion of `transRhsRPN` as an `rpnOrChain` over alphabet symbols. -/
theorem transRhsRPN_eq_orChain (d M q : ℕ) (nt : ℕ → ℕ → ℕ → Bool) :
    transRhsRPN d M q nt =
      rpnOrChain ((List.range d).map fun a =>
        rpnSymEq M (Nat.clog 2 d) a ++
          rpnOrChain (((List.range M).filter fun q' => nt q a q').map fun q' =>
            [5 + (M + Nat.clog 2 d + q')]) ++ [3]) := rfl

/-- Length upper bound for `transRhsRPN d M q nt`. -/
theorem transRhsRPN_length_le (d M q : ℕ) (nt : ℕ → ℕ → ℕ → Bool) :
    (transRhsRPN d M q nt).length ≤ d * (3 * Nat.clog 2 d + 2 * M + 4) + 1 := by
  unfold transRhsRPN
  have h := rpnOrChain_length_le_of_le (B := 3 * Nat.clog 2 d + 2 * M + 3)
    (ls := (List.range d).map fun a =>
      rpnSymEq M (Nat.clog 2 d) a ++
        rpnOrChain (((List.range M).filter fun q' => nt q a q').map fun q' =>
          [5 + (M + Nat.clog 2 d + q')]) ++ [3]) (by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨a, _, rfl⟩
    have h1 := rpnSymEq_length_le M (Nat.clog 2 d) a
    have h2 := rpnOrChain_length_le_of_le (B := 1) (ls :=
      ((List.range M).filter fun q' => nt q a q').map fun q' =>
        [5 + (M + Nat.clog 2 d + q')]) (by
      intro y hy; rw [List.mem_map] at hy; rcases hy with ⟨_, _, rfl⟩; simp)
    have hfl : ((List.range M).filter fun q' => nt q a q').length ≤ M :=
      (List.length_filter_le _ _).trans (by simp)
    simp only [List.length_map] at h2
    simp only [List.length_append, List.length_cons, List.length_nil]
    linarith)
  simp only [List.length_map, List.length_range] at h
  exact h

/-- Word-RAM subroutine emitting `rpnSymEq rNextSt (Nat.clog 2 d) rK` at `rOutPos` (preserving
`rLo`, `rHi`, `rK`, `rQ2` and all persistent registers except `rOutPos`). -/
def emitSymEqCode (d : ℕ) : Code .standard 26 :=
  if Nat.clog 2 d = 0 then
    ram[
      rT1 ← #1;
      *rOutPos ← rT1;
      rOutPos ← rOutPos + rT1
    ]
  else
    ram[
      rU ← #0;
      rMid ← #(Nat.clog 2 d);
      while rU < rMid do [
        rT2 ← #5;
        rT2 ← rT2 + rNextSt;
        rT2 ← rT2 + rU;
        *rOutPos ← rT2;
        rT1 ← #1;
        rOutPos ← rOutPos + rT1;
        rT2 ← rK >>> rU;
        rT2 ← rT2 &&& rT1;
        rT3 ← #0;
        if rT2 = rT3 then [
          rT2 ← #2;
          *rOutPos ← rT2;
          rOutPos ← rOutPos + rT1
        ] else [ rT2 ← #0 ];
        if rT3 < rU then [
          rT2 ← #3;
          *rOutPos ← rT2;
          rOutPos ← rOutPos + rT1
        ] else [ rT2 ← #0 ];
        rU ← rU + rT1
      ]
    ]

/-- Specification of `emitSymEqCode d`: appends `rpnSymEq M (Nat.clog 2 d) a` at `rOutPos`
within `24 * Nat.clog 2 d + 8` instructions. -/
theorem exec_emitSymEq {d L w M a outBase0 : ℕ} {pref : List ℕ} {x : Data 26}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L))
    (hM : x.regs rNextSt = M) (hMS : M ≤ stride L)
    (ha : x.regs rK = a) (ha_lt : a < d)
    (houtPos : x.regs rOutPos = outBase0 + pref.length)
    (houtFit : outBase0 + pref.length + 3 * Nat.clog 2 d + 4 ≤ maxVal d L)
    (hpref : Block.HoldsList outBase0 pref x.mem) :
    ∃ y, ExecWithin w (emitSymEqCode d) x y (24 * Nat.clog 2 d + 8) ∧
      PreservesExceptOutPos x y ∧
      y.regs rLo = x.regs rLo ∧ y.regs rHi = x.regs rHi ∧
      y.regs rK = a ∧ y.regs rQ2 = x.regs rQ2 ∧
      y.regs rOutPos = outBase0 + (pref ++ rpnSymEq M (Nat.clog 2 d) a).length ∧
      Block.HoldsList outBase0 (pref ++ rpnSymEq M (Nat.clog 2 d) a) y.mem ∧
      (∀ addr, addr < outBase0 + pref.length → y.mem addr = x.mem addr) := by
  let k := Nat.clog 2 d
  have h1fit : Fits w 1 := fits_of_le_200 hfit (by decide)
  have h2fit : Fits w 2 := fits_of_le_200 hfit (by decide)
  have h3fit : Fits w 3 := fits_of_le_200 hfit (by decide)
  have h5fit : Fits w 5 := fits_of_le_200 hfit (by decide)
  have hk_le : k ≤ d := by
    change Nat.clog 2 d ≤ d
    exact clog_two_le d
  have hkfit : Fits w k := fits_of_le_maxVal hfit (by have := d_add_le_maxVal d L; omega)
  unfold emitSymEqCode
  by_cases hk0 : Nat.clog 2 d = 0
  · simp only [hk0, ↓reduceIte]
    have hf_o1 : Fits w (outBase0 + pref.length + 1) := fits_of_le_maxVal hfit (by omega)
    wram_exec [houtPos, h1fit, hf_o1]
    wram_simp [ha]
    refine ⟨fun r hr hne => ?_, ?_, ?_, ?_⟩
    · have h1 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
      simp [h1, hne]
    · simp [rpnSymEq_eq_andChain, rpnAndChain_nil, List.length_append]; omega
    · simpa [rpnSymEq_eq_andChain, rpnAndChain_nil] using hpref.append_one 1
    · intro addr hlt
      simp only [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega)]
  · simp only [hk0, ↓reduceIte]
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    let bitItem (j : ℕ) : List ℕ :=
      if a.testBit j then [5 + (M + j)] else [5 + (M + j), 2]
    let bitItems (j : ℕ) : List (List ℕ) := (List.range j).map bitItem
    have hlen_st : ∀ j, j ≤ k → (rpnAndStream (bitItems j)).length ≤ 3 * j := by
      intro j _
      have h := rpnAndStream_length_le_of_le (B := 2) (ls := bitItems j) (by
        intro s hs
        rw [List.mem_map] at hs
        rcases hs with ⟨j', _, rfl⟩
        by_cases hb : a.testBit j' = true <;> simp [bitItem, hb])
      simp only [bitItems, List.length_map, List.length_range] at h
      linarith
    wram_exec [hkfit]
    let P (j : ℕ) (y : Data 26) : Prop :=
      j ≤ k ∧ PreservesExceptOutPos x y ∧
      y.regs rLo = x.regs rLo ∧ y.regs rHi = x.regs rHi ∧
      y.regs rK = a ∧ y.regs rQ2 = x.regs rQ2 ∧ y.regs rMid = k ∧
      y.regs rOutPos = outBase0 + (pref ++ rpnAndStream (bitItems j)).length ∧
      Block.HoldsList outBase0 (pref ++ rpnAndStream (bitItems j)) y.mem ∧
      (∀ addr, addr < outBase0 + pref.length → y.mem addr = x.mem addr)
    refine WP.of_spec (ExecWithin.loop_count (T := 21) (index := rU) (limit := rMid) P
      (fun y hP => hP.2.2.2.2.2.2.1) ?_ (by wram_simp; exact Nat.zero_le k) ?_) ?_
    · intro y hP hlt
      rcases hP with ⟨hj, hpres, hyLo, hyHi, hyK, hyQ2, hyMid, hyOut, hhold, hframe⟩
      set j := y.regs rU with hj_def
      have hj_lt : j < k := hlt
      have hM_y : y.regs rNextSt = M := (hpres rNextSt (by decide) (by decide)).trans hM
      have hst_le := hlen_st j (by omega)
      have hf_5M : Fits w (5 + M) := fits_of_le_maxVal hfit (by
        have h1 := baseOut_le_maxVal d L hL
        have : stride L = 2 * L := rfl
        omega)
      have hf_5Mj : Fits w (5 + M + j) := fits_of_le_maxVal hfit (by
        have h1 : 2 * L ≤ 2 * (L * L) := Nat.mul_le_mul_left 2 (Nat.le_mul_self L)
        have hpos : 1 ≤ (d + 1) * (Nat.clog 2 d + 1) :=
          Nat.mul_pos (Nat.succ_pos d) (Nat.succ_pos _)
        have h2 : 2 ≤ 100 * (d + 1) * (Nat.clog 2 d + 1) := by
          rw [Nat.mul_assoc]; omega
        have h3 : 2 * (L * L) ≤ 100 * (d + 1) * (Nat.clog 2 d + 1) * (L * L) :=
          Nat.mul_le_mul_right (L * L) h2
        have : stride L = 2 * L := rfl
        have := maxVal_eq_poly d L
        omega)
      have hf_shr : Fits w (a >>> j) := fits_of_le_maxVal hfit (by
        have hshr : a >>> j ≤ a := Nat.shiftRight_le a j
        have := d_add_le_maxVal d L; omega)
      have hf_and : Fits w ((a >>> j) &&& 1) := fits_of_le_200 hfit (by
        rw [shiftRight_land_one_eq_testBit]
        have := Bool.toNat_le (a.testBit j); omega)
      have hf_o1 : Fits w (outBase0 + (pref ++ rpnAndStream (bitItems j)).length + 1) :=
        fits_of_le_maxVal hfit (by simp only [List.length_append]; omega)
      have hf_o2 : Fits w (outBase0 + (pref ++ rpnAndStream (bitItems j)).length + 1 + 1) :=
        fits_of_le_maxVal hfit (by simp only [List.length_append]; omega)
      have hf_o3 : Fits w (outBase0 + (pref ++ rpnAndStream (bitItems j)).length + 1 + 1 + 1) :=
        fits_of_le_maxVal hfit (by simp only [List.length_append]; omega)
      have hf_j1 : Fits w (j + 1) := fits_of_le_maxVal hfit (by
        have := d_add_le_maxVal d L; omega)
      have hbi_succ : bitItems (j + 1) = bitItems j ++ [bitItem j] := by
        simp only [bitItems, List.range_succ, List.map_append, List.map_singleton]
      have hassoc5 : 5 + M + j = 5 + (M + j) := by omega
      cases hb : a.testBit j
      · -- bit = false
        have hbit0 : ((a >>> j) &&& 1) = 0 := by rw [shiftRight_land_one_eq_testBit, hb]; rfl
        by_cases hj0 : j = 0
        · have hlt0 : ¬ (0 < j) := by omega
          wram_exec [hM_y, hyK, hyOut, h1fit, h2fit, h3fit, h5fit, hf_5M, hf_5Mj, hf_shr, hf_and,
            hf_o1, hf_o2, hf_o3, hf_j1, hbit0, hlt0, ← hj_def]
          dsimp only [P]
          wram_simp [hyLo, hyHi, hyK, hyQ2, hyMid, ← hj_def]
          refine ⟨by omega, fun r hr hne => ?_, ?_, ?_, ?_⟩
          · have h1 : r ≠ rU := reg_ne_of_lt hr (by decide)
            have h2 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
            have h3 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
            have h4 : r ≠ rT3 := reg_ne_of_lt hr (by decide)
            rw [← hpres r hr hne]; simp [h1, h2, h3, h4, hne]
          · rw [hj0] at hb ⊢; simp [bitItems, bitItem, rpnAndStream_singleton, hb]; omega
          · rw [hj0] at hhold hb ⊢
            have h1 := (by simpa [bitItems, rpnAndStream_nil] using hhold :
              Block.HoldsList outBase0 pref y.mem).append_one (5 + M + 0)
            have h2 := h1.append_one 2
            simpa [Data.set_mem, Data.write_mem, bitItems, bitItem, rpnAndStream_singleton, hb,
              List.append_assoc, Nat.add_assoc] using h2
          · intro addr hlt'
            simp only [Data.set_mem, Data.write_mem]
            rw [Function.update_of_ne (by simp only [List.length_append]; omega),
              Function.update_of_ne (by simp only [List.length_append]; omega),
              hframe addr hlt']
        · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
          have hemp : (bitItems j).isEmpty = false := by
            simp only [bitItems, List.isEmpty_eq_false_iff_exists_mem, List.mem_map, List.mem_range]
            exact ⟨bitItem 0, 0, hj_pos, rfl⟩
          wram_exec [hM_y, hyK, hyOut, h1fit, h2fit, h3fit, h5fit, hf_5M, hf_5Mj, hf_shr, hf_and,
            hf_o1, hf_o2, hf_o3, hf_j1, hbit0, hj_pos, ← hj_def]
          dsimp only [P]
          wram_simp [hyLo, hyHi, hyK, hyQ2, hyMid, ← hj_def]
          refine ⟨by omega, fun r hr hne => ?_, ?_, ?_, ?_⟩
          · have h1 : r ≠ rU := reg_ne_of_lt hr (by decide)
            have h2 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
            have h3 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
            have h4 : r ≠ rT3 := reg_ne_of_lt hr (by decide)
            rw [← hpres r hr hne]; simp [h1, h2, h3, h4, hne]
          · rw [hbi_succ, rpnAndStream_append_singleton, hemp]
            simp [bitItem, hb, List.length_append]; omega
          · rw [hbi_succ, rpnAndStream_append_singleton, hemp]
            simp only [Bool.false_eq_true, ↓reduceIte, bitItem, hb]
            have h1 := hhold.append_one (5 + M + j)
            have h2 := h1.append_one 2
            have h3 := h2.append_one 3
            simpa [Data.set_mem, Data.write_mem, List.append_assoc, Nat.add_assoc, hassoc5] using h3
          · intro addr hlt'
            simp only [Data.set_mem, Data.write_mem]
            rw [Function.update_of_ne (by simp only [List.length_append]; omega),
              Function.update_of_ne (by simp only [List.length_append]; omega),
              Function.update_of_ne (by simp only [List.length_append]; omega),
              hframe addr hlt']
      · -- bit = true
        have hbit1 : ((a >>> j) &&& 1) = 1 := by rw [shiftRight_land_one_eq_testBit, hb]; rfl
        by_cases hj0 : j = 0
        · have hlt0 : ¬ (0 < j) := by omega
          wram_exec [hM_y, hyK, hyOut, h1fit, h2fit, h3fit, h5fit, hf_5M, hf_5Mj, hf_shr, hf_and,
            hf_o1, hf_o2, hf_o3, hf_j1, hbit1, hlt0, ← hj_def]
          dsimp only [P]
          wram_simp [hyLo, hyHi, hyK, hyQ2, hyMid, ← hj_def]
          refine ⟨by omega, fun r hr hne => ?_, ?_, ?_, ?_⟩
          · have h1 : r ≠ rU := reg_ne_of_lt hr (by decide)
            have h2 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
            have h3 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
            have h4 : r ≠ rT3 := reg_ne_of_lt hr (by decide)
            rw [← hpres r hr hne]; simp [h1, h2, h3, h4, hne]
          · rw [hj0] at hb ⊢; simp [bitItems, bitItem, rpnAndStream_singleton, hb]; omega
          · rw [hj0] at hhold hb ⊢
            have h1 := (by simpa [bitItems, rpnAndStream_nil] using hhold :
              Block.HoldsList outBase0 pref y.mem).append_one (5 + M + 0)
            simpa [Data.set_mem, Data.write_mem, bitItems, bitItem, rpnAndStream_singleton, hb,
              List.append_assoc] using h1
          · intro addr hlt'
            simp only [Data.set_mem, Data.write_mem]
            rw [Function.update_of_ne (by simp only [List.length_append]; omega), hframe addr hlt']
        · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
          have hemp : (bitItems j).isEmpty = false := by
            simp only [bitItems, List.isEmpty_eq_false_iff_exists_mem, List.mem_map, List.mem_range]
            exact ⟨bitItem 0, 0, hj_pos, rfl⟩
          wram_exec [hM_y, hyK, hyOut, h1fit, h2fit, h3fit, h5fit, hf_5M, hf_5Mj, hf_shr, hf_and,
            hf_o1, hf_o2, hf_o3, hf_j1, hbit1, hj_pos, ← hj_def]
          dsimp only [P]
          wram_simp [hyLo, hyHi, hyK, hyQ2, hyMid, ← hj_def]
          refine ⟨by omega, fun r hr hne => ?_, ?_, ?_, ?_⟩
          · have h1 : r ≠ rU := reg_ne_of_lt hr (by decide)
            have h2 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
            have h3 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
            have h4 : r ≠ rT3 := reg_ne_of_lt hr (by decide)
            rw [← hpres r hr hne]; simp [h1, h2, h3, h4, hne]
          · rw [hbi_succ, rpnAndStream_append_singleton, hemp]
            simp [bitItem, hb, List.length_append]; omega
          · rw [hbi_succ, rpnAndStream_append_singleton, hemp]
            simp only [Bool.false_eq_true, ↓reduceIte, bitItem, hb]
            have h1 := hhold.append_one (5 + M + j)
            have h2 := h1.append_one 3
            simpa [Data.set_mem, Data.write_mem, List.append_assoc, Nat.add_assoc, hassoc5] using h2
          · intro addr hlt'
            simp only [Data.set_mem, Data.write_mem]
            rw [Function.update_of_ne (by simp only [List.length_append]; omega),
              Function.update_of_ne (by simp only [List.length_append]; omega),
              hframe addr hlt']
    · dsimp only [P]
      wram_simp [ha, houtPos, k]
      refine ⟨Nat.zero_le k, fun r hr hne => ?_, by simp [bitItems, rpnAndStream_nil],
        by simpa [bitItems, rpnAndStream_nil] using hpref, fun _ _ => trivial⟩
      have h1 : r ≠ rU := reg_ne_of_lt hr (by decide)
      have h2 : r ≠ rMid := reg_ne_of_lt hr (by decide)
      simp [h1, h2]
    · rintro y ⟨⟨_, hpres, hyLo, hyHi, hyK, hyQ2, _, hyOut, hhold, hframe⟩, _⟩
      have hfinal : rpnAndStream (bitItems k) = rpnSymEq M k a := by
        rw [rpnSymEq_eq_andChain, rpnAndChain_eq_stream]
        have hemp : (bitItems k).isEmpty = false := by
          simp only [bitItems, List.isEmpty_eq_false_iff_exists_mem, List.mem_map, List.mem_range]
          exact ⟨bitItem 0, 0, hkpos, rfl⟩
        simp only [bitItems, bitItem, hemp, Bool.false_eq_true, ↓reduceIte]
      rw [hfinal] at hyOut hhold
      refine ⟨by wram_simp; omega, hpres, hyLo, hyHi, hyK, hyQ2, hyOut, hhold, hframe⟩


end Papers.arxiv_1708_09073
