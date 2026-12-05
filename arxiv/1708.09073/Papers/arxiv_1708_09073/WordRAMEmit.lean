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

public import Papers.arxiv_1708_09073.WordRAMEmitProp
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Word-RAM Transition-Relation Output Emitters (`emitTransRhsCode`, `emitTransCode`)

This module implements and verifies the transition-relation Word-RAM output emitters
`emitTransRhsCode` and `emitTransCode` for **Theorem 1 (`polynomial_time_encoding`)** of
Cox and Leasure, *Model Checking Regular Language Constraints* (`arXiv:1708.09073`).

## Main definitions

* `Papers.arxiv_1708_09073.emitTransRhsCode`, `Papers.arxiv_1708_09073.transRPN`,
  `Papers.arxiv_1708_09073.emitTransCode`.

## Main results

* `Papers.arxiv_1708_09073.exec_emitTransRhs`, `Papers.arxiv_1708_09073.exec_emitTrans`.
-/

public section

namespace Papers.arxiv_1708_09073

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.WordRAM

/-- Word-RAM subroutine emitting `transRhsRPN d M q nt` at `rOutPos` for `q = rLo < M = rNextSt`,
preserving `rLo`, `rQ2`, and all persistent registers except `rOutPos`. -/
def emitTransRhsCode (d : ℕ) : Code .standard 26 :=
  if d = 0 then
    ram[
      rT1 ← #0;
      *rOutPos ← rT1;
      rT1 ← #1;
      rOutPos ← rOutPos + rT1
    ]
  else
    ram[
      rK ← #0;
      rHi ← #d;
      while rK < rHi do [
        ⟪emitSymEqCode d⟫;
        rMid ← #1;
        rV ← #0;
        while rV < rNextSt do [
          rT1 ← #d;
          rT1 ← rLo * rT1;
          rT1 ← rT1 + rK;
          rT1 ← rT1 * rS;
          rT1 ← rT1 + rV;
          rT1 ← rNTrans + rT1;
          rT1 ← *rT1;
          rT2 ← #1;
          if rT1 = rT2 then [
            rT1 ← #(5 + Nat.clog 2 d);
            rT1 ← rT1 + rNextSt;
            rT1 ← rT1 + rV;
            *rOutPos ← rT1;
            rOutPos ← rOutPos + rT2;
            if rMid = rT2 then [
              rMid ← #0
            ] else [
              rT1 ← #4;
              *rOutPos ← rT1;
              rOutPos ← rOutPos + rT2
            ]
          ] else [ rT1 ← #0 ];
          rV ← rV + rT2
        ];
        rT2 ← #1;
        if rMid = rT2 then [
          rT1 ← #0;
          *rOutPos ← rT1;
          rOutPos ← rOutPos + rT2
        ] else [ rT1 ← #0 ];
        rT1 ← #3;
        *rOutPos ← rT1;
        rOutPos ← rOutPos + rT2;
        rT1 ← #0;
        if rT1 < rK then [
          rT1 ← #4;
          *rOutPos ← rT1;
          rOutPos ← rOutPos + rT2
        ] else [ rT1 ← #0 ];
        rK ← rK + rT2
      ]
    ]

private theorem emitTransRhs_time_le (d M : ℕ) :
    2 + (d * (24 * Nat.clog 2 d + 8 + (2 + (M * (22 + 2) + 2) + 14) + 2) + 2) ≤
      d * (24 * Nat.clog 2 d + 24 * M + 32) + 8 := by
  have : 24 * Nat.clog 2 d + 8 + (2 + (M * (22 + 2) + 2) + 14) + 2 =
      24 * Nat.clog 2 d + 24 * M + 28 := by ring
  rw [this]
  have h1 : d * (24 * Nat.clog 2 d + 24 * M + 28) ≤
      d * (24 * Nat.clog 2 d + 24 * M + 32) := Nat.mul_le_mul_left d (by omega)
  omega

/-- Specification of `emitTransRhsCode d`: appends `transRhsRPN d M q nt` at `rOutPos`,
preserving `rLo`, `rQ2`, all persistent registers except `rOutPos`, and all memory below
`outBase0 + pref.length`. -/
theorem exec_emitTransRhs {d L w M q outBase0 : ℕ} {nt : ℕ → ℕ → ℕ → Bool}
    {pref : List ℕ} {x : Data 26}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L)) (hregs : RegsOk d L x)
    (hM : x.regs rNextSt = M) (hMS : M ≤ stride L)
    (hq : x.regs rLo = q) (hqM : q < M)
    (houtBase : baseOut d L ≤ outBase0)
    (houtPos : x.regs rOutPos = outBase0 + pref.length)
    (houtFit : outBase0 + pref.length + d * (3 * Nat.clog 2 d + 2 * M + 4) + 8 ≤ maxVal d L)
    (hpref : Block.HoldsList outBase0 pref x.mem)
    (hnt : ∀ a < d, ∀ q' < M,
      x.mem (baseNTrans d L + (q * d + a) * stride L + q') = (nt q a q').toNat) :
    ∃ y, ExecWithin w (emitTransRhsCode d) x y
        (d * (24 * Nat.clog 2 d + 24 * M + 32) + 8) ∧
      PreservesExceptOutPos x y ∧
      y.regs rLo = q ∧ y.regs rQ2 = x.regs rQ2 ∧
      y.regs rOutPos = outBase0 + (pref ++ transRhsRPN d M q nt).length ∧
      Block.HoldsList outBase0 (pref ++ transRhsRPN d M q nt) y.mem ∧
      (∀ addr, addr < outBase0 + pref.length → y.mem addr = x.mem addr) := by
  let k := Nat.clog 2 d
  have houtFit' : outBase0 + pref.length + d * (3 * k + 2 * M + 4) + 8 ≤ maxVal d L := houtFit
  have h1fit : Fits w 1 := fits_of_le_200 hfit (by decide)
  have h3fit : Fits w 3 := fits_of_le_200 hfit (by decide)
  have h4fit : Fits w 4 := fits_of_le_200 hfit (by decide)
  have hdfit : Fits w d := fits_of_le_maxVal hfit (by have := d_add_le_maxVal d L; omega)
  have hk_le : k ≤ d := clog_two_le d
  have h5kfit : Fits w (5 + k) := fits_of_le_maxVal hfit (by have := d_add_le_maxVal d L; omega)
  unfold emitTransRhsCode
  by_cases hd0 : d = 0
  · subst hd0
    simp only [↓reduceIte]
    have hf_o1 : Fits w (outBase0 + pref.length + 1) := fits_of_le_maxVal hfit (by omega)
    wram_exec [houtPos, h1fit, hf_o1]
    wram_simp [hq]
    refine ⟨fun r hr hne => ?_, ?_, ?_, ?_⟩
    · have h1 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
      simp [h1, hne]
    · simp [transRhsRPN_eq_orChain, rpnOrChain_nil]; omega
    · simpa [transRhsRPN_eq_orChain, rpnOrChain_nil] using hpref.append_one 0
    · intro addr hlt
      simp only [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega)]
  · simp only [hd0, ↓reduceIte]
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    let nextItems (a m : ℕ) : List (List ℕ) :=
      ((List.range m).filter fun q' => nt q a q').map fun q' => [5 + (M + k + q')]
    let symBranch (a : ℕ) : List ℕ :=
      rpnSymEq M k a ++ rpnOrChain (nextItems a M) ++ [3]
    let branches (ja : ℕ) : List (List ℕ) := (List.range ja).map symBranch
    have hlen_next : ∀ a m, m ≤ M → (rpnOrStream (nextItems a m)).length ≤ 2 * m := by
      intro a m hm
      have h := rpnOrStream_length_le_of_le (B := 1) (ls := nextItems a m) (by
        intro s hs; rw [List.mem_map] at hs; rcases hs with ⟨_, _, rfl⟩; simp)
      have hfl : ((List.range m).filter fun q' => nt q a q').length ≤ m :=
        (List.length_filter_le _ _).trans (by simp)
      simp only [nextItems, List.length_map] at h ⊢
      omega
    have hlen_br : ∀ ja, ja ≤ d →
        (rpnOrStream (branches ja)).length ≤ ja * (3 * k + 2 * M + 4) := by
      intro ja _
      have h := rpnOrStream_length_le_of_le (B := 3 * k + 2 * M + 3) (ls := branches ja) (by
        intro s hs
        rw [List.mem_map] at hs
        rcases hs with ⟨a, _, rfl⟩
        have h1 := rpnSymEq_length_le M k a
        have h2 := hlen_next a M le_rfl
        have h3 : (rpnOrChain (nextItems a M)).length ≤ 2 * M + 1 := by
          rw [rpnOrChain_eq_stream]
          cases (nextItems a M).isEmpty <;> simp; omega
        simp only [symBranch, List.length_append, List.length_cons, List.length_nil]
        omega)
      simp only [branches, List.length_map, List.length_range] at h
      exact h
    wram_exec [hdfit]
    let Pa (ja : ℕ) (y : Data 26) : Prop :=
      ja ≤ d ∧ PreservesExceptOutPos x y ∧
      y.regs rLo = q ∧ y.regs rHi = d ∧ y.regs rQ2 = x.regs rQ2 ∧
      y.regs rOutPos = outBase0 + (pref ++ rpnOrStream (branches ja)).length ∧
      Block.HoldsList outBase0 (pref ++ rpnOrStream (branches ja)) y.mem ∧
      (∀ addr, addr < outBase0 + pref.length → y.mem addr = x.mem addr)
    refine WP.of_spec (ExecWithin.loop_count
      (T := 24 * k + 8 + (2 + (M * (22 + 2) + 2) + 14))
      (index := rK) (limit := rHi) Pa (fun y hPa => hPa.2.2.2.1) ?_
      (by wram_simp; exact Nat.zero_le d) ?_) ?_
    · intro y hPa hlta
      rcases hPa with ⟨hja, hpres, hyLo, hyHi, hyQ2, hyOut, hhold, hframe⟩
      set a := y.regs rK with ha_def
      have ha_lt : a < d := hlta
      have hry := hregs.of_preserves (fun r hr =>
        hpres r (by omega) (reg_ne_of_val_lt hr (by decide)))
      have hM_y : y.regs rNextSt = M := (hpres rNextSt (by decide) (by decide)).trans hM
      have hbr_le := hlen_br a (by omega)
      have hmul_a : (a + 1) * (3 * k + 2 * M + 4) ≤ d * (3 * k + 2 * M + 4) :=
        Nat.mul_le_mul_right _ ha_lt
      have hmul_step : (a + 1) * (3 * k + 2 * M + 4) =
          a * (3 * k + 2 * M + 4) + (3 * k + 2 * M + 4) := by ring
      apply WP.exists_execWithin
      apply WP.seq
      refine WP.of_spec (exec_emitSymEq (d := d) (L := L) (M := M) (a := a) (outBase0 := outBase0)
        hL hfit hM_y hMS rfl ha_lt hyOut (by simp only [List.length_append]; omega) hhold) ?_
      rintro y₁ ⟨hpres₁, hy₁Lo, hy₁Hi, hy₁K, hy₁Q2, hy₁Out, hhold₁, hframe₁⟩
      rw [hyLo] at hy₁Lo; rw [hyHi] at hy₁Hi; rw [hyQ2] at hy₁Q2
      have hpres₁' : PreservesExceptOutPos x y₁ := fun r hr hne =>
        (hpres₁ r hr hne).trans (hpres r hr hne)
      have hframe₁' : ∀ addr, addr < outBase0 + pref.length → y₁.mem addr = x.mem addr :=
        fun addr hlt => by
          rw [hframe₁ addr (by simp only [List.length_append]; omega), hframe addr hlt]
      have hM_y₁ : y₁.regs rNextSt = M := (hpres₁' rNextSt (by decide) (by decide)).trans hM
      let pref₁ := pref ++ rpnOrStream (branches a) ++ rpnSymEq M k a
      have hpref₁_len : pref₁.length ≤ pref.length + a * (3 * k + 2 * M + 4) + (3 * k + 1) := by
        have := rpnSymEq_length_le M k a
        simp only [pref₁, List.length_append]; omega
      have hhold₁' : Block.HoldsList outBase0 pref₁ y₁.mem := by
        simpa [pref₁, List.append_assoc] using hhold₁
      have hy₁Out' : y₁.regs rOutPos = outBase0 + pref₁.length := by
        simpa [pref₁, List.append_assoc] using hy₁Out
      wram_exec [h1fit]
      -- Inner loop over q' = rV ∈ [0, M)
      let Pv (jv : ℕ) (z : Data 26) : Prop :=
        jv ≤ M ∧ PreservesExceptOutPos x z ∧
        z.regs rLo = q ∧ z.regs rHi = d ∧ z.regs rK = a ∧ z.regs rQ2 = x.regs rQ2 ∧
        z.regs rMid = (nextItems a jv).isEmpty.toNat ∧
        z.regs rOutPos = outBase0 + (pref₁ ++ rpnOrStream (nextItems a jv)).length ∧
        Block.HoldsList outBase0 (pref₁ ++ rpnOrStream (nextItems a jv)) z.mem ∧
        (∀ addr, addr < outBase0 + pref.length → z.mem addr = x.mem addr)
      refine WP.of_spec (ExecWithin.loop_count (T := 22) (index := rV) (limit := rNextSt) Pv
        (fun z hPv => (hPv.2.1 rNextSt (by decide) (by decide)).trans hM) ?_
        (by wram_simp; exact Nat.zero_le M) ?_) ?_
      · intro z hPv hltv
        rcases hPv with ⟨hjv, hpresz, hzLo, hzHi, hzK, hzQ2, hzMid, hzOut, hholdz, hfrz⟩
        set q' := z.regs rV with hq'_def
        have hq'_lt : q' < M := hltv
        have hq_S : q < stride L := by omega
        have hq'_S : q' < stride L := by omega
        have hrz := hregs.of_preserves (fun r hr =>
          hpresz r (by omega) (reg_ne_of_val_lt hr (by decide)))
        have hM_z : z.regs rNextSt = M := (hpresz rNextSt (by decide) (by decide)).trans hM
        have hnt_lt_out : baseNTrans d L + ((q * d + a) * stride L + q') < outBase0 +
          pref.length := by
          have h1 : q * d + a + 1 ≤ stride L * d := by
            have : (q + 1) * d ≤ stride L * d := Nat.mul_le_mul_right d hq_S
            have : (q + 1) * d = q * d + d := by ring
            omega
          have h2 : (q * d + a + 1) * stride L ≤ stride L * d * stride L :=
            Nat.mul_le_mul_right _ h1
          have h3 : (q * d + a + 1) * stride L = (q * d + a) * stride L + stride L := by ring
          have h4 : baseOut d L = baseNTrans d L + stride L * d * stride L := rfl
          omega
        have hnt_eq : z.mem (baseNTrans d L + ((q * d + a) * stride L + q')) =
          (nt q a q').toNat := by
          rw [hfrz _ hnt_lt_out]
          simpa [Nat.add_assoc] using hnt a ha_lt q' hq'_lt
        have hst_le := hlen_next a q' (by omega)
        have hf_qd : Fits w (q * d) := fits_of_le_maxVal hfit (by
          have := ud_add_a_le_maxVal hL hq_S ha_lt; omega)
        have hf_qda : Fits w (q * d + a) :=
          fits_of_le_maxVal hfit (ud_add_a_le_maxVal hL hq_S ha_lt)
        have hf_qdaS : Fits w ((q * d + a) * stride L) := fits_of_le_maxVal hfit (by
          have := triple_le_maxVal hL hq_S ha_lt hq'_S; omega)
        have hf_qdaSq : Fits w ((q * d + a) * stride L + q') :=
          fits_of_le_maxVal hfit (triple_le_maxVal hL hq_S ha_lt hq'_S)
        have hf_nt : Fits w (baseNTrans d L + ((q * d + a) * stride L + q')) :=
          fits_of_le_maxVal hfit (by have := addr_nTrans_le hL hq_S ha_lt hq'_S; omega)
        have hf_ntv : Fits w (z.mem (baseNTrans d L + ((q * d + a) * stride L + q'))) :=
          fits_of_le_200 hfit (by rw [hnt_eq]; have := Bool.toNat_le (nt q a q'); omega)
        have hf_5kM : Fits w (5 + k + M) := fits_of_le_maxVal hfit (by
          have h1 : 2 * L ≤ 2 * (L * L) := Nat.mul_le_mul_left 2 (Nat.le_mul_self L)
          have hpos : 1 ≤ (d + 1) * (Nat.clog 2 d + 1) :=
            Nat.mul_pos (Nat.succ_pos d) (Nat.succ_pos _)
          have h2 : 4 ≤ 100 * (d + 1) * (Nat.clog 2 d + 1) := by rw [Nat.mul_assoc]; omega
          have h3 : 4 * (L * L) ≤ 100 * (d + 1) * (Nat.clog 2 d + 1) * (L * L) :=
            Nat.mul_le_mul_right (L * L) h2
          have : stride L = 2 * L := rfl
          have := maxVal_eq_poly d L
          omega)
        have hf_tok : Fits w (5 + k + M + q') := fits_of_le_maxVal hfit (by
          have h1 : 2 * L ≤ 2 * (L * L) := Nat.mul_le_mul_left 2 (Nat.le_mul_self L)
          have hpos : 1 ≤ (d + 1) * (Nat.clog 2 d + 1) :=
            Nat.mul_pos (Nat.succ_pos d) (Nat.succ_pos _)
          have h2 : 4 ≤ 100 * (d + 1) * (Nat.clog 2 d + 1) := by rw [Nat.mul_assoc]; omega
          have h3 : 4 * (L * L) ≤ 100 * (d + 1) * (Nat.clog 2 d + 1) * (L * L) :=
            Nat.mul_le_mul_right (L * L) h2
          have : stride L = 2 * L := rfl
          have := maxVal_eq_poly d L
          omega)
        have hf_o1 : Fits w (outBase0 + (pref₁ ++ rpnOrStream (nextItems a q')).length + 1) :=
          fits_of_le_maxVal hfit (by simp only [List.length_append]; omega)
        have hf_o2 : Fits w (outBase0 + (pref₁ ++ rpnOrStream (nextItems a q')).length + 1 + 1) :=
          fits_of_le_maxVal hfit (by simp only [List.length_append]; omega)
        have hf_q'1 : Fits w (q' + 1) := fits_of_le_maxVal hfit (u_add_one_le_maxVal hL hq'_S)
        have hni_succ : nextItems a (q' + 1) =
            if nt q a q' then nextItems a q' ++ [[5 + (M + k + q')]] else nextItems a q' := by
          simp only [nextItems, List.range_succ, List.filter_append, List.filter_cons,
            List.filter_nil]
          cases nt q a q' <;> simp
        have htok_eq : 5 + Nat.clog 2 d + M + q' = 5 + (M + k + q') := by dsimp [k]; omega
        cases hnt_b : nt q a q'
        · -- nt q a q' = false
          have hnt_0 : z.mem (baseNTrans d L + ((q * d + a) * stride L + q')) = 0 := by
            simpa [hnt_b] using hnt_eq
          wram_exec [hrz.hS, hrz.hNTrans, hM_z, hzLo, hzK, hzMid, hzOut, h1fit, h4fit, hdfit,
            h5kfit, hf_qd, hf_qda, hf_qdaS, hf_qdaSq, hf_nt, hf_ntv, hf_5kM, hf_tok, hf_o1, hf_o2,
            hf_q'1, hnt_0, ← hq'_def]
          dsimp only [Pv]
          wram_simp [hzLo, hzHi, hzK, hzQ2, hzMid, hzOut, ← hq'_def]
          refine ⟨by omega, fun r hr hne => ?_, ?_, ?_, ?_, hfrz⟩
          · have h1 : r ≠ rV := reg_ne_of_lt hr (by decide)
            have h2 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
            have h3 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
            rw [← hpresz r hr hne]; simp [h1, h2, h3]
          · rw [hni_succ, hnt_b]; rfl
          · rw [hni_succ, hnt_b]; rfl
          · simpa [hni_succ, hnt_b] using hholdz
        · -- nt q a q' = true
          have hnt_1 : z.mem (baseNTrans d L + ((q * d + a) * stride L + q')) = 1 := by
            simpa [hnt_b] using hnt_eq
          cases hemp : (nextItems a q').isEmpty
          · -- first = false
            have hzMid0 : z.regs rMid = 0 := by simpa [hemp] using hzMid
            wram_exec [hrz.hS, hrz.hNTrans, hM_z, hzLo, hzK, hzMid0, hzOut, h1fit, h4fit, hdfit,
              h5kfit, hf_qd, hf_qda, hf_qdaS, hf_qdaSq, hf_nt, hf_ntv, hf_5kM, hf_tok, hf_o1,
              hf_o2, hf_q'1, hnt_1, ← hq'_def]
            dsimp only [Pv]
            wram_simp [hzLo, hzHi, hzK, hzQ2, ← hq'_def]
            refine ⟨by omega, fun r hr hne => ?_, ?_, ?_, ?_, ?_⟩
            · have h1 : r ≠ rV := reg_ne_of_lt hr (by decide)
              have h2 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
              have h3 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
              rw [← hpresz r hr hne]; simp [h1, h2, h3, hne]
            · rw [hzMid0, hni_succ]; simp [hnt_b]
            · rw [hni_succ]; simp [hnt_b, rpnOrStream_append_singleton, hemp,
                List.length_append]; omega
            · rw [hni_succ]; simp only [hnt_b, ↓reduceIte, rpnOrStream_append_singleton, hemp,
                Bool.false_eq_true]
              rw [htok_eq]
              have h1 := hholdz.append_one (5 + (M + k + q'))
              have h2 := h1.append_one 4
              have haddr : outBase0 + (pref₁ ++ rpnOrStream (nextItems a q')).length + 1 =
                  outBase0 +
                    (pref₁ ++ rpnOrStream (nextItems a q') ++ [5 + (M + k + q')]).length := by
                simp only [List.length_append, List.length_singleton]; omega
              rw [haddr]
              simpa [List.append_assoc] using h2
            · intro addr hlt'
              simp only [Data.set_mem, Data.write_mem]
              rw [Function.update_of_ne (by simp only [List.length_append, pref₁]; omega),
                Function.update_of_ne (by simp only [List.length_append, pref₁]; omega),
                hfrz addr hlt']
          · -- first = true
            have hzMid1 : z.regs rMid = 1 := by simpa [hemp] using hzMid
            have hnil : rpnOrStream (nextItems a q') = [] := by
              rw [List.isEmpty_iff.mp hemp]; rfl
            wram_exec [hrz.hS, hrz.hNTrans, hM_z, hzLo, hzK, hzMid1, hzOut, h1fit, h4fit, hdfit,
              h5kfit, hf_qd, hf_qda, hf_qdaS, hf_qdaSq, hf_nt, hf_ntv, hf_5kM, hf_tok, hf_o1,
              hf_o2, hf_q'1, hnt_1, ← hq'_def]
            dsimp only [Pv]
            wram_simp [hzLo, hzHi, hzK, hzQ2, ← hq'_def]
            refine ⟨by omega, fun r hr hne => ?_, ?_, ?_, ?_, ?_⟩
            · have h1 : r ≠ rV := reg_ne_of_lt hr (by decide)
              have h2 : r ≠ rMid := reg_ne_of_lt hr (by decide)
              have h3 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
              have h4 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
              rw [← hpresz r hr hne]; simp [h1, h2, h3, h4, hne]
            · simp [hni_succ, hnt_b]
            · rw [hni_succ]; simp [hnt_b, rpnOrStream_append_singleton, hemp, hnil]; omega
            · rw [hni_succ]; simp only [hnt_b, ↓reduceIte, rpnOrStream_append_singleton, hemp]
              rw [htok_eq]
              have h1 := (by simpa [hnil] using hholdz :
                Block.HoldsList outBase0 pref₁ z.mem).append_one (5 + (M + k + q'))
              simpa [hnil] using h1
            · intro addr hlt'
              simp only [Data.set_mem, Data.write_mem]
              rw [Function.update_of_ne (by simp only [List.length_append, pref₁]; omega),
                hfrz addr hlt']
      · dsimp only [Pv]
        wram_simp [hy₁Lo, hy₁Hi, hy₁K, hy₁Q2, hy₁Out']
        refine ⟨Nat.zero_le M, fun r hr hne => ?_, by simp [nextItems],
          by simp [nextItems, rpnOrStream_nil],
          by simpa [nextItems, rpnOrStream_nil] using hhold₁', hframe₁'⟩
        have h1 : r ≠ rMid := reg_ne_of_lt hr (by decide)
        have h2 : r ≠ rV := reg_ne_of_lt hr (by decide)
        rw [← hpres₁' r hr hne]; simp [h1, h2]
      · rintro z ⟨⟨_, hpresz, hzLo, hzHi, hzK, hzQ2, hzMid, hzOut, hholdz, hfrz⟩, _⟩
        have hlen_M := hlen_next a M le_rfl
        have hf_o1 : Fits w (outBase0 + (pref₁ ++ rpnOrStream (nextItems a M)).length + 1) :=
          fits_of_le_maxVal hfit (by simp only [List.length_append]; omega)
        have hf_o2 : Fits w (outBase0 + (pref₁ ++ rpnOrStream (nextItems a M)).length + 1 + 1) :=
          fits_of_le_maxVal hfit (by simp only [List.length_append]; omega)
        have hf_o3 : Fits w (outBase0 + (pref₁ ++ rpnOrStream (nextItems a M)).length + 1 + 1 +
          1) :=
          fits_of_le_maxVal hfit (by simp only [List.length_append]; omega)
        have hf_a1 : Fits w (a + 1) := fits_of_le_maxVal hfit (by
          have := d_add_le_maxVal d L; omega)
        have hbr_succ : branches (a + 1) = branches a ++ [symBranch a] := by
          simp only [branches, List.range_succ, List.map_append, List.map_singleton]
        cases hemp_n : (nextItems a M).isEmpty
        · -- nextItems nonempty
          have hzMid0 : z.regs rMid = 0 := by simpa [hemp_n] using hzMid
          have hchain : rpnOrChain (nextItems a M) = rpnOrStream (nextItems a M) := by
            rw [rpnOrChain_eq_stream, hemp_n]; rfl
          by_cases ha0 : a = 0
          · have hlt0 : ¬ (0 < a) := by omega
            have hpref₁_0 : pref₁ = pref ++ rpnSymEq M k 0 := by
              simp [pref₁, ha0, branches, rpnOrStream_nil]
            wram_exec [hzK, hzMid0, hzOut, h1fit, h3fit, h4fit, hf_o1, hf_o2, hf_o3, hf_a1, hlt0]
            dsimp only [Pa]
            wram_simp [hzLo, hzHi, hzK, hzQ2]
            refine ⟨by omega, fun r hr hne => ?_, ?_, ?_, ?_⟩
            · have h1 : r ≠ rK := reg_ne_of_lt hr (by decide)
              have h2 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
              have h3 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
              rw [← hpresz r hr hne]; simp [h1, h2, h3, hne]
            · rw [hpref₁_0]; rw [ha0] at hchain ⊢
              simp only [Nat.zero_add, branches, List.range_one, List.map_singleton,
                rpnOrStream_singleton, symBranch, hchain, List.length_append, List.length_singleton]
              omega
            · rw [hpref₁_0] at hholdz ⊢; rw [ha0] at hchain hholdz ⊢
              have h1 := hholdz.append_one 3
              simpa [Data.set_mem, Data.write_mem, branches, symBranch, rpnOrStream_singleton,
                hchain, List.append_assoc] using h1
            · intro addr hlt'
              simp only [Data.set_mem, Data.write_mem]
              rw [Function.update_of_ne (by simp only [List.length_append, pref₁]; omega),
                hfrz addr hlt']
          · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
            have hemp_b : (branches a).isEmpty = false := by
              simp only [branches, List.isEmpty_eq_false_iff_exists_mem, List.mem_map,
                List.mem_range]
              exact ⟨symBranch 0, 0, ha_pos, rfl⟩
            wram_exec [hzK, hzMid0, hzOut, h1fit, h3fit, h4fit, hf_o1, hf_o2, hf_o3, hf_a1, ha_pos]
            dsimp only [Pa]
            wram_simp [hzLo, hzHi, hzK, hzQ2]
            refine ⟨by omega, fun r hr hne => ?_, ?_, ?_, ?_⟩
            · have h1 : r ≠ rK := reg_ne_of_lt hr (by decide)
              have h2 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
              have h3 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
              rw [← hpresz r hr hne]; simp [h1, h2, h3, hne]
            · rw [hbr_succ, rpnOrStream_append_singleton, hemp_b]
              simp only [Bool.false_eq_true, ↓reduceIte, symBranch, hchain, pref₁,
                List.length_append, List.length_singleton]
              omega
            · rw [hbr_succ, rpnOrStream_append_singleton, hemp_b]
              simp only [Bool.false_eq_true, ↓reduceIte]
              have h1 := hholdz.append_one 3
              have h2 := h1.append_one 4
              simpa [Data.set_mem, Data.write_mem, symBranch, hchain, pref₁, List.append_assoc,
                Nat.add_assoc] using h2
            · intro addr hlt'
              simp only [Data.set_mem, Data.write_mem]
              rw [Function.update_of_ne (by simp only [List.length_append, pref₁]; omega),
                Function.update_of_ne (by simp only [List.length_append, pref₁]; omega),
                hfrz addr hlt']
        · -- nextItems empty
          have hzMid1 : z.regs rMid = 1 := by simpa [hemp_n] using hzMid
          have hnil_n : rpnOrStream (nextItems a M) = [] := by
            rw [List.isEmpty_iff.mp hemp_n]; rfl
          have hchain : rpnOrChain (nextItems a M) = [0] := by
            rw [rpnOrChain_eq_stream, hemp_n]; rfl
          by_cases ha0 : a = 0
          · have hlt0 : ¬ (0 < a) := by omega
            have hpref₁_0 : pref₁ = pref ++ rpnSymEq M k 0 := by
              simp [pref₁, ha0, branches, rpnOrStream_nil]
            wram_exec [hzK, hzMid1, hzOut, h1fit, h3fit, h4fit, hf_o1, hf_o2, hf_o3, hf_a1, hlt0]
            dsimp only [Pa]
            wram_simp [hzLo, hzHi, hzK, hzQ2]
            refine ⟨by omega, fun r hr hne => ?_, ?_, ?_, ?_⟩
            · have h1 : r ≠ rK := reg_ne_of_lt hr (by decide)
              have h2 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
              have h3 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
              rw [← hpresz r hr hne]; simp [h1, h2, h3, hne]
            · rw [hpref₁_0]; rw [ha0] at hchain hnil_n ⊢
              rw [hnil_n]
              simp only [Nat.zero_add, branches, List.range_one, List.map_singleton,
                rpnOrStream_singleton, symBranch, hchain, List.length_append, List.length_singleton,
                List.length_nil]
              omega
            · rw [hpref₁_0] at hholdz ⊢; rw [ha0] at hchain hnil_n hholdz ⊢
              rw [hnil_n] at hholdz ⊢
              have h1 := (by simpa using hholdz :
                Block.HoldsList outBase0 (pref ++ rpnSymEq M k 0) z.mem).append_one 0
              have h2 := h1.append_one 3
              simpa [Data.set_mem, Data.write_mem, branches, symBranch, rpnOrStream_singleton,
                hchain, List.append_assoc, Nat.add_assoc] using h2
            · intro addr hlt'
              simp only [Data.set_mem, Data.write_mem]
              rw [Function.update_of_ne (by simp only [List.length_append, pref₁]; omega),
                Function.update_of_ne (by simp only [List.length_append, pref₁]; omega),
                hfrz addr hlt']
          · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
            have hemp_b : (branches a).isEmpty = false := by
              simp only [branches, List.isEmpty_eq_false_iff_exists_mem, List.mem_map,
                List.mem_range]
              exact ⟨symBranch 0, 0, ha_pos, rfl⟩
            wram_exec [hzK, hzMid1, hzOut, h1fit, h3fit, h4fit, hf_o1, hf_o2, hf_o3, hf_a1, ha_pos]
            dsimp only [Pa]
            wram_simp [hzLo, hzHi, hzK, hzQ2]
            refine ⟨by omega, fun r hr hne => ?_, ?_, ?_, ?_⟩
            · have h1 : r ≠ rK := reg_ne_of_lt hr (by decide)
              have h2 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
              have h3 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
              rw [← hpresz r hr hne]; simp [h1, h2, h3, hne]
            · rw [hbr_succ, rpnOrStream_append_singleton, hemp_b]
              simp only [Bool.false_eq_true, ↓reduceIte, symBranch, hchain, hnil_n, pref₁,
                List.append_nil, List.length_append, List.length_singleton]
              omega
            · rw [hbr_succ, rpnOrStream_append_singleton, hemp_b]
              simp only [Bool.false_eq_true, ↓reduceIte]
              have h1 := (by simpa [hnil_n] using hholdz :
                Block.HoldsList outBase0 pref₁ z.mem).append_one 0
              have h2 := h1.append_one 3
              have h3 := h2.append_one 4
              simpa [Data.set_mem, Data.write_mem, symBranch, hchain, hnil_n, pref₁,
                List.append_assoc, Nat.add_assoc] using h3
            · intro addr hlt'
              simp only [Data.set_mem, Data.write_mem]
              rw [Function.update_of_ne (by simp only [List.length_append, pref₁]; omega),
                Function.update_of_ne (by simp only [List.length_append, pref₁]; omega),
                Function.update_of_ne (by simp only [List.length_append, pref₁]; omega),
                hfrz addr hlt']
    · dsimp only [Pa]
      wram_simp [hq, houtPos]
      refine ⟨Nat.zero_le d, fun r hr hne => ?_, by simp [branches, rpnOrStream_nil],
        by simpa [branches, rpnOrStream_nil] using hpref, fun _ _ => trivial⟩
      have h1 : r ≠ rK := reg_ne_of_lt hr (by decide)
      have h2 : r ≠ rHi := reg_ne_of_lt hr (by decide)
      simp [h1, h2]
    · rintro y ⟨⟨_, hpres, hyLo, _, hyQ2, hyOut, hhold, hframe⟩, _⟩
      have hfinal : rpnOrStream (branches d) = transRhsRPN d M q nt := by
        rw [transRhsRPN_eq_orChain, rpnOrChain_eq_stream]
        have hemp : (branches d).isEmpty = false := by
          simp only [branches, List.isEmpty_eq_false_iff_exists_mem, List.mem_map, List.mem_range]
          exact ⟨symBranch 0, 0, hdpos, rfl⟩
        simp only [branches, symBranch, nextItems, k, hemp, Bool.false_eq_true, ↓reduceIte]
      rw [hfinal] at hyOut hhold
      refine ⟨?_, hpres, hyLo, hyQ2, hyOut, hhold, hframe⟩
      wram_simp
      have h1 : d * (24 * k + 8 + (2 + (M * 24 + 2) + 14) + 2) ≤
          d * (24 * Nat.clog 2 d + 24 * M + 32) :=
        Nat.mul_le_mul_left d (by dsimp [k]; omega)
      omega

/-! ### Subroutine 9: `emitTransCode` -/

/-- Full transition-relation RPN token list for state count `M`, alphabet `Fin d`, and transition
matrix `nt : ℕ → ℕ → ℕ → Bool`. -/
@[expose] def transRPN (d M : ℕ) (nt : ℕ → ℕ → ℕ → Bool) : List ℕ :=
  rpnAndChain ((List.range M).map fun q => rpnFormulaIff [5 + q] (transRhsRPN d M q nt))

/-- Expansion of `transRPN` as an `rpnAndChain` over state rows. -/
theorem transRPN_eq_andChain (d M : ℕ) (nt : ℕ → ℕ → ℕ → Bool) :
    transRPN d M nt =
      rpnAndChain ((List.range M).map fun q => rpnFormulaIff [5 + q] (transRhsRPN d M q nt)) := rfl

/-- Length upper bound for `transRPN d M nt`. -/
theorem transRPN_length_le (d M : ℕ) (nt : ℕ → ℕ → ℕ → Bool) :
    (transRPN d M nt).length ≤ M * (2 * d * (3 * Nat.clog 2 d + 2 * M + 4) + 10) + 1 := by
  unfold transRPN
  have h := rpnAndChain_length_le_of_le (B := 2 * d * (3 * Nat.clog 2 d + 2 * M + 4) + 9)
    (ls := (List.range M).map fun q => rpnFormulaIff [5 + q] (transRhsRPN d M q nt)) (by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨q, _, rfl⟩
    have hr := transRhsRPN_length_le d M q nt
    have hmul2 : 2 * d * (3 * Nat.clog 2 d + 2 * M + 4) =
        2 * (d * (3 * Nat.clog 2 d + 2 * M + 4)) := by ring
    simp only [rpnFormulaIff_eq_append, List.length_append, List.length_cons, List.length_nil]
    omega)
  simp only [List.length_map, List.length_range] at h
  exact h

/-- Word-RAM subroutine emitting `[transLen] ++ transRPN d M nt` at `rOutPos` from the global
`nfaTrans` 3D bit matrix. -/
def emitTransCode (d : ℕ) : Code .standard 26 :=
  ram[
    rQ2 ← rOutPos;
    rT1 ← #1;
    rOutPos ← rOutPos + rT1;
    rT2 ← #0;
    if rNextSt = rT2 then [
      *rOutPos ← rT1;
      rOutPos ← rOutPos + rT1
    ] else [
      rLo ← #0;
      while rLo < rNextSt do [
        rT2 ← #5;
        rT2 ← rT2 + rLo;
        *rOutPos ← rT2;
        rT1 ← #1;
        rOutPos ← rOutPos + rT1;
        ⟪emitTransRhsCode d⟫;
        rT1 ← #1;
        rT2 ← #3;
        *rOutPos ← rT2;
        rOutPos ← rOutPos + rT1;
        rT2 ← #5;
        rT2 ← rT2 + rLo;
        *rOutPos ← rT2;
        rOutPos ← rOutPos + rT1;
        rT2 ← #2;
        *rOutPos ← rT2;
        rOutPos ← rOutPos + rT1;
        ⟪emitTransRhsCode d⟫;
        rT1 ← #1;
        rT2 ← #2;
        *rOutPos ← rT2;
        rOutPos ← rOutPos + rT1;
        rT2 ← #3;
        *rOutPos ← rT2;
        rOutPos ← rOutPos + rT1;
        rT2 ← #4;
        *rOutPos ← rT2;
        rOutPos ← rOutPos + rT1;
        rT2 ← #0;
        if rT2 < rLo then [
          rT2 ← #3;
          *rOutPos ← rT2;
          rOutPos ← rOutPos + rT1
        ] else [ rT2 ← #0 ];
        rLo ← rLo + rT1
      ]
    ];
    rT1 ← #1;
    rT2 ← rOutPos - rQ2;
    rT2 ← rT2 - rT1;
    *rQ2 ← rT2
  ]

private theorem emitTrans_time_le (d M : ℕ) :
    let Trhs := d * (24 * Nat.clog 2 d + 24 * M + 32) + 8
    10 + (M * (2 * Trhs + 36 + 2) + 2) ≤ M * (2 * Trhs + 40) + 20 := by
  intro Trhs
  have h1 : M * (2 * Trhs + 36 + 2) ≤ M * (2 * Trhs + 40) := Nat.mul_le_mul_left M (by omega)
  omega

/-- Specification of `emitTransCode d`: emits `[transRPN.length] ++ transRPN d M nt` at `rOutPos`,
preserving all persistent registers except `rOutPos` and all memory below `outBase0 +
  pref.length`. -/
theorem exec_emitTrans {d L w M outBase0 : ℕ} {nt : ℕ → ℕ → ℕ → Bool} {pref : List ℕ}
    {x : Data 26}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L)) (hregs : RegsOk d L x)
    (hM : x.regs rNextSt = M) (hMS : M ≤ stride L)
    (houtBase : baseOut d L ≤ outBase0)
    (houtPos : x.regs rOutPos = outBase0 + pref.length)
    (houtFit : outBase0 + pref.length + M * (2 * d * (3 * Nat.clog 2 d + 2 * M + 4) + 10) + 20 ≤
      maxVal d L)
    (hpref : Block.HoldsList outBase0 pref x.mem)
    (hnt : ∀ q < M, ∀ a < d, ∀ q' < M,
      x.mem (baseNTrans d L + (q * d + a) * stride L + q') = (nt q a q').toNat) :
    ∃ y, ExecWithin w (emitTransCode d) x y
        (M * (2 * (d * (24 * Nat.clog 2 d + 24 * M + 32) + 8) + 40) + 20) ∧
      PreservesExceptOutPos x y ∧
      y.regs rOutPos = outBase0 + (pref ++ [(transRPN d M nt).length] ++ transRPN d M nt).length ∧
      Block.HoldsList outBase0 (pref ++ [(transRPN d M nt).length] ++ transRPN d M nt) y.mem ∧
      (∀ addr, addr < outBase0 + pref.length → y.mem addr = x.mem addr) := by
  let Bq := 2 * d * (3 * Nat.clog 2 d + 2 * M + 4) + 10
  have houtFit' : outBase0 + pref.length + M * Bq + 20 ≤ maxVal d L := houtFit
  let row (q : ℕ) : List ℕ := rpnFormulaIff [5 + q] (transRhsRPN d M q nt)
  let rows (jq : ℕ) : List (List ℕ) := (List.range jq).map row
  have hlen_rows : ∀ jq, jq ≤ M → (rpnAndStream (rows jq)).length ≤ jq * Bq := by
    intro jq _
    have h := rpnAndStream_length_le_of_le (B := 2 * d * (3 * Nat.clog 2 d + 2 * M + 4) + 9)
      (ls := rows jq)
      (by
        intro s hs
        rw [List.mem_map] at hs
        rcases hs with ⟨q, _, rfl⟩
        have hr := transRhsRPN_length_le d M q nt
        have hmul2 : 2 * d * (3 * Nat.clog 2 d + 2 * M + 4) =
            2 * (d * (3 * Nat.clog 2 d + 2 * M + 4)) := by ring
        simp only [row, rpnFormulaIff_eq_append, List.length_append, List.length_cons,
          List.length_nil]
        omega)
    simp only [rows, List.length_map, List.length_range] at h
    exact h
  have h1fit : Fits w 1 := fits_of_le_200 hfit (by decide)
  have h2fit : Fits w 2 := fits_of_le_200 hfit (by decide)
  have h3fit : Fits w 3 := fits_of_le_200 hfit (by decide)
  have h4fit : Fits w 4 := fits_of_le_200 hfit (by decide)
  have h5fit : Fits w 5 := fits_of_le_200 hfit (by decide)
  have hf_hdr1 : Fits w (outBase0 + pref.length + 1) := fits_of_le_maxVal hfit (by omega)
  unfold emitTransCode
  by_cases hM0 : M = 0
  · -- Branch M = 0
    subst hM0
    have hf_hdr2 : Fits w (outBase0 + pref.length + 1 + 1) := fits_of_le_maxVal hfit (by omega)
    wram_exec [hM, houtPos, h1fit, hf_hdr1, hf_hdr2]
    wram_simp
    refine ⟨fun r hr hne => ?_, ?_, ?_, ?_⟩
    · have h1 : r ≠ rQ2 := reg_ne_of_lt hr (by decide)
      have h2 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
      have h3 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
      simp [h1, h2, h3, hne]
    · simp [transRPN, rpnAndChain_nil]; omega
    · have ht0 : transRPN d 0 nt = [1] := rfl
      rw [ht0]
      let v0 := outBase0 + pref.length + 1 + 1 - (outBase0 + pref.length) - 1
      have hpref' : Block.HoldsList outBase0 pref
          (Function.update (Function.update x.mem (outBase0 + pref.length + 1) 1)
            (outBase0 + pref.length) v0) := by
        apply Block.HoldsList.frame hpref
        intro a _ ha2
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have htail : Block.HoldsList (outBase0 + pref.length + 1) [1]
          (Function.update (Function.update x.mem (outBase0 + pref.length + 1) 1)
            (outBase0 + pref.length) v0) := by
        rintro ⟨iv, hiv⟩
        change iv < 1 at hiv
        obtain rfl : iv = 0 := by omega
        change (Function.update (Function.update x.mem (outBase0 + pref.length + 1) 1)
            (outBase0 + pref.length) v0) (outBase0 + pref.length + 1 + 0) = 1
        rw [Nat.add_zero, Function.update_of_ne (by omega), Function.update_self]
      have hhdr : (Function.update (Function.update x.mem (outBase0 + pref.length + 1) 1)
          (outBase0 + pref.length) v0) (outBase0 + pref.length) = [1].length := by
        rw [Function.update_self]; simp only [v0, List.length_singleton]; omega
      exact holdsList_concat_header hpref' hhdr htail
    · intro addr hlt
      simp only [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · -- Branch M > 0
    have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
    wram_exec [hM, houtPos, h1fit, hf_hdr1, hM0]
    let hdr := outBase0 + pref.length
    let P (jq : ℕ) (y : Data 26) : Prop :=
      jq ≤ M ∧ PreservesExceptOutPos x y ∧ y.regs rQ2 = hdr ∧
      y.regs rOutPos = hdr + 1 + (rpnAndStream (rows jq)).length ∧
      Block.HoldsList (hdr + 1) (rpnAndStream (rows jq)) y.mem ∧
      (∀ addr, addr < hdr + 1 → y.mem addr = x.mem addr)
    refine WP.of_spec (ExecWithin.loop_count
      (T := 2 * (d * (24 * Nat.clog 2 d + 24 * M + 32) + 8) + 36)
      (index := rLo) (limit := rNextSt)
      P (fun y hP => (hP.2.1 rNextSt (by decide) (by decide)).trans hM) ?_
      (by wram_simp; exact Nat.zero_le M) ?_) ?_
    · intro y hP hlt
      rcases hP with ⟨hjq, hpres, hyQ2, hyOut, hhold, hframe⟩
      set q := y.regs rLo with hq_def
      have hqM : q < M := hlt
      have hq_S : q < stride L := by omega
      have hry := hregs.of_preserves (fun r hr =>
        hpres r (by omega) (reg_ne_of_val_lt hr (by decide)))
      have hM_y : y.regs rNextSt = M := (hpres rNextSt (by decide) (by decide)).trans hM
      have hlen_q := hlen_rows q (by omega)
      have hmul_q : (q + 1) * Bq ≤ M * Bq := Nat.mul_le_mul_right Bq hqM
      have hmul_step : (q + 1) * Bq = q * Bq + Bq := by ring
      have hBq_def : Bq = 2 * (d * (3 * Nat.clog 2 d + 2 * M + 4)) + 10 := by dsimp [Bq]; ring
      have hrhs_le := transRhsRPN_length_le d M q nt
      have hf_5q : Fits w (5 + q) := fits_of_le_maxVal hfit (by
        have := addr_nStart_le (d := d) hL hq_S
        have : 5 ≤ baseNStart d L := by
          obtain ⟨_, _, _, hst, hba, hbe, hbs, hbr, hbn, _, _⟩ := memLayout_eqs d L
          omega
        omega)
      have hf_o1 : Fits w (hdr + 1 + (rpnAndStream (rows q)).length + 1) :=
        fits_of_le_maxVal hfit (by omega)
      have hnt_y : ∀ a < d, ∀ q' < M,
          y.mem (baseNTrans d L + (q * d + a) * stride L + q') = (nt q a q').toNat :=
        fun a ha q' hq' => by
          have hlt_nt : baseNTrans d L + (q * d + a) * stride L + q' < hdr + 1 := by
            have h1 : q * d + a + 1 ≤ stride L * d := by
              have : (q + 1) * d ≤ stride L * d := Nat.mul_le_mul_right d hq_S
              have : (q + 1) * d = q * d + d := by ring
              omega
            have h2 : (q * d + a + 1) * stride L ≤ stride L * d * stride L :=
              Nat.mul_le_mul_right _ h1
            have h3 : (q * d + a + 1) * stride L = (q * d + a) * stride L + stride L := by ring
            have h4 : baseOut d L = baseNTrans d L + stride L * d * stride L := rfl
            omega
          rw [hframe _ hlt_nt]
          exact hnt q hqM a ha q' hq'
      wram_exec [hyOut, h1fit, h5fit, hf_5q, hf_o1]
      -- First call to emitTransRhsCode d
      let l1 := rpnAndStream (rows q) ++ [5 + q]
      have hhold1 : Block.HoldsList (hdr + 1) l1
          (Function.update y.mem (hdr + 1 + (rpnAndStream (rows q)).length) (5 + q)) :=
        hhold.append_one (5 + q)
      have hnt1 : ∀ a < d, ∀ q' < M,
          (Function.update y.mem (hdr + 1 + (rpnAndStream (rows q)).length) (5 + q))
            (baseNTrans d L + (q * d + a) * stride L + q') = (nt q a q').toNat :=
        fun a ha q' hq' => by
          have hlt_nt : baseNTrans d L + (q * d + a) * stride L + q' < hdr + 1 := by
            have h1 : q * d + a + 1 ≤ stride L * d := by
              have : (q + 1) * d ≤ stride L * d := Nat.mul_le_mul_right d hq_S
              have : (q + 1) * d = q * d + d := by ring
              omega
            have h2 : (q * d + a + 1) * stride L ≤ stride L * d * stride L :=
              Nat.mul_le_mul_right _ h1
            have h3 : (q * d + a + 1) * stride L = (q * d + a) * stride L + stride L := by ring
            have h4 : baseOut d L = baseNTrans d L + stride L * d * stride L := rfl
            omega
          rw [Function.update_of_ne (by omega)]
          exact hnt_y a ha q' hq'
      refine WP.of_spec (exec_emitTransRhs (d := d) (L := L) (M := M) (q := q) (outBase0 := hdr + 1)
        (nt := nt) (pref := l1) hL hfit
        (hry.of_preserves (fun r hr => by
          have h1 : r ≠ rT1 := reg_ne_of_val_lt hr (by decide)
          have h2 : r ≠ rT2 := reg_ne_of_val_lt hr (by decide)
          have h3 : r ≠ rOutPos := reg_ne_of_val_lt hr (by decide)
          simp [h1, h2, h3]))
        (by wram_simp [hM_y]) hMS (by wram_simp [← hq_def]) hqM (by omega)
        (by wram_simp [l1, List.length_append, List.length_singleton]; omega)
        (by simp only [l1, List.length_append, List.length_singleton]; omega)
        (by wram_simp; exact hhold1)
        (by wram_simp; exact hnt1)) ?_
      rintro y₁ ⟨hpres₁, hy₁Lo, hy₁Q2, hy₁Out, hhold₁, hframe₁⟩
      simp only [Data.set_mem, Data.write_mem] at hframe₁
      wram_simp [hyQ2] at hy₁Q2
      have hpres₁' : PreservesExceptOutPos x y₁ := fun r hr hne => by
        have h1 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
        have h2 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
        rw [hpres₁ r hr hne]; simp [h1, h2, hne, hpres r hr hne]
      have hry₁ := hregs.of_preserves (fun r hr =>
        hpres₁' r (by omega) (reg_ne_of_val_lt hr (by decide)))
      have hM_y₁ : y₁.regs rNextSt = M := (hpres₁' rNextSt (by decide) (by decide)).trans hM
      have hframe₁' : ∀ addr, addr < hdr + 1 → y₁.mem addr = x.mem addr := fun addr hlt' => by
        rw [hframe₁ addr (by omega), Function.update_of_ne (by omega), hframe addr hlt']
      let l2 := l1 ++ transRhsRPN d M q nt
      have hl2_len : l2.length ≤ q * Bq + 1 + (d * (3 * Nat.clog 2 d + 2 * M + 4) + 1) := by
        simp only [l2, l1, List.length_append, List.length_singleton]; omega
      have hf_2a : Fits w (hdr + 1 + l2.length + 1) := fits_of_le_maxVal hfit (by omega)
      have hf_2b : Fits w (hdr + 1 + l2.length + 1 + 1) := fits_of_le_maxVal hfit (by omega)
      have hf_2c : Fits w (hdr + 1 + l2.length + 1 + 1 + 1) := fits_of_le_maxVal hfit (by omega)
      wram_exec [hy₁Lo, hy₁Out, h1fit, h2fit, h3fit, h5fit, hf_5q, hf_2a, hf_2b, hf_2c]
      -- Second call to emitTransRhsCode d
      let l3 := l2 ++ [3, 5 + q, 2]
      have hhold3 : Block.HoldsList (hdr + 1) l3
          (Function.update (Function.update (Function.update y₁.mem (hdr + 1 + l2.length) 3)
            (hdr + 1 + l2.length + 1) (5 + q)) (hdr + 1 + l2.length + 1 + 1) 2) := by
        have h1 := hhold₁.append_one 3
        have h2 := h1.append_one (5 + q)
        have h3 := h2.append_one 2
        simpa [l3, l2, List.append_assoc, Nat.add_assoc] using h3
      have hnt3 : ∀ a < d, ∀ q' < M,
          (Function.update (Function.update (Function.update y₁.mem (hdr + 1 + l2.length) 3)
            (hdr + 1 + l2.length + 1) (5 + q)) (hdr + 1 + l2.length + 1 + 1) 2)
            (baseNTrans d L + (q * d + a) * stride L + q') = (nt q a q').toNat :=
        fun a ha q' hq' => by
          have hlt_nt : baseNTrans d L + (q * d + a) * stride L + q' < hdr + 1 := by
            have h1 : q * d + a + 1 ≤ stride L * d := by
              have : (q + 1) * d ≤ stride L * d := Nat.mul_le_mul_right d hq_S
              have : (q + 1) * d = q * d + d := by ring
              omega
            have h2 : (q * d + a + 1) * stride L ≤ stride L * d * stride L :=
              Nat.mul_le_mul_right _ h1
            have h3 : (q * d + a + 1) * stride L = (q * d + a) * stride L + stride L := by ring
            have h4 : baseOut d L = baseNTrans d L + stride L * d * stride L := rfl
            omega
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), hframe₁' _ hlt_nt]
          exact hnt q hqM a ha q' hq'
      refine WP.of_spec (exec_emitTransRhs (d := d) (L := L) (M := M) (q := q) (outBase0 := hdr + 1)
        (nt := nt) (pref := l3) hL hfit
        (hry₁.of_preserves (fun r hr => by
          have h1 : r ≠ rT1 := reg_ne_of_val_lt hr (by decide)
          have h2 : r ≠ rT2 := reg_ne_of_val_lt hr (by decide)
          have h3 : r ≠ rOutPos := reg_ne_of_val_lt hr (by decide)
          simp [h1, h2, h3]))
        (by wram_simp [hM_y₁]) hMS (by wram_simp [hy₁Lo]) hqM (by omega)
        (by wram_simp [l3, l2, List.length_append, List.length_cons, List.length_nil]; omega)
        (by simp only [l3, List.length_append, List.length_cons, List.length_nil]; omega)
        (by wram_simp; exact hhold3)
        (by wram_simp; exact hnt3)) ?_
      rintro y₂ ⟨hpres₂, hy₂Lo, hy₂Q2, hy₂Out, hhold₂, hframe₂⟩
      simp only [Data.set_mem, Data.write_mem] at hframe₂
      wram_simp [hy₁Q2] at hy₂Q2
      have hpres₂' : PreservesExceptOutPos x y₂ := fun r hr hne => by
        have h1 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
        have h2 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
        rw [hpres₂ r hr hne]; simp [h1, h2, hne, hpres₁' r hr hne]
      have hframe₂' : ∀ addr, addr < hdr + 1 → y₂.mem addr = x.mem addr := fun addr hlt' => by
        rw [hframe₂ addr (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega), hframe₁' addr hlt']
      let l4 := l3 ++ transRhsRPN d M q nt
      have hl4_len : l4.length ≤ q * Bq + 4 + 2 * (d * (3 * Nat.clog 2 d + 2 * M + 4) + 1) := by
        simp only [l4, l3, List.length_append, List.length_cons, List.length_nil]; omega
      have hf_4a : Fits w (hdr + 1 + l4.length + 1) := fits_of_le_maxVal hfit (by omega)
      have hf_4b : Fits w (hdr + 1 + l4.length + 1 + 1) := fits_of_le_maxVal hfit (by omega)
      have hf_4c : Fits w (hdr + 1 + l4.length + 1 + 1 + 1) := fits_of_le_maxVal hfit (by omega)
      have hf_4d : Fits w (hdr + 1 + l4.length + 1 + 1 + 1 + 1) := fits_of_le_maxVal hfit (by omega)
      have hf_q1 : Fits w (q + 1) := fits_of_le_maxVal hfit (u_add_one_le_maxVal hL hq_S)
      have hrows_succ : rows (q + 1) = rows q ++ [row q] := by
        simp only [rows, List.range_succ, List.map_append, List.map_singleton]
      have hrow_eq : l4 ++ [2, 3, 4] = rpnAndStream (rows q) ++ row q := by
        simp only [l4, l3, l2, l1, row, rpnFormulaIff_eq_append, List.append_assoc,
          List.cons_append, List.nil_append]
      by_cases hq0 : q = 0
      · have hlt0 : ¬ (0 < q) := by omega
        wram_exec [hy₂Lo, hy₂Out, h1fit, h2fit, h3fit, h4fit, hf_4a, hf_4b, hf_4c, hf_4d, hf_q1,
          hlt0]
        dsimp only [P]
        wram_simp [hy₂Q2, hy₂Lo]
        refine ⟨by omega, fun r hr hne => ?_, ?_, ?_, ?_⟩
        · have h1 : r ≠ rLo := reg_ne_of_lt hr (by decide)
          have h2 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
          have h3 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
          rw [← hpres₂' r hr hne]; simp [h1, h2, h3, hne]
        · have hrow_len := congrArg List.length hrow_eq
          simp only [l4, List.length_append, List.length_cons, List.length_nil] at hrow_len
          rw [hq0] at hrow_len ⊢
          simp only [Nat.zero_add, rows, List.range_zero, List.range_one, List.map_nil,
            List.map_singleton, rpnAndStream_nil, rpnAndStream_singleton, List.length_nil,
            List.length_append] at hrow_len ⊢
          omega
        · have hcat : l3 ++ transRhsRPN d M q nt ++ [2] ++ [3] ++ [4] =
              rpnAndStream (rows q) ++ row q := by
            rw [← hrow_eq]; simp [l4, List.append_assoc]
          rw [hq0] at hcat hhold₂ ⊢
          simp only [rows, List.range_zero, List.map_nil, rpnAndStream_nil,
            List.nil_append] at hcat
          have h1 := hhold₂.append_one 2
          have h2 := h1.append_one 3
          have h3 := h2.append_one 4
          simpa [Data.set_mem, Data.write_mem, rows, List.range_one, List.map_singleton,
            rpnAndStream_singleton, ← hcat, List.append_assoc, Nat.add_assoc] using h3
        · intro addr hlt'
          simp only [Data.set_mem, Data.write_mem]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), hframe₂' addr hlt']
      · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
        have hemp : (rows q).isEmpty = false := by
          simp only [rows, List.isEmpty_eq_false_iff_exists_mem, List.mem_map, List.mem_range]
          exact ⟨row 0, 0, hq_pos, rfl⟩
        wram_exec [hy₂Lo, hy₂Out, h1fit, h2fit, h3fit, h4fit, hf_4a, hf_4b, hf_4c, hf_4d, hf_q1,
          hq_pos]
        dsimp only [P]
        wram_simp [hy₂Q2, hy₂Lo]
        refine ⟨by omega, fun r hr hne => ?_, ?_, ?_, ?_⟩
        · have h1 : r ≠ rLo := reg_ne_of_lt hr (by decide)
          have h2 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
          have h3 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
          rw [← hpres₂' r hr hne]; simp [h1, h2, h3, hne]
        · rw [hrows_succ, rpnAndStream_append_singleton, hemp]
          have hrow_len := congrArg List.length hrow_eq
          simp only [l4, List.length_append, List.length_cons, List.length_nil] at hrow_len
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons,
            List.length_nil]
          omega
        · rw [hrows_succ, rpnAndStream_append_singleton, hemp]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have h1 := hhold₂.append_one 2
          have h2 := h1.append_one 3
          have h3 := h2.append_one 4
          have h4 := h3.append_one 3
          have hcat : l4 ++ [2] ++ [3] ++ [4] ++ [3] = rpnAndStream (rows q) ++ row q ++ [3] := by
            rw [← hrow_eq]; simp [List.append_assoc]
          simpa [Data.set_mem, Data.write_mem, ← hcat, l4, List.append_assoc, Nat.add_assoc]
            using h4
        · intro addr hlt'
          simp only [Data.set_mem, Data.write_mem]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega), hframe₂' addr hlt']
    · dsimp only [P]
      wram_simp [houtPos, hdr]
      refine ⟨Nat.zero_le M, fun r hr hne => ?_, by simp [rows, rpnAndStream_nil],
        by intro i; exact Fin.elim0 i, fun _ _ => trivial⟩
      have h1 : r ≠ rQ2 := reg_ne_of_lt hr (by decide)
      have h2 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
      have h3 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
      have h4 : r ≠ rLo := reg_ne_of_lt hr (by decide)
      simp [h1, h2, h3, h4, hne]
    · rintro y ⟨⟨_, hpres, hyQ2, hyOut, hhold, hframe⟩, _⟩
      have hlen_M := hlen_rows M le_rfl
      have hstream_eq : rpnAndStream (rows M) = transRPN d M nt := by
        unfold transRPN
        rw [rpnAndChain_eq_stream]
        have hemp : (rows M).isEmpty = false := by
          simp only [rows, List.isEmpty_eq_false_iff_exists_mem, List.mem_map, List.mem_range]
          exact ⟨row 0, 0, hMpos, rfl⟩
        simp only [rows, row, hemp, Bool.false_eq_true, ↓reduceIte]
      have hf_diff1 : Fits w (hdr + 1 + (rpnAndStream (rows M)).length - hdr) :=
        fits_of_le_maxVal hfit (by omega)
      have hf_diff2 : Fits w (hdr + 1 + (rpnAndStream (rows M)).length - hdr - 1) :=
        fits_of_le_maxVal hfit (by omega)
      wram_exec [hyQ2, hyOut, h1fit, hf_diff1, hf_diff2]
      wram_simp [hyOut]
      refine ⟨?_, fun r hr hne => ?_, ?_, ?_, ?_⟩
      · have h1 : M * (2 * (d * (24 * Nat.clog 2 d + 24 * M + 32) + 8) + 36 + 2) ≤
            M * (2 * (d * (24 * Nat.clog 2 d + 24 * M + 32) + 8) + 40) :=
          Nat.mul_le_mul_left M (by omega)
        omega
      · have h1 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
        have h2 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
        rw [← hpres r hr hne]; simp [h1, h2]
      · rw [← hstream_eq]; simp [hdr, List.length_append]; omega
      · rw [← hstream_eq]
        have hpref' : Block.HoldsList outBase0 pref
            (Function.update y.mem hdr (hdr + 1 + (rpnAndStream (rows M)).length - hdr - 1)) := by
          apply Block.HoldsList.frame hpref
          intro a _ ha2
          rw [Function.update_of_ne (by omega), hframe a (by omega)]
        have hval : hdr + 1 + (rpnAndStream (rows M)).length - hdr - 1 =
            (rpnAndStream (rows M)).length := by omega
        have hhdr : (Function.update y.mem hdr (hdr + 1 + (rpnAndStream (rows M)).length - hdr - 1))
            (outBase0 + pref.length) = (rpnAndStream (rows M)).length := by
          change (Function.update y.mem hdr _) hdr = _
          rw [Function.update_self, hval]
        exact holdsList_concat_header hpref' hhdr (holdsList_update_header hhold _)
      · intro addr hlt'
        simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (by omega), hframe addr (by omega)]

end Papers.arxiv_1708_09073
