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

public import Papers.arxiv_1708_09073.WordRAMBridge
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Compound Token Handlers and Loop-Body Dispatchers

This module proves the specifications of the compound Word-RAM token handlers (`stepPlusCode`,
`stepCompCode`, `stepStarCode`, `stepMemCode`) and lifts all 10 token handlers through
`stepLoopBody` for **Theorem 1 (`polynomial_time_encoding`)** of Cox and Leasure, *Model Checking
Regular Language Constraints* (`arXiv:1708.09073`).

## Main results

* `Papers.arxiv_1708_09073.exec_stepPlus`, `Papers.arxiv_1708_09073.exec_stepComp`,
  `Papers.arxiv_1708_09073.exec_stepStar`, `Papers.arxiv_1708_09073.exec_stepMem`.
* `Papers.arxiv_1708_09073.exec_stepLoopBody_zero` through
  `Papers.arxiv_1708_09073.exec_stepLoopBody_char`.
-/

public section

namespace Papers.arxiv_1708_09073

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.WordRAM

/-! ### Compound Branch Handlers and Token Dispatcher -/

/-- Branch handler for token `2` (`RegularExpression.plus`). -/
def stepPlusCode : Code .standard 26 :=
  ram[
    rT1 ← #2;
    rT2 ← rSp - rT1;
    rT2 ← rStkLo + rT2;
    rLo ← *rT2;
    rHi ← rNextSt;
    ⟪thompsonUnionCode⟫;
    rT1 ← #1;
    rSp ← rSp - rT1;
    rT2 ← #2;
    rNextSt ← rNextSt + rT2;
    rT3 ← rSp - rT1;
    rT2 ← rStkLo + rT3;
    rLo ← *rT2;
    rT2 ← rNextSt - rLo;
    rT3 ← rStkLen + rT3;
    *rT3 ← rT2
  ]

/-- Branch handler for token `3` (`RegularExpression.comp`). -/
def stepCompCode : Code .standard 26 :=
  ram[
    rT1 ← #2;
    rT2 ← rSp - rT1;
    rT2 ← rStkLo + rT2;
    rLo ← *rT2;
    rT1 ← #1;
    rT2 ← rSp - rT1;
    rT2 ← rStkLo + rT2;
    rMid ← *rT2;
    rHi ← rNextSt;
    ⟪thompsonConcatCode⟫;
    rT1 ← #1;
    rSp ← rSp - rT1;
    rT3 ← rSp - rT1;
    rT2 ← rStkLo + rT3;
    rLo ← *rT2;
    rT2 ← rNextSt - rLo;
    rT3 ← rStkLen + rT3;
    *rT3 ← rT2
  ]

/-- Branch handler for token `4` (`RegularExpression.star`). -/
def stepStarCode : Code .standard 26 :=
  ram[
    rT1 ← #1;
    rT2 ← rSp - rT1;
    rT2 ← rStkLo + rT2;
    rLo ← *rT2;
    rHi ← rNextSt;
    ⟪thompsonStarCode⟫;
    rT1 ← #1;
    rNextSt ← rNextSt + rT1;
    rT3 ← rSp - rT1;
    rT2 ← rStkLo + rT3;
    rLo ← *rT2;
    rT2 ← rNextSt - rLo;
    rT3 ← rStkLen + rT3;
    *rT3 ← rT2
  ]

/-- Branch handler for token `5` (`SingleSmtFormula.mem`). -/
def stepMemCode (d : ℕ) : Code .standard 26 :=
  ram[
    rT1 ← #1;
    rSp ← rSp - rT1;
    rT2 ← rStkLo + rSp;
    rLo ← *rT2;
    rHi ← rNextSt;
    ⟪warshallCode⟫;
    ⟪elimEpsInitCode⟫;
    ⟪elimEpsTransCode d⟫
  ]

/-- Token dispatcher reading `mem (1 + rIdx)` and executing the corresponding RPN handler. -/
def stepTokenCode (d : ℕ) : Code .standard 26 :=
  ram[
    rT1 ← #1;
    rT1 ← rT1 + rIdx;
    rT1 ← *rT1;
    rT2 ← #0;
    if rT1 = rT2 then [ ⟪stepZeroCode⟫ ] else [
      rT2 ← #1;
      if rT1 = rT2 then [ ⟪stepEpsCode⟫ ] else [
        rT2 ← #2;
        if rT1 = rT2 then [ ⟪stepPlusCode⟫ ] else [
          rT2 ← #3;
          if rT1 = rT2 then [ ⟪stepCompCode⟫ ] else [
            rT2 ← #4;
            if rT1 = rT2 then [ ⟪stepStarCode⟫ ] else [
              rT2 ← #5;
              if rT1 = rT2 then [ ⟪stepMemCode d⟫ ] else [
                rT2 ← #6;
                if rT1 = rT2 then [ ⟪stepAndCode⟫ ] else [
                  rT2 ← #7;
                  if rT1 = rT2 then [ ⟪stepOrCode⟫ ] else [
                    rT2 ← #8;
                    if rT1 = rT2 then [ ⟪stepNotCode⟫ ] else [
                      ⟪stepCharCode d⟫
                    ]
                  ]
                ]
              ]
            ]
          ]
        ]
      ]
    ]
  ]

/-- Single iteration of the outer RPN token loop: dispatch current token and advance `rIdx`. -/
def stepLoopBody (d : ℕ) : Code .standard 26 :=
  ram[
    ⟪stepTokenCode d⟫;
    rT1 ← #1;
    rIdx ← rIdx + rT1
  ]

/-! ### Compound Branch Handler Specifications -/

private lemma thompson_y1_regs {L sp lo hi spVal : ℕ} {x x0 y₁ : Data 26}
    (hspL : sp < L)
    (hx0 : ∀ r : Fin 26, r.val < 16 → x0.regs r = x.regs r)
    (hnext : x.regs rNextSt = hi) (hsp : x.regs rSp = spVal)
    (hstk0 : x.mem (baseStkLo L + sp) = lo)
    (hpres₁ : ∀ r : Fin 26, r.val < 16 → y₁.regs r = x0.regs r)
    (hfr₁ : ∀ a, a < baseStart L ∨ baseStep L ≤ a → y₁.mem a = x.mem a) :
    y₁.regs rNextSt = hi ∧ y₁.regs rSp = spVal ∧
    y₁.regs rOutPos = x.regs rOutPos ∧ y₁.regs rIdx = x.regs rIdx ∧
    y₁.mem (baseStkLo L + sp) = lo := by
  have hlt1 := baseStkLo_lt_baseStkLen hspL
  have hlt2 := baseStkLen_lt_baseStart hspL
  exact ⟨(hpres₁ rNextSt (by decide)).trans ((hx0 rNextSt (by decide)).trans hnext),
    (hpres₁ rSp (by decide)).trans ((hx0 rSp (by decide)).trans hsp),
    (hpres₁ rOutPos (by decide)).trans (hx0 rOutPos (by decide)),
    (hpres₁ rIdx (by decide)).trans (hx0 rIdx (by decide)),
    (hfr₁ _ (.inl (by omega))).trans hstk0⟩

private lemma thompson_stkLen_update {d L lo sp hi val : ℕ} {E : FinEpsNFA (Fin d)}
    {m0 m1 : ℕ → ℕ} (hspL : sp < L)
    (hU : HoldsEpsInterval d L lo m1 E) (hZ : EpsZeroFrom d L hi m1)
    (hfr₁ : ∀ a, a < baseStart L ∨ baseStep L ≤ a → m1 a = m0 a)
    (hfr_lo : ∀ u, u < lo → m1 (baseStart L + u) = m0 (baseStart L + u) ∧
      m1 (baseAcc L + u) = m0 (baseAcc L + u))
    (hfr_eps : ∀ u v, u < lo → v < lo →
      m1 (baseEps L + u * stride L + v) = m0 (baseEps L + u * stride L + v)) :
    let m2 := Function.update m1 (baseStkLen L + sp) val
    HoldsEpsInterval d L lo m2 E ∧ EpsZeroFrom d L hi m2 ∧
    (∀ a, (a < baseStart L ∧ a ≠ baseStkLen L + sp) ∨ baseStep L ≤ a → m2 a = m0 a) ∧
    (∀ u, u < lo → m2 (baseStart L + u) = m0 (baseStart L + u) ∧
      m2 (baseAcc L + u) = m0 (baseAcc L + u)) ∧
    (∀ u v, u < lo → v < lo →
      m2 (baseEps L + u * stride L + v) = m0 (baseEps L + u * stride L + v)) := by
  have hlt2 := baseStkLen_lt_baseStart hspL
  have hba : baseAcc L = baseStart L + stride L := rfl
  have hbe : baseEps L = baseAcc L + stride L := rfl
  have hbs : baseStep L = baseEps L + stride L * stride L := rfl
  have hfr_up : ∀ a, a ≠ baseStkLen L + sp →
      Function.update m1 (baseStkLen L + sp) val a = m1 a :=
    fun a ha => Function.update_of_ne ha _ _
  refine ⟨⟨hU.hhi,
      fun i => (hfr_up _ (by omega)).trans (hU.hstart i),
      fun i => (hfr_up _ (by omega)).trans (hU.hacc i),
      fun i j => (hfr_up _ (by omega)).trans (hU.heps i j),
      fun i a j => (hfr_up _ (by omega)).trans (hU.hstep i a j),
      fun u v hu hv h1 h2 => ⟨(hfr_up _ (by omega)).trans (hU.heps_out u v hu hv h1 h2).1,
        (hfr_up _ (by omega)).trans (hU.heps_out u v hu hv h1 h2).2⟩,
      fun u a v hu ha hv h1 h2 =>
        ⟨(hfr_up _ (by omega)).trans (hU.hstep_out u a v hu ha hv h1 h2).1,
          (hfr_up _ (by omega)).trans (hU.hstep_out u a v hu ha hv h1 h2).2⟩⟩,
    ⟨fun u hu1 hu2 => (hfr_up _ (by omega)).trans (hZ.hstart u hu1 hu2),
      fun u hu1 hu2 => (hfr_up _ (by omega)).trans (hZ.hacc u hu1 hu2),
      fun u v hu hv h => (hfr_up _ (by omega)).trans (hZ.heps u v hu hv h),
      fun u a v hu ha hv h => (hfr_up _ (by omega)).trans (hZ.hstep u a v hu ha hv h)⟩,
    fun a ha => by
      rcases ha with ⟨ha1, ha2⟩ | ha3
      · exact (hfr_up a ha2).trans (hfr₁ a (.inl ha1))
      · exact (hfr_up a (by omega)).trans (hfr₁ a (.inr ha3)),
    fun u hu => ⟨(hfr_up _ (by omega)).trans (hfr_lo u hu).1,
      (hfr_up _ (by omega)).trans (hfr_lo u hu).2⟩,
    fun u v hu hv => (hfr_up _ (by omega)).trans (hfr_eps u v hu hv)⟩

/-- Specification of `stepPlusCode`: merges the top two ε-NFAs on the stack into `finEpsUnion`. -/
theorem exec_stepPlus {d L w lo sp : ℕ} {E₁ E₂ : FinEpsNFA (Fin d)} {x : Data 26}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L)) (hregs : RegsOk d L x)
    (hnext : x.regs rNextSt = lo + E₁.stateCount + E₂.stateCount) (hsp : x.regs rSp = sp + 2)
    (hbound : lo + E₁.stateCount + E₂.stateCount + 2 ≤ stride L) (hspL : sp < L)
    (hstk0 : x.mem (baseStkLo L + sp) = lo)
    (hE₁ : HoldsEpsInterval d L lo x.mem E₁)
    (hE₂ : HoldsEpsInterval d L (lo + E₁.stateCount) x.mem E₂)
    (hzero : EpsZeroFrom d L (lo + E₁.stateCount + E₂.stateCount) x.mem) :
    ∃ y, ExecWithin w stepPlusCode x y (24 * (E₁.stateCount + E₂.stateCount) + 32) ∧
      RegsOk d L y ∧ y.regs rOutPos = x.regs rOutPos ∧
      y.regs rNextSt = lo + E₁.stateCount + E₂.stateCount + 2 ∧
      y.regs rSp = sp + 1 ∧ y.regs rIdx = x.regs rIdx ∧
      y.mem (baseStkLo L + sp) = lo ∧
      y.mem (baseStkLen L + sp) = E₁.stateCount + E₂.stateCount + 2 ∧
      HoldsEpsInterval d L lo y.mem (finEpsUnion E₁ E₂) ∧
      EpsZeroFrom d L (lo + E₁.stateCount + E₂.stateCount + 2) y.mem ∧
      (∀ a, (a < baseStart L ∧ a ≠ baseStkLen L + sp) ∨ baseStep L ≤ a → y.mem a = x.mem a) ∧
      (∀ u, u < lo → y.mem (baseStart L + u) = x.mem (baseStart L + u) ∧
        y.mem (baseAcc L + u) = x.mem (baseAcc L + u)) ∧
      (∀ u v, u < lo → v < lo →
        y.mem (baseEps L + u * stride L + v) = x.mem (baseEps L + u * stride L + v)) := by
  let hi := lo + E₁.stateCount + E₂.stateCount
  have h1fit : Fits w 1 := fits_of_le_200 hfit (by omega)
  have h2fit : Fits w 2 := fits_of_le_200 hfit (by omega)
  have hf_sp : Fits w sp := fits_of_le_maxVal hfit (by
    have := sp_add_one_le_maxVal (d := d) hL hspL; omega)
  have hf_sp1 : Fits w (sp + 1) := fits_of_le_maxVal hfit (sp_add_one_le_maxVal hL hspL)
  have hf_sl : Fits w (baseStkLo L + sp) := fits_of_le_maxVal hfit (addr_stkLo_le hL hspL)
  have hf_sn : Fits w (baseStkLen L + sp) := fits_of_le_maxVal hfit (addr_stkLen_le hL hspL)
  have hf_hi2 : Fits w (hi + 2) := fits_of_le_maxVal hfit (by
    have := u_add_one_le_maxVal (d := d) hL (u := hi + 1) (by omega); omega)
  have hf_len : Fits w (hi + 2 - lo) := fits_of_le_maxVal hfit (by
    have := u_add_one_le_maxVal (d := d) hL (u := hi + 1) (by omega); omega)
  have hlt1 := baseStkLo_lt_baseStkLen hspL
  have hsub2 : sp + 2 - 2 = sp := by omega
  have hsub1 : sp + 2 - 1 = sp + 1 := by omega
  have hsub1' : sp + 1 - 1 = sp := by omega
  unfold stepPlusCode
  wram_exec [hregs.hStkLo, hnext, hsp, h2fit, hsub2, hf_sp, hf_sl, hstk0]
  have hx0 : ∀ r : Fin 26, r.val < 16 →
      (((((x.set rT1 2).set rT2 sp).set rT2 (baseStkLo L + sp)).set rLo lo).set rHi
        (lo + E₁.stateCount + E₂.stateCount)).regs r = x.regs r := fun r hr => by
    have h1 : r ≠ rLo := reg_ne_of_lt hr (by decide)
    have h2 : r ≠ rHi := reg_ne_of_lt hr (by decide)
    have h3 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
    have h4 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
    simp [h1, h2, h3, h4]
  refine WP.of_spec (exec_thompsonUnion hL hfit
    (hregs.of_preserves (fun r hr => hx0 r (by omega)))
    (by wram_simp) (by wram_simp [hnext]) hbound (by wram_simp; exact hE₁)
    (by wram_simp; exact hE₂) (by wram_simp; exact hzero)) ?_
  rintro y₁ ⟨hpres₁, hU, hZ, hfr₁, hfr_lo, hfr_eps⟩
  simp only [Data.set_mem] at hfr₁ hfr_lo hfr_eps
  have hry₁ := hregs.of_preserves (fun r hr => (hpres₁ r (by omega)).trans (hx0 r (by omega)))
  obtain ⟨hy₁Next, hy₁Sp, hy₁Out, hy₁Idx, hy₁Stk0⟩ :=
    thompson_y1_regs hspL hx0 hnext hsp hstk0 hpres₁ hfr₁
  wram_exec [hry₁.hStkLo, hry₁.hStkLen, hy₁Next, hy₁Sp, h1fit, h2fit, hsub1, hsub1',
    hf_sp, hf_sp1, hf_hi2, hf_sl, hf_sn, hf_len, hy₁Stk0]
  obtain ⟨hU', hZ', hfr', hlo', heps'⟩ :=
    thompson_stkLen_update (val := hi + 2 - lo) hspL hU hZ hfr₁ hfr_lo hfr_eps
  refine ⟨hry₁.of_preserves (fun r hr => by
      have h1 : r ≠ rNextSt := reg_ne_of_val_lt hr (by decide)
      have h2 : r ≠ rSp := reg_ne_of_val_lt hr (by decide)
      have h3 : r ≠ rLo := reg_ne_of_val_lt hr (by decide)
      have h4 : r ≠ rT1 := reg_ne_of_val_lt hr (by decide)
      have h5 : r ≠ rT2 := reg_ne_of_val_lt hr (by decide)
      have h6 : r ≠ rT3 := reg_ne_of_val_lt hr (by decide)
      simp [h1, h2, h3, h4, h5, h6]),
    by wram_simp [hy₁Out], by wram_simp [hi], by wram_simp, by wram_simp [hy₁Idx],
    by simp only [Data.set_mem, Data.write_mem]
       rw [Function.update_of_ne (by omega), hy₁Stk0],
    by simp only [Data.set_mem, Data.write_mem]; rw [Function.update_self]; omega,
    by simpa only [Data.set_mem, Data.write_mem] using hU',
    by simpa only [Data.set_mem, Data.write_mem] using hZ',
    by simpa only [Data.set_mem, Data.write_mem] using hfr',
    by simpa only [Data.set_mem, Data.write_mem] using hlo',
    by simpa only [Data.set_mem, Data.write_mem] using heps'⟩

/-- Specification of `stepCompCode`: concatenates the top two ε-NFAs on the stack into
`finEpsConcat`. -/
theorem exec_stepComp {d L w lo sp : ℕ} {E₁ E₂ : FinEpsNFA (Fin d)} {x : Data 26}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L)) (hregs : RegsOk d L x)
    (hnext : x.regs rNextSt = lo + E₁.stateCount + E₂.stateCount) (hsp : x.regs rSp = sp + 2)
    (hbound : lo + E₁.stateCount + E₂.stateCount ≤ stride L) (hspL : sp + 1 < L)
    (hstk0 : x.mem (baseStkLo L + sp) = lo)
    (hstk1 : x.mem (baseStkLo L + (sp + 1)) = lo + E₁.stateCount)
    (hE₁ : HoldsEpsInterval d L lo x.mem E₁)
    (hE₂ : HoldsEpsInterval d L (lo + E₁.stateCount) x.mem E₂)
    (hzero : EpsZeroFrom d L (lo + E₁.stateCount + E₂.stateCount) x.mem) :
    ∃ y, ExecWithin w stepCompCode x y
        (E₁.stateCount * (11 * E₂.stateCount + 12) + 7 * E₂.stateCount + 26) ∧
      RegsOk d L y ∧ y.regs rOutPos = x.regs rOutPos ∧
      y.regs rNextSt = lo + E₁.stateCount + E₂.stateCount ∧
      y.regs rSp = sp + 1 ∧ y.regs rIdx = x.regs rIdx ∧
      y.mem (baseStkLo L + sp) = lo ∧
      y.mem (baseStkLen L + sp) = E₁.stateCount + E₂.stateCount ∧
      HoldsEpsInterval d L lo y.mem (finEpsConcat E₁ E₂) ∧
      EpsZeroFrom d L (lo + E₁.stateCount + E₂.stateCount) y.mem ∧
      (∀ a, (a < baseStart L ∧ a ≠ baseStkLen L + sp) ∨ baseStep L ≤ a → y.mem a = x.mem a) ∧
      (∀ u, u < lo → y.mem (baseStart L + u) = x.mem (baseStart L + u) ∧
        y.mem (baseAcc L + u) = x.mem (baseAcc L + u)) ∧
      (∀ u v, u < lo → v < lo →
        y.mem (baseEps L + u * stride L + v) = x.mem (baseEps L + u * stride L + v)) := by
  let hi := lo + E₁.stateCount + E₂.stateCount
  have h1fit : Fits w 1 := fits_of_le_200 hfit (by omega)
  have h2fit : Fits w 2 := fits_of_le_200 hfit (by omega)
  have hf_sp : Fits w sp := fits_of_le_maxVal hfit (by
    have := sp_add_one_le_maxVal (d := d) hL (sp := sp) (by omega); omega)
  have hf_sp1 : Fits w (sp + 1) := fits_of_le_maxVal hfit (sp_add_one_le_maxVal hL (by omega))
  have hf_sl0 : Fits w (baseStkLo L + sp) := fits_of_le_maxVal hfit (addr_stkLo_le hL (by omega))
  have hf_sl1 : Fits w (baseStkLo L + (sp + 1)) := fits_of_le_maxVal hfit (addr_stkLo_le hL hspL)
  have hf_sn : Fits w (baseStkLen L + sp) := fits_of_le_maxVal hfit (addr_stkLen_le hL (by omega))
  have hf_len : Fits w (hi - lo) := fits_of_le_maxVal hfit (by
    have hbo := baseOut_le_maxVal d L hL
    have : stride L = 2 * L := rfl
    omega)
  have hlt1 := baseStkLo_lt_baseStkLen (L := L) (sp := sp) (by omega)
  have hsub2 : sp + 2 - 2 = sp := by omega
  have hsub1 : sp + 2 - 1 = sp + 1 := by omega
  have hsub1' : sp + 1 - 1 = sp := by omega
  unfold stepCompCode
  wram_exec [hregs.hStkLo, hnext, hsp, h1fit, h2fit, hsub2, hsub1, hf_sp, hf_sp1,
    hf_sl0, hf_sl1, hstk0, hstk1]
  have hx0 : ∀ r : Fin 26, r.val < 16 →
      (((((((((x.set rT1 2).set rT2 sp).set rT2 (baseStkLo L + sp)).set rLo lo).set rT1 1).set
        rT2 (sp + 1)).set rT2 (baseStkLo L + (sp + 1))).set rMid (lo + E₁.stateCount)).set rHi
        (lo + E₁.stateCount + E₂.stateCount)).regs r = x.regs r := fun r hr => by
    have h1 : r ≠ rLo := reg_ne_of_lt hr (by decide)
    have h2 : r ≠ rMid := reg_ne_of_lt hr (by decide)
    have h3 : r ≠ rHi := reg_ne_of_lt hr (by decide)
    have h4 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
    have h5 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
    simp [h1, h2, h3, h4, h5]
  refine WP.of_spec (exec_thompsonConcat hL hfit
    (hregs.of_preserves (fun r hr => hx0 r (by omega)))
    (by wram_simp) (by wram_simp) (by wram_simp [hnext]) hbound (by wram_simp; exact hE₁)
    (by wram_simp; exact hE₂) (by wram_simp; exact hzero)) ?_
  rintro y₁ ⟨hpres₁, hC, hZ, hfr₁, hfr_lo, hfr_eps⟩
  simp only [Data.set_mem] at hfr₁ hfr_lo hfr_eps
  have hry₁ := hregs.of_preserves (fun r hr => (hpres₁ r (by omega)).trans (hx0 r (by omega)))
  obtain ⟨hy₁Next, hy₁Sp, hy₁Out, hy₁Idx, hy₁Stk0⟩ :=
    thompson_y1_regs (by omega) hx0 hnext hsp hstk0 hpres₁ hfr₁
  wram_exec [hry₁.hStkLo, hry₁.hStkLen, hy₁Next, hy₁Sp, h1fit, hsub1, hsub1',
    hf_sp, hf_sp1, hf_sl0, hf_sn, hf_len, hy₁Stk0]
  obtain ⟨hC', hZ', hfr', hlo', heps'⟩ :=
    thompson_stkLen_update (sp := sp) (val := hi - lo) (by omega) hC hZ hfr₁ hfr_lo hfr_eps
  refine ⟨hry₁.of_preserves (fun r hr => by
      have h1 : r ≠ rSp := reg_ne_of_val_lt hr (by decide)
      have h2 : r ≠ rLo := reg_ne_of_val_lt hr (by decide)
      have h3 : r ≠ rT1 := reg_ne_of_val_lt hr (by decide)
      have h4 : r ≠ rT2 := reg_ne_of_val_lt hr (by decide)
      have h5 : r ≠ rT3 := reg_ne_of_val_lt hr (by decide)
      simp [h1, h2, h3, h4, h5]),
    by wram_simp [hy₁Out], by wram_simp [hy₁Next, hi], by wram_simp, by wram_simp [hy₁Idx],
    by simp only [Data.set_mem, Data.write_mem]
       rw [Function.update_of_ne (by omega), hy₁Stk0],
    by simp only [Data.set_mem, Data.write_mem]; rw [Function.update_self]; omega,
    by simpa only [Data.set_mem, Data.write_mem, hi] using hC',
    by simpa only [Data.set_mem, Data.write_mem, hi] using hZ',
    by simpa only [Data.set_mem, Data.write_mem, hi] using hfr',
    by simpa only [Data.set_mem, Data.write_mem, hi] using hlo',
    by simpa only [Data.set_mem, Data.write_mem, hi] using heps'⟩

/-- Specification of `stepStarCode`: transforms the top ε-NFA on the stack into `finEpsStar`. -/
theorem exec_stepStar {d L w lo sp : ℕ} {E : FinEpsNFA (Fin d)} {x : Data 26}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L)) (hregs : RegsOk d L x)
    (hnext : x.regs rNextSt = lo + E.stateCount) (hsp : x.regs rSp = sp + 1)
    (hbound : lo + E.stateCount + 1 ≤ stride L) (hspL : sp < L)
    (hstk0 : x.mem (baseStkLo L + sp) = lo)
    (hE : HoldsEpsInterval d L lo x.mem E)
    (hzero : EpsZeroFrom d L (lo + E.stateCount) x.mem) :
    ∃ y, ExecWithin w stepStarCode x y (24 * E.stateCount + 28) ∧
      RegsOk d L y ∧ y.regs rOutPos = x.regs rOutPos ∧
      y.regs rNextSt = lo + E.stateCount + 1 ∧
      y.regs rSp = sp + 1 ∧ y.regs rIdx = x.regs rIdx ∧
      y.mem (baseStkLo L + sp) = lo ∧
      y.mem (baseStkLen L + sp) = E.stateCount + 1 ∧
      HoldsEpsInterval d L lo y.mem (finEpsStar E) ∧
      EpsZeroFrom d L (lo + E.stateCount + 1) y.mem ∧
      (∀ a, (a < baseStart L ∧ a ≠ baseStkLen L + sp) ∨ baseStep L ≤ a → y.mem a = x.mem a) ∧
      (∀ u, u < lo → y.mem (baseStart L + u) = x.mem (baseStart L + u) ∧
        y.mem (baseAcc L + u) = x.mem (baseAcc L + u)) ∧
      (∀ u v, u < lo → v < lo →
        y.mem (baseEps L + u * stride L + v) = x.mem (baseEps L + u * stride L + v)) := by
  let hi := lo + E.stateCount
  have h1fit : Fits w 1 := fits_of_le_200 hfit (by omega)
  have hf_sp : Fits w sp := fits_of_le_maxVal hfit (by
    have := sp_add_one_le_maxVal (d := d) hL hspL; omega)
  have hf_sl : Fits w (baseStkLo L + sp) := fits_of_le_maxVal hfit (addr_stkLo_le hL hspL)
  have hf_sn : Fits w (baseStkLen L + sp) := fits_of_le_maxVal hfit (addr_stkLen_le hL hspL)
  have hf_hi1 : Fits w (hi + 1) := fits_of_le_maxVal hfit (u_add_one_le_maxVal hL (by omega))
  have hf_len : Fits w (hi + 1 - lo) := fits_of_le_maxVal hfit (by
    have := u_add_one_le_maxVal (d := d) hL (u := hi) (by omega); omega)
  have hlt1 := baseStkLo_lt_baseStkLen hspL
  have hsub1 : sp + 1 - 1 = sp := by omega
  unfold stepStarCode
  wram_exec [hregs.hStkLo, hnext, hsp, h1fit, hsub1, hf_sp, hf_sl, hstk0]
  have hx0 : ∀ r : Fin 26, r.val < 16 →
      (((((x.set rT1 1).set rT2 sp).set rT2 (baseStkLo L + sp)).set rLo lo).set rHi
        (lo + E.stateCount)).regs r = x.regs r := fun r hr => by
    have h1 : r ≠ rLo := reg_ne_of_lt hr (by decide)
    have h2 : r ≠ rHi := reg_ne_of_lt hr (by decide)
    have h3 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
    have h4 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
    simp [h1, h2, h3, h4]
  refine WP.of_spec (exec_thompsonStar hL hfit
    (hregs.of_preserves (fun r hr => hx0 r (by omega)))
    (by wram_simp) (by wram_simp [hnext]) hbound (by wram_simp; exact hE)
    (by wram_simp; exact hzero)) ?_
  rintro y₁ ⟨hpres₁, hS, hZ, hfr₁, hfr_lo, hfr_eps⟩
  simp only [Data.set_mem] at hfr₁ hfr_lo hfr_eps
  have hry₁ := hregs.of_preserves (fun r hr => (hpres₁ r (by omega)).trans (hx0 r (by omega)))
  obtain ⟨hy₁Next, hy₁Sp, hy₁Out, hy₁Idx, hy₁Stk0⟩ :=
    thompson_y1_regs hspL hx0 hnext hsp hstk0 hpres₁ hfr₁
  wram_exec [hry₁.hStkLo, hry₁.hStkLen, hy₁Next, hy₁Sp, h1fit, hsub1,
    hf_sp, hf_hi1, hf_sl, hf_sn, hf_len, hy₁Stk0]
  obtain ⟨hS', hZ', hfr', hlo', heps'⟩ :=
    thompson_stkLen_update (val := hi + 1 - lo) hspL hS hZ hfr₁ hfr_lo hfr_eps
  refine ⟨hry₁.of_preserves (fun r hr => by
      have h1 : r ≠ rNextSt := reg_ne_of_val_lt hr (by decide)
      have h2 : r ≠ rLo := reg_ne_of_val_lt hr (by decide)
      have h3 : r ≠ rT1 := reg_ne_of_val_lt hr (by decide)
      have h4 : r ≠ rT2 := reg_ne_of_val_lt hr (by decide)
      have h5 : r ≠ rT3 := reg_ne_of_val_lt hr (by decide)
      simp [h1, h2, h3, h4, h5]),
    by wram_simp [hy₁Out], by wram_simp [hi], by wram_simp [hy₁Sp], by wram_simp [hy₁Idx],
    by simp only [Data.set_mem, Data.write_mem]
       rw [Function.update_of_ne (by omega), hy₁Stk0],
    by simp only [Data.set_mem, Data.write_mem]; rw [Function.update_self]; omega,
    by simpa only [Data.set_mem, Data.write_mem] using hS',
    by simpa only [Data.set_mem, Data.write_mem] using hZ',
    by simpa only [Data.set_mem, Data.write_mem] using hfr',
    by simpa only [Data.set_mem, Data.write_mem] using hlo',
    by simpa only [Data.set_mem, Data.write_mem] using heps'⟩

private lemma holdsEpsInterval_of_eq_lt_reach {d L lo : ℕ} {m₁ m₂ : ℕ → ℕ} {E : FinEpsNFA (Fin d)}
    (hE : HoldsEpsInterval d L lo m₁ E) (heq : ∀ a, a < baseReach d L → m₂ a = m₁ a) :
    HoldsEpsInterval d L lo m₂ E := by
  have hhiS := hE.hhi
  obtain ⟨_, _, _, _, hba, hbe, hbs, hbr, _, _, _⟩ := memLayout_eqs d L
  have hst_r : ∀ u a v, u < stride L → a < d → v < stride L →
      baseStep L + (u * d + a) * stride L + v < baseReach d L := fun u a v hu ha hv => by
    have h1 : (u + 1) * d ≤ stride L * d := Nat.mul_le_mul_right d hu
    have h2 : (u + 1) * d = u * d + d := by ring
    have h3 : (u * d + a + 1) * stride L ≤ stride L * d * stride L :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : (u * d + a + 1) * stride L = (u * d + a) * stride L + stride L := by ring
    omega
  refine ⟨hE.hhi,
    fun i => (heq _ (by omega)).trans (hE.hstart i),
    fun i => (heq _ (by omega)).trans (hE.hacc i),
    fun i j => (heq _ (eps_lt_reach (by omega) (by omega))).trans (hE.heps i j),
    fun i a j => (heq _ (hst_r _ _ _ (by omega) a.isLt (by omega))).trans (hE.hstep i a j),
    fun u v hu hv h1 h2 => ⟨(heq _ (eps_lt_reach hu hv)).trans (hE.heps_out u v hu hv h1 h2).1,
      (heq _ (eps_lt_reach hv hu)).trans (hE.heps_out u v hu hv h1 h2).2⟩,
    fun u a v hu ha hv h1 h2 =>
      ⟨(heq _ (hst_r u a v hu ha hv)).trans (hE.hstep_out u a v hu ha hv h1 h2).1,
        (heq _ (hst_r v a u hv ha hu)).trans (hE.hstep_out u a v hu ha hv h1 h2).2⟩⟩

/-- Specification of `stepMemCode d`: pops the ε-NFA interval `[lo, lo + E.stateCount)`,
eliminates ε-transitions via Warshall closure, appends `rpnShift lo (formulaToRPN (nfaToBfa
(elimEps E)).init)`, and writes `((elimEps E).step i a j).toNat` into `nfaTrans`. -/
theorem exec_stepMem {d L w lo outBase0 : ℕ} {E : FinEpsNFA (Fin d)} {pref : List ℕ}
    {x : Data 26}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L)) (hregs : RegsOk d L x)
    (hnext : x.regs rNextSt = lo + E.stateCount) (hsp : x.regs rSp = 1)
    (houtBase : baseOut d L ≤ outBase0)
    (houtPos : x.regs rOutPos = outBase0 + pref.length)
    (houtFit : outBase0 + pref.length + 2 * E.stateCount + 4 ≤ maxVal d L)
    (hpref : Block.HoldsList outBase0 pref x.mem)
    (hstk0 : x.mem (baseStkLo L) = lo)
    (hE : HoldsEpsInterval d L lo x.mem E)
    (hnt0 : NTransZeroFrom d L lo x.mem) :
    let initRPN := rpnShift lo (formulaToRPN (nfaToBfa (elimEps E)).init)
    let n := E.stateCount
    ∃ y, ExecWithin w (stepMemCode d) x y
        (n * (n * (15 * n + 21) + 20) + 6 + (n * (12 * n + 22) + 12) +
          (n * (d * (n * (n * (30 * n + 7) + 7) + 8) + 8) + 4) + 10) ∧
      RegsOk d L y ∧ y.regs rNextSt = lo + n ∧ y.regs rSp = 0 ∧ y.regs rIdx = x.regs rIdx ∧
      y.regs rOutPos = outBase0 + (pref ++ initRPN).length ∧
      Block.HoldsList outBase0 (pref ++ initRPN) y.mem ∧
      (∀ (i : Fin n) (a : Fin d) (j : Fin n),
        y.mem (baseNTrans d L + ((lo + i.val) * d + a.val) * stride L + (lo + j.val)) =
          ((elimEps E).step i a j).toNat) ∧
      NTransZeroFrom d L (lo + n) y.mem ∧
      (∀ a, a < baseReach d L → y.mem a = x.mem a) ∧
      (∀ u a v, u < stride L → a < d → v < stride L →
        (u < lo ∨ lo + n ≤ u ∨ v < lo ∨ lo + n ≤ v) →
        y.mem (baseNTrans d L + (u * d + a) * stride L + v) =
          x.mem (baseNTrans d L + (u * d + a) * stride L + v)) := by
  let initRPN := rpnShift lo (formulaToRPN (nfaToBfa (elimEps E)).init)
  obtain ⟨_, _, _, _, hba, hbe, hbs, hbr, hbn, hbt, hbo_eq⟩ := memLayout_eqs d L
  have hhiS : lo + E.stateCount ≤ stride L := hE.hhi
  have h1fit : Fits w 1 := fits_of_le_200 hfit (by omega)
  have hf_sl0 : Fits w (baseStkLo L + 0) :=
    fits_of_le_maxVal hfit (addr_stkLo_le hL (by omega))
  have hzero_add : baseStkLo L + 0 = baseStkLo L := Nat.add_zero _
  unfold stepMemCode
  wram_exec [hregs.hStkLo, hnext, hsp, h1fit, hf_sl0, hzero_add, hstk0]
  have hregs0 : RegsOk d L (((((x.set rT1 1).set rSp 0).set rT2 (baseStkLo L)).set rLo lo).set
      rHi (lo + E.stateCount)) :=
    hregs.of_preserves (fun r hr => by
      have h1 : r ≠ rSp := reg_ne_of_val_lt hr (by decide)
      have h2 : r ≠ rLo := reg_ne_of_val_lt hr (by decide)
      have h3 : r ≠ rHi := reg_ne_of_val_lt hr (by decide)
      have h4 : r ≠ rT1 := reg_ne_of_val_lt hr (by decide)
      have h5 : r ≠ rT2 := reg_ne_of_val_lt hr (by decide)
      simp [h1, h2, h3, h4, h5])
  refine WP.of_spec (exec_warshall (E := E) (lo := lo) hL hfit hregs0 (by wram_simp)
    (by wram_simp) (by wram_simp; exact hE)) ?_
  rintro y₁ ⟨hpres₁, hy₁Lo, hy₁Hi, hreach₁, hfr₁⟩
  simp only [Data.set_mem] at hfr₁
  have hry₁ := hregs0.of_preserves (fun r hr => hpres₁ r (by omega))
  have hy₁Out : y₁.regs rOutPos = outBase0 + pref.length := by
    rw [hpres₁ rOutPos (by decide)]; wram_simp [houtPos]
  have hy₁Next : y₁.regs rNextSt = lo + E.stateCount := by
    rw [hpres₁ rNextSt (by decide)]; wram_simp [hnext]
  have hy₁Sp : y₁.regs rSp = 0 := by rw [hpres₁ rSp (by decide)]; wram_simp
  have hy₁Idx : y₁.regs rIdx = x.regs rIdx := by rw [hpres₁ rIdx (by decide)]; wram_simp
  have hns_le_out : baseNStart d L ≤ baseOut d L := by omega
  have hpref₁ : Block.HoldsList outBase0 pref y₁.mem :=
    hpref.frame (fun a ha1 _ => hfr₁ a (.inr (by omega)))
  have hE₁ : HoldsEpsInterval d L lo y₁.mem E :=
    holdsEpsInterval_of_eq_lt_reach hE (fun a ha => hfr₁ a (.inl ha))
  apply WP.seq
  refine WP.of_spec (exec_elimEpsInit hL hfit hry₁ hy₁Lo hy₁Hi houtBase hy₁Out houtFit
    hpref₁ hE₁ hreach₁) ?_
  rintro y₂ ⟨hpres₂, hy₂Lo, hy₂Hi, hy₂Out, hhold₂, hfr₂⟩
  have hry₂ := hry₁.of_preserves (fun r hr => hpres₂ r (by omega)
    (reg_ne_of_val_lt hr (by decide)))
  have hy₂Next : y₂.regs rNextSt = lo + E.stateCount :=
    (hpres₂ rNextSt (by decide) (by decide)).trans hy₁Next
  have hy₂Sp : y₂.regs rSp = 0 := (hpres₂ rSp (by decide) (by decide)).trans hy₁Sp
  have hy₂Idx : y₂.regs rIdx = x.regs rIdx := (hpres₂ rIdx (by decide) (by decide)).trans hy₁Idx
  have hlt_ns : ∀ a, a < baseNStart d L → y₂.mem a = y₁.mem a := fun a ha => hfr₂ a (.inl ha)
  have hE₂ : HoldsEpsInterval d L lo y₂.mem E :=
    holdsEpsInterval_of_eq_lt_reach hE₁ (fun a ha => hlt_ns a (by omega))
  have hreach₂ : ∀ i j : Fin E.stateCount,
      y₂.mem (baseReach d L + (lo + i.val) * stride L + (lo + j.val)) =
        (warshallClosure E.stateCount E.eps i j).toNat := fun i j => by
    have hlt := reach_lt_nStart (d := d) (L := L) (u := lo + i.val) (v := lo + j.val)
      (by omega) (by omega)
    exact (hlt_ns _ (by omega)).trans (hreach₁ i j)
  have hnt_lt_out : ∀ u a v, u < stride L → a < d → v < stride L →
      baseNTrans d L + (u * d + a) * stride L + v < baseOut d L := fun u a v hu ha hv => by
    have h1 : (u + 1) * d ≤ stride L * d := Nat.mul_le_mul_right d hu
    have h2 : (u + 1) * d = u * d + d := by ring
    have h3 : (u * d + a + 1) * stride L ≤ stride L * d * stride L :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : (u * d + a + 1) * stride L = (u * d + a) * stride L + stride L := by ring
    omega
  have hnt_eq₂ : ∀ u a v, u < stride L → a < d → v < stride L →
      y₂.mem (baseNTrans d L + (u * d + a) * stride L + v) =
        x.mem (baseNTrans d L + (u * d + a) * stride L + v) := fun u a v hu ha hv => by
    have hlt := hnt_lt_out u a v hu ha hv
    exact (hfr₂ _ (.inr ⟨by omega, by omega⟩)).trans (hfr₁ _ (.inr (by omega)))
  have hinit0 : ∀ (i : Fin E.stateCount) (a : Fin d) (j : Fin E.stateCount),
      y₂.mem (baseNTrans d L + ((lo + i.val) * d + a.val) * stride L + (lo + j.val)) = 0 := by
    intro i a j
    have hiS : lo + i.val < stride L := by omega
    have hjS : lo + j.val < stride L := by omega
    rw [hnt_eq₂ _ _ _ hiS a.isLt hjS]
    exact hnt0 _ _ _ hiS a.isLt hjS (.inl (by omega))
  refine WP.of_spec (exec_elimEpsTrans hL hfit hry₂ hy₂Lo hy₂Hi hE₂ hreach₂ hinit0) ?_
  rintro y₃ ⟨hpres₃, hnt₃, hfr₃⟩
  have hry₃ := hry₂.of_preserves (fun r hr => hpres₃ r (by omega))
  have hlt_out_all : ∀ u sym v, lo ≤ u → u < lo + E.stateCount → sym < d → lo ≤ v →
      v < lo + E.stateCount → baseNTrans d L + (u * d + sym) * stride L + v < baseOut d L :=
    fun u sym v _ hu hs _ hv => hnt_lt_out u sym v (by omega) hs (by omega)
  refine ⟨by omega, hry₃,
    (hpres₃ rNextSt (by decide)).trans hy₂Next,
    (hpres₃ rSp (by decide)).trans hy₂Sp,
    (hpres₃ rIdx (by decide)).trans hy₂Idx,
    (hpres₃ rOutPos (by decide)).trans hy₂Out,
    hhold₂.frame (fun addr ha1 _ => hfr₃ addr fun u sym v hu1 hu2 hs hv1 hv2 => by
      have := hlt_out_all u sym v hu1 hu2 hs hv1 hv2; omega),
    hnt₃, ?_, ?_, ?_⟩
  · intro u a v hu ha hv hge
    have hne : ∀ u' sym' v', lo ≤ u' → u' < lo + E.stateCount → sym' < d → lo ≤ v' →
        v' < lo + E.stateCount →
        baseNTrans d L + (u * d + a) * stride L + v ≠
          baseNTrans d L + (u' * d + sym') * stride L + v' := fun u' sym' v' _ hu2 hs _ hv2 =>
      baseNTrans_idx_ne ha hs hv (by omega) (by omega)
    rw [hfr₃ _ hne, hnt_eq₂ u a v hu ha hv]
    exact hnt0 u a v hu ha hv (by omega)
  · intro addr hlt
    have h1 : y₃.mem addr = y₂.mem addr :=
      hfr₃ addr fun u sym v _ _ _ _ _ => by omega
    have h2 : y₂.mem addr = y₁.mem addr := hlt_ns addr (by omega)
    exact h1.trans (h2.trans (hfr₁ addr (.inl hlt)))
  · intro u a v hu ha hv hout
    have hne : ∀ u' sym' v', lo ≤ u' → u' < lo + E.stateCount → sym' < d → lo ≤ v' →
        v' < lo + E.stateCount →
        baseNTrans d L + (u * d + a) * stride L + v ≠
          baseNTrans d L + (u' * d + sym') * stride L + v' := fun u' sym' v' hu1 hu2 hs hv1 hv2 =>
      baseNTrans_idx_ne ha hs hv (by omega) (by omega)
    exact (hfr₃ _ hne).trans (hnt_eq₂ u a v hu ha hv)

/-! ### Generic Token-Loop Dispatchers (`stepLoopBody`) -/

private theorem fits_idx1 {d L w idx : ℕ} (hL : 2 ≤ L) (hfit : Fits w (maxVal d L))
    (hidx : idx < L) : Fits w (1 + idx) ∧ Fits w (idx + 1) := by
  have h1 := sp_add_one_le_maxVal (d := d) hL hidx
  exact ⟨fits_of_le_maxVal hfit (by omega), fits_of_le_maxVal hfit h1⟩

private theorem exec_stepLoopBody_of_token {d L w idx T K : ℕ} {x : Data 26} {P : Data 26 → Prop}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L)) (hidxL : idx < L)
    (htok : ∃ y, ExecWithin w (stepTokenCode d) x y (T + K) ∧ y.regs rIdx = idx ∧ P y) :
    ∃ z, ExecWithin w (stepLoopBody d) x z (T + (K + 3)) ∧
      z.regs rIdx = idx + 1 ∧
      (∃ y, P y ∧ (∀ r : Fin 26, r.val < 15 → z.regs r = y.regs r) ∧ z.mem = y.mem) := by
  have h1f : Fits w 1 := fits_of_le_200 hfit (by omega)
  have ⟨_, hidx1⟩ := fits_idx1 hL hfit hidxL
  unfold stepLoopBody
  apply WP.exists_execWithin
  apply WP.seq
  refine WP.of_spec htok ?_
  rintro y ⟨hyIdx, hPy⟩
  wram_exec [hyIdx, h1f, hidx1]
  refine ⟨by wram_simp, y, hPy, fun r hr => ?_, by simp⟩
  have h1 : r ≠ rIdx := reg_ne_of_val_lt hr (by decide)
  have h2 : r ≠ rT1 := reg_ne_of_val_lt hr (by decide)
  simp [h1, h2]

private lemma regs_lt16_ne_t12 {r : Fin 26} (hr : r.val < 16) : r ≠ rT1 ∧ r ≠ rT2 :=
  ⟨reg_ne_of_lt hr (by decide), reg_ne_of_lt hr (by decide)⟩

private lemma fits_1_to_8 {d L w : ℕ} (hfit : Fits w (maxVal d L)) :
    Fits w 1 ∧ Fits w 2 ∧ Fits w 3 ∧ Fits w 4 ∧
    Fits w 5 ∧ Fits w 6 ∧ Fits w 7 ∧ Fits w 8 :=
  ⟨fits_of_le_200 hfit (by omega), fits_of_le_200 hfit (by omega),
   fits_of_le_200 hfit (by omega), fits_of_le_200 hfit (by omega),
   fits_of_le_200 hfit (by omega), fits_of_le_200 hfit (by omega),
   fits_of_le_200 hfit (by omega), fits_of_le_200 hfit (by omega)⟩

/-- Lift a branch specification on `stepZeroCode` through `stepLoopBody d`. -/
theorem exec_stepLoopBody_zero {d L w idx T : ℕ} {x : Data 26} {P : Data 26 → Prop}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L))
    (hidx : x.regs rIdx = idx) (hidxL : idx < L) (htok : x.mem (1 + idx) = 0)
    (hbranch : ∀ x' : Data 26, (∀ r : Fin 26, r.val < 16 → x'.regs r = x.regs r) →
      x'.mem = x.mem → ∃ y, ExecWithin w stepZeroCode x' y T ∧ y.regs rIdx = idx ∧ P y) :
    ∃ z, ExecWithin w (stepLoopBody d) x z (T + 15) ∧
      z.regs rIdx = idx + 1 ∧
      (∃ y, P y ∧ (∀ r : Fin 26, r.val < 15 → z.regs r = y.regs r) ∧ z.mem = y.mem) := by
  refine exec_stepLoopBody_of_token (K := 12) hL hfit hidxL ?_
  obtain ⟨h1f, _, _, _, _, _, _, _⟩ := fits_1_to_8 hfit
  have ⟨h1idx, _⟩ := fits_idx1 hL hfit hidxL
  unfold stepTokenCode
  wram_exec [hidx, h1f, h1idx, htok]
  refine WP.of_spec (hbranch _ (fun r hr => by
    obtain ⟨h1, h2⟩ := regs_lt16_ne_t12 hr; simp [h1, h2]) (by wram_simp))
    (fun _ h => ⟨by omega, h⟩)

/-- Lift a branch specification on `stepEpsCode` through `stepLoopBody d`. -/
theorem exec_stepLoopBody_eps {d L w idx T : ℕ} {x : Data 26} {P : Data 26 → Prop}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L))
    (hidx : x.regs rIdx = idx) (hidxL : idx < L) (htok : x.mem (1 + idx) = 1)
    (hbranch : ∀ x' : Data 26, (∀ r : Fin 26, r.val < 16 → x'.regs r = x.regs r) →
      x'.mem = x.mem → ∃ y, ExecWithin w stepEpsCode x' y T ∧ y.regs rIdx = idx ∧ P y) :
    ∃ z, ExecWithin w (stepLoopBody d) x z (T + 20) ∧
      z.regs rIdx = idx + 1 ∧
      (∃ y, P y ∧ (∀ r : Fin 26, r.val < 15 → z.regs r = y.regs r) ∧ z.mem = y.mem) := by
  refine exec_stepLoopBody_of_token (K := 17) hL hfit hidxL ?_
  obtain ⟨h1f, _, _, _, _, _, _, _⟩ := fits_1_to_8 hfit
  have ⟨h1idx, _⟩ := fits_idx1 hL hfit hidxL
  unfold stepTokenCode
  wram_exec [hidx, h1f, h1idx, htok]
  refine WP.of_spec (hbranch _ (fun r hr => by
    obtain ⟨h1, h2⟩ := regs_lt16_ne_t12 hr; simp [h1, h2]) (by wram_simp))
    (fun _ h => ⟨by omega, h⟩)

/-- Lift a branch specification on `stepPlusCode` through `stepLoopBody d`. -/
theorem exec_stepLoopBody_plus {d L w idx T : ℕ} {x : Data 26} {P : Data 26 → Prop}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L))
    (hidx : x.regs rIdx = idx) (hidxL : idx < L) (htok : x.mem (1 + idx) = 2)
    (hbranch : ∀ x' : Data 26, (∀ r : Fin 26, r.val < 16 → x'.regs r = x.regs r) →
      x'.mem = x.mem → ∃ y, ExecWithin w stepPlusCode x' y T ∧ y.regs rIdx = idx ∧ P y) :
    ∃ z, ExecWithin w (stepLoopBody d) x z (T + 25) ∧
      z.regs rIdx = idx + 1 ∧
      (∃ y, P y ∧ (∀ r : Fin 26, r.val < 15 → z.regs r = y.regs r) ∧ z.mem = y.mem) := by
  refine exec_stepLoopBody_of_token (K := 22) hL hfit hidxL ?_
  obtain ⟨h1f, h2f, _, _, _, _, _, _⟩ := fits_1_to_8 hfit
  have ⟨h1idx, _⟩ := fits_idx1 hL hfit hidxL
  unfold stepTokenCode
  wram_exec [hidx, h1f, h2f, h1idx, htok]
  refine WP.of_spec (hbranch _ (fun r hr => by
    obtain ⟨h1, h2⟩ := regs_lt16_ne_t12 hr; simp [h1, h2]) (by wram_simp))
    (fun _ h => ⟨by omega, h⟩)

/-- Lift a branch specification on `stepCompCode` through `stepLoopBody d`. -/
theorem exec_stepLoopBody_comp {d L w idx T : ℕ} {x : Data 26} {P : Data 26 → Prop}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L))
    (hidx : x.regs rIdx = idx) (hidxL : idx < L) (htok : x.mem (1 + idx) = 3)
    (hbranch : ∀ x' : Data 26, (∀ r : Fin 26, r.val < 16 → x'.regs r = x.regs r) →
      x'.mem = x.mem → ∃ y, ExecWithin w stepCompCode x' y T ∧ y.regs rIdx = idx ∧ P y) :
    ∃ z, ExecWithin w (stepLoopBody d) x z (T + 30) ∧
      z.regs rIdx = idx + 1 ∧
      (∃ y, P y ∧ (∀ r : Fin 26, r.val < 15 → z.regs r = y.regs r) ∧ z.mem = y.mem) := by
  refine exec_stepLoopBody_of_token (K := 27) hL hfit hidxL ?_
  obtain ⟨h1f, h2f, h3f, _, _, _, _, _⟩ := fits_1_to_8 hfit
  have ⟨h1idx, _⟩ := fits_idx1 hL hfit hidxL
  unfold stepTokenCode
  wram_exec [hidx, h1f, h2f, h3f, h1idx, htok]
  refine WP.of_spec (hbranch _ (fun r hr => by
    obtain ⟨h1, h2⟩ := regs_lt16_ne_t12 hr; simp [h1, h2]) (by wram_simp))
    (fun _ h => ⟨by omega, h⟩)

/-- Lift a branch specification on `stepStarCode` through `stepLoopBody d`. -/
theorem exec_stepLoopBody_star {d L w idx T : ℕ} {x : Data 26} {P : Data 26 → Prop}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L))
    (hidx : x.regs rIdx = idx) (hidxL : idx < L) (htok : x.mem (1 + idx) = 4)
    (hbranch : ∀ x' : Data 26, (∀ r : Fin 26, r.val < 16 → x'.regs r = x.regs r) →
      x'.mem = x.mem → ∃ y, ExecWithin w stepStarCode x' y T ∧ y.regs rIdx = idx ∧ P y) :
    ∃ z, ExecWithin w (stepLoopBody d) x z (T + 35) ∧
      z.regs rIdx = idx + 1 ∧
      (∃ y, P y ∧ (∀ r : Fin 26, r.val < 15 → z.regs r = y.regs r) ∧ z.mem = y.mem) := by
  refine exec_stepLoopBody_of_token (K := 32) hL hfit hidxL ?_
  obtain ⟨h1f, h2f, h3f, h4f, _, _, _, _⟩ := fits_1_to_8 hfit
  have ⟨h1idx, _⟩ := fits_idx1 hL hfit hidxL
  unfold stepTokenCode
  wram_exec [hidx, h1f, h2f, h3f, h4f, h1idx, htok]
  refine WP.of_spec (hbranch _ (fun r hr => by
    obtain ⟨h1, h2⟩ := regs_lt16_ne_t12 hr; simp [h1, h2]) (by wram_simp))
    (fun _ h => ⟨by omega, h⟩)

/-- Lift a branch specification on `stepMemCode d` through `stepLoopBody d`. -/
theorem exec_stepLoopBody_mem {d L w idx T : ℕ} {x : Data 26} {P : Data 26 → Prop}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L))
    (hidx : x.regs rIdx = idx) (hidxL : idx < L) (htok : x.mem (1 + idx) = 5)
    (hbranch : ∀ x' : Data 26, (∀ r : Fin 26, r.val < 16 → x'.regs r = x.regs r) →
      x'.mem = x.mem → ∃ y, ExecWithin w (stepMemCode d) x' y T ∧ y.regs rIdx = idx ∧ P y) :
    ∃ z, ExecWithin w (stepLoopBody d) x z (T + 40) ∧
      z.regs rIdx = idx + 1 ∧
      (∃ y, P y ∧ (∀ r : Fin 26, r.val < 15 → z.regs r = y.regs r) ∧ z.mem = y.mem) := by
  refine exec_stepLoopBody_of_token (K := 37) hL hfit hidxL ?_
  obtain ⟨h1f, h2f, h3f, h4f, h5f, _, _, _⟩ := fits_1_to_8 hfit
  have ⟨h1idx, _⟩ := fits_idx1 hL hfit hidxL
  unfold stepTokenCode
  wram_exec [hidx, h1f, h2f, h3f, h4f, h5f, h1idx, htok]
  refine WP.of_spec (hbranch _ (fun r hr => by
    obtain ⟨h1, h2⟩ := regs_lt16_ne_t12 hr; simp [h1, h2]) (by wram_simp))
    (fun _ h => ⟨by omega, h⟩)

/-- Lift a branch specification on `stepAndCode` through `stepLoopBody d`. -/
theorem exec_stepLoopBody_and {d L w idx T : ℕ} {x : Data 26} {P : Data 26 → Prop}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L))
    (hidx : x.regs rIdx = idx) (hidxL : idx < L) (htok : x.mem (1 + idx) = 6)
    (hbranch : ∀ x' : Data 26, (∀ r : Fin 26, r.val < 16 → x'.regs r = x.regs r) →
      x'.mem = x.mem → ∃ y, ExecWithin w stepAndCode x' y T ∧ y.regs rIdx = idx ∧ P y) :
    ∃ z, ExecWithin w (stepLoopBody d) x z (T + 45) ∧
      z.regs rIdx = idx + 1 ∧
      (∃ y, P y ∧ (∀ r : Fin 26, r.val < 15 → z.regs r = y.regs r) ∧ z.mem = y.mem) := by
  refine exec_stepLoopBody_of_token (K := 42) hL hfit hidxL ?_
  obtain ⟨h1f, h2f, h3f, h4f, h5f, h6f, _, _⟩ := fits_1_to_8 hfit
  have ⟨h1idx, _⟩ := fits_idx1 hL hfit hidxL
  unfold stepTokenCode
  wram_exec [hidx, h1f, h2f, h3f, h4f, h5f, h6f, h1idx, htok]
  refine WP.of_spec (hbranch _ (fun r hr => by
    obtain ⟨h1, h2⟩ := regs_lt16_ne_t12 hr; simp [h1, h2]) (by wram_simp))
    (fun _ h => ⟨by omega, h⟩)

/-- Lift a branch specification on `stepOrCode` through `stepLoopBody d`. -/
theorem exec_stepLoopBody_or {d L w idx T : ℕ} {x : Data 26} {P : Data 26 → Prop}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L))
    (hidx : x.regs rIdx = idx) (hidxL : idx < L) (htok : x.mem (1 + idx) = 7)
    (hbranch : ∀ x' : Data 26, (∀ r : Fin 26, r.val < 16 → x'.regs r = x.regs r) →
      x'.mem = x.mem → ∃ y, ExecWithin w stepOrCode x' y T ∧ y.regs rIdx = idx ∧ P y) :
    ∃ z, ExecWithin w (stepLoopBody d) x z (T + 50) ∧
      z.regs rIdx = idx + 1 ∧
      (∃ y, P y ∧ (∀ r : Fin 26, r.val < 15 → z.regs r = y.regs r) ∧ z.mem = y.mem) := by
  refine exec_stepLoopBody_of_token (K := 47) hL hfit hidxL ?_
  obtain ⟨h1f, h2f, h3f, h4f, h5f, h6f, h7f, _⟩ := fits_1_to_8 hfit
  have ⟨h1idx, _⟩ := fits_idx1 hL hfit hidxL
  unfold stepTokenCode
  wram_exec [hidx, h1f, h2f, h3f, h4f, h5f, h6f, h7f, h1idx, htok]
  refine WP.of_spec (hbranch _ (fun r hr => by
    obtain ⟨h1, h2⟩ := regs_lt16_ne_t12 hr; simp [h1, h2]) (by wram_simp))
    (fun _ h => ⟨by omega, h⟩)

/-- Lift a branch specification on `stepNotCode` through `stepLoopBody d`. -/
theorem exec_stepLoopBody_not {d L w idx T : ℕ} {x : Data 26} {P : Data 26 → Prop}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L))
    (hidx : x.regs rIdx = idx) (hidxL : idx < L) (htok : x.mem (1 + idx) = 8)
    (hbranch : ∀ x' : Data 26, (∀ r : Fin 26, r.val < 16 → x'.regs r = x.regs r) →
      x'.mem = x.mem → ∃ y, ExecWithin w stepNotCode x' y T ∧ y.regs rIdx = idx ∧ P y) :
    ∃ z, ExecWithin w (stepLoopBody d) x z (T + 55) ∧
      z.regs rIdx = idx + 1 ∧
      (∃ y, P y ∧ (∀ r : Fin 26, r.val < 15 → z.regs r = y.regs r) ∧ z.mem = y.mem) := by
  refine exec_stepLoopBody_of_token (K := 52) hL hfit hidxL ?_
  obtain ⟨h1f, h2f, h3f, h4f, h5f, h6f, h7f, h8f⟩ := fits_1_to_8 hfit
  have ⟨h1idx, _⟩ := fits_idx1 hL hfit hidxL
  unfold stepTokenCode
  wram_exec [hidx, h1f, h2f, h3f, h4f, h5f, h6f, h7f, h8f, h1idx, htok]
  refine WP.of_spec (hbranch _ (fun r hr => by
    obtain ⟨h1, h2⟩ := regs_lt16_ne_t12 hr; simp [h1, h2]) (by wram_simp))
    (fun _ h => ⟨by omega, h⟩)

/-- Lift a branch specification on `stepCharCode d` through `stepLoopBody d`. -/
theorem exec_stepLoopBody_char {d L w idx T : ℕ} {a : Fin d} {x : Data 26} {P : Data 26 → Prop}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L))
    (hidx : x.regs rIdx = idx) (hidxL : idx < L) (htok : x.mem (1 + idx) = 9 + a.val)
    (hbranch : ∀ x' : Data 26, (∀ r : Fin 26, r.val < 16 → x'.regs r = x.regs r) →
      x'.regs rT1 = 9 + a.val → x'.mem = x.mem →
      ∃ y, ExecWithin w (stepCharCode d) x' y T ∧ y.regs rIdx = idx ∧ P y) :
    ∃ z, ExecWithin w (stepLoopBody d) x z (T + 55) ∧
      z.regs rIdx = idx + 1 ∧
      (∃ y, P y ∧ (∀ r : Fin 26, r.val < 15 → z.regs r = y.regs r) ∧ z.mem = y.mem) := by
  refine exec_stepLoopBody_of_token (K := 52) hL hfit hidxL ?_
  obtain ⟨h1f, h2f, h3f, h4f, h5f, h6f, h7f, h8f⟩ := fits_1_to_8 hfit
  have ⟨h1idx, _⟩ := fits_idx1 hL hfit hidxL
  have hne0 : 9 + a.val ≠ 0 := by omega
  have hne1 : 9 + a.val ≠ 1 := by omega
  have hne2 : 9 + a.val ≠ 2 := by omega
  have hne3 : 9 + a.val ≠ 3 := by omega
  have hne4 : 9 + a.val ≠ 4 := by omega
  have hne5 : 9 + a.val ≠ 5 := by omega
  have hne6 : 9 + a.val ≠ 6 := by omega
  have hne7 : 9 + a.val ≠ 7 := by omega
  have hne8 : 9 + a.val ≠ 8 := by omega
  unfold stepTokenCode
  wram_exec [hidx, h1f, h2f, h3f, h4f, h5f, h6f, h7f, h8f, h1idx, htok,
    hne0, hne1, hne2, hne3, hne4, hne5, hne6, hne7, hne8]
  refine WP.of_spec (hbranch _ (fun r hr => by
    obtain ⟨h1, h2⟩ := regs_lt16_ne_t12 hr; simp [h1, h2]) (by wram_simp) (by wram_simp))
    (fun _ h => ⟨by omega, h⟩)

end Papers.arxiv_1708_09073
