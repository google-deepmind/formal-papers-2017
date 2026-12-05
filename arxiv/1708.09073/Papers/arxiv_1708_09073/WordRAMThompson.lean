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
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Verified Word-RAM Subroutines for Thompson Construction

This module implements and verifies the branch-free fixed-stride Word-RAM subroutines for
Thompson union, Kleene star, and concatenation (`thompsonUnionCode`, `thompsonStarCode`,
`thompsonConcatCode`) used to prove **Theorem 1 (Polynomial time encoding)**
(`main.tex:270–272`) in `PolyTime.lean`.

## Main definitions

* `Papers.arxiv_1708_09073.wireStartCode`, `Papers.arxiv_1708_09073.wireAccCode`: shared
  branch-free wiring loops for fresh Thompson start/accept states.
* `Papers.arxiv_1708_09073.thompsonUnionCode`, `Papers.arxiv_1708_09073.thompsonStarCode`,
  `Papers.arxiv_1708_09073.thompsonConcatCode`: zero-copy Thompson ε-NFA combinators.

## Main results

* `Papers.arxiv_1708_09073.exec_thompsonUnion`,
  `Papers.arxiv_1708_09073.exec_thompsonStar`,
  `Papers.arxiv_1708_09073.exec_thompsonConcat`.
-/

public section

namespace Papers.arxiv_1708_09073

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.WordRAM

/-- Branch-free loop copying `start[u]` into `eps[rQ2, u]` and zeroing `start[u]` for
`u ∈ [rLo, rHi)`. -/
def wireStartCode : Code .standard 26 :=
  ram[
    rU ← rLo;
    while rU < rHi do [
      rT1 ← rStart + rU;
      rT2 ← *rT1;
      rT3 ← rQ2 * rS;
      rT3 ← rT3 + rU;
      rT3 ← rEps + rT3;
      *rT3 ← rT2;
      rT2 ← #0;
      *rT1 ← rT2;
      rT2 ← #1;
      rU ← rU + rT2
    ]
  ]

/-- Branch-free loop copying `acc[u]` into `eps[u, rQ2]` and zeroing `acc[u]` for
`u ∈ [rLo, rHi)`. -/
def wireAccCode : Code .standard 26 :=
  ram[
    rU ← rLo;
    while rU < rHi do [
      rT1 ← rAcc + rU;
      rT2 ← *rT1;
      rT3 ← rU * rS;
      rT3 ← rT3 + rQ2;
      rT3 ← rEps + rT3;
      *rT3 ← rT2;
      rT2 ← #0;
      *rT1 ← rT2;
      rT2 ← #1;
      rU ← rU + rT2
    ]
  ]

private theorem exec_wireStart {d L w lo hi s : ℕ} {x : Data 26}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L)) (hregs : RegsOk d L x)
    (hlo : x.regs rLo = lo) (hhi : x.regs rHi = hi) (hs : x.regs rQ2 = s)
    (hle : lo ≤ hi) (hhiS : hi ≤ stride L) (hsS : s < stride L)
    (hval : ∀ u, lo ≤ u → u < hi → x.mem (baseStart L + u) ≤ 1) :
    ∃ y, ExecWithin w wireStartCode x y (12 * (hi - lo) + 3) ∧
      PreservesPersistent x y ∧
      y.regs rLo = lo ∧ y.regs rHi = hi ∧ y.regs rQ2 = s ∧
      (∀ u, lo ≤ u → u < hi →
        y.mem (baseStart L + u) = 0 ∧
        y.mem (baseEps L + s * stride L + u) = x.mem (baseStart L + u)) ∧
      (∀ a, (∀ u, lo ≤ u → u < hi →
        a ≠ baseStart L + u ∧ a ≠ baseEps L + s * stride L + u) → y.mem a = x.mem a) := by
  have h1fit : Fits w 1 := fits_of_le_200 hfit (by decide)
  unfold wireStartCode
  wram_exec [hlo]
  let P (j : ℕ) (y : Data 26) : Prop :=
    lo ≤ j ∧ j ≤ hi ∧ PreservesPersistent x y ∧
    y.regs rLo = lo ∧ y.regs rHi = hi ∧ y.regs rQ2 = s ∧
    (∀ u, lo ≤ u → u < j →
      y.mem (baseStart L + u) = 0 ∧
      y.mem (baseEps L + s * stride L + u) = x.mem (baseStart L + u)) ∧
    (∀ a, (∀ u, lo ≤ u → u < j →
      a ≠ baseStart L + u ∧ a ≠ baseEps L + s * stride L + u) → y.mem a = x.mem a)
  refine WP.of_spec (ExecWithin.loop_count (T := 10) (index := rU) (limit := rHi) P
    (fun y hP => hP.2.2.2.2.1) ?_ (by wram_simp; exact hle) ?_) ?_
  · intro y hP hlt
    rcases hP with ⟨hloj, hjhi, hpres, hyLo, hyHi, hyS, hdone, hframe⟩
    set u := y.regs rU with hu_def
    have hu_lt : u < hi := by simpa only [hyHi] using hlt
    have hu_S : u < stride L := by omega
    have hry := hregs.of_preserves (fun r hr => hpres r (by omega))
    have hba : baseAcc L = baseStart L + stride L := rfl
    have hbe : baseEps L = baseAcc L + stride L := rfl
    have hst_eq : y.mem (baseStart L + u) = x.mem (baseStart L + u) :=
      hframe _ fun v _ hv2 => ⟨by omega, by omega⟩
    have hst_val_fit : Fits w (y.mem (baseStart L + u)) :=
      fits_of_le_200 hfit (by rw [hst_eq]; have := hval u hloj hu_lt; omega)
    have hf_st : Fits w (baseStart L + u) := fits_of_le_maxVal hfit (addr_start_le hL hu_S)
    have hf_sS : Fits w (s * stride L) := fits_of_le_maxVal hfit (by
      have := mul_stride_le_maxVal (d := d) hL hsS hu_S; omega)
    have hf_sSu : Fits w (s * stride L + u) :=
      fits_of_le_maxVal hfit (mul_stride_le_maxVal hL hsS hu_S)
    have hf_eps : Fits w (baseEps L + (s * stride L + u)) := fits_of_le_maxVal hfit (by
      have := addr_eps_le (d := d) hL hsS hu_S; omega)
    have hf_u1 : Fits w (u + 1) := fits_of_le_maxVal hfit (u_add_one_le_maxVal hL hu_S)
    wram_exec [hry.hS, hry.hStart, hry.hEps, hyS, h1fit, hst_val_fit, hf_st, hf_sS, hf_sSu,
      hf_eps, hf_u1]
    dsimp only [P]
    wram_simp [hyLo, hyHi, hyS, ← hu_def]
    refine ⟨by omega, by omega, fun r hr => ?_, ?_, ?_⟩
    · have hne1 : r ≠ rU := reg_ne_of_lt hr (by decide)
      have hne2 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
      have hne3 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
      have hne4 : r ≠ rT3 := reg_ne_of_lt hr (by decide)
      rw [← hpres r hr]; simp [hne1, hne2, hne3, hne4]
    · intro v hv1 hv2
      by_cases hvu : v = u
      · rw [hvu]
        have hassoc : baseEps L + (s * stride L + u) = baseEps L + s * stride L + u := by omega
        simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_self, ← hassoc, Function.update_self, hst_eq]; exact ⟨rfl, rfl⟩
      · have hd := hdone v hv1 (by omega)
        have h1 : baseStart L + v ≠ baseStart L + u := by omega
        have h2 : baseStart L + v ≠ baseEps L + (s * stride L + u) := by omega
        have h4 : baseEps L + s * stride L + v ≠ baseEps L + (s * stride L + u) := by omega
        simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h4]; exact hd
    · intro a ha
      have hau := ha u hloj (by omega)
      have hne2 : a ≠ baseEps L + (s * stride L + u) := by have := hau.2; omega
      simp only [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne hau.1, Function.update_of_ne hne2]
      exact hframe a fun v hv1 hv2 => ha v hv1 (by omega)
  · dsimp only [P]
    wram_simp [hlo, hhi, hs]
    refine ⟨le_rfl, hle, fun r hr => ?_, fun u hu1 hu2 => (Nat.not_lt_of_ge hu1 hu2).elim,
      fun _ _ => trivial⟩
    have hne : r ≠ rU := reg_ne_of_lt hr (by decide)
    simp [hne]
  · rintro y ⟨⟨_, _, hpres, hyLo, hyHi, hyS, hdone, hframe⟩, _⟩
    exact ⟨by wram_simp; omega, hpres, hyLo, hyHi, hyS, hdone, hframe⟩

private theorem exec_wireAcc {d L w lo hi t : ℕ} {x : Data 26}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L)) (hregs : RegsOk d L x)
    (hlo : x.regs rLo = lo) (hhi : x.regs rHi = hi) (ht : x.regs rQ2 = t)
    (hle : lo ≤ hi) (hhiS : hi ≤ stride L) (htS : t < stride L)
    (hval : ∀ u, lo ≤ u → u < hi → x.mem (baseAcc L + u) ≤ 1) :
    ∃ y, ExecWithin w wireAccCode x y (12 * (hi - lo) + 3) ∧
      PreservesPersistent x y ∧
      y.regs rLo = lo ∧ y.regs rHi = hi ∧ y.regs rQ2 = t ∧
      (∀ u, lo ≤ u → u < hi →
        y.mem (baseAcc L + u) = 0 ∧
        y.mem (baseEps L + u * stride L + t) = x.mem (baseAcc L + u)) ∧
      (∀ a, (∀ u, lo ≤ u → u < hi →
        a ≠ baseAcc L + u ∧ a ≠ baseEps L + u * stride L + t) → y.mem a = x.mem a) := by
  have h1fit : Fits w 1 := fits_of_le_200 hfit (by decide)
  unfold wireAccCode
  wram_exec [hlo]
  let P (j : ℕ) (y : Data 26) : Prop :=
    lo ≤ j ∧ j ≤ hi ∧ PreservesPersistent x y ∧
    y.regs rLo = lo ∧ y.regs rHi = hi ∧ y.regs rQ2 = t ∧
    (∀ u, lo ≤ u → u < j →
      y.mem (baseAcc L + u) = 0 ∧
      y.mem (baseEps L + u * stride L + t) = x.mem (baseAcc L + u)) ∧
    (∀ a, (∀ u, lo ≤ u → u < j →
      a ≠ baseAcc L + u ∧ a ≠ baseEps L + u * stride L + t) → y.mem a = x.mem a)
  refine WP.of_spec (ExecWithin.loop_count (T := 10) (index := rU) (limit := rHi) P
    (fun y hP => hP.2.2.2.2.1) ?_ (by wram_simp; exact hle) ?_) ?_
  · intro y hP hlt
    rcases hP with ⟨hloj, hjhi, hpres, hyLo, hyHi, hyT, hdone, hframe⟩
    set u := y.regs rU with hu_def
    have hu_lt : u < hi := by simpa only [hyHi] using hlt
    have hu_S : u < stride L := by omega
    have hry := hregs.of_preserves (fun r hr => hpres r (by omega))
    have hbe : baseEps L = baseAcc L + stride L := rfl
    have hacc_eq : y.mem (baseAcc L + u) = x.mem (baseAcc L + u) :=
      hframe _ fun v _ hv2 => ⟨by omega, by omega⟩
    have hacc_val_fit : Fits w (y.mem (baseAcc L + u)) :=
      fits_of_le_200 hfit (by rw [hacc_eq]; have := hval u hloj hu_lt; omega)
    have hf_acc : Fits w (baseAcc L + u) := fits_of_le_maxVal hfit (addr_acc_le hL hu_S)
    have hf_uS : Fits w (u * stride L) := fits_of_le_maxVal hfit (by
      have := mul_stride_le_maxVal (d := d) hL hu_S htS; omega)
    have hf_uSt : Fits w (u * stride L + t) :=
      fits_of_le_maxVal hfit (mul_stride_le_maxVal hL hu_S htS)
    have hf_eps : Fits w (baseEps L + (u * stride L + t)) := fits_of_le_maxVal hfit (by
      have := addr_eps_le (d := d) hL hu_S htS; omega)
    have hf_u1 : Fits w (u + 1) := fits_of_le_maxVal hfit (u_add_one_le_maxVal hL hu_S)
    wram_exec [hry.hS, hry.hAcc, hry.hEps, hyT, h1fit, hacc_val_fit, hf_acc, hf_uS, hf_uSt,
      hf_eps, hf_u1]
    dsimp only [P]
    wram_simp [hyLo, hyHi, hyT, ← hu_def]
    refine ⟨by omega, by omega, fun r hr => ?_, ?_, ?_⟩
    · have hne1 : r ≠ rU := reg_ne_of_lt hr (by decide)
      have hne2 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
      have hne3 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
      have hne4 : r ≠ rT3 := reg_ne_of_lt hr (by decide)
      rw [← hpres r hr]; simp [hne1, hne2, hne3, hne4]
    · intro v hv1 hv2
      by_cases hvu : v = u
      · rw [hvu]
        have hassoc : baseEps L + (u * stride L + t) = baseEps L + u * stride L + t := by omega
        simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_self, ← hassoc, Function.update_self, hacc_eq]; exact ⟨rfl, rfl⟩
      · have hd := hdone v hv1 (by omega)
        have h1 : baseAcc L + v ≠ baseAcc L + u := by omega
        have h2 : baseAcc L + v ≠ baseEps L + (u * stride L + t) := by omega
        have h4 : baseEps L + v * stride L + t ≠ baseEps L + (u * stride L + t) := by
          have := idx2_ne (S := stride L) htS htS (.inl hvu); omega
        simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h4]; exact hd
    · intro a ha
      have hau := ha u hloj (by omega)
      have hne2 : a ≠ baseEps L + (u * stride L + t) := by have := hau.2; omega
      simp only [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne hau.1, Function.update_of_ne hne2]
      exact hframe a fun v hv1 hv2 => ha v hv1 (by omega)
  · dsimp only [P]
    wram_simp [hlo, hhi, ht]
    refine ⟨le_rfl, hle, fun r hr => ?_, fun u hu1 hu2 => (Nat.not_lt_of_ge hu1 hu2).elim,
      fun _ _ => trivial⟩
    have hne : r ≠ rU := reg_ne_of_lt hr (by decide)
    simp [hne]
  · rintro y ⟨⟨_, _, hpres, hyLo, hyHi, hyT, hdone, hframe⟩, _⟩
    exact ⟨by wram_simp; omega, hpres, hyLo, hyHi, hyT, hdone, hframe⟩

/-! ### Subroutine 1: `thompsonUnionCode` -/

/-- Branch-free Word-RAM subroutine for Thompson union on `[rLo, rHi)` (concatenating adjacent
`E₁`, `E₂`), allocating new start `s = rHi` and new accept `t = rHi + 1`. -/
def thompsonUnionCode : Code .standard 26 :=
  ram[
    rQ2 ← rHi;
    ⟪wireStartCode⟫;
    rT1 ← #1;
    rQ2 ← rHi + rT1;
    ⟪wireAccCode⟫;
    rT1 ← #1;
    rT2 ← rStart + rHi;
    *rT2 ← rT1;
    rT2 ← rAcc + rQ2;
    *rT2 ← rT1
  ]

private lemma thompson_layout (L : ℕ) :
    baseAcc L = baseStart L + stride L ∧ baseEps L = baseAcc L + stride L ∧
    baseStep L = baseEps L + stride L * stride L ∧
    (∀ u v, u < stride L → v < stride L → baseEps L + u * stride L + v < baseStep L) :=
  ⟨baseAcc_eq_add_stride L, baseEps_eq_add_stride L, baseStep_eq_add_sq L,
    fun _ _ hu hv => eps_lt_step hu hv⟩

private theorem holdsEpsInterval_union_of_mem {d L lo : ℕ} {E₁ E₂ : FinEpsNFA (Fin d)}
    {m₀ m₁ m₂ : ℕ → ℕ}
    (hbound : lo + E₁.stateCount + E₂.stateCount + 2 ≤ stride L)
    (hE₁ : HoldsEpsInterval d L lo m₀ E₁)
    (hE₂ : HoldsEpsInterval d L (lo + E₁.stateCount) m₀ E₂)
    (hzero : EpsZeroFrom d L (lo + E₁.stateCount + E₂.stateCount) m₀)
    (hdone₁ : ∀ u, lo ≤ u → u < lo + E₁.stateCount + E₂.stateCount →
      m₁ (baseStart L + u) = 0 ∧
      m₁ (baseEps L + (lo + E₁.stateCount + E₂.stateCount) * stride L + u) = m₀ (baseStart L + u))
    (hframe₁ : ∀ a, (∀ u, lo ≤ u → u < lo + E₁.stateCount + E₂.stateCount →
      a ≠ baseStart L + u ∧
      a ≠ baseEps L + (lo + E₁.stateCount + E₂.stateCount) * stride L + u) → m₁ a = m₀ a)
    (hdone₂ : ∀ u, lo ≤ u → u < lo + E₁.stateCount + E₂.stateCount →
      m₂ (baseAcc L + u) = 0 ∧
      m₂ (baseEps L + u * stride L + (lo + E₁.stateCount + E₂.stateCount + 1)) = m₁ (baseAcc L + u))
    (hframe₂ : ∀ a, (∀ u, lo ≤ u → u < lo + E₁.stateCount + E₂.stateCount →
      a ≠ baseAcc L + u ∧
      a ≠ baseEps L + u * stride L + (lo + E₁.stateCount + E₂.stateCount + 1)) → m₂ a = m₁ a) :
    let hi := lo + E₁.stateCount + E₂.stateCount
    let m₃ := Function.update (Function.update m₂ (baseStart L + hi) 1) (baseAcc L + (hi + 1)) 1
    HoldsEpsInterval d L lo m₃ (finEpsUnion E₁ E₂) ∧
    EpsZeroFrom d L (hi + 2) m₃ ∧
    (∀ a, a < baseStart L ∨ baseStep L ≤ a → m₃ a = m₀ a) ∧
    (∀ u, u < lo → m₃ (baseStart L + u) = m₀ (baseStart L + u) ∧
      m₃ (baseAcc L + u) = m₀ (baseAcc L + u)) ∧
    (∀ u v, u < lo → v < lo →
      m₃ (baseEps L + u * stride L + v) = m₀ (baseEps L + u * stride L + v)) := by
  let hi := lo + E₁.stateCount + E₂.stateCount
  obtain ⟨hba, hbe, hbs, heps_lt_step⟩ := thompson_layout L
  have hacc_y₁ : ∀ u, lo ≤ u → u < hi → m₁ (baseAcc L + u) = m₀ (baseAcc L + u) :=
    fun u _ _ => hframe₁ _ fun v _ _ => ⟨by omega, by omega⟩
  have hframe_out : ∀ a, (∀ u, lo ≤ u → u < hi →
      a ≠ baseStart L + u ∧ a ≠ baseAcc L + u ∧
      a ≠ baseEps L + hi * stride L + u ∧ a ≠ baseEps L + u * stride L + (hi + 1)) →
      a ≠ baseStart L + hi → a ≠ baseAcc L + (hi + 1) →
      (Function.update (Function.update m₂ (baseStart L + hi) 1) (baseAcc L + (hi + 1)) 1) a =
        m₀ a := by
    intro a ha hne1 hne2
    rw [Function.update_of_ne hne2, Function.update_of_ne hne1,
      hframe₂ a fun u hu1 hu2 => ⟨(ha u hu1 hu2).2.1, (ha u hu1 hu2).2.2.2⟩,
      hframe₁ a fun u hu1 hu2 => ⟨(ha u hu1 hu2).1, (ha u hu1 hu2).2.2.1⟩]
  have hne_end : baseStart L + hi ≠ baseAcc L + (hi + 1) := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- HoldsEpsInterval for finEpsUnion E₁ E₂
    refine ⟨by simp only [finEpsUnion_stateCount]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      simp only [finEpsUnion_start, unionEquiv_symm_apply, Fin.val_cast]
      by_cases h1 : i.val < E₁.stateCount
      · simp only [h1, ↓reduceDIte]
        have hne1 : baseStart L + (lo + i.val) ≠ baseAcc L + (hi + 1) := by omega
        have hne2 : baseStart L + (lo + i.val) ≠ baseStart L + hi := by omega
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
        rw [hframe₂ _ fun u _ _ => ⟨by omega, by omega⟩]
        exact (hdone₁ (lo + i.val) (by omega) (by omega)).1
      · by_cases h2 : i.val < E₁.stateCount + E₂.stateCount
        · simp only [h1, h2, ↓reduceDIte]
          have hne1 : baseStart L + (lo + i.val) ≠ baseAcc L + (hi + 1) := by omega
          have hne2 : baseStart L + (lo + i.val) ≠ baseStart L + hi := by omega
          rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
          rw [hframe₂ _ fun u _ _ => ⟨by omega, by omega⟩]
          exact (hdone₁ (lo + i.val) (by omega) (by omega)).1
        · by_cases h3 : i.val = E₁.stateCount + E₂.stateCount
          · have heq : lo + i.val = hi := by omega
            rw [heq]
            simp only [h1, h2, ↓reduceDIte]; simp only [h3]
            rw [Function.update_of_ne hne_end, Function.update_self]; rfl
          · simp only [h1, h2, ↓reduceDIte]; simp only [h3]
            have heq : lo + i.val = hi + 1 := by
              have := i.isLt; simp only [finEpsUnion_stateCount] at this; omega
            rw [heq, hframe_out _ (fun u _ hu2 => ⟨by omega, by omega, by omega, by omega⟩)
              (by omega) (by omega)]
            exact hzero.hstart (hi + 1) (by omega) (by omega)
    · intro i
      simp only [finEpsUnion_accept, unionEquiv_symm_apply, Fin.val_cast]
      by_cases h1 : i.val < E₁.stateCount
      · simp only [h1, ↓reduceDIte]
        have hne1 : baseAcc L + (lo + i.val) ≠ baseAcc L + (hi + 1) := by omega
        have hne2 : baseAcc L + (lo + i.val) ≠ baseStart L + hi := by omega
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
        exact (hdone₂ (lo + i.val) (by omega) (by omega)).1
      · by_cases h2 : i.val < E₁.stateCount + E₂.stateCount
        · simp only [h1, h2, ↓reduceDIte]
          have hne1 : baseAcc L + (lo + i.val) ≠ baseAcc L + (hi + 1) := by omega
          have hne2 : baseAcc L + (lo + i.val) ≠ baseStart L + hi := by omega
          rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
          exact (hdone₂ (lo + i.val) (by omega) (by omega)).1
        · by_cases h3 : i.val = E₁.stateCount + E₂.stateCount
          · have heq : lo + i.val = hi := by omega
            rw [heq]
            simp only [h1, h2, ↓reduceDIte]; simp only [h3]
            rw [hframe_out _ (fun u _ hu2 => ⟨by omega, by omega, by omega, by omega⟩)
              (by omega) (by omega)]
            exact hzero.hacc hi le_rfl (by omega)
          · simp only [h1, h2, ↓reduceDIte]; simp only [h3]
            have heq : lo + i.val = hi + 1 := by
              have := i.isLt; simp only [finEpsUnion_stateCount] at this; omega
            rw [heq, Function.update_self]; rfl
    · intro i j
      simp only [finEpsUnion_eps, unionEquiv_symm_apply, Fin.val_cast]
      have hi_S : lo + i.val < stride L := by
        have := i.isLt; simp only [finEpsUnion_stateCount] at this; omega
      have hj_S : lo + j.val < stride L := by
        have := j.isLt; simp only [finEpsUnion_stateCount] at this; omega
      have heps_unch : ∀ a b, a < stride L → b < stride L → (a ≠ hi ∨ b < lo ∨ hi ≤ b) →
          (b ≠ hi + 1 ∨ a < lo ∨ hi ≤ a) →
          (Function.update (Function.update m₂ (baseStart L + hi) 1) (baseAcc L + (hi + 1)) 1)
            (baseEps L + a * stride L + b) = m₀ (baseEps L + a * stride L + b) := by
        intro a b ha hb h1 h2
        apply hframe_out
        · intro u hu1 hu2
          refine ⟨by omega, by omega, ?_, ?_⟩
          · intro heq
            have hne := idx2_ne (S := stride L) (u₁ := a) (u₂ := hi) hb (by omega : u < stride L)
              (by
                rcases h1 with h | h | h
                · exact .inl h
                · exact .inr (by omega)
                · exact .inr (by omega))
            omega
          · intro heq
            have hne := idx2_ne (S := stride L) (u₁ := a) (u₂ := u) hb
              (by omega : hi + 1 < stride L)
              (by
                rcases h2 with h | h | h
                · exact .inr h
                · exact .inl (by omega)
                · exact .inl (by omega))
            omega
        · omega
        · omega
      by_cases hi1 : i.val < E₁.stateCount
      · simp only [hi1, ↓reduceDIte]
        by_cases hj1 : j.val < E₁.stateCount
        · simp only [hj1,
          ↓reduceDIte]; rw [heps_unch _ _ hi_S hj_S (.inl (by omega)) (.inl (by omega))]
          exact hE₁.heps ⟨i.val, hi1⟩ ⟨j.val, hj1⟩
        · by_cases hj2 : j.val < E₁.stateCount + E₂.stateCount
          · simp only [hj1, hj2,
            ↓reduceDIte]; rw [heps_unch _ _ hi_S hj_S (.inl (by omega)) (.inl (by omega))]
            exact (hE₁.heps_out (lo + i.val) (lo + j.val) hi_S hj_S (by omega) (by omega)).1
          · by_cases hj3 : j.val = E₁.stateCount + E₂.stateCount
            · rw [heps_unch _ _ hi_S hj_S (.inl (by omega)) (.inl (by omega))]
              simp only [hj1, hj2, ↓reduceDIte]; simp only [hj3]
              have := hzero.heps (lo + i.val) (lo +
                j.val) hi_S hj_S (.inr (by omega)); simpa [hj3] using this
            · simp only [hj1, hj2, ↓reduceDIte]; simp only [hj3]
              have heqj : lo + j.val = hi + 1 := by
                have := j.isLt; simp only [finEpsUnion_stateCount] at this; omega
              have hne1 : baseEps L + (lo + i.val) * stride L + (hi + 1) ≠
                baseAcc L + (hi + 1) := by omega
              have hne2 : baseEps L + (lo + i.val) * stride L + (hi + 1) ≠ baseStart L + hi := by
                omega
              rw [heqj]; rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
              rw [(hdone₂ (lo + i.val) (by omega) (by omega)).2, hacc_y₁ _ (by omega) (by omega)]
              exact hE₁.hacc ⟨i.val, hi1⟩
      · by_cases hi2 : i.val < E₁.stateCount + E₂.stateCount
        · simp only [hi1, hi2, ↓reduceDIte]
          by_cases hj1 : j.val < E₁.stateCount
          · simp only [hj1,
            ↓reduceDIte]; rw [heps_unch _ _ hi_S hj_S (.inl (by omega)) (.inl (by omega))]
            exact (hE₁.heps_out (lo + j.val) (lo + i.val) hj_S hi_S (by omega) (by omega)).2
          · by_cases hj2 : j.val < E₁.stateCount + E₂.stateCount
            · simp only [hj1, hj2,
              ↓reduceDIte]; rw [heps_unch _ _ hi_S hj_S (.inl (by omega)) (.inl (by omega))]
              have h1 : lo + i.val = lo + E₁.stateCount + (i.val - E₁.stateCount) := by omega
              have h2 : lo + j.val = lo + E₁.stateCount + (j.val - E₁.stateCount) := by omega
              rw [h1, h2]
              exact hE₂.heps ⟨i.val - E₁.stateCount, by omega⟩ ⟨j.val - E₁.stateCount, by omega⟩
            · by_cases hj3 : j.val = E₁.stateCount + E₂.stateCount
              · rw [heps_unch _ _ hi_S hj_S (.inl (by omega)) (.inl (by omega))]
                simp only [hj1, hj2, ↓reduceDIte]; simp only [hj3]
                have := hzero.heps (lo + i.val) (lo +
                  j.val) hi_S hj_S (.inr (by omega)); simpa [hj3] using this
              · simp only [hj1, hj2, ↓reduceDIte]; simp only [hj3]
                have heqj : lo + j.val = hi + 1 := by
                  have := j.isLt; simp only [finEpsUnion_stateCount] at this; omega
                have hne1 : baseEps L + (lo + i.val) * stride L + (hi + 1) ≠
                  baseAcc L + (hi + 1) := by omega
                have hne2 : baseEps L + (lo + i.val) * stride L + (hi + 1) ≠ baseStart L + hi := by
                  omega
                rw [heqj]; rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
                rw [(hdone₂ (lo + i.val) (by omega) (by omega)).2, hacc_y₁ _ (by omega) (by omega)]
                have h1 : lo + i.val = lo + E₁.stateCount + (i.val - E₁.stateCount) := by omega
                rw [h1]; exact hE₂.hacc ⟨i.val - E₁.stateCount, by omega⟩
        · by_cases hi3 : i.val = E₁.stateCount + E₂.stateCount
          · have heqi : lo + i.val = hi := by omega
            rw [heqi]
            simp only [hi1, hi2, ↓reduceDIte]; simp only [hi3]
            by_cases hj1 : j.val < E₁.stateCount
            · simp only [hj1, ↓reduceDIte]
              have hne1 : baseEps L + hi * stride L + (lo + j.val) ≠ baseAcc L + (hi + 1) := by
                omega
              have hne2 : baseEps L + hi * stride L + (lo + j.val) ≠ baseStart L + hi := by omega
              rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
              rw [hframe₂ (baseEps L + hi * stride L + (lo + j.val)) fun u _ _ => ⟨by omega,
                baseEps_idx_ne hj_S (by omega) (.inr (by omega))⟩]
              rw [(hdone₁ (lo + j.val) (by omega) (by omega)).2]
              exact hE₁.hstart ⟨j.val, hj1⟩
            · by_cases hj2 : j.val < E₁.stateCount + E₂.stateCount
              · simp only [hj1, hj2, ↓reduceDIte]
                have hne1 : baseEps L + hi * stride L + (lo + j.val) ≠ baseAcc L + (hi + 1) := by
                  omega
                have hne2 : baseEps L + hi * stride L + (lo + j.val) ≠ baseStart L + hi := by omega
                rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
                rw [hframe₂ (baseEps L + hi * stride L + (lo + j.val)) fun u _ _ => ⟨by omega,
                  baseEps_idx_ne hj_S (by omega) (.inr (by omega))⟩]
                rw [(hdone₁ (lo + j.val) (by omega) (by omega)).2]
                have h2 : lo + j.val = lo + E₁.stateCount + (j.val - E₁.stateCount) := by omega
                rw [h2]; exact hE₂.hstart ⟨j.val - E₁.stateCount, by omega⟩
              · by_cases hj3 : j.val = E₁.stateCount + E₂.stateCount
                · rw [heps_unch hi (lo +
                  j.val) (by omega) hj_S (.inr (.inr (by omega))) (.inl (by omega))]
                  simp only [hj1, hj2, ↓reduceDIte]; simp only [hj3]
                  have := hzero.heps hi (lo +
                    j.val) (by omega) hj_S (.inl le_rfl); simpa [hj3] using this
                · rw [heps_unch hi (lo +
                  j.val) (by omega) hj_S (.inr (.inr (by omega))) (.inr (.inr (by omega)))]
                  simp only [hj1, hj2, ↓reduceDIte]; simp only [hj3]
                  exact hzero.heps hi (lo + j.val) (by omega) hj_S (.inl le_rfl)
          · simp only [hi1, hi2, ↓reduceDIte]; simp only [hi3]
            have heqi : lo + i.val = hi + 1 := by
              have := i.isLt; simp only [finEpsUnion_stateCount] at this; omega
            have hzero_val := hzero.heps (lo + i.val) (lo + j.val) hi_S hj_S (.inl (by omega))
            rw [heps_unch _ _ hi_S hj_S (.inl (by omega)) (.inr (.inr (by omega))), hzero_val]
            rfl
    · -- stepMat unchanged!
      intro i a j
      have hstep_unch : ∀ addr, baseStep L ≤ addr →
          (Function.update (Function.update m₂ (baseStart L + hi) 1)
            (baseAcc L + (hi + 1)) 1) addr = m₀ addr := fun addr hge =>
        hframe_out addr (fun u _ hu2 => ⟨by omega, by omega,
          (by have := heps_lt_step hi u (by omega) (by omega); omega),
          (by have := heps_lt_step u (hi + 1) (by omega) (by omega); omega)⟩) (by omega) (by omega)
      rw [hstep_unch _ (by omega)]
      simp only [finEpsUnion_step, unionEquiv_symm_apply, Fin.val_cast]
      have hi_S : lo + i.val < stride L := by
        have := i.isLt; simp only [finEpsUnion_stateCount] at this; omega
      have hj_S : lo + j.val < stride L := by
        have := j.isLt; simp only [finEpsUnion_stateCount] at this; omega
      by_cases hi1 : i.val < E₁.stateCount
      · simp only [hi1, ↓reduceDIte]
        by_cases hj1 : j.val < E₁.stateCount
        · simp only [hj1, ↓reduceDIte]; exact hE₁.hstep ⟨i.val, hi1⟩ a ⟨j.val, hj1⟩
        · by_cases hj2 : j.val < E₁.stateCount + E₂.stateCount
          · simp only [hj1, hj2, ↓reduceDIte]
            exact (hE₁.hstep_out (lo + i.val) a.val (lo + j.val) hi_S a.isLt hj_S
              (by omega) (by omega)).1
          · by_cases hj3 : j.val = E₁.stateCount + E₂.stateCount
            · rw [hzero.hstep _ _ _ hi_S a.isLt hj_S (.inr (by omega))]
              simp only [hj1, hj2, ↓reduceDIte]; simp only [hj3]; rfl
            · rw [hzero.hstep _ _ _ hi_S a.isLt hj_S (.inr (by omega))]
              simp only [hj1, hj2, ↓reduceDIte]; simp only [hj3]; rfl
      · by_cases hi2 : i.val < E₁.stateCount + E₂.stateCount
        · simp only [hi1, hi2, ↓reduceDIte]
          by_cases hj1 : j.val < E₁.stateCount
          · simp only [hj1, ↓reduceDIte]
            exact (hE₁.hstep_out (lo + j.val) a.val (lo + i.val) hj_S a.isLt hi_S
              (by omega) (by omega)).2
          · by_cases hj2 : j.val < E₁.stateCount + E₂.stateCount
            · simp only [hj1, hj2, ↓reduceDIte]
              have h1 : lo + i.val = lo + E₁.stateCount + (i.val - E₁.stateCount) := by omega
              have h2 : lo + j.val = lo + E₁.stateCount + (j.val - E₁.stateCount) := by omega
              rw [h1, h2]
              exact hE₂.hstep ⟨i.val - E₁.stateCount, by omega⟩ a ⟨j.val - E₁.stateCount, by omega⟩
            · by_cases hj3 : j.val = E₁.stateCount + E₂.stateCount
              · rw [hzero.hstep _ _ _ hi_S a.isLt hj_S (.inr (by omega))]
                simp only [hj1, hj2, ↓reduceDIte]; simp only [hj3]; rfl
              · rw [hzero.hstep _ _ _ hi_S a.isLt hj_S (.inr (by omega))]
                simp only [hj1, hj2, ↓reduceDIte]; simp only [hj3]; rfl
        · by_cases hi3 : i.val = E₁.stateCount + E₂.stateCount
          · rw [hzero.hstep _ _ _ hi_S a.isLt hj_S (.inl (by omega))]
            simp only [hi1, hi2, ↓reduceDIte]; simp only [hi3]; rfl
          · rw [hzero.hstep _ _ _ hi_S a.isLt hj_S (.inl (by omega))]
            simp only [hi1, hi2, ↓reduceDIte]; simp only [hi3]; rfl
    · -- heps_out
      intro u v hu hv hin hout
      simp only [finEpsUnion_stateCount] at hin hout
      have hne_uv : ∀ a b, a < stride L → b < stride L →
          ((lo ≤ a ∧ a < hi + 2) ∧ ¬ (lo ≤ b ∧ b < hi + 2) ∨
            (lo ≤ b ∧ b < hi + 2) ∧ ¬ (lo ≤ a ∧ a < hi + 2)) →
          (Function.update (Function.update m₂ (baseStart L + hi) 1) (baseAcc L + (hi + 1)) 1)
            (baseEps L + a * stride L + b) = 0 := by
        intro a b ha hb hside
        rw [hframe_out (baseEps L + a * stride L + b) (fun w hw1 hw2 => ⟨by omega, by omega,
          baseEps_idx_ne hb (by omega) (by omega),
          baseEps_idx_ne hb (by omega) (by omega)⟩)
          (by omega) (by omega)]
        rcases hside with ⟨⟨ha1, ha2⟩, hbout⟩ | ⟨⟨hb1, hb2⟩, haout⟩
        · by_cases ha_hi : hi ≤ a
          · exact hzero.heps a b ha hb (.inl ha_hi)
          · by_cases ha1' : a < lo + E₁.stateCount
            · exact (hE₁.heps_out a b ha hb (by omega) (by omega)).1
            · exact (hE₂.heps_out a b ha hb (by omega) (by omega)).1
        · by_cases hb_hi : hi ≤ b
          · exact hzero.heps a b ha hb (.inr hb_hi)
          · by_cases hb1' : b < lo + E₁.stateCount
            · exact (hE₁.heps_out b a hb ha (by omega) (by omega)).2
            · exact (hE₂.heps_out b a hb ha (by omega) (by omega)).2
      exact ⟨hne_uv u v hu hv (.inl ⟨by omega, by omega⟩),
        hne_uv v u hv hu (.inr ⟨by omega, by omega⟩)⟩
    · -- hstep_out
      intro u a v hu ha hv hin hout
      simp only [finEpsUnion_stateCount] at hin hout
      have hstep_unch : ∀ addr, baseStep L ≤ addr →
          (Function.update (Function.update m₂ (baseStart L + hi) 1)
            (baseAcc L + (hi + 1)) 1) addr = m₀ addr := fun addr hge =>
        hframe_out addr (fun w _ hw2 => ⟨by omega, by omega,
          (by have := heps_lt_step hi w (by omega) (by omega); omega),
          (by have := heps_lt_step w (hi + 1) (by omega) (by omega); omega)⟩) (by omega) (by omega)
      rw [hstep_unch _ (by omega), hstep_unch _ (by omega)]
      by_cases hu_hi : hi ≤ u
      · exact ⟨hzero.hstep u a v hu ha hv (.inl hu_hi), hzero.hstep v a u hv ha hu (.inr hu_hi)⟩
      · by_cases hu1 : u < lo + E₁.stateCount
        · exact hE₁.hstep_out u a v hu ha hv (by omega) (by omega)
        · exact hE₂.hstep_out u a v hu ha hv (by omega) (by omega)
  · -- EpsZeroFrom (hi + 2)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu1 hu2
      rw [hframe_out _ (fun w _ hw2 => ⟨by omega, by omega, by omega, by omega⟩)
        (by omega) (by omega)]
      exact hzero.hstart u (by omega) hu2
    · intro u hu1 hu2
      rw [hframe_out _ (fun w _ hw2 => ⟨by omega, by omega, by omega, by omega⟩)
        (by omega) (by omega)]
      exact hzero.hacc u (by omega) hu2
    · intro u v hu hv huv
      rw [hframe_out (baseEps L + u * stride L + v) (fun w _ hw2 => ⟨by omega, by omega,
        baseEps_idx_ne hv (by omega) (by omega),
        baseEps_idx_ne hv (by omega) (by omega)⟩)
        (by omega) (by omega)]
      exact hzero.heps u v hu hv (by omega)
    · intro u a v hu ha hv huv
      rw [hframe_out _ (fun w _ hw2 => ⟨by omega, by omega,
        (by have := heps_lt_step hi w (by omega) (by omega); omega),
        (by have := heps_lt_step w (hi + 1) (by omega) (by omega); omega)⟩) (by omega) (by omega)]
      exact hzero.hstep u a v hu ha hv (by omega)
  · -- Outside [baseStart, baseStep)
    intro a ha
    apply hframe_out
    · intro w _ hw2
      rcases ha with hlt | hge
      · exact ⟨by omega, by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega,
          by have := heps_lt_step hi w (by omega) (by omega); omega,
          by have := heps_lt_step w (hi + 1) (by omega) (by omega); omega⟩
    · rcases ha with hlt | hge <;> omega
    · rcases ha with hlt | hge <;> omega
  · -- start/acc below lo
    intro u hu
    exact ⟨hframe_out _ (fun w hw1 _ => ⟨by omega, by omega, by omega, by omega⟩)
        (by omega) (by omega),
      hframe_out _ (fun w hw1 _ => ⟨by omega, by omega, by omega, by omega⟩)
        (by omega) (by omega)⟩
  · -- eps below lo
    intro u v hu hv
    exact hframe_out (baseEps L + u * stride L + v) (fun w hw1 hw2 => ⟨by omega, by omega,
      baseEps_idx_ne (by omega) (by omega) (.inl (by omega)),
      baseEps_idx_ne (by omega) (by omega) (.inr (by omega))⟩) (by omega) (by omega)


/-- Specification of `thompsonUnionCode`: transforms adjacent ε-NFAs `E₁`, `E₂` on
`[lo, lo + n₁)` and `[lo + n₁, lo + n₁ + n₂)` into `finEpsUnion E₁ E₂` on
`[lo, lo + n₁ + n₂ + 2)` within `24 * (n₁ + n₂) + 14` instructions. -/
theorem exec_thompsonUnion {d L w lo : ℕ} {E₁ E₂ : FinEpsNFA (Fin d)} {x : Data 26}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L)) (hregs : RegsOk d L x)
    (hlo : x.regs rLo = lo) (hhi : x.regs rHi = lo + E₁.stateCount + E₂.stateCount)
    (hbound : lo + E₁.stateCount + E₂.stateCount + 2 ≤ stride L)
    (hE₁ : HoldsEpsInterval d L lo x.mem E₁)
    (hE₂ : HoldsEpsInterval d L (lo + E₁.stateCount) x.mem E₂)
    (hzero : EpsZeroFrom d L (lo + E₁.stateCount + E₂.stateCount) x.mem) :
    ∃ y, ExecWithin w thompsonUnionCode x y (24 * (E₁.stateCount + E₂.stateCount) + 14) ∧
      PreservesPersistent x y ∧
      HoldsEpsInterval d L lo y.mem (finEpsUnion E₁ E₂) ∧
      EpsZeroFrom d L (lo + E₁.stateCount + E₂.stateCount + 2) y.mem ∧
      (∀ a, a < baseStart L ∨ baseStep L ≤ a → y.mem a = x.mem a) ∧
      (∀ u, u < lo → y.mem (baseStart L + u) = x.mem (baseStart L + u) ∧
        y.mem (baseAcc L + u) = x.mem (baseAcc L + u)) ∧
      (∀ u v, u < lo → v < lo →
        y.mem (baseEps L + u * stride L + v) = x.mem (baseEps L + u * stride L + v)) := by
  let hi := lo + E₁.stateCount + E₂.stateCount
  obtain ⟨hba, hbe, hbs, heps_lt_step⟩ := thompson_layout L
  have h1fit : Fits w 1 := fits_of_le_200 hfit (by decide)
  have hhi1fit : Fits w (hi + 1) := fits_of_le_maxVal hfit (by
    have := addr_start_le (d := d) hL (u := hi + 1) (by omega); omega)
  have hst_hi : Fits w (baseStart L + hi) := fits_of_le_maxVal hfit (addr_start_le hL (by omega))
  have hacc_t : Fits w (baseAcc L + (hi + 1)) := fits_of_le_maxVal hfit (addr_acc_le hL (by omega))
  have hst_val : ∀ u, lo ≤ u → u < hi → x.mem (baseStart L + u) ≤ 1 := by
    intro u hu1 hu2
    by_cases h1 : u < lo + E₁.stateCount
    · have h := hE₁.hstart ⟨u - lo, by omega⟩
      have heq : lo + (u - lo) = u := by omega
      rw [heq] at h; rw [h]; exact Bool.toNat_le _
    · have h := hE₂.hstart ⟨u - (lo + E₁.stateCount), by omega⟩
      have heq : lo + E₁.stateCount + (u - (lo + E₁.stateCount)) = u := by omega
      rw [heq] at h; rw [h]; exact Bool.toNat_le _
  have hacc_val : ∀ u, lo ≤ u → u < hi → x.mem (baseAcc L + u) ≤ 1 := by
    intro u hu1 hu2
    by_cases h1 : u < lo + E₁.stateCount
    · have h := hE₁.hacc ⟨u - lo, by omega⟩
      have heq : lo + (u - lo) = u := by omega
      rw [heq] at h; rw [h]; exact Bool.toNat_le _
    · have h := hE₂.hacc ⟨u - (lo + E₁.stateCount), by omega⟩
      have heq : lo + E₁.stateCount + (u - (lo + E₁.stateCount)) = u := by omega
      rw [heq] at h; rw [h]; exact Bool.toNat_le _
  unfold thompsonUnionCode
  wram_exec [hhi]
  refine WP.of_spec (exec_wireStart (d := d) (L := L) (lo := lo) (hi := hi) (s := hi) hL hfit
    (hregs.of_preserves (fun r hr => by
      have hne : r ≠ rQ2 := reg_ne_of_val_lt hr (by decide)
      simp [hne]))
    (by wram_simp [hlo]) (by wram_simp [hhi, hi]) (by wram_simp [hi]) (by omega) (by omega)
    (by omega) (by wram_simp; exact hst_val)) ?_
  rintro y₁ ⟨hpres₁, hy₁Lo, hy₁Hi, _, hdone₁, hframe₁⟩
  simp only [Data.set_mem] at hdone₁ hframe₁
  have hpres₁' : PreservesPersistent x y₁ := fun r hr => by
    have hne : r ≠ rQ2 := reg_ne_of_lt hr (by decide)
    rw [hpres₁ r hr]; simp [hne]
  have hry₁ := hregs.of_preserves (fun r hr => hpres₁' r (by omega))
  wram_exec [hy₁Hi, h1fit, hhi1fit]
  refine WP.of_spec (exec_wireAcc (d := d) (L := L) (lo := lo) (hi := hi) (t := hi + 1) hL hfit
    (hry₁.of_preserves (fun r hr => by
      have h1 : r ≠ rT1 := reg_ne_of_val_lt hr (by decide)
      have h2 : r ≠ rQ2 := reg_ne_of_val_lt hr (by decide)
      simp [h1, h2]))
    (by wram_simp [hy₁Lo]) (by wram_simp [hy₁Hi]) (by wram_simp) (by omega) (by omega) (by omega)
    (by
      intro u hu1 hu2
      have heq : y₁.mem (baseAcc L + u) = x.mem (baseAcc L + u) :=
        hframe₁ _ fun v _ _ => ⟨by omega, by omega⟩
      wram_simp [heq]; exact hacc_val u hu1 hu2)) ?_
  rintro y₂ ⟨hpres₂, hy₂Lo, hy₂Hi, hy₂T, hdone₂, hframe₂⟩
  simp only [Data.set_mem] at hdone₂ hframe₂
  have hpres₂' : PreservesPersistent x y₂ := fun r hr => by
    have h1 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
    have h2 : r ≠ rQ2 := reg_ne_of_lt hr (by decide)
    rw [hpres₂ r hr]; simp [h1, h2, hpres₁' r hr]
  have hry₂ := hregs.of_preserves (fun r hr => hpres₂' r (by omega))
  wram_exec [hry₂.hStart, hry₂.hAcc, hy₂Hi, hy₂T, h1fit, hst_hi, hacc_t]
  wram_simp
  have hres := holdsEpsInterval_union_of_mem hbound hE₁ hE₂ hzero hdone₁ hframe₁ hdone₂ hframe₂
  refine ⟨fun r hr => ?_, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, fun u v hu hv => ?_⟩
  · have h1 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
    have h2 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
    rw [← hpres₂' r hr]; simp [h1, h2]
  · have h := hres.2.2.2.2 u v hu hv
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)] at h
    exact h

/-! ### Subroutine 2: `thompsonStarCode` -/

/-- Branch-free Word-RAM subroutine for Thompson Kleene star on `[rLo, rHi)`, allocating fresh
start/accept state `s = rHi`. -/
def thompsonStarCode : Code .standard 26 :=
  ram[
    rQ2 ← rHi;
    ⟪wireStartCode⟫;
    ⟪wireAccCode⟫;
    rT1 ← #1;
    rT2 ← rStart + rHi;
    *rT2 ← rT1;
    rT2 ← rAcc + rHi;
    *rT2 ← rT1
  ]

/-- Specification of `thompsonStarCode`: transforms `E` on `[lo, lo + n)` into `finEpsStar E` on
`[lo, lo + n + 1)` within `24 * n + 12` instructions. -/
theorem exec_thompsonStar {d L w lo : ℕ} {E : FinEpsNFA (Fin d)} {x : Data 26}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L)) (hregs : RegsOk d L x)
    (hlo : x.regs rLo = lo) (hhi : x.regs rHi = lo + E.stateCount)
    (hbound : lo + E.stateCount + 1 ≤ stride L)
    (hE : HoldsEpsInterval d L lo x.mem E)
    (hzero : EpsZeroFrom d L (lo + E.stateCount) x.mem) :
    ∃ y, ExecWithin w thompsonStarCode x y (24 * E.stateCount + 12) ∧
      PreservesPersistent x y ∧
      HoldsEpsInterval d L lo y.mem (finEpsStar E) ∧
      EpsZeroFrom d L (lo + E.stateCount + 1) y.mem ∧
      (∀ a, a < baseStart L ∨ baseStep L ≤ a → y.mem a = x.mem a) ∧
      (∀ u, u < lo → y.mem (baseStart L + u) = x.mem (baseStart L + u) ∧
        y.mem (baseAcc L + u) = x.mem (baseAcc L + u)) ∧
      (∀ u v, u < lo → v < lo →
        y.mem (baseEps L + u * stride L + v) = x.mem (baseEps L + u * stride L + v)) := by
  let hi := lo + E.stateCount
  obtain ⟨hba, hbe, hbs, heps_lt_step⟩ := thompson_layout L
  have h1fit : Fits w 1 := fits_of_le_200 hfit (by decide)
  have hst_hi : Fits w (baseStart L + hi) := fits_of_le_maxVal hfit (addr_start_le hL (by omega))
  have hacc_hi : Fits w (baseAcc L + hi) := fits_of_le_maxVal hfit (addr_acc_le hL (by omega))
  have hst_val : ∀ u, lo ≤ u → u < hi → x.mem (baseStart L + u) ≤ 1 := by
    intro u hu1 hu2
    have h := hE.hstart ⟨u - lo, by omega⟩
    have heq : lo + (u - lo) = u := by omega
    rw [heq] at h; rw [h]; exact Bool.toNat_le _
  have hacc_val : ∀ u, lo ≤ u → u < hi → x.mem (baseAcc L + u) ≤ 1 := by
    intro u hu1 hu2
    have h := hE.hacc ⟨u - lo, by omega⟩
    have heq : lo + (u - lo) = u := by omega
    rw [heq] at h; rw [h]; exact Bool.toNat_le _
  unfold thompsonStarCode
  wram_exec [hhi]
  refine WP.of_spec (exec_wireStart (d := d) (L := L) (lo := lo) (hi := hi) (s := hi) hL hfit
    (hregs.of_preserves (fun r hr => by
      have hne : r ≠ rQ2 := reg_ne_of_val_lt hr (by decide)
      simp [hne]))
    (by wram_simp [hlo]) (by wram_simp [hhi, hi]) (by wram_simp [hi]) (by omega) (by omega)
    (by omega) (by wram_simp; exact hst_val)) ?_
  rintro y₁ ⟨hpres₁, hy₁Lo, hy₁Hi, hy₁S, hdone₁, hframe₁⟩
  simp only [Data.set_mem] at hdone₁ hframe₁
  have hpres₁' : PreservesPersistent x y₁ := fun r hr => by
    have hne : r ≠ rQ2 := reg_ne_of_lt hr (by decide)
    rw [hpres₁ r hr]; simp [hne]
  have hry₁ := hregs.of_preserves (fun r hr => hpres₁' r (by omega))
  apply WP.seq
  refine WP.of_spec (exec_wireAcc (d := d) (L := L) (lo := lo) (hi := hi) (t := hi) hL hfit hry₁
    hy₁Lo hy₁Hi hy₁S (by omega) (by omega) (by omega)
    (fun u hu1 hu2 => by
      have heq : y₁.mem (baseAcc L + u) = x.mem (baseAcc L + u) :=
        hframe₁ _ fun v _ _ => ⟨by omega, by omega⟩
      rw [heq]; exact hacc_val u hu1 hu2)) ?_
  rintro y₂ ⟨hpres₂, hy₂Lo, hy₂Hi, hy₂T, hdone₂, hframe₂⟩
  have hpres₂' : PreservesPersistent x y₂ := fun r hr => (hpres₂ r hr).trans (hpres₁' r hr)
  have hry₂ := hregs.of_preserves (fun r hr => hpres₂' r (by omega))
  wram_exec [hry₂.hStart, hry₂.hAcc, hy₂Hi, h1fit, hst_hi, hacc_hi]
  wram_simp
  have hacc_y₁ : ∀ u, lo ≤ u → u < hi → y₁.mem (baseAcc L + u) = x.mem (baseAcc L + u) :=
    fun u _ _ => hframe₁ _ fun v _ _ => ⟨by omega, by omega⟩
  have hframe_out : ∀ a, (∀ u, lo ≤ u → u < hi →
      a ≠ baseStart L + u ∧ a ≠ baseAcc L + u ∧
      a ≠ baseEps L + hi * stride L + u ∧ a ≠ baseEps L + u * stride L + hi) →
      a ≠ baseStart L + hi → a ≠ baseAcc L + hi →
      (Function.update (Function.update y₂.mem (baseStart L + hi) 1) (baseAcc L + hi) 1) a =
        x.mem a := by
    intro a ha hne1 hne2
    rw [Function.update_of_ne hne2, Function.update_of_ne hne1,
      hframe₂ a fun u hu1 hu2 => ⟨(ha u hu1 hu2).2.1, (ha u hu1 hu2).2.2.2⟩,
      hframe₁ a fun u hu1 hu2 => ⟨(ha u hu1 hu2).1, (ha u hu1 hu2).2.2.1⟩]
  have hne_end : baseStart L + hi ≠ baseAcc L + hi := by omega
  have hstep_unch : ∀ addr, baseStep L ≤ addr →
      (Function.update (Function.update y₂.mem (baseStart L + hi) 1)
        (baseAcc L + hi) 1) addr = x.mem addr := fun addr hge =>
    hframe_out addr (fun w _ hw2 => ⟨by omega, by omega,
      (by have := heps_lt_step hi w (by omega) (by omega); omega),
      (by have := heps_lt_step w hi (by omega) (by omega); omega)⟩) (by omega) (by omega)
  refine ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
    have h2 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
    rw [← hpres₂' r hr]; simp [h1, h2]
  · refine ⟨by simp only [finEpsStar_stateCount]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      simp only [finEpsStar_start, unitSumEquiv_symm_apply, Fin.val_cast]
      by_cases h1 : i.val < E.stateCount
      · simp only [h1, ↓reduceDIte]
        have hne1 : baseStart L + (lo + i.val) ≠ baseAcc L + hi := by omega
        have hne2 : baseStart L + (lo + i.val) ≠ baseStart L + hi := by omega
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
        rw [hframe₂ _ fun u _ _ => ⟨by omega, by omega⟩]
        exact (hdone₁ (lo + i.val) (by omega) (by omega)).1
      · simp only [h1, ↓reduceDIte]
        have heq : lo + i.val = hi := by
          have := i.isLt; simp only [finEpsStar_stateCount] at this; omega
        rw [heq, Function.update_of_ne hne_end, Function.update_self]; rfl
    · intro i
      simp only [finEpsStar_accept, unitSumEquiv_symm_apply, Fin.val_cast]
      by_cases h1 : i.val < E.stateCount
      · simp only [h1, ↓reduceDIte]
        have hne1 : baseAcc L + (lo + i.val) ≠ baseAcc L + hi := by omega
        have hne2 : baseAcc L + (lo + i.val) ≠ baseStart L + hi := by omega
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
        exact (hdone₂ (lo + i.val) (by omega) (by omega)).1
      · simp only [h1, ↓reduceDIte]
        have heq : lo + i.val = hi := by
          have := i.isLt; simp only [finEpsStar_stateCount] at this; omega
        simp [Function.update, heq]
    · intro i j
      simp only [finEpsStar_eps, unitSumEquiv_symm_apply, Fin.val_cast]
      have hi_S : lo + i.val < stride L := by
        have := i.isLt; simp only [finEpsStar_stateCount] at this; omega
      have hj_S : lo + j.val < stride L := by
        have := j.isLt; simp only [finEpsStar_stateCount] at this; omega
      by_cases hi1 : i.val < E.stateCount <;> by_cases hj1 : j.val < E.stateCount
      · simp only [hi1, hj1, ↓reduceDIte]
        rw [hframe_out (baseEps L + (lo + i.val) * stride L + (lo +
          j.val)) (fun u _ _ => ⟨by omega, by omega,
          baseEps_idx_ne hj_S (by omega) (.inl (by omega)),
          baseEps_idx_ne hj_S (by omega) (.inr (by omega))⟩)
          (by omega) (by omega)]
        exact hE.heps ⟨i.val, hi1⟩ ⟨j.val, hj1⟩
      · simp only [hi1, hj1, ↓reduceDIte]
        have heqj : lo + j.val = hi := by
          have := j.isLt; simp only [finEpsStar_stateCount] at this; omega
        have hne1 : baseEps L + (lo + i.val) * stride L + hi ≠ baseAcc L + hi := by omega
        have hne2 : baseEps L + (lo + i.val) * stride L + hi ≠ baseStart L + hi := by omega
        rw [heqj]; rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
        rw [(hdone₂ (lo + i.val) (by omega) (by omega)).2, hacc_y₁ _ (by omega) (by omega)]
        exact hE.hacc ⟨i.val, hi1⟩
      · simp only [hi1, hj1, ↓reduceDIte]
        have heqi : lo + i.val = hi := by
          have := i.isLt; simp only [finEpsStar_stateCount] at this; omega
        have hne1 : baseEps L + hi * stride L + (lo + j.val) ≠ baseAcc L + hi := by omega
        have hne2 : baseEps L + hi * stride L + (lo + j.val) ≠ baseStart L + hi := by omega
        rw [heqi]; rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
        rw [hframe₂ (baseEps L + hi * stride L + (lo + j.val)) fun u _ _ => ⟨by omega,
          baseEps_idx_ne hj_S (by omega) (.inr (by omega))⟩]
        rw [(hdone₁ (lo + j.val) (by omega) (by omega)).2]
        exact hE.hstart ⟨j.val, hj1⟩
      · simp only [hi1, hj1, ↓reduceDIte]
        have heqi : lo + i.val = hi := by
          have := i.isLt; simp only [finEpsStar_stateCount] at this; omega
        have heqj : lo + j.val = hi := by
          have := j.isLt; simp only [finEpsStar_stateCount] at this; omega
        rw [heqi, heqj, hframe_out (baseEps L + hi * stride L +
          hi) (fun u _ hu2 => ⟨by omega, by omega,
          baseEps_idx_ne (by omega) (by omega) (.inr (by omega)),
          baseEps_idx_ne (by omega) (by omega) (.inl (by omega))⟩) (by omega) (by omega)]
        exact hzero.heps hi hi (by omega) (by omega) (.inl le_rfl)
    · intro i a j
      have hstep_unch : ∀ addr, baseStep L ≤ addr →
          (Function.update (Function.update y₂.mem (baseStart L + hi) 1)
            (baseAcc L + hi) 1) addr = x.mem addr := fun addr hge =>
        hframe_out addr (fun w _ hw2 => ⟨by omega, by omega,
          (by have := heps_lt_step hi w (by omega) (by omega); omega),
          (by have := heps_lt_step w hi (by omega) (by omega); omega)⟩) (by omega) (by omega)
      rw [hstep_unch _ (by omega)]
      simp only [finEpsStar_step, unitSumEquiv_symm_apply, Fin.val_cast]
      have hi_S : lo + i.val < stride L := by
        have := i.isLt; simp only [finEpsStar_stateCount] at this; omega
      have hj_S : lo + j.val < stride L := by
        have := j.isLt; simp only [finEpsStar_stateCount] at this; omega
      by_cases hi1 : i.val < E.stateCount <;> by_cases hj1 : j.val < E.stateCount
      · simp only [hi1, hj1, ↓reduceDIte]; exact hE.hstep ⟨i.val, hi1⟩ a ⟨j.val, hj1⟩
      · simp only [hi1, hj1,
        ↓reduceDIte]; exact hzero.hstep _ _ _ hi_S a.isLt hj_S (.inr (by omega))
      · simp only [hi1, hj1,
        ↓reduceDIte]; exact hzero.hstep _ _ _ hi_S a.isLt hj_S (.inl (by omega))
      · simp only [hi1, hj1,
        ↓reduceDIte]; exact hzero.hstep _ _ _ hi_S a.isLt hj_S (.inl (by omega))
    · intro u v hu hv hin hout
      simp only [finEpsStar_stateCount] at hin hout
      have hside : ∀ a b, a < stride L → b < stride L →
          ((lo ≤ a ∧ a < hi + 1) ∧ ¬ (lo ≤ b ∧ b < hi + 1) ∨
            (lo ≤ b ∧ b < hi + 1) ∧ ¬ (lo ≤ a ∧ a < hi + 1)) →
          (Function.update (Function.update y₂.mem (baseStart L + hi) 1) (baseAcc L + hi) 1)
            (baseEps L + a * stride L + b) = 0 := by
        intro a b ha hb hs
        rw [hframe_out (baseEps L + a * stride L + b) (fun w hw1 hw2 => ⟨by omega, by omega,
          baseEps_idx_ne hb (by omega) (by omega),
          baseEps_idx_ne hb (by omega) (by omega)⟩)
          (by omega) (by omega)]
        rcases hs with ⟨⟨ha1, ha2⟩, hbout⟩ | ⟨⟨hb1, hb2⟩, haout⟩
        · by_cases ha_hi : hi ≤ a
          · exact hzero.heps a b ha hb (.inl ha_hi)
          · exact (hE.heps_out a b ha hb (by omega) (by omega)).1
        · by_cases hb_hi : hi ≤ b
          · exact hzero.heps a b ha hb (.inr hb_hi)
          · exact (hE.heps_out b a hb ha (by omega) (by omega)).2
      exact ⟨hside u v hu hv (.inl ⟨by omega, by omega⟩),
        hside v u hv hu (.inr ⟨by omega, by omega⟩)⟩
    · intro u a v hu ha hv hin hout
      simp only [finEpsStar_stateCount] at hin hout
      have hstep_unch : ∀ addr, baseStep L ≤ addr →
          (Function.update (Function.update y₂.mem (baseStart L + hi) 1)
            (baseAcc L + hi) 1) addr = x.mem addr := fun addr hge =>
        hframe_out addr (fun w _ hw2 => ⟨by omega, by omega,
          (by have := heps_lt_step hi w (by omega) (by omega); omega),
          (by have := heps_lt_step w hi (by omega) (by omega); omega)⟩) (by omega) (by omega)
      rw [hstep_unch _ (by omega), hstep_unch _ (by omega)]
      by_cases hu_hi : hi ≤ u
      · exact ⟨hzero.hstep u a v hu ha hv (.inl hu_hi), hzero.hstep v a u hv ha hu (.inr hu_hi)⟩
      · exact hE.hstep_out u a v hu ha hv (by omega) (by omega)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu1 hu2
      rw [hframe_out _ (fun w _ hw2 => ⟨by omega, by omega, by omega, by omega⟩)
        (by omega) (by omega)]
      exact hzero.hstart u (by omega) hu2
    · intro u hu1 hu2
      rw [hframe_out _ (fun w _ hw2 => ⟨by omega, by omega, by omega, by omega⟩)
        (by omega) (by omega)]
      exact hzero.hacc u (by omega) hu2
    · intro u v hu hv huv
      rw [hframe_out (baseEps L + u * stride L + v) (fun w _ hw2 => ⟨by omega, by omega,
        baseEps_idx_ne hv (by omega) (by omega),
        baseEps_idx_ne hv (by omega) (by omega)⟩)
        (by omega) (by omega)]
      exact hzero.heps u v hu hv (by omega)
    · intro u a v hu ha hv huv
      rw [hstep_unch _ (by omega)]
      exact hzero.hstep u a v hu ha hv (by omega)
  · intro a ha
    rcases ha with hlt | hge
    · exact hframe_out a (fun w _ hw2 => ⟨by omega, by omega, by omega, by omega⟩)
        (by omega) (by omega)
    · exact hstep_unch a hge
  · intro u hu
    exact ⟨hframe_out _ (fun w hw1 _ => ⟨by omega, by omega, by omega, by omega⟩)
        (by omega) (by omega),
      hframe_out _ (fun w hw1 _ => ⟨by omega, by omega, by omega, by omega⟩)
        (by omega) (by omega)⟩
  · intro u v hu hv
    rw [hframe₂ (baseEps L + u * stride L + v) (fun w hw1 hw2 => ⟨by omega,
        baseEps_idx_ne (by omega) (by omega) (.inr (by omega))⟩),
      hframe₁ (baseEps L + u * stride L + v) (fun w hw1 hw2 => ⟨by omega,
        baseEps_idx_ne (by omega) (by omega) (.inl (by omega))⟩)]

/-! ### Subroutine 3: `thompsonConcatCode` -/

/-- Branch-free Word-RAM subroutine for Thompson concatenation of `[rLo, rMid)` and `[rMid, rHi)`:
writes `eps[u, v] ← acc[u] &&& start[v]` for `u ∈ [rLo, rMid), v ∈ [rMid, rHi)`, clears `acc`
on `[rLo, rMid)`, and clears `start` on `[rMid, rHi)`. -/
def thompsonConcatCode : Code .standard 26 :=
  ram[
    rU ← rLo;
    while rU < rMid do [
      rT1 ← rAcc + rU;
      rQ2 ← *rT1;
      rV ← rMid;
      while rV < rHi do [
        rT2 ← rStart + rV;
        rT2 ← *rT2;
        rT2 ← rQ2 &&& rT2;
        rT3 ← rU * rS;
        rT3 ← rT3 + rV;
        rT3 ← rEps + rT3;
        *rT3 ← rT2;
        rT2 ← #1;
        rV ← rV + rT2
      ];
      rT2 ← #0;
      *rT1 ← rT2;
      rT2 ← #1;
      rU ← rU + rT2
    ];
    rV ← rMid;
    while rV < rHi do [
      rT1 ← rStart + rV;
      rT2 ← #0;
      *rT1 ← rT2;
      rT2 ← #1;
      rV ← rV + rT2
    ]
  ]

private theorem holdsEpsInterval_concat_of_mem {d L lo : ℕ} {E₁ E₂ : FinEpsNFA (Fin d)}
    {m₀ m₁ m₂ : ℕ → ℕ}
    (hbound : lo + E₁.stateCount + E₂.stateCount ≤ stride L)
    (hE₁ : HoldsEpsInterval d L lo m₀ E₁)
    (hE₂ : HoldsEpsInterval d L (lo + E₁.stateCount) m₀ E₂)
    (hzero : EpsZeroFrom d L (lo + E₁.stateCount + E₂.stateCount) m₀)
    (hdone₁ : ∀ u, lo ≤ u → u < lo + E₁.stateCount → m₁ (baseAcc L + u) = 0 ∧
      ∀ v, lo + E₁.stateCount ≤ v → v < lo + E₁.stateCount + E₂.stateCount →
        m₁ (baseEps L + u * stride L + v) = (m₀ (baseAcc L + u) &&& m₀ (baseStart L + v)))
    (hframe₁ : ∀ a, (∀ u, lo ≤ u → u < lo + E₁.stateCount →
      a ≠ baseAcc L + u ∧ ∀ v, lo + E₁.stateCount ≤ v → v < lo + E₁.stateCount + E₂.stateCount →
        a ≠ baseEps L + u * stride L + v) → m₁ a = m₀ a)
    (hclr : ∀ v, lo + E₁.stateCount ≤ v → v < lo + E₁.stateCount + E₂.stateCount →
      m₂ (baseStart L + v) = 0)
    (hfr : ∀ a, (∀ v, lo + E₁.stateCount ≤ v → v < lo + E₁.stateCount + E₂.stateCount →
      a ≠ baseStart L + v) → m₂ a = m₁ a) :
    HoldsEpsInterval d L lo m₂ (finEpsConcat E₁ E₂) ∧
    EpsZeroFrom d L (lo + E₁.stateCount + E₂.stateCount) m₂ ∧
    (∀ a, a < baseStart L ∨ baseStep L ≤ a → m₂ a = m₀ a) ∧
    (∀ u, u < lo → m₂ (baseStart L + u) = m₀ (baseStart L + u) ∧
      m₂ (baseAcc L + u) = m₀ (baseAcc L + u)) ∧
    (∀ u v, u < lo → v < lo →
      m₂ (baseEps L + u * stride L + v) = m₀ (baseEps L + u * stride L + v)) := by
  let mid := lo + E₁.stateCount
  let hi := mid + E₂.stateCount
  obtain ⟨hba, hbe, hbs, heps_lt_step⟩ := thompson_layout L
  have hframe_all : ∀ a, (∀ u, lo ≤ u → u < mid →
      a ≠ baseAcc L + u ∧ ∀ v, mid ≤ v → v < hi → a ≠ baseEps L + u * stride L + v) →
      (∀ v, mid ≤ v → v < hi → a ≠ baseStart L + v) → m₂ a = m₀ a := by
    intro a ha1 ha2
    rw [hfr a ha2, hframe₁ a ha1]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp only [finEpsConcat_stateCount]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      simp only [finEpsConcat_start, finSumEquiv_symm_apply, Fin.val_cast]
      by_cases h1 : i.val < E₁.stateCount
      · simp only [h1, ↓reduceDIte]; rw [hframe_all _ (fun _ _ _ => ⟨by omega,
        fun _ _ _ => by omega⟩)
          (fun _ _ _ => by omega)]
        exact hE₁.hstart ⟨i.val, h1⟩
      · simp only [h1, ↓reduceDIte]
        exact hclr (lo + i.val) (by omega)
          (by have := i.isLt; simp only [finEpsConcat_stateCount] at this; omega)
    · intro i
      have hi_S : lo + i.val < stride L := by
        have := i.isLt; simp only [finEpsConcat_stateCount] at this; omega
      simp only [finEpsConcat_accept, finSumEquiv_symm_apply, Fin.val_cast]
      by_cases h1 : i.val < E₁.stateCount
      · simp only [h1, ↓reduceDIte]; rw [hfr _ fun _ _ _ => by omega]
        exact (hdone₁ (lo + i.val) (by omega) (by omega)).1
      · simp only [h1, ↓reduceDIte]; rw [hframe_all _ (fun _ _ hu2 => ⟨by omega,
        fun _ _ _ => by omega⟩)
          (fun _ _ _ => by omega)]
        have heq : lo + i.val = mid + (i.val - E₁.stateCount) := by omega
        rw [heq]; exact hE₂.hacc ⟨i.val - E₁.stateCount, by
          have := i.isLt; simp only [finEpsConcat_stateCount] at this; omega⟩
    · intro i j
      simp only [finEpsConcat_eps, finSumEquiv_symm_apply, Fin.val_cast]
      have hi_S : lo + i.val < stride L := by
        have := i.isLt; simp only [finEpsConcat_stateCount] at this; omega
      have hj_S : lo + j.val < stride L := by
        have := j.isLt; simp only [finEpsConcat_stateCount] at this; omega
      by_cases hi1 : i.val < E₁.stateCount <;> by_cases hj1 : j.val < E₁.stateCount
      · simp only [hi1, hj1, ↓reduceDIte]; rw [hframe_all (baseEps L + (lo + i.val) * stride L +
        (lo + j.val)) (fun u _ _ => ⟨by omega, fun v hv1 _ =>
          baseEps_idx_ne hj_S (by omega) (.inr (by omega))⟩)
          (fun _ _ _ => by omega)]
        exact hE₁.heps ⟨i.val, hi1⟩ ⟨j.val, hj1⟩
      · simp only [hi1, hj1, ↓reduceDIte]
        have hj_hi : lo + j.val < hi := by
          have := j.isLt; simp only [finEpsConcat_stateCount] at this; omega
        rw [hfr _ fun _ _ _ => by omega,
          (hdone₁ (lo + i.val) (by omega) (by omega)).2 (lo + j.val) (by omega) hj_hi]
        have h1 := hE₁.hacc ⟨i.val, hi1⟩
        have h2 := hE₂.hstart ⟨j.val - E₁.stateCount, by
          have := j.isLt; simp only [finEpsConcat_stateCount] at this; omega⟩
        have heqj : lo + j.val = mid + (j.val - E₁.stateCount) := by omega
        rw [h1, heqj, h2, land_bool_toNat]
      · simp only [hi1, hj1, ↓reduceDIte]; rw [hframe_all (baseEps L + (lo + i.val) * stride L +
        (lo + j.val)) (fun u _ hu2 => ⟨by omega, fun v _ _ =>
          baseEps_idx_ne hj_S (by omega) (.inl (by omega))⟩)
          (fun _ _ _ => by omega)]
        exact (hE₁.heps_out (lo + j.val) (lo + i.val) hj_S hi_S (by omega) (by omega)).2
      · simp only [hi1, hj1, ↓reduceDIte]; rw [hframe_all (baseEps L + (lo + i.val) * stride L +
        (lo + j.val)) (fun u _ hu2 => ⟨by omega, fun v _ _ =>
          baseEps_idx_ne hj_S (by omega) (.inl (by omega))⟩)
          (fun _ _ _ => by omega)]
        have h1 : lo + i.val = mid + (i.val - E₁.stateCount) := by omega
        have h2 : lo + j.val = mid + (j.val - E₁.stateCount) := by omega
        rw [h1, h2]
        exact hE₂.heps ⟨i.val - E₁.stateCount, by
          have := i.isLt; simp only [finEpsConcat_stateCount] at this; omega⟩
          ⟨j.val - E₁.stateCount, by
            have := j.isLt; simp only [finEpsConcat_stateCount] at this; omega⟩
    · intro i a j
      have hstep_unch : ∀ addr, baseStep L ≤ addr → m₂ addr = m₀ addr := fun addr hge =>
        hframe_all addr (fun u _ hu2 => ⟨by omega, fun v _ hv2 => by
          have := heps_lt_step u v (by omega) (by omega); omega⟩) (fun _ _ _ => by omega)
      rw [hstep_unch _ (by omega)]
      simp only [finEpsConcat_step, finSumEquiv_symm_apply, Fin.val_cast]
      have hi_S : lo + i.val < stride L := by
        have := i.isLt; simp only [finEpsConcat_stateCount] at this; omega
      have hj_S : lo + j.val < stride L := by
        have := j.isLt; simp only [finEpsConcat_stateCount] at this; omega
      by_cases hi1 : i.val < E₁.stateCount <;> by_cases hj1 : j.val < E₁.stateCount
      · simp only [hi1, hj1, ↓reduceDIte]; exact hE₁.hstep ⟨i.val, hi1⟩ a ⟨j.val, hj1⟩
      · simp only [hi1, hj1, ↓reduceDIte]
        exact (hE₁.hstep_out (lo + i.val) a.val (lo + j.val) hi_S a.isLt hj_S
          (by omega) (by omega)).1
      · simp only [hi1, hj1, ↓reduceDIte]
        exact (hE₁.hstep_out (lo + j.val) a.val (lo + i.val) hj_S a.isLt hi_S
          (by omega) (by omega)).2
      · simp only [hi1, hj1, ↓reduceDIte]
        have h1 : lo + i.val = mid + (i.val - E₁.stateCount) := by omega
        have h2 : lo + j.val = mid + (j.val - E₁.stateCount) := by omega
        rw [h1, h2]
        exact hE₂.hstep ⟨i.val - E₁.stateCount, by
          have := i.isLt; simp only [finEpsConcat_stateCount] at this; omega⟩ a
          ⟨j.val - E₁.stateCount, by
            have := j.isLt; simp only [finEpsConcat_stateCount] at this; omega⟩
    · intro u v hu hv hin hout
      simp only [finEpsConcat_stateCount] at hin hout
      have h1 : m₂ (baseEps L + u * stride L + v) = m₀ (baseEps L + u * stride L + v) :=
        hframe_all (baseEps L + u * stride L + v) (fun u' _ _ => ⟨by omega, fun v' hv'1 hv'2 =>
          baseEps_idx_ne hv (by omega) (.inr (by omega))⟩)
          (fun _ _ _ => by omega)
      have h2 : m₂ (baseEps L + v * stride L + u) = m₀ (baseEps L + v * stride L + u) :=
        hframe_all (baseEps L + v * stride L + u) (fun u' hu'1 hu'2 => ⟨by omega, fun v' _ _ =>
          baseEps_idx_ne hu (by omega) (.inl (by omega))⟩)
          (fun _ _ _ => by omega)
      rw [h1, h2]
      by_cases hu1 : u < mid
      · exact hE₁.heps_out u v hu hv (by omega) (by omega)
      · exact hE₂.heps_out u v hu hv (by omega) (by omega)
    · intro u a v hu ha hv hin hout
      simp only [finEpsConcat_stateCount] at hin hout
      have hstep_unch : ∀ addr, baseStep L ≤ addr → m₂ addr = m₀ addr := fun addr hge =>
        hframe_all addr (fun u' _ hu'2 => ⟨by omega, fun v' _ hv'2 => by
          have := heps_lt_step u' v' (by omega) (by omega); omega⟩) (fun _ _ _ => by omega)
      rw [hstep_unch _ (by omega), hstep_unch _ (by omega)]
      by_cases hu1 : u < mid
      · exact hE₁.hstep_out u a v hu ha hv (by omega) (by omega)
      · exact hE₂.hstep_out u a v hu ha hv (by omega) (by omega)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu1 hu2
      rw [hframe_all _ (fun _ _ _ => ⟨by omega, fun _ _ _ => by omega⟩) (fun _ _ hv2 => by omega)]
      exact hzero.hstart u hu1 hu2
    · intro u hu1 hu2
      rw [hframe_all _ (fun _ _ hu'2 => ⟨by omega, fun _ _ _ => by omega⟩)
        (fun _ _ _ => by omega)]
      exact hzero.hacc u hu1 hu2
    · intro u v hu hv huv
      rw [hframe_all (baseEps L + u * stride L + v) (fun u' _ hu'2 => ⟨by omega, fun v' _ hv'2 =>
        baseEps_idx_ne hv (by omega) (by omega)⟩)
        (fun _ _ _ => by omega)]
      exact hzero.heps u v hu hv huv
    · intro u a v hu ha hv huv
      rw [hframe_all _ (fun u' _ hu'2 => ⟨by omega, fun v' _ hv'2 => by
        have := heps_lt_step u' v' (by omega) (by omega); omega⟩) (fun _ _ _ => by omega)]
      exact hzero.hstep u a v hu ha hv huv
  · intro a ha
    apply hframe_all
    · intro u _ hu2
      rcases ha with hlt | hge
      · exact ⟨by omega, fun _ _ _ => by omega⟩
      · exact ⟨by omega, fun v _ hv2 => by have := heps_lt_step u v (by omega) (by omega); omega⟩
    · intro v _ hv2; rcases ha with hlt | hge <;> omega
  · intro u hu
    exact ⟨hframe_all _ (fun _ _ _ => ⟨by omega, fun _ _ _ => by omega⟩)
        (fun _ hv1 _ => by omega),
      hframe_all _ (fun _ hu1 _ => ⟨by omega, fun _ _ _ => by omega⟩)
        (fun _ _ _ => by omega)⟩
  · intro u v hu hv
    exact hframe_all (baseEps L + u * stride L + v) (fun u' hu'1 _ => ⟨by omega, fun v' _ hv'2 =>
      baseEps_idx_ne (by omega) (by omega) (.inl (by omega))⟩)
      (fun _ _ _ => by omega)

/-- Specification of `thompsonConcatCode`: transforms adjacent ε-NFAs `E₁`, `E₂` on
`[lo, lo + n₁)` and `[lo + n₁, lo + n₁ + n₂)` into `finEpsConcat E₁ E₂` on
`[lo, lo + n₁ + n₂)` within `n₁ * (11 * n₂ + 12) + 7 * n₂ + 6` instructions. -/
theorem exec_thompsonConcat {d L w lo : ℕ} {E₁ E₂ : FinEpsNFA (Fin d)} {x : Data 26}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L)) (hregs : RegsOk d L x)
    (hlo : x.regs rLo = lo) (hmid : x.regs rMid = lo + E₁.stateCount)
    (hhi : x.regs rHi = lo + E₁.stateCount + E₂.stateCount)
    (hbound : lo + E₁.stateCount + E₂.stateCount ≤ stride L)
    (hE₁ : HoldsEpsInterval d L lo x.mem E₁)
    (hE₂ : HoldsEpsInterval d L (lo + E₁.stateCount) x.mem E₂)
    (hzero : EpsZeroFrom d L (lo + E₁.stateCount + E₂.stateCount) x.mem) :
    ∃ y, ExecWithin w thompsonConcatCode x y
        (E₁.stateCount * (11 * E₂.stateCount + 12) + 7 * E₂.stateCount + 6) ∧
      PreservesPersistent x y ∧
      HoldsEpsInterval d L lo y.mem (finEpsConcat E₁ E₂) ∧
      EpsZeroFrom d L (lo + E₁.stateCount + E₂.stateCount) y.mem ∧
      (∀ a, a < baseStart L ∨ baseStep L ≤ a → y.mem a = x.mem a) ∧
      (∀ u, u < lo → y.mem (baseStart L + u) = x.mem (baseStart L + u) ∧
        y.mem (baseAcc L + u) = x.mem (baseAcc L + u)) ∧
      (∀ u v, u < lo → v < lo →
        y.mem (baseEps L + u * stride L + v) = x.mem (baseEps L + u * stride L + v)) := by
  let mid := lo + E₁.stateCount
  let hi := mid + E₂.stateCount
  obtain ⟨hba, hbe, hbs, heps_lt_step⟩ := thompson_layout L
  have h1fit : Fits w 1 := fits_of_le_200 hfit (by decide)
  unfold thompsonConcatCode
  wram_exec [hlo]
  -- Outer loop 1: u ∈ [lo, mid)
  let P₁ (j : ℕ) (y : Data 26) : Prop :=
    lo ≤ j ∧ j ≤ mid ∧ PreservesPersistent x y ∧
    y.regs rLo = lo ∧ y.regs rMid = mid ∧ y.regs rHi = hi ∧
    (∀ u, lo ≤ u → u < j → y.mem (baseAcc L + u) = 0 ∧
      ∀ v, mid ≤ v → v < hi →
        y.mem (baseEps L + u * stride L + v) =
          (x.mem (baseAcc L + u) &&& x.mem (baseStart L + v))) ∧
    (∀ a, (∀ u, lo ≤ u → u < j →
      a ≠ baseAcc L + u ∧ ∀ v, mid ≤ v → v < hi → a ≠ baseEps L + u * stride L + v) →
        y.mem a = x.mem a)
  refine WP.of_spec (ExecWithin.loop_count (T := 11 * E₂.stateCount + 10) (index := rU)
    (limit := rMid) P₁ (fun y hP => hP.2.2.2.2.1) ?_ (by wram_simp; omega) ?_) ?_
  · intro y hP hlt
    rcases hP with ⟨hloj, hjmid, hpres, hyLo, hyMid, hyHi, hdone₁, hframe₁⟩
    set u := y.regs rU with hu_def
    have hu_lt : u < mid := by simpa only [hyMid] using hlt
    have hu_S : u < stride L := by omega
    have hry := hregs.of_preserves (fun r hr => hpres r (by omega))
    have hacc_eq : y.mem (baseAcc L + u) = x.mem (baseAcc L + u) :=
      hframe₁ _ fun u' _ hu'2 => ⟨by omega, fun v _ _ => by omega⟩
    have hacc_le1 : x.mem (baseAcc L + u) ≤ 1 := by
      have h := hE₁.hacc ⟨u - lo, by omega⟩
      have heq : lo + (u - lo) = u := by omega
      rw [heq] at h; rw [h]; exact Bool.toNat_le _
    have hf_acc : Fits w (baseAcc L + u) := fits_of_le_maxVal hfit (addr_acc_le hL hu_S)
    have hf_accv : Fits w (y.mem (baseAcc L + u)) :=
      fits_of_le_200 hfit (by rw [hacc_eq]; omega)
    have hf_u1 : Fits w (u + 1) := fits_of_le_maxVal hfit (u_add_one_le_maxVal hL hu_S)
    wram_exec [hry.hAcc, hyMid, hf_acc, hf_accv]
    -- Inner loop: v ∈ [mid, hi)
    let P₂ (jv : ℕ) (z : Data 26) : Prop :=
      mid ≤ jv ∧ jv ≤ hi ∧ PreservesPersistent x z ∧
      z.regs rLo = lo ∧ z.regs rMid = mid ∧ z.regs rHi = hi ∧
      z.regs rU = u ∧ z.regs rT1 = baseAcc L + u ∧ z.regs rQ2 = x.mem (baseAcc L + u) ∧
      (∀ v, mid ≤ v → v < jv →
        z.mem (baseEps L + u * stride L + v) =
          (x.mem (baseAcc L + u) &&& x.mem (baseStart L + v))) ∧
      (∀ a, (∀ v, mid ≤ v → v < jv → a ≠ baseEps L + u * stride L + v) → z.mem a = y.mem a)
    refine WP.of_spec (ExecWithin.loop_count (T := 9) (index := rV) (limit := rHi) P₂
      (fun z hPz => hPz.2.2.2.2.2.1) ?_ (by wram_simp; omega) ?_) ?_
    · intro z hPz hltv
      rcases hPz with ⟨hmjv, jvhi, hpresz, hzLo, hzMid, hzHi, hzU, hzT1, hzQ2, hdone₂, hframe₂⟩
      set v := z.regs rV with hv_def
      have hv_lt : v < hi := by simpa only [hzHi] using hltv
      have hv_S : v < stride L := by omega
      have hrz := hregs.of_preserves (fun r hr => hpresz r (by omega))
      have hst_eq : z.mem (baseStart L + v) = x.mem (baseStart L + v) := by
        rw [hframe₂ _ fun v' _ _ => by omega, hframe₁ _ fun u' _ _ => ⟨by omega,
          fun _ _ _ => by omega⟩]
      have hst_le1 : x.mem (baseStart L + v) ≤ 1 := by
        have h := hE₂.hstart ⟨v - mid, by omega⟩
        have heq : mid + (v - mid) = v := by omega
        rw [heq] at h; rw [h]; exact Bool.toNat_le _
      have hf_stv : Fits w (z.mem (baseStart L + v)) :=
        fits_of_le_200 hfit (by rw [hst_eq]; omega)
      have hf_and : Fits w (x.mem (baseAcc L + u) &&& z.mem (baseStart L + v)) :=
        fits_of_le_200 hfit (by
          rw [hst_eq]
          have := Nat.and_le_left (n := x.mem (baseAcc L + u)) (m := x.mem (baseStart L + v))
          omega)
      have hf_st : Fits w (baseStart L + v) := fits_of_le_maxVal hfit (addr_start_le hL hv_S)
      have hf_uS : Fits w (u * stride L) := fits_of_le_maxVal hfit (by
        have := mul_stride_le_maxVal (d := d) hL hu_S hv_S; omega)
      have hf_uSv : Fits w (u * stride L + v) :=
        fits_of_le_maxVal hfit (mul_stride_le_maxVal hL hu_S hv_S)
      have hf_eps : Fits w (baseEps L + (u * stride L + v)) := fits_of_le_maxVal hfit (by
        have := addr_eps_le (d := d) hL hu_S hv_S; omega)
      have hf_v1 : Fits w (v + 1) := fits_of_le_maxVal hfit (u_add_one_le_maxVal hL hv_S)
      wram_exec [hrz.hS, hrz.hStart, hrz.hEps, hzU, hzQ2, h1fit, hf_st, hf_stv, hf_and, hf_uS,
        hf_uSv, hf_eps, hf_v1]
      dsimp only [P₂]
      wram_simp [hzLo, hzMid, hzHi, hzU, hzT1, hzQ2, ← hv_def]
      refine ⟨by omega, by omega, fun r hr => ?_, ?_, ?_⟩
      · have h1 : r ≠ rV := reg_ne_of_lt hr (by decide)
        have h2 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
        have h3 : r ≠ rT3 := reg_ne_of_lt hr (by decide)
        rw [← hpresz r hr]; simp [h1, h2, h3]
      · intro v' hv'1 hv'2
        by_cases hvv : v' = v
        · rw [hvv]
          have hassoc : baseEps L + (u * stride L + v) = baseEps L + u * stride L + v := by omega
          simp [Function.update, hassoc, hst_eq]
        · have hne : baseEps L + u * stride L + v' ≠ baseEps L + (u * stride L + v) := by omega
          simp [Function.update, hne, hdone₂ v' hv'1 (by omega)]
      · intro a ha
        have hav : a ≠ baseEps L + (u * stride L + v) := by have := ha v hmjv (by omega); omega
        simp [Function.update, hav, hframe₂ a fun v' hv'1 hv'2 => ha v' hv'1 (by omega)]
    · dsimp only [P₂]
      wram_simp [hyLo, hyMid, hyHi, hacc_eq, ← hu_def]
      refine ⟨le_rfl, by omega, fun r hr => ?_, fun v hv1 hv2 => (Nat.not_lt_of_ge hv1 hv2).elim,
        fun _ _ => trivial⟩
      have h1 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
      have h2 : r ≠ rQ2 := reg_ne_of_lt hr (by decide)
      have h3 : r ≠ rV := reg_ne_of_lt hr (by decide)
      rw [← hpres r hr]; simp [h1, h2, h3]
    · rintro z ⟨⟨_, _, hpresz, hzLo, hzMid, hzHi, hzU, hzT1, _, hdone₂, hframe₂⟩, _⟩
      wram_exec [hzT1, hzU, h1fit, hf_u1]
      dsimp only [P₁]
      wram_simp [hzLo, hzMid, hzHi, hzU]
      refine ⟨by omega, by omega, fun r hr => ?_, ?_, ?_⟩
      · have h1 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
        have h2 : r ≠ rU := reg_ne_of_lt hr (by decide)
        rw [← hpresz r hr]; simp [h1, h2]
      · intro u' hu'1 hu'2
        by_cases huu : u' = u
        · rw [huu]
          refine ⟨by simp [Function.update], fun v hv1 hv2 => ?_⟩
          exact hdone₂ v hv1 hv2
        · have hd := hdone₁ u' hu'1 (by omega)
          have hne1 : baseAcc L + u' ≠ baseAcc L + u := by omega
          refine ⟨?_, fun v hv1 hv2 => ?_⟩
          · simp only [Data.set_mem, Data.write_mem]
            rw [Function.update_of_ne hne1, hframe₂ _ fun v' _ _ => by omega, hd.1]
          · rw [hframe₂ (baseEps L + u' * stride L + v) fun v' _ hv'2 =>
              baseEps_idx_ne (by omega) (by omega) (.inl huu)]
            exact hd.2 v hv1 hv2
      · intro a ha
        have hau := ha u hloj (by omega)
        simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne hau.1]
        rw [hframe₂ a fun v hv1 hv2 => hau.2 v hv1 hv2,
          hframe₁ a fun u' hu'1 hu'2 => ha u' hu'1 (by omega)]
  · dsimp only [P₁]
    wram_simp [hlo, hmid, hhi, mid, hi]
    refine ⟨le_rfl, by omega, fun r hr => ?_, fun u hu1 hu2 => (Nat.not_lt_of_ge hu1 hu2).elim,
      fun _ _ => trivial⟩
    have h1 : r ≠ rU := reg_ne_of_lt hr (by decide)
    simp [h1]
  · -- Loop 2: clear start[v] for v ∈ [mid, hi)
    rintro y₁ ⟨⟨_, _, hpres₁, hy₁Lo, hy₁Mid, hy₁Hi, hdone₁, hframe₁⟩, _⟩
    wram_exec [hy₁Mid]
    let P₃ (jv : ℕ) (y : Data 26) : Prop :=
      mid ≤ jv ∧ jv ≤ hi ∧ PreservesPersistent x y ∧
      y.regs rLo = lo ∧ y.regs rMid = mid ∧ y.regs rHi = hi ∧
      (∀ v, mid ≤ v → v < jv → y.mem (baseStart L + v) = 0) ∧
      (∀ a, (∀ v, mid ≤ v → v < jv → a ≠ baseStart L + v) → y.mem a = y₁.mem a)
    refine WP.of_spec (ExecWithin.loop_count (T := 5) (index := rV) (limit := rHi) P₃
      (fun y hP => hP.2.2.2.2.2.1) ?_ (by wram_simp; omega) ?_) ?_
    · intro y hP hlt
      rcases hP with ⟨hmj, jhi, hpres, hyLo, hyMid, hyHi, hclr, hfr⟩
      set v := y.regs rV with hv_def
      have hv_lt : v < hi := by simpa only [hyHi] using hlt
      have hv_S : v < stride L := by omega
      have hry := hregs.of_preserves (fun r hr => hpres r (by omega))
      have hf_st : Fits w (baseStart L + v) := fits_of_le_maxVal hfit (addr_start_le hL hv_S)
      have hf_v1 : Fits w (v + 1) := fits_of_le_maxVal hfit (u_add_one_le_maxVal hL hv_S)
      wram_exec [hry.hStart, h1fit, hf_st, hf_v1]
      dsimp only [P₃]
      wram_simp [hyLo, hyMid, hyHi, ← hv_def]
      refine ⟨by omega, by omega, fun r hr => ?_, ?_, ?_⟩
      · have h1 : r ≠ rV := reg_ne_of_lt hr (by decide)
        have h2 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
        have h3 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
        rw [← hpres r hr]; simp [h1, h2, h3]
      · intro v' hv'1 hv'2
        by_cases hvv : v' = v
        · rw [hvv]; simp [Function.update]
        · have hne : baseStart L + v' ≠ baseStart L + v := by omega
          simp only [Data.set_mem, Data.write_mem]
          rw [Function.update_of_ne hne, hclr v' hv'1 (by omega)]
      · intro a ha
        have hav := ha v hmj (by omega)
        simp [Function.update, hav, hfr a fun v' hv'1 hv'2 => ha v' hv'1 (by omega)]
    · dsimp only [P₃]
      wram_simp [hy₁Lo, hy₁Mid, hy₁Hi]
      refine ⟨le_rfl, by omega, fun r hr => ?_, fun v hv1 hv2 => (Nat.not_lt_of_ge hv1 hv2).elim,
        fun _ _ => trivial⟩
      have h1 : r ≠ rV := reg_ne_of_lt hr (by decide)
      rw [← hpres₁ r hr]; simp [h1]
    · rintro y ⟨⟨_, _, hpres, _, _, _, hclr, hfr⟩, _⟩
      have htime_c : (hi - mid) * 7 + 2 + 1 + ((mid - lo) * (11 * E₂.stateCount + 10 + 2) + 2) ≤
          E₁.stateCount * (11 * E₂.stateCount + 12) + 7 * E₂.stateCount + 5 := by
        have h1 : mid - lo = E₁.stateCount := by omega
        have h2 : hi - mid = E₂.stateCount := by omega
        have h3 : 11 * E₂.stateCount + 10 + 2 = 11 * E₂.stateCount + 12 := by omega
        rw [h1, h2, h3]; omega
      have hres := holdsEpsInterval_concat_of_mem hbound hE₁ hE₂ hzero hdone₁ hframe₁ hclr hfr
      exact ⟨by wram_simp; exact htime_c, hpres, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1,
        hres.2.2.2.2⟩

end Papers.arxiv_1708_09073
