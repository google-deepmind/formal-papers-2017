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

public import Papers.arxiv_1708_09073.WordRAMDriver
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Time
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Word-RAM Encoding (Theorem 1)

This module completes the formalization of **Theorem 1 (Polynomial time encoding)**
(`main.tex:270–272`) of Cox and Leasure, *Model Checking Regular Language Constraints*
(`arXiv:1708.09073`): for every finite alphabet size `d : ℕ`, the single-variable `SMT_RL`
translation `BFA-to-TS ∘ SMT-to-BFA` (`smtToTsFin d`) is uniformly computable in polynomial time
on the standard Word RAM (`Cslib.WordRAM.UniformComputableListInPolyTime .standard`) with respect
to the injective linear-size RPN input encoding `smtToRPN` and injective list output encoding
`encodeTSList`.

## Main definitions

* `Papers.arxiv_1708_09073.compileSmtCode`: the complete fixed 26-register Word-RAM compiler
  translating `smtToRPN φ` to `encodeTSList (smtToTsFin d φ)`.
* `Papers.arxiv_1708_09073.compileTimeBound`, `Papers.arxiv_1708_09073.compileWidthMult`.

## Main results

* `Papers.arxiv_1708_09073.exec_compileSmt`: end-to-end correctness and polynomial instruction
  count of `compileSmtCode d`.
* `Papers.arxiv_1708_09073.polynomial_time_encoding` (Theorem 1, `main.tex:270–272`):
  `Cslib.WordRAM.UniformComputableListInPolyTime .standard` for `encodeTSList ∘ smtToTsFin d`.
-/

public section

namespace Papers.arxiv_1708_09073

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.WordRAM

/-- Complete fixed 26-register Word-RAM compiler translating `smtToRPN φ` to
`encodeTSList (smtToTsFin d φ)`. -/
def compileSmtCode (d : ℕ) : Code .standard 26 :=
  ram[
    ⟪setupCode d⟫;
    while rIdx < rL do [ ⟪stepLoopBody d⟫ ];
    rT1 ← #1;
    rT2 ← rOutBase + rT1;
    *rT2 ← rNextSt;
    rT1 ← #2;
    rT2 ← rOutBase + rT1;
    rT1 ← #3;
    rT3 ← rOutBase + rT1;
    rT3 ← rOutPos - rT3;
    *rT2 ← rT3;
    ⟪emitPropCode⟫;
    ⟪emitTransCode d⟫;
    rT1 ← #1;
    rT2 ← rOutBase + rT1;
    rT3 ← rOutPos - rT2;
    *rOutBase ← rT3
  ]

/-- Uniform polynomial instruction bound for `compileSmtCode d` as a function of `φ.size`. -/
@[expose] def compileTimeBound (d n : ℕ) : ℕ :=
  (20000 * (d + 1) * (Nat.clog 2 d + 1) + 5000) * (n + 1) ^ 5

/-- Word-width multiplier `k_d > 0` ensuring `maxVal d L < (L + 1) ^ k_d` for all `L ≥ 2`. -/
@[expose] def compileWidthMult (d : ℕ) : ℕ :=
  Nat.log 2 (100 * (d + 1) * (Nat.clog 2 d + 1) + 100 * d + 200) + 3

private theorem maxVal_lt_pow (d L : ℕ) (hL : 2 ≤ L) :
    maxVal d L < (L + 1) ^ compileWidthMult d := by
  let K := 100 * (d + 1) * (Nat.clog 2 d + 1) + 100 * d + 200
  have h1 : maxVal d L ≤ K * (L * L) := by
    have hL2 : 1 ≤ L * L := by nlinarith
    rw [maxVal_eq_poly]
    dsimp only [K]
    nlinarith
  have h2 : L * L ≤ (L + 1) ^ 2 := by nlinarith
  have hK : K < 2 ^ (Nat.log 2 K + 1) := Nat.lt_pow_succ_log_self (by decide) K
  have h2L : 2 ^ (Nat.log 2 K + 1) ≤ (L + 1) ^ (Nat.log 2 K + 1) :=
    Nat.pow_le_pow_left (by omega) _
  have hKlt : K < (L + 1) ^ (Nat.log 2 K + 1) := lt_of_lt_of_le hK h2L
  have hpos : 0 < (L + 1) ^ 2 := by positivity
  calc maxVal d L ≤ K * (L * L) := h1
    _ ≤ K * (L + 1) ^ 2 := Nat.mul_le_mul_left K h2
    _ < (L + 1) ^ (Nat.log 2 K + 1) * (L + 1) ^ 2 := Nat.mul_lt_mul_of_pos_right hKlt hpos
    _ = (L + 1) ^ compileWidthMult d := by rw [← pow_add]; rfl

private theorem emitTrans_houtFit {d L M prefLen : ℕ} (hL : 2 ≤ L) (hM : M ≤ stride L)
    (hpref : prefLen ≤ 12 * L + 6) :
    baseOut d L + 1 + prefLen + M * (2 * d * (3 * Nat.clog 2 d + 2 * M + 4) + 10) + 20 ≤
      maxVal d L := by
  have hbo := baseOut_le_maxVal d L hL
  have hM2L : M ≤ 2 * L := hM
  have hprod : M * (2 * d * (3 * Nat.clog 2 d + 2 * M + 4) + 10) ≤
      2 * L * (2 * d * (3 * Nat.clog 2 d + 4 * L + 4) + 10) :=
    Nat.mul_le_mul hM2L (by
      have := Nat.mul_le_mul_left (2 * d) (show 3 * Nat.clog 2 d + 2 * M + 4 ≤
        3 * Nat.clog 2 d + 4 * L + 4 by omega)
      omega)
  have hexp : 2 * L * (2 * d * (3 * Nat.clog 2 d + 4 * L + 4) + 10) =
      12 * d * Nat.clog 2 d * L + 16 * d * (L * L) + 16 * d * L + 20 * L := by ring
  have hL2 : L ≤ L * L := Nat.le_mul_self L
  have h1 : 12 * d * Nat.clog 2 d * L ≤ 12 * d * Nat.clog 2 d * (L * L) :=
    Nat.mul_le_mul_left _ hL2
  have h2 : 16 * d * L ≤ 16 * d * (L * L) := Nat.mul_le_mul_left _ hL2
  have h16 : 16 * d * (L * L) + 16 * d * (L * L) = 32 * d * (L * L) := by ring
  have h3 : 12 * d * Nat.clog 2 d * (L * L) + 32 * d * (L * L) ≤
      40 * d * (Nat.clog 2 d + 1) * (L * L) := by nlinarith
  omega

private theorem compileTime_le {d L M : ℕ} (hL : 2 ≤ L) (hM : M ≤ stride L) :
    25 + (L * smtStepBudget d L + 2) + 9 + (24 * M + 20) +
      (M * (2 * (d * (24 * Nat.clog 2 d + 24 * M + 32) + 8) + 40) + 20) + 4 + 1 ≤
      compileTimeBound d L := by
  set D := (d + 1) * (Nat.clog 2 d + 1)
  set P := (L + 1) ^ 5
  have hS : stride L = 2 * L := rfl
  have hM2L : M ≤ 2 * L := hM
  have hS1 : stride L + 1 ≤ 2 * (L + 1) := by omega
  have hS4 : (stride L + 1) ^ 4 ≤ 16 * (L + 1) ^ 4 := by
    have := Nat.pow_le_pow_left hS1 4
    have h16 : (2 * (L + 1)) ^ 4 = 16 * (L + 1) ^ 4 := by ring
    omega
  have h1leP : 1 ≤ P := Nat.one_le_pow 5 _ (by omega)
  have hLleP : L ≤ P := by
    have : L + 1 ≤ P := le_self_pow₀ (by omega) (by omega)
    omega
  have hL2leP : L * L ≤ P := by
    have hsq : L * L ≤ (L + 1) ^ 2 := by nlinarith
    have hpow : (L + 1) ^ 2 ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h1D : 1 ≤ D := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hdD : d ≤ D := by
    have : d * 1 ≤ (d + 1) * (Nat.clog 2 d + 1) :=
      Nat.mul_le_mul (Nat.le_succ d) (Nat.succ_pos _)
    omega
  have hd1D : d + 1 ≤ D := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hdkD : d * Nat.clog 2 d ≤ D := Nat.mul_le_mul (Nat.le_succ d) (Nat.le_succ _)
  have hloop : L * smtStepBudget d L ≤ 3200 * (D * P) + 200 * P := by
    rw [smtStepBudget_eq]
    have h1 : L * (200 * (d + 1) * (stride L + 1) ^ 4) ≤
        (L + 1) * (200 * (d + 1) * (16 * (L + 1) ^ 4)) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hS4)
    have h2 : (L + 1) * (200 * (d + 1) * (16 * (L + 1) ^ 4)) = 3200 * ((d + 1) * P) := by
      simp only [P]; ring
    have h3 : 3200 * ((d + 1) * P) ≤ 3200 * (D * P) :=
      Nat.mul_le_mul_left 3200 (Nat.mul_le_mul_right P hd1D)
    have h4 : L * 200 ≤ 200 * P := by nlinarith
    have hdist : L * (200 * (d + 1) * (stride L + 1) ^ 4 + 200) =
        L * (200 * (d + 1) * (stride L + 1) ^ 4) + L * 200 := by ring
    omega
  have htr : M * (2 * (d * (24 * Nat.clog 2 d + 24 * M + 32) + 8) + 40) ≤ 600 * (D * P) := by
    have h1 : M * (2 * (d * (24 * Nat.clog 2 d + 24 * M + 32) + 8) + 40) ≤
        2 * L * (2 * (d * (24 * Nat.clog 2 d + 48 * L + 32) + 8) + 40) :=
      Nat.mul_le_mul hM2L (by
        have := Nat.mul_le_mul_left d (show 24 * Nat.clog 2 d + 24 * M + 32 ≤
          24 * Nat.clog 2 d + 48 * L + 32 by omega)
        omega)
    have h2 : 2 * L * (2 * (d * (24 * Nat.clog 2 d + 48 * L + 32) + 8) + 40) =
        96 * (d * Nat.clog 2 d * L) + 192 * (d * (L * L)) + 128 * (d * L) + 112 * L := by ring
    have ha : d * Nat.clog 2 d * L ≤ D * P := Nat.mul_le_mul hdkD hLleP
    have hb : d * (L * L) ≤ D * P := Nat.mul_le_mul hdD hL2leP
    have hc : d * L ≤ D * P := Nat.mul_le_mul hdD hLleP
    have hd : L ≤ D * P := by
      have : 1 * L ≤ D * P := Nat.mul_le_mul h1D hLleP
      omega
    omega
  have h24M : 24 * M ≤ 48 * P := by omega
  have hconst : 25 + 2 + 9 + 20 + 20 + 4 + 1 ≤ 100 * P := by omega
  have hct : compileTimeBound d L = 20000 * (D * P) + 5000 * P := by
    simp only [compileTimeBound, D, P]; ring
  omega

/-- End-to-end Word-RAM correctness and polynomial time bound of `compileSmtCode d`. -/
theorem exec_compileSmt (d w : ℕ) (φ : SingleSmtFormula (Fin d))
    (hfit : Fits w (maxVal d φ.size)) :
    ∃ y, ExecWithin w (compileSmtCode d) (.init (smtToRPN φ)) y (compileTimeBound d φ.size - 1) ∧
      outputList y.mem (y.regs rOutBase) = encodeTSList (smtToTsFin d φ) ∧
      Fits w (y.regs rOutBase + (encodeTSList (smtToTsFin d φ)).length) := by
  set L := φ.size with hL_def
  have hL : 2 ≤ L := SingleSmtFormula.two_le_size φ
  have hlen_in : (smtToRPN φ).length = L := length_smtToRPN φ
  have hbo := baseOut_le_maxVal d L hL
  let M := (smtToBfa φ).stateCount
  have hMS : M ≤ stride L := by
    have := stateCount_smtToBfa_le φ
    rw [stride_eq_two_mul]; dsimp only [M, L]; omega
  let initRPN := formulaToRPN (smtToBfa φ).init
  have hlen_init : initRPN.length ≤ 6 * L := formulaToRPN_smtToBfa_init_length_le φ
  let accFn : ℕ → Bool := fun q => if h : q < M then (smtToBfa φ).final ⟨q, h⟩ else false
  let propRPN := rpnOrChain ((List.range M).map fun q =>
    if accFn q then [5 + q, 2] else [5 + q])
  have hprop_eq : propRPN = formulaToRPN (smtToTsFin d φ).prop :=
    (formulaToRPN_bfaToTs_prop d (smtToBfa φ) accFn (fun q => by
      have hq : q.val < M := q.isLt
      simp [accFn, hq])).symm
  have hlen_prop : propRPN.length ≤ 3 * M + 1 := by
    have h := rpnOrChain_length_le_of_le (B := 2) (ls := (List.range M).map fun q =>
      if accFn q then [5 + q, 2] else [5 + q]) (by
      intro s hs; rw [List.mem_map] at hs; rcases hs with ⟨q, _, rfl⟩
      cases accFn q <;> simp)
    simp only [List.length_map, List.length_range] at h
    change propRPN.length ≤ M * (2 + 1) + 1 at h
    omega
  let trRPN := transRPN d M (smtNfaTrans d φ)
  have htr_eq : trRPN = formulaToRPN (smtToTsFin d φ).trans :=
    (formulaToRPN_smtToTsFin_trans d φ).symm
  have hout_eq : [M, initRPN.length] ++ initRPN ++ [propRPN.length] ++ propRPN ++
      [trRPN.length] ++ trRPN = encodeTSList (smtToTsFin d φ) := by
    rw [hprop_eq, htr_eq]; rfl
  have h1fit : Fits w 1 := fits_of_le_200 hfit (by omega)
  have h2fit : Fits w 2 := fits_of_le_200 hfit (by omega)
  have h3fit : Fits w 3 := fits_of_le_200 hfit (by omega)
  have hbo1_fit : Fits w (baseOut d L + 1) := fits_of_le_maxVal hfit (by omega)
  have hbo2_fit : Fits w (baseOut d L + 2) := fits_of_le_maxVal hfit (by omega)
  have hbo3_fit : Fits w (baseOut d L + 3) := fits_of_le_maxVal hfit (by omega)
  have hilen_fit : Fits w initRPN.length := fits_of_le_maxVal hfit (by omega)
  unfold compileSmtCode
  apply WP.exists_execWithin
  apply WP.seq
  refine WP.of_spec (exec_setup (d := d) (input := smtToRPN φ)
    (by omega) (by rw [hlen_in]; exact hfit)) ?_
  rintro y₀ ⟨hry₀, hy₀O, hy₀N, hy₀S, hy₀I, hin₀, heps₀, hnt₀, _⟩
  rw [hlen_in] at hry₀ hy₀O heps₀ hnt₀
  have hloop_spec : ∃ y₁, ExecWithin w (.loop (.lt rIdx rL) (stepLoopBody d)) y₀ y₁
      (L * smtStepBudget d L + 2) ∧
      RegsOk d L y₁ ∧ y₁.regs rNextSt = M ∧
      y₁.regs rOutPos = baseOut d L + 3 + initRPN.length ∧
      Block.HoldsList (baseOut d L + 3) initRPN y₁.mem ∧
      (∀ q < M, y₁.mem (baseAcc L + q) = (accFn q).toNat) ∧
      (∀ q₁ < M, ∀ a < d, ∀ q₂ < M,
        y₁.mem (baseNTrans d L + (q₁ * d + a) * stride L + q₂) =
          (smtNfaTrans d φ q₁ a q₂).toNat) := by
    obtain ⟨y₁, hIt, hry₁, hy₁I, hy₁N, _, hy₁O, hhold₁, hacc₁, hnt₁, _, _, _, _, _⟩ :=
      exec_smt φ (idx := 0) (off := 0) (outBase0 := baseOut d L + 3) (pref := []) hL hfit hry₀
        hy₀I (by omega) hy₀N (by simpa [M] using hMS) hy₀S (by omega) (by simpa using hy₀O)
        (by simp only [List.length_nil]; rw [stride_eq_two_mul]; omega)
        (by simpa using hin₀) (Block.holdsList_nil _ _) heps₀ hnt₀
    have hstop : ¬ Cond.Holds (.lt rIdx rL) y₁ := by
      simp only [Cond.Holds, hy₁I, hry₁.hL]; omega
    have hshift0 : rpnShift 0 (formulaToRPN (smtToBfa φ).init) = initRPN := rpnShift_zero _
    refine ⟨y₁, hIt.to_loop hstop, hry₁, by simpa [M] using hy₁N,
      by simpa [hshift0] using hy₁O, by simpa [hshift0] using hhold₁,
      fun q hq => by simpa [accFn, hq] using hacc₁ ⟨q, hq⟩,
      fun q₁ hq₁ a ha q₂ hq₂ => by simpa using hnt₁ q₁ hq₁ a ha q₂ hq₂⟩
  apply WP.seq
  refine WP.of_spec hloop_spec ?_
  rintro y₁ ⟨hry₁, hy₁N, hy₁O, hhold₁, hacc₁, hnt₁⟩
  have hsub_ilen : baseOut d L + 3 + initRPN.length - (baseOut d L + 3) = initRPN.length := by omega
  wram_exec [hry₁.hOutBase, hy₁N, hy₁O, h1fit, h2fit, h3fit, hbo1_fit, hbo2_fit, hbo3_fit,
    hsub_ilen, hilen_fit]
  set y₂ := (((((((((y₁.set rT1 1).set rT2 (baseOut d L + 1)).write (baseOut d L + 1) M).set
    rT1 2).set rT2 (baseOut d L + 2)).set rT1 3).set rT3 (baseOut d L + 3)).set rT3
      initRPN.length).write (baseOut d L + 2) initRPN.length)
  have hy₂_regs : ∀ r : Fin 26, r.val < 16 → y₂.regs r = y₁.regs r := fun r hr => by
    have h1 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
    have h2 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
    have h3 : r ≠ rT3 := reg_ne_of_lt hr (by decide)
    simp [y₂, h1, h2, h3]
  have hry₂ : RegsOk d L y₂ := hry₁.of_preserves (fun r hr => hy₂_regs r (by omega))
  have hy₂_mem : ∀ a, a ≠ baseOut d L + 1 → a ≠ baseOut d L + 2 → y₂.mem a = y₁.mem a := by
    intro a h1 h2
    simp only [y₂, Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
  let pref₁ := [M, initRPN.length] ++ initRPN
  have hhold₂ : Block.HoldsList (baseOut d L + 1) pref₁ y₂.mem := by
    change Block.HoldsList (baseOut d L + 1) (M :: initRPN.length :: initRPN) y₂.mem
    rw [Block.holdsList_cons_iff, Block.holdsList_cons_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp only [y₂, Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega), Function.update_self]
    · have h2eq : baseOut d L + 1 + 1 = baseOut d L + 2 := by omega
      simp only [y₂, Data.set_mem, Data.write_mem, h2eq]
      rw [Function.update_self]
    · have h3 : baseOut d L + 1 + 1 + 1 = baseOut d L + 3 := by omega
      rw [h3]
      exact hhold₁.frame (fun a ha1 _ => hy₂_mem a (by omega) (by omega))
  obtain ⟨_, _, _, _, _, hbe, hbs, hbr, hbn, hbt, hbo_eq⟩ := memLayout_eqs d L
  have hacc_lt_bo : ∀ q < M, baseAcc L + q < baseOut d L := fun q hq => by omega
  have hnt_lt_bo : ∀ q₁ < M, ∀ a < d, ∀ q₂ < M,
      baseNTrans d L + (q₁ * d + a) * stride L + q₂ < baseOut d L := fun q₁ hq₁ a ha q₂ hq₂ => by
    have h1 : (q₁ + 1) * d ≤ stride L * d := Nat.mul_le_mul_right d (by omega)
    have h2 : (q₁ + 1) * d = q₁ * d + d := by ring
    have h3 : (q₁ * d + a + 1) * stride L ≤ stride L * d * stride L :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : (q₁ * d + a + 1) * stride L = (q₁ * d + a) * stride L + stride L := by ring
    omega
  refine WP.of_spec (exec_emitProp (d := d) (L := L) (M := M) (outBase0 := baseOut d L + 1)
    (acc := accFn) (pref := pref₁) hL hfit hry₂ ((hy₂_regs rNextSt (by decide)).trans hy₁N) hMS
    (by omega) (by rw [hy₂_regs rOutPos (by decide), hy₁O]; simp [pref₁]; omega)
    (by
      have hM2L : M ≤ 2 * L := hMS
      simp only [pref₁, List.length_append, List.length_cons, List.length_nil]
      omega) hhold₂
    (fun q hq => by
      have hlt := hacc_lt_bo q hq
      rw [hy₂_mem _ (by omega) (by omega)]
      exact hacc₁ q hq)) ?_
  rintro y₃ ⟨hpres₃, hy₃O, hhold₃, hfr₃⟩
  have hry₃ := hry₂.of_preserves (fun r hr => hpres₃ r (by omega) (reg_ne_of_val_lt hr (by decide)))
  let pref₂ := pref₁ ++ [propRPN.length] ++ propRPN
  have hpref₂_le : pref₂.length ≤ 12 * L + 6 := by
    simp only [pref₂, pref₁, List.length_append, List.length_cons, List.length_nil]
    have : M ≤ 2 * L := hMS
    omega
  apply WP.seq
  refine WP.of_spec (exec_emitTrans (d := d) (L := L) (M := M) (outBase0 := baseOut d L + 1)
    (nt := smtNfaTrans d φ) (pref := pref₂) hL hfit hry₃
    ((hpres₃ rNextSt (by decide) (by decide)).trans ((hy₂_regs rNextSt (by decide)).trans hy₁N))
    hMS (by omega) hy₃O (emitTrans_houtFit hL hMS hpref₂_le) hhold₃
    (fun q₁ hq₁ a ha q₂ hq₂ => by
      have hlt := hnt_lt_bo q₁ hq₁ a ha q₂ hq₂
      rw [hfr₃ _ (by omega), hy₂_mem _ (by omega) (by omega)]
      exact hnt₁ q₁ hq₁ a ha q₂ hq₂)) ?_
  rintro y₄ ⟨hpres₄, hy₄O, hhold₄, _⟩
  have hry₄ := hry₃.of_preserves (fun r hr => hpres₄ r (by omega) (reg_ne_of_val_lt hr (by decide)))
  let outList := pref₂ ++ [trRPN.length] ++ trRPN
  have houtList_eq : outList = encodeTSList (smtToTsFin d φ) := hout_eq
  have houtList_le : baseOut d L + 1 + outList.length ≤ maxVal d L := by
    have htr_le := transRPN_length_le d M (smtNfaTrans d φ)
    have hfit_tr := emitTrans_houtFit (d := d) (L := L) (M := M) (prefLen := pref₂.length)
      hL hMS hpref₂_le
    simp only [outList, trRPN, List.length_append, List.length_cons, List.length_nil]
    omega
  have hsub_tot : baseOut d L + 1 + outList.length - (baseOut d L + 1) = outList.length := by omega
  have htot_fit : Fits w outList.length := fits_of_le_maxVal hfit (by omega)
  wram_exec [hry₄.hOutBase, hy₄O, h1fit, hbo1_fit, hsub_tot, htot_fit]
  refine ⟨?_, ?_, ?_⟩
  · have hct := compileTime_le (d := d) (L := L) (M := M) hL hMS
    omega
  · rw [outputList_eq_iff]
    refine ⟨?_, ?_⟩
    · wram_simp [hry₄.hOutBase, ← houtList_eq]
      rfl
    · rw [← houtList_eq]
      have hr : ((((y₄.set rT1 1).set rT2 (baseOut d L + 1)).set rT3 outList.length).write
          (baseOut d L) outList.length).regs rOutBase = baseOut d L := by wram_simp [hry₄.hOutBase]
      rw [hr]
      refine hhold₄.frame (fun a ha1 _ => ?_)
      simp only [Data.set_mem, Data.write_mem]
      exact Function.update_of_ne (by omega) _ _
  · wram_simp [hry₄.hOutBase, ← houtList_eq]
    exact fits_of_le_maxVal hfit (by omega)

/-- **Theorem 1 (Polynomial time encoding)** (`main.tex:270–272`): for every finite alphabet size
`d`, the `BFA-to-TS ∘ SMT-to-BFA` translation (`smtToTsFin d`) is uniformly computable in
polynomial time on the standard Word RAM under the injective linear-size RPN input encoding
`smtToRPN` and injective list output encoding `encodeTSList`. -/
theorem polynomial_time_encoding (d : ℕ) :
    Cslib.WordRAM.UniformComputableListInPolyTime .standard
      (fun φ : SingleSmtFormula (Fin d) => encodeTSList (smtToTsFin d φ))
      (fun _ φ => smtToRPN φ)
      SingleSmtFormula.size := by
  refine ⟨compileTimeBound d, ?_, compileWidthMult d, by simp [compileWidthMult], 26,
    (compileSmtCode d).program rOutBase, ?_, ?_⟩
  · exact polynomiallyBounded_iff_le.mpr
      ⟨20000 * (d + 1) * (Nat.clog 2 d + 1) + 5000, 5, fun _ => le_rfl⟩
  · refine (Code.computesListInTime_program (compileSmtCode d) rOutBase
      (time := fun φ _ => compileTimeBound d φ.size - 1)
      (allowed := fun φ w => logWidth (compileWidthMult d) φ.size ≤ w)
      (encode := fun _ φ => smtToRPN φ)
      (f := fun φ => encodeTSList (smtToTsFin d φ))
      (fun φ w hw _ => ?_)).mono (fun φ _ => by
        have h1 : 1 ≤ 20000 * (d + 1) * (Nat.clog 2 d + 1) + 5000 := by omega
        have h2 : 1 ≤ (φ.size + 1) ^ 5 := Nat.one_le_pow 5 _ (by omega)
        have hpos : 1 ≤ compileTimeBound d φ.size := by
          unfold compileTimeBound
          simpa using Nat.mul_le_mul h1 h2
        omega) (fun _ _ h => h)
    have hfit : Fits w (maxVal d φ.size) :=
      (fits_of_lt_pow (maxVal_lt_pow d φ.size (SingleSmtFormula.two_le_size φ))).mono hw
    exact exec_compileSmt d w φ hfit
  · exact inputAdmissible_of_widthIndependent (smtToRPN (d := d))
      (fun φ => logWidth (compileWidthMult d) φ.size)

end Papers.arxiv_1708_09073
