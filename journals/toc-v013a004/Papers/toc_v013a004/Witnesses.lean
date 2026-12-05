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

public import Papers.toc_v013a004.Defs
public import Papers.toc_v013a004.UniformZeroInsertion
public import Papers.toc_v013a004.ZeroInsertionAux
import Papers.toc_v013a004.BuhrmanFortnowThierauf
import Papers.toc_v013a004.EncodingEquivalence
import Papers.toc_v013a004.NondetMCSP
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
import CslibFrontier.Computability.Circuit.Encoding.Basic
import CslibFrontier.Computability.Circuit.WireNumber
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

This module constructs unconditional, non-degenerate positive and negative witnesses for the custom
structures, encodings, reduction notions, and complexity predicates defined in
`Papers.«toc-v013a004».Defs`, verifying that no definition or theorem hypothesis is vacuous or
collapses to trivial instances.
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.MCSP
open Turing Turing.MultiTapeTM Polynomial Filter

/-! ### Non-trivial circuit complexity witnesses for `MCSPUnary`, `MCSPBinary`, and `MCSPFixed` -/

private theorem padFunction_xor2 :
    (fun (x : BitString 2) => x 0 != x 1) = padFunction [false, true, true, false] := by
  funext x
  have hxf : x = fun i : Fin 2 => if i.val = 0 then x 0 else x 1 := by
    funext i; fin_cases i <;> rfl
  cases h0 : x 0 <;> cases h1 : x 1 <;> (rw [hxf, h0, h1]; decide)

private theorem padFunction_xor2_3 :
    (fun (x : BitString 2) => x 0 != x 1) = padFunction [false, true, true] := by
  funext x
  have hxf : x = fun i : Fin 2 => if i.val = 0 then x 0 else x 1 := by
    funext i; fin_cases i <;> rfl
  cases h0 : x 0 <;> cases h1 : x 1 <;> (rw [hxf, h0, h1]; decide)

private theorem padFunction_and2 :
    (fun (x : BitString 2) => x 0 && x 1) = padFunction [false, false, false, true] := by
  funext x
  have hxf : x = fun i : Fin 2 => if i.val = 0 then x 0 else x 1 := by
    funext i; fin_cases i <;> rfl
  cases h0 : x 0 <;> cases h1 : x 1 <;> (rw [hxf, h0, h1]; decide)

private theorem two_le_stringCC_xor2 :
    2 ≤ stringCC [false, true, true, false] := by
  by_contra hlt
  push Not at hlt
  have hle1 : complexity interpretation (single fun x : BitString 2 => x 0 != x 1) ≤ 1 := by
    have hlt' : complexity interpretation
        (single (padFunction [false, true, true, false])) < 2 := hlt
    rw [← padFunction_xor2] at hlt'
    exact Nat.lt_succ_iff.1 hlt'
  obtain ⟨C, hcomp, hsz⟩ := complexity_le_iff.1 hle1
  have hev : ∀ a b : Bool,
      C.eval interpretation (fun i : Fin 2 => if i.val = 0 then a else b) 0 = (a != b) := by
    intro a b
    have h1 := Circuit.computes_single_iff.1 hcomp (fun i : Fin 2 => if i.val = 0 then a else b)
    rw [h1]
    cases a <;> cases b <;> decide
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hsz with h0 | h1
  · cases hout : C.outputs 0 with
    | input i =>
      fin_cases i
      · have := hev false true
        simp [Circuit.eval, hout] at this
      · have := hev true false
        simp [Circuit.eval, hout] at this
    | gate k => exact absurd k.isLt (by omega)
  · cases hout : C.outputs 0 with
    | input i =>
      fin_cases i
      · have := hev false true
        simp [Circuit.eval, hout] at this
      · have := hev true false
        simp [Circuit.eval, hout] at this
    | gate k =>
      have hk : k = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hk
      rcases hline_def : C.program.lines ⟨0, by omega⟩ with ⟨op, wires⟩
      have hwire_in : ∀ (a : Fin (Boolean.signature.Arity op)),
          ∃ i : Fin 2, wires a = .input i := by
        intro a
        cases hw : wires a with
        | input i => exact ⟨i, rfl⟩
        | gate j =>
          have hsome : (Circuit.ofCode 2 1 C.code :
              Option (Circuit signature 2 1)).isSome := by
            rw [Circuit.ofCode_code]; rfl
          have hcf := (Circuit.isSome_ofCode_iff.1 hsome).1
          have hclen : C.code.1.length = 1 := (Circuit.length_code_fst C).trans h1
          have hline_eq : C.code.1[0]'(by omega) = (Line.mk op wires).code := by
            have ha : C.program.code[0]? = some (Line.mk op wires).code := by
              rw [Program.code_eq_ofFn_lines, List.getElem?_ofFn]
              simp [hline_def, h1]
            have hb : C.code.1[0]? = some (C.code.1[0]'(by omega)) :=
              List.getElem?_eq_getElem (by omega)
            change C.program.code[0]? = _ at hb
            exact Option.some.inj (hb.symm.trans ha)
          have hmem : (wires a).toNat ∈ (C.code.1[0]'(by omega)).2 := by
            rw [hline_eq, Line.code]; exact List.mem_ofFn.2 ⟨a, rfl⟩
          have hlt2 := (hcf.getElem 0 (by omega)).2 _ hmem
          rw [hw, Wire.toNat_gate] at hlt2
          omega
      have hev_g (a b : Bool) :
          interpretation op (fun t =>
            C.program.trace interpretation (fun i : Fin 2 => if i.val = 0 then a else b)
              (wires t)) = (a != b) := by
        have h := hev a b
        simp only [Circuit.eval, Function.comp_apply, hout, Program.trace_gate] at h
        generalize C.program.lines ⟨0, by omega⟩ = L at h hline_def
        subst hline_def
        exact h
      cases op with
      | const b =>
        cases b
        · have := hev_g true false
          simp [interpretation] at this
        · have := hev_g false false
          simp [interpretation] at this
      | not =>
        obtain ⟨i0, hi0⟩ := hwire_in 0
        fin_cases i0
        · have := hev_g false false
          simp [interpretation, hi0] at this
        · have := hev_g false false
          simp [interpretation, hi0] at this
      | and =>
        obtain ⟨i0, hi0⟩ := hwire_in 0
        obtain ⟨i1, hi1⟩ := hwire_in 1
        fin_cases i0 <;> fin_cases i1
        · have := hev_g false true; simp [interpretation, hi0, hi1] at this
        · have := hev_g false true; simp [interpretation, hi0, hi1] at this
        · have := hev_g true false; simp [interpretation, hi0, hi1] at this
        · have := hev_g true false; simp [interpretation, hi0, hi1] at this
      | or =>
        obtain ⟨i0, hi0⟩ := hwire_in 0
        obtain ⟨i1, hi1⟩ := hwire_in 1
        fin_cases i0 <;> fin_cases i1
        · have := hev_g true true; simp [interpretation, hi0, hi1] at this
        · have := hev_g true true; simp [interpretation, hi0, hi1] at this
        · have := hev_g true true; simp [interpretation, hi0, hi1] at this
        · have := hev_g true true; simp [interpretation, hi0, hi1] at this

private theorem stringCC_and2_le_one :
    stringCC [false, false, false, true] ≤ 1 := by
  simp only [stringCC_eq_complexity]
  rw [← padFunction_and2]
  change complexity interpretation (single fun x : BitString 2 => x 0 && x 1) ≤ 1
  let C : Circuit signature 2 1 := Circuit.oneGate .and id
  refine complexity_le_iff.2 ⟨C, Circuit.computes_single_iff.2 fun x => ?_, by simp [C]⟩
  simp [C, Circuit.eval_oneGate, interpretation]

/-- Non-degenerate YES and NO witnesses for `MCSPUnary`, `MCSPBinary`, and `MCSPFixed`. -/
theorem witness_mcsp_encodings :
    ([false, false, false, true, false] ∈ MCSPUnary ∧
      [false, true, true, false, false] ∉ MCSPUnary) ∧
    ([false, false, false, true, true] ∈ MCSPBinary ∧
      [false, true, true, false, true] ∉ MCSPBinary) ∧
    ([false, false, false, true] ∈ MCSPFixed ∧
      [false, true, true] ∉ MCSPFixed) := by
  have hp5 : prefixPow2 5 = 4 := by decide
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine ⟨by decide, ?_⟩
    simpa [hp5] using stringCC_and2_le_one
  · intro h
    have hle : stringCC [false, true, true, false] ≤ 1 := by simpa [mem_MCSPUnary_iff,
      hp5] using h.2
    have hge := two_le_stringCC_xor2
    omega
  · refine ⟨by decide, by simp [hp5], ?_⟩
    simpa [hp5, msbNat_nil, msbNat_singleton, msbNat_cons] using stringCC_and2_le_one
  · intro h
    have hle : stringCC [false, true, true, false] ≤ 1 := by
      simpa [mem_MCSPBinary_iff, hp5, msbNat_nil, msbNat_singleton, msbNat_cons] using h.2.2
    have hge := two_le_stringCC_xor2
    omega
  · change (stringCC [false, false, false, true]) ^ 2 ≤ 4
    have h1 := stringCC_and2_le_one
    nlinarith
  · intro h
    change (stringCC [false, true, true]) ^ 2 ≤ 3 at h
    have hcc : stringCC [false, true, true] = stringCC [false, true, true, false] := by
      simp only [stringCC_eq_complexity]
      rw [← padFunction_xor2_3, ← padFunction_xor2]
      rfl
    have hge := two_le_stringCC_xor2
    rw [hcc] at h
    nlinarith

/-! ### Non-degenerate witnesses for `TimeReduction`, `IsNatural`, `RandTimeReduction`,
`NaturalRandReduction` -/

/-- Non-degenerate witness of `IsTimeReduction` (from Proposition 2.2). -/
theorem witness_time_reduction :
    IsTimeReduction (fun n => (Nat.clog 2 (n + 2)) ^ 2) MCSPUnary MCSPBinary :=
  proposition_2_2_encoding_equivalence.1

/-- Non-constant language accepting bitstrings whose first bit is `true`. -/
def firstBitLang : Language Bool :=
  {w : List Bool | w.head? = some true}

@[instance_reducible]
private def fintype_localOut : Fintype LocalOut :=
  ⟨{.bit false, .bit true, .oob}, fun o => by
    rcases o with b | _
    · cases b <;> simp
    · simp⟩

private def scanFirstBitState : Type :=
  (Fin 4 × Bool × Bool × Bool × Bool) ⊕ LocalOut

private instance : DecidableEq scanFirstBitState := by
  unfold scanFirstBitState; infer_instance

private instance : Fintype scanFirstBitState := by
  let _ := fintype_localOut
  unfold scanFirstBitState; infer_instance

private def scanFirstBitRATM : RATM 1 scanFirstBitState where
  start := .inl (0, false, false, false, false)
  halt
    | .inl _ => none
    | .inr o => some o
  wantsQuery
    | .inl _ => true
    | .inr _ => false
  trans s syms _ qbit :=
    match s with
    | .inr o => (.inr o, syms, fun _ => .stay, .hold)
    | .inl (pos, b0, b1, b2, hi) =>
      match syms 0 with
      | none =>
        let x0 := qbit == some true
        let idx := b0.toNat + 2 * b1.toNat + 4 * b2.toNat
        let out : LocalOut :=
          if !hi && idx < 5 then
            .bit (if x0 then ([false, false, false, true, false]).getD idx false
                  else ([false, true, true, false, false]).getD idx false)
          else .oob
        (.inr out, syms, fun _ => .stay, .hold)
      | some bit =>
        let s' : Fin 4 × Bool × Bool × Bool × Bool :=
          if pos.val = 0 then (1, bit, b1, b2, hi)
          else if pos.val = 1 then (2, b0, bit, b2, hi)
          else if pos.val = 2 then (3, b0, b1, bit, hi)
          else (3, b0, b1, b2, hi || bit)
        (.inl s', syms, fun _ => .right, .hold)

private theorem scanFirstBitRATM_step_some (x : List Bool) (cfg : RATM.Cfg 1 scanFirstBitState)
    (pos : Fin 4) (b0 b1 b2 hi bit : Bool)
    (hst : cfg.state = .inl (pos, b0, b1, b2, hi))
    (hread : cfg.tapes 0 (cfg.heads 0) = some bit) :
    let s' : Fin 4 × Bool × Bool × Bool × Bool :=
      if pos.val = 0 then (1, bit, b1, b2, hi)
      else if pos.val = 1 then (2, b0, bit, b2, hi)
      else if pos.val = 2 then (3, b0, b1, bit, hi)
      else (3, b0, b1, b2, hi || bit)
    scanFirstBitRATM.step (listOracle x) cfg =
      { state := .inl s'
        tapes := fun j z => if z = cfg.heads j then cfg.tapes j (cfg.heads j) else cfg.tapes j z
        heads := fun j => moveHead (cfg.heads j) .right
        addr := applyAddrOp .hold cfg.addr } := by
  rcases cfg with ⟨st, tapes, heads, addr⟩
  dsimp only at hst hread
  subst hst
  simp [RATM.step_of_not_halt, scanFirstBitRATM, hread]

private theorem scanFirstBitRATM_step_none (x : List Bool) (cfg : RATM.Cfg 1 scanFirstBitState)
    (pos : Fin 4) (b0 b1 b2 hi : Bool)
    (hst : cfg.state = .inl (pos, b0, b1, b2, hi))
    (hblank : cfg.tapes 0 (cfg.heads 0) = none) (haddr : cfg.addr = []) :
    let x0 := listOracle x 0 == some true
    let idx := b0.toNat + 2 * b1.toNat + 4 * b2.toNat
    let out : LocalOut :=
      if !hi && idx < 5 then
        .bit (if x0 then ([false, false, false, true, false]).getD idx false
              else ([false, true, true, false, false]).getD idx false)
      else .oob
    scanFirstBitRATM.halt (scanFirstBitRATM.step (listOracle x) cfg).state = some out := by
  rcases cfg with ⟨st, tapes, heads, addr⟩
  dsimp only at hst hblank haddr
  subst hst haddr
  simp [RATM.step_of_not_halt, scanFirstBitRATM, hblank]

private theorem scanFirstBitRATM_run (x : List Bool) (w i : ℕ) (hi_lt : i < 2 ^ w)
    {T : ℕ} (hT : w + 1 ≤ T) :
    scanFirstBitRATM.halt (scanFirstBitRATM.run (listOracle x) (fixedBits w i) T).state =
      some (if i < 5 then
        .bit (if x.head? = some true then ([false, false, false, true, false]).getD i false
              else ([false, true, true, false, false]).getD i false)
      else .oob) := by
  let hiFlag (k : ℕ) : Bool := (List.range k).any fun j => decide (3 ≤ j) && i.testBit j
  have hinv : ∀ k ≤ w,
      let cfg := scanFirstBitRATM.run (listOracle x) (fixedBits w i) k
      cfg.heads 0 = (k : ℤ) ∧
      cfg.addr = [] ∧
      (∀ z : ℤ, cfg.tapes 0 z =
        if 0 ≤ z then (fixedBits w i)[z.toNat]? else none) ∧
      cfg.state = .inl (
        (if k = 0 then 0 else if k = 1 then 1 else if k = 2 then 2 else 3),
        (if 0 < k then i.testBit 0 else false),
        (if 1 < k then i.testBit 1 else false),
        (if 2 < k then i.testBit 2 else false),
        hiFlag k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨rfl, rfl, fun z => by simp [RATM.run_eq_runFrom], rfl⟩
    | succ k ih =>
      intro hk
      have hk_lt : k < w := by omega
      obtain ⟨hh, ha, ht, hst⟩ := ih (by omega)
      have hstep_eq : scanFirstBitRATM.run (listOracle x) (fixedBits w i) (k + 1) =
          scanFirstBitRATM.step (listOracle x)
            (scanFirstBitRATM.run (listOracle x) (fixedBits w i) k) := by
        rw [RATM.run_eq_runFrom, RATM.runFrom_add]; rfl
      have hread : (scanFirstBitRATM.run (listOracle x) (fixedBits w i) k).tapes 0
          ((scanFirstBitRATM.run (listOracle x) (fixedBits w i) k).heads 0) =
            some (i.testBit k) := by
        rw [hh, ht]
        simp [hk_lt]
      rw [hstep_eq, scanFirstBitRATM_step_some x _ _ _ _ _ _ _ hst hread]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [moveHead_right, hh]; omega
      · simp only [applyAddrOp_hold, ha]
      · intro z
        dsimp only
        by_cases hz : z = (scanFirstBitRATM.run (listOracle x) (fixedBits w i) k).heads 0
        · simp only [hz, ↓reduceIte]; exact ht _
        · simp only [hz, ↓reduceIte]; exact ht z
      · rcases k with _ | _ | _ | k
        · simp [hiFlag, List.range_succ]; rfl
        · simp [hiFlag, List.range_succ]; rfl
        · simp [hiFlag, List.range_succ]; rfl
        · have hflag : hiFlag (k + 1 + 1 + 1 + 1) =
              (hiFlag (k + 1 + 1 + 1) || i.testBit (k + 1 + 1 + 1)) := by
            dsimp only [hiFlag]
            rw [List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
            simp
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            show ¬ (k + 1 + 1 + 1 = 1) by omega, show ¬ (k + 1 + 1 + 1 = 2) by omega,
            show ¬ (k + 1 + 1 + 1 + 1 = 1) by omega, show ¬ (k + 1 + 1 + 1 + 1 = 2) by omega,
            show 0 < k + 1 + 1 + 1 by omega, show 1 < k + 1 + 1 + 1 by omega,
            show 2 < k + 1 + 1 + 1 by omega, show 0 < k + 1 + 1 + 1 + 1 by omega,
            show 1 < k + 1 + 1 + 1 + 1 by omega, show 2 < k + 1 + 1 + 1 + 1 by omega,
            hflag]
          rfl
  obtain ⟨hh, ha, ht, hst⟩ := hinv w le_rfl
  have hstep1 : scanFirstBitRATM.run (listOracle x) (fixedBits w i) (w + 1) =
      scanFirstBitRATM.step (listOracle x)
        (scanFirstBitRATM.run (listOracle x) (fixedBits w i) w) := by
    rw [RATM.run_eq_runFrom, RATM.runFrom_add]; rfl
  have hblank : (scanFirstBitRATM.run (listOracle x) (fixedBits w i) w).tapes 0
      ((scanFirstBitRATM.run (listOracle x) (fixedBits w i) w).heads 0) = none := by
    rw [hh, ht]
    simp
  have hval_small (hi8 : i < 8) :
      (if 0 < w then i.testBit 0 else false).toNat +
        2 * (if 1 < w then i.testBit 1 else false).toNat +
        4 * (if 2 < w then i.testBit 2 else false).toNat = i := by
    have hlt0 : ¬ (0 < w) → i.testBit 0 = false := fun h => by
      have hw0 : w = 0 := by omega
      subst hw0
      have hi0 : i = 0 := by omega
      subst hi0
      rfl
    have hlt1 : ¬ (1 < w) → i.testBit 1 = false := fun h => by
      have : w ≤ 1 := by omega
      have : i < 2 := hi_lt.trans_le (Nat.pow_le_pow_right (by norm_num) this)
      interval_cases i <;> decide
    have hlt2 : ¬ (2 < w) → i.testBit 2 = false := fun h => by
      have : w ≤ 2 := by omega
      have : i < 4 := hi_lt.trans_le (Nat.pow_le_pow_right (by norm_num) this)
      interval_cases i <;> decide
    have he0 : (if 0 < w then i.testBit 0 else false) = i.testBit 0 := by
      split_ifs with h <;> [rfl; exact (hlt0 h).symm]
    have he1 : (if 1 < w then i.testBit 1 else false) = i.testBit 1 := by
      split_ifs with h <;> [rfl; exact (hlt1 h).symm]
    have he2 : (if 2 < w then i.testBit 2 else false) = i.testBit 2 := by
      split_ifs with h <;> [rfl; exact (hlt2 h).symm]
    rw [he0, he1, he2]
    interval_cases i <;> decide
  have hhalt_w1 :
      scanFirstBitRATM.halt (scanFirstBitRATM.run (listOracle x) (fixedBits w i) (w + 1)).state =
        some (if i < 5 then
          .bit (if x.head? = some true then ([false, false, false, true, false]).getD i false
                else ([false, true, true, false, false]).getD i false)
        else .oob) := by
    rw [hstep1, scanFirstBitRATM_step_none x _ _ _ _ _ _ hst hblank ha]
    have hx0 : (listOracle x 0 == some true) = decide (x.head? = some true) := by
      cases x with
      | nil => rfl
      | cons b bs => cases b <;> rfl
    rw [hx0]
    by_cases hi5 : i < 5
    · have hno : hiFlag w = false := by
        simp only [hiFlag, List.any_eq_false, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq, not_and]
        intro j _ hj3 htb
        have h1 : 2 ^ j ≤ i := by
          by_contra hlt
          have hdiv : i / 2 ^ j = 0 := Nat.div_eq_of_lt (by omega)
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv] at htb
        have h2 : 8 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) hj3
        omega
      rw [hno, Bool.not_false, Bool.true_and, hval_small (by omega)]
      simp only [hi5, decide_true, ↓reduceIte, decide_eq_true_eq]
    · by_cases hi8 : i < 8
      · have hno : hiFlag w = false := by
          simp only [hiFlag, List.any_eq_false, List.mem_range, Bool.and_eq_true,
            decide_eq_true_eq, not_and]
          intro j _ hj3 htb
          have h1 : 2 ^ j ≤ i := by
            by_contra hlt
            have hdiv : i / 2 ^ j = 0 := Nat.div_eq_of_lt (by omega)
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv] at htb
          have h2 : 8 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) hj3
          omega
        rw [hno, Bool.not_false, Bool.true_and, hval_small hi8]
        simp only [hi5, decide_false, Bool.false_eq_true, ↓reduceIte]
      · have hex : hiFlag w = true := by
          simp only [hiFlag, List.any_eq_true, List.mem_range, Bool.and_eq_true,
            decide_eq_true_eq]
          have htb_log : i.testBit (Nat.log 2 i) = true := by
            have hlo : 2 ^ Nat.log 2 i ≤ i := Nat.pow_log_le_self 2 (by omega)
            have hhi : i < 2 ^ (Nat.log 2 i + 1) := Nat.lt_pow_succ_log_self (by decide) i
            rw [Nat.pow_succ] at hhi
            have hdiv : i / 2 ^ Nat.log 2 i = 1 :=
              (Nat.div_eq_iff (Nat.pow_pos (by decide))).2 ⟨by omega, by omega⟩
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
          refine ⟨Nat.log 2 i, ?_, (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by omega),
            htb_log⟩
          by_contra hge
          have hle : i < 2 ^ Nat.log 2 i :=
            hi_lt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
          have := Nat.pow_log_le_self 2 (by omega : i ≠ 0)
          omega
        rw [hex, Bool.not_true, Bool.false_and]
        simp only [hi5, Bool.false_eq_true, ↓reduceIte]
  rw [show T = (w + 1) + (T - (w + 1)) by omega, RATM.run_eq_runFrom, RATM.runFrom_add]
  rw [RATM.run_eq_runFrom] at hhalt_w1
  rw [scanFirstBitRATM.runFrom_of_halt _ hhalt_w1]
  exact hhalt_w1

/-- Non-degenerate joint witness for `TimeReduction`, `TimeReduction.IsNatural`,
`RandTimeReduction`, and `NaturalRandReduction` on the non-constant language `firstBitLang`. -/
theorem witness_natural_and_rand_reductions :
    ([true, false] ∈ firstBitLang ∧ [false, true] ∉ firstBitLang) ∧
    (∃ R : TimeReduction (fun n => indexWidth 5 n) firstBitLang MCSPUnary, R.IsNatural) ∧
    IsRandTimeReduction (fun n => indexWidth 5 n) firstBitLang MCSPUnary ∧
    Nonempty (NaturalRandReduction (fun n => indexWidth 5 n) firstBitLang) := by
  have hyn := witness_mcsp_encodings.1
  have hout (x : List Bool) :
      scanFirstBitRATM.outputWord (listOracle x) [] (indexWidth 5 x.length)
        (1 * indexWidth 5 x.length + 1) 5 =
      if x.head? = some true then [false, false, false, true, false]
      else [false, true, true, false, false] := by
    apply List.ext_getElem
    · split_ifs <;> simp
    · intro i hi1 _
      have hi5 : i < 5 := by simpa using hi1
      have hiw : i < 2 ^ indexWidth 5 x.length :=
        lt_of_lt_of_le (by omega : i < x.length ^ 5 + 5)
          (le_two_pow_indexWidth (show 1 ≤ 5 by omega)).le
      have hrun := scanFirstBitRATM_run x (indexWidth 5 x.length) i hiw
        (T := 1 * indexWidth 5 x.length + 1) (by omega)
      simp only [RATM.outputWord_eq_ofFn, List.nil_append, List.getElem_ofFn, hrun, hi5, ↓reduceIte]
      split_ifs <;> exact List.getD_eq_getElem _ _ (by simp; omega)
  have hmem (x : List Bool) :
      x ∈ firstBitLang ↔
        scanFirstBitRATM.outputWord (listOracle x) [] (indexWidth 5 x.length)
          (1 * indexWidth 5 x.length + 1) 5 ∈ MCSPUnary := by
    rw [hout x]
    change x.head? = some true ↔ _
    by_cases h : x.head? = some true
    · simp [h, hyn.1]
    · simp [h, hyn.2]
  have hhalts (x : List Bool) (i : ℕ) (hi : i < 2 ^ indexWidth 5 x.length) :
      let T := 1 * indexWidth 5 x.length + 1
      let st := (scanFirstBitRATM.run (listOracle x) (fixedBits (indexWidth 5 x.length) i) T).state
      if i < 5 then ∃ b, scanFirstBitRATM.halt st = some (.bit b)
      else scanFirstBitRATM.halt st = some .oob := by
    have hrun := scanFirstBitRATM_run x (indexWidth 5 x.length) i hi
      (T := 1 * indexWidth 5 x.length + 1) (by omega)
    dsimp only
    rw [hrun]
    by_cases hi5 : i < 5
    · simp only [hi5, ↓reduceIte]; exact ⟨_, rfl⟩
    · simp only [hi5, ↓reduceIte]
  let R : TimeReduction (fun n => indexWidth 5 n) firstBitLang MCSPUnary :=
    { tapes := 1
      State := scanFirstBitState
      machine := scanFirstBitRATM
      polyExp := 5
      polyExp_pos := by omega
      timeConst := 1
      outLen := fun _ => 5
      outLen_le := fun _ => by omega
      halts_spec := hhalts
      mem_iff := hmem }
  let Rrand : RandTimeReduction (fun n => indexWidth 5 n) firstBitLang MCSPUnary :=
    { tapes := 1
      State := scanFirstBitState
      machine := scanFirstBitRATM
      polyExp := 5
      polyExp_pos := by omega
      timeConst := 1
      errProb := 0
      errProb_nonneg := le_rfl
      errProb_lt := by norm_num
      randBits := fun _ => 0
      randBits_le := fun _ => by omega
      outLen := fun _ => 5
      outLen_le := fun _ => by omega
      halts_spec := fun x r i hi => by
        have hr : List.ofFn r = [] := List.eq_nil_of_length_eq_zero (by simp)
        simpa [hr] using hhalts x i hi
      complete := fun x hx => by
        have hset : {r : BitString 0 |
            scanFirstBitRATM.outputWord (listOracle x) (List.ofFn r) (indexWidth 5 x.length)
              (1 * indexWidth 5 x.length + 1) 5 ∈ MCSPUnary} = Set.univ := by
          ext r
          have hr : List.ofFn r = [] := List.eq_nil_of_length_eq_zero (by simp)
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          rw [hr, ← hmem x]
          exact hx
        rw [hset, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
        norm_num
      sound := fun x hx => by
        have hset : {r : BitString 0 |
            scanFirstBitRATM.outputWord (listOracle x) (List.ofFn r) (indexWidth 5 x.length)
              (1 * indexWidth 5 x.length + 1) 5 ∈ MCSPUnary} = ∅ := by
          ext r
          have hr : List.ofFn r = [] := List.eq_nil_of_length_eq_zero (by simp)
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rw [hr, ← hmem x]
          exact hx
        rw [hset, Set.ncard_empty]
        norm_num }
  let Rnat : NaturalRandReduction (fun n => indexWidth 5 n) firstBitLang :=
    { tapes := 1
      State := scanFirstBitState
      machine := scanFirstBitRATM
      polyExp := 5
      polyExp_pos := by omega
      timeConst := 1
      errProb := 0
      errProb_nonneg := le_rfl
      errProb_lt := by norm_num
      randBits := fun _ => 0
      randBits_le := fun _ => by omega
      fixedLen := fun _ => 5
      fixedLen_le := fun _ => by omega
      halts_spec := fun x r i hi => by
        have hr : List.ofFn r = [] := List.eq_nil_of_length_eq_zero (by simp)
        have hrun := scanFirstBitRATM_run x (indexWidth 5 x.length) i hi
          (T := 1 * indexWidth 5 x.length + 1) (by omega)
        dsimp only
        rw [hr, List.nil_append, hrun]
        rfl
      complete := Rrand.complete
      sound := Rrand.sound }
  exact ⟨⟨rfl, fun h => Bool.noConfusion (Option.some.inj h)⟩,
    ⟨R, ⟨fun _ => 5, fun _ => rfl⟩⟩, ⟨Rrand⟩, ⟨Rnat⟩⟩

/-! ### Non-degenerate witnesses for `IOSize`, `PUniformAC0Reducible`, `PUniformNC0Reducible`,
`LogTimeUniformAC0Reducible` -/

/-- Non-degenerate membership and non-membership witnesses for `IOSize`. -/
theorem witness_ioSize :
    firstBitLang ∈ IOSize (fun _ => 1) ∧ PARITY ∉ IOSize (fun _ => 0) := by
  constructor
  · refine Filter.Eventually.frequently (Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
    let C : Circuit signature n 1 := Circuit.wiring signature (fun _ => ⟨0, hn⟩)
    refine complexity_le_iff.2 ⟨C, Circuit.computes_single_iff.2 fun x => ?_, by simp [C]⟩
    have hhead : (List.ofFn x).head? = some (x ⟨0, hn⟩) := by
      simp [List.head?_eq_getElem?, show 0 < n by omega]
    have hslice : firstBitLang.slice n x = x ⟨0, hn⟩ := by
      rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
      change (List.ofFn x).head? = some true ↔ x ⟨0, hn⟩ = true
      rw [hhead]
      simp
    rw [hslice]; simp [C, Circuit.eval_wiring]
  · rw [notMem_IOSize_iff]
    refine Filter.eventually_atTop.2 ⟨2, fun n hn => ?_⟩
    by_contra hle
    push Not at hle
    obtain ⟨C, hcomp, hsz⟩ := complexity_le_iff.1 hle
    have h0 : C.size = 0 := Nat.le_zero.1 hsz
    cases hout : C.outputs 0 with
    | gate k => exact absurd k.isLt (by omega)
    | input i =>
      let j : Fin n := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hji : j ≠ i := by
        intro h; simp only [j] at h
        split_ifs at h with hi0
        · simp only [Fin.ext_iff] at h; omega
        · simp only [Fin.ext_iff] at h; omega
      let x2 : BitString n := fun k => decide (k = i ∨ k = j)
      have hx2_ev := Circuit.computes_single_iff.1 hcomp x2
      simp only [Circuit.eval, Function.comp_apply, hout, Program.trace_input,
        x2, true_or, decide_true] at hx2_ev
      have hpar2 : PARITY.slice n x2 = false := by
        have hslice : PARITY.slice n x2 = Cslib.parity n x2 :=
          congrFun (Language.slice_ofSlices Cslib.parity n) x2
        rw [hslice]
        have hcard : (Finset.univ.filter fun k : Fin n => x2 k = true) = {i, j} := by
          ext k; simp [x2]
        change decide ((Finset.univ.filter fun k : Fin n => x2 k = true).card % 2 = 1) = false
        rw [hcard, Finset.card_pair hji.symm]
        decide
      rw [hpar2] at hx2_ev
      exact Bool.noConfusion hx2_ev

/-- Non-degenerate witness for `PUniformNC0Reducible`, `PUniformAC0Reducible`, and
`LogTimeUniformAC0Reducible` (identity reduction on `firstBitLang`). -/
theorem witness_uniform_ac0_nc0_reducible :
    PUniformNC0Reducible encBits encBits firstBitLang firstBitLang ∧
    PUniformAC0Reducible encBits encBits firstBitLang firstBitLang ∧
    LogTimeUniformAC0Reducible encBits encBits firstBitLang firstBitLang := by
  let C (n : ℕ) : Circuit Unbounded.signature n n := Circuit.wiring Unbounded.signature id
  have hC_code (n : ℕ) : encodeUnboundedCircuit (C n) = ((n, n), ([], List.range n)) := by
    simp only [encodeUnboundedCircuit_eq, C, Circuit.code, Circuit.wiring, Program.code_empty]
    congr 2
    apply List.ext_getElem (by simp)
    intro i hi _
    simp [Wire.toNat_input]
  have hC_pt : ComputableInPolyTime (fun n => encodeUnboundedCircuit (C n)) encUnary
      encAC0Circuit := by
    have hbase : ComputableInPolyTime
        (fun n : ℕ => ((n, n), (([] : List (Unbounded.Op × List ℕ)), List.range n)))
        encUnary encAC0Circuit := by
      have hnat : ComputableInPolyTime (fun n : ℕ => n) encUnary encNat :=
        ComputableInPolyTime.unary_to_binary
      have hrange : ComputableInPolyTime List.range encUnary (encList encNat) :=
        (ComputableInPolyTime.mapWithInput ComputableInPolyTime.range
          (f := fun (_ : ℕ) (k : ℕ) => k)
          (ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.snd encUnary encUnary))).of_enc_eq fun n => by simp
      exact (hnat.prod hnat).prod ((ComputableInPolyTime.const []).prod hrange)
    exact hbase.of_enc_eq fun n => by rw [hC_code n]
  have hC_mem (a : List Bool) :
      a ∈ firstBitLang ↔
        List.ofFn ((C (encBits a).length).eval Unbounded.interpretation
          (BitString.ofList (encBits a).length (encBits a))) ∈ encBits '' firstBitLang := by
    have hev : List.ofFn ((C a.length).eval Unbounded.interpretation
        (BitString.ofList a.length a)) = a := by
      apply List.ext_getElem (by simp)
      intro i hi _
      have hi' : i < a.length := by simpa using hi
      simp [C, Circuit.eval_wiring, BitString.ofList, List.getElem?_eq_getElem hi']
    simp only [encBits_apply, hev]
    exact ⟨fun h => ⟨a, h, rfl⟩, fun ⟨b, hb, hba⟩ => hba ▸ hb⟩
  have hNC0 : PUniformNC0Reducible encBits encBits firstBitLang firstBitLang := by
    refine ⟨0, id, C, Polynomial.X, hC_pt, fun n => ?_, hC_mem⟩
    exact ⟨by simp [C], Circuit.fanInAtMost_wiring id 2, by simp [C], by simp⟩
  have hAC0 : PUniformAC0Reducible encBits encBits firstBitLang firstBitLang := by
    refine ⟨0, id, C, Polynomial.X, hC_pt, fun n => ?_, hC_mem⟩
    exact ⟨by simp [C], by simp [C], by simp⟩
  have hLT : LogTimeUniformAC0Reducible encBits encBits firstBitLang firstBitLang := by
    refine ⟨0, 1, id, id, fun _ _ _ => LayerGateKind.input, fun _ _ _ _ => false,
      fun n => ⟨by dsimp only [id]; rw [pow_one]; omega, le_rfl⟩,
      ComputableInPolyTime.id', ComputableInPolyTime.id',
      ComputableInPolyTime.const LayerGateKind.input, ComputableInPolyTime.const false,
      fun a => ?_⟩
    have hev : List.ofFn (fun i : Fin a.length =>
        evalLayeredDC (fun _ _ => LayerGateKind.input) (fun _ _ _ => false)
          a.length a 0 i.val) = a := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp [evalLayeredDC_zero]
    dsimp only [id]
    simp only [encBits_apply, hev]
    exact ⟨fun h => ⟨a, h, rfl⟩, fun ⟨b, hb, hba⟩ => hba ▸ hb⟩
  exact ⟨hNC0, hAC0, hLT⟩

/-! ### Non-degenerate witnesses for `NMCSP`, `NMCSPDepthTwo`, `MATIME`, `MAEXP` -/

/-- Non-degenerate YES and NO witnesses for `NMCSP`, `NMCSPDepthTwo`, `HasNondetCircuitSize`, and
`HasNondetDepthTwoSize`. -/
theorem witness_nmcsp :
    (⟨2, MCSP.truthTable 2 (fun x => x 0 && x 1), 1⟩ : MCSP.Instance) ∈ NMCSP ∧
    (⟨2, MCSP.truthTable 2 (fun x => x 0 != x 1), 0⟩ : MCSP.Instance) ∉ NMCSP ∧
    (⟨2, MCSP.truthTable 2 (fun x => x 0 && x 1), 13⟩ : MCSP.Instance) ∈ NMCSPDepthTwo ∧
    (⟨2, MCSP.truthTable 2 (fun x => x 0 != x 1), 0⟩ : MCSP.Instance) ∉ NMCSPDepthTwo := by
  have hcc_and : complexity interpretation (single fun x : BitString 2 => x 0 && x 1) ≤ 1 := by
    refine complexity_le_iff.2 ⟨Circuit.oneGate .and id, Circuit.computes_single_iff.2 fun x => ?_,
      by simp⟩
    simp [Circuit.eval_oneGate, interpretation]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_NMCSP_iff]
    exact hasNondetCircuitSize_of_complexity_le (by simpa [MCSP.Instance.function] using hcc_and)
  · rw [mem_NMCSP_iff]
    rintro ⟨m, C, hm, hsz, hev⟩
    have hm0 : m = 0 := Nat.le_zero.1 hm
    subst hm0
    have hg0 : C.size = 0 := Nat.le_zero.1 hsz
    cases hout : C.outputs 0 with
    | gate k => exact absurd k.isLt (by omega)
    | input i =>
      fin_cases i
      · have h1 := (hev (fun j : Fin 2 => if j.val = 0 then false else true)).1 (by decide)
        obtain ⟨y, hy⟩ := h1
        simp [Circuit.eval, hout, Fin.append, Fin.addCases] at hy
      · have h1 := (hev (fun j : Fin 2 => if j.val = 0 then true else false)).1 (by decide)
        obtain ⟨y, hy⟩ := h1
        simp [Circuit.eval, hout, Fin.append, Fin.addCases] at hy
  · exact hasNondetDepthTwoSize_of_complexity_le (s := 1)
      (by simpa [MCSP.Instance.function] using hcc_and)
  · rintro ⟨m, C, hm, _, hsz, hev⟩
    have hm0 : m = 0 := Nat.le_zero.1 hm
    subst hm0
    have hg0 : C.size = 0 := Nat.le_zero.1 hsz
    cases hout : C.outputs 0 with
    | gate k => exact absurd k.isLt (by omega)
    | input i =>
      fin_cases i
      · have h1 := (hev (fun j : Fin 2 => if j.val = 0 then false else true)).1 (by decide)
        obtain ⟨y, hy⟩ := h1
        simp [Circuit.eval, hout, Fin.append, Fin.addCases] at hy
      · have h1 := (hev (fun j : Fin 2 => if j.val = 0 then true else false)).1 (by decide)
        obtain ⟨y, hy⟩ := h1
        simp [Circuit.eval, hout, Fin.append, Fin.addCases] at hy

/-- Non-degenerate witness for `MATIME` and `MAEXP` (`PARITY ∈ MAEXP encBits`). -/
theorem witness_maexp :
    (PARITY : Set (List Bool)) ∈ MAEXP encBits :=
  EXP_subset_MAEXP encBits (P_subset_EXP PARITY_mem_P)

/-- Non-degenerate joint-hypothesis witness for Proposition 3.1 (`proposition_3_1_log_sq`) and
Proposition 3.4 (`proposition_3_4_uniform_zero_insertion`). -/
theorem witness_zero_insertion :
    insertZerosAt [true, false, true] [1, 3] 0 = true ∧
    insertZerosAt [true, false, true] [1, 3] 1 = false ∧
    unifZeroInsert [true, false] 1 1 = [false, true, false, false] := by
  decide

end Papers.toc_v013a004
