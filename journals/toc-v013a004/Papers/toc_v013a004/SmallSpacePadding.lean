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
public import CslibFrontier.Computability.MCSP.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelAppend
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small-Space Exponential Padding and Composition Helpers

This module constructs small-space query machines and `ComputableInTimeAndSpace.comp_space`
composition wrappers for exponentially padded inputs `frame x ++ 1^{2^{f |x|}}`, used to prove
Corollary 4.2 and Theorem 1.7 in `Papers.«toc-v013a004».LogSpaceHardness`.

## Main results

* `Papers.«toc-v013a004».logSpace_mcsp_fields`: logspace projection of `MCSP` table, arity, and
  threshold fields.
* `Papers.«toc-v013a004».computableInLogSpace_bitsGetD`: logspace bit indexing with unary index.
* `Papers.«toc-v013a004».exists_polySpace_from_pad_logSpace`: composing exponential padding with a
  logspace function in polynomial space.
* `Papers.«toc-v013a004».exists_polySpace_from_padPair_logSpace`: composing exponential padding
  paired with a binary index with a logspace function in polynomial space.
* `Papers.«toc-v013a004».exists_polySpace_from_padWithUnary_logSpace`: composing exponential
  padding paired with a polynomial-time unary bound with a logspace function in polynomial space.
* `Papers.«toc-v013a004».computableInPolyTime_lowBits`: polynomial-time low-bit extraction.
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.MCSP
open Turing Turing.MultiTapeTM

/-! ### Exponential-output polynomial-space padding machine -/

/-- State type for the small-space query machine transforming `(x, m)` in `encPair encBits encNat`
into `frame x ++ List.replicate m true` (`encBits`): `(phase, (pos, (pow2, val)))`. -/
private abbrev PadExpState : Type := (Fin 4 × ℕ) × (ℕ × ℕ)

private def encPadExpState : PadExpState ↪ List Bool :=
  encPair (encPair (Fin.valEmbedding.trans encNat) encNat) (encPair encNat encNat)

/-- Query machine outputting `frame x ++ List.replicate m true` on input
`frame x ++ encNat m` using space linear in `|x| + |encNat m|`. -/
private def padExpQM : QueryMachine PadExpState where
  init := ((0, 0), (1, 0))
  query s := s.1.2
  halted s := decide (s.1.1 = 3) && decide (s.2.2 = 0)
  emit p :=
    let s := p.1
    if s.1.1 = 0 ∨ s.1.1 = 1 then
      match p.2 with
      | some b => [b]
      | none => []
    else if s.1.1 = 3 && !decide (s.2.2 = 0) then [true]
    else []
  next p :=
    let s := p.1
    if s.1.1 = 0 then
      match p.2 with
      | some true => ((1, s.1.2 + 1), (1, 0))
      | _ => ((2, s.1.2 + 1), (1, 0))
    else if s.1.1 = 1 then
      ((0, s.1.2 + 1), (1, 0))
    else if s.1.1 = 2 then
      match p.2 with
      | none => ((3, 0), (0, s.2.2))
      | some false => ((2, s.1.2 + 1), (s.2.1 + s.2.1, s.2.2))
      | some true => ((2, s.1.2 + 1), (s.2.1 + s.2.1, s.2.2 + s.2.1))
    else
      ((3, 0), (0, s.2.2 - 1))
  finish _ := []

private theorem padExpQM_run_frame (x : List Bool) (tail : List Bool) (j : ℕ) (hj : j ≤ x.length) :
    padExpQM.run (frame x ++ tail) (2 * j) = ((0, 2 * j), (1, 0)) ∧
    (∀ t < 2 * j, padExpQM.halted (padExpQM.run (frame x ++ tail) t) = false) ∧
    ((List.range (2 * j)).map fun i =>
      padExpQM.emit (padExpQM.run (frame x ++ tail) i,
        padExpQM.read (frame x ++ tail) (padExpQM.run (frame x ++ tail) i))).flatten =
      (frame x).take (2 * j) := by
  induction j with
  | zero => simp [padExpQM, QueryMachine.run_zero]
  | succ r ih =>
    obtain ⟨hrun, hnh, hemit⟩ := ih (by omega)
    have hlt : r < x.length := by omega
    have hread0 : (frame x ++ tail)[2 * r]? = some true := by
      rw [List.getElem?_append_left (by rw [length_frame]; omega)]
      exact getElem?_frame_two_mul hlt
    have hread1 : (frame x ++ tail)[2 * r + 1]? = some x[r] := by
      rw [List.getElem?_append_left (by rw [length_frame]; omega),
        getElem?_frame_two_mul_add_one hlt,
        List.getElem?_eq_getElem hlt]
    have hstep1 : padExpQM.run (frame x ++ tail) (2 * r + 1) = ((1, 2 * r + 1), (1, 0)) := by
      rw [QueryMachine.run_succ, QueryMachine.step, hrun]
      simp [padExpQM, QueryMachine.read, hread0]
    have hstep2 : padExpQM.run (frame x ++ tail) (2 * r + 2) = ((0, 2 * r + 2), (1, 0)) := by
      rw [QueryMachine.run_succ, QueryMachine.step, hstep1]
      simp [padExpQM, QueryMachine.read, hread1]
    refine ⟨by simpa [Nat.mul_succ] using hstep2, ?_, ?_⟩
    · intro t ht
      by_cases ht1 : t < 2 * r
      · exact hnh t ht1
      · by_cases ht2 : t = 2 * r
        · subst ht2; rw [hrun]; simp [padExpQM]
        · have ht3 : t = 2 * r + 1 := by omega
          subst ht3; rw [hstep1]; simp [padExpQM]
    · have h2r2 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
      rw [h2r2, List.range_succ, List.range_succ, List.map_append, List.map_append,
        List.flatten_append, List.flatten_append, hemit]
      simp only [List.map_singleton, List.flatten_singleton, hrun, hstep1, QueryMachine.read]
      have he0 : padExpQM.emit (((0, 2 * r), (1, 0)), (frame x ++ tail)[2 * r]?) = [true] := by
        rw [hread0]; rfl
      have he1 : padExpQM.emit (((1, 2 * r + 1), (1, 0)), (frame x ++ tail)[2 * r + 1]?) =
          [x[r]] := by
        rw [hread1]; rfl
      dsimp only [padExpQM] at he0 he1 ⊢
      rw [he0, he1]
      have htake1 : (frame x).take (2 * r + 2) =
          (frame x).take (2 * r) ++ [true, x[r]] := by
        have hlen : 2 * r + 2 ≤ (frame x).length := by rw [length_frame]; omega
        apply List.ext_getElem
        · simp [List.length_take]; omega
        · intro idx hi1 hi2
          rw [List.getElem_take]
          by_cases hidx : idx < 2 * r
          · rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
          · rw [List.getElem_append_right (by simp [List.length_take]; omega)]
            have hlen0 : ((frame x).take (2 * r)).length = 2 * r := by
              rw [List.length_take, Nat.min_eq_left (by rw [length_frame]; omega)]
            simp only [hlen0]
            have hcases : idx = 2 * r ∨ idx = 2 * r + 1 := by
              simp only [List.length_take] at hi1; omega
            rcases hcases with rfl | rfl
            · have h1 := getElem?_frame_two_mul hlt
              rw [List.getElem?_eq_getElem (by rw [length_frame]; omega)] at h1
              simpa using Option.some.inj h1
            · have h1 := getElem?_frame_two_mul_add_one hlt
              rw [List.getElem?_eq_getElem (by rw [length_frame]; omega),
                List.getElem?_eq_getElem hlt] at h1
              simpa using Option.some.inj h1
      simpa [List.append_assoc] using htake1.symm

private theorem ofBits_append_singleton (bs : List Bool) (b : Bool) :
    ofBits (bs ++ [b]) = ofBits bs + b.toNat * 2 ^ bs.length := by
  induction bs with
  | nil => cases b <;> simp [ofBits, Nat.bit]
  | cons c tl ih =>
    simp only [List.cons_append, ofBits, List.foldr_cons, List.length_cons, pow_succ'] at ih ⊢
    rw [ih]
    cases c <;> simp [Nat.bit] <;> ring

private theorem padExpQM_run_bits (x : List Bool) (m : ℕ) (k : ℕ) (hk : k ≤ m.bits.length) :
    padExpQM.run (frame x ++ m.bits) (2 * x.length + 1 + k) =
      ((2, 2 * x.length + 1 + k), (2 ^ k, ofBits (m.bits.take k))) ∧
    (∀ t < 2 * x.length + 1 + k, padExpQM.halted (padExpQM.run (frame x ++ m.bits) t) = false) ∧
    ((List.range (2 * x.length + 1 + k)).map fun i =>
      padExpQM.emit (padExpQM.run (frame x ++ m.bits) i,
        padExpQM.read (frame x ++ m.bits) (padExpQM.run (frame x ++ m.bits) i))).flatten =
      frame x := by
  induction k with
  | zero =>
    obtain ⟨hrun, hnh, hemit⟩ := padExpQM_run_frame x m.bits x.length le_rfl
    have hterm : (frame x ++ m.bits)[2 * x.length]? = some false := by
      rw [List.getElem?_append_left (by rw [length_frame]; omega)]
      exact getElem?_frame_two_mul_length x
    have hstep : padExpQM.run (frame x ++ m.bits) (2 * x.length + 1) =
        ((2, 2 * x.length + 1), (1, 0)) := by
      rw [QueryMachine.run_succ, QueryMachine.step, hrun]
      simp [padExpQM, QueryMachine.read, hterm]
    refine ⟨by simpa [ofBits] using hstep, ?_, ?_⟩
    · intro t ht
      by_cases ht1 : t < 2 * x.length
      · exact hnh t ht1
      · have hteq : t = 2 * x.length := by omega
        subst hteq; rw [hrun]; simp [padExpQM]
    · rw [Nat.add_zero, List.range_succ, List.map_append, List.flatten_append, hemit]
      simp only [List.map_singleton, List.flatten_singleton, hrun, QueryMachine.read]
      have het : padExpQM.emit (((0, 2 * x.length), (1, 0)), (frame x ++ m.bits)[2 * x.length]?) =
          [false] := by
        rw [hterm]; rfl
      dsimp only [padExpQM] at het ⊢
      rw [het]
      have hlen0 : ((frame x).take (2 * x.length)).length = 2 * x.length := by
        rw [List.length_take, length_frame]; omega
      apply List.ext_getElem
      · rw [List.length_append, hlen0, List.length_singleton, length_frame]
      · intro idx hi1 hi2
        by_cases hidx : idx < 2 * x.length
        · rw [List.getElem_append_left (by omega), List.getElem_take]
        · have hidx_eq : idx = 2 * x.length := by rw [length_frame] at hi2; omega
          subst hidx_eq
          rw [List.getElem_append_right (by omega)]
          simp only [hlen0, Nat.sub_self, List.getElem_singleton]
          have h1 := getElem?_frame_two_mul_length x
          rw [List.getElem?_eq_getElem (by rw [length_frame]; omega)] at h1
          exact (Option.some.inj h1).symm
  | succ r ih =>
    obtain ⟨hrun, hnh, hemit⟩ := ih (by omega)
    have hlt : r < m.bits.length := by omega
    have hread : (frame x ++ m.bits)[2 * x.length + 1 + r]? = some m.bits[r] := by
      rw [List.getElem?_append_right (by rw [length_frame]; omega)]
      simp only [length_frame, Nat.add_sub_cancel_left]
      exact List.getElem?_eq_getElem hlt
    have hstep : padExpQM.run (frame x ++ m.bits) (2 * x.length + 1 + (r + 1)) =
        ((2, 2 * x.length + 1 + (r + 1)), (2 ^ (r + 1), ofBits (m.bits.take (r + 1)))) := by
      rw [show 2 * x.length + 1 + (r + 1) = (2 * x.length + 1 + r) + 1 by omega,
        QueryMachine.run_succ, QueryMachine.step, hrun]
      have htake_succ : m.bits.take (r + 1) = m.bits.take r ++ [m.bits[r]] :=
        List.take_succ_eq_append_getElem hlt
      have hlen_take : (m.bits.take r).length = r := by
        rw [List.length_take, Nat.min_eq_left (by omega)]
      rw [htake_succ, ofBits_append_singleton, hlen_take]
      cases hb : m.bits[r]
      · have hst : padExpQM.step (frame x ++ m.bits)
            ((2, 2 * x.length + 1 + r), (2 ^ r, ofBits (m.bits.take r))) =
            ((2, 2 * x.length + 1 + r + 1), (2 ^ r + 2 ^ r, ofBits (m.bits.take r))) := by
          simp [QueryMachine.step, QueryMachine.read, padExpQM, hread, hb]
        simpa [QueryMachine.step, pow_succ', two_mul, Nat.add_assoc] using hst
      · have hst : padExpQM.step (frame x ++ m.bits)
            ((2, 2 * x.length + 1 + r), (2 ^ r, ofBits (m.bits.take r))) =
            ((2, 2 * x.length + 1 + r + 1),
              (2 ^ r + 2 ^ r, ofBits (m.bits.take r) + 2 ^ r)) := by
          simp [QueryMachine.step, QueryMachine.read, padExpQM, hread, hb]
        simpa [QueryMachine.step, pow_succ', two_mul, Nat.add_assoc] using hst
    refine ⟨hstep, ?_, ?_⟩
    · intro t ht
      by_cases ht1 : t < 2 * x.length + 1 + r
      · exact hnh t ht1
      · have hteq : t = 2 * x.length + 1 + r := by omega
        subst hteq; rw [hrun]; simp [padExpQM]
    · rw [show 2 * x.length + 1 + (r + 1) = (2 * x.length + 1 + r) + 1 by omega,
        List.range_succ, List.map_append, List.flatten_append, hemit,
        List.map_singleton, List.flatten_singleton, hrun]
      have he2 : padExpQM.emit (((2, 2 * x.length + 1 + r), (2 ^ r, ofBits (m.bits.take r))),
          padExpQM.read (frame x ++ m.bits)
            ((2, 2 * x.length + 1 + r), (2 ^ r, ofBits (m.bits.take r)))) = [] := by
        simp [padExpQM]
      rw [he2, List.append_nil]

private theorem padExpQM_run_emit (x : List Bool) (m : ℕ) (j : ℕ) (hj : j ≤ m) :
    padExpQM.run (frame x ++ m.bits) (2 * x.length + 1 + m.bits.length + 1 + j) =
      ((3, 0), (0, m - j)) ∧
    (∀ t < 2 * x.length + 1 + m.bits.length + 1 + j,
      padExpQM.halted (padExpQM.run (frame x ++ m.bits) t) = false) ∧
    ((List.range (2 * x.length + 1 + m.bits.length + 1 + j)).map fun i =>
      padExpQM.emit (padExpQM.run (frame x ++ m.bits) i,
        padExpQM.read (frame x ++ m.bits) (padExpQM.run (frame x ++ m.bits) i))).flatten =
      frame x ++ List.replicate j true := by
  induction j with
  | zero =>
    obtain ⟨hrun, hnh, hemit⟩ := padExpQM_run_bits x m m.bits.length le_rfl
    have hnone : (frame x ++ m.bits)[2 * x.length + 1 + m.bits.length]? = none := by
      apply List.getElem?_eq_none
      simp [length_frame]
    have hof : ofBits (m.bits.take m.bits.length) = m := by
      rw [List.take_length]; exact Nat.foldr_bit_bits m
    have hstep : padExpQM.run (frame x ++ m.bits) (2 * x.length + 1 + m.bits.length + 1) =
        ((3, 0), (0, m)) := by
      rw [QueryMachine.run_succ, hrun]
      have hst : padExpQM.step (frame x ++ m.bits)
          ((2, 2 * x.length + 1 + m.bits.length),
            (2 ^ m.bits.length, ofBits (m.bits.take m.bits.length))) =
          ((3, 0), (0, ofBits (m.bits.take m.bits.length))) := by
        simp [QueryMachine.step, QueryMachine.read, padExpQM]
      rw [hst, hof]
    refine ⟨by simpa using hstep, ?_, ?_⟩
    · intro t ht
      by_cases ht1 : t < 2 * x.length + 1 + m.bits.length
      · exact hnh t ht1
      · have hteq : t = 2 * x.length + 1 + m.bits.length := by omega
        subst hteq; rw [hrun]; simp [padExpQM]
    · simp only [Nat.add_zero, List.replicate_zero, List.append_nil, List.range_succ,
        List.map_append, List.flatten_append, hemit, List.map_singleton, List.flatten_singleton,
        hrun]
      simp [padExpQM]
  | succ r ih =>
    obtain ⟨hrun, hnh, hemit⟩ := ih (by omega)
    have hne : m - r ≠ 0 := by omega
    have hstep : padExpQM.run (frame x ++ m.bits) (2 * x.length + 1 + m.bits.length + 1 + (r + 1)) =
        ((3, 0), (0, m - (r + 1))) := by
      rw [show 2 * x.length + 1 + m.bits.length + 1 + (r + 1) =
          (2 * x.length + 1 + m.bits.length + 1 + r) + 1 by omega,
        QueryMachine.run_succ, QueryMachine.step, hrun]
      simp [padExpQM, hne, Nat.sub_sub]
    refine ⟨hstep, ?_, ?_⟩
    · intro t ht
      by_cases ht1 : t < 2 * x.length + 1 + m.bits.length + 1 + r
      · exact hnh t ht1
      · have hteq : t = 2 * x.length + 1 + m.bits.length + 1 + r := by omega
        subst hteq; rw [hrun]; simp [padExpQM, hne]
    · rw [show 2 * x.length + 1 + m.bits.length + 1 + (r + 1) =
          (2 * x.length + 1 + m.bits.length + 1 + r) + 1 by omega,
        List.range_succ, List.map_append, List.flatten_append, hemit,
        List.map_singleton, List.flatten_singleton, hrun]
      simp [padExpQM, hne, List.replicate_succ', List.append_assoc]

private theorem exists_computableInTimeAndSpace_padExp :
    ∃ t c, ComputableInTimeAndSpace
      (fun p : List Bool × ℕ => frame p.1 ++ List.replicate p.2 true)
      (encPair encBits encNat) encBits t
      fun p => c * ((encPair encBits encNat p).length + 1) := by
  let encS := encPadExpState
  let B : PadExpState → ℕ := fun s => (encS s).length
  have hs1 : ComputableInSpace (fun s : PadExpState => s.1) encS
      (encPair (Fin.valEmbedding.trans encNat) encNat) B :=
    ComputableInSpace.fst (encPair (Fin.valEmbedding.trans encNat) encNat) (encPair encNat encNat)
  have hs2 : ComputableInSpace (fun s : PadExpState => s.2) encS (encPair encNat encNat) B :=
    ComputableInSpace.snd (encPair (Fin.valEmbedding.trans encNat) encNat) (encPair encNat encNat)
  have hquery : ComputableInSpace padExpQM.query encS encNat B :=
    ComputableInSpace.budget_comp_linear (g := Prod.snd)
      (ComputableInSpace.snd (Fin.valEmbedding.trans encNat) encNat) hs1
  have hhalted : ComputableInSpace padExpQM.halted encS encBool B := by
    have hph : ComputableInSpace (fun s : PadExpState => s.1.1.val) encS encNat B :=
      (ComputableInSpace.budget_comp_linear (ComputableInSpace.fst _ _) hs1).of_enc_eq fun _ => rfl
    have hval : ComputableInSpace (fun s : PadExpState => s.2.2) encS encNat B :=
      ComputableInSpace.budget_comp_linear (ComputableInSpace.snd _ _) hs2
    have h3 : ComputableInSpace (fun s : PadExpState => decide (s.1.1.val = 3)) encS encBool B :=
      ComputableInSpace.budget_natEq hph (ComputableInSpace.budget_const 3)
    have h0 : ComputableInSpace (fun s : PadExpState => decide (s.2.2 = 0)) encS encBool B :=
      ComputableInSpace.budget_natIsZero hval
    have hite := ComputableInSpace.budget_ite h3 h0 (ComputableInSpace.budget_const false)
    have hEq : (fun s : PadExpState =>
        if decide (s.1.1.val = 3) = true then decide (s.2.2 = 0) else false) = padExpQM.halted := by
      funext ⟨⟨ph, _⟩, _, _⟩; fin_cases ph <;> simp [padExpQM]
    exact hEq ▸ hite
  have hfinish : ComputableInSpace padExpQM.finish encS encBits B :=
    ComputableInSpace.budget_const []
  let encSR := QueryMachine.encStateRead encS
  let BSR : PadExpState × Option Bool → ℕ := fun p => (encSR p).length
  have hst : ComputableInSpace (fun p : PadExpState × Option Bool => p.1) encSR encS BSR :=
    (ComputableInSpace.fst encS (encOption encBool)).mono_le fun _ => le_rfl
  have hob : ComputableInSpace (fun p : PadExpState × Option Bool => p.2) encSR (encOption encBool)
      BSR :=
    (ComputableInSpace.snd encS (encOption encBool)).mono_le fun _ => le_rfl
  have hst1 : ComputableInSpace (fun p : PadExpState × Option Bool => p.1.1) encSR
      (encPair (Fin.valEmbedding.trans encNat) encNat) BSR :=
    ComputableInSpace.budget_comp_linear (ComputableInSpace.fst _ _) hst
  have hst2 : ComputableInSpace (fun p : PadExpState × Option Bool => p.1.2) encSR
      (encPair encNat encNat) BSR :=
    ComputableInSpace.budget_comp_linear (ComputableInSpace.snd _ _) hst
  have hph : ComputableInSpace (fun p : PadExpState × Option Bool => p.1.1.1.val)
      encSR encNat BSR :=
    (ComputableInSpace.budget_comp_linear (ComputableInSpace.fst _ _) hst1).of_enc_eq fun _ => rfl
  have hpos : ComputableInSpace (fun p : PadExpState × Option Bool => p.1.1.2) encSR encNat BSR :=
    ComputableInSpace.budget_comp_linear (ComputableInSpace.snd _ _) hst1
  have hpow2 : ComputableInSpace (fun p : PadExpState × Option Bool => p.1.2.1) encSR encNat BSR :=
    ComputableInSpace.budget_comp_linear (ComputableInSpace.fst _ _) hst2
  have hval : ComputableInSpace (fun p : PadExpState × Option Bool => p.1.2.2) encSR encNat BSR :=
    ComputableInSpace.budget_comp_linear (ComputableInSpace.snd _ _) hst2
  have hisSome : ComputableInSpace (fun p : PadExpState × Option Bool => p.2.isSome)
      encSR encBool BSR := ComputableInSpace.budget_optionIsSome hob
  have hbit : ComputableInSpace (fun p : PadExpState × Option Bool => p.2.getD false)
      encSR encBool BSR := ComputableInSpace.budget_optionGetD false hob
  have hemit : ComputableInSpace padExpQM.emit encSR encBits BSR := by
    have h01 := ComputableInSpace.budget_ite
      (ComputableInSpace.budget_natEq hph (ComputableInSpace.budget_const 0))
      (ComputableInSpace.budget_const true)
      (ComputableInSpace.budget_natEq hph (ComputableInSpace.budget_const 1))
    have hsomeBit : ComputableInSpace (fun p : PadExpState × Option Bool =>
        if p.2.isSome = true then
          if p.2.getD false = true then [true] else [false]
        else []) encSR encBits BSR :=
      ComputableInSpace.budget_ite hisSome
        (ComputableInSpace.budget_ite hbit (ComputableInSpace.budget_const [true])
          (ComputableInSpace.budget_const [false]))
        (ComputableInSpace.budget_const [])
    have h3nz : ComputableInSpace (fun p : PadExpState × Option Bool =>
        if decide (p.1.1.1.val = 3) = true then
          if decide (p.1.2.2 = 0) = true then [] else [true]
        else []) encSR encBits BSR :=
      ComputableInSpace.budget_ite
        (ComputableInSpace.budget_natEq hph (ComputableInSpace.budget_const 3))
        (ComputableInSpace.budget_ite (ComputableInSpace.budget_natIsZero hval)
          (ComputableInSpace.budget_const []) (ComputableInSpace.budget_const [true]))
        (ComputableInSpace.budget_const [])
    have hite := ComputableInSpace.budget_ite h01 hsomeBit h3nz
    have hEq : (fun p : PadExpState × Option Bool =>
        if (if decide (p.1.1.1.val = 0) = true then true else decide (p.1.1.1.val = 1)) = true then
          if p.2.isSome = true then
            if p.2.getD false = true then [true] else [false]
          else []
        else
          if decide (p.1.1.1.val = 3) = true then
            if decide (p.1.2.2 = 0) = true then [] else [true]
          else []) = padExpQM.emit := by
      funext ⟨⟨⟨ph, _⟩, _, _⟩, ob⟩
      fin_cases ph <;> cases ob <;> simp [padExpQM] <;> split_ifs <;> simp_all
    exact hEq ▸ hite
  have hnext : ComputableInSpace padExpQM.next encSR encS BSR := by
    have mkFin (c : Fin 4) : ComputableInSpace (fun _ : PadExpState × Option Bool => c)
        encSR (Fin.valEmbedding.trans encNat) BSR := ComputableInSpace.budget_const c
    have mkNat (c : ℕ) : ComputableInSpace (fun _ : PadExpState × Option Bool => c)
        encSR encNat BSR := ComputableInSpace.budget_const c
    have hpos1 := ComputableInSpace.budget_natSucc hpos
    have h2pow := ComputableInSpace.budget_natAdd hpow2 hpow2
    have hvalp := ComputableInSpace.budget_natAdd hval hpow2
    have hvalm := ComputableInSpace.budget_natPred hval
    have h0branch : ComputableInSpace (fun p : PadExpState × Option Bool =>
        if p.2.isSome then
          if p.2.getD false then ((1 : Fin 4), p.1.1.2 + 1) else ((2 : Fin 4), p.1.1.2 + 1)
        else ((2 : Fin 4), p.1.1.2 + 1))
        encSR (encPair (Fin.valEmbedding.trans encNat) encNat) BSR :=
      ComputableInSpace.budget_ite hisSome
        (ComputableInSpace.budget_ite hbit
          (ComputableInSpace.budget_prod (mkFin 1) hpos1)
          (ComputableInSpace.budget_prod (mkFin 2) hpos1))
        (ComputableInSpace.budget_prod (mkFin 2) hpos1)
    have hcase0 := ComputableInSpace.budget_prod h0branch
      (ComputableInSpace.budget_prod (mkNat 1) (mkNat 0))
    have hcase1 := ComputableInSpace.budget_prod
      (ComputableInSpace.budget_prod (mkFin 0) hpos1)
      (ComputableInSpace.budget_prod (mkNat 1) (mkNat 0))
    have hcase2 := ComputableInSpace.budget_ite hisSome
      (ComputableInSpace.budget_ite hbit
        (ComputableInSpace.budget_prod (ComputableInSpace.budget_prod (mkFin 2) hpos1)
          (ComputableInSpace.budget_prod h2pow hvalp))
        (ComputableInSpace.budget_prod (ComputableInSpace.budget_prod (mkFin 2) hpos1)
          (ComputableInSpace.budget_prod h2pow hval)))
      (ComputableInSpace.budget_prod
        (ComputableInSpace.budget_prod (mkFin 3) (mkNat 0))
        (ComputableInSpace.budget_prod (mkNat 0) hval))
    have hcase3 := ComputableInSpace.budget_prod
      (ComputableInSpace.budget_prod (mkFin 3) (mkNat 0))
      (ComputableInSpace.budget_prod (mkNat 0) hvalm)
    have hall := ComputableInSpace.budget_ite
      (ComputableInSpace.budget_natEq hph (ComputableInSpace.budget_const 0)) hcase0
      (ComputableInSpace.budget_ite
        (ComputableInSpace.budget_natEq hph (ComputableInSpace.budget_const 1)) hcase1
        (ComputableInSpace.budget_ite
          (ComputableInSpace.budget_natEq hph (ComputableInSpace.budget_const 2)) hcase2 hcase3))
    have hEq : (fun p : PadExpState × Option Bool =>
        if decide (p.1.1.1.val = 0) = true then
          (if p.2.isSome then
             if p.2.getD false then ((1 : Fin 4), p.1.1.2 + 1) else ((2 : Fin 4), p.1.1.2 + 1)
           else ((2 : Fin 4), p.1.1.2 + 1), (1, 0))
        else if decide (p.1.1.1.val = 1) = true then (((0 : Fin 4), p.1.1.2 + 1), (1, 0))
        else if decide (p.1.1.1.val = 2) = true then
          if p.2.isSome = true then
            if p.2.getD false = true then
              (((2 : Fin 4), p.1.1.2 + 1), (p.1.2.1 + p.1.2.1, p.1.2.2 + p.1.2.1))
            else (((2 : Fin 4), p.1.1.2 + 1), (p.1.2.1 + p.1.2.1, p.1.2.2))
          else (((3 : Fin 4), 0), (0, p.1.2.2))
        else (((3 : Fin 4), 0), (0, p.1.2.2 - 1))) = padExpQM.next := by
      funext ⟨⟨⟨ph, _⟩, _, _⟩, ob⟩
      fin_cases ph <;> cases ob with
      | none => simp [padExpQM]
      | some b => cases b <;> simp [padExpQM]
    exact hEq ▸ hall
  let time (p : List Bool × ℕ) : ℕ := 2 * p.1.length + 1 + p.2.bits.length + 1 + p.2
  refine padExpQM.computableInSpace (enc := encPair encBits encNat) (encOut := encBits)
    (encS := encS) hquery hnext hemit hhalted hfinish time ?_ ?_ ?_
    (fun p => (encPair encBits encNat p).length + 1) ?_ ?_
  · rintro ⟨x, m⟩
    have ⟨hr, _, _⟩ := padExpQM_run_emit x m m le_rfl
    simp only [encPair_apply, encBits_apply, encNat_apply, time]
    rw [hr]; simp [padExpQM]
  · rintro ⟨x, m⟩ t ht
    have ⟨_, hnh, _⟩ := padExpQM_run_emit x m m le_rfl
    exact hnh t ht
  · rintro ⟨x, m⟩
    have ⟨_, hnh, hemit_all⟩ := padExpQM_run_emit x m m le_rfl
    simp only [encBits_apply, encPair_apply, encNat_apply]
    rw [padExpQM.output_eq_of_not_halted (w := frame x ++ m.bits) hnh, hemit_all]
    simp [padExpQM]
  · intro p
    have : Nat.log2 (encPair encBits encNat p).length ≤ (encPair encBits encNat p).length :=
      Nat.log2_le_self _
    omega
  · refine ⟨16, ?_⟩
    rintro ⟨x, m⟩ t ht
    set N := (encPair encBits encNat (x, m)).length
    have hN : N = 2 * x.length + 1 + m.bits.length := by
      simp [N, encBits_apply, encNat_apply]
    have hbits_le : ∀ v ≤ 2 ^ m.bits.length, (encNat v).length ≤ m.bits.length + 1 := by
      intro v hv
      rw [encNat_apply, Nat.size_eq_bits_len]
      refine Nat.size_le.mpr (lt_of_le_of_lt hv ?_)
      rw [pow_succ']
      have := Nat.one_le_two_pow (n := m.bits.length)
      omega
    have hpos_le : ∀ pos ≤ N, (encNat pos).length ≤ N + 1 := fun pos hpos => by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le_self pos).trans (by omega)
    have hfin_le : ∀ ph : Fin 4, (encNat ph.val).length ≤ 2 := by
      intro ph; fin_cases ph <;> decide
    have hstate_bound : ∀ s : PadExpState,
        s.1.2 ≤ N → s.2.1 ≤ 2 ^ m.bits.length → s.2.2 ≤ 2 ^ m.bits.length →
        (encS s).length ≤ 16 * (N + 1) := by
      intro s h1 h2 h3
      have ha := hfin_le s.1.1
      have hb := hpos_le s.1.2 h1
      have hc := hbits_le s.2.1 h2
      have hd := hbits_le s.2.2 h3
      simp only [encS, encPadExpState, length_encPair, Function.Embedding.trans_apply,
        Fin.valEmbedding_apply]
      omega
    have hm_le : m ≤ 2 ^ m.bits.length := by
      have : m < 2 ^ m.size := Nat.lt_size_self m
      rw [← Nat.size_eq_bits_len] at this
      exact this.le
    by_cases ht1 : t ≤ 2 * x.length
    · by_cases hev : t % 2 = 0
      · have ⟨hr, _, _⟩ := padExpQM_run_frame x m.bits (t / 2) (by omega)
        rw [show 2 * (t / 2) = t by omega] at hr
        simp only [encPair_apply, encBits_apply, encNat_apply]
        rw [hr]
        exact hstate_bound _ (by dsimp only; omega) Nat.one_le_two_pow (Nat.zero_le _)
      · have ⟨hr, _, _⟩ := padExpQM_run_frame x m.bits (t / 2) (by omega)
        have hlt_r : t / 2 < x.length := by omega
        have hread0 : (frame x ++ m.bits)[2 * (t / 2)]? = some true := by
          rw [List.getElem?_append_left (by rw [length_frame]; omega)]
          exact getElem?_frame_two_mul hlt_r
        have hstep1 : padExpQM.run (frame x ++ m.bits) t = ((1, t), (1, 0)) := by
          rw [show t = 2 * (t / 2) + 1 by omega, QueryMachine.run_succ, QueryMachine.step, hr]
          simp [padExpQM, QueryMachine.read, hread0]
        simp only [encPair_apply, encBits_apply, encNat_apply]
        rw [hstep1]
        exact hstate_bound _ (by dsimp only; omega) Nat.one_le_two_pow (Nat.zero_le _)
    · by_cases ht2 : t ≤ 2 * x.length + 1 + m.bits.length
      · set r := t - (2 * x.length + 1)
        have ⟨hr, _, _⟩ := padExpQM_run_bits x m r (by omega)
        rw [show 2 * x.length + 1 + r = t by omega] at hr
        simp only [encPair_apply, encBits_apply, encNat_apply]
        rw [hr]
        have hof_le : ofBits (m.bits.take r) ≤ 2 ^ m.bits.length := by
          have h1 : ofBits (m.bits.take r) < 2 ^ (m.bits.take r).length := by
            clear hstate_bound hr
            induction (m.bits.take r) with
            | nil => simp [ofBits]
            | cons b tl iht =>
              simp only [ofBits, List.foldr_cons, List.length_cons, pow_succ'] at iht ⊢
              cases b <;> simp [Nat.bit] <;> omega
          have h2 : (m.bits.take r).length ≤ m.bits.length := by simp
          exact h1.le.trans (Nat.pow_le_pow_right (by norm_num) h2)
        exact hstate_bound _ (by dsimp only; omega)
          (Nat.pow_le_pow_right (by norm_num) (by omega)) hof_le
      · set j := t - (2 * x.length + 1 + m.bits.length + 1)
        have ⟨hr, _, _⟩ := padExpQM_run_emit x m j (by simp [time] at ht; omega)
        rw [show 2 * x.length + 1 + m.bits.length + 1 + j = t by omega] at hr
        simp only [encPair_apply, encBits_apply, encNat_apply]
        rw [hr]
        exact hstate_bound _ (Nat.zero_le _) (Nat.zero_le _) ((Nat.sub_le m j).trans hm_le)

/-! ### Small-space composition and MCSP logspace helpers -/

/-- Logspace projection of the table, arity, and threshold of a logspace `MCSP` reduction. -/
theorem logSpace_mcsp_fields {R : List Bool → MCSP.Instance}
    (hR : ComputableInLogSpace R encBits MCSP.encInstance) :
    ComputableInLogSpace (fun w => List.ofFn (R w).table) encBits encBits ∧
    ComputableInLogSpace (fun w => (R w).arity) encBits encUnary ∧
    ComputableInLogSpace (fun w => (R w).threshold) encBits encNat := by
  have hpair : ComputableInLogSpace
      (fun w => (List.ofFn (R w).table, (R w).threshold)) encBits (encPair encBits encNat) :=
    hR.congr fun _ => rfl
  have htab : ComputableInLogSpace (fun w => List.ofFn (R w).table) encBits encBits :=
    (ComputableInLogSpace.fst encBits encNat).comp' hpair
  have hthr : ComputableInLogSpace (fun w => (R w).threshold) encBits encNat :=
    (ComputableInLogSpace.snd encBits encNat).comp' hpair
  have hlen : ComputableInLogSpace (fun w => (List.ofFn (R w).table).length) encBits encUnary :=
    ComputableInLogSpace.bitsLength.comp' htab
  have harity : ComputableInLogSpace (fun w => (R w).arity) encBits encUnary :=
    (ComputableInLogSpace.unaryLog2 hlen).congr_fun fun w => by
      simp [Nat.log2_two_pow]
  exact ⟨htab, harity, hthr⟩

/-- Reading the `i`-th bit of a bitstring with unary index `i` is computable in logspace. -/
theorem computableInLogSpace_bitsGetD :
    ComputableInLogSpace (fun p : List Bool × ℕ => p.1.getD p.2 false)
      (encPair encBits encUnary) encBool := by
  have hdrop : ComputableInLogSpace (fun p : List Bool × ℕ => p.1.drop p.2)
      (encPair encBits encUnary) encBits := ComputableInLogSpace.bitsDrop
  have htake : ComputableInLogSpace (fun w : List Bool => w.take 1) encBits encBits :=
    ComputableInLogSpace.of_take_one fun _ => rfl
  have hhead : ComputableInLogSpace (fun p : List Bool × ℕ => (p.1.drop p.2).take 1)
      (encPair encBits encUnary) encBits := htake.comp' hdrop
  have hdec : ComputableInLogSpace (fun w : List Bool => decide (w = [true])) encBits encBool := by
    let τ : Transducer Bool (Fin 3) :=
      { q₀ := 0
        step := fun q b =>
          match q.val, b with
          | 0, true => (1, [])
          | 0, false => (2, [])
          | _, _ => (2, [])
        final := fun q => if q.val = 1 then [true] else [false]
        length_step_le := fun q b => by fin_cases q <;> cases b <;> decide
        length_final_le := fun q => by fin_cases q <;> decide }
    have hrun2 : ∀ u : List Bool, τ.run 2 u = [false] := by
      intro u
      induction u with
      | nil => simp [τ, Transducer.run]
      | cons c cs ih => simpa [τ, Transducer.run] using ih
    have hrun : ∀ w : List Bool, τ.run τ.q₀ w = if w = [true] then [true] else [false] := by
      intro w
      cases w with
      | nil => simp [τ, Transducer.run]
      | cons b tl =>
        cases b
        · simpa [τ, Transducer.run] using hrun2 tl
        · cases tl with
          | nil => simp [τ, Transducer.run]
          | cons c cs => simpa [τ, Transducer.run] using hrun2 cs
    exact τ.computableInLogSpace (f := fun w : List Bool => decide (w = [true]))
      (encIn := encBits) (encOut := encBool) fun w => by
        simp only [encBits_apply]
        rw [hrun w]
        by_cases hw : w = [true] <;> simp [hw, encBool_apply]
  exact (hdec.comp' hhead).congr_fun fun ⟨w, i⟩ => by
    by_cases hi : i < w.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
        List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero]
      cases w[i] <;> rfl
    · have hge : w.length ≤ i := Nat.le_of_not_lt hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none,
        List.drop_eq_nil_of_le hge, List.take_nil]
      rfl

private theorem computableInTimeAndSpace_append {α β₁ β₂ β : Type}
    {encIn : α ↪ List Bool} {enc₁ : β₁ ↪ List Bool} {enc₂ : β₂ ↪ List Bool}
    {encOut : β ↪ List Bool} {f₁ : α → β₁} {f₂ : α → β₂} {g : α → β}
    {t₁ s₁ t₂ s₂ : α → ℕ}
    (h₁ : ComputableInTimeAndSpace f₁ encIn enc₁ t₁ s₁)
    (h₂ : ComputableInTimeAndSpace f₂ encIn enc₂ t₂ s₂)
    (hg : ∀ a, encOut (g a) = enc₁ (f₁ a) ++ enc₂ (f₂ a)) :
    ∃ t C, ComputableInTimeAndSpace g encIn encOut t
      fun a => C * (s₁ a + s₂ a + 1) := by
  obtain ⟨d₁, _, k₁, Q₁, hfin₁, tm₁, h₁⟩ := Internal.NormalForm.exactBounds h₁
  obtain ⟨d₂, _, k₂, Q₂, hfin₂, tm₂, h₂⟩ := Internal.NormalForm.exactBounds h₂
  let := hfin₁
  let := hfin₂
  refine ⟨fun a => d₁ * (t₁ a + 1) + d₂ * (t₂ a + 1),
    d₁ + d₂ + 2 * max k₁ k₂ + 1,
    max k₁ k₂, Q₁ ⊕ Q₂, inferInstance, appendTM tm₁ tm₂, ?_⟩
  have h a := ((h₁ a).append (h₂ a)).computesInTimeAndSpace
  simp only [← hg] at h
  refine ComputesFunInTimeAndSpace.mono h (fun _ => le_rfl) fun a => ?_
  have hd₁ : d₁ * (s₁ a + 1) ≤ d₁ * (s₁ a + s₂ a + 1) := Nat.mul_le_mul_left d₁ (by omega)
  have hd₂ : d₂ * (s₂ a + 1) ≤ d₂ * (s₁ a + s₂ a + 1) := Nat.mul_le_mul_left d₂ (by omega)
  have hm : 2 * max k₁ k₂ ≤ 2 * max k₁ k₂ * (s₁ a + s₂ a + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hadd : (d₁ + d₂ + 2 * max k₁ k₂ + 1) * (s₁ a + s₂ a + 1) =
      d₁ * (s₁ a + s₂ a + 1) + d₂ * (s₁ a + s₂ a + 1) +
        2 * max k₁ k₂ * (s₁ a + s₂ a + 1) + (s₁ a + s₂ a + 1) := by ring
  omega

private theorem exists_computableInTimeAndSpace_binaryToUnary :
    ∃ t C, ComputableInTimeAndSpace (fun n : ℕ => n) encNat encUnary t
      fun n => C * ((encNat n).length + 1) := by
  obtain ⟨t₁, c₁, hpad⟩ := exists_computableInTimeAndSpace_padExp
  have hpair_ls : ComputableInLogSpace (fun n : ℕ => (([] : List Bool), n))
      encNat (encPair encBits encNat) :=
    (ComputableInLogSpace.const ([] : List Bool)).pair .id
  obtain ⟨t₀, c₀, hpair_ts⟩ := hpair_ls
  obtain ⟨c_a, ha⟩ := hpair_ts.comp_space hpad
  have htail_ls : ComputableInLogSpace (fun w : List Bool => w.tail) encBits encBits :=
    ComputableInLogSpace.of_tail fun _ => rfl
  obtain ⟨t_tl, c_tl, htl⟩ := htail_ls
  obtain ⟨c_b, hb⟩ := ha.comp_space htl
  have hfn : (fun w : List Bool => w.tail) ∘
      ((fun p : List Bool × ℕ => frame p.1 ++ List.replicate p.2 true) ∘
        fun n : ℕ => (([] : List Bool), n)) = fun n : ℕ => List.replicate n true := by
    funext n; simp [frame_nil]
  rw [hfn] at hb
  obtain ⟨kb, Qb, hfinb, tmb, htmb⟩ := hb
  have hbu : ComputableInTimeAndSpace (fun n : ℕ => n) encNat encUnary _ _ :=
    ⟨kb, Qb, hfinb, tmb, fun n => by simpa [encBits_apply, encUnary_apply] using htmb n⟩
  refine ⟨_, c_b * (c_a * (c₀ + c₁ * 2 + 4) + c_tl * 2 + 6),
    hbu.mono (fun _ => le_rfl) fun n => ?_⟩
  have hlen_pair : (encPair encBits encNat ([], n)).length = (encNat n).length + 1 := by
    simp [encBits_apply]
  have hlen_mid : (encBits (frame ([] : List Bool) ++ List.replicate n true)).length = n + 1 := by
    simp [encBits_apply, frame_nil]
  have hlog1 : Nat.log2 (encNat n).length + 1 ≤ (encNat n).length + 1 := by
    have := Nat.log2_le_self (encNat n).length; omega
  have hlog2 : (encNat ((encNat n).length + 1)).length ≤ (encNat n).length + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_self _
  have hlog3 : (encNat ((encPair encBits encNat ([], n)).length + 1)).length ≤
      (encNat n).length + 2 := by
    rw [hlen_pair, encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_self _
  have hlog4 : Nat.log2 (n + 1) + 1 ≤ (encNat n).length + 2 := by
    have hn : n < 2 ^ n.size := Nat.lt_size_self n
    have hpow : n + 1 < 2 ^ (n.size + 1) := by rw [pow_succ']; omega
    have hlog_lt : Nat.log2 (n + 1) ≤ n.size := by
      have hle : 2 ^ Nat.log2 (n + 1) ≤ n + 1 := Nat.log2_self_le (Nat.succ_ne_zero n)
      have hlt : 2 ^ Nat.log2 (n + 1) < 2 ^ (n.size + 1) := lt_of_le_of_lt hle hpow
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 hlt
      omega
    rw [encNat_apply, Nat.size_eq_bits_len]
    omega
  have hlog5 : (encNat (n + 1 + 1)).length ≤ (encNat n).length + 2 := by
    rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
    refine Nat.size_le.mpr ?_
    have hn : n < 2 ^ n.size := Nat.lt_size_self n
    have h1 : 1 ≤ 2 ^ n.size := Nat.one_le_two_pow
    rw [pow_add]
    omega
  simp only [encNat_apply, hlen_pair] at hlog1 hlog2 hlog3 hlog4 hlog5 ⊢
  rw [Nat.mul_assoc]
  refine Nat.mul_le_mul_left c_b ?_
  have ha : c_a * (c₀ * (n.bits.length.log2 + 1) + c₁ * (n.bits.length + 1 + 1) +
        (n.bits.length + 1).bits.length + (n.bits.length + 1 + 1).bits.length + 1) ≤
      c_a * (c₀ + c₁ * 2 + 4) * (n.bits.length + 1) := by
    rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left c_a ?_
    nlinarith
  nlinarith

private theorem exists_computableInTimeAndSpace_padZ
    {f : ℕ → ℕ} (hf : ComputableInPolyTime f encUnary encUnary) :
    ∃ t S, PolyBounded (fun x : List Bool => x.length) S ∧
      ComputableInTimeAndSpace
        (fun x : List Bool => frame x ++ List.replicate (2 ^ f x.length) true)
        encBits encBits t S := by
  have h2f : ComputableInPolyTime (fun x : List Bool => (x, 2 ^ f x.length))
      encBits (encPair encBits encNat) := by
    have hfx : ComputableInPolyTime (fun x : List Bool => f x.length) encBits encUnary :=
      hf.comp ComputableInPolyTime.length_bits
    exact .id' |>.prod (ComputableInPolyTime.binary_pow' (.const 2) hfx)
  have hlen : PolyBounded (fun x : List Bool => x.length)
      (fun x => (encPair encBits encNat (x, 2 ^ f x.length)).length) := h2f.polyBounded_length
  obtain ⟨t₀, s₀, _, hs₀, hts₀⟩ := h2f
  obtain ⟨t₁, c₁, hpad⟩ := exists_computableInTimeAndSpace_padExp
  obtain ⟨c₂, hcomp⟩ := hts₀.comp_space hpad
  refine ⟨_, _, ?_, hcomp⟩
  have hlog1 : PolyBounded (fun x : List Bool => x.length)
      (fun x => (encNat (x.length + 1)).length) :=
    (PolyBounded.self.add (.const 1)).mono fun x => by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_self _
  have hlog2 : PolyBounded (fun x : List Bool => x.length)
      (fun x => (encNat ((encPair encBits encNat (x, 2 ^ f x.length)).length + 1)).length) :=
    (hlen.add (.const 1)).mono fun x => by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_self _
  have hs0' : PolyBounded (fun x : List Bool => x.length) (fun x => s₀ (encBits x).length) :=
    PolyBounded.of_polynomiallyBounded (fun x : List Bool => x.length) hs₀
  exact (PolyBounded.const c₂).mul
    ((((hs0'.add ((PolyBounded.const c₁).mul (hlen.add (.const 1)))).add hlog1).add hlog2).add
      (.const 1))

private theorem log2_le_size_succ (m : ℕ) : Nat.log2 m ≤ (m + 1).size := by
  by_cases hm0 : m = 0
  · simp [hm0]
  · have hle : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le hm0
    have hlt : 2 ^ Nat.log2 m < 2 ^ (m + 1).size :=
      lt_of_le_of_lt hle (lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.lt_size_self (m + 1)).le)
    exact ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 hlt).le

private theorem exists_computableInTimeAndSpace_padPair
    {f : ℕ → ℕ} (hf : ComputableInPolyTime f encUnary encUnary) :
    ∃ t S, PolyBounded (fun p : List Bool × ℕ => (encPair encBits encNat p).length) S ∧
      ComputableInTimeAndSpace
        (fun p : List Bool × ℕ => (frame p.1 ++ List.replicate (2 ^ f p.1.length) true, p.2))
        (encPair encBits encNat) (encPair encBits encUnary) t S := by
  obtain ⟨tz, Sz, hSz, hpadZ⟩ := exists_computableInTimeAndSpace_padZ hf
  have hfst_ls : ComputableInLogSpace (Prod.fst : List Bool × ℕ → List Bool)
      (encPair encBits encNat) encBits := ComputableInLogSpace.fst encBits encNat
  obtain ⟨tf1, cf1, hfst_ts⟩ := hfst_ls
  obtain ⟨c_z1, hz1⟩ := hfst_ts.comp_space hpadZ
  have hframe_ls : ComputableInLogSpace (fun w : List Bool => frame w) encBits encBits :=
    ComputableInLogSpace.of_frame fun _ => rfl
  obtain ⟨tfr, cfr, hfr_ts⟩ := hframe_ls
  obtain ⟨c_z2, hleft⟩ := hz1.comp_space hfr_ts
  have hsnd_ls : ComputableInLogSpace (Prod.snd : List Bool × ℕ → ℕ)
      (encPair encBits encNat) encNat := ComputableInLogSpace.snd encBits encNat
  obtain ⟨ts1, cs1, hsnd_ts⟩ := hsnd_ls
  obtain ⟨tb, cb, hbin⟩ := exists_computableInTimeAndSpace_binaryToUnary
  obtain ⟨c_r, hright⟩ := hsnd_ts.comp_space hbin
  obtain ⟨t_all, C_all, hall⟩ := computableInTimeAndSpace_append
    (encOut := encPair encBits encUnary)
    (g := fun p : List Bool × ℕ => (frame p.1 ++ List.replicate (2 ^ f p.1.length) true, p.2))
    hleft hright (fun p => by simp [encPair_apply, encBits_apply, encUnary_apply])
  refine ⟨t_all, _, ?_, hall⟩
  obtain ⟨Cf, df, hf_poly⟩ := polynomiallyBounded_iff_le.mp hf.polynomiallyBounded
  obtain ⟨Cz, dz, hSz_poly⟩ := hSz.exists_le
  have hN_fst : ∀ p : List Bool × ℕ, p.1.length ≤ (encPair encBits encNat p).length := fun p => by
    simp [encBits_apply]; omega
  have hN_snd : ∀ p : List Bool × ℕ, (encNat p.2).length ≤ (encPair encBits encNat p).length :=
    fun p => by simp [encBits_apply]
  have hlogN : PolyBounded (fun p : List Bool × ℕ => (encPair encBits encNat p).length)
      (fun p => Nat.log2 (encPair encBits encNat p).length + 1) :=
    (PolyBounded.self.add (.const 1)).mono fun p => by
      have := Nat.log2_le_self (encPair encBits encNat p).length; omega
  have hSz_p : PolyBounded (fun p : List Bool × ℕ => (encPair encBits encNat p).length)
      (fun p => Sz p.1) := by
    refine PolyBounded.of_forall_le Cz dz fun p => (hSz_poly p.1).trans ?_
    exact Nat.mul_le_mul_left Cz (Nat.pow_le_pow_left (by have := hN_fst p; omega) dz)
  have hlen_z_log : PolyBounded (fun p : List Bool × ℕ => (encPair encBits encNat p).length)
      (fun p => (encNat ((encBits (frame p.1 ++
        List.replicate (2 ^ f p.1.length) true)).length + 1)).length) := by
    refine PolyBounded.of_forall_le (Cf + 4) (df + 1) fun p => ?_
    set N := (encPair encBits encNat p).length
    have h1 : p.1.length ≤ N := hN_fst p
    have hfN : f p.1.length ≤ Cf * (N + 1) ^ df :=
      (hf_poly p.1.length).trans (Nat.mul_le_mul_left Cf (Nat.pow_le_pow_left (by omega) df))
    have h2 : (encBits (frame p.1 ++ List.replicate (2 ^ f p.1.length) true)).length + 1 <
        2 ^ (Cf * (N + 1) ^ df + N + 3) := by
      simp only [encBits_apply, List.length_append, length_frame, List.length_replicate]
      have ha : 2 * p.1.length + 2 < 2 ^ (N + 2) := by
        have := Nat.lt_two_pow_self (n := N + 1); rw [pow_succ']; omega
      have hb : 2 ^ f p.1.length ≤ 2 ^ (Cf * (N + 1) ^ df + N + 2) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hc : 2 ^ (N + 2) ≤ 2 ^ (Cf * (N + 1) ^ df + N + 2) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ']; omega
    rw [encNat_apply, Nat.size_eq_bits_len]
    have hs : _ ≤ Cf * (N + 1) ^ df + N + 3 := Nat.size_le.mpr h2
    have hpow1 : 1 ≤ (N + 1) ^ df := Nat.one_le_pow _ _ (Nat.succ_pos N)
    have hpow2 : (N + 1) ^ df ≤ (N + 1) ^ (df + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos N) (Nat.le_succ df)
    have hpow3 : N + 1 ≤ (N + 1) ^ (df + 1) := by
      calc N + 1 = (N + 1) ^ 1 := (pow_one _).symm
        _ ≤ (N + 1) ^ (df + 1) := Nat.pow_le_pow_right (Nat.succ_pos N) (by omega)
    nlinarith
  have hlog_z_nat : PolyBounded (fun p : List Bool × ℕ => (encPair encBits encNat p).length)
      (fun p => Nat.log2 (encBits (frame p.1 ++
        List.replicate (2 ^ f p.1.length) true)).length + 1) := by
    refine (hlen_z_log.add (.const 1)).mono fun p => ?_
    set m := (encBits (frame p.1 ++ List.replicate (2 ^ f p.1.length) true)).length
    have h1 : Nat.log2 m ≤ (m + 1).size := log2_le_size_succ m
    rw [encNat_apply, Nat.size_eq_bits_len]; omega
  have hlog_in : PolyBounded (fun p : List Bool × ℕ => (encPair encBits encNat p).length)
      (fun p => (encNat ((encPair encBits encNat p).length + 1)).length) :=
    (PolyBounded.self.add (.const 1)).mono fun p => by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_self _
  have hlog_fst : PolyBounded (fun p : List Bool × ℕ => (encPair encBits encNat p).length)
      (fun p => (encNat (p.1.length + 1)).length) :=
    (PolyBounded.self.add (.const 1)).mono fun p => by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le_self _).trans (by have := hN_fst p; omega)
  have hlog_snd : PolyBounded (fun p : List Bool × ℕ => (encPair encBits encNat p).length)
      (fun p => (encNat ((encNat p.2).length + 1)).length) :=
    (PolyBounded.self.add (.const 1)).mono fun p => by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le_self _).trans (by have := hN_snd p; omega)
  have hsnd_len : PolyBounded (fun p : List Bool × ℕ => (encPair encBits encNat p).length)
      (fun p => (encNat p.2).length + 1) :=
    (PolyBounded.self.add (.const 1)).mono fun p => by have := hN_snd p; omega
  have hleft_pb : PolyBounded (fun p : List Bool × ℕ => (encPair encBits encNat p).length)
      (fun p => c_z2 *
        (c_z1 * (cf1 * (Nat.log2 (encPair encBits encNat p).length + 1) + Sz p.1 +
            (encNat ((encPair encBits encNat p).length + 1)).length +
            (encNat (p.1.length + 1)).length + 1) +
          cfr * (Nat.log2 (encBits (frame p.1 ++
            List.replicate (2 ^ f p.1.length) true)).length + 1) +
          (encNat ((encPair encBits encNat p).length + 1)).length +
          (encNat ((encBits (frame p.1 ++
            List.replicate (2 ^ f p.1.length) true)).length + 1)).length + 1)) :=
    (PolyBounded.const c_z2).mul
      (((((PolyBounded.const c_z1).mul
        (((((PolyBounded.const cf1).mul hlogN).add hSz_p).add hlog_in).add hlog_fst |>.add
          (.const 1))).add
        ((PolyBounded.const cfr).mul hlog_z_nat)).add hlog_in).add hlen_z_log |>.add (.const 1))
  have hright_pb : PolyBounded (fun p : List Bool × ℕ => (encPair encBits encNat p).length)
      (fun p => c_r *
        (cs1 * (Nat.log2 (encPair encBits encNat p).length + 1) +
          cb * ((encNat p.2).length + 1) +
          (encNat ((encPair encBits encNat p).length + 1)).length +
          (encNat ((encNat p.2).length + 1)).length + 1)) :=
    (PolyBounded.const c_r).mul
      (((((PolyBounded.const cs1).mul hlogN).add ((PolyBounded.const cb).mul hsnd_len)).add
        hlog_in).add hlog_snd |>.add (.const 1))
  exact (PolyBounded.const C_all).mul ((hleft_pb.add hright_pb).add (.const 1))

/-- Composing exponential padding with a logspace function yields polynomial space. -/
theorem exists_polySpace_from_pad_logSpace
    {f : ℕ → ℕ} (hf : ComputableInPolyTime f encUnary encUnary)
    {γ : Type} {encOut : γ ↪ List Bool} {g : List Bool → γ}
    (hg : ComputableInLogSpace g encBits encOut)
    (hlen : PolyBounded (fun x : List Bool => x.length)
      (fun x => (encOut (g (frame x ++ List.replicate (2 ^ f x.length) true))).length)) :
    ComputableInPolySpace
      (fun x : List Bool => g (frame x ++ List.replicate (2 ^ f x.length) true))
      encBits encOut := by
  obtain ⟨tz, Sz, hSz, hpadZ⟩ := exists_computableInTimeAndSpace_padZ hf
  obtain ⟨tg, cg, hgt⟩ := hg
  obtain ⟨c_all, hcomp⟩ := hpadZ.comp_space hgt
  obtain ⟨Cf, df, hf_poly⟩ := polynomiallyBounded_iff_le.mp hf.polynomiallyBounded
  have hlog_in : PolyBounded (fun x : List Bool => x.length)
      (fun x => (encNat (x.length + 1)).length) :=
    (PolyBounded.self.add (.const 1)).mono fun x => by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_self _
  have hlen_z_log : PolyBounded (fun x : List Bool => x.length)
      (fun x =>
        (encNat ((frame x ++ List.replicate (2 ^ f x.length) true).length + 1)).length) := by
    refine PolyBounded.of_forall_le (Cf + 4) (df + 1) fun x => ?_
    set n := x.length
    have hfn : f n ≤ Cf * (n + 1) ^ df := hf_poly n
    have h2 : (frame x ++ List.replicate (2 ^ f n) true).length + 1 <
        2 ^ (Cf * (n + 1) ^ df + n + 3) := by
      simp only [List.length_append, length_frame, List.length_replicate]
      have ha : 2 * n + 2 < 2 ^ (n + 2) := by
        have := Nat.lt_two_pow_self (n := n + 1); rw [pow_succ']; omega
      have hb : 2 ^ f n ≤ 2 ^ (Cf * (n + 1) ^ df + n + 2) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hc : 2 ^ (n + 2) ≤ 2 ^ (Cf * (n + 1) ^ df + n + 2) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ']; omega
    rw [encNat_apply, Nat.size_eq_bits_len]
    have hs : _ ≤ Cf * (n + 1) ^ df + n + 3 := Nat.size_le.mpr h2
    have hpow1 : 1 ≤ (n + 1) ^ df := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hpow2 : (n + 1) ^ df ≤ (n + 1) ^ (df + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ df)
    have hpow3 : n + 1 ≤ (n + 1) ^ (df + 1) := by
      calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
        _ ≤ (n + 1) ^ (df + 1) := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
    nlinarith
  have hlog_z_nat : PolyBounded (fun x : List Bool => x.length)
      (fun x => Nat.log2 (frame x ++ List.replicate (2 ^ f x.length) true).length + 1) := by
    refine (hlen_z_log.add (.const 1)).mono fun x => ?_
    set m := (frame x ++ List.replicate (2 ^ f x.length) true).length
    have h1 : Nat.log2 m ≤ (m + 1).size := log2_le_size_succ m
    rw [encNat_apply, Nat.size_eq_bits_len]; omega
  have hS_pb : PolyBounded (fun x : List Bool => x.length)
      (fun x => c_all * (Sz x +
        cg * (Nat.log2 (frame x ++ List.replicate (2 ^ f x.length) true).length + 1) +
        (encNat (x.length + 1)).length +
        (encNat ((frame x ++ List.replicate (2 ^ f x.length) true).length + 1)).length + 1)) :=
    (PolyBounded.const c_all).mul
      ((((hSz.add ((PolyBounded.const cg).mul hlog_z_nat)).add hlog_in).add hlen_z_log).add
        (.const 1))
  refine ComputableInPolySpace.of_inSpace (hS_pb.add hlen) ?_
  exact ⟨_, 1,
    hcomp.mono (fun _ => le_rfl) fun x => by
      simp only [encBits_apply]; omega,
    fun x => by dsimp only; omega⟩

/-- Composing exponential padding paired with a binary index with a logspace function yields
polynomial space. -/
theorem exists_polySpace_from_padPair_logSpace
    {f : ℕ → ℕ} (hf : ComputableInPolyTime f encUnary encUnary)
    {γ : Type} {encOut : γ ↪ List Bool} {g : List Bool × ℕ → γ}
    (hg : ComputableInLogSpace g (encPair encBits encUnary) encOut)
    (hlen : PolyBounded (fun p : List Bool × ℕ => (encPair encBits encNat p).length)
      (fun p => (encOut (g (frame p.1 ++ List.replicate (2 ^ f p.1.length) true, p.2))).length)) :
    ComputableInPolySpace
      (fun p : List Bool × ℕ => g (frame p.1 ++ List.replicate (2 ^ f p.1.length) true, p.2))
      (encPair encBits encNat) encOut := by
  obtain ⟨tp, Sp, hSp, hpadPair⟩ := exists_computableInTimeAndSpace_padPair hf
  obtain ⟨tg, cg, hgt⟩ := hg
  obtain ⟨c_all, hcomp⟩ := hpadPair.comp_space hgt
  obtain ⟨Cf, df, hf_poly⟩ := polynomiallyBounded_iff_le.mp hf.polynomiallyBounded
  have hN_fst : ∀ p : List Bool × ℕ, p.1.length ≤ (encPair encBits encNat p).length := fun p => by
    simp [encBits_apply]; omega
  have hN_snd : ∀ p : List Bool × ℕ, (encNat p.2).length ≤ (encPair encBits encNat p).length :=
    fun p => by simp [encBits_apply]
  have hlog_in : PolyBounded (fun p : List Bool × ℕ => (encPair encBits encNat p).length)
      (fun p => (encNat ((encPair encBits encNat p).length + 1)).length) :=
    (PolyBounded.self.add (.const 1)).mono fun p => by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_self _
  have hlen_mid_log : PolyBounded (fun p : List Bool × ℕ => (encPair encBits encNat p).length)
      (fun p => (encNat ((encPair encBits encUnary
        (frame p.1 ++ List.replicate (2 ^ f p.1.length) true, p.2)).length + 1)).length) := by
    refine PolyBounded.of_forall_le (Cf + 6) (df + 1) fun p => ?_
    set N := (encPair encBits encNat p).length
    have h1 : p.1.length ≤ N := hN_fst p
    have h2 : p.2.bits.length ≤ N := by simpa only [encNat_apply] using hN_snd p
    have hp2 : p.2 < 2 ^ N := by
      have := Nat.lt_size_self p.2; rw [← Nat.size_eq_bits_len] at this
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) h2)
    have hfn : f p.1.length ≤ Cf * (N + 1) ^ df :=
      (hf_poly p.1.length).trans (Nat.mul_le_mul_left Cf (Nat.pow_le_pow_left (by omega) df))
    have hlt : (encPair encBits encUnary
        (frame p.1 ++ List.replicate (2 ^ f p.1.length) true, p.2)).length + 1 <
        2 ^ (Cf * (N + 1) ^ df + N + 5) := by
      simp only [length_encPair, encBits_apply, encUnary_apply, List.length_append,
        length_frame, List.length_replicate]
      have ha : 4 * p.1.length + 4 < 2 ^ (N + 3) := by
        have := Nat.lt_two_pow_self (n := N + 1); rw [pow_succ', pow_succ']; omega
      have hb : 2 * 2 ^ f p.1.length ≤ 2 ^ (Cf * (N + 1) ^ df + N + 4) := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hc : 2 ^ (N + 3) ≤ 2 ^ (Cf * (N + 1) ^ df + N + 3) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hd : 2 ^ N ≤ 2 ^ (Cf * (N + 1) ^ df + N + 3) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have he : 2 ^ (Cf * (N + 1) ^ df + N + 4) = 2 * 2 ^ (Cf * (N + 1) ^ df + N + 3) := by
        rw [pow_succ']
      rw [pow_succ', pow_succ']
      omega
    rw [encNat_apply, Nat.size_eq_bits_len]
    have hs : _ ≤ Cf * (N + 1) ^ df + N + 5 := Nat.size_le.mpr hlt
    have hpow1 : 1 ≤ (N + 1) ^ df := Nat.one_le_pow _ _ (Nat.succ_pos N)
    have hpow2 : (N + 1) ^ df ≤ (N + 1) ^ (df + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos N) (Nat.le_succ df)
    have hpow3 : N + 1 ≤ (N + 1) ^ (df + 1) := by
      calc N + 1 = (N + 1) ^ 1 := (pow_one _).symm
        _ ≤ (N + 1) ^ (df + 1) := Nat.pow_le_pow_right (Nat.succ_pos N) (by omega)
    nlinarith
  have hlog_mid_nat : PolyBounded (fun p : List Bool × ℕ => (encPair encBits encNat p).length)
      (fun p => Nat.log2 (encPair encBits encUnary
        (frame p.1 ++ List.replicate (2 ^ f p.1.length) true, p.2)).length + 1) := by
    refine (hlen_mid_log.add (.const 1)).mono fun p => ?_
    set m := (encPair encBits encUnary
      (frame p.1 ++ List.replicate (2 ^ f p.1.length) true, p.2)).length
    have h1 : Nat.log2 m ≤ (m + 1).size := log2_le_size_succ m
    rw [encNat_apply, Nat.size_eq_bits_len]; omega
  have hS_pb : PolyBounded (fun p : List Bool × ℕ => (encPair encBits encNat p).length)
      (fun p => c_all * (Sp p +
        cg * (Nat.log2 (encPair encBits encUnary
          (frame p.1 ++ List.replicate (2 ^ f p.1.length) true, p.2)).length + 1) +
        (encNat ((encPair encBits encNat p).length + 1)).length +
        (encNat ((encPair encBits encUnary
          (frame p.1 ++ List.replicate (2 ^ f p.1.length) true, p.2)).length + 1)).length + 1)) :=
    (PolyBounded.const c_all).mul
      ((((hSp.add ((PolyBounded.const cg).mul hlog_mid_nat)).add hlog_in).add hlen_mid_log).add
        (.const 1))
  refine ComputableInPolySpace.of_inSpace (hS_pb.add hlen) ?_
  exact ⟨_, 1,
    hcomp.mono (fun _ => le_rfl) fun p => by dsimp only; omega,
    fun p => by dsimp only; omega⟩

/-- Composing exponential padding paired with a unary polynomial-time value with a logspace
function yields polynomial space. -/
theorem exists_polySpace_from_padWithUnary_logSpace
    {f : ℕ → ℕ} (hf : ComputableInPolyTime f encUnary encUnary)
    {u : List Bool → ℕ} (hu : ComputableInPolyTime u encBits encUnary)
    {γ : Type} {encOut : γ ↪ List Bool} {g : List Bool × ℕ → γ}
    (hg : ComputableInLogSpace g (encPair encBits encUnary) encOut)
    (hlen : PolyBounded (fun x : List Bool => x.length)
      (fun x => (encOut (g (frame x ++ List.replicate (2 ^ f x.length) true, u x))).length)) :
    ComputableInPolySpace
      (fun x : List Bool => g (frame x ++ List.replicate (2 ^ f x.length) true, u x))
      encBits encOut := by
  obtain ⟨tz, Sz, hSz, hpadZ⟩ := exists_computableInTimeAndSpace_padZ hf
  have hframe_ls : ComputableInLogSpace (fun w : List Bool => frame w) encBits encBits :=
    ComputableInLogSpace.of_frame fun _ => rfl
  obtain ⟨tfr, cfr, hfr_ts⟩ := hframe_ls
  obtain ⟨c_l, hleft⟩ := hpadZ.comp_space hfr_ts
  obtain ⟨Cu, du, hu_poly⟩ := hu.polyBounded_length.exists_le
  obtain ⟨tu, su, _, hsu, hright⟩ := hu
  obtain ⟨t_p, C_p, hpair⟩ := computableInTimeAndSpace_append
    (encOut := encPair encBits encUnary)
    (g := fun x : List Bool => (frame x ++ List.replicate (2 ^ f x.length) true, u x))
    hleft hright (fun x => by simp [encPair_apply, encBits_apply, encUnary_apply])
  obtain ⟨tg, cg, hgt⟩ := hg
  obtain ⟨c_all, hcomp⟩ := hpair.comp_space hgt
  obtain ⟨Cf, df, hf_poly⟩ := polynomiallyBounded_iff_le.mp hf.polynomiallyBounded
  simp only [encBits_apply, encUnary_apply, List.length_replicate] at hu_poly
  have hlog_in : PolyBounded (fun x : List Bool => x.length)
      (fun x => (encNat (x.length + 1)).length) :=
    (PolyBounded.self.add (.const 1)).mono fun x => by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_self _
  have hlen_z_log : PolyBounded (fun x : List Bool => x.length)
      (fun x =>
        (encNat ((frame x ++ List.replicate (2 ^ f x.length) true).length + 1)).length) := by
    refine PolyBounded.of_forall_le (Cf + 4) (df + 1) fun x => ?_
    set n := x.length
    have hfn : f n ≤ Cf * (n + 1) ^ df := hf_poly n
    have h2 : (frame x ++ List.replicate (2 ^ f n) true).length + 1 <
        2 ^ (Cf * (n + 1) ^ df + n + 3) := by
      simp only [List.length_append, length_frame, List.length_replicate]
      have ha : 2 * n + 2 < 2 ^ (n + 2) := by
        have := Nat.lt_two_pow_self (n := n + 1); rw [pow_succ']; omega
      have hb : 2 ^ f n ≤ 2 ^ (Cf * (n + 1) ^ df + n + 2) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hc : 2 ^ (n + 2) ≤ 2 ^ (Cf * (n + 1) ^ df + n + 2) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ']; omega
    rw [encNat_apply, Nat.size_eq_bits_len]
    have hs : _ ≤ Cf * (n + 1) ^ df + n + 3 := Nat.size_le.mpr h2
    have hpow1 : 1 ≤ (n + 1) ^ df := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hpow2 : (n + 1) ^ df ≤ (n + 1) ^ (df + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ df)
    have hpow3 : n + 1 ≤ (n + 1) ^ (df + 1) := by
      calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
        _ ≤ (n + 1) ^ (df + 1) := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
    nlinarith
  have hlog_z_nat : PolyBounded (fun x : List Bool => x.length)
      (fun x => Nat.log2 (frame x ++ List.replicate (2 ^ f x.length) true).length + 1) := by
    refine (hlen_z_log.add (.const 1)).mono fun x => ?_
    set m := (frame x ++ List.replicate (2 ^ f x.length) true).length
    have h1 : Nat.log2 m ≤ (m + 1).size := log2_le_size_succ m
    rw [encNat_apply, Nat.size_eq_bits_len]; omega
  have hlen_mid_log : PolyBounded (fun x : List Bool => x.length)
      (fun x => (encNat ((encPair encBits encUnary
        (frame x ++ List.replicate (2 ^ f x.length) true, u x)).length + 1)).length) := by
    let D := max df du
    refine PolyBounded.of_forall_le (Cf + Cu + 6) (D + 1) fun x => ?_
    set n := x.length
    have hfn : f n ≤ Cf * (n + 1) ^ D :=
      (hf_poly n).trans (Nat.mul_le_mul_left Cf
        (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left df du)))
    have hun : u x ≤ Cu * (n + 1) ^ D :=
      (hu_poly x).trans (Nat.mul_le_mul_left Cu
        (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right df du)))
    have hux_pow : u x < 2 ^ (Cu * (n + 1) ^ D) :=
      lt_of_le_of_lt hun Nat.lt_two_pow_self
    have hlt : (encPair encBits encUnary
        (frame x ++ List.replicate (2 ^ f n) true, u x)).length + 1 <
        2 ^ ((Cf + Cu) * (n + 1) ^ D + n + 5) := by
      simp only [length_encPair, encBits_apply, encUnary_apply, List.length_append,
        length_frame, List.length_replicate]
      have ha : 4 * n + 4 < 2 ^ (n + 3) := by
        have := Nat.lt_two_pow_self (n := n + 1); rw [pow_succ', pow_succ']; omega
      have hb : 2 * 2 ^ f n ≤ 2 ^ ((Cf + Cu) * (n + 1) ^ D + n + 4) := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      have hc : 2 ^ (n + 3) ≤ 2 ^ ((Cf + Cu) * (n + 1) ^ D + n + 3) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hd : 2 ^ (Cu * (n + 1) ^ D) ≤ 2 ^ ((Cf + Cu) * (n + 1) ^ D + n + 3) :=
        Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      have he : 2 ^ ((Cf + Cu) * (n + 1) ^ D + n + 4) =
          2 * 2 ^ ((Cf + Cu) * (n + 1) ^ D + n + 3) := by rw [pow_succ']
      rw [pow_succ', pow_succ']
      omega
    rw [encNat_apply, Nat.size_eq_bits_len]
    have hs : _ ≤ (Cf + Cu) * (n + 1) ^ D + n + 5 := Nat.size_le.mpr hlt
    have hpow1 : 1 ≤ (n + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hpow2 : (n + 1) ^ D ≤ (n + 1) ^ (D + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ D)
    have hpow3 : n + 1 ≤ (n + 1) ^ (D + 1) := by
      calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
        _ ≤ (n + 1) ^ (D + 1) := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
    nlinarith
  have hlog_mid_nat : PolyBounded (fun x : List Bool => x.length)
      (fun x => Nat.log2 (encPair encBits encUnary
        (frame x ++ List.replicate (2 ^ f x.length) true, u x)).length + 1) := by
    refine (hlen_mid_log.add (.const 1)).mono fun x => ?_
    set m := (encPair encBits encUnary
      (frame x ++ List.replicate (2 ^ f x.length) true, u x)).length
    have h1 : Nat.log2 m ≤ (m + 1).size := log2_le_size_succ m
    rw [encNat_apply, Nat.size_eq_bits_len]; omega
  have hsu' : PolyBounded (fun x : List Bool => x.length) (fun x => su (encBits x).length) :=
    PolyBounded.of_polynomiallyBounded (fun x : List Bool => x.length) hsu
  have hleft_pb : PolyBounded (fun x : List Bool => x.length)
      (fun x => c_l * (Sz x +
        cfr * (Nat.log2 (frame x ++ List.replicate (2 ^ f x.length) true).length + 1) +
        (encNat (x.length + 1)).length +
        (encNat ((frame x ++ List.replicate (2 ^ f x.length) true).length + 1)).length + 1)) :=
    (PolyBounded.const c_l).mul
      ((((hSz.add ((PolyBounded.const cfr).mul hlog_z_nat)).add hlog_in).add hlen_z_log).add
        (.const 1))
  have hpair_pb : PolyBounded (fun x : List Bool => x.length)
      (fun x => C_p * (c_l * (Sz x +
        cfr * (Nat.log2 (frame x ++ List.replicate (2 ^ f x.length) true).length + 1) +
        (encNat (x.length + 1)).length +
        (encNat ((frame x ++ List.replicate (2 ^ f x.length) true).length + 1)).length + 1) +
        su (encBits x).length + 1)) :=
    (PolyBounded.const C_p).mul ((hleft_pb.add hsu').add (.const 1))
  have hS_pb : PolyBounded (fun x : List Bool => x.length)
      (fun x => c_all * (C_p * (c_l * (Sz x +
        cfr * (Nat.log2 (frame x ++ List.replicate (2 ^ f x.length) true).length + 1) +
        (encNat (x.length + 1)).length +
        (encNat ((frame x ++ List.replicate (2 ^ f x.length) true).length + 1)).length + 1) +
        su (encBits x).length + 1) +
        cg * (Nat.log2 (encPair encBits encUnary
          (frame x ++ List.replicate (2 ^ f x.length) true, u x)).length + 1) +
        (encNat (x.length + 1)).length +
        (encNat ((encPair encBits encUnary
          (frame x ++ List.replicate (2 ^ f x.length) true, u x)).length + 1)).length + 1)) :=
    (PolyBounded.const c_all).mul
      ((((hpair_pb.add ((PolyBounded.const cg).mul hlog_mid_nat)).add hlog_in).add
        hlen_mid_log).add (.const 1))
  refine ComputableInPolySpace.of_inSpace (hS_pb.add hlen) ?_
  exact ⟨_, 1,
    hcomp.mono (fun _ => le_rfl) fun x => by
      simp only [encBits_apply]; omega,
    fun x => by dsimp only; omega⟩

/-- `ofBits (List.ofFn y)` equals `(BitString.equivFin n y).val`. -/
theorem ofBits_ofFn_eq_equivFin {n : ℕ} (y : BitString n) :
    ofBits (List.ofFn y) = (BitString.equivFin n y).val := by
  induction n with
  | zero =>
    have hlt := (BitString.equivFin 0 y).isLt
    simp only [pow_zero, Nat.lt_one_iff] at hlt
    rw [hlt]
    rfl
  | succ m ih =>
    have hcons : List.ofFn y = y 0 :: List.ofFn (fun i : Fin m => y i.succ) := List.ofFn_succ
    have hy : y = Fin.cons (y 0) (fun i : Fin m => y i.succ) := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    rw [hcons, ofBits, List.foldr_cons, ← ofBits, ih (fun i : Fin m => y i.succ)]
    conv_rhs => rw [hy]
    rw [BitString.val_equivFin_cons, Nat.bit_val]
    cases y 0 <;> simp; omega

/-- `BitString.lowBits` of `(BitString.equivFin n y).val` recovers `List.ofFn y`. -/
theorem lowBits_equivFin {n : ℕ} (y : BitString n) :
    BitString.lowBits n (BitString.equivFin n y).val = List.ofFn y := by
  induction n with
  | zero => simp [BitString.lowBits]
  | succ m ih =>
    have hy : y = Fin.cons (y 0) (fun i : Fin m => y i.succ) := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    have hval : (BitString.equivFin (m + 1) y).val =
        (y 0).toNat + 2 * (BitString.equivFin m (fun i : Fin m => y i.succ)).val := by
      conv_lhs => rw [hy]
      exact BitString.val_equivFin_cons (y 0) (fun i : Fin m => y i.succ)
    rw [List.ofFn_succ, BitString.lowBits_eq_ofFn, List.ofFn_succ]
    congr 1
    · rw [hval]
      cases y 0
      · simp [Nat.testBit_zero]
      · simp [Nat.testBit_zero]
    · rw [← ih (fun i : Fin m => y i.succ), BitString.lowBits_eq_ofFn]
      congr 1
      funext i
      rw [hval, Fin.val_succ, Nat.testBit_succ]
      cases y 0
      · simp
      · simp only [Bool.toNat_true]
        rw [show (1 + 2 * (BitString.equivFin m (fun i : Fin m => y i.succ)).val) / 2 =
            (BitString.equivFin m (fun i : Fin m => y i.succ)).val by omega]

/-- Computing the `w` low-order bits of a binary natural number is computable in poly-time. -/
theorem computableInPolyTime_lowBits :
    ComputableInPolyTime (fun p : ℕ × ℕ => BitString.lowBits p.1 p.2)
      (encPair encUnary encNat) encBits := by
  have hbit : ComputableInPolyTime (fun q : ℕ × ℕ => q.1.testBit q.2)
      (encPair encNat encUnary) encBool :=
    ComputableInPolyTime.binary_testBit
      (ComputableInPolyTime.fst encNat encUnary)
      (ComputableInPolyTime.snd encNat encUnary)
  have hmap : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).map p.2.testBit)
      (encPair encUnary encNat) (encList encBool) :=
    ComputableInPolyTime.mapWith hbit
      (ComputableInPolyTime.snd encUnary encNat)
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary encNat))
  have hbits := (bits_encList_polyTime encBool).2.comp hmap
  have hEq : (fun p : ℕ × ℕ => (List.range p.1).map p.2.testBit) =
      fun p : ℕ × ℕ => BitString.lowBits p.1 p.2 := by
    funext ⟨w, v⟩; rfl
  exact hEq ▸ hbits

end Papers.toc_v013a004
