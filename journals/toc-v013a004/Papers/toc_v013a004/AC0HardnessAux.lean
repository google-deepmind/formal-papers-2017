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
public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.MCSP.NP
import Papers.toc_v013a004.SubstringAndEncodings
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Encoding.Basic
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Computability.Circuit.WireNumber
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Tactic.Ring

/-!
# Auxiliary Lemmas for `AC0`-Hardness of `MCSP` (Section 4.2)

Provides bounded-fan-in wire dependency bounds, junta-to-CNF compilation, automatic range validity
of `NC0` reductions from `PARITY` to `MCSP`, and the polynomial-time evaluator / `E`-language
indexing the truth-table bits of `C_N(0^N)` used in Theorem 4.4.

## Main definitions

* `Papers.«toc-v013a004».outDeps`: input coordinates on which an output wire of a circuit depends.
* `Papers.«toc-v013a004».zeroImgBit`: `E`-language bit predicate indexing
  `C_{2^(M/K)}(0^{2^(M/K)})`.

## Main results

* `Papers.«toc-v013a004».nc0_zero_valid_mcsp`: automatic range validity of `NC0` reductions from
  `PARITY` to `MCSP` on `0^N`.
* `Papers.«toc-v013a004».zeroImgLang_mem_E`: membership of the indexed zero-image language in `E`.
* `Papers.«toc-v013a004».complexity_inst0_le_slice_add_two`: circuit complexity of `inst₀.function`
  bounded by the `M`-th slice of the zero-image language plus `2`.
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.MCSP
open Turing Turing.MultiTapeTM

/-! ### Part 1: Bounded-Fan-In Wire Dependencies and Junta CNFs -/

/-- The finite set of input coordinates that a wire of a program depends on. -/
private def progDeps {N : ℕ} : {g : ℕ} → Program Unbounded.signature N g → Wire N g → Finset (Fin N)
  | _, .empty, .input i => {i}
  | _, .gate _ _, .input i => {i}
  | _, .gate P line, .gate k =>
    Fin.lastCases
      (Finset.univ.biUnion fun a => progDeps P (line.wires a))
      (fun j => progDeps P (.gate j))
      k

private theorem progDeps_card_le {N : ℕ} :
    ∀ {g : ℕ} (P : Program Unbounded.signature N g),
      P.FanInAtMost 2 → ∀ w : Wire N g, (progDeps P w).card ≤ 2 ^ (P.wireDepths w)
  | _, .empty, _, .input i => by simp [progDeps, Program.wireDepths]
  | _, .gate P line, hfan, .input i => by simp [progDeps, Program.wireDepths]
  | g + 1, .gate P line, hfan, .gate k => by
    have hfanP : P.FanInAtMost 2 := hfan.1
    have hfanL : Unbounded.signature.Arity line.op ≤ 2 := hfan.2
    refine Fin.lastCases ?_ ?_ k
    · simp only [progDeps, Fin.lastCases_last]
      have hdep_last : (P.gate line).wireDepths (.gate (Fin.last g)) =
          line.depth P.wireDepths := by
        simp [Program.wireDepths, Program.depths]
      rw [hdep_last]
      have hcard_fin : Fintype.card (Fin (Unbounded.signature.Arity line.op)) ≤ 2 := by
        simpa using hfanL
      have hlt_all : ∀ a : Fin (Unbounded.signature.Arity line.op),
          P.wireDepths (line.wires a) + 1 ≤ line.depth P.wireDepths :=
        fun a => line.wireDepth_lt_depth P.wireDepths a
      calc (Finset.univ.biUnion fun a => progDeps P (line.wires a)).card
          ≤ ∑ a : Fin (Unbounded.signature.Arity line.op), (progDeps P (line.wires a)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ a : Fin (Unbounded.signature.Arity line.op), 2 ^ (P.wireDepths (line.wires a)) :=
            Finset.sum_le_sum fun a _ => progDeps_card_le P hfanP (line.wires a)
        _ ≤ ∑ _a : Fin (Unbounded.signature.Arity line.op),
              2 ^ (line.depth P.wireDepths - 1) := by
            refine Finset.sum_le_sum fun a _ => Nat.pow_le_pow_right (by norm_num) ?_
            have := hlt_all a; omega
        _ = Fintype.card (Fin (Unbounded.signature.Arity line.op)) *
              2 ^ (line.depth P.wireDepths - 1) := by simp
        _ ≤ 2 * 2 ^ (line.depth P.wireDepths - 1) := Nat.mul_le_mul_right _ hcard_fin
        _ = 2 ^ (line.depth P.wireDepths) := by
            have hpos : 1 ≤ line.depth P.wireDepths := line.depth_pos P.wireDepths
            rw [← pow_succ', Nat.sub_add_cancel hpos]
    · intro j
      simp only [progDeps, Fin.lastCases_castSucc]
      have hdep_j : (P.gate line).wireDepths (.gate j.castSucc) = P.wireDepths (.gate j) := by
        simp [Program.wireDepths, Program.depths]
      rw [hdep_j]
      exact progDeps_card_le P hfanP (.gate j)

private theorem trace_congr_of_progDeps {N : ℕ} :
    ∀ {g : ℕ} (P : Program Unbounded.signature N g) (x y : BitString N) (w : Wire N g),
      (∀ i ∈ progDeps P w, x i = y i) →
      P.trace Unbounded.interpretation x w = P.trace Unbounded.interpretation y w
  | _, .empty, x, y, .input i, h => by
    simp only [Program.trace_input]
    exact h i (by simp [progDeps])
  | _, .gate P line, x, y, .input i, h => by
    simp only [Program.trace_input]
    exact h i (by simp [progDeps])
  | g + 1, .gate P line, x, y, .gate k, h => by
    refine Fin.lastCases ?_ ?_ k h
    · intro hlast
      simp only [progDeps, Fin.lastCases_last, Finset.mem_biUnion, Finset.mem_univ,
        true_and] at hlast
      simp only [Program.trace_gate_last]
      congr 1
      funext a
      exact trace_congr_of_progDeps P x y (line.wires a) fun i hi => hlast i ⟨a, hi⟩
    · intro j hj
      simp only [progDeps, Fin.lastCases_castSucc] at hj
      change (P.gate line).trace Unbounded.interpretation x (Wire.castSucc (.gate j)) =
        (P.gate line).trace Unbounded.interpretation y (Wire.castSucc (.gate j))
      rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
      exact trace_congr_of_progDeps P x y (.gate j) hj

/-- Input coordinates on which output `j` of a circuit `C` depends. -/
def outDeps {N m : ℕ} (C : Circuit Unbounded.signature N m) (j : Fin m) : Finset (Fin N) :=
  progDeps C.program (C.outputs j)

/-- A fan-in-at-most-2 circuit of depth at most `d` depends on at most `2 ^ d` inputs per output. -/
theorem outDeps_card_le {N m d : ℕ} (C : Circuit Unbounded.signature N m)
    (hfan : C.FanInAtMost 2) (hdep : C.depth ≤ d) (j : Fin m) :
    (outDeps C j).card ≤ 2 ^ d := by
  have h1 := progDeps_card_le C.program hfan (C.outputs j)
  have h2 : C.program.wireDepths (C.outputs j) ≤ d := by
    have hle : C.depthWith 1 ≤ d := by rwa [Circuit.depthWith_one]
    have hj := (Circuit.depthWith_le_iff 1 C).1 hle j
    simpa [Program.wireDepthsWith_one] using hj
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) h2)

/-- Two inputs agreeing on `outDeps C j` produce the same `j`-th output bit of `C`. -/
theorem eval_congr_of_outDeps {N m : ℕ} (C : Circuit Unbounded.signature N m)
    (j : Fin m) {x y : BitString N} (h : ∀ i ∈ outDeps C j, x i = y i) :
    C.eval Unbounded.interpretation x j = C.eval Unbounded.interpretation y j :=
  trace_congr_of_progDeps C.program x y (C.outputs j) h

/-- Every Boolean function on `n` bits depending only on a set `S` of size `≤ k` is computed by a
depth-2 CNF (`AltFormula n 2`, root `.and`) of size at most `2 ^ k + 1`. -/
theorem exists_cnf_of_junta {n k : ℕ} (f : BitString n → Bool) (S : Finset (Fin n))
    (hcard : S.card ≤ k) (hdep : ∀ x y : BitString n, (∀ i ∈ S, x i = y i) → f x = f y) :
    ∃ F : AltFormula n 2, AltFormula.size F ≤ 2 ^ k + 1 ∧
      ∀ x : BitString n, AltFormula.eval .and F x = f x := by
  classical
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let lift : BitString S.card → BitString n := fun z i =>
    if hi : i ∈ S then z (e.symm ⟨i, hi⟩) else false
  let g : BitString S.card → Bool := fun z => f (lift z)
  obtain ⟨F₀, hF₀_sz, hF₀_ev⟩ := AltFormula.exists_depth_two g .and
  refine ⟨AltFormula.mapInputs (fun j => ((e j).1, true)) F₀, ?_, fun x => ?_⟩
  · rw [AltFormula.size_mapInputs]
    exact hF₀_sz.trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by norm_num) hcard) 1)
  · have hmap : AltFormula.eval .and (AltFormula.mapInputs (fun j => ((e j).1, true)) F₀) x =
        AltFormula.eval .and F₀ (fun j => x (e j).1) := by
      have hgen : ∀ (d : ℕ) (op : AltOp) (H : AltFormula S.card d),
          AltFormula.eval op (AltFormula.mapInputs (fun j => ((e j).1, true)) H) x =
            AltFormula.eval op H (fun j => x (e j).1) := by
        intro d
        induction d with
        | zero =>
          intro op l
          simp only [AltFormula.mapInputs, AltFormula.eval, Logic.PL.Literal.eval]
          cases l.2 <;> simp
        | succ d ih =>
          intro op Hs
          cases op
          · induction Hs with
            | nil => rfl
            | cons h hs ihs =>
              simp only [AltFormula.mapInputs, AltFormula.eval, List.map_cons,
                List.all_cons] at ihs ⊢
              rw [ih .or h, ihs]
          · induction Hs with
            | nil => rfl
            | cons h hs ihs =>
              simp only [AltFormula.mapInputs, AltFormula.eval, List.map_cons,
                List.any_cons] at ihs ⊢
              rw [ih .and h, ihs]
      exact hgen 2 .and F₀
    rw [hmap, hF₀_ev]
    apply hdep
    intro i hi
    simp [lift, hi]

/-! ### Part 2: Encoding Layout of `MCSP.encInstance` and Automatic Naturalization -/

private theorem ofBits_bits_eq_self (bs : List Bool)
    (h : bs = [] ∨ bs.getD (bs.length - 1) false = true) : (ofBits bs).bits = bs := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    cases tl with
    | nil =>
      rcases h with hnil | hlast
      · cases hnil
      · simp only [List.length_singleton, Nat.sub_self, List.getD_cons_zero] at hlast
        subst hlast
        rfl
    | cons b' tl' =>
      have hlast : (b' :: tl').getD ((b' :: tl').length - 1) false = true := by
        rcases h with hnil | hlast
        · cases hnil
        · simpa [List.length_cons] using hlast
      have hne : ofBits (b' :: tl') ≠ 0 := by
        intro h0
        have hbits : (ofBits (b' :: tl')).bits = [] := by rw [h0]; rfl
        rw [ih (Or.inr hlast)] at hbits
        cases hbits
      rw [show ofBits (b :: b' :: tl') = Nat.bit b (ofBits (b' :: tl')) from rfl,
        Nat.bits_append_bit _ b (fun h0 => absurd h0 hne), ih (Or.inr hlast)]

/-- Even positions `2 * k` (`k < 2 ^ inst.arity`) in `MCSP.encInstance inst` are `true`. -/
theorem getElem_encInstance_even (inst : MCSP.Instance) {k : ℕ} (hk : k < 2 ^ inst.arity) :
    (MCSP.encInstance inst)[2 * k]'(by
      simp only [MCSP.encInstance_apply, length_encPair, encBits_apply, List.length_ofFn]; omega) =
    true := by
  simp only [MCSP.encInstance_apply, encPair_apply, encBits_apply]
  rw [List.getElem_append_left (by rw [length_frame, List.length_ofFn]; omega), getElem_frame]
  simp [hk]

/-- Odd positions `2 * k + 1` (`k < 2 ^ inst.arity`) in `MCSP.encInstance inst` hold the table. -/
theorem getElem_encInstance_odd (inst : MCSP.Instance) {k : ℕ} (hk : k < 2 ^ inst.arity) :
    (MCSP.encInstance inst)[2 * k + 1]'(by
      simp only [MCSP.encInstance_apply, length_encPair, encBits_apply, List.length_ofFn]; omega) =
    inst.table ⟨k, hk⟩ := by
  simp only [MCSP.encInstance_apply, encPair_apply, encBits_apply]
  rw [List.getElem_append_left (by rw [length_frame, List.length_ofFn]; omega), getElem_frame]
  have hlt : 2 * k + 1 < 2 * 2 ^ inst.arity := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [hlt, hdiv]

/-- Position `2 * 2 ^ inst.arity` in `MCSP.encInstance inst` is the `false` frame separator. -/
theorem getElem_encInstance_sep (inst : MCSP.Instance) :
    (MCSP.encInstance inst)[2 * 2 ^ inst.arity]'(by
      simp only [MCSP.encInstance_apply, length_encPair, encBits_apply, List.length_ofFn]; omega) =
    false := by
  simp only [MCSP.encInstance_apply, encPair_apply, encBits_apply]
  rw [List.getElem_append_left (by rw [length_frame, List.length_ofFn]; omega), getElem_frame]
  simp

/-- Dropping the `2 * 2 ^ inst.arity + 1` framed table bits yields `inst.threshold.bits`. -/
theorem drop_encInstance_eq_bits (inst : MCSP.Instance) :
    (MCSP.encInstance inst).drop (2 * 2 ^ inst.arity + 1) = inst.threshold.bits := by
  simp only [MCSP.encInstance_apply, encPair_apply, encBits_apply, encNat_apply]
  have hlen : (frame (List.ofFn inst.table)).length = 2 * 2 ^ inst.arity + 1 := by
    rw [length_frame, List.length_ofFn]
  rw [List.drop_left' hlen]

private theorem last_bits_eq_true : ∀ {n : ℕ}, n.bits ≠ [] →
    n.bits.getD (n.bits.length - 1) false = true := by
  intro n
  induction n using Nat.binaryRec with
  | zero => intro h; exact absurd rfl h
  | bit b n ih =>
    intro h
    by_cases hn : n = 0
    · subst hn
      cases b
      · exact absurd (by simp : (Nat.bit false 0).bits = []) h
      · rfl
    · rw [Nat.bits_append_bit _ b (fun h0 => absurd h0 hn)]
      have hne : n.bits ≠ [] := by
        intro he
        have hsz := Nat.size_eq_bits_len n
        rw [he, List.length_nil] at hsz
        have hpos := Nat.size_pos.2 (Nat.pos_of_ne_zero hn)
        omega
      have hlen : 0 < n.bits.length := List.length_pos_iff.2 hne
      have hidx : (b :: n.bits).length - 1 = (n.bits.length - 1) + 1 := by simp; omega
      rw [hidx, List.getD_cons_succ]
      exact ih hne

/-- Folding `bne` over `List.ofFn x` equals the parity of the number of `true` coordinates. -/
theorem foldl_bne_ofFn_eq_odd_card_filter :
    ∀ {N : ℕ} (x : BitString N),
      (List.ofFn x).foldl bne false =
        decide ((Finset.univ.filter fun i : Fin N => x i = true).card % 2 = 1)
  | 0, x => by simp
  | N + 1, x => by
    have hfold_acc : ∀ (l : List Bool) (a : Bool), l.foldl bne a = bne a (l.foldl bne false) := by
      intro l
      induction l with
      | nil => intro a; cases a <;> rfl
      | cons b bs ih =>
        intro a
        simp only [List.foldl_cons]
        rw [ih (bne a b), ih (bne false b)]
        cases a <;> cases b <;> cases bs.foldl bne false <;> rfl
    rw [List.ofFn_succ, List.foldl_cons, Bool.false_bne, hfold_acc,
      foldl_bne_ofFn_eq_odd_card_filter (fun i : Fin N => x i.succ)]
    have hcard : (Finset.univ.filter fun i : Fin (N + 1) => x i = true).card =
        (x 0).toNat + (Finset.univ.filter fun i : Fin N => x i.succ = true).card := by
      rw [Fin.univ_succ, Finset.filter_cons]
      cases hx0 : x 0 <;> simp [Finset.filter_map, Finset.card_map, Nat.add_comm]
    rw [hcard]
    set c := (Finset.univ.filter fun i : Fin N => x i.succ = true).card
    cases x 0 <;> by_cases hc : c % 2 = 1
    · simp [hc]
    · simp [hc]
    · have h2 : (1 + c) % 2 ≠ 1 := by omega
      simp [hc, h2]
    · have h2 : (1 + c) % 2 = 1 := by omega
      simp [hc, h2]

private theorem single_true_mem_PARITY {N : ℕ} (i₀ : Fin N) :
    List.ofFn (fun i : Fin N => decide (i = i₀)) ∈ PARITY := by
  rw [mem_PARITY_iff_foldl_bne, foldl_bne_ofFn_eq_odd_card_filter]
  have hfilt : (Finset.univ.filter fun i : Fin N => decide (i = i₀) = true) = {i₀} := by
    ext i; simp
  rw [hfilt, Finset.card_singleton]
  decide

/-- Automatic range-validity of `NC0` reductions from `PARITY` to `MCSP`: whenever
`2 ^ d * (Nat.log 2 L + 2) < N`, the image of `0^N` under `C` must be a valid `MCSP.Instance`
encoding `MCSP.encInstance inst₀` with `inst₀ ∉ MCSP`. -/
theorem nc0_zero_valid_mcsp {N d L : ℕ} (C : Circuit Unbounded.signature N L)
    (hfan : C.FanInAtMost 2) (hdep : C.depth ≤ d)
    (hcorr : ∀ x : BitString N, List.ofFn x ∈ PARITY ↔
      List.ofFn (C.eval Unbounded.interpretation x) ∈ MCSP.encInstance '' MCSP)
    (hN : 2 ^ d * (Nat.log 2 L + 2) < N) :
    ∃ inst₀ : MCSP.Instance,
      List.ofFn (C.eval Unbounded.interpretation fun _ => false) = MCSP.encInstance inst₀ ∧
      inst₀ ∉ MCSP := by
  classical
  set w₀ : List Bool := List.ofFn (C.eval Unbounded.interpretation fun _ => false)
  have hw₀_len : w₀.length = L := List.length_ofFn
  have hw₀_not : w₀ ∉ MCSP.encInstance '' MCSP := by
    intro hmem
    have hpar := (hcorr (fun _ => false)).2 hmem
    have hrep : List.ofFn (fun _ : Fin N => false) = List.replicate N false := by
      apply List.ext_getElem <;> simp
    rw [hrep] at hpar
    exact replicate_false_notMem_PARITY N hpar
  suffices hrange : ∃ inst₀ : MCSP.Instance, w₀ = MCSP.encInstance inst₀ by
    obtain ⟨inst₀, hinst⟩ := hrange
    exact ⟨inst₀, hinst, fun hm => hw₀_not ⟨inst₀, hm, hinst.symm⟩⟩
  by_contra hno
  push Not at hno
  have hex_i0 : ∀ (J : Finset (Fin L)), J.card ≤ Nat.log 2 L + 2 →
      ∃ inst : MCSP.Instance,
        (MCSP.encInstance inst).length = L ∧
        ∀ j ∈ J, (MCSP.encInstance inst)[j.val]? = w₀[j.val]? := by
    intro J hJ
    set S : Finset (Fin N) := J.biUnion (outDeps C)
    have hS : S.card < N := by
      calc S.card ≤ ∑ j ∈ J, (outDeps C j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ J, 2 ^ d := Finset.sum_le_sum fun j _ => outDeps_card_le C hfan hdep j
        _ = J.card * 2 ^ d := by simp
        _ ≤ (Nat.log 2 L + 2) * 2 ^ d := Nat.mul_le_mul_right _ hJ
        _ < N := by rw [mul_comm]; exact hN
    have hne : (Finset.univ \ S).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hem
      have hsub : Finset.univ ⊆ S := Finset.sdiff_eq_empty_iff_subset.1 hem
      have hcard := Finset.card_le_card hsub
      simp only [Finset.card_univ, Fintype.card_fin] at hcard
      omega
    obtain ⟨i₀, hi₀⟩ := hne
    have hi₀_not : i₀ ∉ S := (Finset.mem_sdiff.1 hi₀).2
    let x : BitString N := fun i => decide (i = i₀)
    have hx_mem : List.ofFn (C.eval Unbounded.interpretation x) ∈ MCSP.encInstance '' MCSP :=
      (hcorr x).1 (single_true_mem_PARITY i₀)
    obtain ⟨inst, -, hinst_eq⟩ := hx_mem
    refine ⟨inst, ?_, fun j hj => ?_⟩
    · rw [hinst_eq, List.length_ofFn]
    · have hag : C.eval Unbounded.interpretation x j =
          C.eval Unbounded.interpretation (fun _ => false) j := by
        apply eval_congr_of_outDeps C j
        intro i hi
        have hne_i : i ≠ i₀ := fun heq => hi₀_not (Finset.mem_biUnion.2 ⟨j, hj, heq ▸ hi⟩)
        simp [x, hne_i]
      rw [hinst_eq]
      simp [w₀, j.isLt, hag]
  by_cases hex_f : ∃ k : ℕ, ∃ hk : 2 * k < L, w₀[2 * k]'(by omega) = false
  · set k₀ := Nat.find hex_f
    obtain ⟨hk₀_lt, hk₀_false⟩ := Nat.find_spec hex_f
    have hk₀_min : ∀ k < k₀, ∀ hk : 2 * k < L, w₀[2 * k]'(by omega) = true := by
      intro k hk hlt
      have hnot := Nat.find_min hex_f hk
      push Not at hnot
      cases hb : w₀[2 * k]'(by omega)
      · exact absurd hb (hnot hlt)
      · rfl
    by_cases hpow : ∃ m : ℕ, k₀ = 2 ^ m
    · obtain ⟨m₀, hm₀⟩ := hpow
      have hm₀_lt : 2 * 2 ^ m₀ < L := hm₀ ▸ hk₀_lt
      have hm₀_log : m₀ ≤ Nat.log 2 L :=
        Nat.le_log_of_pow_le (by norm_num) (by omega)
      set tail := w₀.drop (2 * 2 ^ m₀ + 1)
      by_cases htail_ok : tail = [] ∨ tail.getD (tail.length - 1) false = true
      · let tbl : BitString (2 ^ m₀) := fun j => w₀[2 * j.val + 1]'(by omega)
        let inst₀ : MCSP.Instance := ⟨m₀, tbl, ofBits tail⟩
        apply hno inst₀
        apply List.ext_getElem
        · simp only [MCSP.encInstance_apply, length_encPair, encBits_apply, List.length_ofFn,
            encNat_apply, inst₀, ofBits_bits_eq_self tail htail_ok, tail, List.length_drop, hw₀_len]
          omega
        · intro pos hp1 hp2
          simp only [MCSP.encInstance_apply, encPair_apply, encBits_apply, encNat_apply, inst₀,
            ofBits_bits_eq_self tail htail_ok]
          by_cases hltF : pos < 2 * 2 ^ m₀ + 1
          · rw [List.getElem_append_left (by rw [length_frame, List.length_ofFn]; omega),
              getElem_frame]
            by_cases hlt2 : pos < 2 * 2 ^ m₀
            · have hlt2' : pos < 2 * (List.ofFn tbl).length := by simp; omega
              simp only [hlt2', ↓reduceDIte]
              by_cases hev : pos % 2 = 0
              · simp only [hev, ↓reduceIte]
                have hpos_eq : pos = 2 * (pos / 2) := by omega
                have hlt_k0 : pos / 2 < k₀ := by omega
                have := hk₀_min (pos / 2) hlt_k0 (by omega)
                simpa [← hpos_eq] using this
              · simp only [hev, ↓reduceIte, List.getElem_ofFn, tbl]
                congr 1; omega
            · have hlt2' : ¬ pos < 2 * (List.ofFn tbl).length := by simp; omega
              simp only [hlt2', ↓reduceDIte]
              have hpos_eq : pos = 2 * k₀ := by omega
              simpa [hpos_eq] using hk₀_false
          · rw [List.getElem_append_right (by rw [length_frame, List.length_ofFn]; omega)]
            have hfl : (frame (List.ofFn tbl)).length = 2 * 2 ^ m₀ + 1 := by
              rw [length_frame, List.length_ofFn]
            simp only [tail, hfl, List.getElem_drop]
            congr 1; omega
      · push Not at htail_ok
        have htail_len : 0 < tail.length := List.length_pos_iff.2 htail_ok.1
        have hL_gt : 2 * 2 ^ m₀ + 1 < L := by
          simp only [tail, List.length_drop, hw₀_len] at htail_len; omega
        have hlast_f : w₀[L - 1]'(by omega) = false := by
          have h1 := htail_ok.2
          have hidx_eq : 2 * 2 ^ m₀ + 1 + (tail.length - 1) = L - 1 := by
            simp only [tail, List.length_drop, hw₀_len]; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
            Option.getD_some] at h1
          simp only [tail, List.getElem_drop, hidx_eq] at h1
          cases hb : w₀[L - 1]'(by omega)
          · rfl
          · exact absurd hb h1
        let J : Finset (Fin L) :=
          insert ⟨L - 1, by omega⟩
            ((Finset.range (m₀ + 1)).attach.image fun m =>
              ⟨2 * 2 ^ m.1, by
                have hm : m.1 ≤ m₀ := Nat.lt_succ_iff.1 (Finset.mem_range.1 m.2)
                exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hm)).trans_lt
                  hm₀_lt⟩)
        have hJ_card : J.card ≤ Nat.log 2 L + 2 := by
          calc J.card ≤ ((Finset.range (m₀ + 1)).attach.image _).card + 1 :=
                Finset.card_insert_le _ _
            _ ≤ (Finset.range (m₀ + 1)).attach.card + 1 :=
                Nat.add_le_add_right Finset.card_image_le 1
            _ = m₀ + 2 := by simp
            _ ≤ Nat.log 2 L + 2 := by omega
        obtain ⟨inst, hinst_len, hinst⟩ := hex_i0 J hJ_card
        have harity_eq : inst.arity = m₀ := by
          rcases lt_trichotomy inst.arity m₀ with hlt | heq | hgt
          · have h2lt : 2 * 2 ^ inst.arity < L := by
              have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hlt.le
              omega
            have hmemJ : (⟨2 * 2 ^ inst.arity, h2lt⟩ : Fin L) ∈ J :=
              Finset.mem_insert_of_mem (Finset.mem_image.2
                ⟨⟨inst.arity, Finset.mem_range.2 (by omega)⟩, Finset.mem_attach _ _, rfl⟩)
            have h1 := hinst _ hmemJ
            rw [List.getElem?_eq_getElem (by rw [hinst_len]; exact h2lt),
              List.getElem?_eq_getElem (by rw [hw₀_len]; exact h2lt),
              getElem_encInstance_sep inst] at h1
            have h2 := hk₀_min (2 ^ inst.arity)
              (by rw [hm₀]; exact Nat.pow_lt_pow_right (by norm_num) hlt) h2lt
            rw [h2] at h1
            cases h1
          · exact heq
          · have hmemJ : (⟨2 * 2 ^ m₀, hm₀_lt⟩ : Fin L) ∈ J :=
              Finset.mem_insert_of_mem (Finset.mem_image.2
                ⟨⟨m₀, Finset.mem_range.2 (Nat.lt_succ_self m₀)⟩, Finset.mem_attach _ _, rfl⟩)
            have h1 := hinst _ hmemJ
            have hk_lt : 2 ^ m₀ < 2 ^ inst.arity := Nat.pow_lt_pow_right (by norm_num) hgt
            rw [List.getElem?_eq_getElem (by rw [hinst_len]; exact hm₀_lt),
              List.getElem?_eq_getElem (by rw [hw₀_len]; exact hm₀_lt),
              getElem_encInstance_even inst hk_lt] at h1
            have h2 : w₀[2 * 2 ^ m₀]'(by rw [hw₀_len]; exact hm₀_lt) = false := by
              simpa [← hm₀] using hk₀_false
            rw [h2] at h1
            cases h1
        have hbits_len : inst.threshold.bits.length = L - (2 * 2 ^ m₀ + 1) := by
          have hdrop := drop_encInstance_eq_bits inst
          have h := congrArg List.length hdrop
          simp only [List.length_drop, hinst_len, harity_eq] at h
          exact h.symm
        have hbits_ne : inst.threshold.bits ≠ [] := by
          intro hem; rw [hem] at hbits_len; simp at hbits_len; omega
        have hlast_t := last_bits_eq_true hbits_ne
        have hlast_eq := hinst ⟨L - 1, by omega⟩ (Finset.mem_insert_self _ _)
        rw [List.getElem?_eq_getElem (by rw [hinst_len]; omega),
          List.getElem?_eq_getElem (by rw [hw₀_len]; omega), hlast_f] at hlast_eq
        have hinst_last : (MCSP.encInstance inst)[L - 1]'(by rw [hinst_len]; omega) = true := by
          have hdrop := drop_encInstance_eq_bits inst
          have hidx_drop : 2 * 2 ^ inst.arity + 1 + (inst.threshold.bits.length - 1) = L - 1 := by
            rw [harity_eq, hbits_len]; omega
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [hbits_len]; omega), Option.getD_some] at hlast_t
          rw [← hlast_t]
          have := congrArg (fun l => l[inst.threshold.bits.length - 1]?) hdrop
          rw [List.getElem?_drop, hidx_drop,
            List.getElem?_eq_getElem (by rw [hinst_len]; omega),
            List.getElem?_eq_getElem (by rw [hbits_len]; omega)] at this
          exact Option.some.inj this
        rw [hinst_last] at hlast_eq
        cases hlast_eq
    · -- `k₀` is not a power of 2: fix `{2 * k₀} ∪ {2 * 2^m | 2^m < k₀}`
      push Not at hpow
      let J : Finset (Fin L) :=
        insert ⟨2 * k₀, hk₀_lt⟩
          (((Finset.range (Nat.log 2 L + 1)).filter fun m => 2 ^ m < k₀).attach.image fun m =>
            ⟨2 * 2 ^ m.1, by
              have hlt : 2 ^ m.1 < k₀ := (Finset.mem_filter.1 m.2).2
              omega⟩)
      have hJ_card : J.card ≤ Nat.log 2 L + 2 := by
        calc J.card ≤ (((Finset.range (Nat.log 2 L + 1)).filter _).attach.image _).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ ((Finset.range (Nat.log 2 L + 1)).filter _).attach.card + 1 :=
              Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ (Finset.range (Nat.log 2 L + 1)).card + 1 := by
              rw [Finset.card_attach]
              exact Nat.add_le_add_right (Finset.card_filter_le _ _) 1
          _ = Nat.log 2 L + 2 := by simp
      obtain ⟨inst, hinst_len, hinst⟩ := hex_i0 J hJ_card
      have harity_lt_L : 2 * 2 ^ inst.arity < L := by
        have hlen : 2 * 2 ^ inst.arity + 1 ≤ (MCSP.encInstance inst).length := by
          simp only [MCSP.encInstance_apply, length_encPair, encBits_apply, List.length_ofFn]
          omega
        omega
      rcases lt_trichotomy (2 ^ inst.arity) k₀ with hlt | heq | hgt
      · have harity_log : inst.arity < Nat.log 2 L + 1 :=
          Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) (by omega))
        have hmemJ : (⟨2 * 2 ^ inst.arity, harity_lt_L⟩ : Fin L) ∈ J :=
          Finset.mem_insert_of_mem (Finset.mem_image.2
            ⟨⟨inst.arity, Finset.mem_filter.2 ⟨Finset.mem_range.2 harity_log, hlt⟩⟩,
              Finset.mem_attach _ _, rfl⟩)
        have h1 := hinst _ hmemJ
        rw [List.getElem?_eq_getElem (by rw [hinst_len]; exact harity_lt_L),
          List.getElem?_eq_getElem (by rw [hw₀_len]; exact harity_lt_L),
          getElem_encInstance_sep inst, hk₀_min (2 ^ inst.arity) hlt harity_lt_L] at h1
        cases h1
      · exact hpow inst.arity heq.symm
      · have h1 := hinst ⟨2 * k₀, hk₀_lt⟩ (Finset.mem_insert_self _ _)
        rw [List.getElem?_eq_getElem (by rw [hinst_len]; exact hk₀_lt),
          List.getElem?_eq_getElem (by rw [hw₀_len]; exact hk₀_lt),
          getElem_encInstance_even inst hgt, hk₀_false] at h1
        cases h1
  · -- No even position `< L` is `false`: fix `{2 * 2^m | 2 * 2^m < L}`
    push Not at hex_f
    let J : Finset (Fin L) :=
      ((Finset.range (Nat.log 2 L + 1)).filter fun m => 2 * 2 ^ m < L).attach.image fun m =>
        ⟨2 * 2 ^ m.1, by have hm := (Finset.mem_filter.1 m.2).2; exact hm⟩
    have hJ_card : J.card ≤ Nat.log 2 L + 2 := by
      calc J.card ≤ ((Finset.range (Nat.log 2 L + 1)).filter _).attach.card := Finset.card_image_le
        _ ≤ (Finset.range (Nat.log 2 L + 1)).card := by
            rw [Finset.card_attach]; exact Finset.card_filter_le _ _
        _ = Nat.log 2 L + 1 := by simp
        _ ≤ Nat.log 2 L + 2 := by omega
    obtain ⟨inst, hinst_len, hinst⟩ := hex_i0 J hJ_card
    have harity_lt_L : 2 * 2 ^ inst.arity < L := by
      have hlen : 2 * 2 ^ inst.arity + 1 ≤ (MCSP.encInstance inst).length := by
        simp only [MCSP.encInstance_apply, length_encPair, encBits_apply, List.length_ofFn]
        omega
      omega
    have harity_log : inst.arity < Nat.log 2 L + 1 :=
      Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) (by omega))
    have hmemJ : (⟨2 * 2 ^ inst.arity, harity_lt_L⟩ : Fin L) ∈ J :=
      Finset.mem_image.2
        ⟨⟨inst.arity, Finset.mem_filter.2 ⟨Finset.mem_range.2 harity_log, harity_lt_L⟩⟩,
          Finset.mem_attach _ _, rfl⟩
    have h1 := hinst _ hmemJ
    rw [List.getElem?_eq_getElem (by rw [hinst_len]; exact harity_lt_L),
      List.getElem?_eq_getElem (by rw [hw₀_len]; exact harity_lt_L),
      getElem_encInstance_sep inst] at h1
    have htrue : w₀[2 * 2 ^ inst.arity]'(by rw [hw₀_len]; exact harity_lt_L) = true := by
      cases hb : w₀[2 * 2 ^ inst.arity]'(by rw [hw₀_len]; exact harity_lt_L)
      · exact absurd hb (hex_f (2 ^ inst.arity) harity_lt_L)
      · rfl
    rw [htrue] at h1
    cases h1

/-! ### Part 3: Polynomial-Time Evaluation of `EncodedAC0Circuit` and the `E` Language -/

/-- Evaluate one unbounded fan-in gate on the current wire values `vals`. -/
private def evalAC0Gate (vals : List Bool) (g : Unbounded.Op × List ℕ) : Bool :=
  match g.1 with
  | .not => !(vals.getD (g.2.getD 0 0) false)
  | .and _ => g.2.all fun w => vals.getD w false
  | .or _ => g.2.any fun w => vals.getD w false

/-- Evaluate a gate list sequentially from input values `x`. -/
private def evalAC0Gates (x : List Bool) (gates : List (Unbounded.Op × List ℕ)) : List Bool :=
  gates.foldl (fun vals g => vals ++ [evalAC0Gate vals g]) x

/-- Evaluate all output wires of an encoded unbounded fan-in circuit on input bits `x`. -/
private def evalAC0Outputs (x : List Bool)
    (code : List (Unbounded.Op × List ℕ) × List ℕ) : List Bool :=
  let vals := evalAC0Gates x code.1
  code.2.map fun o => vals.getD o false

private theorem evalAC0Gates_code {N : ℕ} :
    ∀ {g : ℕ} (P : Program Unbounded.signature N g) (x : BitString N),
      (evalAC0Gates (List.ofFn x) P.code).length = N + g ∧
      ∀ w : Wire N g,
        (evalAC0Gates (List.ofFn x) P.code).getD w.toNat false =
          P.trace Unbounded.interpretation x w
  | 0, .empty, x => by
    refine ⟨by simp [evalAC0Gates], fun w => ?_⟩
    cases w with
    | input i =>
      simp [evalAC0Gates, Wire.toNat_input, Program.trace_input, List.getD_eq_getElem?_getD]
    | gate k => exact Fin.elim0 k
  | g + 1, .gate P line, x => by
    obtain ⟨hlen, htr⟩ := evalAC0Gates_code P x
    have hfold : evalAC0Gates (List.ofFn x) (P.gate line).code =
        evalAC0Gates (List.ofFn x) P.code ++
          [evalAC0Gate (evalAC0Gates (List.ofFn x) P.code) line.code] := by
      simp [evalAC0Gates, Program.code_gate]
    refine ⟨by rw [hfold, List.length_append, List.length_singleton, hlen]; omega, fun w => ?_⟩
    rw [hfold]
    cases w with
    | input i =>
      rw [Wire.toNat_input, Program.trace_input, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
      simpa [Wire.toNat_input, Program.trace_input, List.getD_eq_getElem?_getD] using
        htr (.input i)
    | gate k =>
      refine Fin.lastCases ?_ ?_ k
      · rw [Wire.toNat_gate, Fin.val_last, Program.trace_gate_last, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega), hlen, Nat.sub_self, List.getElem?_cons_zero,
          Option.getD_some]
        rcases line with ⟨op, wires⟩
        cases op with
        | not =>
          simp only [evalAC0Gate, Line.code, Unbounded.interpretation]
          have h0_lt : 0 < Unbounded.signature.Arity Unbounded.Op.not := by decide
          have hget : (List.ofFn fun a => (wires a).toNat).getD 0 0 = (wires 0).toNat := by
            simp [List.getD_eq_getElem?_getD, h0_lt]
          rw [hget, htr (wires 0)]
        | and m =>
          rw [evalAC0Gate, Line.code, Bool.eq_iff_iff, List.all_eq_true,
            Unbounded.interpretation_and, decide_eq_true_eq]
          constructor
          · intro hall a
            have hmem : (wires a).toNat ∈ List.ofFn (fun b => (wires b).toNat) :=
              List.mem_ofFn.2 ⟨a, rfl⟩
            have h1 := hall _ hmem
            rwa [htr (wires a)] at h1
          · intro hall w hw
            obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hw
            rw [htr (wires a)]
            exact hall a
        | or m =>
          rw [evalAC0Gate, Line.code, Bool.eq_iff_iff, List.any_eq_true,
            Unbounded.interpretation_or, decide_eq_true_eq]
          constructor
          · rintro ⟨w, hw, hval⟩
            obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hw
            exact ⟨a, by rwa [htr (wires a)] at hval⟩
          · rintro ⟨a, ha⟩
            exact ⟨(wires a).toNat, List.mem_ofFn.2 ⟨a, rfl⟩, by rwa [htr (wires a)]⟩
      · intro j
        change (evalAC0Gates (List.ofFn x) P.code ++
            [evalAC0Gate (evalAC0Gates (List.ofFn x) P.code) line.code]).getD
            (Wire.gate j.castSucc).toNat false =
          (P.gate line).trace Unbounded.interpretation x (Wire.castSucc (.gate j))
        rw [Wire.toNat_gate, Fin.val_castSucc, Program.trace_gate_castSucc,
          List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
        simpa [Wire.toNat_gate, List.getD_eq_getElem?_getD] using htr (.gate j)

private theorem evalAC0Outputs_code {N m : ℕ} (C : Circuit Unbounded.signature N m)
    (x : BitString N) :
    evalAC0Outputs (List.ofFn x) C.code = List.ofFn (C.eval Unbounded.interpretation x) := by
  obtain ⟨_, htr⟩ := evalAC0Gates_code C.program x
  apply List.ext_getElem
  · simp [evalAC0Outputs, Circuit.code]
  · intro i hi1 hi2
    simp only [evalAC0Outputs, Circuit.code, List.getElem_map, List.getElem_ofFn]
    exact htr (C.outputs ⟨i, by simpa using hi2⟩)

private theorem computableInPolyTime_isOpAnd' :
    ComputableInPolyTime
      (fun op : Unbounded.Op => match op with | .and _ => true | _ => false)
      Unbounded.encOp encBool := by
  have hstep : ComputableInPolyTime (fun p : Bool × Bool => !p.1)
      (encPair encBool encBool) encBool :=
    ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.fst encBool encBool)
  have hodd : ComputableInPolyTime (fun bs : List Bool => bs.foldl (fun p _ => !p) false)
      encBits encBool :=
    ComputableInPolyTime.foldl' (encA := encBool) (encB := encBool) (encL := encBits)
      (list := id) (init := fun _ => false) (step := fun p _ => !p)
      .id' (ComputableInPolyTime.const false) hstep (B := fun _ => 1) (PolyBounded.const 1)
      (fun _ _ _ => by simp [encBool_apply])
  have hpar (k : ℕ) : (List.replicate k true).foldl (fun p _ => !p) false = decide (k % 2 = 1) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      by_cases h : k % 2 = 1
      · have h2 : (k + 1) % 2 ≠ 1 := by omega
        simp [h, h2]
      · have h2 : (k + 1) % 2 = 1 := by omega
        simp [h, h2]
  refine (hodd.comp (ComputableInPolyTime.of_eq (encIn := Unbounded.encOp) (encOut := encBits)
    fun _ => rfl)).of_enc_eq fun op => ?_
  congr 1
  change (match op with | .and _ => true | _ => false) =
    (List.replicate op.toNat true).foldl (fun p _ => !p) false
  rw [hpar]
  cases op with
  | not => decide
  | and m => simp [Unbounded.Op.toNat]
  | or m => simp [Unbounded.Op.toNat]

private theorem computableInPolyTime_isOpOr' :
    ComputableInPolyTime
      (fun op : Unbounded.Op => match op with | .or _ => true | _ => false)
      Unbounded.encOp encBool := by
  have hne0 : ComputableInPolyTime (fun op : Unbounded.Op => !((Unbounded.encOp op).isEmpty))
      Unbounded.encOp encBool :=
    ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bitsIsEmpty.comp
        (ComputableInPolyTime.of_eq (encIn := Unbounded.encOp) (encOut := encBits) fun _ => rfl))
  refine (hne0.bool_and'
      (ComputableInPolyTime.bool_not.comp computableInPolyTime_isOpAnd')).of_enc_eq fun op => ?_
  cases op with
  | not => simp [Unbounded.encOp, Unbounded.Op.toNat, encUnary_apply]
  | and m => simp [Unbounded.encOp, Unbounded.Op.toNat, encUnary_apply]
  | or m => simp [Unbounded.encOp, Unbounded.Op.toNat, encUnary_apply]

private theorem computableInPolyTime_evalAC0Gate :
    ComputableInPolyTime
      (fun p : List Bool × (Unbounded.Op × List ℕ) => evalAC0Gate p.1 p.2)
      (encPair (encList encBool) (encPair Unbounded.encOp (encList encNat))) encBool := by
  set encG := encPair Unbounded.encOp (encList encNat)
  have hvals := ComputableInPolyTime.fst (encList encBool) encG
  have hg := ComputableInPolyTime.snd (encList encBool) encG
  have hop := (ComputableInPolyTime.fst Unbounded.encOp (encList encNat)).comp hg
  have hws := (ComputableInPolyTime.snd Unbounded.encOp (encList encNat)).comp hg
  have hnotB := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.listGetD_binary (encA := encBool) (encL := encList encBool) false
      hvals ((ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
        (hws.prod (ComputableInPolyTime.const 0))))
  have hget : ComputableInPolyTime
      (fun q : List Bool × ℕ => q.1.getD q.2 false)
      (encPair (encList encBool) encNat) encBool :=
    ComputableInPolyTime.listGetD_binary (encA := encBool) (encL := encList encBool) false
      (ComputableInPolyTime.fst (encList encBool) encNat)
      (ComputableInPolyTime.snd (encList encBool) encNat)
  have horB := ComputableInPolyTime.anyWith hget hvals hws
  have handB := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.anyWith (ComputableInPolyTime.bool_not.comp hget) hvals hws)
  refine ((computableInPolyTime_isOpAnd'.comp hop).ite handB
    ((computableInPolyTime_isOpOr'.comp hop).ite horB hnotB)).of_enc_eq fun p => ?_
  rcases p with ⟨vals, op, ws⟩
  congr 1
  dsimp only [Function.comp_apply]
  cases op with
  | not => simp [evalAC0Gate]
  | and m =>
    rw [evalAC0Gate]
    simp only [↓reduceIte]
    rw [Bool.eq_iff_iff, Bool.not_eq_true', List.any_eq_false, List.all_eq_true]
    simp
  | or m => simp [evalAC0Gate]

private theorem computableInPolyTime_evalAC0Outputs :
    ComputableInPolyTime
      (fun p : List Bool × (List (Unbounded.Op × List ℕ) × List ℕ) =>
        evalAC0Outputs p.1 p.2)
      (encPair (encList encBool)
        (encPair (encList (encPair Unbounded.encOp (encList encNat))) (encList encNat)))
      (encList encBool) := by
  set encG := encPair Unbounded.encOp (encList encNat)
  set encC := encPair (encList encG) (encList encNat)
  have hx := ComputableInPolyTime.fst (encList encBool) encC
  have hc := ComputableInPolyTime.snd (encList encBool) encC
  have hgates := (ComputableInPolyTime.fst (encList encG) (encList encNat)).comp hc
  have houts := (ComputableInPolyTime.snd (encList encG) (encList encNat)).comp hc
  have hstep : ComputableInPolyTime
      (fun q : List Bool × (Unbounded.Op × List ℕ) => q.1 ++ [evalAC0Gate q.1 q.2])
      (encPair (encList encBool) encG) (encList encBool) :=
    (ComputableInPolyTime.listAppend encBool).comp
      ((ComputableInPolyTime.fst (encList encBool) encG).prod
        ((ComputableInPolyTime.cons encBool).comp
          (computableInPolyTime_evalAC0Gate.prod (ComputableInPolyTime.const []))))
  have hvals : ComputableInPolyTime
      (fun p : List Bool × (List (Unbounded.Op × List ℕ) × List ℕ) =>
        evalAC0Gates p.1 p.2.1)
      (encPair (encList encBool) encC) (encList encBool) := by
    refine ComputableInPolyTime.foldl_of_bounded_growth hgates hx hstep (growth := 3) fun v g => ?_
    simp [encList_append, encList_cons, encList_nil, encBool_apply]
  have hget : ComputableInPolyTime
      (fun q : List Bool × ℕ => q.1.getD q.2 false)
      (encPair (encList encBool) encNat) encBool :=
    ComputableInPolyTime.listGetD_binary (encA := encBool) (encL := encList encBool) false
      (ComputableInPolyTime.fst (encList encBool) encNat)
      (ComputableInPolyTime.snd (encList encBool) encNat)
  exact ComputableInPolyTime.mapWith hget hvals houts

/-- Bounded doubling helper for computing `2 ^ (y.length / K)` in unary from `(y, 2 ^ y.length)`. -/
private def powTwoDiv (K : ℕ) (M pad : ℕ) : ℕ :=
  (List.range (M / K)).foldl (fun a _ => min (a + a) pad) 1

private theorem powTwoDiv_eq (K M : ℕ) :
    powTwoDiv K M (2 ^ M) = 2 ^ (M / K) := by
  have hgen : ∀ r, 2 ^ r ≤ 2 ^ M →
      (List.range r).foldl (fun a _ => min (a + a) (2 ^ M)) 1 = 2 ^ r := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih ((Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r)).trans hr)]
      have h2 : 2 ^ r + 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ]; ring
      rw [h2, Nat.min_eq_left hr]
  exact hgen (M / K) (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self M K))

private theorem powTwoDiv_le (K M pad : ℕ) : powTwoDiv K M pad ≤ max pad 1 := by
  have hgen : ∀ l : List ℕ, ∀ init ≤ max pad 1,
      l.foldl (fun a _ => min (a + a) pad) init ≤ max pad 1 := by
    intro l
    induction l with
    | nil => intro init hi; exact hi
    | cons _ tl ih =>
      intro init _
      exact ih _ ((Nat.min_le_right _ _).trans (le_max_left _ _))
  exact hgen (List.range (M / K)) 1 (le_max_right _ _)

private theorem computableInPolyTime_powTwoDiv (K : ℕ) :
    ComputableInPolyTime (fun p : List Bool × ℕ => powTwoDiv K p.1.length p.2)
      (encPair encBits encUnary) encUnary := by
  unfold powTwoDiv
  have hlen := ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encUnary)
  have hq := ComputableInPolyTime.unary_div.comp (hlen.prod (ComputableInPolyTime.const K))
  have hpad := ComputableInPolyTime.snd encBits encUnary
  have hstep : ComputableInPolyTime
      (fun t : (ℕ × ℕ) × ℕ => min (t.1.2 + t.1.2) t.1.1)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
    have hp := ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary
    have hpar := (ComputableInPolyTime.fst encUnary encUnary).comp hp
    have ha := (ComputableInPolyTime.snd encUnary encUnary).comp hp
    have h2a := ComputableInPolyTime.unary_add.comp (ha.prod ha)
    have hle := ComputableInPolyTime.unary_le.comp (h2a.prod hpar)
    refine (hle.ite h2a hpar).of_enc_eq fun t => ?_
    simp [Nat.min_def]
  refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
    (encP := encUnary) (encB := encUnary) (par := fun p : List Bool × ℕ => p.2)
    (list := fun p : List Bool × ℕ => List.range (p.1.length / K)) (init := fun _ => 1)
    (step := fun pad a _ => min (a + a) pad)
    hpad (ComputableInPolyTime.range.comp hq) (ComputableInPolyTime.const 1) hstep
    (B := fun p : List Bool × ℕ => p.2 + 1)
    (by simpa [encUnary_apply] using
      ((ComputableInPolyTime.snd encBits encUnary).polyBounded_length.add (.const 1))) ?_
  intro p i _
  simp only [encUnary_apply, List.length_replicate]
  have hgen : ∀ l : List ℕ, ∀ init ≤ p.2 + 1,
      l.foldl (fun a _ => min (a + a) p.2) init ≤ p.2 + 1 := by
    intro l
    induction l with
    | nil => intro init hi; exact hi
    | cons _ tl ih =>
      intro init _
      exact ih _ ((Nat.min_le_right _ _).trans (Nat.le_succ _))
  exact hgen _ 1 (by omega)

/-- The `E` language indexing the truth-table bits of `C_{2 ^ (M / K)}(0^{2 ^ (M / K)})`. -/
def zeroImgBit (K : ℕ) (gen : ℕ → EncodedAC0Circuit) (p : List Bool × ℕ) : Bool :=
  let N := powTwoDiv K p.1.length p.2
  let code := gen N
  let outs := evalAC0Outputs (List.replicate N false) code.2
  let idx := BitString.boundedBinaryValue (p.2 + 1) p.1.reverse
  outs.getD idx false

/-- Membership of the zero-image language of a `P`-uniform circuit family in `E`. -/
theorem zeroImgLang_mem_E (K : ℕ) (gen : ℕ → EncodedAC0Circuit)
    (hgen : ComputableInPolyTime gen encUnary encAC0Circuit) :
    {y : List Bool | zeroImgBit K gen (y, 2 ^ y.length) = true} ∈ E encBits := by
  refine setOf_mem_E_of_computableInPolyTime_pad (Ψ := zeroImgBit K gen) ?_
  unfold zeroImgBit
  have hN := computableInPolyTime_powTwoDiv K
  have hcode : ComputableInPolyTime (fun p : List Bool × ℕ => gen (powTwoDiv K p.1.length p.2))
      (encPair encBits encUnary) encAC0Circuit := hgen.comp hN
  set encG := encPair Unbounded.encOp (encList encNat)
  have hC2 := (ComputableInPolyTime.snd (encPair encNat encNat)
    (encPair (encList encG) (encList encNat))).comp hcode
  have hzeros : ComputableInPolyTime
      (fun p : List Bool × ℕ => List.replicate (powTwoDiv K p.1.length p.2) false)
      (encPair encBits encUnary) (encList encBool) :=
    ComputableInPolyTime.replicate hN (ComputableInPolyTime.const false)
  have houts := computableInPolyTime_evalAC0Outputs.comp (hzeros.prod hC2)
  have hcap := ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.snd encBits encUnary).prod (ComputableInPolyTime.const 1))
  have hrev := ComputableInPolyTime.bitsReverse.comp (ComputableInPolyTime.fst encBits encUnary)
  have hidx := ComputableInPolyTime.bitsBoundedBinaryValueWithInput hcap hrev
  exact (ComputableInPolyTime.listGetD (encA := encBool) (encL := encList encBool) false).comp
    (houts.prod hidx)

/-- Evaluation of `zeroImgBit` on the `M`-th slice `(List.ofFn x, 2 ^ M)`. -/
theorem zeroImgBit_slice {K M : ℕ} {outLen : ℕ → ℕ}
    {C : ∀ n, Circuit Unbounded.signature n (outLen n)} (x : BitString M) :
    zeroImgBit K (fun n => encodeUnboundedCircuit (C n)) (List.ofFn x, 2 ^ M) =
      (List.ofFn ((C (2 ^ (M / K))).eval Unbounded.interpretation fun _ => false)).getD
        (BitString.equivFin M x).val false := by
  simp only [zeroImgBit, encodeUnboundedCircuit_eq]
  rw [List.length_ofFn, powTwoDiv_eq]
  have hrep : List.replicate (2 ^ (M / K)) false =
      List.ofFn (fun _ : Fin (2 ^ (M / K)) => false) := by
    apply List.ext_getElem <;> simp
  have hle : (BitString.equivFin M x).val ≤ 2 ^ M + 1 := by
    have := (BitString.equivFin M x).isLt; omega
  rw [hrep, evalAC0Outputs_code, BitString.boundedBinaryValue_eq,
    BitString.binaryValue_reverse_ofFn, Nat.min_eq_right hle]

/-- Hardwiring `2 * j + 1` into the `M`-th slice of `zeroImgLang` computes `inst₀.function` with
at most `2` additional gates. -/
theorem complexity_inst0_le_slice_add_two {m₀ M : ℕ} (hmM : m₀ + 1 ≤ M)
    (outs : List Bool) (inst₀ : MCSP.Instance) (hm : inst₀.arity = m₀)
    (heq : outs = MCSP.encInstance inst₀) :
    complexity interpretation (single inst₀.function) ≤
      complexity interpretation (single fun x : BitString M =>
        outs.getD (BitString.equivFin M x).val false) + 2 := by
  subst hm
  let ρ : Fin M → Fin inst₀.arity ⊕ Bool := fun j =>
    if j.val = 0 then .inr true
    else if h : j.val - 1 < inst₀.arity then .inl ⟨j.val - 1, h⟩
    else .inr false
  have hval : ∀ z : BitString inst₀.arity,
      (BitString.equivFin M (substitute ρ z)).val =
        2 * (BitString.equivFin inst₀.arity z).val + 1 := by
    intro z
    rw [BitString.val_equivFin_eq_sum, BitString.val_equivFin_eq_sum]
    have hM_pos : 0 < M := by omega
    let j0 : Fin M := ⟨0, hM_pos⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
    have hj0 : (substitute ρ z j0).toNat * 2 ^ j0.val = 1 := by
      simp [j0, substitute, ρ]
    rw [hj0, add_comm]
    congr 1
    let f : Fin inst₀.arity → Fin M := fun i => ⟨i.val + 1, by omega⟩
    have hf_inj : Function.Injective f := fun a b h =>
      Fin.ext (by have := congrArg Fin.val h; dsimp only [f] at this; omega)
    have hsub : Finset.univ.image f ⊆ Finset.univ.erase j0 := by
      intro j hj
      rcases Finset.mem_image.1 hj with ⟨i, -, rfl⟩
      have hne0 : f i ≠ j0 := fun h => by
        have := congrArg Fin.val h; dsimp only [f, j0] at this; omega
      exact Finset.mem_erase.2 ⟨hne0, Finset.mem_univ _⟩
    have hzero : ∀ j ∈ Finset.univ.erase j0, j ∉ Finset.univ.image f →
        (substitute ρ z j).toNat * 2 ^ j.val = 0 := by
      intro j hj hnot
      have hj_ne : j.val ≠ 0 := fun h0 => (Finset.mem_erase.1 hj).1 (Fin.ext h0)
      have hge : ¬ j.val - 1 < inst₀.arity := by
        intro hlt
        apply hnot
        refine Finset.mem_image.2 ⟨⟨j.val - 1, hlt⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        dsimp only [f]
        omega
      simp [substitute, ρ, hj_ne, hge]
    rw [← Finset.sum_subset hsub hzero, Finset.sum_image (fun a _ b _ h => hf_inj h),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne : i.val + 1 ≠ 0 := by omega
    have hsub1 : (i.val + 1) - 1 = i.val := by omega
    have hρi : ρ (f i) = .inl i := by
      simp only [ρ, f, hne, ↓reduceIte, hsub1, i.isLt, ↓reduceDIte]
    simp only [substitute, hρi, Sum.elim_inl, f, pow_succ']
    ring
  have hfun : inst₀.function = fun z =>
      outs.getD (BitString.equivFin M (substitute ρ z)).val false := by
    funext z
    rw [hval z, heq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by
        simp only [MCSP.encInstance_apply, length_encPair, encBits_apply, List.length_ofFn]
        have := (BitString.equivFin inst₀.arity z).isLt; omega),
      Option.getD_some, getElem_encInstance_odd inst₀ (BitString.equivFin inst₀.arity z).isLt]
    rfl
  rw [hfun]
  exact complexity_substitute_le ρ (fun x : BitString M =>
    outs.getD (BitString.equivFin M x).val false)


end Papers.toc_v013a004
