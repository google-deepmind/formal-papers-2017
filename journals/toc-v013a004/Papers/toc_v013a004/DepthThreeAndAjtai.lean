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
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth-3 Circuit Guessing and Depth-5 Randomized Amplification

This module constructs the constant-depth unbounded fan-in Boolean circuits (`AltFormula` /
`Circuit Unbounded.signature`) used in Section 3 of Murray and Williams (2017):

1. **Decision-tree-to-CNF for `RATM`s**: any predicate on the configuration of a `k`-tape `RATM`
   after `T` steps on an `n`-bit oracle input is computed by a depth-2 CNF (`AltFormula n 2`, root
   `.and`) of size at most `2 ^ T + 1`.
2. **Existential circuit guessing (depth-3 OR-AND-OR)**: given a truth table of length `L ≤ 2 ^ ℓ`
   whose bits (and their negations) are computed by CNFs of size `≤ S_q`, the predicate
   `stringCC (table x) ≤ k` is computed by a depth-3 OR-AND-OR formula (`AltFormula n 3`, root
   `.or`) of size at most `1 + (5 * (ℓ + k + 1) ^ 2) ^ (k + 1) * (1 + 2 ^ ℓ * max S_q 2)`.
3. **Depth-5 merged amplification (Ajtai-style probabilistic construction)**: given a family of
   depth-3 OR-AND-OR formulas `F : R → AltFormula n 3` of size `≤ S` that agrees with a target
   function `f : BitString n → Bool` with gap `(2 / 5, 3 / 5)` over uniform `r : R`, there exists
   a single deterministic depth-5 OR-AND-OR-AND-OR circuit (`depthWith Unbounded.andOrCost ≤ 5`)
   computing `f` of size `≤ O(n ^ 4 * log n * S) + n`.

## Main results

* `Papers.«toc-v013a004».eval_ratmCNF`: `RATM` `T`-step predicate as depth-2 CNF of size
  `≤ 2 ^ T + 1`.
* `Papers.«toc-v013a004».exists_depth_three_stringCC_le`: depth-3 OR-AND-OR formula deciding
  `stringCC (table x) ≤ k`.
* `Papers.«toc-v013a004».exists_depth_five_circuit_of_gap`: depth-5 merged amplification from a
  `(2/5, 3/5)`-gap family of depth-3 OR-AND-OR formulas.
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

/-! ### Part 1: Decision-tree-to-CNF for `RATM` predicates -/

/-- One deterministic step of `M` when the oracle returns `qbit` on a querying state. -/
@[expose] def ratmStepAns {k : ℕ} {State : Type} (M : RATM k State)
    (cfg : RATM.Cfg k State) (qbit : Option Bool) : RATM.Cfg k State :=
  match M.halt cfg.state with
  | some _ => cfg
  | none =>
    let syms : Fin k → Option Bool := fun j => cfg.tapes j (cfg.heads j)
    let (q', writes, moves, aop) := M.trans cfg.state syms cfg.addr.head? qbit
    { state := q'
      tapes := fun j z => if z = cfg.heads j then writes j else cfg.tapes j z
      heads := fun j => moveHead (cfg.heads j) (moves j)
      addr := applyAddrOp aop cfg.addr }

theorem ratmStepAns_of_not_halt {k : ℕ} {State : Type} (M : RATM k State)
    {cfg : RATM.Cfg k State} (qbit : Option Bool) (h : M.halt cfg.state = none) :
    ratmStepAns M cfg qbit =
      let syms : Fin k → Option Bool := fun j => cfg.tapes j (cfg.heads j)
      let (q', writes, moves, aop) := M.trans cfg.state syms cfg.addr.head? qbit
      { state := q'
        tapes := fun j z => if z = cfg.heads j then writes j else cfg.tapes j z
        heads := fun j => moveHead (cfg.heads j) (moves j)
        addr := applyAddrOp aop cfg.addr } := by
  simp [ratmStepAns, h]

theorem ratmStepAns_eq_step {k : ℕ} {State : Type} (M : RATM k State)
    (inp : ℕ → Option Bool) (cfg : RATM.Cfg k State) :
    M.step inp cfg =
      ratmStepAns M cfg (if M.wantsQuery cfg.state then inp (addrVal cfg.addr) else none) := by
  rfl

/-- Prepend a literal to every clause of a depth-2 CNF (`AltFormula n 2`). -/
@[expose] def prependLit {n : ℕ} (lit : Logic.PL.Literal (Fin n)) (f : AltFormula n 2) :
    AltFormula n 2 :=
  f.map (lit :: ·)

theorem prependLit_eq_map {n : ℕ} (lit : Logic.PL.Literal (Fin n)) (f : AltFormula n 2) :
    prependLit lit f = f.map (lit :: ·) := rfl

@[simp] theorem length_prependLit {n : ℕ} (lit : Logic.PL.Literal (Fin n)) (f : AltFormula n 2) :
    (prependLit lit f).length = f.length :=
  List.length_map _

theorem eval_prependLit {n : ℕ} (lit : Logic.PL.Literal (Fin n)) (f : AltFormula n 2)
    (x : BitString n) :
    AltFormula.eval .and (prependLit lit f) x =
      (Logic.PL.Literal.eval x lit || AltFormula.eval .and f x) := by
  induction f with
  | nil => simp [prependLit, AltFormula.eval]
  | cons c cs ih =>
    simp only [prependLit, List.map_cons, AltFormula.eval, List.all_cons, List.any_cons]
    cases hlit : Logic.PL.Literal.eval x lit
    · simp only [Bool.false_or]
      simpa [prependLit, AltFormula.eval, hlit] using congrArg (c.any _ && ·) ih
    · simp only [Bool.true_or, Bool.true_and]
      have htail : (prependLit lit cs).all (fun d => d.any (Logic.PL.Literal.eval x)) = true := by
        have := ih
        simp only [hlit, Bool.true_or] at this
        exact this
      exact htail

/-- Falsifying clauses for `p (M.runFrom (listOracle (List.ofFn x)) t cfg)`, producing a depth-2
CNF (`AltFormula n 2`, root `.and`) with at most `2 ^ t` clauses. -/
@[expose] def ratmCNF {k : ℕ} {State : Type} (M : RATM k State) (n : ℕ)
    (p : RATM.Cfg k State → Bool) : ℕ → RATM.Cfg k State → AltFormula n 2
  | 0, cfg => if p cfg then [] else [[]]
  | t + 1, cfg =>
    match M.halt cfg.state with
    | some _ => ratmCNF M n p t cfg
    | none =>
      if M.wantsQuery cfg.state then
        let a := addrVal cfg.addr
        if h : a < n then
          prependLit (⟨a, h⟩, true) (ratmCNF M n p t (ratmStepAns M cfg (some false))) ++
          prependLit (⟨a, h⟩, false) (ratmCNF M n p t (ratmStepAns M cfg (some true)))
        else
          ratmCNF M n p t (ratmStepAns M cfg none)
      else
        ratmCNF M n p t (ratmStepAns M cfg none)

/-- Every clause in `ratmCNF` has `AltFormula.size = 1`, so `size (ratmCNF ...) = 1 + length`. -/
private theorem size_altFormula_two_eq_one_add_length {n : ℕ} (f : AltFormula n 2) :
    AltFormula.size f = 1 + f.length := by
  have hsum : ∀ cs : List (AltFormula n 1), (cs.map AltFormula.size).sum = cs.length := by
    intro cs
    induction cs with
    | nil => simp
    | cons c tl ih =>
      have hc : AltFormula.size c = 1 := by
        have h0 : ∀ ls : List (AltFormula n 0), (ls.map AltFormula.size).sum = 0 := by
          intro ls; induction ls with
          | nil => rfl
          | cons _ _ _ => simp [AltFormula.size]
        change 1 + (c.map AltFormula.size).sum = 1
        rw [h0]
      simp [hc, ih, Nat.add_comm]
  change 1 + (f.map AltFormula.size).sum = 1 + f.length
  rw [hsum]

/-- `ratmCNF` has at most `2 ^ t` clauses. -/
theorem length_ratmCNF_le {k : ℕ} {State : Type} (M : RATM k State) (n : ℕ)
    (p : RATM.Cfg k State → Bool) (t : ℕ) (cfg : RATM.Cfg k State) :
    (ratmCNF M n p t cfg).length ≤ 2 ^ t := by
  induction t generalizing cfg with
  | zero =>
    simp only [ratmCNF, pow_zero]
    split_ifs <;> simp
  | succ m ih =>
    simp only [ratmCNF]
    cases M.halt cfg.state with
    | some _ =>
      exact (ih cfg).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))
    | none =>
      split_ifs with hq ha
      · rw [List.length_append, length_prependLit, length_prependLit, pow_succ']
        have h1 := ih (ratmStepAns M cfg (some false))
        have h2 := ih (ratmStepAns M cfg (some true))
        omega
      · exact (ih _).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))
      · exact (ih _).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))

/-- `ratmCNF` has gate size at most `2 ^ t + 1`. -/
theorem size_ratmCNF_le {k : ℕ} {State : Type} (M : RATM k State) (n : ℕ)
    (p : RATM.Cfg k State → Bool) (t : ℕ) (cfg : RATM.Cfg k State) :
    AltFormula.size (ratmCNF M n p t cfg) ≤ 2 ^ t + 1 := by
  rw [size_altFormula_two_eq_one_add_length]
  have := length_ratmCNF_le M n p t cfg
  omega

/-- Correctness of `ratmCNF`: evaluating with root `.and` equals `p` after `t` steps on `x`. -/
theorem eval_ratmCNF {k : ℕ} {State : Type} (M : RATM k State) (n : ℕ)
    (p : RATM.Cfg k State → Bool) (t : ℕ) (cfg : RATM.Cfg k State) (x : BitString n) :
    AltFormula.eval .and (ratmCNF M n p t cfg) x =
      p (M.runFrom (listOracle (List.ofFn x)) t cfg) := by
  induction t generalizing cfg with
  | zero =>
    simp only [ratmCNF, RATM.runFrom_zero]
    cases p cfg <;> simp [AltFormula.eval]
  | succ m ih =>
    simp only [ratmCNF, RATM.runFrom_succ]
    rw [ratmStepAns_eq_step]
    cases hh : M.halt cfg.state with
    | some r =>
      have hst : ratmStepAns M cfg
          (if M.wantsQuery cfg.state then listOracle (List.ofFn x) (addrVal cfg.addr) else none) =
          cfg := by simp [ratmStepAns, hh]
      rw [hst]
      exact ih cfg
    | none =>
      by_cases hq : M.wantsQuery cfg.state
      · simp only [hq, ↓reduceIte]
        by_cases ha : addrVal cfg.addr < n
        · simp only [ha, ↓reduceDIte]
          have horacle : listOracle (List.ofFn x) (addrVal cfg.addr) =
              some (x ⟨addrVal cfg.addr, ha⟩) := by
            simp [listOracle_eq_getElem?, ha]
          rw [horacle]
          have happ : ∀ (f₁ f₂ : AltFormula n 2), AltFormula.eval .and (f₁ ++ f₂) x =
                (AltFormula.eval .and f₁ x && AltFormula.eval .and f₂ x) := by
            intro f₁ f₂; simp [AltFormula.eval, List.all_append]
          rw [happ, eval_prependLit, eval_prependLit, ih, ih]
          cases hx : x ⟨addrVal cfg.addr, ha⟩ <;> simp [Logic.PL.Literal.eval, hx]
        · simp only [ha, ↓reduceDIte]
          have horacle : listOracle (List.ofFn x) (addrVal cfg.addr) = none := by
            simp [listOracle_eq_getElem?, ha]
          rw [horacle]
          exact ih _
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        exact ih _

/-! ### Part 2: Finite enumeration of De Morgan circuits of size `≤ k` -/

/-- Explicit finite-type encoding of a De Morgan `Program` of exact size `g` on `ℓ` inputs. -/
private def ProgData (ℓ : ℕ) : ℕ → Type
  | 0 => Unit
  | g + 1 => ProgData ℓ g × (Σ op : Boolean.Op, Fin (Boolean.signature.Arity op) → Wire ℓ g)

private instance (ℓ : ℕ) : ∀ g, Fintype (ProgData ℓ g)
  | 0 => inferInstanceAs (Fintype Unit)
  | g + 1 =>
    let _ := instFintypeProgData ℓ g
    inferInstanceAs (Fintype (ProgData ℓ g ×
      (Σ op : Boolean.Op, Fin (Boolean.signature.Arity op) → Wire ℓ g)))

private def progDataToProgram {ℓ : ℕ} : {g : ℕ} → ProgData ℓ g → Program Boolean.signature ℓ g
  | 0, () => .empty
  | _ + 1, (p, ⟨op, wires⟩) => .gate (progDataToProgram p) ⟨op, wires⟩

private def programToProgData {ℓ : ℕ} : {g : ℕ} → Program Boolean.signature ℓ g → ProgData ℓ g
  | 0, .empty => ()
  | _ + 1, .gate p l => (programToProgData p, ⟨l.op, l.wires⟩)

private theorem progData_left_inv {ℓ g : ℕ} (p : Program Boolean.signature ℓ g) :
    progDataToProgram (programToProgData p) = p := by
  induction p with
  | empty => rfl
  | gate p l ih =>
    cases l
    change Program.gate (progDataToProgram (programToProgData p)) _ = Program.gate p _
    rw [ih]

/-- Finite type of all single-output De Morgan circuits on `ℓ` inputs of size at most `k`. -/
private abbrev BoundedDeMorgan (ℓ k : ℕ) : Type :=
  Σ g : Fin (k + 1), ProgData ℓ g.val × Wire ℓ g.val

private def BoundedDeMorgan.toCircuit {ℓ k : ℕ} (c : BoundedDeMorgan ℓ k) :
    Circuit Boolean.signature ℓ 1 where
  size := c.1.val
  program := progDataToProgram c.2.1
  outputs _ := c.2.2

private theorem card_line_le (ℓ j : ℕ) :
    Fintype.card (Σ op : Boolean.Op, Fin (Boolean.signature.Arity op) → Wire ℓ j) ≤
      5 * (ℓ + j + 1) ^ 2 := by
  rw [Fintype.card_sigma]
  have h1 : ∀ op : Boolean.Op,
      Fintype.card (Fin (Boolean.signature.Arity op) → Wire ℓ j) ≤ (ℓ + j + 1) ^ 2 := by
    intro op
    rw [Fintype.card_fun, Wire.card, Fintype.card_fin]
    cases op with
    | const _ =>
      change (ℓ + j) ^ 0 ≤ (ℓ + j + 1) ^ 2
      rw [pow_zero]; exact Nat.one_le_pow 2 _ (by omega)
    | not =>
      change (ℓ + j) ^ 1 ≤ (ℓ + j + 1) ^ 2
      rw [pow_one]
      exact (by omega : ℓ + j ≤ ℓ + j + 1).trans (Nat.le_self_pow (by norm_num) _)
    | and =>
      change (ℓ + j) ^ 2 ≤ (ℓ + j + 1) ^ 2
      exact Nat.pow_le_pow_left (by omega) 2
    | or =>
      change (ℓ + j) ^ 2 ≤ (ℓ + j + 1) ^ 2
      exact Nat.pow_le_pow_left (by omega) 2
  calc ∑ op : Boolean.Op, Fintype.card (Fin (Boolean.signature.Arity op) → Wire ℓ j)
      ≤ ∑ _op : Boolean.Op, (ℓ + j + 1) ^ 2 := Finset.sum_le_sum fun op _ => h1 op
    _ = 5 * (ℓ + j + 1) ^ 2 := by simp [Boolean.Op.card]

private theorem card_progData_le (ℓ g : ℕ) :
    Fintype.card (ProgData ℓ g) ≤ (5 * (ℓ + g + 1) ^ 2) ^ g := by
  induction g with
  | zero =>
    change Fintype.card Unit ≤ 1
    simp
  | succ m ih =>
    have hprod : Fintype.card (ProgData ℓ (m + 1)) =
        Fintype.card (ProgData ℓ m) *
          Fintype.card (Σ op : Boolean.Op, Fin (Boolean.signature.Arity op) → Wire ℓ m) := by
      exact Fintype.card_prod _ _
    rw [hprod, pow_succ]
    refine Nat.mul_le_mul ?_ ?_
    · exact ih.trans (Nat.pow_le_pow_left (by
        have : ℓ + m + 1 ≤ ℓ + (m + 1) + 1 := by omega
        gcongr) m)
    · exact (card_line_le ℓ m).trans (by
        have : ℓ + m + 1 ≤ ℓ + (m + 1) + 1 := by omega
        gcongr)

private theorem card_boundedDeMorgan_le (ℓ k : ℕ) :
    Fintype.card (BoundedDeMorgan ℓ k) ≤ (5 * (ℓ + k + 1) ^ 2) ^ (k + 1) := by
  rw [Fintype.card_sigma]
  have hterm : ∀ g : Fin (k + 1), Fintype.card (ProgData ℓ g.val × Wire ℓ g.val) ≤
        (5 * (ℓ + k + 1) ^ 2) ^ k * (ℓ + k + 1) := by
    intro g
    rw [Fintype.card_prod, Wire.card]
    have hwire : ℓ + g.val ≤ ℓ + k + 1 := by omega
    have hp : Fintype.card (ProgData ℓ g.val) ≤ (5 * (ℓ + k + 1) ^ 2) ^ k := by
      have h1 := card_progData_le ℓ g.val
      have hbase : 5 * (ℓ + g.val + 1) ^ 2 ≤ 5 * (ℓ + k + 1) ^ 2 := by
        have : ℓ + g.val + 1 ≤ ℓ + k + 1 := by omega
        gcongr
      have hpos : 1 ≤ 5 * (ℓ + k + 1) ^ 2 := by nlinarith
      exact h1.trans ((Nat.pow_le_pow_left hbase g.val).trans
        (Nat.pow_le_pow_right hpos (by omega)))
    exact Nat.mul_le_mul hp hwire
  calc ∑ g : Fin (k + 1), Fintype.card (ProgData ℓ g.val × Wire ℓ g.val)
      ≤ ∑ _g : Fin (k + 1), (5 * (ℓ + k + 1) ^ 2) ^ k * (ℓ + k + 1) :=
        Finset.sum_le_sum fun g _ => hterm g
    _ = (k + 1) * ((5 * (ℓ + k + 1) ^ 2) ^ k * (ℓ + k + 1)) := by simp
    _ = (5 * (ℓ + k + 1) ^ 2) ^ k * ((k + 1) * (ℓ + k + 1)) := by ring
    _ ≤ (5 * (ℓ + k + 1) ^ 2) ^ k * (5 * (ℓ + k + 1) ^ 2) :=
        Nat.mul_le_mul_left _ (by nlinarith)
    _ = (5 * (ℓ + k + 1) ^ 2) ^ (k + 1) := by rw [← pow_succ]

/-! ### Part 3: Depth-3 OR-AND-OR formula for `stringCC (table x) ≤ k` -/

/-- Given a length-`L` truth table family `table : BitString n → List Bool` (`(table x).length = L`,
`L ≤ 2 ^ ℓ`) such that for every `i < L` and target bit `b : Bool` the equality test
`decide ((table x)[i]! = b)` is computed by a depth-2 CNF of size `≤ S_q`, there exists a depth-3
OR-AND-OR formula (`AltFormula n 3`, root `.or`) deciding `stringCC (table x) ≤ k` with size at
most `1 + (5 * (ℓ + k + 1) ^ 2) ^ (k + 1) * (1 + 2 ^ ℓ * max S_q 2)`. -/
theorem exists_depth_three_stringCC_le {n L ℓ k S_q : ℕ}
    (table : BitString n → List Bool)
    (hlen : ∀ x, (table x).length = L) (hℓ : ℓ = Nat.clog 2 L)
    (hcnf : ∀ (i : Fin L) (b : Bool), ∃ F : AltFormula n 2, AltFormula.size F ≤ S_q ∧
      ∀ x, AltFormula.eval .and F x = decide ((table x).getD i.val false = b)) :
    ∃ G : AltFormula n 3, AltFormula.size G ≤
        1 + (5 * (ℓ + k + 1) ^ 2) ^ (k + 1) * (1 + 2 ^ ℓ * max S_q 2) ∧
      ∀ x, AltFormula.eval .or G x = decide (stringCC (table x) ≤ k) := by
  classical
  -- Build CNF for each entry `i : Fin (2 ^ ℓ)` and target bit `b : Bool`
  have hbitCNF : ∀ (i : Fin (2 ^ ℓ)) (b : Bool), ∃ F : AltFormula n 2,
      AltFormula.size F ≤ max S_q 2 ∧
      ∀ x, AltFormula.eval .and F x = decide ((table x).getD i.val false = b) := by
    intro i b
    by_cases hi : i.val < L
    · obtain ⟨F, hFsz, hFev⟩ := hcnf ⟨i.val, hi⟩ b
      exact ⟨F, hFsz.trans (le_max_left _ _), hFev⟩
    · refine ⟨AltFormula.constant n 0 .and (decide (false = b)),
        (AltFormula.size_constant_le n 0 .and _).trans (le_max_right _ _), fun x => ?_⟩
      rw [AltFormula.eval_constant]
      have hget : (table x).getD i.val false = false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlen x]; omega),
          Option.getD_none]
      rw [hget]
  choose bitF hbitF_sz hbitF_ev using hbitCNF
  -- For each bounded circuit `c : BoundedDeMorgan ℓ k`, merge CNFs over all `i : Fin (2 ^ ℓ)`
  let checkCirc (c : BoundedDeMorgan ℓ k) : AltFormula n 2 :=
    AltFormula.merge fun i : Fin (2 ^ ℓ) =>
      bitF i (c.toCircuit.eval interpretation ((BitString.equivFin ℓ).symm i) 0)
  let G : AltFormula n 3 := AltFormula.gate checkCirc
  refine ⟨G, ?_, ?_⟩
  · -- Size bound
    rw [AltFormula.size_gate]
    have hcheck_sz : ∀ c : BoundedDeMorgan ℓ k,
        AltFormula.size (checkCirc c) ≤ 1 + 2 ^ ℓ * max S_q 2 := by
      intro c
      calc AltFormula.size (checkCirc c)
          ≤ 1 + ∑ i : Fin (2 ^ ℓ), AltFormula.size
              (bitF i (c.toCircuit.eval interpretation ((BitString.equivFin ℓ).symm i) 0)) :=
            AltFormula.size_merge_le _
        _ ≤ 1 + ∑ _i : Fin (2 ^ ℓ), max S_q 2 := by
            gcongr; exact hbitF_sz _ _
        _ = 1 + 2 ^ ℓ * max S_q 2 := by simp
    calc 1 + ∑ c : BoundedDeMorgan ℓ k, AltFormula.size (checkCirc c)
        ≤ 1 + ∑ _c : BoundedDeMorgan ℓ k, (1 + 2 ^ ℓ * max S_q 2) := by
          gcongr; exact hcheck_sz _
      _ = 1 + Fintype.card (BoundedDeMorgan ℓ k) * (1 + 2 ^ ℓ * max S_q 2) := by simp
      _ ≤ 1 + (5 * (ℓ + k + 1) ^ 2) ^ (k + 1) * (1 + 2 ^ ℓ * max S_q 2) := by
          gcongr; exact card_boundedDeMorgan_le ℓ k
  · -- Correctness
    intro x
    have hclog_x : Nat.clog 2 (table x).length = ℓ := by rw [hlen x, ← hℓ]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, AltFormula.eval_gate_or]
    simp only [checkCirc, AltFormula.eval_merge_and, hbitF_ev, decide_eq_true_eq]
    simp only [stringCC_eq_complexity]
    rw [complexity_le_iff]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨hclog_x.symm ▸ c.toCircuit, ?_, ?_⟩
      · refine Circuit.computes_single_iff.2 fun y => ?_
        have hcast : ∀ {a b : ℕ} (h : a = b) (C : Circuit Boolean.signature a 1) (z : BitString b),
            (h ▸ C).eval interpretation z 0 = C.eval interpretation (h.symm ▸ z) 0 := by
          intro a b h; subst h; intro _ _; rfl
        rw [hcast hclog_x.symm c.toCircuit y]
        set y' : BitString ℓ := hclog_x ▸ y
        have hi := hc (BitString.equivFin ℓ y')
        simp only [Equiv.symm_apply_apply] at hi
        rw [← hi]
        simp only [padFunction_eval]
        congr 1
        have hval : ∀ {a b : ℕ} (h : a = b) (z : BitString a),
            (BitString.equivFin b (h ▸ z)).val = (BitString.equivFin a z).val := by
          intro a b h; subst h; intro _; rfl
        exact hval hclog_x y
      · have hsz : ∀ {a b : ℕ} (h : a = b) (C : Circuit Boolean.signature a 1),
            (h ▸ C).size = C.size := by intro a b h; subst h; intro _; rfl
        rw [hsz hclog_x.symm c.toCircuit]
        exact Nat.lt_succ_iff.1 c.1.isLt
    · rintro ⟨C, hC_comp, hC_sz⟩
      let C' : Circuit Boolean.signature ℓ 1 := hclog_x ▸ C
      have hC'_sz : C'.size ≤ k := by
        have hsz : ∀ {a b : ℕ} (h : a = b) (D : Circuit Boolean.signature a 1),
            (h ▸ D).size = D.size := by intro a b h; subst h; intro _; rfl
        rwa [hsz hclog_x C]
      refine ⟨⟨⟨C'.size, Nat.lt_succ_of_le hC'_sz⟩,
        (programToProgData C'.program, C'.outputs 0)⟩, fun i => ?_⟩
      have htoC : BoundedDeMorgan.toCircuit
          (⟨⟨C'.size, Nat.lt_succ_of_le hC'_sz⟩,
            (programToProgData C'.program, C'.outputs 0)⟩ : BoundedDeMorgan ℓ k) = C' :=
        Circuit.ext rfl (progData_left_inv C'.program) (funext fun j => by rw [Fin.eq_zero j]; rfl)
      rw [htoC]
      have hcast : ∀ {a b : ℕ} (h : a = b) (D : Circuit Boolean.signature a 1) (z : BitString b),
          (h ▸ D).eval interpretation z 0 = D.eval interpretation (h.symm ▸ z) 0 := by
        intro a b h; subst h; intro _ _; rfl
      rw [hcast hclog_x C ((BitString.equivFin ℓ).symm i)]
      rw [Circuit.computes_single_iff.1 hC_comp]
      simp only [padFunction_eval]
      congr 1
      have hval : ∀ {a b : ℕ} (h : a = b) (z : BitString b),
          (BitString.equivFin a (h.symm ▸ z)).val = (BitString.equivFin b z).val := by
        intro a b h; subst h; intro _; rfl
      rw [hval hclog_x ((BitString.equivFin ℓ).symm i), Equiv.apply_symm_apply]

/-! ### Part 4: Ajtai-style depth-5 merged amplification via probabilistic method -/

/-- Fraction of `ω : Fin k → R` where `∀ j, P (ω j)` equals `(fraction of P) ^ k`. -/
private theorem card_pi_all {R : Type*} [Fintype R] (P : R → Bool) (k : ℕ) :
    (#{ω : Fin k → R | ∀ j, P (ω j) = true} : ℝ) =
      (#{r : R | P r = true} : ℝ) ^ k := by
  have hbij : #{ω : Fin k → R | ∀ j, P (ω j) = true} = #{r : R | P r = true} ^ k := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    conv_rhs => rw [← Fintype.card_fin k, ← Fintype.card_fun]
    exact Fintype.card_congr
      { toFun := fun ⟨ω, hω⟩ j => ⟨ω j, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.mem_filter.1 hω).2 j⟩⟩
        invFun := fun f =>
          ⟨fun j => (f j).1, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            fun j => (Finset.mem_filter.1 (f j).2).2⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
  exact_mod_cast hbij

/-- Fraction of `ω : Fin k → R` where `∃ j, P (ω j)` is `1 - (1 - p)^k`. -/
private theorem card_pi_any_eq {R : Type*} [Fintype R] (P : R → Bool) (k : ℕ) :
    (#{ω : Fin k → R | ∃ j, P (ω j) = true} : ℝ) =
      (Fintype.card R : ℝ) ^ k - (#{r : R | P r = false} : ℝ) ^ k := by
  classical
  have hcompl : #{ω : Fin k → R | ∃ j, P (ω j) = true} +
      #{ω : Fin k → R | ∀ j, (!P (ω j)) = true} = Fintype.card R ^ k := by
    have hdisj : Disjoint (univ.filter fun ω : Fin k → R => ∃ j, P (ω j) = true)
        (univ.filter fun ω : Fin k → R => ∀ j, (!P (ω j)) = true) := by
      rw [Finset.disjoint_filter]
      rintro ω _ ⟨j, hj⟩ hall
      have := hall j; rw [hj] at this; exact Bool.noConfusion this
    rw [← Finset.card_union_of_disjoint hdisj]
    have huniv : (univ.filter fun ω : Fin k → R => ∃ j, P (ω j) = true) ∪
        (univ.filter fun ω : Fin k → R => ∀ j, (!P (ω j)) = true) = univ := by
      ext ω; simp only [mem_union, mem_filter, mem_univ, true_and, Bool.not_eq_true', iff_true]
      by_cases h : ∃ j, P (ω j) = true
      · exact Or.inl h
      · right; intro j; push Not at h
        cases hb : P (ω j)
        · rfl
        · exact absurd hb (h j)
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hall := card_pi_all (fun r => !P r) k
  have hneg_set : (univ.filter fun r : R => (!P r) = true) =
      (univ.filter fun r : R => P r = false) := by ext r; simp
  have hneg_eq : #{r : R | (!P r) = true} = #{r : R | P r = false} := congrArg Finset.card hneg_set
  rw [hneg_eq] at hall
  have hsum_r : (#{ω : Fin k → R | ∃ j, P (ω j) = true} : ℝ) +
      (#{ω : Fin k → R | ∀ j, (!P (ω j)) = true} : ℝ) = (Fintype.card R : ℝ) ^ k := by
    exact_mod_cast hcompl
  linarith

/-- **Depth-5 merged amplification**: given a finite family of depth-3 OR-AND-OR formulas
`F : R → AltFormula n 3` of size `≤ S` such that for every input `x : BitString n`,
- if `f x = true`, at least `3 / 5` of `r : R` satisfy `eval .or (F r) x = true`;
- if `f x = false`, at most `2 / 5` of `r : R` satisfy `eval .or (F r) x = true`;
there exists a single deterministic unbounded fan-in circuit `C` of AND/OR depth at most `5`
computing `f` with size at most
`1 + (n + 2) * (1 + 768 * (n + 2) ^ 3 * (1 + (2 * Nat.clog 2 (n + 2) + 6) * S)) + n`. -/
theorem exists_depth_five_circuit_of_gap {n S : ℕ} {R : Type*} [Fintype R] [Nonempty R]
    (f : BitString n → Bool) (F : R → AltFormula n 3)
    (hF_sz : ∀ r, AltFormula.size (F r) ≤ S)
    (hYes : ∀ x, f x = true →
      (3 / 5 : ℝ) * (Fintype.card R : ℝ) ≤ (#{r : R | AltFormula.eval .or (F r) x = true} : ℝ))
    (hNo : ∀ x, f x = false →
      (#{r : R | AltFormula.eval .or (F r) x = true} : ℝ) ≤ (2 / 5 : ℝ) * (Fintype.card R : ℝ)) :
    ∃ C : Circuit Unbounded.signature n 1, C.Computes Unbounded.interpretation (single f) ∧
      C.depthWith Unbounded.andOrCost ≤ 5 ∧
      C.size ≤
        1 + (n + 2) * (1 + 768 * (n + 2) ^ 3 * (1 + (2 * Nat.clog 2 (n + 2) + 6) * S)) + n := by
  classical
  have hR_pos : (0 : ℝ) < (Fintype.card R : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := R)
  set w : ℕ := 2 * Nat.clog 2 (n + 2) + 6
  set v : ℝ := (3 / 5 : ℝ) ^ w
  set u : ℝ := (2 / 5 : ℝ) ^ w
  have hv_pos : 0 < v := by positivity
  have hu_pos : 0 < u := by positivity
  have hv_le1 : v ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hratio : (8 * (n + 2 : ℝ)) ≤ v / u := by
    have hvu : v / u = (3 / 2 : ℝ) ^ w := by
      simp only [v, u, ← div_pow]; norm_num
    rw [hvu]
    have hpow2 : (2 : ℝ) ^ (Nat.clog 2 (n + 2) + 3) ≤ (3 / 2 : ℝ) ^ w := by
      have hw_eq : w = 2 * (Nat.clog 2 (n + 2) + 3) := by omega
      rw [hw_eq, pow_mul]
      refine pow_le_pow_left₀ (by norm_num) ?_ _
      norm_num
    have hclog : (n + 2 : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (n + 2) := by
      exact_mod_cast Nat.le_pow_clog (by norm_num) (n + 2)
    have : (8 * (n + 2 : ℝ)) ≤ (2 : ℝ) ^ (Nat.clog 2 (n + 2) + 3) := by
      rw [pow_add]; norm_num; linarith
    exact this.trans hpow2
  set t : ℕ := Nat.ceil ((2 * (n + 2 : ℝ)) / v)
  have ht_ge : (2 * (n + 2 : ℝ)) / v ≤ (t : ℝ) := Nat.le_ceil _
  have hvt_ge : 2 * (n + 2 : ℝ) ≤ v * (t : ℝ) := by
    rw [div_le_iff₀ hv_pos] at ht_ge
    linarith
  have ht_le_real : (t : ℝ) ≤ 3 * (n + 2 : ℝ) / v := by
    have h1 : (t : ℝ) < (2 * (n + 2 : ℝ)) / v + 1 := Nat.ceil_lt_add_one (by positivity)
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h2 : (1 : ℝ) ≤ (n + 2 : ℝ) / v := by
      rw [one_le_div hv_pos]; linarith
    have hsum : (2 * (n + 2 : ℝ)) / v + (n + 2 : ℝ) / v = 3 * (n + 2 : ℝ) / v := by ring
    linarith
  have htu_le : (t : ℝ) * u ≤ 1 / 2 := by
    have h1 : (t : ℝ) * u ≤ (3 * (n + 2 : ℝ) / v) * u :=
      mul_le_mul_of_nonneg_right ht_le_real hu_pos.le
    have h2 : (3 * (n + 2 : ℝ) / v) * u = 3 * (n + 2 : ℝ) / (v / u) := by
      field_simp
    rw [h2] at h1
    have h3 : 3 * (n + 2 : ℝ) / (v / u) ≤ 3 * (n + 2 : ℝ) / (8 * (n + 2 : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hratio
    have h4 : 3 * (n + 2 : ℝ) / (8 * (n + 2 : ℝ)) = 3 / 8 := by
      have hne : (n + 2 : ℝ) ≠ 0 := by positivity
      field_simp
    linarith
  have ht_le_nat : t ≤ 768 * (n + 2) ^ 3 := by
    have hv_inv : (1 : ℝ) / v ≤ 256 * (n + 2 : ℝ) ^ 2 := by
      have h53 : (5 / 3 : ℝ) ^ w ≤ (2 : ℝ) ^ w := pow_le_pow_left₀ (by norm_num) (by norm_num) w
      have h1v : (1 : ℝ) / v = (5 / 3 : ℝ) ^ w := by
        simp only [v, one_div, ← inv_pow]; norm_num
      rw [h1v]
      have h2c : (2 : ℝ) ^ Nat.clog 2 (n + 2) ≤ 2 * (n + 2 : ℝ) := by
        have hpos_c : 1 ≤ Nat.clog 2 (n + 2) := by
          have : 1 ≤ Nat.clog 2 2 := by decide
          exact this.trans (Nat.clog_mono_right 2 (by omega))
        have hlt : 2 ^ (Nat.clog 2 (n + 2) - 1) < n + 2 := by
          by_contra hge
          have hle : Nat.clog 2 (n + 2) ≤ Nat.clog 2 (n + 2) - 1 :=
            (Nat.clog_le_iff_le_pow (by norm_num)).2 (Nat.le_of_not_lt hge)
          omega
        have hmul : 2 ^ Nat.clog 2 (n + 2) = 2 * 2 ^ (Nat.clog 2 (n + 2) - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hpos_c]
        have hnat : 2 ^ Nat.clog 2 (n + 2) ≤ 2 * (n + 2) := by omega
        have hnat_r : ((2 ^ Nat.clog 2 (n + 2) : ℕ) : ℝ) ≤ ((2 * (n + 2) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hnat_r
        exact hnat_r
      have hw_pow : (2 : ℝ) ^ w = 64 * ((2 : ℝ) ^ Nat.clog 2 (n + 2)) ^ 2 := by
        have hw_split : w = 6 + Nat.clog 2 (n + 2) * 2 := by omega
        rw [hw_split, pow_add, pow_mul]; norm_num
      calc (5 / 3 : ℝ) ^ w ≤ (2 : ℝ) ^ w := h53
        _ = 64 * ((2 : ℝ) ^ Nat.clog 2 (n + 2)) ^ 2 := hw_pow
        _ ≤ 64 * (2 * (n + 2 : ℝ)) ^ 2 := by gcongr
        _ = 256 * (n + 2 : ℝ) ^ 2 := by ring
    have htr : (t : ℝ) ≤ (768 * (n + 2) ^ 3 : ℕ) := by
      push_cast
      calc (t : ℝ) ≤ 3 * (n + 2 : ℝ) / v := ht_le_real
        _ = 3 * (n + 2 : ℝ) * (1 / v) := by ring
        _ ≤ 3 * (n + 2 : ℝ) * (256 * (n + 2 : ℝ) ^ 2) := by gcongr
        _ = 768 * (n + 2 : ℝ) ^ 3 := by ring
    exact_mod_cast htr
  set s : ℕ := n + 2
  -- Define the candidate depth-5 alternating formula for any sample `ω`
  let Ω := Fin s → Fin t → Fin w → R
  let buildD (ω : Ω) : AltFormula n 5 :=
    AltFormula.gate fun i : Fin s =>
      AltFormula.gate fun j : Fin t =>
        AltFormula.merge fun k : Fin w => F (ω i j k)
  -- Pointwise error probability bound `< 2 ^ (-(n + 1))` for every `x : BitString n`
  have herr_pt : ∀ x : BitString n, (#{ω : Ω | AltFormula.eval .or (buildD ω) x ≠ f x} : ℝ) <
        ((1 / 2 : ℝ) ^ (n + 1)) * (Fintype.card Ω : ℝ) := by
    intro x
    have hΩ_card' : (Fintype.card Ω : ℝ) = (((Fintype.card R : ℝ) ^ w) ^ t) ^ s := by
      simp only [Ω, Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
    -- Let `P_B (σ : Fin w → R)` be `eval .or (merge (F ∘ σ)) x`, i.e., `∃ k, eval .or (F (σ k)) x`
    let PB (σ : Fin w → R) : Bool :=
      AltFormula.eval .or (AltFormula.merge fun k : Fin w => F (σ k)) x
    let PA (τ : Fin t → Fin w → R) : Bool :=
      AltFormula.eval .and (AltFormula.gate fun j : Fin t =>
        AltFormula.merge fun k : Fin w => F (τ j k)) x
    have hPB_iff : ∀ σ, PB σ = true ↔ ∃ k : Fin w, AltFormula.eval .or (F (σ k)) x = true :=
      fun σ => AltFormula.eval_merge_or _ x
    have hPA_iff : ∀ τ, PA τ = true ↔ ∀ j : Fin t, PB (τ j) = true :=
      fun τ => AltFormula.eval_gate_and _ x
    have hD_iff : ∀ ω, AltFormula.eval .or (buildD ω) x = true ↔ ∃ i : Fin s, PA (ω i) = true :=
      fun ω => AltFormula.eval_gate_or _ x
    have hPB_card : (#{σ : Fin w → R | PB σ = true} : ℝ) =
        (Fintype.card R : ℝ) ^ w -
          (#{r : R | AltFormula.eval .or (F r) x = false} : ℝ) ^ w := by
      have hset : (univ.filter fun σ : Fin w → R => PB σ = true) =
          (univ.filter fun σ : Fin w →
            R => ∃ k : Fin w, AltFormula.eval .or (F (σ k)) x = true) := by
        ext σ; simp [hPB_iff]
      rw [hset]
      exact card_pi_any_eq (fun r => AltFormula.eval .or (F r) x) w
    have hPA_card : (#{τ : Fin t → Fin w → R | PA τ = true} : ℝ) =
        (#{σ : Fin w → R | PB σ = true} : ℝ) ^ t := by
      have hset : (univ.filter fun τ : Fin t → Fin w → R => PA τ = true) =
          (univ.filter fun τ : Fin t → Fin w → R => ∀ j : Fin t, PB (τ j) = true) := by
        ext τ; simp [hPA_iff]
      rw [hset]
      exact card_pi_all PB t
    have hsum_R : (#{r : R | AltFormula.eval .or (F r) x = true} : ℝ) +
        (#{r : R | AltFormula.eval .or (F r) x = false} : ℝ) = (Fintype.card R : ℝ) := by
      have hnat : #{r : R | AltFormula.eval .or (F r) x = true} +
          #{r : R | AltFormula.eval .or (F r) x = false} = Fintype.card R := by
        have hdisj : Disjoint (univ.filter fun r : R => AltFormula.eval .or (F r) x = true)
            (univ.filter fun r : R => AltFormula.eval .or (F r) x = false) := by
          rw [Finset.disjoint_filter]; intro r _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
        rw [← Finset.card_union_of_disjoint hdisj]
        have : (univ.filter fun r : R => AltFormula.eval .or (F r) x = true) ∪
            (univ.filter fun r : R => AltFormula.eval .or (F r) x = false) = univ := by
          ext r; simp
        rw [this, Finset.card_univ]
      exact_mod_cast hnat
    cases hfx : f x with
    | true =>
      -- Error is `buildD ω = false`, i.e., `∀ i, PA (ω i) = false`
      have herr_eq : (#{ω : Ω | AltFormula.eval .or (buildD ω) x ≠ true} : ℝ) =
          (#{τ : Fin t → Fin w → R | PA τ = false} : ℝ) ^ s := by
        have hset : (univ.filter fun ω : Ω => AltFormula.eval .or (buildD ω) x ≠ true) =
            (univ.filter fun ω : Ω => ∀ i : Fin s, (!PA (ω i)) = true) := by
          ext ω; simp [hD_iff]
        have hneg_pa : (univ.filter fun τ : Fin t → Fin w → R => (!PA τ) = true) =
            (univ.filter fun τ : Fin t → Fin w → R => PA τ = false) := by ext τ; simp
        rw [hset, card_pi_all (fun τ => !PA τ) s, hneg_pa]
      rw [herr_eq, hΩ_card']
      have hR_false : (#{r : R | AltFormula.eval .or (F r) x = false} : ℝ) ≤
          (2 / 5 : ℝ) * (Fintype.card R : ℝ) := by
        have := hYes x hfx; linarith
      have hPB_ge : (1 - u) * (Fintype.card R : ℝ) ^ w ≤ (#{σ : Fin w → R | PB σ = true} : ℝ) := by
        rw [hPB_card]
        have hpow : (#{r : R | AltFormula.eval .or (F r) x = false} : ℝ) ^ w ≤
            u * (Fintype.card R : ℝ) ^ w := by
          rw [show u * (Fintype.card R : ℝ) ^ w = ((2 / 5 : ℝ) * (Fintype.card R : ℝ)) ^ w by
            simp [u, mul_pow]]
          exact pow_le_pow_left₀ (by positivity) hR_false w
        linarith
      have hPA_ge : (1 - u) ^ t * ((Fintype.card R : ℝ) ^ w) ^ t ≤
          (#{τ : Fin t → Fin w → R | PA τ = true} : ℝ) := by
        rw [hPA_card, ← mul_pow]
        have hu1 : u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        exact pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) hPB_ge t
      have hbern : (1 / 2 : ℝ) ≤ (1 - u) ^ t := by
        have hbern_ind : ∀ m : ℕ, 1 - (m : ℝ) * u ≤ (1 - u) ^ m := by
          intro m
          induction m with
          | zero => simp
          | succ k ih =>
            rw [pow_succ]; push_cast
            have hu1 : u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            have h1 : (1 - (k : ℝ) * u) * (1 - u) ≤ (1 - u) ^ k * (1 - u) :=
              mul_le_mul_of_nonneg_right ih (by linarith)
            have h2 : (0 : ℝ) ≤ (k : ℝ) * u ^ 2 := by positivity
            linarith
        linarith [hbern_ind t]
      have hsum_PA : (#{τ : Fin t → Fin w → R | PA τ = true} : ℝ) +
          (#{τ : Fin t → Fin w → R | PA τ = false} : ℝ) = ((Fintype.card R : ℝ) ^ w) ^ t := by
        have hnat : #{τ : Fin t → Fin w → R | PA τ = true} +
            #{τ : Fin t → Fin w → R | PA τ = false} = (Fintype.card R ^ w) ^ t := by
          have hdisj : Disjoint (univ.filter fun τ : Fin t → Fin w → R => PA τ = true)
              (univ.filter fun τ : Fin t → Fin w → R => PA τ = false) := by
            rw [Finset.disjoint_filter]; intro τ _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
          rw [← Finset.card_union_of_disjoint hdisj]
          have : (univ.filter fun τ : Fin t → Fin w → R => PA τ = true) ∪
              (univ.filter fun τ : Fin t → Fin w → R => PA τ = false) = univ := by
            ext τ; simp
          rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin]
        exact_mod_cast hnat
      have hPA_false_le : (#{τ : Fin t → Fin w → R | PA τ = false} : ℝ) ≤
          (1 / 2 : ℝ) * ((Fintype.card R : ℝ) ^ w) ^ t := by
        have : (1 / 2 : ℝ) * ((Fintype.card R : ℝ) ^ w) ^ t ≤
            (1 - u) ^ t * ((Fintype.card R : ℝ) ^ w) ^ t :=
          mul_le_mul_of_nonneg_right hbern (by positivity)
        linarith
      have hpow_s : (#{τ : Fin t → Fin w → R | PA τ = false} : ℝ) ^ s ≤
          (1 / 2 : ℝ) ^ s * (((Fintype.card R : ℝ) ^ w) ^ t) ^ s := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hPA_false_le s
      have hlt_half : (1 / 2 : ℝ) ^ s < (1 / 2 : ℝ) ^ (n + 1) := by
        have hs_eq : (1 / 2 : ℝ) ^ s = (1 / 2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) :=
          pow_succ (1 / 2 : ℝ) (n + 1)
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
        linarith
      exact lt_of_le_of_lt hpow_s (mul_lt_mul_of_pos_right hlt_half (by positivity))
    | false =>
      -- Error is `buildD ω = true`, i.e., `∃ i, PA (ω i) = true` → union bound `≤ s * Pr[PA] * |Ω|`
      have hunion : (#{ω : Ω | AltFormula.eval .or (buildD ω) x ≠ false} : ℝ) ≤
          (s : ℝ) * (#{τ : Fin t → Fin w → R | PA τ = true} : ℝ) *
            (((Fintype.card R : ℝ) ^ w) ^ t) ^ (s - 1) := by
        have hsub : (univ.filter fun ω : Ω => AltFormula.eval .or (buildD ω) x ≠ false) ⊆
            Finset.biUnion (univ : Finset (Fin s))
              (fun i => univ.filter fun ω : Ω => PA (ω i) = true) := by
          intro ω hω
          simp only [mem_filter, mem_univ, true_and, ne_eq, Bool.not_eq_false] at hω
          obtain ⟨i, hi⟩ := (hD_iff ω).1 hω
          exact mem_biUnion.2 ⟨i, mem_univ i, by simp [hi]⟩
        have hcard_i : ∀ i : Fin s, #{ω : Ω | PA (ω i) = true} =
              #{τ : Fin t → Fin w → R | PA τ = true} *
                ((Fintype.card R ^ w) ^ t) ^ (s - 1) := by
          intro i
          simp only [← Fintype.card_subtype]
          have hcard_eq : Fintype.card {ω : Ω // PA (ω i) = true} =
              Fintype.card ({τ : Fin t → Fin w → R // PA τ = true} ×
                ({j : Fin s // j ≠ i} → Fin t → Fin w → R)) := by
            refine Fintype.card_congr
              { toFun := fun ⟨ω, hω⟩ => (⟨ω i, hω⟩, fun ⟨j, _⟩ => ω j)
                invFun := fun ⟨⟨τ, hτ⟩, rest⟩ =>
                  ⟨fun j => if h : j = i then τ else rest ⟨j, h⟩, by simp [hτ]⟩
                left_inv := fun ⟨ω, _⟩ => Subtype.ext <| funext fun j => by
                  by_cases h : j = i <;> simp [h]
                right_inv := fun ⟨⟨τ, _⟩, rest⟩ =>
                  Prod.ext (Subtype.ext (by simp))
                    (funext fun ⟨j, hj⟩ => by simp [hj]) }
          rw [hcard_eq, Fintype.card_prod, Fintype.card_fun,
            Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
          congr 2
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
        have hle_nat : #{ω : Ω | AltFormula.eval .or (buildD ω) x ≠ false} ≤
            s * (#{τ : Fin t → Fin w → R | PA τ = true} *
              ((Fintype.card R ^ w) ^ t) ^ (s - 1)) := by
          calc #{ω : Ω | AltFormula.eval .or (buildD ω) x ≠ false}
              ≤ ∑ i : Fin s, #{ω : Ω | PA (ω i) = true} :=
                (Finset.card_le_card hsub).trans Finset.card_biUnion_le
            _ = s * (#{τ : Fin t → Fin w → R | PA τ = true} *
                  ((Fintype.card R ^ w) ^ t) ^ (s - 1)) := by
                simp [hcard_i]
        have hle_r : (#{ω : Ω | AltFormula.eval .or (buildD ω) x ≠ false} : ℝ) ≤
            (s : ℝ) * ((#{τ : Fin t → Fin w → R | PA τ = true} : ℝ) *
              (((Fintype.card R : ℝ) ^ w) ^ t) ^ (s - 1)) := by
          exact_mod_cast hle_nat
        linarith
      have hR_false : (3 / 5 : ℝ) * (Fintype.card R : ℝ) ≤
          (#{r : R | AltFormula.eval .or (F r) x = false} : ℝ) := by
        have := hNo x hfx; linarith
      have hPB_le : (#{σ : Fin w → R | PB σ = true} : ℝ) ≤
          (1 - v) * (Fintype.card R : ℝ) ^ w := by
        rw [hPB_card]
        have hpow : v * (Fintype.card R : ℝ) ^ w ≤
            (#{r : R | AltFormula.eval .or (F r) x = false} : ℝ) ^ w := by
          rw [show v * (Fintype.card R : ℝ) ^ w = ((3 / 5 : ℝ) * (Fintype.card R : ℝ)) ^ w by
            simp [v, mul_pow]]
          exact pow_le_pow_left₀ (by positivity) hR_false w
        linarith
      have hPA_le : (#{τ : Fin t → Fin w → R | PA τ = true} : ℝ) ≤
          (1 - v) ^ t * ((Fintype.card R : ℝ) ^ w) ^ t := by
        rw [hPA_card, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hPB_le t
      have h1v_exp : (1 - v) ^ t ≤ (1 / 4 : ℝ) ^ s := by
        have hstep1 : 1 - v ≤ Real.exp (-v) := by
          linarith [Real.add_one_le_exp (-v)]
        have hstep2 : (1 - v) ^ t ≤ Real.exp (-(v * (t : ℝ))) := by
          calc (1 - v) ^ t ≤ (Real.exp (-v)) ^ t := pow_le_pow_left₀ (by linarith) hstep1 t
            _ = Real.exp ((t : ℝ) * (-v)) := (Real.exp_nat_mul (-v) t).symm
            _ = Real.exp (-(v * (t : ℝ))) := by ring_nf
        have hstep3 : Real.exp (-(v * (t : ℝ))) ≤ Real.exp (-(2 * (s : ℝ))) :=
          Real.exp_le_exp.2 (by simp only [s]; push_cast; linarith)
        have hstep4 : Real.exp (-(2 * (s : ℝ))) ≤ (1 / 4 : ℝ) ^ s := by
          have he2 : (4 : ℝ) ≤ Real.exp 2 := by
            have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have h2 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
            rw [← Real.exp_nat_mul] at h2
            norm_num at h2; exact h2
          have hinv : Real.exp (-2) ≤ 1 / 4 := by
            rw [Real.exp_neg, one_div]
            exact inv_anti₀ (by norm_num) he2
          calc Real.exp (-(2 * (s : ℝ))) = Real.exp ((s : ℝ) * (-2)) := by ring_nf
            _ = (Real.exp (-2)) ^ s := Real.exp_nat_mul (-2) s
            _ ≤ (1 / 4 : ℝ) ^ s := pow_le_pow_left₀ (Real.exp_pos _).le hinv s
        exact hstep2.trans (hstep3.trans hstep4)
      have hs_bound : (s : ℝ) * (1 / 4 : ℝ) ^ s < (1 / 2 : ℝ) ^ (n + 1) := by
        have hs_le : (s : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
          have hpow_ge : ∀ m : ℕ, m + 2 ≤ 2 ^ (m + 1) := by
            intro m; induction m with
            | zero => decide
            | succ k ih => rw [pow_succ']; omega
          exact_mod_cast hpow_ge n
        calc (s : ℝ) * (1 / 4 : ℝ) ^ s
            ≤ (2 : ℝ) ^ (n + 1) * (1 / 4 : ℝ) ^ (n + 2) := by gcongr
          _ = (1 / 4 : ℝ) * ((2 : ℝ) * (1 / 4 : ℝ)) ^ (n + 1) := by
              rw [pow_succ, mul_pow]; ring
          _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by norm_num
          _ < (1 / 2 : ℝ) ^ (n + 1) := by
              have : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
              linarith
      have hΩ_split : ((Fintype.card R : ℝ) ^ w) ^ t *
          (((Fintype.card R : ℝ) ^ w) ^ t) ^ (s - 1) = (Fintype.card Ω : ℝ) := by
        rw [hΩ_card', ← pow_succ', show s - 1 + 1 = s by omega]
      calc (#{ω : Ω | AltFormula.eval .or (buildD ω) x ≠ false} : ℝ)
          ≤ (s : ℝ) * (#{τ : Fin t → Fin w → R | PA τ = true} : ℝ) *
              (((Fintype.card R : ℝ) ^ w) ^ t) ^ (s - 1) := hunion
        _ ≤ (s : ℝ) * ((1 - v) ^ t * ((Fintype.card R : ℝ) ^ w) ^ t) *
              (((Fintype.card R : ℝ) ^ w) ^ t) ^ (s - 1) := by gcongr
        _ = (s : ℝ) * (1 - v) ^ t * (Fintype.card Ω : ℝ) := by
              rw [← hΩ_split]; ring
        _ ≤ (s : ℝ) * (1 / 4 : ℝ) ^ s * (Fintype.card Ω : ℝ) := by gcongr
        _ < (1 / 2 : ℝ) ^ (n + 1) * (Fintype.card Ω : ℝ) := by gcongr
  -- Sum over all `2 ^ n` inputs `x : BitString n` to find an error-free `ω : Ω`
  have hsum_lt :
      (∑ ω : Ω, (#{x : BitString n | AltFormula.eval .or (buildD ω) x ≠ f x} : ℝ)) <
        (Fintype.card Ω : ℝ) := by
    have hswap : (∑ ω : Ω, (#{x : BitString n | AltFormula.eval .or (buildD ω) x ≠ f x} : ℝ)) =
        ∑ x : BitString n, (#{ω : Ω | AltFormula.eval .or (buildD ω) x ≠ f x} : ℝ) := by
      simp_rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_comm
    rw [hswap]
    have hlt_each : (∑ x : BitString n, (#{ω : Ω | AltFormula.eval .or (buildD ω) x ≠ f x} : ℝ)) <
        ∑ _x : BitString n, ((1 / 2 : ℝ) ^ (n + 1)) * (Fintype.card Ω : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ => herr_pt x
    have hrhs : (∑ _x : BitString n, ((1 / 2 : ℝ) ^ (n + 1)) * (Fintype.card Ω : ℝ)) =
        (1 / 2 : ℝ) * (Fintype.card Ω : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [pow_succ]
      have h2 : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
      calc (2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) * (Fintype.card Ω : ℝ))
          = ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) * ((1 / 2 : ℝ) * (Fintype.card Ω : ℝ)) := by ring
        _ = (1 / 2 : ℝ) * (Fintype.card Ω : ℝ) := by rw [h2, one_mul]
    have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
      have : Nonempty Ω := ⟨fun _ _ _ => Classical.arbitrary R⟩
      exact_mod_cast Fintype.card_pos (α := Ω)
    linarith
  have hex_good : ∃ ω : Ω, ∀ x : BitString n, AltFormula.eval .or (buildD ω) x = f x := by
    by_contra hall_bad
    push Not at hall_bad
    have hge1 : ∀ ω : Ω, (1 : ℝ) ≤
      (#{x : BitString n | AltFormula.eval .or (buildD ω) x ≠ f x} : ℝ) := by
      intro ω
      obtain ⟨x, hx⟩ := hall_bad ω
      have hpos : 0 < #{x : BitString n | AltFormula.eval .or (buildD ω) x ≠ f x} :=
        Finset.card_pos.2 ⟨x, by simp [hx]⟩
      exact_mod_cast hpos
    have hsum_ge : (Fintype.card Ω : ℝ) ≤
        ∑ ω : Ω, (#{x : BitString n | AltFormula.eval .or (buildD ω) x ≠ f x} : ℝ) := by
      calc (Fintype.card Ω : ℝ) = ∑ _ω : Ω, (1 : ℝ) := by simp
        _ ≤ ∑ ω : Ω, (#{x : BitString n | AltFormula.eval .or (buildD ω) x ≠ f x} : ℝ) :=
            Finset.sum_le_sum fun ω _ => hge1 ω
    linarith
  obtain ⟨ω, hω⟩ := hex_good
  obtain ⟨C, hC_comp, hC_depth, _, hC_size⟩ := AltFormula.exists_circuit .or (buildD ω)
  have hfun_eq : AltFormula.eval .or (buildD ω) = f := funext hω
  rw [hfun_eq] at hC_comp
  refine ⟨C, hC_comp, hC_depth, ?_⟩
  rw [hC_size]
  -- Size bound on `buildD ω`
  have hD_sz : AltFormula.size (buildD ω) ≤
      1 + s * (1 + t * (1 + w * S)) := by
    simp only [buildD, AltFormula.size_gate]
    refine Nat.add_le_add_left ?_ 1
    calc ∑ i : Fin s, (1 + ∑ j : Fin t, AltFormula.size (AltFormula.merge fun k => F (ω i j k)))
        ≤ ∑ _i : Fin s, (1 + t * (1 + w * S)) := by
          refine Finset.sum_le_sum fun i _ => Nat.add_le_add_left ?_ 1
          calc ∑ j : Fin t, AltFormula.size (AltFormula.merge fun k => F (ω i j k))
              ≤ ∑ _j : Fin t, (1 + w * S) := by
                refine Finset.sum_le_sum fun j _ =>
                  (AltFormula.size_merge_le _).trans (Nat.add_le_add_left ?_ 1)
                calc ∑ k : Fin w, AltFormula.size (F (ω i j k))
                    ≤ ∑ _k : Fin w, S := Finset.sum_le_sum fun k _ => hF_sz _
                  _ = w * S := by simp
            _ = t * (1 + w * S) := by simp
      _ = s * (1 + t * (1 + w * S)) := by simp
  calc AltFormula.size (buildD ω) + n
      ≤ 1 + s * (1 + t * (1 + w * S)) + n := Nat.add_le_add_right hD_sz n
    _ ≤ 1 + (n + 2) * (1 + 768 * (n + 2) ^ 3 * (1 + w * S)) + n := by
        gcongr

end Papers.toc_v013a004
