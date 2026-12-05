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


public import Papers.arxiv_1708_09073.SingleVar
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Notation
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# RPN Encodings and Word-RAM Memory Layout for Theorem 1

This module defines the prefix-free reverse-Polish-notation (RPN) list encodings for
`SingleSmtFormula (Fin d)` and `BoolTS (Fin d)` (`smtToRPN`, `formulaToRPN`, `encodeTSList`),
proves their injectivity and linear/quadratic size bounds, and specifies the fixed-stride
Word-RAM register file, memory layout, and representation invariants used in
`WordRAMThompson.lean`, `WordRAMElimEps.lean`, `WordRAMEmit.lean`, and `PolyTime.lean`.

## Main definitions

* `Papers.arxiv_1708_09073.regexToRPN`, `Papers.arxiv_1708_09073.smtToRPN`: linear-size
  injective RPN encoding of `RegularExpression (Fin d)` and `SingleSmtFormula (Fin d)`.
* `Papers.arxiv_1708_09073.formulaToRPN`, `Papers.arxiv_1708_09073.BoolTSFin`,
  `Papers.arxiv_1708_09073.encodeTSList`: injective list encoding of `Formula` and `BoolTSFin d`.
* `Papers.arxiv_1708_09073.RegsOk`, `Papers.arxiv_1708_09073.HoldsEpsInterval`,
  `Papers.arxiv_1708_09073.EpsZeroFrom`: Word-RAM register and memory representation invariants.

## Main results

* `Papers.arxiv_1708_09073.smtToRPN_injective`, `Papers.arxiv_1708_09073.length_smtToRPN`.
* `Papers.arxiv_1708_09073.formulaToRPN_injective`,
  `Papers.arxiv_1708_09073.encodeTSList_injective`.
* `Papers.arxiv_1708_09073.baseOut_le_maxVal`.
-/

public section

namespace Papers.arxiv_1708_09073

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.WordRAM

/-- Reverse Polish notation (RPN) token stream for a `RegularExpression (Fin d)`:
`0 = zero`, `1 = epsilon`, `2 = plus`, `3 = comp`, `4 = star`, `9 + a = char a`. -/
@[expose] def regexToRPN {d : ℕ} : RegularExpression (Fin d) → List ℕ
  | .zero => [0]
  | .epsilon => [1]
  | .char a => [9 + a.val]
  | .plus P Q => regexToRPN P ++ regexToRPN Q ++ [2]
  | .comp P Q => regexToRPN P ++ regexToRPN Q ++ [3]
  | .star P => regexToRPN P ++ [4]

/-- Reverse Polish notation (RPN) token stream for a single-variable `SMT_RL` formula over `Fin d`:
extends `regexToRPN` with `5 = mem`, `6 = and`, `7 = or`, `8 = not`. -/
@[expose] def smtToRPN {d : ℕ} : SingleSmtFormula (Fin d) → List ℕ
  | .mem r => regexToRPN r ++ [5]
  | .and φ ψ => smtToRPN φ ++ smtToRPN ψ ++ [6]
  | .or φ ψ => smtToRPN φ ++ smtToRPN ψ ++ [7]
  | .not φ => smtToRPN φ ++ [8]

/-- RPN encoding of `.zero`. -/
theorem regexToRPN_zero {d : ℕ} : regexToRPN (.zero : RegularExpression (Fin d)) = [0] := rfl
/-- RPN encoding of `.epsilon`. -/
theorem regexToRPN_epsilon {d : ℕ} :
    regexToRPN (.epsilon : RegularExpression (Fin d)) = [1] := rfl
/-- RPN encoding of `.char a`. -/
@[simp] theorem regexToRPN_char {d : ℕ} (a : Fin d) :
    regexToRPN (.char a : RegularExpression (Fin d)) = [9 + a.val] := rfl
/-- RPN encoding of `.plus P Q`. -/
theorem regexToRPN_plus {d : ℕ} (P Q : RegularExpression (Fin d)) :
    regexToRPN (.plus P Q) = regexToRPN P ++ regexToRPN Q ++ [2] := rfl
/-- RPN encoding of `.comp P Q`. -/
theorem regexToRPN_comp {d : ℕ} (P Q : RegularExpression (Fin d)) :
    regexToRPN (.comp P Q) = regexToRPN P ++ regexToRPN Q ++ [3] := rfl
/-- RPN encoding of `.star P`. -/
theorem regexToRPN_star {d : ℕ} (P : RegularExpression (Fin d)) :
    regexToRPN (.star P) = regexToRPN P ++ [4] := rfl

/-- RPN encoding of `.mem r`. -/
theorem smtToRPN_mem {d : ℕ} (r : RegularExpression (Fin d)) :
    smtToRPN (.mem r) = regexToRPN r ++ [5] := rfl
/-- RPN encoding of `.and φ ψ`. -/
theorem smtToRPN_and {d : ℕ} (φ ψ : SingleSmtFormula (Fin d)) :
    smtToRPN (.and φ ψ) = smtToRPN φ ++ smtToRPN ψ ++ [6] := rfl
/-- RPN encoding of `.or φ ψ`. -/
theorem smtToRPN_or {d : ℕ} (φ ψ : SingleSmtFormula (Fin d)) :
    smtToRPN (.or φ ψ) = smtToRPN φ ++ smtToRPN ψ ++ [7] := rfl
/-- RPN encoding of `.not φ`. -/
theorem smtToRPN_not {d : ℕ} (φ : SingleSmtFormula (Fin d)) :
    smtToRPN (.not φ) = smtToRPN φ ++ [8] := rfl

private def parseSmtStep (d : ℕ)
    (stk : List (RegularExpression (Fin d)) × List (SingleSmtFormula (Fin d))) (tok : ℕ) :
    List (RegularExpression (Fin d)) × List (SingleSmtFormula (Fin d)) :=
  let rs := stk.1
  let ss := stk.2
  match tok with
  | 0 => (.zero :: rs, ss)
  | 1 => (.epsilon :: rs, ss)
  | 2 => match rs with | r₂ :: r₁ :: rest => (.plus r₁ r₂ :: rest, ss) | _ => stk
  | 3 => match rs with | r₂ :: r₁ :: rest => (.comp r₁ r₂ :: rest, ss) | _ => stk
  | 4 => match rs with | r :: rest => (.star r :: rest, ss) | _ => stk
  | 5 => match rs with | r :: rest => (rest, .mem r :: ss) | _ => stk
  | 6 => match ss with | ψ :: φ :: rest => (rs, .and φ ψ :: rest) | _ => stk
  | 7 => match ss with | ψ :: φ :: rest => (rs, .or φ ψ :: rest) | _ => stk
  | 8 => match ss with | φ :: rest => (rs, .not φ :: rest) | _ => stk
  | n + 9 => if h : n < d then (.char ⟨n, h⟩ :: rs, ss) else stk

private theorem foldl_parseSmtStep_regex {d : ℕ} (r : RegularExpression (Fin d))
    (rs : List (RegularExpression (Fin d))) (ss : List (SingleSmtFormula (Fin d))) :
    (regexToRPN r).foldl (parseSmtStep d) (rs, ss) = (r :: rs, ss) := by
  induction r generalizing rs ss with
  | zero => rfl
  | epsilon => rfl
  | char a =>
    simp only [regexToRPN, List.foldl_cons, List.foldl_nil]
    have hadd : 9 + a.val = a.val + 9 := Nat.add_comm 9 a.val
    rw [hadd]
    simp [parseSmtStep, a.isLt]
  | plus P Q ihP ihQ =>
    simp only [regexToRPN, List.foldl_append, ihP, ihQ, List.foldl_cons, List.foldl_nil,
      parseSmtStep]
  | comp P Q ihP ihQ =>
    simp only [regexToRPN, List.foldl_append, ihP, ihQ, List.foldl_cons, List.foldl_nil,
      parseSmtStep]
  | star P ih =>
    simp only [regexToRPN, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, parseSmtStep]

private theorem foldl_parseSmtStep_smt {d : ℕ} (φ : SingleSmtFormula (Fin d))
    (rs : List (RegularExpression (Fin d))) (ss : List (SingleSmtFormula (Fin d))) :
    (smtToRPN φ).foldl (parseSmtStep d) (rs, ss) = (rs, φ :: ss) := by
  induction φ generalizing rs ss with
  | mem r =>
    simp only [smtToRPN, List.foldl_append, foldl_parseSmtStep_regex, List.foldl_cons,
      List.foldl_nil, parseSmtStep]
  | and φ ψ ih₁ ih₂ =>
    simp only [smtToRPN, List.foldl_append, ih₁, ih₂, List.foldl_cons, List.foldl_nil, parseSmtStep]
  | or φ ψ ih₁ ih₂ =>
    simp only [smtToRPN, List.foldl_append, ih₁, ih₂, List.foldl_cons, List.foldl_nil, parseSmtStep]
  | not φ ih =>
    simp only [smtToRPN, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, parseSmtStep]

/-- `smtToRPN` is injective on `SingleSmtFormula (Fin d)`. -/
theorem smtToRPN_injective (d : ℕ) : Function.Injective (smtToRPN (d := d)) := by
  intro φ₁ φ₂ h
  have hfold := congrArg (fun l => l.foldl (parseSmtStep d) ([], [])) h
  rw [foldl_parseSmtStep_smt, foldl_parseSmtStep_smt] at hfold
  exact (List.cons.inj (Prod.mk.inj hfold).2).1

/-- Length of `regexToRPN r` equals `regexSize r`. -/
theorem length_regexToRPN {d : ℕ} (r : RegularExpression (Fin d)) :
    (regexToRPN r).length = regexSize r := by
  induction r with
  | zero => rfl
  | epsilon => rfl
  | char _ => rfl
  | plus P Q ihP ihQ =>
    simp only [regexToRPN, regexSize_plus, List.length_append, List.length_cons,
      List.length_nil]; omega
  | comp P Q ihP ihQ =>
    simp only [regexToRPN, regexSize_comp, List.length_append, List.length_cons,
      List.length_nil]; omega
  | star P ih =>
    simp only [regexToRPN, regexSize_star, List.length_append, List.length_cons,
      List.length_nil]; omega

/-- Length of `smtToRPN φ` equals `φ.size`. -/
theorem length_smtToRPN {d : ℕ} (φ : SingleSmtFormula (Fin d)) :
    (smtToRPN φ).length = φ.size := by
  induction φ with
  | mem r =>
    simp only [smtToRPN, SingleSmtFormula.size_mem, List.length_append, List.length_cons,
      List.length_nil, length_regexToRPN]; omega
  | and φ ψ ih₁ ih₂ =>
    simp only [smtToRPN, SingleSmtFormula.size_and, List.length_append, List.length_cons,
      List.length_nil]; omega
  | or φ ψ ih₁ ih₂ =>
    simp only [smtToRPN, SingleSmtFormula.size_or, List.length_append, List.length_cons,
      List.length_nil]; omega
  | not φ ih =>
    simp only [smtToRPN, SingleSmtFormula.size_not, List.length_append, List.length_cons,
      List.length_nil]; omega

/-- Every token in `regexToRPN r` is bounded by `9 + d`. -/
theorem mem_regexToRPN_le {d : ℕ} (r : RegularExpression (Fin d)) :
    ∀ t ∈ regexToRPN r, t ≤ 9 + d := by
  induction r with
  | zero => intro t ht; simp [regexToRPN] at ht; omega
  | epsilon => intro t ht; simp [regexToRPN] at ht; omega
  | char a =>
    intro t ht
    simp only [regexToRPN, List.mem_singleton] at ht
    have := a.isLt; omega
  | plus P Q ihP ihQ =>
    intro t ht
    simp only [regexToRPN, List.mem_append, List.mem_singleton] at ht
    rcases ht with (h | h) | rfl
    · exact ihP t h
    · exact ihQ t h
    · omega
  | comp P Q ihP ihQ =>
    intro t ht
    simp only [regexToRPN, List.mem_append, List.mem_singleton] at ht
    rcases ht with (h | h) | rfl
    · exact ihP t h
    · exact ihQ t h
    · omega
  | star P ih =>
    intro t ht
    simp only [regexToRPN, List.mem_append, List.mem_singleton] at ht
    rcases ht with h | rfl
    · exact ih t h
    · omega

/-- Every token in `smtToRPN φ` is bounded by `9 + d`. -/
theorem mem_smtToRPN_le {d : ℕ} (φ : SingleSmtFormula (Fin d)) :
    ∀ t ∈ smtToRPN φ, t ≤ 9 + d := by
  induction φ with
  | mem r =>
    intro t ht
    simp only [smtToRPN, List.mem_append, List.mem_singleton] at ht
    rcases ht with h | rfl
    · exact mem_regexToRPN_le r t h
    · omega
  | and φ ψ ih₁ ih₂ =>
    intro t ht
    simp only [smtToRPN, List.mem_append, List.mem_singleton] at ht
    rcases ht with (h | h) | rfl
    · exact ih₁ t h
    · exact ih₂ t h
    · omega
  | or φ ψ ih₁ ih₂ =>
    intro t ht
    simp only [smtToRPN, List.mem_append, List.mem_singleton] at ht
    rcases ht with (h | h) | rfl
    · exact ih₁ t h
    · exact ih₂ t h
    · omega
  | not φ ih =>
    intro t ht
    simp only [smtToRPN, List.mem_append, List.mem_singleton] at ht
    rcases ht with h | rfl
    · exact ih t h
    · omega

/-- RPN token stream for a De Morgan formula `Formula Boolean.signature n`:
`0 = false`, `1 = true`, `2 = not`, `3 = and`, `4 = or`, `5 + i = input i`. -/
@[expose] def formulaToRPN {n : ℕ} : Formula signature n → List ℕ
  | .input i => [5 + i.val]
  | .gate (.const false) _ => [0]
  | .gate (.const true) _ => [1]
  | .gate .not args => formulaToRPN (args 0) ++ [2]
  | .gate .and args => formulaToRPN (args 0) ++ formulaToRPN (args 1) ++ [3]
  | .gate .or args => formulaToRPN (args 0) ++ formulaToRPN (args 1) ++ [4]

private def parseFormulaStep (n : ℕ) (stk : List (Formula signature n)) (tok : ℕ) :
    List (Formula signature n) :=
  match tok with
  | 0 => Formula.const false :: stk
  | 1 => Formula.const true :: stk
  | 2 => match stk with | F :: rest => F.not :: rest | _ => stk
  | 3 => match stk with | G :: F :: rest => F.and G :: rest | _ => stk
  | 4 => match stk with | G :: F :: rest => F.or G :: rest | _ => stk
  | i + 5 => if h : i < n then Formula.input ⟨i, h⟩ :: stk else stk

private theorem foldl_parseFormulaStep {n : ℕ} (F : Formula signature n)
    (stk : List (Formula signature n)) :
    (formulaToRPN F).foldl (parseFormulaStep n) stk = F :: stk := by
  induction F generalizing stk with
  | input i =>
    simp only [formulaToRPN, List.foldl_cons, List.foldl_nil]
    have hadd : 5 + i.val = i.val + 5 := Nat.add_comm 5 i.val
    rw [hadd]
    simp [parseFormulaStep, i.isLt]
  | gate op args ih =>
    cases op with
    | const b =>
      cases b with
      | false =>
        simp only [formulaToRPN, List.foldl_cons, List.foldl_nil, parseFormulaStep]
        congr 1; simp only [Formula.const]; congr 1; funext j; exact Fin.elim0 j
      | true =>
        simp only [formulaToRPN, List.foldl_cons, List.foldl_nil, parseFormulaStep]
        congr 1; simp only [Formula.const]; congr 1; funext j; exact Fin.elim0 j
    | not =>
      simp only [formulaToRPN, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
        parseFormulaStep]
      congr 1; simp only [Formula.not]; congr 1; funext j; fin_cases j; rfl
    | and =>
      simp only [formulaToRPN, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
        parseFormulaStep]
      congr 1; simp only [Formula.and]; congr 1; funext j; fin_cases j <;> rfl
    | or =>
      simp only [formulaToRPN, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
        parseFormulaStep]
      congr 1; simp only [Formula.or]; congr 1; funext j; fin_cases j <;> rfl

/-- `formulaToRPN` is injective on `Formula Boolean.signature n`. -/
theorem formulaToRPN_injective (n : ℕ) : Function.Injective (formulaToRPN (n := n)) := by
  intro F₁ F₂ h
  have hfold := congrArg (fun l => l.foldl (parseFormulaStep n) []) h
  rw [foldl_parseFormulaStep, foldl_parseFormulaStep] at hfold
  exact (List.cons.inj hfold).1

/-- Length of `formulaToRPN F` is linear in `F.size`. -/
theorem formulaToRPN_length_le {n : ℕ} (F : Formula signature n) :
    (formulaToRPN F).length ≤ 2 * F.size + 1 := by
  induction F with
  | input _ => simp [formulaToRPN]
  | gate op args ih =>
    cases op with
    | const b => cases b <;> simp [formulaToRPN]
    | not =>
      have h0 := ih 0
      simp only [formulaToRPN, Formula.size_gate, List.length_append, List.length_singleton,
        Fin.sum_univ_one]
      omega
    | and =>
      have h0 := ih 0
      have h1 := ih 1
      simp only [formulaToRPN, Formula.size_gate, List.length_append, List.length_singleton,
        Fin.sum_univ_two]
      omega
    | or =>
      have h0 := ih 0
      have h1 := ih 1
      simp only [formulaToRPN, Formula.size_gate, List.length_append, List.length_singleton,
        Fin.sum_univ_two]
      omega

/-- Symbolic hardware transition systems over `Fin d` with the canonical minimal bit encoding
`finToBits d`. -/
abbrev BoolTSFin (d : ℕ) :=
  { T : BoolTS (Fin d) // T.symBits = Nat.clog 2 d ∧ HEq T.symEnc (finToBits d) }

/-- Length-prefixed flat list encoding of a `BoolTS (Fin d)`:
`[stateBits, initLen] ++ rpn(init) ++ [propLen] ++ rpn(prop) ++ [transLen] ++ rpn(trans)`. -/
@[expose] def encodeTSList {d : ℕ} (T : BoolTS (Fin d)) : List ℕ :=
  let i := formulaToRPN T.init
  let p := formulaToRPN T.prop
  let t := formulaToRPN T.trans
  [T.stateBits, i.length] ++ i ++ [p.length] ++ p ++ [t.length] ++ t

/-- `encodeTSList` is injective on `BoolTSFin d`. -/
theorem encodeTSList_injective (d : ℕ) :
    Function.Injective (fun T : BoolTSFin d => encodeTSList T.1) := by
  rintro ⟨⟨m₁, k₁, e₁, i₁, p₁, t₁⟩, hk₁, he₁⟩ ⟨⟨m₂, k₂, e₂, i₂, p₂, t₂⟩, hk₂, he₂⟩ h
  dsimp only at hk₁ he₁ hk₂ he₂
  subst hk₁; subst hk₂
  cases eq_of_heq he₁
  cases eq_of_heq he₂
  simp only [encodeTSList, List.append_assoc, List.cons_append, List.nil_append,
    List.cons.injEq] at h
  rcases h with ⟨hm, hilen, hrest⟩
  subst hm
  have h1 := List.append_inj hrest hilen
  have hi := formulaToRPN_injective m₁ h1.1
  subst hi
  have hrest2 := h1.2
  simp only [List.cons.injEq] at hrest2
  rcases hrest2 with ⟨hplen, hrest3⟩
  have h2 := List.append_inj hrest3 hplen
  have hp := formulaToRPN_injective m₁ h2.1
  subst hp
  have hrest4 := h2.2
  simp only [List.cons.injEq] at hrest4
  have ht := formulaToRPN_injective (m₁ + Nat.clog 2 d + m₁) hrest4.2
  subst ht
  rfl

/-- Total length of `encodeTSList T` is bounded linearly by `T.size`. -/
theorem encodeTSList_length_le {d : ℕ} (T : BoolTS (Fin d)) :
    (encodeTSList T).length ≤ 2 * T.size + 7 := by
  have hi := formulaToRPN_length_le T.init
  have hp := formulaToRPN_length_le T.prop
  have ht := formulaToRPN_length_le T.trans
  simp only [encodeTSList, BoolTS.size_eq_sum, List.length_append, List.length_cons,
    List.length_nil]
  omega

/-- `formulaToRPN` on an input wire. -/
@[simp] theorem formulaToRPN_input {n : ℕ} (i : Fin n) :
    formulaToRPN (Formula.input (σ := signature) i) = [5 + i.val] := rfl
/-- `formulaToRPN` on a Boolean negation. -/
theorem formulaToRPN_not {n : ℕ} (F : Formula signature n) :
    formulaToRPN F.not = formulaToRPN F ++ [2] := rfl
/-- `formulaToRPN` on a Boolean conjunction. -/
theorem formulaToRPN_and {n : ℕ} (F G : Formula signature n) :
    formulaToRPN (F.and G) = formulaToRPN F ++ formulaToRPN G ++ [3] := rfl
/-- `formulaToRPN` on a Boolean disjunction. -/
theorem formulaToRPN_or {n : ℕ} (F G : Formula signature n) :
    formulaToRPN (F.or G) = formulaToRPN F ++ formulaToRPN G ++ [4] := rfl

/-- Shift input variable tokens in an RPN formula by `off`. -/
@[expose] def rpnShift (off : ℕ) (l : List ℕ) : List ℕ :=
  l.map fun t => if t < 5 then t else t + off

/-- `rpnShift` on the empty list. -/
@[simp] theorem rpnShift_nil (off : ℕ) : rpnShift off [] = [] := rfl
/-- `rpnShift` on a cons list. -/
theorem rpnShift_cons (off t : ℕ) (l : List ℕ) :
    rpnShift off (t :: l) = (if t < 5 then t else t + off) :: rpnShift off l := rfl
/-- `rpnShift` preserves list length. -/
@[simp] theorem rpnShift_length (off : ℕ) (l : List ℕ) :
    (rpnShift off l).length = l.length :=
  List.length_map _

/-- Emit an RPN left-associated disjunction chain (`[0]` if empty). -/
@[expose] def rpnOrChain : List (List ℕ) → List ℕ
  | [] => [0]
  | a :: t => a ++ t.flatMap fun x => x ++ [4]

/-- `rpnOrChain` on the empty list. -/
@[simp] theorem rpnOrChain_nil : rpnOrChain [] = [0] := rfl
/-- `rpnOrChain` on a non-empty list. -/
theorem rpnOrChain_cons (a : List ℕ) (t : List (List ℕ)) :
    rpnOrChain (a :: t) = a ++ t.flatMap fun x => x ++ [4] := rfl

/-- Emit an RPN left-associated conjunction chain (`[1]` if empty). -/
@[expose] def rpnAndChain : List (List ℕ) → List ℕ
  | [] => [1]
  | a :: t => a ++ t.flatMap fun x => x ++ [3]

/-- `rpnAndChain` on the empty list. -/
@[simp] theorem rpnAndChain_nil : rpnAndChain [] = [1] := rfl
/-- `rpnAndChain` on a non-empty list. -/
theorem rpnAndChain_cons (a : List ℕ) (t : List (List ℕ)) :
    rpnAndChain (a :: t) = a ++ t.flatMap fun x => x ++ [3] := rfl

/-- Emit an RPN biconditional `(f ∧ g) ∨ (¬f ∧ ¬g)`. -/
@[expose] def rpnFormulaIff (f g : List ℕ) : List ℕ :=
  f ++ g ++ [3] ++ f ++ [2] ++ g ++ [2, 3, 4]

/-- Emit the RPN formula for `symEqFormula m k (finToBits d) a`. -/
@[expose] def rpnSymEq (m k a : ℕ) : List ℕ :=
  rpnAndChain ((List.range k).map fun j =>
    if a.testBit j then [5 + (m + j)] else [5 + (m + j), 2])

/-- Renaming variables by an index shift `i ↦ i + off` applies `rpnShift off` to `formulaToRPN`. -/
theorem formulaToRPN_rename_val {n m : ℕ} (f : Fin n → Fin m) (off : ℕ)
    (hf : ∀ i : Fin n, (f i).val = i.val + off) (F : Formula signature n) :
    formulaToRPN (F.rename f) = rpnShift off (formulaToRPN F) := by
  induction F with
  | input i =>
    simp only [Formula.rename, Formula.bind, formulaToRPN, rpnShift, List.map_cons, List.map_nil]
    have hlt : ¬ (5 + i.val < 5) := by omega
    simp only [hlt, ↓reduceIte, hf i]
    congr 1; omega
  | gate op args ih =>
    cases op with
    | const b =>
      cases b <;> simp [Formula.rename, Formula.gate_bind, formulaToRPN, rpnShift]
    | not =>
      change formulaToRPN ((args 0).rename f) ++ [2] =
        rpnShift off (formulaToRPN (args 0) ++ [2])
      rw [ih 0]
      simp [rpnShift]
    | and =>
      change formulaToRPN ((args 0).rename f) ++ formulaToRPN ((args 1).rename f) ++ [3] =
        rpnShift off (formulaToRPN (args 0) ++ formulaToRPN (args 1) ++ [3])
      rw [ih 0, ih 1]
      simp [rpnShift]
    | or =>
      change formulaToRPN ((args 0).rename f) ++ formulaToRPN ((args 1).rename f) ++ [4] =
        rpnShift off (formulaToRPN (args 0) ++ formulaToRPN (args 1) ++ [4])
      rw [ih 0, ih 1]
      simp [rpnShift]

/-- Shifting by `0` leaves an RPN token list unchanged. -/
theorem rpnShift_zero (l : List ℕ) : rpnShift 0 l = l := by
  simp [rpnShift]

/-- Shifting by `a` then `b` equals shifting by `a + b`. -/
theorem rpnShift_add (a b : ℕ) (l : List ℕ) :
    rpnShift b (rpnShift a l) = rpnShift (a + b) l := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [rpnShift, List.map_cons] at ih ⊢
    refine congrArg₂ List.cons ?_ ih
    by_cases hx : x < 5
    · simp [hx]
    · have hxa : ¬ (x + a < 5) := by omega
      simp [hx, hxa, Nat.add_assoc]

/-- `rpnShift` distributes over `List.append`. -/
theorem rpnShift_append (off : ℕ) (l₁ l₂ : List ℕ) :
    rpnShift off (l₁ ++ l₂) = rpnShift off l₁ ++ rpnShift off l₂ :=
  List.map_append

/-- `formulaToRPN` is invariant under `Fin.castAdd`. -/
theorem formulaToRPN_rename_castAdd {n k : ℕ} (F : Formula signature n) :
    formulaToRPN (F.rename (Fin.castAdd k)) = formulaToRPN F := by
  rw [formulaToRPN_rename_val _ 0 (fun _ => by simp), rpnShift_zero]

/-- `formulaToRPN` shifts variable indices by `m` under `Fin.natAdd m`. -/
theorem formulaToRPN_rename_natAdd {n m : ℕ} (F : Formula signature n) :
    formulaToRPN (F.rename (Fin.natAdd m)) = rpnShift m (formulaToRPN F) :=
  formulaToRPN_rename_val _ m (fun i => by simp [Nat.add_comm]) F

private theorem formulaToRPN_foldl_or {n : ℕ} (acc : Formula signature n)
    (l : List (Formula signature n)) :
    formulaToRPN (l.foldl Formula.or acc) =
      formulaToRPN acc ++ (l.map formulaToRPN).flatMap fun x => x ++ [4] := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, Formula.or, formulaToRPN, Matrix.cons_val_zero,
      Matrix.cons_val_one, List.map_cons, List.flatMap_cons, List.append_assoc]

private theorem formulaToRPN_foldl_and {n : ℕ} (acc : Formula signature n)
    (l : List (Formula signature n)) :
    formulaToRPN (l.foldl Formula.and acc) =
      formulaToRPN acc ++ (l.map formulaToRPN).flatMap fun x => x ++ [3] := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, Formula.and, formulaToRPN, Matrix.cons_val_zero,
      Matrix.cons_val_one, List.map_cons, List.flatMap_cons, List.append_assoc]

/-- `formulaToRPN` of `orChain l` equals `rpnOrChain (l.map formulaToRPN)`. -/
theorem formulaToRPN_orChain {n : ℕ} (l : List (Formula signature n)) :
    formulaToRPN (orChain l) = rpnOrChain (l.map formulaToRPN) := by
  cases l with
  | nil => rfl
  | cons a t => simp only [orChain_cons, List.map_cons, rpnOrChain, formulaToRPN_foldl_or]

/-- `formulaToRPN` of `andChain l` equals `rpnAndChain (l.map formulaToRPN)`. -/
theorem formulaToRPN_andChain {n : ℕ} (l : List (Formula signature n)) :
    formulaToRPN (andChain l) = rpnAndChain (l.map formulaToRPN) := by
  cases l with
  | nil => rfl
  | cons a t => simp only [andChain_cons, List.map_cons, rpnAndChain, formulaToRPN_foldl_and]

/-- `formulaToRPN` of `formulaIff F G` equals `rpnFormulaIff (formulaToRPN F) (formulaToRPN G)`. -/
theorem formulaToRPN_formulaIff {n : ℕ} (F G : Formula signature n) :
    formulaToRPN (formulaIff F G) = rpnFormulaIff (formulaToRPN F) (formulaToRPN G) := by
  simp only [formulaIff_eq_or, Formula.or, Formula.and, Formula.not, formulaToRPN, rpnFormulaIff,
    Matrix.cons_val_zero, Matrix.cons_val_one, List.append_assoc, List.cons_append,
    List.nil_append]

/-- Mapping over `List.finRange n` via `Fin.val` matches mapping over `List.range n`. -/
theorem map_finRange_eq_map_range {β : Type*} (n : ℕ) (f : ℕ → β) :
    (List.finRange n).map (fun i : Fin n => f i.val) = (List.range n).map f := by
  apply List.ext_getElem (by simp)
  intro i hi _; simp

/-- Filtering and mapping over `List.finRange n` via `Fin.val` matches `List.range n`. -/
theorem map_filter_finRange_eq {β : Type*} (n : ℕ) (p : ℕ → Bool) (f : ℕ → β) :
    ((List.finRange n).filter fun i : Fin n => p i.val).map (fun i : Fin n => f i.val) =
      ((List.range n).filter p).map f := by
  have hval : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem (by simp)
    intro i hi _; simp
  rw [← hval, List.filter_map, List.map_map]; rfl

/-- `formulaToRPN` of `symEqFormula m (Nat.clog 2 d) (finToBits d) a` equals `rpnSymEq`. -/
theorem formulaToRPN_symEqFormula (d m : ℕ) (a : Fin d) :
    formulaToRPN (symEqFormula m (Nat.clog 2 d) (finToBits d) a) =
      rpnSymEq m (Nat.clog 2 d) a.val := by
  rw [symEqFormula_eq_andChain, formulaToRPN_andChain, List.map_map]
  unfold rpnSymEq
  congr 1
  have hcomp : (formulaToRPN ∘ fun j : Fin (Nat.clog 2 d) =>
      if finToBits d a j then Formula.input (symBitIdx m (Nat.clog 2 d) j)
      else (Formula.input (symBitIdx m (Nat.clog 2 d) j)).not) =
      fun j : Fin (Nat.clog 2 d) =>
        if a.val.testBit j.val then [5 + (m + j.val)] else [5 + (m + j.val), 2] := by
    funext j
    simp only [Function.comp_apply, finToBits_apply]
    by_cases h : a.val.testBit j.val = true <;>
      simp [h, formulaToRPN, Formula.not]
  rw [hcomp]
  exact map_finRange_eq_map_range (Nat.clog 2 d)
    (fun j => if a.val.testBit j = true then [5 + (m + j)] else [5 + (m + j), 2])

/-- Explicit expansion of `rpnFormulaIff`. -/
theorem rpnFormulaIff_eq_append (F G : List ℕ) :
    rpnFormulaIff F G = F ++ G ++ [3] ++ F ++ [2] ++ G ++ [2, 3, 4] := rfl

/-- Explicit expansion of `rpnSymEq` as an `rpnAndChain`. -/
theorem rpnSymEq_eq_andChain (m k a : ℕ) :
    rpnSymEq m k a =
      rpnAndChain ((List.range k).map fun j =>
        if a.testBit j then [5 + (m + j)] else [5 + (m + j), 2]) := rfl

/-- Accumulator form of `rpnOrChain` for streaming emission (`[]` when empty before finalizing). -/
@[expose] def rpnOrStream : List (List ℕ) → List ℕ
  | [] => []
  | a :: t => a ++ t.flatMap fun x => x ++ [4]

/-- `rpnOrStream` on the empty list. -/
@[simp] theorem rpnOrStream_nil : rpnOrStream [] = [] := rfl
/-- `rpnOrStream` on a singleton list. -/
@[simp] theorem rpnOrStream_singleton (a : List ℕ) : rpnOrStream [a] = a := by
  simp [rpnOrStream]
/-- `rpnOrStream` on a non-empty list. -/
theorem rpnOrStream_cons (a : List ℕ) (t : List (List ℕ)) :
    rpnOrStream (a :: t) = a ++ t.flatMap fun x => x ++ [4] := rfl

/-- Accumulator form of `rpnAndChain` for streaming emission (`[]` when empty before finalizing). -/
@[expose] def rpnAndStream : List (List ℕ) → List ℕ
  | [] => []
  | a :: t => a ++ t.flatMap fun x => x ++ [3]

/-- `rpnAndStream` on the empty list. -/
@[simp] theorem rpnAndStream_nil : rpnAndStream [] = [] := rfl
/-- `rpnAndStream` on a singleton list. -/
@[simp] theorem rpnAndStream_singleton (a : List ℕ) : rpnAndStream [a] = a := by
  simp [rpnAndStream]
/-- `rpnAndStream` on a non-empty list. -/
theorem rpnAndStream_cons (a : List ℕ) (t : List (List ℕ)) :
    rpnAndStream (a :: t) = a ++ t.flatMap fun x => x ++ [3] := rfl

/-- Appending one element to `rpnOrStream`. -/
theorem rpnOrStream_append_singleton (ls : List (List ℕ)) (x : List ℕ) :
    rpnOrStream (ls ++ [x]) =
      if ls.isEmpty then x else rpnOrStream ls ++ x ++ [4] := by
  cases ls with
  | nil => simp [rpnOrStream]
  | cons a t =>
    simp [rpnOrStream, List.flatMap_append, List.append_assoc]

/-- Finalizing `rpnOrStream` yields `rpnOrChain`. -/
theorem rpnOrChain_eq_stream (ls : List (List ℕ)) :
    rpnOrChain ls = if ls.isEmpty then [0] else rpnOrStream ls := by
  cases ls <;> rfl

/-- Appending one element to `rpnAndStream`. -/
theorem rpnAndStream_append_singleton (ls : List (List ℕ)) (x : List ℕ) :
    rpnAndStream (ls ++ [x]) =
      if ls.isEmpty then x else rpnAndStream ls ++ x ++ [3] := by
  cases ls with
  | nil => simp [rpnAndStream]
  | cons a t =>
    simp [rpnAndStream, List.flatMap_append, List.append_assoc]

/-- Finalizing `rpnAndStream` yields `rpnAndChain`. -/
theorem rpnAndChain_eq_stream (ls : List (List ℕ)) :
    rpnAndChain ls = if ls.isEmpty then [1] else rpnAndStream ls := by
  cases ls <;> rfl

/-! ### Bitwise `Bool.toNat` and Index-Disjointness Helpers -/

/-- Bitwise AND on `Bool.toNat` equals Boolean AND. -/
theorem land_bool_toNat (a b : Bool) : (a.toNat &&& b.toNat) = (a && b).toNat := by
  cases a <;> cases b <;> rfl

/-- Bitwise OR on `Bool.toNat` equals Boolean OR. -/
theorem lor_bool_toNat (a b : Bool) : (a.toNat ||| b.toNat) = (a || b).toNat := by
  cases a <;> cases b <;> rfl

/-- Distinct pairs `(u₁, v₁) ≠ (u₂, v₂)` with `v₁, v₂ < S` yield distinct flat 2D indices. -/
theorem idx2_ne {S u₁ v₁ u₂ v₂ : ℕ} (hv₁ : v₁ < S) (hv₂ : v₂ < S)
    (hne : u₁ ≠ u₂ ∨ v₁ ≠ v₂) : u₁ * S + v₁ ≠ u₂ * S + v₂ := by
  intro h
  have hu : u₁ = u₂ := by
    by_contra hne_u
    rcases Nat.lt_or_gt_of_ne hne_u with hlt | hgt
    · have : (u₁ + 1) * S ≤ u₂ * S := Nat.mul_le_mul_right S hlt; nlinarith
    · have : (u₂ + 1) * S ≤ u₁ * S := Nat.mul_le_mul_right S hgt; nlinarith
  subst hu
  rcases hne with h1 | h2
  · exact h1 rfl
  · omega

/-- Distinct triples `(u₁, a₁, v₁) ≠ (u₂, a₂, v₂)` with `a < d, v < S` yield distinct 3D indices. -/
theorem idx3_ne {d S u₁ a₁ v₁ u₂ a₂ v₂ : ℕ} (ha₁ : a₁ < d) (ha₂ : a₂ < d)
    (hv₁ : v₁ < S) (hv₂ : v₂ < S) (hne : u₁ ≠ u₂ ∨ a₁ ≠ a₂ ∨ v₁ ≠ v₂) :
    (u₁ * d + a₁) * S + v₁ ≠ (u₂ * d + a₂) * S + v₂ := by
  have h1 : u₁ * d + a₁ ≠ u₂ * d + a₂ ∨ v₁ ≠ v₂ := by
    rcases hne with hu | ha | hv
    · exact .inl (idx2_ne ha₁ ha₂ (.inl hu))
    · exact .inl (idx2_ne ha₁ ha₂ (.inr ha))
    · exact .inr hv
  exact idx2_ne hv₁ hv₂ h1

/-! ### Word-RAM Register File and Fixed-Stride Memory Layout -/

/-- Input length `L`. -/
abbrev rL : Fin 26 := 0
/-- State stride `S = 2 * L`. -/
abbrev rS : Fin 26 := 1
/-- Base address of regex stack `lo` array. -/
abbrev rStkLo : Fin 26 := 2
/-- Base address of regex stack `len` array. -/
abbrev rStkLen : Fin 26 := 3
/-- Base address of global `start` bit array. -/
abbrev rStart : Fin 26 := 4
/-- Base address of global `accept` bit array. -/
abbrev rAcc : Fin 26 := 5
/-- Base address of global `eps` adjacency matrix. -/
abbrev rEps : Fin 26 := 6
/-- Base address of global `step` 3D transition matrix. -/
abbrev rStep : Fin 26 := 7
/-- Base address of global Warshall `reach` matrix. -/
abbrev rReach : Fin 26 := 8
/-- Base address of post-ε-elimination `nfaStart` array. -/
abbrev rNStart : Fin 26 := 9
/-- Base address of post-ε-elimination `nfaTrans` 3D transition matrix. -/
abbrev rNTrans : Fin 26 := 10
/-- Base address of the output length-prefixed array. -/
abbrev rOutBase : Fin 26 := 11
/-- Current write cursor inside the output array. -/
abbrev rOutPos : Fin 26 := 12
/-- Total global states allocated so far (`M ≤ S`). -/
abbrev rNextSt : Fin 26 := 13
/-- Regex interval stack pointer (`sp ≤ L`). -/
abbrev rSp : Fin 26 := 14
/-- Outer token-loop index (`0 ≤ idx ≤ L`). -/
abbrev rIdx : Fin 26 := 15
/-- Scratch / interval lower bound / state index `q`. -/
abbrev rLo : Fin 26 := 16
/-- Scratch / interval upper bound / symbol index `a`. -/
abbrev rHi : Fin 26 := 17
/-- Scratch / midpoint / `first` flag / inner index `q'`. -/
abbrev rMid : Fin 26 := 18
/-- Scratch loop counter `u`. -/
abbrev rU : Fin 26 := 19
/-- Scratch loop counter `v`. -/
abbrev rV : Fin 26 := 20
/-- Scratch loop counter `k` / symbol index. -/
abbrev rK : Fin 26 := 21
/-- Scratch loop counter `q₂` / secondary bound. -/
abbrev rQ2 : Fin 26 := 22
/-- Temporary register 1. -/
abbrev rT1 : Fin 26 := 23
/-- Temporary register 2. -/
abbrev rT2 : Fin 26 := 24
/-- Temporary register 3. -/
abbrev rT3 : Fin 26 := 25

/-- Global state stride `S = 2 * L`. -/
@[expose] def stride (L : ℕ) : ℕ := 2 * L
/-- Base address of the regex stack `lo` array. -/
@[expose] def baseStkLo (L : ℕ) : ℕ := L + 1
/-- Base address of the regex stack `len` array. -/
@[expose] def baseStkLen (L : ℕ) : ℕ := 2 * L + 1
/-- Base address of the global `start` array. -/
@[expose] def baseStart (L : ℕ) : ℕ := 3 * L + 1
/-- Base address of the global `accept` array. -/
@[expose] def baseAcc (L : ℕ) : ℕ := baseStart L + stride L
/-- Base address of the global `eps` matrix. -/
@[expose] def baseEps (L : ℕ) : ℕ := baseAcc L + stride L
/-- Base address of the global `step` 3D matrix. -/
@[expose] def baseStep (L : ℕ) : ℕ := baseEps L + stride L * stride L
/-- Base address of the global Warshall `reach` matrix. -/
@[expose] def baseReach (d L : ℕ) : ℕ := baseStep L + stride L * d * stride L
/-- Base address of the post-ε-elimination `nfaStart` array. -/
@[expose] def baseNStart (d L : ℕ) : ℕ := baseReach d L + stride L * stride L
/-- Base address of the post-ε-elimination `nfaTrans` 3D matrix. -/
@[expose] def baseNTrans (d L : ℕ) : ℕ := baseNStart d L + stride L
/-- Base address of the output array. -/
@[expose] def baseOut (d L : ℕ) : ℕ := baseNTrans d L + stride L * d * stride L

/-- Uniform quadratic upper bound on every address and intermediate value computed by the
Word-RAM compiler for alphabet size `d` and formula size `L`. -/
@[expose] def maxVal (d L : ℕ) : ℕ :=
  100 * (d + 1) * (Nat.clog 2 d + 1) * (L * L) + 100 * d + 200

/-- Stride equals `2 * L`. -/
theorem stride_eq_two_mul (L : ℕ) : stride L = 2 * L := rfl
/-- Stack-`lo` base equals `L + 1`. -/
theorem baseStkLo_eq_succ (L : ℕ) : baseStkLo L = L + 1 := rfl
/-- Stack-`len` base equals `2 * L + 1`. -/
theorem baseStkLen_eq_two_mul_succ (L : ℕ) : baseStkLen L = 2 * L + 1 := rfl
/-- `start` array base equals `3 * L + 1`. -/
theorem baseStart_eq_three_mul_succ (L : ℕ) : baseStart L = 3 * L + 1 := rfl
/-- `accept` array base equals `baseStart L + stride L`. -/
theorem baseAcc_eq_add_stride (L : ℕ) : baseAcc L = baseStart L + stride L := rfl
/-- `eps` matrix base equals `baseAcc L + stride L`. -/
theorem baseEps_eq_add_stride (L : ℕ) : baseEps L = baseAcc L + stride L := rfl
/-- `step` matrix base equals `baseEps L + stride L * stride L`. -/
theorem baseStep_eq_add_sq (L : ℕ) : baseStep L = baseEps L + stride L * stride L := rfl
/-- `reach` matrix base equals `baseStep L + stride L * d * stride L`. -/
theorem baseReach_eq_add_trans (d L : ℕ) :
    baseReach d L = baseStep L + stride L * d * stride L := rfl
/-- `nfaStart` array base equals `baseReach d L + stride L * stride L`. -/
theorem baseNStart_eq_add_sq (d L : ℕ) :
    baseNStart d L = baseReach d L + stride L * stride L := rfl
/-- `nfaTrans` matrix base equals `baseNStart d L + stride L`. -/
theorem baseNTrans_eq_add_stride (d L : ℕ) :
    baseNTrans d L = baseNStart d L + stride L := rfl
/-- Output array base equals `baseNTrans d L + stride L * d * stride L`. -/
theorem baseOut_eq_add_trans (d L : ℕ) :
    baseOut d L = baseNTrans d L + stride L * d * stride L := rfl
/-- Polynomial formula for `maxVal d L`. -/
theorem maxVal_eq_poly (d L : ℕ) :
    maxVal d L = 100 * (d + 1) * (Nat.clog 2 d + 1) * (L * L) + 100 * d + 200 := rfl

/-- Any constant `c ≤ 200` lies within `maxVal d L`. -/
theorem le_maxVal_of_le_200 {d L c : ℕ} (hc : c ≤ 200) : c ≤ maxVal d L := by
  simp only [maxVal]; omega

/-- Any constant `c ≤ 200` fits in word width `w` whenever `maxVal d L` fits. -/
theorem fits_of_le_200 {w d L c : ℕ} (hfit : Fits w (maxVal d L)) (hc : c ≤ 200) : Fits w c :=
  lt_of_le_of_lt (le_maxVal_of_le_200 hc) hfit

/-- `d + 100 ≤ maxVal d L`. -/
theorem d_add_le_maxVal (d L : ℕ) : d + 100 ≤ maxVal d L := by
  simp only [maxVal]; omega

/-- `Nat.clog 2 d + 10 ≤ maxVal d L` for `L ≥ 2`. -/
theorem clog_add_le_maxVal {d L : ℕ} (hL : 2 ≤ L) : Nat.clog 2 d + 10 ≤ maxVal d L := by
  have h1 : Nat.clog 2 d + 1 ≤ (d + 1) * (Nat.clog 2 d + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos d)
  have h2 : (d + 1) * (Nat.clog 2 d + 1) ≤ (d + 1) * (Nat.clog 2 d + 1) * (L * L) :=
    Nat.le_mul_of_pos_right _ (by nlinarith)
  have h3 : 100 * (d + 1) * (Nat.clog 2 d + 1) * (L * L) =
      100 * ((d + 1) * (Nat.clog 2 d + 1) * (L * L)) := by ring
  simp only [maxVal]; omega

/-- `baseStart L` lies strictly below `baseOut d L`. -/
theorem baseStart_le_baseOut (d L : ℕ) : baseStart L ≤ baseOut d L := by
  simp only [baseOut, baseNTrans, baseNStart, baseReach, baseStep, baseEps, baseAcc]; omega

/-- All consecutive base-address layout equations bundled for region-disjointness arithmetic. -/
theorem memLayout_eqs (d L : ℕ) :
    stride L = 2 * L ∧
    baseStkLo L = L + 1 ∧
    baseStkLen L = 2 * L + 1 ∧
    baseStart L = 3 * L + 1 ∧
    baseAcc L = baseStart L + stride L ∧
    baseEps L = baseAcc L + stride L ∧
    baseStep L = baseEps L + stride L * stride L ∧
    baseReach d L = baseStep L + stride L * d * stride L ∧
    baseNStart d L = baseReach d L + stride L * stride L ∧
    baseNTrans d L = baseNStart d L + stride L ∧
    baseOut d L = baseNTrans d L + stride L * d * stride L :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every fixed-layout base address plus output slack lies within `maxVal d L`. -/
theorem baseOut_le_maxVal (d L : ℕ) (hL : 2 ≤ L) :
    baseOut d L + 40 * d * (Nat.clog 2 d + 1) * (L * L) + 80 * L + 100 ≤ maxVal d L := by
  have hS : stride L = 2 * L := rfl
  have hL2 : L ≤ L * L := Nat.le_mul_self L
  have h1 : 1 ≤ Nat.clog 2 d + 1 := Nat.succ_pos _
  have h2 : d ≤ d + 1 := Nat.le_succ d
  have hsq : stride L * d * stride L = 4 * d * (L * L) := by rw [hS]; ring
  have hsq2 : stride L * stride L = 4 * (L * L) := by rw [hS]; ring
  simp only [baseOut, baseNTrans, baseNStart, baseReach, baseStep, baseEps, baseAcc, baseStart,
    hS, maxVal]
  have hsq' : 2 * L * d * (2 * L) = 4 * d * (L * L) := by ring
  have hsq2' : 2 * L * (2 * L) = 4 * (L * L) := by ring
  rw [hsq', hsq2']
  have hmul1 : d * (L * L) ≤ (d + 1) * (Nat.clog 2 d + 1) * (L * L) :=
    Nat.mul_le_mul_right (L * L) (by nlinarith)
  have hmul2 : d * (Nat.clog 2 d + 1) * (L * L) ≤ (d + 1) * (Nat.clog 2 d + 1) * (L * L) :=
    Nat.mul_le_mul_right (L * L) (Nat.mul_le_mul_right _ h2)
  have hmul3 : L * L ≤ (d + 1) * (Nat.clog 2 d + 1) * (L * L) := by
    have : 1 ≤ (d + 1) * (Nat.clog 2 d + 1) := by nlinarith
    simpa using Nat.mul_le_mul_right (L * L) this
  nlinarith

/-- Persistent read-only layout register invariant (`0..11`). -/
structure RegsOk (d L : ℕ) (x : Data 26) : Prop where
  /-- `rL = L`. -/
  hL : x.regs rL = L
  /-- `rS = stride L`. -/
  hS : x.regs rS = stride L
  /-- `rStkLo = baseStkLo L`. -/
  hStkLo : x.regs rStkLo = baseStkLo L
  /-- `rStkLen = baseStkLen L`. -/
  hStkLen : x.regs rStkLen = baseStkLen L
  /-- `rStart = baseStart L`. -/
  hStart : x.regs rStart = baseStart L
  /-- `rAcc = baseAcc L`. -/
  hAcc : x.regs rAcc = baseAcc L
  /-- `rEps = baseEps L`. -/
  hEps : x.regs rEps = baseEps L
  /-- `rStep = baseStep L`. -/
  hStep : x.regs rStep = baseStep L
  /-- `rReach = baseReach d L`. -/
  hReach : x.regs rReach = baseReach d L
  /-- `rNStart = baseNStart d L`. -/
  hNStart : x.regs rNStart = baseNStart d L
  /-- `rNTrans = baseNTrans d L`. -/
  hNTrans : x.regs rNTrans = baseNTrans d L
  /-- `rOutBase = baseOut d L`. -/
  hOutBase : x.regs rOutBase = baseOut d L

/-- Preservation of persistent registers `0..15`. -/
@[expose] def PreservesPersistent (x y : Data 26) : Prop :=
  ∀ r : Fin 26, r.val < 16 → y.regs r = x.regs r

/-- Preservation of layout registers `0..11` plus `rNextSt`, `rSp`, `rIdx` (allowing `rOutPos` to
advance). -/
@[expose] def PreservesExceptOutPos (x y : Data 26) : Prop :=
  ∀ r : Fin 26, r.val < 16 → r ≠ rOutPos → y.regs r = x.regs r

/-- Lifting `RegsOk` across any register-preserving execution. -/
theorem RegsOk.of_preserves {d L : ℕ} {x y : Data 26} (hx : RegsOk d L x)
    (hp : ∀ r : Fin 26, r.val < 12 → y.regs r = x.regs r) : RegsOk d L y where
  hL := (hp rL (by decide)).trans hx.hL
  hS := (hp rS (by decide)).trans hx.hS
  hStkLo := (hp rStkLo (by decide)).trans hx.hStkLo
  hStkLen := (hp rStkLen (by decide)).trans hx.hStkLen
  hStart := (hp rStart (by decide)).trans hx.hStart
  hAcc := (hp rAcc (by decide)).trans hx.hAcc
  hEps := (hp rEps (by decide)).trans hx.hEps
  hStep := (hp rStep (by decide)).trans hx.hStep
  hReach := (hp rReach (by decide)).trans hx.hReach
  hNStart := (hp rNStart (by decide)).trans hx.hNStart
  hNTrans := (hp rNTrans (by decide)).trans hx.hNTrans
  hOutBase := (hp rOutBase (by decide)).trans hx.hOutBase

/-- Predicate stating that `mem` represents the Thompson ε-NFA `E` on global state interval
`[lo, lo + E.stateCount)` with stride `stride L`, isolated from all states outside the interval. -/
structure HoldsEpsInterval (d L lo : ℕ) (mem : ℕ → ℕ) (E : FinEpsNFA (Fin d)) : Prop where
  /-- Upper bound fits inside stride `S`. -/
  hhi : lo + E.stateCount ≤ stride L
  /-- `startArr` holds `E.start` as `0`/`1`. -/
  hstart : ∀ i : Fin E.stateCount, mem (baseStart L + (lo + i.val)) = (E.start i).toNat
  /-- `accArr` holds `E.accept` as `0`/`1`. -/
  hacc : ∀ i : Fin E.stateCount, mem (baseAcc L + (lo + i.val)) = (E.accept i).toNat
  /-- `epsMat` holds `E.eps` as `0`/`1`. -/
  heps : ∀ i j : Fin E.stateCount,
    mem (baseEps L + (lo + i.val) * stride L + (lo + j.val)) = (E.eps i j).toNat
  /-- `stepMat` holds `E.step` as `0`/`1`. -/
  hstep : ∀ (i : Fin E.stateCount) (a : Fin d) (j : Fin E.stateCount),
    mem (baseStep L + ((lo + i.val) * d + a.val) * stride L + (lo + j.val)) = (E.step i a j).toNat
  /-- No ε-edges cross between `[lo, lo + n)` and outside `[lo, lo + n)`. -/
  heps_out : ∀ u v, u < stride L → v < stride L →
    (lo ≤ u ∧ u < lo + E.stateCount) → ¬ (lo ≤ v ∧ v < lo + E.stateCount) →
    mem (baseEps L + u * stride L + v) = 0 ∧ mem (baseEps L + v * stride L + u) = 0
  /-- No symbol-edges cross between `[lo, lo + n)` and outside `[lo, lo + n)`. -/
  hstep_out : ∀ u a v, u < stride L → a < d → v < stride L →
    (lo ≤ u ∧ u < lo + E.stateCount) → ¬ (lo ≤ v ∧ v < lo + E.stateCount) →
    mem (baseStep L + (u * d + a) * stride L + v) = 0 ∧
      mem (baseStep L + (v * d + a) * stride L + u) = 0

/-- Unallocated ε-NFA state slots `≥ nextSt` are all zero in `start`, `acc`, `eps`, and `step`. -/
structure EpsZeroFrom (d L nextSt : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- `startArr` is zero for `u ≥ nextSt`. -/
  hstart : ∀ u, nextSt ≤ u → u < stride L → mem (baseStart L + u) = 0
  /-- `accArr` is zero for `u ≥ nextSt`. -/
  hacc : ∀ u, nextSt ≤ u → u < stride L → mem (baseAcc L + u) = 0
  /-- `epsMat` is zero whenever either endpoint is `≥ nextSt`. -/
  heps : ∀ u v, u < stride L → v < stride L → (nextSt ≤ u ∨ nextSt ≤ v) →
    mem (baseEps L + u * stride L + v) = 0
  /-- `stepMat` is zero whenever either endpoint is `≥ nextSt`. -/
  hstep : ∀ u a v, u < stride L → a < d → v < stride L → (nextSt ≤ u ∨ nextSt ≤ v) →
    mem (baseStep L + (u * d + a) * stride L + v) = 0

/-- Address bound helpers relative to `maxVal d L`. -/
theorem fits_of_le_maxVal {w d L v : ℕ} (hfit : Fits w (maxVal d L))
    (hle : v ≤ maxVal d L) : Fits w v :=
  lt_of_le_of_lt hle hfit

/-- `baseStart L + u ≤ maxVal d L` for `u < stride L`. -/
theorem addr_start_le {d L u : ℕ} (hL : 2 ≤ L) (hu : u < stride L) :
    baseStart L + u ≤ maxVal d L := by
  have hbo := baseOut_le_maxVal d L hL
  simp only [baseOut, baseNTrans, baseNStart, baseReach, baseStep, baseEps, baseAcc] at hbo
  omega

/-- `baseAcc L + u ≤ maxVal d L` for `u < stride L`. -/
theorem addr_acc_le {d L u : ℕ} (hL : 2 ≤ L) (hu : u < stride L) :
    baseAcc L + u ≤ maxVal d L := by
  have hbo := baseOut_le_maxVal d L hL
  simp only [baseOut, baseNTrans, baseNStart, baseReach, baseStep, baseEps] at hbo
  omega

/-- `baseEps L + u * stride L + v ≤ maxVal d L` for `u, v < stride L`. -/
theorem addr_eps_le {d L u v : ℕ} (hL : 2 ≤ L) (hu : u < stride L) (hv : v < stride L) :
    baseEps L + u * stride L + v ≤ maxVal d L := by
  have hbo := baseOut_le_maxVal d L hL
  simp only [baseOut, baseNTrans, baseNStart, baseReach, baseStep] at hbo
  have hmul : (u + 1) * stride L ≤ stride L * stride L := Nat.mul_le_mul_right _ hu
  have hstep : u * stride L + v ≤ (u + 1) * stride L := by
    have : (u + 1) * stride L = u * stride L + stride L := by ring
    omega
  omega

/-- `baseStep L + (u * d + a) * stride L + v ≤ maxVal d L` for `u, v < stride L`, `a < d`. -/
theorem addr_step_le {d L u a v : ℕ} (hL : 2 ≤ L)
    (hu : u < stride L) (ha : a < d) (hv : v < stride L) :
    baseStep L + (u * d + a) * stride L + v ≤ maxVal d L := by
  have hbo := baseOut_le_maxVal d L hL
  simp only [baseOut, baseNTrans, baseNStart, baseReach] at hbo
  have h1 : u * d + a + 1 ≤ stride L * d := by
    have : (u + 1) * d ≤ stride L * d := Nat.mul_le_mul_right d hu
    have : (u + 1) * d = u * d + d := by ring
    omega
  have h2 : (u * d + a + 1) * stride L ≤ stride L * d * stride L := Nat.mul_le_mul_right _ h1
  have h3 : (u * d + a) * stride L + v ≤ (u * d + a + 1) * stride L := by
    have : (u * d + a + 1) * stride L = (u * d + a) * stride L + stride L := by ring
    omega
  omega

/-- `baseReach d L + u * stride L + v ≤ maxVal d L` for `u, v < stride L`. -/
theorem addr_reach_le {d L u v : ℕ} (hL : 2 ≤ L) (hu : u < stride L) (hv : v < stride L) :
    baseReach d L + u * stride L + v ≤ maxVal d L := by
  have hbo := baseOut_le_maxVal d L hL
  simp only [baseOut, baseNTrans, baseNStart] at hbo
  have hmul : (u + 1) * stride L ≤ stride L * stride L := Nat.mul_le_mul_right _ hu
  have hstep : u * stride L + v ≤ (u + 1) * stride L := by
    have : (u + 1) * stride L = u * stride L + stride L := by ring
    omega
  omega

/-- `baseNStart d L + u ≤ maxVal d L` for `u < stride L`. -/
theorem addr_nStart_le {d L u : ℕ} (hL : 2 ≤ L) (hu : u < stride L) :
    baseNStart d L + u ≤ maxVal d L := by
  have hbo := baseOut_le_maxVal d L hL
  simp only [baseOut, baseNTrans] at hbo
  omega

/-- `baseNTrans d L + (u * d + a) * stride L + v ≤ maxVal d L` for `u, v < stride L`, `a < d`. -/
theorem addr_nTrans_le {d L u a v : ℕ} (hL : 2 ≤ L)
    (hu : u < stride L) (ha : a < d) (hv : v < stride L) :
    baseNTrans d L + (u * d + a) * stride L + v ≤ maxVal d L := by
  have hbo := baseOut_le_maxVal d L hL
  simp only [baseOut] at hbo
  have h1 : u * d + a + 1 ≤ stride L * d := by
    have : (u + 1) * d ≤ stride L * d := Nat.mul_le_mul_right d hu
    have : (u + 1) * d = u * d + d := by ring
    omega
  have h2 : (u * d + a + 1) * stride L ≤ stride L * d * stride L := Nat.mul_le_mul_right _ h1
  have h3 : (u * d + a) * stride L + v ≤ (u * d + a + 1) * stride L := by
    have : (u * d + a + 1) * stride L = (u * d + a) * stride L + stride L := by ring
    omega
  omega

/-- Distinct register inequality from an upper bound on `r.val` and lower bound on `s.val`. -/
theorem reg_ne_of_val_lt {r s : Fin 26} {k : ℕ} (hr : r.val < k) (hs : k ≤ s.val) : r ≠ s := by
  intro h; subst h; omega

/-- Every persistent register (`r.val < 16`) is distinct from any scratch register
(`16 ≤ s.val`). -/
theorem reg_ne_of_lt {r s : Fin 26} (hr : r.val < 16) (hs : 16 ≤ s.val) : r ≠ s :=
  reg_ne_of_val_lt hr hs

/-- `u + 1 ≤ maxVal d L` for `u < stride L`. -/
theorem u_add_one_le_maxVal {d L u : ℕ} (hL : 2 ≤ L) (hu : u < stride L) :
    u + 1 ≤ maxVal d L := by
  have h1 := addr_start_le (d := d) hL hu
  have h2 : 1 ≤ baseStart L := by simp [baseStart]
  omega

/-- `u * stride L + v ≤ maxVal d L` for `u, v < stride L`. -/
theorem mul_stride_le_maxVal {d L u v : ℕ} (hL : 2 ≤ L) (hu : u < stride L) (hv : v < stride L) :
    u * stride L + v ≤ maxVal d L := by
  have h1 := addr_eps_le (d := d) hL hu hv
  omega

/-- `(u * d + a) * stride L + v ≤ maxVal d L` for `u, v < stride L`, `a < d`. -/
theorem triple_le_maxVal {d L u a v : ℕ} (hL : 2 ≤ L)
    (hu : u < stride L) (ha : a < d) (hv : v < stride L) :
    (u * d + a) * stride L + v ≤ maxVal d L := by
  have h1 := addr_step_le (d := d) hL hu ha hv
  omega

/-- `u * d + a ≤ maxVal d L` for `u < stride L`, `a < d`. -/
theorem ud_add_a_le_maxVal {d L u a : ℕ} (hL : 2 ≤ L) (hu : u < stride L) (ha : a < d) :
    u * d + a ≤ maxVal d L := by
  have hS : 1 ≤ stride L := by simp [stride]; omega
  have h1 := triple_le_maxVal (d := d) hL hu ha (by omega : 0 < stride L)
  have h2 : (u * d + a) * 1 ≤ (u * d + a) * stride L := Nat.mul_le_mul_left _ hS
  omega

/-- `baseStart L + u < baseNStart d L` for `u < stride L`. -/
theorem start_lt_nStart {d L u : ℕ} (hu : u < stride L) :
    baseStart L + u < baseNStart d L := by
  simp only [baseNStart, baseReach, baseStep, baseEps, baseAcc]
  omega

/-- `baseAcc L + u < baseNStart d L` for `u < stride L`. -/
theorem acc_lt_nStart {d L u : ℕ} (hu : u < stride L) :
    baseAcc L + u < baseNStart d L := by
  simp only [baseNStart, baseReach, baseStep, baseEps]
  omega

/-- `baseEps L + u * stride L + v < baseStep L` for `u, v < stride L`. -/
theorem eps_lt_step {L u v : ℕ} (hu : u < stride L) (hv : v < stride L) :
    baseEps L + u * stride L + v < baseStep L := by
  have hbs : baseStep L = baseEps L + stride L * stride L := rfl
  have h1 : (u + 1) * stride L ≤ stride L * stride L := Nat.mul_le_mul_right _ hu
  have h2 : (u + 1) * stride L = u * stride L + stride L := by ring
  omega

/-- `baseEps L + u * stride L + v < baseReach d L` for `u, v < stride L`. -/
theorem eps_lt_reach {d L u v : ℕ} (hu : u < stride L) (hv : v < stride L) :
    baseEps L + u * stride L + v < baseReach d L := by
  simp only [baseReach, baseStep]
  have h1 : (u + 1) * stride L ≤ stride L * stride L := Nat.mul_le_mul_right _ hu
  have h2 : (u + 1) * stride L = u * stride L + stride L := by ring
  omega

/-- `baseReach d L + (u * stride L + v) < baseNStart d L` for `u, v < stride L`. -/
theorem reach_lt_nStart {d L u v : ℕ} (hu : u < stride L) (hv : v < stride L) :
    baseReach d L + (u * stride L + v) < baseNStart d L := by
  simp only [baseNStart]
  have h1 : (u + 1) * stride L ≤ stride L * stride L := Nat.mul_le_mul_right _ hu
  have h2 : (u + 1) * stride L = u * stride L + stride L := by ring
  omega

/-- `baseReach d L + (u * stride L + v) < baseNTrans d L` for `u, v < stride L`. -/
theorem reach_lt_nTrans {d L u v : ℕ} (hu : u < stride L) (hv : v < stride L) :
    baseReach d L + (u * stride L + v) < baseNTrans d L := by
  have h1 := reach_lt_nStart (d := d) hu hv
  simp only [baseNTrans]
  omega

/-- `baseStep L + ((u * d + a) * stride L + v) < baseNTrans d L` for `u, v < stride L`, `a < d`. -/
theorem step_lt_nTrans {d L u a v : ℕ} (hu : u < stride L) (ha : a < d) (hv : v < stride L) :
    baseStep L + ((u * d + a) * stride L + v) < baseNTrans d L := by
  simp only [baseNTrans, baseNStart, baseReach]
  have h1 : u * d + a + 1 ≤ stride L * d := by
    have : (u + 1) * d ≤ stride L * d := Nat.mul_le_mul_right d hu
    have : (u + 1) * d = u * d + d := by ring
    omega
  have h2 : (u * d + a + 1) * stride L ≤ stride L * d * stride L := Nat.mul_le_mul_right _ h1
  have h3 : (u * d + a + 1) * stride L = (u * d + a) * stride L + stride L := by ring
  omega

/-- Distinct `(u₁, v₁) ≠ (u₂, v₂)` with `v₁, v₂ < stride L` yield distinct `baseEps` addresses. -/
theorem baseEps_idx_ne {L u₁ v₁ u₂ v₂ : ℕ} (hv₁ : v₁ < stride L) (hv₂ : v₂ < stride L)
    (hne : u₁ ≠ u₂ ∨ v₁ ≠ v₂) :
    baseEps L + u₁ * stride L + v₁ ≠ baseEps L + u₂ * stride L + v₂ := by
  have := idx2_ne hv₁ hv₂ hne
  omega

/-- Distinct `(u₁, v₁) ≠ (u₂, v₂)` with `v₁, v₂ < stride L` yield distinct `baseReach` addresses. -/
theorem baseReach_idx_ne {d L u₁ v₁ u₂ v₂ : ℕ} (hv₁ : v₁ < stride L) (hv₂ : v₂ < stride L)
    (hne : u₁ ≠ u₂ ∨ v₁ ≠ v₂) :
    baseReach d L + u₁ * stride L + v₁ ≠ baseReach d L + u₂ * stride L + v₂ := by
  have := idx2_ne hv₁ hv₂ hne
  omega

/-- Distinct `(u₁, a₁, v₁) ≠ (u₂, a₂, v₂)` yield distinct `baseNTrans` addresses. -/
theorem baseNTrans_idx_ne {d L u₁ a₁ v₁ u₂ a₂ v₂ : ℕ} (ha₁ : a₁ < d) (ha₂ : a₂ < d)
    (hv₁ : v₁ < stride L) (hv₂ : v₂ < stride L) (hne : u₁ ≠ u₂ ∨ a₁ ≠ a₂ ∨ v₁ ≠ v₂) :
    baseNTrans d L + (u₁ * d + a₁) * stride L + v₁ ≠
      baseNTrans d L + (u₂ * d + a₂) * stride L + v₂ := by
  have := idx3_ne ha₁ ha₂ hv₁ hv₂ hne
  omega

end Papers.arxiv_1708_09073
