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

public import CslibFrontier.Computability.Complexity.Classes.IP.TQBF
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Logic.Function.Iterate
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith

/-!
# Explicit-Stack `PSPACE` Evaluator for Arithmetized QBFs (Section 4.3)

Constructs polynomial-time decoders for `QBFProtocol` messages and an explicit-stack `PSPACE`
evaluator over `ZMod p` for tokenized arithmetic formulas `ArithQBF ℕ`, mirroring
`Cslib.Complexity.TQBF.step` with quadratic state-size bounds.

## Main definitions

* `Papers.«toc-v013a004».decMsg`, `Papers.«toc-v013a004».decRawQuery`: polynomial-time total
  decoders for verifier query messages and raw honest-bit queries.
* `Papers.«toc-v013a004».AFrame`, `Papers.«toc-v013a004».AState`, `Papers.«toc-v013a004».aStep`:
  explicit call-stack evaluator for `ArithQBF ℕ` over `ZMod (pPred + 1)`.
* `Papers.«toc-v013a004».evalArithState`: iterates `aStep` for a given step count.

## Main results

* `Papers.«toc-v013a004».computableInPolyTime_encodeReply`: `QBFProtocol.Machine.encodeReply` is
  computable in polynomial time.
* `Papers.«toc-v013a004».exists_iterate_aStep_call`: `aStep` evaluates any `ArithQBF ℕ` expression
  in at most `arithCallSteps e < 4 ^ e.tokens.length` steps.
* `Papers.«toc-v013a004».computableInPolySpace_evalArithState`: `evalArithState` is computable in
  deterministic polynomial space.
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.Complexity.QBFProtocol
open Cslib.Complexity.QBFProtocol.Machine
open Turing Turing.MultiTapeTM

/-! ### Part 1: Decoders and `encodeReply` in Polynomial Time -/

/-- Total decoder for `ArithQBF.Kind` inverting `encFinEnum ArithQBF.Kind`. -/
private def decArithKind : Decoder (encFinEnum ArithQBF.Kind) where
  decode w := ((FinEnum.toList ArithQBF.Kind).find? fun k =>
    encFinEnum ArithQBF.Kind k == w).getD .bot
  decode_enc k := by
    have hfind : ∀ l : List ArithQBF.Kind, k ∈ l →
        (l.find? fun k' => encFinEnum ArithQBF.Kind k' == encFinEnum ArithQBF.Kind k) = some k := by
      intro l
      induction l with
      | nil => intro h; simp at h
      | cons a l ih =>
        intro hm
        rw [List.find?_cons]
        by_cases hak : a = k
        · subst hak; simp
        · have hne : (encFinEnum ArithQBF.Kind a == encFinEnum ArithQBF.Kind k) = false :=
            beq_false_of_ne (fun h => hak ((encFinEnum ArithQBF.Kind).injective h))
          rw [hne]
          exact ih ((List.mem_cons.1 hm).resolve_left (Ne.symm hak))
    rw [hfind (FinEnum.toList ArithQBF.Kind) (FinEnum.mem_toList k)]
    rfl
  computable := by
    have hpt : ComputableInPolyTime
        (fun w : List Bool => ((FinEnum.toList ArithQBF.Kind).find? fun k =>
          encFinEnum ArithQBF.Kind k == w).getD .bot)
        encBits (encFinEnum ArithQBF.Kind) := by
      have htest : ComputableInPolyTime
          (fun p : List Bool × ArithQBF.Kind => encFinEnum ArithQBF.Kind p.2 == p.1)
          (encPair encBits (encFinEnum ArithQBF.Kind)) encBool := by
        have h1 : ComputableInPolyTime
            (fun p : List Bool × ArithQBF.Kind => encFinEnum ArithQBF.Kind p.2)
            (encPair encBits (encFinEnum ArithQBF.Kind)) encBits :=
          (ComputableInPolyTime.of_eq (encIn := encFinEnum ArithQBF.Kind) (encOut := encBits)
            fun _ => rfl).comp (ComputableInPolyTime.snd _ _)
        exact h1.beq (ComputableInPolyTime.fst _ _)
      exact ComputableInPolyTime.optionGetDWithInput
        (ComputableInPolyTime.findWithInput
          (ComputableInPolyTime.const (encOut := encList (encFinEnum ArithQBF.Kind))
            (FinEnum.toList ArithQBF.Kind)) htest)
        (ComputableInPolyTime.const (encOut := encFinEnum ArithQBF.Kind) ArithQBF.Kind.bot)
    exact hpt.exists_degree

/-- Total decoder for `encArithToken`. -/
private def decArithToken : Decoder encArithToken :=
  Decoder.pair decArithKind Decoder.nat

/-- Total decoder for `encPt`. -/
private def decPt : Decoder encPt :=
  Decoder.list (Decoder.pair Decoder.nat Decoder.unary)

/-- Total decoder for verifier messages `encPair (encList encArithToken) encPt`. -/
def decMsg : Decoder (encPair (encList encArithToken) encPt) :=
  Decoder.pair (Decoder.list decArithToken) decPt

/-- Total decoder for raw honest-bit queries `encPair encBits (encPair encBits encUnary)`. -/
def decRawQuery : Decoder (encPair encBits (encPair encBits encUnary)) :=
  Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.unary)

/-- Encoding a prover reply word via `QBFProtocol.Machine.encodeReply` takes polynomial time. -/
theorem computableInPolyTime_encodeReply :
    ComputableInPolyTime (fun p : ℕ × List ℕ => encodeReply p.1 p.2)
      (encPair encUnary (encList encUnary)) encBits := by
  unfold encodeReply
  have hbw : ComputableInPolyTime
      (fun q : ℕ × ℕ => BitString.binaryWord (width q.1) q.2)
      (encPair encUnary encUnary) (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp
      (binaryWord_polyTime
        (computableInPolyTime_width (ComputableInPolyTime.fst encUnary encUnary))
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encUnary encUnary)))
  exact (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.flatMapWith hbw
      (ComputableInPolyTime.fst encUnary (encList encUnary))
      (ComputableInPolyTime.snd encUnary (encList encUnary)))

/-! ### Part 2: Explicit-Stack Evaluator for `ArithQBF` over `ZMod p` -/

/-- A call-stack frame of the arithmetic evaluator over `ZMod p`. -/
structure AFrame where
  /-- The operator or connective token currently being evaluated. -/
  token : ArithQBF.Kind × ℕ
  /-- Cached result of the first recursive call, if already completed. -/
  first : Option ℕ
  /-- Saved token suffix for replaying operator bodies on the second pass. -/
  rest : List (ArithQBF.Kind × ℕ)

instance : Inhabited AFrame := ⟨⟨(.bot, 0), none, []⟩⟩

/-- The state of the arithmetic stack machine. -/
structure AState where
  /-- Predecessor `p - 1` of the modulus `p = modulusPred + 1`. -/
  modulusPred : ℕ
  /-- Base point assignment `(var, value)` modulo `p`. -/
  pt : List (ℕ × ℕ)
  /-- Remaining unread arithmetic tokens. -/
  input : List (ArithQBF.Kind × ℕ)
  /-- Active call stack of pending operators and connectives. -/
  stack : List AFrame
  /-- Returned value of the most recent subexpression, if in return mode. -/
  value : Option ℕ

instance : Inhabited AState := ⟨⟨0, [], [], [], none⟩⟩

private def AFrame.binds (v : ℕ) (f : AFrame) : Bool :=
  (f.token.1 == .ex || f.token.1 == .all || f.token.1 == .lin) && f.token.2 == v

/-- Value of variable `v` modulo `p` in `(pt, stack)`: innermost active operator frame over `v`
gives `0` on its first pass and `1 % p` on its second pass; unbound variables read `pt`. -/
def aLookup (p : ℕ) (pt : List (ℕ × ℕ)) (stack : List AFrame) (v : ℕ) : ℕ :=
  match stack.find? (AFrame.binds v) with
  | some f => if f.first.isSome then 1 % p else 0
  | none => lookupPt pt v % p

/-- One transition step of the explicit-stack evaluator for `ArithQBF` over
`ZMod (s.modulusPred + 1)`. -/
def aStep (s : AState) : AState :=
  let p := s.modulusPred + 1
  match s.value with
  | none =>
    match s.input with
    | [] => ⟨s.modulusPred, s.pt, [], s.stack, some 0⟩
    | (k, v) :: input =>
      match k with
      | .var => ⟨s.modulusPred, s.pt, input, s.stack, some (aLookup p s.pt s.stack v)⟩
      | .top => ⟨s.modulusPred, s.pt, input, s.stack, some (1 % p)⟩
      | .bot => ⟨s.modulusPred, s.pt, input, s.stack, some 0⟩
      | .not | .and | .or | .ex | .all | .lin =>
        ⟨s.modulusPred, s.pt, input, ⟨(k, v), none, input⟩ :: s.stack, none⟩
  | some b =>
    match s.stack with
    | [] => s
    | f :: stack =>
      match f.token.1, f.first with
      | .not, _ => ⟨s.modulusPred, s.pt, s.input, stack, some (subMod p 1 b)⟩
      | .and, none | .or, none =>
        ⟨s.modulusPred, s.pt, s.input, ⟨f.token, some b, f.rest⟩ :: stack, none⟩
      | .ex, none | .all, none | .lin, none =>
        ⟨s.modulusPred, s.pt, f.rest, ⟨f.token, some b, f.rest⟩ :: stack, none⟩
      | .and, some a => ⟨s.modulusPred, s.pt, s.input, stack, some (connectiveMod p .and a b)⟩
      | .or, some a => ⟨s.modulusPred, s.pt, s.input, stack, some (connectiveMod p .or a b)⟩
      | .ex, some a => ⟨s.modulusPred, s.pt, s.input, stack, some (operatorMod p .ex 0 a b)⟩
      | .all, some a => ⟨s.modulusPred, s.pt, s.input, stack, some (operatorMod p .all 0 a b)⟩
      | .lin, some a =>
        ⟨s.modulusPred, s.pt, s.input, stack,
          some (operatorMod p .lin (aLookup p s.pt stack f.token.2) a b)⟩
      | .var, _ | .top, _ | .bot, _ => ⟨s.modulusPred, s.pt, s.input, stack, some (b % p)⟩

/-- Number of stack-machine steps for evaluating an `ArithQBF ℕ` expression. -/
def arithCallSteps : ArithQBF ℕ → ℕ
  | .var _ | .top | .bot => 1
  | .not e => arithCallSteps e + 2
  | .bin _ e₁ e₂ => arithCallSteps e₁ + arithCallSteps e₂ + 3
  | .op _ _ e => 2 * arithCallSteps e + 3

/-- The evaluation step count of any `ArithQBF ℕ` is strictly less than `4 ^ e.tokens.length`. -/
theorem arithCallSteps_lt (e : ArithQBF ℕ) : arithCallSteps e < 4 ^ e.tokens.length := by
  induction e with
  | var _ | top | bot => simp [arithCallSteps, ArithQBF.tokens]
  | not e ih =>
    simp only [arithCallSteps, ArithQBF.tokens, List.length_cons, pow_succ]
    omega
  | bin o e₁ e₂ ih₁ ih₂ =>
    cases o <;>
      simp only [arithCallSteps, ArithQBF.tokens, List.length_cons, List.length_append,
        pow_succ, pow_add] <;>
      linarith [Nat.le_mul_of_pos_right (4 ^ e₁.tokens.length)
          (Nat.one_le_pow e₂.tokens.length 4 (by decide)),
        Nat.le_mul_of_pos_left (4 ^ e₂.tokens.length)
          (Nat.one_le_pow e₁.tokens.length 4 (by decide))]
  | op o _ e ih =>
    cases o <;>
      simp only [arithCallSteps, ArithQBF.tokens, List.length_cons, pow_succ] <;>
      omega

/-- The assignment in `ZMod p` determined by `(pt, stack)`. -/
def aAssign (p : ℕ) (pt : List (ℕ × ℕ)) (stack : List AFrame) (v : ℕ) : ZMod p :=
  (aLookup p pt stack v : ZMod p)

/-- On an empty stack, `aAssign` reads directly from `lookupPt pt v % p`. -/
theorem aAssign_nil_eq (p : ℕ) (pt : List (ℕ × ℕ)) (v : ℕ) :
    aAssign p pt [] v = ((lookupPt pt v % p : ℕ) : ZMod p) := by
  unfold aAssign aLookup; rfl

private theorem aLookup_lt (pPred : ℕ) (pt : List (ℕ × ℕ)) (stack : List AFrame) (v : ℕ) :
    aLookup (pPred + 1) pt stack v < pPred + 1 := by
  unfold aLookup
  rcases h : stack.find? (AFrame.binds v) with _ | f
  · exact Nat.mod_lt _ (Nat.succ_pos _)
  · dsimp only
    cases f.first.isSome
    · exact Nat.succ_pos _
    · exact Nat.mod_lt _ (Nat.succ_pos _)

private theorem aAssign_cons_of_binds_false {p : ℕ} {pt : List (ℕ × ℕ)} {f : AFrame}
    (hf : ∀ v, f.binds v = false) (stack : List AFrame) :
    aAssign p pt (f :: stack) = aAssign p pt stack := by
  funext v
  simp [aAssign, aLookup, hf v]

private theorem aAssign_cons_op {p : ℕ} {pt : List (ℕ × ℕ)} {f : AFrame} {k : ArithQBF.Kind}
    {x : ℕ} (hk : k = .ex ∨ k = .all ∨ k = .lin) (hf : f.token = (k, x))
    (stack : List AFrame) :
    aAssign p pt (f :: stack) =
      Function.update (aAssign p pt stack) x (if f.first.isSome then 1 else 0) := by
  funext v
  have hb (u : ℕ) : f.binds u = (u == x) := by
    rcases hk with rfl | rfl | rfl <;> simp [AFrame.binds, hf, Bool.beq_comm]
  by_cases hv : v = x
  · subst hv
    simp only [aAssign, aLookup, List.find?_cons, hb, beq_self_eq_true, Function.update_self]
    cases f.first.isSome <;> simp [ZMod.natCast_mod]
  · simp [aAssign, aLookup, hb, beq_false_of_ne hv, Function.update_of_ne hv]

private theorem exists_iterate_aStep_two {B₁ B₂ : ℕ} {s₀ s₂ s₄ s₅ : AState}
    (h1 : ∃ T ≤ B₁, aStep^[T] (aStep s₀) = s₂)
    (h3 : ∃ T ≤ B₂, aStep^[T] (aStep s₂) = s₄) (h4 : aStep s₄ = s₅) :
    ∃ T ≤ B₁ + B₂ + 3, aStep^[T] s₀ = s₅ := by
  obtain ⟨T₁, hT₁, h₁⟩ := h1
  obtain ⟨T₂, hT₂, h₂⟩ := h3
  exact ⟨1 + (T₂ + (1 + (T₁ + 1))), by omega,
    Function.iterate_trans
      (Function.iterate_trans (Function.iterate_trans (Function.iterate_trans rfl h₁) rfl) h₂) h4⟩

/-- Running `aStep` from the tokenized form of `e` consumes `e.tokens` and returns
`(e.eval (aAssign (pPred + 1) pt stack)).val` in at most `arithCallSteps e` steps. -/
theorem exists_iterate_aStep_call (pPred : ℕ) (pt : List (ℕ × ℕ)) (e : ArithQBF ℕ)
    (input : List (ArithQBF.Kind × ℕ)) (stack : List AFrame) :
    ∃ T ≤ arithCallSteps e,
      aStep^[T] ⟨pPred, pt, e.tokens ++ input, stack, none⟩ =
        ⟨pPred, pt, input, stack, some (e.eval (aAssign (pPred + 1) pt stack)).val⟩ := by
  have : NeZero (pPred + 1) := ⟨Nat.succ_ne_zero _⟩
  induction e generalizing input stack with
  | var v =>
    refine ⟨1, le_rfl, ?_⟩
    simp only [Function.iterate_one, ArithQBF.tokens, List.singleton_append, aStep, ArithQBF.eval,
      aAssign]
    congr 2
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (aLookup_lt pPred pt stack v)]
  | top =>
    refine ⟨1, le_rfl, ?_⟩
    simp only [Function.iterate_one, ArithQBF.tokens, List.singleton_append, aStep, ArithQBF.eval]
    rfl
  | bot =>
    refine ⟨1, le_rfl, ?_⟩
    simp only [Function.iterate_one, ArithQBF.tokens, List.singleton_append, aStep, ArithQBF.eval,
      ZMod.val_zero]
  | not e ih =>
    obtain ⟨T, hT, h⟩ := ih input (⟨(.not, 0), none, e.tokens ++ input⟩ :: stack)
    rw [aAssign_cons_of_binds_false (fun _ => rfl)] at h
    refine ⟨1 + (T + 1), by simp only [arithCallSteps]; omega,
      Function.iterate_trans (Function.iterate_trans rfl h) ?_⟩
    rw [Function.iterate_one]
    dsimp only [aStep]
    congr 2
    have hsub : ((subMod (pPred + 1) 1 (e.eval (aAssign (pPred + 1) pt stack)).val : ℕ) :
        ZMod (pPred + 1)) = 1 - e.eval (aAssign (pPred + 1) pt stack) := by
      rw [natCast_subMod, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [ArithQBF.eval_not, ← hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (subMod_lt _ _)]
  | bin o e₁ e₂ ih₁ ih₂ =>
    cases o with
    | and =>
      simp only [ArithQBF.tokens, List.cons_append, List.append_assoc, arithCallSteps,
        ArithQBF.eval_bin]
      apply exists_iterate_aStep_two
      · exact ih₁ _ _
      · exact ih₂ _ _
      · dsimp only [aStep]
        rw [aAssign_cons_of_binds_false (fun _ => rfl), aAssign_cons_of_binds_false (fun _ => rfl)]
        rfl
    | or =>
      simp only [ArithQBF.tokens, List.cons_append, List.append_assoc, arithCallSteps,
        ArithQBF.eval_bin]
      apply exists_iterate_aStep_two
      · exact ih₁ _ _
      · exact ih₂ _ _
      · dsimp only [aStep]
        rw [aAssign_cons_of_binds_false (fun _ => rfl), aAssign_cons_of_binds_false (fun _ => rfl)]
        congr 2
        have hcon : ((connectiveMod (pPred + 1) .or
            (e₁.eval (aAssign (pPred + 1) pt stack)).val
            (e₂.eval (aAssign (pPred + 1) pt stack)).val : ℕ) : ZMod (pPred + 1)) =
            ArithQBF.Connective.or.apply (e₁.eval (aAssign (pPred + 1) pt stack))
              (e₂.eval (aAssign (pPred + 1) pt stack)) := by
          rw [natCast_connectiveMod, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        rw [← hcon, ZMod.val_natCast, Nat.mod_eq_of_lt (connectiveMod_lt _ _ _)]
  | op o v e ih =>
    cases o with
    | ex =>
      simp only [ArithQBF.tokens, List.cons_append, arithCallSteps, two_mul, ArithQBF.eval_op]
      apply exists_iterate_aStep_two
      · exact ih _ _
      · exact ih _ _
      · dsimp only [aStep]
        rw [aAssign_cons_op (Or.inl rfl) rfl, aAssign_cons_op (Or.inl rfl) rfl]
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]
        congr 2
        have hop : ((operatorMod (pPred + 1) .ex 0
            (e.eval (Function.update (aAssign (pPred + 1) pt stack) v 0)).val
            (e.eval (Function.update (aAssign (pPred + 1) pt stack) v 1)).val : ℕ) :
              ZMod (pPred + 1)) =
            ArithQBF.Operator.ex.apply (aAssign (pPred + 1) pt stack v)
              (e.eval (Function.update (aAssign (pPred + 1) pt stack) v 0))
              (e.eval (Function.update (aAssign (pPred + 1) pt stack) v 1)) := by
          rw [natCast_operatorMod, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          rfl
        rw [← hop, ZMod.val_natCast, Nat.mod_eq_of_lt (operatorMod_lt _ _ _ _)]
    | all =>
      simp only [ArithQBF.tokens, List.cons_append, arithCallSteps, two_mul, ArithQBF.eval_op]
      apply exists_iterate_aStep_two
      · exact ih _ _
      · exact ih _ _
      · dsimp only [aStep]
        rw [aAssign_cons_op (Or.inr (Or.inl rfl)) rfl, aAssign_cons_op (Or.inr (Or.inl rfl)) rfl]
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]
        rfl
    | lin =>
      simp only [ArithQBF.tokens, List.cons_append, arithCallSteps, two_mul, ArithQBF.eval_op]
      apply exists_iterate_aStep_two
      · exact ih _ _
      · exact ih _ _
      · dsimp only [aStep]
        rw [aAssign_cons_op (Or.inr (Or.inr rfl)) rfl, aAssign_cons_op (Or.inr (Or.inr rfl)) rfl]
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]
        congr 2
        have hop : ((operatorMod (pPred + 1) .lin (aLookup (pPred + 1) pt stack v)
            (e.eval (Function.update (aAssign (pPred + 1) pt stack) v 0)).val
            (e.eval (Function.update (aAssign (pPred + 1) pt stack) v 1)).val : ℕ) :
              ZMod (pPred + 1)) =
            ArithQBF.Operator.lin.apply (aAssign (pPred + 1) pt stack v)
              (e.eval (Function.update (aAssign (pPred + 1) pt stack) v 0))
              (e.eval (Function.update (aAssign (pPred + 1) pt stack) v 1)) := by
          rw [natCast_operatorMod, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          rfl
        rw [← hop, ZMod.val_natCast, Nat.mod_eq_of_lt (operatorMod_lt _ _ _ _)]

/-- Once the stack is empty and a value has been returned, `aStep` is stationary. -/
theorem iterate_aStep_done (pPred : ℕ) (pt : List (ℕ × ℕ))
    (input : List (ArithQBF.Kind × ℕ)) (b n : ℕ) :
    aStep^[n] ⟨pPred, pt, input, [], some b⟩ = ⟨pPred, pt, input, [], some b⟩ :=
  Function.iterate_fixed rfl n

/-! ### Part 3: Space Invariant and PSPACE Certification of the Arithmetic Evaluator -/

private def ANested (n : ℕ) : ℕ → List AFrame → Prop
  | r, [] => r ≤ n
  | r, f :: stack => r ≤ f.rest.length ∧ ANested n (f.rest.length + 1) stack

private theorem ANested.mono {n : ℕ} : ∀ {r r' : ℕ} {stack : List AFrame},
    ANested n r stack → r' ≤ r → ANested n r' stack
  | _, _, [], h, hr => le_trans hr h
  | _, _, _ :: _, h, hr => ⟨le_trans hr h.1, h.2⟩

private theorem ANested.length_le {n : ℕ} : ∀ {r : ℕ} {stack : List AFrame},
    ANested n r stack → r + stack.length ≤ n
  | _, [], h => h
  | _, _ :: _, h => by
    simp only [List.length_cons]
    linarith [h.1, h.2.length_le]

private structure AGood (pPred : ℕ) (pt : List (ℕ × ℕ)) (toks : List (ArithQBF.Kind × ℕ))
    (s : AState) : Prop where
  mod_eq : s.modulusPred = pPred
  pt_eq : s.pt = pt
  input_suf : s.input <:+ toks
  frames_suf : ∀ f ∈ s.stack, f.token :: f.rest <:+ toks
  nested : ANested toks.length s.input.length s.stack
  frames_val : ∀ f ∈ s.stack, ∀ v, f.first = some v → v < pPred + 1
  val_lt : ∀ v, s.value = some v → v < pPred + 1

private theorem aGood_init (pPred : ℕ) (pt : List (ℕ × ℕ)) (toks : List (ArithQBF.Kind × ℕ)) :
    AGood pPred pt toks ⟨pPred, pt, toks, [], none⟩ :=
  ⟨rfl, rfl, List.suffix_refl _, fun _ h => by simp at h, le_rfl,
    fun _ h => by simp at h, fun _ h => by simp at h⟩

private theorem AGood.step {pPred : ℕ} {pt : List (ℕ × ℕ)} {toks : List (ArithQBF.Kind × ℕ)}
    {s : AState} (h : AGood pPred pt toks s) : AGood pPred pt toks (aStep s) := by
  have : NeZero (pPred + 1) := ⟨Nat.succ_ne_zero _⟩
  obtain ⟨m, pt', input, stack, value⟩ := s
  obtain ⟨hm, hpt, hin, hfr, hnest, hfv, hv⟩ := h
  dsimp only at hm hpt hin hfr hnest hfv hv
  subst m; subst pt'
  rcases value with _ | b
  · rcases input with _ | ⟨⟨k, v⟩, input⟩
    · exact ⟨rfl, rfl, hin, hfr, hnest, hfv, fun _ h => by
        cases h; exact Nat.succ_pos _⟩
    · have htail : input <:+ toks := (List.suffix_cons _ _).trans hin
      have hnest' : ANested toks.length input.length stack := hnest.mono (by simp)
      cases k
      · exact ⟨rfl, rfl, htail, hfr, hnest', hfv, fun _ h => by
          cases h; exact aLookup_lt pPred pt stack v⟩
      · exact ⟨rfl, rfl, htail, hfr, hnest', hfv, fun _ h => by
          cases h; exact Nat.mod_lt _ (Nat.succ_pos _)⟩
      · exact ⟨rfl, rfl, htail, hfr, hnest', hfv, fun _ h => by
          cases h; exact Nat.succ_pos _⟩
      all_goals
        refine ⟨rfl, rfl, htail, fun f hf => ?_, ⟨le_rfl, hnest⟩,
          fun f hf u hu => ?_, fun _ h => by cases h⟩
        · rcases List.mem_cons.1 hf with rfl | hf
          · exact hin
          · exact hfr f hf
        · rcases List.mem_cons.1 hf with rfl | hf
          · simp at hu
          · exact hfv f hf u hu
  · have hb : b < pPred + 1 := hv b rfl
    rcases stack with _ | ⟨f, stack⟩
    · exact ⟨rfl, rfl, hin, hfr, hnest, hfv, hv⟩
    · have hfr' : ∀ g ∈ stack, g.token :: g.rest <:+ toks :=
        fun g hg => hfr g (List.mem_cons_of_mem _ hg)
      have hfv' : ∀ g ∈ stack, ∀ u, g.first = some u → u < pPred + 1 :=
        fun g hg => hfv g (List.mem_cons_of_mem _ hg)
      have hnest_pop : ANested toks.length input.length stack :=
        hnest.2.mono (hnest.1.trans (Nat.le_succ _))
      have hf_rest : f.rest <:+ toks :=
        (List.suffix_cons _ _).trans (hfr f (List.mem_cons_self ..))
      have mkPop : ∀ {x : ℕ}, x < pPred + 1 →
          AGood pPred pt toks ⟨pPred, pt, input, stack, some x⟩ :=
        fun hx => ⟨rfl, rfl, hin, hfr', hnest_pop, hfv', fun _ h => by cases h; exact hx⟩
      have mkBin : AGood pPred pt toks ⟨pPred, pt, input, ⟨f.token, some b, f.rest⟩ :: stack,
          none⟩ := by
        refine ⟨rfl, rfl, hin, fun g hg => ?_, hnest, fun g hg u hu => ?_, fun _ h => by simp at h⟩
        · rcases List.mem_cons.1 hg with rfl | hg
          · exact hfr f (List.mem_cons_self ..)
          · exact hfr' g hg
        · rcases List.mem_cons.1 hg with rfl | hg
          · cases hu; exact hb
          · exact hfv' g hg u hu
      have mkOp : AGood pPred pt toks ⟨pPred, pt, f.rest, ⟨f.token, some b, f.rest⟩ :: stack,
          none⟩ := by
        refine ⟨rfl, rfl, hf_rest, fun g hg => ?_, ⟨le_rfl, hnest.2⟩, fun g hg u hu => ?_,
          fun _ h => by simp at h⟩
        · rcases List.mem_cons.1 hg with rfl | hg
          · exact hfr f (List.mem_cons_self ..)
          · exact hfr' g hg
        · rcases List.mem_cons.1 hg with rfl | hg
          · cases hu; exact hb
          · exact hfv' g hg u hu
      cases hk : f.token.1 with
      | var | top | bot =>
        cases hfirst : f.first <;> dsimp only [aStep] <;> rw [hk, hfirst] <;>
          exact mkPop (Nat.mod_lt _ (Nat.succ_pos _))
      | not =>
        cases hfirst : f.first <;> dsimp only [aStep] <;> rw [hk, hfirst] <;>
          exact mkPop (subMod_lt _ _)
      | and | or =>
        cases hfirst : f.first <;> dsimp only [aStep] <;> rw [hk, hfirst]
        · exact mkBin
        · exact mkPop (connectiveMod_lt _ _ _)
      | ex | all | lin =>
        cases hfirst : f.first <;> dsimp only [aStep] <;> rw [hk, hfirst]
        · exact mkOp
        · exact mkPop (operatorMod_lt _ _ _ _)

private theorem aGood_iterate (pPred : ℕ) (pt : List (ℕ × ℕ)) (toks : List (ArithQBF.Kind × ℕ))
    (k : ℕ) : AGood pPred pt toks (aStep^[k] ⟨pPred, pt, toks, [], none⟩) := by
  induction k with
  | zero => exact aGood_init pPred pt toks
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.step

/-! ### Encodings and Polynomial-Time Certification of `aStep` -/

private def AFrame.fields (f : AFrame) :
    (ArithQBF.Kind × ℕ) × Option ℕ × List (ArithQBF.Kind × ℕ) :=
  (f.token, f.first, f.rest)

private abbrev encAFrameFields :
    (ArithQBF.Kind × ℕ) × Option ℕ × List (ArithQBF.Kind × ℕ) ↪ List Bool :=
  encPair encArithToken (encPair (encOption encUnary) (encList encArithToken))

/-- Canonical bitstring encoding of an arithmetic evaluator stack frame `AFrame`. -/
def encAFrame : AFrame ↪ List Bool :=
  ⟨fun f => encAFrameFields f.fields, fun f g h => by
    obtain ⟨⟩ := f; obtain ⟨⟩ := g
    simpa [AFrame.fields] using encAFrameFields.injective h⟩

private def AState.fields (s : AState) :
    (ℕ × List (ℕ × ℕ)) × List (ArithQBF.Kind × ℕ) × List AFrame × Option ℕ :=
  ((s.modulusPred, s.pt), s.input, s.stack, s.value)

private abbrev encAStateFields :
    (ℕ × List (ℕ × ℕ)) × List (ArithQBF.Kind × ℕ) × List AFrame × Option ℕ ↪ List Bool :=
  encPair (encPair encUnary encPt)
    (encPair (encList encArithToken) (encPair (encList encAFrame) (encOption encUnary)))

/-- Canonical bitstring encoding of an arithmetic evaluator state `AState`. -/
def encAState : AState ↪ List Bool :=
  ⟨fun s => encAStateFields s.fields, fun s t h => by
    obtain ⟨⟩ := s; obtain ⟨⟩ := t
    simpa [AState.fields, and_assoc] using encAStateFields.injective h⟩

section AStepPolyTime

open ComputableInPolyTime

attribute [local irreducible] ComputableInPolyTime

@[local fun_prop] private lemma aFields_pt :
    ComputableInPolyTime AState.fields encAState encAStateFields := of_eq fun _ => rfl

@[local fun_prop] private lemma aStateMk_pt :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × List (ArithQBF.Kind × ℕ) × List AFrame × Option ℕ =>
        AState.mk p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) encAStateFields encAState :=
  of_eq fun _ => rfl

@[local fun_prop] private lemma aFrameFields_pt :
    ComputableInPolyTime AFrame.fields encAFrame encAFrameFields := of_eq fun _ => rfl

@[local fun_prop] private lemma aFrameMk_pt :
    ComputableInPolyTime
      (fun p : (ArithQBF.Kind × ℕ) × Option ℕ × List (ArithQBF.Kind × ℕ) =>
        AFrame.mk p.1 p.2.1 p.2.2) encAFrameFields encAFrame :=
  of_eq fun _ => rfl

@[local fun_prop] private lemma aStateMk_comp_pt {α : Type} {encIn : α ↪ List Bool}
    {f₁ : α → ℕ} {f₂ : α → List (ℕ × ℕ)} {f₃ : α → List (ArithQBF.Kind × ℕ)}
    {f₄ : α → List AFrame} {f₅ : α → Option ℕ}
    (h₁ : ComputableInPolyTime f₁ encIn encUnary)
    (h₂ : ComputableInPolyTime f₂ encIn encPt)
    (h₃ : ComputableInPolyTime f₃ encIn (encList encArithToken))
    (h₄ : ComputableInPolyTime f₄ encIn (encList encAFrame))
    (h₅ : ComputableInPolyTime f₅ encIn (encOption encUnary)) :
    ComputableInPolyTime (fun a => AState.mk (f₁ a) (f₂ a) (f₃ a) (f₄ a) (f₅ a)) encIn encAState :=
  aStateMk_pt.comp ((h₁.prod h₂).prod (h₃.prod (h₄.prod h₅)))

@[local fun_prop] private lemma aFrameMk_comp_pt {α : Type} {encIn : α ↪ List Bool}
    {f₁ : α → ArithQBF.Kind × ℕ} {f₂ : α → Option ℕ} {f₃ : α → List (ArithQBF.Kind × ℕ)}
    (h₁ : ComputableInPolyTime f₁ encIn encArithToken)
    (h₂ : ComputableInPolyTime f₂ encIn (encOption encUnary))
    (h₃ : ComputableInPolyTime f₃ encIn (encList encArithToken)) :
    ComputableInPolyTime (fun a => AFrame.mk (f₁ a) (f₂ a) (f₃ a)) encIn encAFrame :=
  aFrameMk_pt.comp (h₁.prod (h₂.prod h₃))

@[local fun_prop] private lemma aMod_pt :
    ComputableInPolyTime AState.modulusPred encAState encUnary :=
  ((fst _ _).comp (fst _ _)).comp aFields_pt

@[local fun_prop] private lemma aPt_pt :
    ComputableInPolyTime AState.pt encAState encPt :=
  ((snd _ _).comp (fst _ _)).comp aFields_pt

/-- Extracting the remaining token list from an `AState` takes polynomial time. -/
theorem aInput_pt :
    ComputableInPolyTime AState.input encAState (encList encArithToken) :=
  ((fst _ _).comp (snd _ _)).comp aFields_pt

@[local fun_prop] private lemma aStack_pt :
    ComputableInPolyTime AState.stack encAState (encList encAFrame) :=
  ((fst _ _).comp ((snd _ _).comp (snd _ _))).comp aFields_pt

/-- Extracting the returned value field from an `AState` takes polynomial time. -/
theorem aValue_pt :
    ComputableInPolyTime AState.value encAState (encOption encUnary) :=
  ((snd _ _).comp ((snd _ _).comp (snd _ _))).comp aFields_pt

attribute [local fun_prop] aInput_pt aValue_pt

@[local fun_prop] private lemma aFToken_pt :
    ComputableInPolyTime AFrame.token encAFrame encArithToken :=
  (fst _ _).comp aFrameFields_pt

@[local fun_prop] private lemma aFFirst_pt :
    ComputableInPolyTime AFrame.first encAFrame (encOption encUnary) :=
  ((fst _ _).comp (snd _ _)).comp aFrameFields_pt

@[local fun_prop] private lemma aFRest_pt :
    ComputableInPolyTime AFrame.rest encAFrame (encList encArithToken) :=
  ((snd _ _).comp (snd _ _)).comp aFrameFields_pt

private def AState.head (s : AState) : ArithQBF.Kind × ℕ := s.input.headD (.top, 0)
private def AState.top (s : AState) : AFrame := s.stack.headD ⟨(.top, 0), none, []⟩
private def AState.ret (s : AState) : ℕ := s.value.getD 0
private def AState.p (s : AState) : ℕ := s.modulusPred + 1

@[local fun_prop] private lemma aHead_pt :
    ComputableInPolyTime AState.head encAState encArithToken := by unfold AState.head; fun_prop

@[local fun_prop] private lemma aTop_pt :
    ComputableInPolyTime AState.top encAState encAFrame := by unfold AState.top; fun_prop

@[local fun_prop] private lemma aRet_pt :
    ComputableInPolyTime AState.ret encAState encUnary := by unfold AState.ret; fun_prop

@[local fun_prop] private lemma aP_pt :
    ComputableInPolyTime AState.p encAState encUnary := by unfold AState.p; fun_prop

@[local fun_prop] private lemma aBinds_pt :
    ComputableInPolyTime (fun q : ℕ × AFrame => AFrame.binds q.1 q.2)
      (encPair encNat encAFrame) encBool := by
  unfold AFrame.binds
  have hk : ComputableInPolyTime
      (fun k : ArithQBF.Kind => (k == .ex || k == .all || k == .lin))
      (encFinEnum ArithQBF.Kind) encBool := of_finite _
  fun_prop

@[local fun_prop] private lemma aLookup_comp_pt {γ : Type} {encIn : γ ↪ List Bool}
    {p : γ → ℕ} {pt : γ → List (ℕ × ℕ)} {st : γ → List AFrame} {v : γ → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpt : ComputableInPolyTime pt encIn encPt)
    (hst : ComputableInPolyTime st encIn (encList encAFrame))
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => aLookup (p x) (pt x) (st x) (v x)) encIn encUnary := by
  have heq : ∀ x, aLookup (p x) (pt x) (st x) (v x) =
      ((st x).find? (AFrame.binds (v x))).elim (lookupPt (pt x) (v x) % p x)
        (fun f => if f.first.isSome then 1 % p x else 0) := by
    intro x; unfold aLookup; cases (st x).find? (AFrame.binds (v x)) <;> rfl
  simp only [heq]
  have htest : ComputableInPolyTime (fun q : γ × AFrame => AFrame.binds (v q.1) q.2)
      (encPair encIn encAFrame) encBool :=
    aBinds_pt.comp (g := fun q : γ × AFrame => (v q.1, q.2)) (by fun_prop)
  exact optionElimWithInput (findWithInput hst htest) (by fun_prop) (by fun_prop)

private def aReadStep (k : ArithQBF.Kind) (s : AState) : AState :=
  match k with
  | .var => AState.mk s.modulusPred s.pt s.input.tail s.stack
      (some (aLookup s.p s.pt s.stack s.head.2))
  | .top => AState.mk s.modulusPred s.pt s.input.tail s.stack (some (1 % s.p))
  | .bot => AState.mk s.modulusPred s.pt s.input.tail s.stack (some 0)
  | .not | .and | .or | .ex | .all | .lin =>
    AState.mk s.modulusPred s.pt s.input.tail (AFrame.mk s.head none s.input.tail :: s.stack) none

private def aRetStep (k : ArithQBF.Kind) (second : Bool) (s : AState) : AState :=
  match k, second with
  | .not, _ => AState.mk s.modulusPred s.pt s.input s.stack.tail (some (subMod s.p 1 s.ret))
  | .and, false | .or, false =>
    AState.mk s.modulusPred s.pt s.input
      (AFrame.mk s.top.token (some s.ret) s.top.rest :: s.stack.tail) none
  | .ex, false | .all, false | .lin, false =>
    AState.mk s.modulusPred s.pt s.top.rest
      (AFrame.mk s.top.token (some s.ret) s.top.rest :: s.stack.tail) none
  | .and, true =>
    AState.mk s.modulusPred s.pt s.input s.stack.tail
      (some (connectiveMod s.p .and (s.top.first.getD 0) s.ret))
  | .or, true =>
    AState.mk s.modulusPred s.pt s.input s.stack.tail
      (some (connectiveMod s.p .or (s.top.first.getD 0) s.ret))
  | .ex, true =>
    AState.mk s.modulusPred s.pt s.input s.stack.tail
      (some (operatorMod s.p .ex 0 (s.top.first.getD 0) s.ret))
  | .all, true =>
    AState.mk s.modulusPred s.pt s.input s.stack.tail
      (some (operatorMod s.p .all 0 (s.top.first.getD 0) s.ret))
  | .lin, true =>
    AState.mk s.modulusPred s.pt s.input s.stack.tail
      (some (operatorMod s.p .lin (aLookup s.p s.pt s.stack.tail s.top.token.2)
        (s.top.first.getD 0) s.ret))
  | .var, _ | .top, _ | .bot, _ =>
    AState.mk s.modulusPred s.pt s.input s.stack.tail (some (s.ret % s.p))

private theorem aStep_eq (s : AState) : aStep s =
    if s.value.isSome then
      if s.stack.isEmpty then s else aRetStep s.top.token.1 s.top.first.isSome s
    else if s.input.isEmpty then AState.mk s.modulusPred s.pt s.input s.stack (some 0)
    else aReadStep s.head.1 s := by
  obtain ⟨m, pt, input, stack, value⟩ := s
  rcases value with _ | b
  · rcases input with _ | ⟨⟨k, v⟩, input⟩
    · rfl
    · cases k <;> rfl
  · rcases stack with _ | ⟨⟨⟨k, x⟩, first, rest⟩, stack⟩
    · rfl
    · cases k <;> cases first <;> rfl

attribute [local fun_prop] computableInPolyTime_connectiveMod computableInPolyTime_operatorMod

private lemma aReadStep_pt (k : ArithQBF.Kind) :
    ComputableInPolyTime (fun s => aReadStep k s) encAState encAState := by
  cases k <;> dsimp only [aReadStep] <;> fun_prop

private lemma aRetStep_pt (k : ArithQBF.Kind) (second : Bool) :
    ComputableInPolyTime (fun s => aRetStep k second s) encAState encAState := by
  cases k <;> cases second <;> dsimp only [aRetStep] <;> fun_prop

private theorem computableInPolyTime_aStep : ComputableInPolyTime aStep encAState encAState := by
  rw [show aStep = _ from funext aStep_eq]
  refine ComputableInPolyTime.ite (optionIsSome aValue_pt)
    (ComputableInPolyTime.ite (by fun_prop) id' ?_)
    (ComputableInPolyTime.ite (by fun_prop) (by fun_prop) ?_)
  · refine finite_cases (tagEncoding := encPair (encFinEnum ArithQBF.Kind) encBool)
      (tag := fun s => (s.top.token.1, s.top.first.isSome))
      (branch := fun t => aRetStep t.1 t.2) (by fun_prop) fun t => aRetStep_pt t.1 t.2
  · refine finite_cases (tagEncoding := encFinEnum ArithQBF.Kind)
      (tag := fun s => s.head.1) (branch := aReadStep) (by fun_prop) aReadStep_pt

end AStepPolyTime

private theorem length_encAFrame_le {pPred : ℕ} {toks : List (ArithQBF.Kind × ℕ)} {f : AFrame}
    (hsuf : f.token :: f.rest <:+ toks) (hval : ∀ v, f.first = some v → v < pPred + 1) :
    (encAFrame f).length ≤ (encList encArithToken toks).length + 2 * pPred + 8 := by
  have hs := length_encList_sublist encArithToken hsuf.sublist
  have hf : (encOption encUnary f.first).length ≤ pPred + 2 := by
    cases h : f.first with
    | none => simp [encOption]
    | some v =>
      have := hval v h
      simp [encOption, encUnary_apply]
      omega
  change (encAFrameFields f.fields).length ≤ _
  enc_len [AFrame.fields] at hs ⊢

private theorem length_encAState_le {pPred : ℕ} {pt : List (ℕ × ℕ)}
    {toks : List (ArithQBF.Kind × ℕ)} {s : AState} (h : AGood pPred pt toks s) :
    let L := pPred + (encPt pt).length + (encList encArithToken toks).length
    (encAState s).length ≤ 32 * (L + 1) ^ 2 := by
  intro L
  have hin := length_encList_sublist encArithToken h.input_suf.sublist
  have hdepth : s.stack.length ≤ (encList encArithToken toks).length := by
    have h1 := h.nested.length_le
    have h2 := length_le_length_encList encArithToken toks
    omega
  have hstack : (encList encAFrame s.stack).length ≤
      s.stack.length * (2 * ((encList encArithToken toks).length + 2 * pPred + 8) + 1) :=
    length_encList_le encAFrame s.stack fun f hf =>
      length_encAFrame_le (h.frames_suf f hf) (h.frames_val f hf)
  have hv : (encOption encUnary s.value).length ≤ pPred + 2 := by
    cases h' : s.value with
    | none => simp [encOption]
    | some v =>
      have := h.val_lt v h'
      simp [encOption, encUnary_apply]
      omega
  have hmul := Nat.mul_le_mul_right
    (2 * ((encList encArithToken toks).length + 2 * pPred + 8) + 1) hdepth
  change (encAStateFields s.fields).length ≤ _
  simp only [AState.fields, h.mod_eq, h.pt_eq, length_encPair, encUnary_apply,
    List.length_replicate]
  dsimp only [L]
  nlinarith

/-- Inputs to the arithmetic evaluator: `((pPred, pt), (toks, steps))`. -/
abbrev ArithEvalIn : Type :=
  (ℕ × List (ℕ × ℕ)) × (List (ArithQBF.Kind × ℕ) × ℕ)

/-- Encoding for `ArithEvalIn` (`pPred` in unary, `steps` in binary). -/
abbrev encArithEvalIn : ArithEvalIn ↪ List Bool :=
  encPair (encPair encUnary encPt) (encPair (encList encArithToken) encNat)

/-- Run the arithmetic stack machine for `steps` steps and return the resulting state. -/
def evalArithState (x : ArithEvalIn) : AState :=
  aStep^[x.2.2] ⟨x.1.1, x.1.2, x.2.1, [], none⟩

/-- Definitional unfolding of `evalArithState` as iterated `aStep`. -/
theorem evalArithState_eq (x : ArithEvalIn) :
    evalArithState x = aStep^[x.2.2] ⟨x.1.1, x.1.2, x.2.1, [], none⟩ := by
  unfold evalArithState; rfl

/-- Evaluating an arithmetized QBF for a binary-encoded step count takes polynomial space. -/
theorem computableInPolySpace_evalArithState :
    ComputableInPolySpace evalArithState encArithEvalIn encAState := by
  unfold evalArithState
  have hn : ComputableInPolyTime (fun x : ArithEvalIn => x.2.2) encArithEvalIn encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hinit : ComputableInPolySpace
      (fun x : ArithEvalIn => (⟨x.1.1, x.1.2, x.2.1, [], none⟩ : AState))
      encArithEvalIn encAState :=
    ComputableInPolySpace.of_polyTime (by
      have h1 : ComputableInPolyTime (fun x : ArithEvalIn => x.1.1) encArithEvalIn encUnary :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have h2 : ComputableInPolyTime (fun x : ArithEvalIn => x.1.2) encArithEvalIn encPt :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have h3 : ComputableInPolyTime (fun x : ArithEvalIn => x.2.1) encArithEvalIn
          (encList encArithToken) :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
      exact aStateMk_comp_pt h1 h2 h3 (ComputableInPolyTime.const [])
        (ComputableInPolyTime.const none))
  refine ComputableInPolySpace.iterate hn hinit
    (ComputableInPolySpace.of_polyTime computableInPolyTime_aStep)
    (B := fun x => 32 * ((encArithEvalIn x).length + 1) ^ 2) (by growth_poly) fun x k _ => ?_
  have hgood := length_encAState_le (aGood_iterate x.1.1 x.1.2 x.2.1 k)
  have hL : x.1.1 + (encPt x.1.2).length + (encList encArithToken x.2.1).length ≤
      (encArithEvalIn x).length := by
    simp only [encArithEvalIn, length_encPair, encUnary_apply, List.length_replicate]
    omega
  exact hgood.trans (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (by omega) 2))

end Papers.toc_v013a004
