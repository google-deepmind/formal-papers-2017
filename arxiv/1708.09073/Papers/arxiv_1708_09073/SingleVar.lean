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

public import Papers.arxiv_1708_09073.Thompson
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Single-Variable `SMT_RL` Decision Procedure and Polynomial Size Bound

This module formalizes the `SMT_RL` grammar (`main.tex:160–169`), the `SMT-to-BFA` and
`BFA-to-TS ∘ SMT-to-BFA` pipeline (`main.tex:226–258`), **Theorem 2 (Decision procedure)**
(`main.tex:278–280`), and the explicit polynomial symbolic-size part of **Theorem 1 (Polynomial
time encoding)** (`main.tex:270–272`) of Cox and Leasure, *Model Checking Regular Language
Constraints* (`arXiv:1708.09073`). The Word-RAM polynomial-time computability part of
Theorem 1 is proved in `PolyTime.lean`.

## Main definitions

* `Papers.arxiv_1708_09073.SmtFormula`: multi-variable `SMT_RL` syntax and `Satisfies`.
* `Papers.arxiv_1708_09073.SingleSmtFormula`: single-variable `SMT_RL` syntax, `Satisfies`, and
  `size`.
* `Papers.arxiv_1708_09073.NfaFormula`: Boolean combinations of finite NFAs.
* `Papers.arxiv_1708_09073.smtToNfa`, `nfaFormulaToBfa`, `smtToBfa`, `smtToTs`, `smtToTsFin`:
  the `BFA-to-TS ∘ SMT-to-BFA` encoding pipeline.

## Main results

* `Papers.arxiv_1708_09073.smtToBfa_correct`: `x ∈ language (smtToBfa φ).toNFA ↔ φ.Satisfies x`.
* `Papers.arxiv_1708_09073.decision_procedure_single_var` (Theorem 2, `main.tex:278–280`):
  `φ.Satisfies x ↔ IsCounterexample (smtToTs syms k enc φ).toNA (smtToTs syms k enc φ).propSet x`.
* `Papers.arxiv_1708_09073.smtToTs_size_le` (Theorem 1 size bound, `main.tex:270–272`):
  explicit quadratic-in-`φ.size` upper bound on `(smtToTs syms k enc φ).size`.
-/

public section

namespace Papers.arxiv_1708_09073

open Cslib Cslib.Automata Cslib.Automata.Acceptor Cslib.Circuits Cslib.Circuits.Boolean

/-! ### `SMT_RL` Syntax and Semantics (`main.tex:160–169`) -/

/-- Multi-variable `SMT_RL` formula over variables `Var` with per-variable alphabets `α v`
(`main.tex:160–169, 290`). -/
inductive SmtFormula (Var : Type*) (α : Var → Type*) : Type _
  /-- Regular-language membership atom `v ∈ L(r)`. -/
  | mem (v : Var) (r : RegularExpression (α v))
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : SmtFormula Var α)
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : SmtFormula Var α)
  /-- Negation `¬φ`. -/
  | not (φ : SmtFormula Var α)

/-- Satisfaction of a multi-variable `SMT_RL` formula under a string assignment `ρ`
(`main.tex:169`). -/
@[expose] def SmtFormula.Satisfies {Var : Type*} {α : Var → Type*} (ρ : ∀ v : Var, List (α v)) :
    SmtFormula Var α → Prop
  | .mem v r => ρ v ∈ r.matches'
  | .and φ ψ => φ.Satisfies ρ ∧ ψ.Satisfies ρ
  | .or φ ψ => φ.Satisfies ρ ∨ ψ.Satisfies ρ
  | .not φ => ¬ φ.Satisfies ρ

/-- Satisfaction of an atomic `SmtFormula.mem`. -/
@[simp] theorem SmtFormula.satisfies_mem {Var : Type*} {α : Var → Type*}
    (ρ : ∀ v : Var, List (α v)) (v : Var) (r : RegularExpression (α v)) :
    (SmtFormula.mem v r).Satisfies ρ ↔ ρ v ∈ r.matches' := Iff.rfl

/-- Satisfaction of a conjunction `SmtFormula.and`. -/
theorem SmtFormula.satisfies_and {Var : Type*} {α : Var → Type*}
    (ρ : ∀ v : Var, List (α v)) (φ ψ : SmtFormula Var α) :
    (SmtFormula.and φ ψ).Satisfies ρ ↔ φ.Satisfies ρ ∧ ψ.Satisfies ρ := Iff.rfl

/-- Satisfaction of a disjunction `SmtFormula.or`. -/
theorem SmtFormula.satisfies_or {Var : Type*} {α : Var → Type*}
    (ρ : ∀ v : Var, List (α v)) (φ ψ : SmtFormula Var α) :
    (SmtFormula.or φ ψ).Satisfies ρ ↔ φ.Satisfies ρ ∨ ψ.Satisfies ρ := Iff.rfl

/-- Satisfaction of a negation `SmtFormula.not`. -/
@[simp] theorem SmtFormula.satisfies_not {Var : Type*} {α : Var → Type*}
    (ρ : ∀ v : Var, List (α v)) (φ : SmtFormula Var α) :
    (SmtFormula.not φ).Satisfies ρ ↔ ¬ φ.Satisfies ρ := Iff.rfl

/-- Single-variable `SMT_RL` formula over alphabet `α` (`main.tex:160–169`, Section 3). -/
inductive SingleSmtFormula (α : Type*) : Type _
  /-- Regular-language membership atom `x ∈ L(r)`. -/
  | mem (r : RegularExpression α)
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : SingleSmtFormula α)
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : SingleSmtFormula α)
  /-- Negation `¬φ`. -/
  | not (φ : SingleSmtFormula α)

/-- Satisfaction of a single-variable `SMT_RL` formula by a symbol sequence `x`
(`main.tex:169, 279`). -/
@[expose] def SingleSmtFormula.Satisfies {α : Type*} (x : List α) : SingleSmtFormula α → Prop
  | .mem r => x ∈ r.matches'
  | .and φ ψ => φ.Satisfies x ∧ ψ.Satisfies x
  | .or φ ψ => φ.Satisfies x ∨ ψ.Satisfies x
  | .not φ => ¬ φ.Satisfies x

/-- Satisfaction of an atomic `SingleSmtFormula.mem`. -/
@[simp] theorem SingleSmtFormula.satisfies_mem {α : Type*} (x : List α) (r : RegularExpression α) :
    (SingleSmtFormula.mem r).Satisfies x ↔ x ∈ r.matches' := Iff.rfl

/-- Satisfaction of `SingleSmtFormula.and`. -/
theorem SingleSmtFormula.satisfies_and {α : Type*} (x : List α) (φ ψ : SingleSmtFormula α) :
    (SingleSmtFormula.and φ ψ).Satisfies x ↔ φ.Satisfies x ∧ ψ.Satisfies x := Iff.rfl

/-- Satisfaction of `SingleSmtFormula.or`. -/
theorem SingleSmtFormula.satisfies_or {α : Type*} (x : List α) (φ ψ : SingleSmtFormula α) :
    (SingleSmtFormula.or φ ψ).Satisfies x ↔ φ.Satisfies x ∨ ψ.Satisfies x := Iff.rfl

/-- Satisfaction of `SingleSmtFormula.not`. -/
@[simp] theorem SingleSmtFormula.satisfies_not {α : Type*} (x : List α) (φ : SingleSmtFormula α) :
    (SingleSmtFormula.not φ).Satisfies x ↔ ¬ φ.Satisfies x := Iff.rfl

/-- Syntactic size of a single-variable `SMT_RL` formula (total AST nodes including regular
expressions). -/
@[expose] def SingleSmtFormula.size {α : Type*} : SingleSmtFormula α → ℕ
  | .mem r => 1 + regexSize r
  | .and φ ψ => 1 + φ.size + ψ.size
  | .or φ ψ => 1 + φ.size + ψ.size
  | .not φ => 1 + φ.size

/-- Size of `SingleSmtFormula.mem r`. -/
@[simp] theorem SingleSmtFormula.size_mem {α : Type*} (r : RegularExpression α) :
    (SingleSmtFormula.mem r).size = 1 + regexSize r := rfl
/-- Size of `SingleSmtFormula.and φ ψ`. -/
@[simp] theorem SingleSmtFormula.size_and {α : Type*} (φ ψ : SingleSmtFormula α) :
    (SingleSmtFormula.and φ ψ).size = 1 + φ.size + ψ.size := rfl
/-- Size of `SingleSmtFormula.or φ ψ`. -/
@[simp] theorem SingleSmtFormula.size_or {α : Type*} (φ ψ : SingleSmtFormula α) :
    (SingleSmtFormula.or φ ψ).size = 1 + φ.size + ψ.size := rfl
/-- Size of `SingleSmtFormula.not φ`. -/
@[simp] theorem SingleSmtFormula.size_not {α : Type*} (φ : SingleSmtFormula α) :
    (SingleSmtFormula.not φ).size = 1 + φ.size := rfl

/-- Every single-variable `SMT_RL` formula has size at least `2`. -/
theorem SingleSmtFormula.two_le_size {α : Type*} (φ : SingleSmtFormula α) : 2 ≤ φ.size := by
  induction φ with
  | mem r =>
    have hr := regexSize_pos r
    simp only [SingleSmtFormula.size]
    omega
  | and φ ψ ih₁ _ => simp only [SingleSmtFormula.size]; omega
  | or φ ψ ih₁ _ => simp only [SingleSmtFormula.size]; omega
  | not φ ih => simp only [SingleSmtFormula.size]; omega

/-- Boolean combination of finite-state NFAs over a common alphabet `α`. -/
inductive NfaFormula (α : Type*) : Type _
  /-- Atomic NFA membership `x ∈ L(A)`. -/
  | mem (A : FinNFA α)
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : NfaFormula α)
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : NfaFormula α)
  /-- Negation `¬φ`. -/
  | not (φ : NfaFormula α)

/-- Satisfaction of an `NfaFormula` by a word `x`. -/
@[expose] def NfaFormula.Satisfies {α : Type*} (x : List α) : NfaFormula α → Prop
  | .mem A => x ∈ A.language
  | .and φ ψ => φ.Satisfies x ∧ ψ.Satisfies x
  | .or φ ψ => φ.Satisfies x ∨ ψ.Satisfies x
  | .not φ => ¬ φ.Satisfies x

/-- Satisfaction of an atomic `NfaFormula.mem`. -/
@[simp] theorem NfaFormula.satisfies_mem {α : Type*} (x : List α) (A : FinNFA α) :
    (NfaFormula.mem A).Satisfies x ↔ x ∈ A.language := Iff.rfl

/-- Satisfaction of `NfaFormula.and`. -/
theorem NfaFormula.satisfies_and {α : Type*} (x : List α) (φ ψ : NfaFormula α) :
    (NfaFormula.and φ ψ).Satisfies x ↔ φ.Satisfies x ∧ ψ.Satisfies x := Iff.rfl

/-- Satisfaction of `NfaFormula.or`. -/
theorem NfaFormula.satisfies_or {α : Type*} (x : List α) (φ ψ : NfaFormula α) :
    (NfaFormula.or φ ψ).Satisfies x ↔ φ.Satisfies x ∨ ψ.Satisfies x := Iff.rfl

/-- Satisfaction of `NfaFormula.not`. -/
@[simp] theorem NfaFormula.satisfies_not {α : Type*} (x : List α) (φ : NfaFormula α) :
    (NfaFormula.not φ).Satisfies x ↔ ¬ φ.Satisfies x := Iff.rfl

/-! ### `SMT-to-BFA` and `BFA-to-TS ∘ SMT-to-BFA` (`main.tex:226–258`) -/

/-- Replace each regular expression leaf in a single-variable `SMT_RL` formula by its
ε-eliminated Thompson NFA (`Re-to-NFA`, `main.tex:231–233`). -/
@[expose] def smtToNfa {α : Type*} [DecidableEq α] : SingleSmtFormula α → NfaFormula α
  | .mem r => .mem (reToFinNFA r)
  | .and φ ψ => .and (smtToNfa φ) (smtToNfa ψ)
  | .or φ ψ => .or (smtToNfa φ) (smtToNfa ψ)
  | .not φ => .not (smtToNfa φ)

/-- Fold an `NfaFormula` into a single `BFA` via `NFA-to-BFA` and BFA Boolean operations
(`main.tex:228–233`). -/
@[expose] def nfaFormulaToBfa {α : Type*} : NfaFormula α → BFA α
  | .mem A => nfaToBfa A
  | .and φ ψ => (nfaFormulaToBfa φ).inter (nfaFormulaToBfa ψ)
  | .or φ ψ => (nfaFormulaToBfa φ).union (nfaFormulaToBfa ψ)
  | .not φ => (nfaFormulaToBfa φ).compl

/-- Full `SMT-to-BFA` translation for a single-variable `SMT_RL` formula (`main.tex:226–233`). -/
@[expose] def smtToBfa {α : Type*} [DecidableEq α] (φ : SingleSmtFormula α) : BFA α :=
  nfaFormulaToBfa (smtToNfa φ)

/-- `smtToBfa` on an atomic membership leaf equals `nfaToBfa (reToFinNFA r)`. -/
theorem smtToBfa_mem {α : Type*} [DecidableEq α] (r : RegularExpression α) :
    smtToBfa (.mem r) = nfaToBfa (reToFinNFA r) := rfl

/-- Full `BFA-to-TS ∘ SMT-to-BFA` translation for a single-variable `SMT_RL` formula
(`main.tex:270–280`). -/
@[expose] def smtToTs {α : Type*} [DecidableEq α] (syms : List α) (k : ℕ) (enc : α → Fin k → Bool)
    (φ : SingleSmtFormula α) : BoolTS α :=
  bfaToTs syms k enc (smtToBfa φ)

/-- Canonical `BFA-to-TS ∘ SMT-to-BFA` translation over the finite alphabet `Fin d` with minimal
bit width `Nat.clog 2 d`. -/
@[expose] def smtToTsFin (d : ℕ) (φ : SingleSmtFormula (Fin d)) : BoolTS (Fin d) :=
  smtToTs (List.finRange d) (Nat.clog 2 d) (finToBits d) φ

/-- Transition formula of `smtToTsFin d φ` equals that of `bfaToTs` on `smtToBfa φ`. -/
theorem smtToTsFin_trans (d : ℕ) (φ : SingleSmtFormula (Fin d)) :
    (smtToTsFin d φ).trans =
      (bfaToTs (List.finRange d) (Nat.clog 2 d) (finToBits d) (smtToBfa φ)).trans := rfl

/-! ### Correctness and Theorem 2 (Decision Procedure, `main.tex:278–280`) -/

/-- `smtToNfa` preserves satisfaction on every word. -/
theorem smtToNfa_satisfies_iff {α : Type*} [DecidableEq α] (φ : SingleSmtFormula α) (x : List α) :
    (smtToNfa φ).Satisfies x ↔ φ.Satisfies x := by
  induction φ with
  | mem r =>
    simp only [smtToNfa, NfaFormula.Satisfies, SingleSmtFormula.Satisfies, language_reToFinNFA]
  | and φ ψ ih₁ ih₂ =>
    simp only [smtToNfa, NfaFormula.Satisfies, SingleSmtFormula.Satisfies, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ =>
    simp only [smtToNfa, NfaFormula.Satisfies, SingleSmtFormula.Satisfies, ih₁, ih₂]
  | not φ ih =>
    simp only [smtToNfa, NfaFormula.Satisfies, SingleSmtFormula.Satisfies, ih]

/-- `nfaFormulaToBfa` accepts exactly the words satisfying the `NfaFormula`. -/
theorem nfaFormulaToBfa_correct {α : Type*} (ψ : NfaFormula α) (x : List α) :
    x ∈ language (nfaFormulaToBfa ψ).toNFA ↔ ψ.Satisfies x := by
  induction ψ with
  | mem A =>
    change x ∈ language (nfaToBfa A).toNFA ↔ x ∈ A.language
    rw [language_nfaToBfa]
  | and φ ψ ih₁ ih₂ =>
    change x ∈ language ((nfaFormulaToBfa φ).inter (nfaFormulaToBfa ψ)).toNFA ↔
      φ.Satisfies x ∧ ψ.Satisfies x
    rw [BFA.language_inter]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨ih₁.mp h₁, ih₂.mp h₂⟩, fun ⟨h₁, h₂⟩ => ⟨ih₁.mpr h₁, ih₂.mpr h₂⟩⟩
  | or φ ψ ih₁ ih₂ =>
    change x ∈ language ((nfaFormulaToBfa φ).union (nfaFormulaToBfa ψ)).toNFA ↔
      φ.Satisfies x ∨ ψ.Satisfies x
    rw [BFA.language_union, Language.mem_add, ih₁, ih₂]
  | not φ ih =>
    change x ∈ language (nfaFormulaToBfa φ).compl.toNFA ↔ ¬ φ.Satisfies x
    rw [BFA.language_compl]
    exact not_congr ih

/-- `smtToBfa` accepts exactly the words satisfying the single-variable `SMT_RL` formula. -/
theorem smtToBfa_correct {α : Type*} [DecidableEq α] (φ : SingleSmtFormula α) (x : List α) :
    x ∈ language (smtToBfa φ).toNFA ↔ φ.Satisfies x := by
  rw [smtToBfa, nfaFormulaToBfa_correct, smtToNfa_satisfies_iff]

/-- **Theorem (Decision procedure)** (`main.tex:278–280`): for every symbol sequence `x`,
`x ⊨ φ` iff `x` is a counterexample to the safety property of `BFA-to-TS ∘ SMT-to-BFA(φ)`. -/
theorem decision_procedure_single_var {α : Type*} [DecidableEq α]
    {syms : List α} {k : ℕ} {enc : α → Fin k → Bool}
    (hsyms : ∀ a : α, a ∈ syms) (henc : Function.Injective enc)
    (φ : SingleSmtFormula α) (x : List α) :
    φ.Satisfies x ↔
      IsCounterexample (smtToTs syms k enc φ).toNA (smtToTs syms k enc φ).propSet x := by
  rw [smtToTs, isCounterexample_bfaToTs_iff hsyms henc, smtToBfa_correct]

/-- **Theorem (Decision procedure)** specialized to `Fin d` with minimal bit encoding. -/
theorem decision_procedure_single_var_fin (d : ℕ) (φ : SingleSmtFormula (Fin d))
    (x : List (Fin d)) :
    φ.Satisfies x ↔
      IsCounterexample (smtToTsFin d φ).toNA (smtToTsFin d φ).propSet x :=
  decision_procedure_single_var List.mem_finRange (finToBits_injective d) φ x

/-! ### Explicit Polynomial Size Bounds (Theorem 1 Size Part, `main.tex:270–272`) -/

private theorem size_orChain_inputs_le {n : ℕ} (l : List (Fin n)) :
    (orChain (l.map (Formula.input (σ := signature)))).size ≤ l.length + 1 := by
  have h1 := size_orChain_le (l.map (Formula.input (σ := signature)))
  have hsum : ((l.map (Formula.input (σ := signature))).map Formula.size).sum = 0 := by
    clear h1
    rw [List.map_map]
    induction l with
    | nil => rfl
    | cons a t ih => simp [ih]
  simp only [List.length_map, hsum, zero_add] at h1
  exact h1

/-- The BFA produced by `smtToBfa φ` has at most `2 * φ.size` state bits (linear in `φ.size`). -/
theorem stateCount_smtToBfa_le {α : Type*} [DecidableEq α] (φ : SingleSmtFormula α) :
    (smtToBfa φ).stateCount ≤ 2 * φ.size := by
  induction φ with
  | mem r =>
    have hr := reToFinNFA_stateCount_le r
    change (reToFinNFA r).stateCount ≤ 2 * (1 + regexSize r)
    omega
  | and φ ψ ih₁ ih₂ =>
    change (smtToBfa φ).stateCount + (smtToBfa ψ).stateCount ≤ 2 * (1 + φ.size + ψ.size)
    omega
  | or φ ψ ih₁ ih₂ =>
    change (smtToBfa φ).stateCount + (smtToBfa ψ).stateCount ≤ 2 * (1 + φ.size + ψ.size)
    omega
  | not φ ih =>
    change (smtToBfa φ).stateCount ≤ 2 * (1 + φ.size)
    omega

/-- The initial formula of `smtToBfa φ` has at most `3 * φ.size` gates (linear in `φ.size`). -/
theorem init_size_smtToBfa_le {α : Type*} [DecidableEq α] (φ : SingleSmtFormula α) :
    (smtToBfa φ).init.size ≤ 3 * φ.size := by
  induction φ with
  | mem r =>
    have h1 := size_orChain_inputs_le ((List.finRange (reToFinNFA r).stateCount).filter
      fun q => (reToFinNFA r).start q)
    have hfilt : ((List.finRange (reToFinNFA r).stateCount).filter
        fun q => (reToFinNFA r).start q).length ≤ (reToFinNFA r).stateCount := by
      have := List.length_filter_le (fun q => (reToFinNFA r).start q)
        (List.finRange (reToFinNFA r).stateCount)
      simpa using this
    have hst := reToFinNFA_stateCount_le r
    change (orChain (((List.finRange (reToFinNFA r).stateCount).filter
      fun q => (reToFinNFA r).start q).map Formula.input)).size ≤ 3 * (1 + regexSize r)
    omega
  | and φ ψ ih₁ ih₂ =>
    change (((smtToBfa φ).init.rename (Fin.castAdd (smtToBfa ψ).stateCount)).and
      ((smtToBfa ψ).init.rename (Fin.natAdd (smtToBfa φ).stateCount))).size ≤
      3 * (1 + φ.size + ψ.size)
    simp only [Formula.size_and, size_formulaRename]
    omega
  | or φ ψ ih₁ ih₂ =>
    change (((smtToBfa φ).init.rename (Fin.castAdd (smtToBfa ψ).stateCount)).or
      ((smtToBfa ψ).init.rename (Fin.natAdd (smtToBfa φ).stateCount))).size ≤
      3 * (1 + φ.size + ψ.size)
    simp only [Formula.size_or, size_formulaRename]
    omega
  | not φ ih =>
    change (smtToBfa φ).init.not.size ≤ 3 * (1 + φ.size)
    simp only [Formula.size_not]
    omega

/-- Every per-state transition formula of `smtToBfa φ` has at most `(smtToBfa φ).stateCount + 1`
gates. -/
theorem trans_size_smtToBfa_le {α : Type*} [DecidableEq α] (φ : SingleSmtFormula α)
    (q : Fin (smtToBfa φ).stateCount) (a : α) :
    ((smtToBfa φ).trans q a).size ≤ (smtToBfa φ).stateCount + 1 := by
  induction φ with
  | mem r =>
    have h1 := size_orChain_inputs_le ((List.finRange (reToFinNFA r).stateCount).filter
      fun q' => (reToFinNFA r).step q a q')
    have hfilt : ((List.finRange (reToFinNFA r).stateCount).filter
        fun q' => (reToFinNFA r).step q a q').length ≤ (reToFinNFA r).stateCount := by
      have := List.length_filter_le (fun q' => (reToFinNFA r).step q a q')
        (List.finRange (reToFinNFA r).stateCount)
      simpa using this
    exact h1.trans (Nat.add_le_add_right hfilt 1)
  | and φ ψ ih₁ ih₂ =>
    have hadd : ∀ i : Fin ((smtToBfa φ).stateCount + (smtToBfa ψ).stateCount),
        (Fin.addCases
          (motive := fun _ => Formula signature ((smtToBfa φ).stateCount + (smtToBfa ψ).stateCount))
          (fun q₁ => ((smtToBfa φ).trans q₁ a).rename (Fin.castAdd (smtToBfa ψ).stateCount))
          (fun q₂ => ((smtToBfa ψ).trans q₂ a).rename (Fin.natAdd (smtToBfa φ).stateCount))
          i).size ≤ (smtToBfa φ).stateCount + (smtToBfa ψ).stateCount + 1 := by
      intro i
      refine Fin.addCases (motive := fun i =>
        (Fin.addCases
          (motive := fun _ => Formula signature ((smtToBfa φ).stateCount + (smtToBfa ψ).stateCount))
          (fun q₁ => ((smtToBfa φ).trans q₁ a).rename (Fin.castAdd (smtToBfa ψ).stateCount))
          (fun q₂ => ((smtToBfa ψ).trans q₂ a).rename (Fin.natAdd (smtToBfa φ).stateCount))
          i).size ≤ (smtToBfa φ).stateCount + (smtToBfa ψ).stateCount + 1) ?_ ?_ i
      · intro q₁
        simp only [Fin.addCases_left, size_formulaRename]
        have := ih₁ q₁
        omega
      · intro q₂
        simp only [Fin.addCases_right, size_formulaRename]
        have := ih₂ q₂
        omega
    exact hadd q
  | or φ ψ ih₁ ih₂ =>
    have hadd : ∀ i : Fin ((smtToBfa φ).stateCount + (smtToBfa ψ).stateCount),
        (Fin.addCases
          (motive := fun _ => Formula signature ((smtToBfa φ).stateCount + (smtToBfa ψ).stateCount))
          (fun q₁ => ((smtToBfa φ).trans q₁ a).rename (Fin.castAdd (smtToBfa ψ).stateCount))
          (fun q₂ => ((smtToBfa ψ).trans q₂ a).rename (Fin.natAdd (smtToBfa φ).stateCount))
          i).size ≤ (smtToBfa φ).stateCount + (smtToBfa ψ).stateCount + 1 := by
      intro i
      refine Fin.addCases (motive := fun i =>
        (Fin.addCases
          (motive := fun _ => Formula signature ((smtToBfa φ).stateCount + (smtToBfa ψ).stateCount))
          (fun q₁ => ((smtToBfa φ).trans q₁ a).rename (Fin.castAdd (smtToBfa ψ).stateCount))
          (fun q₂ => ((smtToBfa ψ).trans q₂ a).rename (Fin.natAdd (smtToBfa φ).stateCount))
          i).size ≤ (smtToBfa φ).stateCount + (smtToBfa ψ).stateCount + 1) ?_ ?_ i
      · intro q₁
        simp only [Fin.addCases_left, size_formulaRename]
        have := ih₁ q₁
        omega
      · intro q₂
        simp only [Fin.addCases_right, size_formulaRename]
        have := ih₂ q₂
        omega
    exact hadd q
  | not φ ih => exact ih q

/-- Size bound on the safety property formula `P` of `bfaToTs`: linear in `B.stateCount`. -/
theorem prop_size_bfaToTs_le {α : Type*} (syms : List α) (k : ℕ) (enc : α → Fin k → Bool)
    (B : BFA α) :
    (bfaToTs syms k enc B).prop.size ≤ 2 * B.stateCount + 1 := by
  let l := (List.finRange B.stateCount).map fun q =>
    if B.final q then (Formula.input q).not else Formula.input q
  change (orChain l).size ≤ 2 * B.stateCount + 1
  have h1 := size_orChain_le l
  have hlen : l.length = B.stateCount := by simp [l]
  have hsum : (l.map Formula.size).sum ≤ B.stateCount := by
    have hle := List.sum_le_length_nsmul (l.map Formula.size) 1 (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨F, hF, rfl⟩ := hx
      rw [List.mem_map] at hF
      obtain ⟨q, _, rfl⟩ := hF
      cases B.final q <;> simp)
    simp only [List.length_map, hlen, smul_eq_mul, mul_one] at hle
    exact hle
  omega

/-- Size bound on the transition-relation formula `Δ_B` of `bfaToTs`. -/
theorem trans_size_bfaToTs_le {α : Type*} (syms : List α) (k : ℕ) (enc : α → Fin k → Bool)
    (B : BFA α) (hB : ∀ q a, (B.trans q a).size ≤ B.stateCount + 1) :
    (bfaToTs syms k enc B).trans.size ≤
      B.stateCount * (2 * syms.length * (B.stateCount + 2 * k + 4) + 8) + 1 := by
  let m := B.stateCount
  let rhs : Fin m → Formula signature (m + k + m) := fun q =>
    orChain (syms.map fun a =>
      (symEqFormula m k enc a).and ((B.trans q a).rename (nextStateIdx m k)))
  have hrhs : ∀ q, (rhs q).size ≤ syms.length * (m + 2 * k + 4) + 1 := by
    intro q
    let l := syms.map fun a =>
      (symEqFormula m k enc a).and ((B.trans q a).rename (nextStateIdx m k))
    have h1 := size_orChain_le l
    have hlen : l.length = syms.length := by simp [l]
    have hsum : (l.map Formula.size).sum ≤ syms.length * (m + 2 * k + 3) := by
      have hle := List.sum_le_length_nsmul (l.map Formula.size) (m + 2 * k + 3) (by
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨F, hF, rfl⟩ := hx
        rw [List.mem_map] at hF
        obtain ⟨a, _, rfl⟩ := hF
        simp only [Formula.size_and, size_formulaRename]
        have hs := size_symEqFormula_le m k enc a
        have ht := hB q a
        omega)
      simp only [List.length_map, hlen, smul_eq_mul] at hle
      exact hle
    calc (rhs q).size ≤ (l.map Formula.size).sum + l.length + 1 := h1
      _ ≤ syms.length * (m + 2 * k + 3) + syms.length + 1 := by omega
      _ = syms.length * (m + 2 * k + 4) + 1 := by ring
  let rows := (List.finRange m).map fun q =>
    formulaIff (Formula.input (currStateIdx m k q)) (rhs q)
  change (andChain rows).size ≤ m * (2 * syms.length * (m + 2 * k + 4) + 8) + 1
  have h1 := size_andChain_le rows
  have hlen : rows.length = m := by simp [rows]
  have hsum : (rows.map Formula.size).sum ≤ m * (2 * syms.length * (m + 2 * k + 4) + 7) := by
    have hle := List.sum_le_length_nsmul (rows.map Formula.size)
        (2 * syms.length * (m + 2 * k + 4) + 7) (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨F, hF, rfl⟩ := hx
      rw [List.mem_map] at hF
      obtain ⟨q, _, rfl⟩ := hF
      simp only [size_formulaIff, Formula.size_input]
      have hq := hrhs q
      linarith)
    simp only [List.length_map, hlen, smul_eq_mul] at hle
    exact hle
  calc (andChain rows).size ≤ (rows.map Formula.size).sum + rows.length + 1 := h1
    _ ≤ m * (2 * syms.length * (m + 2 * k + 4) + 7) + m + 1 := by omega
    _ = m * (2 * syms.length * (m + 2 * k + 4) + 8) + 1 := by ring

/-- **Theorem (Polynomial time encoding — symbolic TS size bound)** (`main.tex:270–272`):
for any single-variable `SMT_RL` formula `φ`, the symbolic hardware transition system
`T = BFA-to-TS ∘ SMT-to-BFA(φ)` has `stateBits ≤ 2 * φ.size` and total syntactic size bounded by
an explicit quadratic polynomial in `φ.size` (linear in `|Σ|` and `k`). -/
theorem smtToTs_size_le {α : Type*} [DecidableEq α] (syms : List α) (k : ℕ)
    (enc : α → Fin k → Bool) (φ : SingleSmtFormula α) :
    (smtToTs syms k enc φ).size ≤
      k + 9 * φ.size + 2 +
        2 * φ.size * (2 * syms.length * (2 * φ.size + 2 * k + 4) + 8) := by
  let B := smtToBfa φ
  have hm : B.stateCount ≤ 2 * φ.size := stateCount_smtToBfa_le φ
  have hinit : B.init.size ≤ 3 * φ.size := init_size_smtToBfa_le φ
  have hprop : (bfaToTs syms k enc B).prop.size ≤ 2 * B.stateCount + 1 :=
    prop_size_bfaToTs_le syms k enc B
  have htrans : (bfaToTs syms k enc B).trans.size ≤
      B.stateCount * (2 * syms.length * (B.stateCount + 2 * k + 4) + 8) + 1 :=
    trans_size_bfaToTs_le syms k enc B (trans_size_smtToBfa_le φ)
  have htrans2 : B.stateCount * (2 * syms.length * (B.stateCount + 2 * k + 4) + 8) ≤
      2 * φ.size * (2 * syms.length * (2 * φ.size + 2 * k + 4) + 8) := by
    refine Nat.mul_le_mul hm ?_
    refine Nat.add_le_add_right ?_ 8
    exact Nat.mul_le_mul_left (2 * syms.length) (by omega)
  change B.stateCount + k + B.init.size + (bfaToTs syms k enc B).prop.size +
    (bfaToTs syms k enc B).trans.size ≤ _
  omega

/-- Explicit quadratic size bound for `smtToTsFin d φ` over `Fin d`. -/
theorem smtToTsFin_size_le (d : ℕ) (φ : SingleSmtFormula (Fin d)) :
    (smtToTsFin d φ).size ≤
      Nat.clog 2 d + 9 * φ.size + 2 +
        2 * φ.size * (2 * d * (2 * φ.size + 2 * Nat.clog 2 d + 4) + 8) := by
  have h := smtToTs_size_le (List.finRange d) (Nat.clog 2 d) (finToBits d) φ
  simpa [smtToTsFin, List.length_finRange] using h

end Papers.arxiv_1708_09073
