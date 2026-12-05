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

public import Papers.arxiv_1708_09073.MultiVar
public import Cslib.Computability.Automata.NA.Reverse
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Anchors, Bounded-History Predicates, and Reverse-BFA Deterministic Optimization

This module formalizes Section 4.2 (*Anchoring regular expressions*, `main.tex:336–345`) and the
reverse-automaton deterministic transition system optimization of Section 5 (*Practicalities*,
`main.tex:350`) of Cox and Leasure, *Model Checking Regular Language Constraints*
(`arXiv:1708.09073`).

## Main definitions

* `Papers.arxiv_1708_09073.FinNFA.reverse`, `NfaFormula.reverse`: reversal of NFAs (bridging
  directly to `Cslib.Automata.NA.FinAcc.reverse`) and `NfaFormula`s.
* `Papers.arxiv_1708_09073.revBfaToTs`, `revSmtToTs`: reversed hardware transition system
  encoding starting from the singleton final assignment `{F̃}` with deterministic forward
  equations (`main.tex:350`).
* `Papers.arxiv_1708_09073.historyShift`, `historyStream`, `HistNFA`, `HistNFA.toHistoryTS`:
  bounded-history (`h`-symbol sliding window) transition predicates and their state-register
  shift encoding initialized with `σ_s` (`main.tex:342–344`).
* `Papers.arxiv_1708_09073.AnchoredRegex`, `AnchoredRegex.MatchesAt`, `AnchoredRegex.Matches`:
  regular expressions with beginning-of-string (`^`) and end-of-string (`$`) anchors.

## Main results

* `Papers.arxiv_1708_09073.revBfaToTs_start_eq_singleton`: `revBfaToTs` has singleton initial
  state `{B.final}`.
* `Papers.arxiv_1708_09073.revBfaToTs_deterministic`: `revBfaToTs` is deterministic
  (`Cslib.LTS.Deterministic`).
* `Papers.arxiv_1708_09073.decision_procedure_rev_single_var`: reversing constituent NFAs
  together with `revBfaToTs` yields a deterministic singleton-start transition system whose
  counterexamples are identically the words satisfying `φ` (`main.tex:350`).
* `Papers.arxiv_1708_09073.mem_language_historyTS_iff`: equivalence between state-register
  history-shift execution and sliding-window acceptance (`main.tex:342–344`).
* `Papers.arxiv_1708_09073.padded_anchor_start_iff`, `padded_anchor_end_iff`: on any validly
  padded word `σ_s^a · w · σ_e^b`, the `^` and `$` anchor conditions are characterized exactly by
  `σ_{-1} = σ_s` and `σ_0 = σ_e` (`main.tex:342–344`).
-/

public section

namespace Papers.arxiv_1708_09073

open Cslib Cslib.Automata Cslib.Automata.Acceptor Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Section 5: Reverse-BFA Deterministic Transition System (`main.tex:350`) -/

/-- Reverse a `FinNFA` by reversing every transition and swapping initial and accepting states. -/
@[expose] def FinNFA.reverse {α : Type*} (A : FinNFA α) : FinNFA α where
  stateCount := A.stateCount
  start := A.accept
  accept := A.start
  step q a q' := A.step q' a q

/-- `A.reverse.toCslib` coincides definitionally with `Cslib.Automata.NA.FinAcc.reverse`. -/
theorem FinNFA.reverse_toCslib {α : Type*} (A : FinNFA α) :
    A.reverse.toCslib = A.toCslib.reverse := rfl

/-- `A.reverse` accepts a word iff `A` accepts its reversal (`Cslib.Automata.NA.FinAcc.reverse`).
-/
theorem FinNFA.mem_language_reverse_iff {α : Type*} (A : FinNFA α) (w : List α) :
    w ∈ A.reverse.language ↔ w.reverse ∈ A.language := by
  rw [FinNFA.language_eq_cslib, FinNFA.language_eq_cslib, FinNFA.reverse_toCslib]
  exact NA.FinAcc.accepts_reverse

/-- Reverse every leaf NFA in an `NfaFormula` (`main.tex:350`). -/
def NfaFormula.reverse {α : Type*} : NfaFormula α → NfaFormula α
  | .mem A => .mem A.reverse
  | .and φ ψ => .and φ.reverse ψ.reverse
  | .or φ ψ => .or φ.reverse ψ.reverse
  | .not φ => .not φ.reverse

/-- `ψ.reverse` is satisfied by `w` iff `ψ` is satisfied by `w.reverse`. -/
theorem NfaFormula.satisfies_reverse_iff {α : Type*} (ψ : NfaFormula α) (w : List α) :
    ψ.reverse.Satisfies w ↔ ψ.Satisfies w.reverse := by
  induction ψ with
  | mem A => exact A.mem_language_reverse_iff w
  | and φ ψ ih₁ ih₂ =>
    simp only [NfaFormula.reverse, NfaFormula.satisfies_and, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ =>
    simp only [NfaFormula.reverse, NfaFormula.satisfies_or, ih₁, ih₂]
  | not φ ih =>
    simp only [NfaFormula.reverse, NfaFormula.satisfies_not, ih]

/-- Reversed `BFA-to-TS` translation (`main.tex:350`): starts from the singleton final assignment
`{F̃}`, evaluates next-state bits deterministically as `Q_B'^i = ⋁_σ (x = σ ∧ Δ̃(q_i, σ)(Q_B))`,
and checks the safety invariant `¬Ĩ(Q_B)`. -/
@[expose] def revBfaToTs {α : Type*} (syms : List α) (k : ℕ) (enc : α → Fin k → Bool)
    (B : BFA α) : BoolTS α where
  stateBits := B.stateCount
  symBits := k
  symEnc := enc
  init := andChain ((List.finRange B.stateCount).map fun q =>
    if B.final q then Formula.input q else (Formula.input q).not)
  prop := B.init.not
  trans := andChain ((List.finRange B.stateCount).map fun q =>
    formulaIff (Formula.input (nextStateIdx B.stateCount k q))
      (orChain (syms.map fun a =>
        (symEqFormula B.stateCount k enc a).and
          ((B.trans q a).rename (currStateIdx B.stateCount k)))))

/-- Reversed single-variable encoding: reverses the constituent NFAs and applies `revBfaToTs`
(`main.tex:350`). -/
@[expose] def revSmtToTs {α : Type*} [DecidableEq α] (syms : List α) (k : ℕ)
    (enc : α → Fin k → Bool) (φ : SingleSmtFormula α) : BoolTS α :=
  revBfaToTs syms k enc (nfaFormulaToBfa (smtToNfa φ).reverse)

/-- `revBfaToTs` has the singleton initial state set `{B.final}` (`main.tex:350`). -/
theorem revBfaToTs_start_eq_singleton {α : Type*} (syms : List α) (k : ℕ)
    (enc : α → Fin k → Bool) (B : BFA α) :
    (revBfaToTs syms k enc B).toNA.start = { B.final } := by
  ext (y : Fin B.stateCount → Bool)
  change (revBfaToTs syms k enc B).init.eval interpretation y = true ↔ y = B.final
  simp only [revBfaToTs, eval_andChain, List.all_map, List.all_eq_true,
    List.mem_finRange, true_implies, Function.comp_apply]
  constructor
  · intro h
    funext q
    have hq := h q
    cases hf : B.final q with
    | false =>
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Formula.eval_not, Formula.eval_input,
        Bool.not_eq_true'] at hq
      exact hq
    | true =>
      simp only [hf, ↓reduceIte, Formula.eval_input] at hq
      exact hq
  · rintro rfl q
    cases hf : B.final q <;> simp [hf]

/-- Transition relation characterization of `revBfaToTs`: next state equals `B.backwardStep a y`
(deterministic forward update, `main.tex:350`). -/
theorem revBfaToTs_tr_iff {α : Type*} {syms : List α} {k : ℕ} {enc : α → Fin k → Bool}
    (hsyms : ∀ a : α, a ∈ syms) (henc : Function.Injective enc) (B : BFA α)
    (y : Fin B.stateCount → Bool) (a : α) (z : Fin B.stateCount → Bool) :
    (revBfaToTs syms k enc B).toNA.Tr y a z ↔ z = B.backwardStep a y := by
  change (revBfaToTs syms k enc B).trans.eval interpretation (packStateSymNext y (enc a) z) =
    true ↔ z = B.backwardStep a y
  simp only [revBfaToTs, eval_andChain, List.all_map, List.all_eq_true, List.mem_finRange,
    true_implies, Function.comp_apply, eval_formulaIff, Formula.eval_input,
    packStateSymNext_nextStateIdx, beq_iff_eq]
  have hrhs : ∀ q : Fin B.stateCount,
      (orChain (syms.map fun σ =>
        (symEqFormula B.stateCount k enc σ).and
          ((B.trans q σ).rename (currStateIdx B.stateCount k)))).eval
          interpretation (packStateSymNext y (enc a) z) =
        (B.trans q a).eval interpretation y := by
    intro q
    apply Bool.eq_iff_iff.mpr
    simp only [eval_orChain, List.any_map, List.any_eq_true, Function.comp_apply,
      Formula.eval_and, Bool.and_eq_true, Formula.eval_rename]
    have hcomp : packStateSymNext y (enc a) z ∘ currStateIdx B.stateCount k = y := by
      funext i; exact packStateSymNext_currStateIdx y (enc a) z i
    rw [hcomp]
    constructor
    · rintro ⟨σ, _, hσ, heval⟩
      have hσa : a = σ := henc ((eval_symEqFormula B.stateCount k enc σ y z (enc a)).mp hσ)
      rwa [hσa]
    · intro heval
      exact ⟨a, hsyms a, (eval_symEqFormula B.stateCount k enc a y z (enc a)).mpr rfl, heval⟩
  simp only [hrhs]
  constructor
  · intro h; funext q; exact h q
  · rintro rfl q; rfl

/-- `revBfaToTs` yields a deterministic transition system (`Cslib.LTS.Deterministic`,
`main.tex:350`). -/
theorem revBfaToTs_deterministic {α : Type*} {syms : List α} {k : ℕ} {enc : α → Fin k → Bool}
    (hsyms : ∀ a : α, a ∈ syms) (henc : Function.Injective enc) (B : BFA α) :
    (revBfaToTs syms k enc B).toNA.toLTS.Deterministic := by
  refine ⟨fun s a s₁ s₂ h₁ h₂ => ?_⟩
  have e₁ := (revBfaToTs_tr_iff hsyms henc B s a s₁).mp h₁
  have e₂ := (revBfaToTs_tr_iff hsyms henc B s a s₂).mp h₂
  exact e₁.trans e₂.symm

private theorem revBfaToTs_mTr_iff {α : Type*} {syms : List α} {k : ℕ} {enc : α → Fin k → Bool}
    (hsyms : ∀ a : α, a ∈ syms) (henc : Function.Injective enc) (B : BFA α)
    (y : Fin B.stateCount → Bool) (w : List α) (z : Fin B.stateCount → Bool) :
    (revBfaToTs syms k enc B).toNA.MTr y w z ↔ z = B.backwardRun w.reverse y := by
  induction w generalizing y with
  | nil =>
    rw [List.reverse_nil, BFA.backwardRun_nil]
    refine (LTS.MTr.nil_iff (revBfaToTs syms k enc B).toNA.toLTS y z).trans eq_comm
  | cons a t ih =>
    rw [List.reverse_cons, BFA.backwardRun_append, BFA.backwardRun_cons, BFA.backwardRun_nil]
    refine (LTS.MTr.cons_iff (lts := (revBfaToTs syms k enc B).toNA.toLTS)).trans ?_
    constructor
    · rintro ⟨u, htr, hrest⟩
      have hu : u = B.backwardStep a y := (revBfaToTs_tr_iff hsyms henc B y a u).mp htr
      subst hu
      exact (ih (B.backwardStep a y)).mp hrest
    · rintro rfl
      exact ⟨B.backwardStep a y, (revBfaToTs_tr_iff hsyms henc B y a _).mpr rfl,
        (ih (B.backwardStep a y)).mpr rfl⟩

/-- A word `w` is a counterexample in `revBfaToTs B` iff `w.reverse ∈ language B.toNFA`. -/
theorem isCounterexample_revBfaToTs_iff {α : Type*} {syms : List α} {k : ℕ}
    {enc : α → Fin k → Bool} (hsyms : ∀ a : α, a ∈ syms) (henc : Function.Injective enc)
    (B : BFA α) (w : List α) :
    IsCounterexample (revBfaToTs syms k enc B).toNA (revBfaToTs syms k enc B).propSet w ↔
      w.reverse ∈ language B.toNFA := by
  rw [BFA.mem_language_toNFA_iff]
  change (∃ y ∈ (revBfaToTs syms k enc B).toNA.start,
      ∃ z : Fin B.stateCount → Bool,
        (revBfaToTs syms k enc B).toNA.MTr y w z ∧
          z ∉ (revBfaToTs syms k enc B).propSet) ↔ _
  rw [revBfaToTs_start_eq_singleton]
  change (∃ y ∈ ({ B.final } : Set (Fin B.stateCount → Bool)),
      ∃ z : Fin B.stateCount → Bool,
        (revBfaToTs syms k enc B).toNA.MTr y w z ∧
          z ∉ (revBfaToTs syms k enc B).propSet) ↔ _
  simp only [Set.mem_singleton_iff, exists_eq_left, revBfaToTs_mTr_iff hsyms henc]
  change ¬ ((revBfaToTs syms k enc B).prop.eval interpretation
      (B.backwardRun w.reverse B.final) = true) ↔ _
  simp only [revBfaToTs, Formula.eval_not, Bool.not_eq_true', Bool.eq_false_iff, not_not]

/-- **Section 5 Reversed-BFA Decision Procedure** (`main.tex:350`): reversing the constituent NFAs
during `NFA-to-BFA` and reversing `BFA-to-TS` produces a deterministic transition system with a
singleton initial state whose counterexamples are identically the words satisfying `φ`. -/
theorem decision_procedure_rev_single_var {α : Type*} [DecidableEq α]
    {syms : List α} {k : ℕ} {enc : α → Fin k → Bool}
    (hsyms : ∀ a : α, a ∈ syms) (henc : Function.Injective enc)
    (φ : SingleSmtFormula α) (w : List α) :
    φ.Satisfies w ↔
      IsCounterexample (revSmtToTs syms k enc φ).toNA (revSmtToTs syms k enc φ).propSet w := by
  rw [revSmtToTs, isCounterexample_revBfaToTs_iff hsyms henc, nfaFormulaToBfa_correct,
    NfaFormula.satisfies_reverse_iff, List.reverse_reverse, smtToNfa_satisfies_iff]

/-! ### Section 4.2: Bounded-History Transition Predicates and Anchors (`main.tex:336–345`) -/

/-- Shift a length-`h` history register by pushing a new symbol `cur` into coordinate `0` and
shifting older symbols one slot back (`Σ'_j = Σ_{j-1}`, `main.tex:344`). -/
@[expose] def historyShift {α : Type*} (h : ℕ) (hist : Fin h → ExtSym α) (cur : ExtSym α) :
    Fin h → ExtSym α :=
  fun j => if hj : j.val = 0 then cur else hist ⟨j.val - 1, by omega⟩

/-- Initial history register filled with start symbols `σ_s` (`main.tex:344`). -/
@[expose] def initHistory {α : Type*} (h : ℕ) : Fin h → ExtSym α :=
  fun _ => .startSym

/-- Sliding-window expansion of an extended word `u` into a sequence of length-`h` history windows
`(σ_0, σ_{-1}, …, σ_{-h+1})` starting from `hist` (`main.tex:342`). -/
def historyStreamFrom {α : Type*} (h : ℕ) (hist : Fin h → ExtSym α) :
    List (ExtSym α) → List (Fin h → ExtSym α)
  | [] => []
  | a :: t =>
    let next := historyShift h hist a
    next :: historyStreamFrom h next t

/-- Sliding-window expansion starting from `initHistory h` (all `σ_s`). -/
def historyStream {α : Type*} (h : ℕ) (u : List (ExtSym α)) : List (Fin h → ExtSym α) :=
  historyStreamFrom h (initHistory h) u

/-- A finite automaton whose transitions inspect a bounded history window `Fin h → ExtSym α`
(`main.tex:342`). -/
structure HistNFA (α : Type*) (h : ℕ) where
  /-- Number of automaton states. -/
  stateCount : ℕ
  /-- Initial-state indicator. -/
  start : Fin stateCount → Bool
  /-- Accepting-state indicator. -/
  accept : Fin stateCount → Bool
  /-- Transition indicator on a length-`h` history window `(σ_0, σ_{-1}, …, σ_{-h+1})`. -/
  step : Fin stateCount → (Fin h → ExtSym α) → Fin stateCount → Bool

/-- View a `HistNFA` directly as a `FinNFA` over the expanded window alphabet `Fin h → ExtSym α`
(`main.tex:342`). -/
@[expose] def HistNFA.toWindowNFA {α : Type*} {h : ℕ} (A : HistNFA α h) :
    FinNFA (Fin h → ExtSym α) where
  stateCount := A.stateCount
  start := A.start
  accept := A.accept
  step := A.step

/-- Realize a `HistNFA` over single-symbol inputs `ExtSym α` by augmenting the state space with
the length-`h` shift register initialized to `σ_s` (`main.tex:344`). -/
def HistNFA.toHistoryTS {α : Type*} {h : ℕ} (A : HistNFA α h) :
    NA.FinAcc (Fin A.stateCount × (Fin h → ExtSym α)) (ExtSym α) where
  Tr s a s' :=
    s'.2 = historyShift h s.2 a ∧ A.step s.1 (historyShift h s.2 a) s'.1 = true
  start := { s | A.start s.1 = true ∧ s.2 = initHistory h }
  accept := { s | A.accept s.1 = true }

private theorem historyTS_mTr_iff {α : Type*} {h : ℕ} (A : HistNFA α h)
    {q : Fin A.stateCount} {hist : Fin h → ExtSym α} {u : List (ExtSym α)}
    {q' : Fin A.stateCount} :
    (∃ hist', A.toHistoryTS.MTr (q, hist) u (q', hist')) ↔
      A.toWindowNFA.toCslib.MTr q (historyStreamFrom h hist u) q' := by
  induction u generalizing q hist with
  | nil =>
    constructor
    · rintro ⟨hist', hm⟩
      have hpair := (LTS.MTr.nil_iff A.toHistoryTS.toLTS (q, hist) (q', hist')).mp hm
      have hqq : q = q' := (Prod.mk.inj hpair).1
      subst hqq
      exact LTS.MTr.refl
    · intro hm
      have hqq : q = q' := by
        cases hm
        rfl
      subst hqq
      exact ⟨hist, LTS.MTr.refl⟩
  | cons a t ih =>
    constructor
    · rintro ⟨hist', hm⟩
      obtain ⟨⟨q₁, h₁⟩, ⟨hh₁, hstep⟩, hrest⟩ := LTS.MTr.cons_iff.mp hm
      subst hh₁
      exact LTS.MTr.stepL hstep ((ih (q := q₁) (hist := historyShift h hist a)).mp ⟨hist', hrest⟩)
    · intro hm
      cases hm with
      | stepL hstep hrest =>
        rename_i q₁
        obtain ⟨hist', hrun⟩ := (ih (q := q₁) (hist := historyShift h hist a)).mpr hrest
        exact ⟨hist', LTS.MTr.stepL (s2 := (q₁, historyShift h hist a)) ⟨rfl, hstep⟩ hrun⟩

/-- **Bounded-history shift-register equivalence** (`main.tex:342–344`):
a padded word `u` is accepted by the history-register transition system `A.toHistoryTS` iff its
sliding-window stream `historyStream h u` is accepted by the expanded-alphabet automaton
`A.toWindowNFA`. -/
theorem mem_language_historyTS_iff {α : Type*} {h : ℕ} (A : HistNFA α h) (u : List (ExtSym α)) :
    u ∈ language A.toHistoryTS ↔ historyStream h u ∈ A.toWindowNFA.language := by
  rw [FinNFA.mem_language_iff]
  change (∃ q₀ ∈ A.toHistoryTS.start, ∃ q' ∈ A.toHistoryTS.accept, A.toHistoryTS.MTr q₀ u q') ↔ _
  simp only [HistNFA.toHistoryTS, Set.mem_ofPred_eq, historyStream]
  constructor
  · rintro ⟨⟨q₀, h₀⟩, ⟨hs, rfl⟩, ⟨q', h'⟩, hacc, hmtr⟩
    exact ⟨q₀, hs, q', hacc, (historyTS_mTr_iff A).mp ⟨h', hmtr⟩⟩
  · rintro ⟨q₀, hs, q', hacc, hmtr⟩
    obtain ⟨h', hrun⟩ := (historyTS_mTr_iff A).mpr hmtr
    exact ⟨(q₀, initHistory h), ⟨hs, rfl⟩, (q', h'), hacc, hrun⟩

/-! ### Anchored Regular Expressions (`^` and `$`, `main.tex:336–345`) -/

/-- Regular expressions extended with zero-length beginning-of-string (`^`) and end-of-string (`$`)
anchors (`main.tex:338, 353`). -/
inductive AnchoredRegex (α : Type*) : Type _
  /-- Empty language `∅`. -/
  | zero
  /-- Empty string `ε`. -/
  | epsilon
  /-- Single symbol `a`. -/
  | char (a : α)
  /-- Beginning-of-string anchor `^` (matches empty slice at index `0`). -/
  | startAnchor
  /-- End-of-string anchor `$` (matches empty slice at index `w.length`). -/
  | endAnchor
  /-- Alternation `P | Q`. -/
  | plus (P Q : AnchoredRegex α)
  /-- Concatenation `P · Q`. -/
  | comp (P Q : AnchoredRegex α)
  /-- Kleene star `P^*`. -/
  | star (P : AnchoredRegex α)

/-- Positional slice matching: `r.MatchesAt w i j` holds when `r` matches the slice `[i, j)` of
full string `w` respecting `^` and `$` anchors (`main.tex:338`). -/
@[expose] def AnchoredRegex.MatchesAt {α : Type*} (w : List α) : AnchoredRegex α → ℕ → ℕ → Prop
  | .zero, _, _ => False
  | .epsilon, i, j => i = j ∧ j ≤ w.length
  | .char a, i, j => j = i + 1 ∧ ∃ h : i < w.length, w[i]'h = a
  | .startAnchor, i, j => i = 0 ∧ j = 0
  | .endAnchor, i, j => i = w.length ∧ j = w.length
  | .plus P Q, i, j => P.MatchesAt w i j ∨ Q.MatchesAt w i j
  | .comp P Q, i, j => ∃ k, P.MatchesAt w i k ∧ Q.MatchesAt w k j
  | .star P, i, j => i ≤ w.length ∧ Relation.ReflTransGen (fun u v => P.MatchesAt w u v) i j

/-- Full-string matching for an anchored regular expression (`main.tex:338, 353`). -/
@[expose] def AnchoredRegex.Matches {α : Type*} (r : AnchoredRegex α) (w : List α) : Prop :=
  r.MatchesAt w 0 w.length

/-- Full-string matching equals `MatchesAt` over `[0, w.length)`. -/
theorem AnchoredRegex.matches_iff {α : Type*} (r : AnchoredRegex α) (w : List α) :
    r.Matches w ↔ r.MatchesAt w 0 w.length := Iff.rfl

/-- Slice matching for `.char a`. -/
theorem AnchoredRegex.matchesAt_char {α : Type*} (w : List α) (a : α) (i j : ℕ) :
    (AnchoredRegex.char a).MatchesAt w i j ↔ j = i + 1 ∧ ∃ h : i < w.length, w[i]'h = a := Iff.rfl

/-- Slice matching for `.startAnchor`. -/
theorem AnchoredRegex.matchesAt_startAnchor {α : Type*} (w : List α) (i j : ℕ) :
    (AnchoredRegex.startAnchor : AnchoredRegex α).MatchesAt w i j ↔ i = 0 ∧ j = 0 := Iff.rfl

/-- Slice matching for `.endAnchor`. -/
theorem AnchoredRegex.matchesAt_endAnchor {α : Type*} (w : List α) (i j : ℕ) :
    (AnchoredRegex.endAnchor : AnchoredRegex α).MatchesAt w i j ↔ i = w.length ∧ j = w.length :=
  Iff.rfl

/-- Slice matching for `.plus P Q`. -/
theorem AnchoredRegex.matchesAt_plus {α : Type*} (w : List α) (P Q : AnchoredRegex α) (i j : ℕ) :
    (AnchoredRegex.plus P Q).MatchesAt w i j ↔ P.MatchesAt w i j ∨ Q.MatchesAt w i j := Iff.rfl

/-- Slice matching for `.comp P Q`. -/
theorem AnchoredRegex.matchesAt_comp {α : Type*} (w : List α) (P Q : AnchoredRegex α) (i j : ℕ) :
    (AnchoredRegex.comp P Q).MatchesAt w i j ↔ ∃ k, P.MatchesAt w i k ∧ Q.MatchesAt w k j := Iff.rfl

/-- Slice matching for `.star P`. -/
theorem AnchoredRegex.matchesAt_star {α : Type*} (w : List α) (P : AnchoredRegex α) (i j : ℕ) :
    (AnchoredRegex.star P).MatchesAt w i j ↔
      i ≤ w.length ∧ Relation.ReflTransGen (fun u v => P.MatchesAt w u v) i j := Iff.rfl

/-- In any padded word `u = σ_s^a · w · σ_e^b` (`a ≥ 1`), at offset `a + k` (`0 ≤ k ≤ w.length`),
the immediately preceding symbol `u[a + k - 1]` equals `σ_s` iff `k = 0`
(characterizing the beginning-of-string anchor `^` via history length 1, `main.tex:342–344`). -/
theorem padded_anchor_start_iff {α : Type*} {a b : ℕ} (ha : 1 ≤ a)
    (w : List α) {k : ℕ} (hk : k ≤ w.length) :
    let u : List (ExtSym α) :=
      List.replicate a .startSym ++ w.map .sym ++ List.replicate b .endSym
    have hlt : a + k - 1 < u.length := by
      simp only [u, List.length_append, List.length_replicate, List.length_map]; omega
    u[a + k - 1]'hlt = .startSym ↔ k = 0 := by
  intro u hlt
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.add_zero, iff_true]
    have h1 : a - 1 <
        (List.replicate a (ExtSym.startSym : ExtSym α) ++ w.map ExtSym.sym).length := by
      simp only [List.length_append, List.length_replicate, List.length_map]; omega
    have h2 : a - 1 < (List.replicate a (ExtSym.startSym : ExtSym α)).length := by
      simp only [List.length_replicate]; omega
    rw [List.getElem_append_left h1, List.getElem_append_left h2, List.getElem_replicate]
  · simp only [hk0, iff_false]
    have h1 : a + k - 1 <
        (List.replicate a (ExtSym.startSym : ExtSym α) ++ w.map ExtSym.sym).length := by
      simp only [List.length_append, List.length_replicate, List.length_map]; omega
    have h2 : (List.replicate a (ExtSym.startSym : ExtSym α)).length ≤ a + k - 1 := by
      simp only [List.length_replicate]; omega
    rw [List.getElem_append_left h1, List.getElem_append_right h2, List.getElem_map]
    intro h
    cases h

/-- In any padded word `u = σ_s^a · w · σ_e^b` (`b ≥ 1`), at offset `a + k` (`0 ≤ k ≤ w.length`),
the symbol `u[a + k]` equals `σ_e` iff `k = w.length`
(characterizing the end-of-string anchor `$`, `main.tex:344`). -/
theorem padded_anchor_end_iff {α : Type*} {a b : ℕ} (hb : 1 ≤ b)
    (w : List α) {k : ℕ} (hk : k ≤ w.length) :
    let u : List (ExtSym α) :=
      List.replicate a .startSym ++ w.map .sym ++ List.replicate b .endSym
    have hlt : a + k < u.length := by
      simp only [u, List.length_append, List.length_replicate, List.length_map]; omega
    u[a + k]'hlt = .endSym ↔ k = w.length := by
  intro u hlt
  by_cases hkw : k = w.length
  · subst hkw
    simp only [iff_true]
    have h1 : (List.replicate a (ExtSym.startSym : ExtSym α) ++ w.map ExtSym.sym).length ≤
        a + w.length := by
      simp only [List.length_append, List.length_replicate, List.length_map]; omega
    rw [List.getElem_append_right h1, List.getElem_replicate]
  · simp only [hkw, iff_false]
    have h1 : a + k <
        (List.replicate a (ExtSym.startSym : ExtSym α) ++ w.map ExtSym.sym).length := by
      simp only [List.length_append, List.length_replicate, List.length_map]; omega
    have h2 : (List.replicate a (ExtSym.startSym : ExtSym α)).length ≤ a + k := by
      simp only [List.length_replicate]; omega
    rw [List.getElem_append_left h1, List.getElem_append_right h2, List.getElem_map]
    intro h
    cases h

end Papers.arxiv_1708_09073
