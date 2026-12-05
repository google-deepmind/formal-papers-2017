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

public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Computability.Automata.EpsilonNA.Basic
public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Circuit.Boolean.Formula
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Core Definitions: Transition Systems, Boolean Finite Automata, and Hardware Models

This module formalizes the foundational definitions and semantic equivalences of Section 2 and
Section 3 of Cox and Leasure, *Model Checking Regular Language Constraints* (`arXiv:1708.09073`).

## Main definitions

* `Papers.arxiv_1708_09073.Path`: explicit indexed execution path `(\bar{q}, \bar{\sigma}, n)`
  in a transition system `Cslib.Automata.NA`, proved equivalent to `Cslib.LTS.MTr`.
* `Papers.arxiv_1708_09073.IsInvariantValid`, `Papers.arxiv_1708_09073.IsCounterexample`:
  safety-invariant validity and counterexample traces for a transition system and invariant set `P`.
* `Papers.arxiv_1708_09073.FinNFA`, `Papers.arxiv_1708_09073.FinEpsNFA`: computable
  finite-state NFAs and ε-NFAs bridging directly to `Cslib.Automata.NA.FinAcc` and
  `Cslib.Automata.εNA.FinAcc`.
* `Papers.arxiv_1708_09073.BFA`: Boolean finite automaton with syntactic `Cslib.Circuits.Formula`
  initial and transition formulas over `Cslib.Circuits.Boolean.signature`.
* `Papers.arxiv_1708_09073.BFA.toNFA`, `Papers.arxiv_1708_09073.BFA.acceptsSubst`:
  NFA interpretation (with the backward transition relation consistent with substitution semantics,
  `BFA-to-TS`, and Section 5 reversal) and Boolean-formula substitution semantics.
* `Papers.arxiv_1708_09073.BFA.toNFALiteralSource`: the literal swapped-direction relation from
  `main.tex:175`, retained so `Examples.lean` can state and prove a concrete counterexample.
* `Papers.arxiv_1708_09073.nfaToBfa`, `Papers.arxiv_1708_09073.BFA.union`,
  `Papers.arxiv_1708_09073.BFA.inter`, `Papers.arxiv_1708_09073.BFA.compl`:
  conversion from NFA to BFA and Boolean operations on BFAs.
* `Papers.arxiv_1708_09073.BoolTS`, `Papers.arxiv_1708_09073.bfaToTs`: symbolic bit-level
  hardware transition system encoding (`BFA-to-TS`) and its exact syntactic size.

## Main results

* `Papers.arxiv_1708_09073.BFA.mem_language_toNFA_iff_acceptsSubst`: NFA acceptance of a BFA
  agrees with Boolean-formula substitution semantics.
* `Papers.arxiv_1708_09073.language_nfaToBfa`: `nfaToBfa` preserves the accepted language.
* `Papers.arxiv_1708_09073.BFA.language_union`, `BFA.language_inter`, `BFA.language_compl`:
  Boolean closure laws for BFAs.
* `Papers.arxiv_1708_09073.isCounterexample_bfaToTs_iff`: counterexamples of `bfaToTs B` are
  precisely the words accepted by `B`.
-/

public section

namespace Papers.arxiv_1708_09073

open Cslib Cslib.Automata Cslib.Automata.Acceptor Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Transition Systems, Paths, and Safety Properties -/

/-- An explicit finite path `(states, syms)` of length `n` in a transition system `S` starting in
`S.start` (`main.tex:111`). -/
structure Path {State Symbol : Type*} (S : NA State Symbol) (n : ℕ) where
  /-- Sequence of `n + 1` visited states `q₀, …, qₙ`. -/
  states : Fin (n + 1) → State
  /-- Sequence of `n` input symbols `σ₀, …, σₙ₋₁`. -/
  syms : Fin n → Symbol
  /-- The initial state belongs to `S.start`. -/
  start_mem : states 0 ∈ S.start
  /-- Each consecutive pair follows the transition relation `S.Tr`. -/
  step : ∀ i : Fin n, S.Tr (states i.castSucc) (syms i) (states i.succ)

/-- The input word traced by a path `π`. -/
def Path.word {State Symbol : Type*} {S : NA State Symbol} {n : ℕ} (π : Path S n) :
    List Symbol :=
  List.ofFn π.syms

/-- The final state reached by a path `π`. -/
def Path.lastState {State Symbol : Type*} {S : NA State Symbol} {n : ℕ} (π : Path S n) :
    State :=
  π.states (Fin.last n)

private theorem mTr_to_indexed_path {State Symbol : Type*} {S : NA State Symbol}
    {a b : State} {u : List Symbol} (h : S.MTr a u b) :
    ∃ (qs : Fin (u.length + 1) → State) (ss : Fin u.length → Symbol),
      qs 0 = a ∧ qs (Fin.last u.length) = b ∧ List.ofFn ss = u ∧
      ∀ i : Fin u.length, S.Tr (qs i.castSucc) (ss i) (qs i.succ) := by
  induction h with
  | @refl s =>
    exact ⟨fun _ => s, Fin.elim0, rfl, rfl, by simp, fun i => Fin.elim0 i⟩
  | @stepL x c y cs z hxy _ ih =>
    obtain ⟨qs, ss, hq0, hqlast, hss, hsteps⟩ := ih
    refine ⟨Fin.cons x qs, Fin.cons c ss, rfl, ?_, ?_, ?_⟩
    · change Fin.cons (α := fun _ => State) x qs (Fin.last cs.length).succ = z
      rw [Fin.cons_succ]
      exact hqlast
    · rw [List.ofFn_succ, Fin.cons_zero]
      simpa [Fin.cons_succ] using hss
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa [hq0] using hxy
      · intro j
        simpa using hsteps j

/-- Existence of an explicit indexed `Path` along `w` ending in `q` is equivalent to a `Cslib.LTS`
multistep transition from an initial state. -/
theorem exists_path_iff_mTr {State Symbol : Type*} {S : NA State Symbol}
    {w : List Symbol} {q : State} :
    (∃ π : Path S w.length, π.word = w ∧ π.lastState = q) ↔
      ∃ q₀ ∈ S.start, S.MTr q₀ w q := by
  constructor
  · rintro ⟨π, hword, hlast⟩
    refine ⟨π.states 0, π.start_mem, ?_⟩
    have haux : ∀ (r k : ℕ) (hk : k + r = w.length),
        S.MTr (π.states ⟨k, by omega⟩)
          (List.ofFn (fun j : Fin r => π.syms ⟨k + j.val, by omega⟩))
          π.lastState := by
      intro r
      induction r with
      | zero =>
        intro k hk
        have hkeq : k = w.length := by omega
        subst hkeq
        simp only [List.ofFn_zero]
        exact LTS.MTr.refl
      | succ r ih =>
        intro k hk
        have hklt : k < w.length := by omega
        have hstep : S.Tr (π.states ⟨k, by omega⟩) (π.syms ⟨k, hklt⟩)
            (π.states ⟨k + 1, by omega⟩) := π.step ⟨k, hklt⟩
        have htail := ih (k + 1) (by omega)
        rw [List.ofFn_succ]
        refine LTS.MTr.stepL hstep ?_
        convert htail using 2
        ext j
        congr 1
        ext
        simp only [Fin.val_succ]
        omega
    have h0 := haux w.length 0 (Nat.zero_add w.length)
    have hfn : List.ofFn (fun j : Fin w.length => π.syms ⟨0 + j.val, by omega⟩) = w := by
      calc List.ofFn (fun j : Fin w.length => π.syms ⟨0 + j.val, by omega⟩)
          = List.ofFn π.syms := by
            congr 1
            funext j
            congr 1
            ext
            simp
        _ = π.word := rfl
        _ = w := hword
    rw [hfn, hlast] at h0
    exact h0
  · rintro ⟨q₀, hq₀, hmtr⟩
    obtain ⟨qs, ss, hq0, hqlast, hss, hsteps⟩ := mTr_to_indexed_path hmtr
    exact ⟨{ states := qs, syms := ss, start_mem := by rwa [hq0], step := hsteps },
      hss, hqlast⟩

/-- A safety invariant `P : Set State` is valid for transition system `S` if every state reachable
from `S.start` lies in `P`. -/
@[expose] def IsInvariantValid {State Symbol : Type*} (S : NA State Symbol) (P : Set State) :
    Prop :=
  ∀ q₀ ∈ S.start, ∀ w q, S.MTr q₀ w q → q ∈ P

/-- A word `w` is a counterexample to safety invariant `P` in `S` if some execution along `w`
starts in `S.start` and ends in a state outside `P`. -/
@[expose] def IsCounterexample {State Symbol : Type*} (S : NA State Symbol) (P : Set State)
    (w : List Symbol) : Prop :=
  ∃ q₀ ∈ S.start, ∃ q, S.MTr q₀ w q ∧ q ∉ P

/-- Counterexample characterization in terms of multi-step transitions from `S.start`. -/
theorem isCounterexample_iff {State Symbol : Type*} {S : NA State Symbol} {P : Set State}
    {w : List Symbol} :
    IsCounterexample S P w ↔ ∃ q₀ ∈ S.start, ∃ q, S.MTr q₀ w q ∧ q ∉ P :=
  Iff.rfl

/-- Safety invariant validity is the absence of counterexamples. -/
theorem isInvariantValid_iff_not_exists_counterexample {State Symbol : Type*}
    {S : NA State Symbol} {P : Set State} :
    IsInvariantValid S P ↔ ¬ ∃ w, IsCounterexample S P w := by
  simp only [IsInvariantValid, IsCounterexample, not_exists, not_and, not_not]
  exact ⟨fun h w q₀ hq₀ q hmtr => h q₀ hq₀ w q hmtr, fun h q₀ hq₀ w q hmtr => h w q₀ hq₀ q hmtr⟩

/-- For an NFA `A`, a word belongs to `language A` iff it is a counterexample to the safety
invariant `A.acceptᶜ` (`main.tex:113, 157`). -/
theorem mem_language_iff_isCounterexample {State Symbol : Type*}
    {A : NA.FinAcc State Symbol} {w : List Symbol} :
    w ∈ language A ↔ IsCounterexample A.toNA A.acceptᶜ w := by
  simp only [language, Accepts, IsCounterexample, Set.mem_compl_iff, not_not]
  exact ⟨fun ⟨q₀, hq₀, q, hq, hmtr⟩ => ⟨q₀, hq₀, q, hmtr, hq⟩,
    fun ⟨q₀, hq₀, q, hmtr, hq⟩ => ⟨q₀, hq₀, q, hq, hmtr⟩⟩

/-- An NFA's language is empty iff the safety invariant `A.acceptᶜ` is valid (`main.tex:113`). -/
theorem language_eq_zero_iff_isInvariantValid {State Symbol : Type*}
    {A : NA.FinAcc State Symbol} :
    language A = 0 ↔ IsInvariantValid A.toNA A.acceptᶜ := by
  rw [isInvariantValid_iff_not_exists_counterexample]
  constructor
  · intro h ⟨w, hw⟩
    have hmem : w ∈ language A := mem_language_iff_isCounterexample.mpr hw
    rw [h] at hmem
    exact hmem
  · intro h
    ext w
    change w ∈ language A ↔ False
    rw [iff_false]
    intro hmem
    exact h ⟨w, mem_language_iff_isCounterexample.mp hmem⟩

/-! ### Computable Finite NFAs and ε-NFAs -/

/-- A computable finite-state NFA with state set `Fin stateCount`. -/
structure FinNFA (α : Type*) where
  /-- Number of states `|Q|`. -/
  stateCount : ℕ
  /-- Indicator of initial states `I`. -/
  start : Fin stateCount → Bool
  /-- Indicator of accepting states `F`. -/
  accept : Fin stateCount → Bool
  /-- Transition indicator `Δ(q, σ, q')`. -/
  step : Fin stateCount → α → Fin stateCount → Bool

/-- View a `FinNFA` as a canonical `Cslib.Automata.NA.FinAcc`. -/
@[expose] def FinNFA.toCslib {α : Type*} (A : FinNFA α) : NA.FinAcc (Fin A.stateCount) α where
  Tr q a q' := A.step q a q' = true
  start := { q | A.start q = true }
  accept := { q | A.accept q = true }

/-- Transition relation of `A.toCslib`. -/
@[simp] theorem FinNFA.toCslib_tr {α : Type*} (A : FinNFA α) (q : Fin A.stateCount)
    (a : α) (q' : Fin A.stateCount) :
    A.toCslib.Tr q a q' ↔ A.step q a q' = true := by rfl

/-- Start-state membership of `A.toCslib`. -/
@[simp] theorem FinNFA.mem_toCslib_start {α : Type*} (A : FinNFA α) (q : Fin A.stateCount) :
    q ∈ A.toCslib.start ↔ A.start q = true := by rfl

/-- Accepting-state membership of `A.toCslib`. -/
@[simp] theorem FinNFA.mem_toCslib_accept {α : Type*} (A : FinNFA α) (q : Fin A.stateCount) :
    q ∈ A.toCslib.accept ↔ A.accept q = true := by rfl

/-- The language accepted by a `FinNFA`, defined directly via `Cslib`'s `Acceptor.language`. -/
def FinNFA.language {α : Type*} (A : FinNFA α) : Language α :=
  Acceptor.language A.toCslib

/-- Unfolding lemma expressing `A.language` via `Acceptor.language A.toCslib`. -/
theorem FinNFA.language_eq_cslib {α : Type*} (A : FinNFA α) :
    A.language = Acceptor.language A.toCslib := by rfl

/-- Membership in `A.language` in terms of `A.toCslib`. -/
theorem FinNFA.mem_language_iff {α : Type*} {A : FinNFA α} {w : List α} :
    w ∈ A.language ↔ ∃ q₀, A.start q₀ = true ∧ ∃ q, A.accept q = true ∧ A.toCslib.MTr q₀ w q := by
  simp only [FinNFA.language, Acceptor.language, Accepts, FinNFA.toCslib, Set.mem_ofPred_eq]
  exact ⟨fun ⟨q₀, h₀, q, hq, hm⟩ => ⟨q₀, h₀, q, hq, hm⟩,
    fun ⟨q₀, h₀, q, hq, hm⟩ => ⟨q₀, h₀, q, hq, hm⟩⟩

/-- A computable finite-state ε-NFA with state set `Fin stateCount`. -/
structure FinEpsNFA (α : Type*) where
  /-- Number of states. -/
  stateCount : ℕ
  /-- Indicator of initial states. -/
  start : Fin stateCount → Bool
  /-- Indicator of accepting states. -/
  accept : Fin stateCount → Bool
  /-- Indicator of ε-transitions. -/
  eps : Fin stateCount → Fin stateCount → Bool
  /-- Indicator of symbol transitions. -/
  step : Fin stateCount → α → Fin stateCount → Bool

/-- View a `FinEpsNFA` as a canonical `Cslib.Automata.εNA.FinAcc`. -/
@[expose] def FinEpsNFA.toCslib {α : Type*} (A : FinEpsNFA α) :
    εNA.FinAcc (Fin A.stateCount) α where
  Tr q μ q' := match μ with
    | none => A.eps q q' = true
    | some a => A.step q a q' = true
  start := { q | A.start q = true }
  accept := { q | A.accept q = true }

/-- ε-transition relation of `A.toCslib`. -/
@[simp] theorem FinEpsNFA.toCslib_tr_none {α : Type*} (A : FinEpsNFA α)
    (q q' : Fin A.stateCount) :
    A.toCslib.Tr q none q' ↔ A.eps q q' = true := by rfl

/-- Symbol-transition relation of `A.toCslib`. -/
@[simp] theorem FinEpsNFA.toCslib_tr_some {α : Type*} (A : FinEpsNFA α)
    (q : Fin A.stateCount) (a : α) (q' : Fin A.stateCount) :
    A.toCslib.Tr q (some a) q' ↔ A.step q a q' = true := by rfl

/-- Start-state membership of `A.toCslib`. -/
@[simp] theorem FinEpsNFA.mem_toCslib_start {α : Type*} (A : FinEpsNFA α)
    (q : Fin A.stateCount) :
    q ∈ A.toCslib.start ↔ A.start q = true := by rfl

/-- Accepting-state membership of `A.toCslib`. -/
@[simp] theorem FinEpsNFA.mem_toCslib_accept {α : Type*} (A : FinEpsNFA α)
    (q : Fin A.stateCount) :
    q ∈ A.toCslib.accept ↔ A.accept q = true := by rfl

/-! ### Boolean Formula Helpers on `Cslib.Circuits.Formula` -/

/-- Boolean biconditional `(F ∧ G) ∨ (¬F ∧ ¬G)` as a `Cslib.Circuits.Formula`. -/
@[expose] def formulaIff {n : ℕ} (F G : Formula signature n) : Formula signature n :=
  (F.and G).or (F.not.and G.not)

/-- Disjunctive normal expansion of `formulaIff F G`. -/
theorem formulaIff_eq_or {n : ℕ} (F G : Formula signature n) :
    formulaIff F G = (F.and G).or (F.not.and G.not) := rfl

/-- Evaluating `formulaIff F G` tests Boolean equality of the evaluations of `F` and `G`. -/
@[simp] theorem eval_formulaIff {n : ℕ} (F G : Formula signature n) (x : Fin n → Bool) :
    (formulaIff F G).eval interpretation x =
      (F.eval interpretation x == G.eval interpretation x) := by
  simp only [formulaIff, Formula.eval_or, Formula.eval_and, Formula.eval_not]
  cases F.eval interpretation x <;> cases G.eval interpretation x <;> rfl

/-- Exact operation-node size of `formulaIff F G`. -/
@[simp] theorem size_formulaIff {n : ℕ} (F G : Formula signature n) :
    (formulaIff F G).size = 2 * F.size + 2 * G.size + 5 := by
  simp only [formulaIff, Formula.size_or, Formula.size_and, Formula.size_not]
  omega

/-- Renaming inputs preserves operation-node size. -/
@[simp] theorem size_formulaRename {n m : ℕ} (f : Fin n → Fin m) (F : Formula signature n) :
    (F.rename f).size = F.size := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    simp only [Formula.rename, Formula.gate_bind, Formula.size_gate] at ih ⊢
    simp only [ih]

/-- Left-associated disjunction chain over a list of Boolean formulas (`const false` if empty). -/
@[expose] def orChain {n : ℕ} : List (Formula signature n) → Formula signature n
  | [] => Formula.const false
  | F :: t => t.foldl Formula.or F

/-- Empty disjunction chain is `Formula.const false`. -/
@[simp] theorem orChain_nil {n : ℕ} : orChain (n := n) [] = Formula.const false := rfl

/-- Non-empty disjunction chain folds `Formula.or` over the tail. -/
theorem orChain_cons {n : ℕ} (F : Formula signature n) (t : List (Formula signature n)) :
    orChain (F :: t) = t.foldl Formula.or F := rfl

/-- Left-associated conjunction chain over a list of Boolean formulas (`const true` if empty). -/
@[expose] def andChain {n : ℕ} : List (Formula signature n) → Formula signature n
  | [] => Formula.const true
  | F :: t => t.foldl Formula.and F

/-- Empty conjunction chain is `Formula.const true`. -/
@[simp] theorem andChain_nil {n : ℕ} : andChain (n := n) [] = Formula.const true := rfl

/-- Non-empty conjunction chain folds `Formula.and` over the tail. -/
theorem andChain_cons {n : ℕ} (F : Formula signature n) (t : List (Formula signature n)) :
    andChain (F :: t) = t.foldl Formula.and F := rfl

private theorem eval_foldl_or {n : ℕ} (acc : Formula signature n)
    (l : List (Formula signature n)) (x : Fin n → Bool) :
    (l.foldl Formula.or acc).eval interpretation x =
      (acc.eval interpretation x || l.any fun F => F.eval interpretation x) := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, Formula.eval_or, List.any_cons, Bool.or_assoc]

private theorem eval_foldl_and {n : ℕ} (acc : Formula signature n)
    (l : List (Formula signature n)) (x : Fin n → Bool) :
    (l.foldl Formula.and acc).eval interpretation x =
      (acc.eval interpretation x && l.all fun F => F.eval interpretation x) := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, Formula.eval_and, List.all_cons, Bool.and_assoc]

/-- Evaluating `orChain l` tests whether any formula in `l` evaluates to `true`. -/
@[simp] theorem eval_orChain {n : ℕ} (l : List (Formula signature n)) (x : Fin n → Bool) :
    (orChain l).eval interpretation x = l.any fun F => F.eval interpretation x := by
  cases l with
  | nil => simp [orChain]
  | cons a t => simp [orChain, eval_foldl_or]

/-- Evaluating `andChain l` tests whether every formula in `l` evaluates to `true`. -/
@[simp] theorem eval_andChain {n : ℕ} (l : List (Formula signature n)) (x : Fin n → Bool) :
    (andChain l).eval interpretation x = l.all fun F => F.eval interpretation x := by
  cases l with
  | nil => simp [andChain]
  | cons a t => simp [andChain, eval_foldl_and]

private theorem size_foldl_or {n : ℕ} (acc : Formula signature n)
    (l : List (Formula signature n)) :
    (l.foldl Formula.or acc).size = acc.size + (l.map Formula.size).sum + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, Formula.size_or, List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem size_foldl_and {n : ℕ} (acc : Formula signature n)
    (l : List (Formula signature n)) :
    (l.foldl Formula.and acc).size = acc.size + (l.map Formula.size).sum + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, Formula.size_and, List.map_cons, List.sum_cons,
      List.length_cons]
    omega

/-- Upper bound on the operation-node size of `orChain` (including the empty list). -/
theorem size_orChain_le {n : ℕ} (l : List (Formula signature n)) :
    (orChain l).size ≤ (l.map Formula.size).sum + l.length + 1 := by
  cases l with
  | nil => simp [orChain]
  | cons a t =>
    simp only [orChain, size_foldl_or, List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Upper bound on the operation-node size of `andChain` (including the empty list). -/
theorem size_andChain_le {n : ℕ} (l : List (Formula signature n)) :
    (andChain l).size ≤ (l.map Formula.size).sum + l.length + 1 := by
  cases l with
  | nil => simp [andChain]
  | cons a t =>
    simp only [andChain, size_foldl_and, List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem rename_const {n m : ℕ} (f : Fin n → Fin m) (b : Bool) :
    (Formula.const (n := n) b).rename f = Formula.const b := by
  simp only [Formula.rename, Formula.const, Formula.gate_bind]
  congr 1
  funext j
  exact Fin.elim0 j

private theorem rename_or {n m : ℕ} (f : Fin n → Fin m) (F G : Formula signature n) :
    (F.or G).rename f = (F.rename f).or (G.rename f) := by
  simp only [Formula.rename, Formula.or, Formula.gate_bind]
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem rename_foldl_or {n m : ℕ} (f : Fin n → Fin m) (acc : Formula signature n)
    (l : List (Formula signature n)) :
    (l.foldl Formula.or acc).rename f =
      (l.map (Formula.rename f)).foldl Formula.or (acc.rename f) := by
  induction l generalizing acc with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, ih, rename_or]

/-- Renaming inputs commutes with `orChain`. -/
theorem rename_orChain {n m : ℕ} (f : Fin n → Fin m) (l : List (Formula signature n)) :
    (orChain l).rename f = orChain (l.map (Formula.rename f)) := by
  cases l with
  | nil => exact rename_const f false
  | cons a t => exact rename_foldl_or f a t

/-! ### Boolean Finite Automata (BFA) -/

/-- A Boolean finite automaton `B = (Σ, Q̃, Ĩ, F̃, Δ̃)` with `stateCount = |Q̃|` states
(`main.tex:171`), using syntactic `Cslib.Circuits.Formula` over `Boolean.signature`. -/
structure BFA (α : Type*) where
  /-- Number of BFA states `|Q̃|`. -/
  stateCount : ℕ
  /-- Initial Boolean formula `Ĩ` over `Fin stateCount`. -/
  init : Formula signature stateCount
  /-- Final truth assignment `F̃ : Q̃ → {0, 1}`. -/
  final : Fin stateCount → Bool
  /-- Transition Boolean formulas `Δ̃(q, σ)` over `Fin stateCount`. -/
  trans : Fin stateCount → α → Formula signature stateCount

namespace BFA

variable {α : Type*}

/-- One backward step on valuations: given a post-state valuation `v`, compute the unique
pre-state valuation `q ↦ Δ̃(q, σ)(v)`. -/
@[expose] def backwardStep (B : BFA α) (a : α) (v : Fin B.stateCount → Bool) :
    Fin B.stateCount → Bool :=
  fun q => (B.trans q a).eval interpretation v

/-- Iterated backward evaluation of a word `w` from a terminal valuation `v`. -/
def backwardRun (B : BFA α) (w : List α) (v : Fin B.stateCount → Bool) :
    Fin B.stateCount → Bool :=
  w.foldr B.backwardStep v

/-- `backwardRun` on the empty word is the identity. -/
@[simp] theorem backwardRun_nil (B : BFA α) (v : Fin B.stateCount → Bool) :
    B.backwardRun [] v = v := by
  rfl

/-- `backwardRun` on `a :: w` applies `backwardStep a` after `backwardRun w`. -/
@[simp] theorem backwardRun_cons (B : BFA α) (a : α) (w : List α)
    (v : Fin B.stateCount → Bool) :
    B.backwardRun (a :: w) v = B.backwardStep a (B.backwardRun w v) := by
  rfl

/-- `backwardRun` over an appended word `w₁ ++ w₂` runs `w₂` then `w₁`. -/
@[simp] theorem backwardRun_append (B : BFA α) (w₁ w₂ : List α)
    (v : Fin B.stateCount → Bool) :
    B.backwardRun (w₁ ++ w₂) v = B.backwardRun w₁ (B.backwardRun w₂ v) := by
  simp [backwardRun, List.foldr_append]

/-- Interpret a BFA as an NFA on state space `Fin B.stateCount → Bool` with initial set
`{ y | Ĩ(y) = 1 }`, singleton accepting set `{ F̃ }`, and backward-functional transition relation
`∀ q, y q = Δ̃(q, σ)(z)` (matching substitution semantics `main.tex:178`, `BFA-to-TS`
`main.tex:256`, and Section 5 reversal `main.tex:350`). -/
def toNFA (B : BFA α) : NA.FinAcc (Fin B.stateCount → Bool) α where
  Tr y a z := ∀ q : Fin B.stateCount, y q = (B.trans q a).eval interpretation z
  start := { y | B.init.eval interpretation y = true }
  accept := { B.final }

/-- The literal NFA interpretation printed at `main.tex:175` with swapped valuation variables
`∀ q, z q = Δ̃(q, σ)(y)`, provided to document and verify the discrepancy in `Examples.lean`. -/
@[expose] def toNFALiteralSource (B : BFA α) : NA.FinAcc (Fin B.stateCount → Bool) α where
  Tr y a z := ∀ q : Fin B.stateCount, z q = (B.trans q a).eval interpretation y
  start := { y | B.init.eval interpretation y = true }
  accept := { B.final }

/-- Multistep transitions in `B.toNFA` characterize `backwardRun` uniquely. -/
theorem toNFA_mTr_iff (B : BFA α) {y z : Fin B.stateCount → Bool} {w : List α} :
    B.toNFA.MTr y w z ↔ y = B.backwardRun w z := by
  induction w generalizing y with
  | nil =>
    simp only [LTS.MTr.nil_iff, backwardRun_nil]
  | cons a w ih =>
    rw [LTS.MTr.cons_iff, backwardRun_cons]
    constructor
    · rintro ⟨u, htr, hrest⟩
      have hu : u = B.backwardRun w z := ih.mp hrest
      subst hu
      funext q
      exact htr q
    · rintro rfl
      exact ⟨B.backwardRun w z, fun _ => rfl, ih.mpr rfl⟩

/-- Acceptance of a word in `B.toNFA` in terms of `backwardRun`. -/
theorem mem_language_toNFA_iff (B : BFA α) {w : List α} :
    w ∈ language B.toNFA ↔ B.init.eval interpretation (B.backwardRun w B.final) = true := by
  simp only [language, Accepts, toNFA, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, z, rfl, hmtr⟩
    have hyeq : y = B.backwardRun w B.final := B.toNFA_mTr_iff.mp hmtr
    rwa [← hyeq]
  · intro h
    exact ⟨B.backwardRun w B.final, h, B.final, rfl, B.toNFA_mTr_iff.mpr rfl⟩

/-- One syntactic substitution step `G[q ↦ Δ̃(q, σ)]` (`main.tex:178`). -/
@[expose] def stepFormula (B : BFA α) (G : Formula signature B.stateCount) (a : α) :
    Formula signature B.stateCount :=
  G.bind fun q => B.trans q a

/-- Iterated substitution starting from `B.init` along word `w` (`main.tex:178`). -/
@[expose] def runFormula (B : BFA α) (w : List α) : Formula signature B.stateCount :=
  w.foldl B.stepFormula B.init

/-- Substitution-based acceptance of a word by a BFA (`main.tex:178`). -/
@[expose] def acceptsSubst (B : BFA α) (w : List α) : Prop :=
  (B.runFormula w).eval interpretation B.final = true

/-- Evaluating a single formula substitution equals evaluating on `backwardStep`. -/
theorem eval_stepFormula (B : BFA α) (G : Formula signature B.stateCount) (a : α)
    (v : Fin B.stateCount → Bool) :
    (B.stepFormula G a).eval interpretation v = G.eval interpretation (B.backwardStep a v) :=
  Formula.eval_bind interpretation G (fun q => B.trans q a) v

/-- Evaluating the iterated substitution `B.runFormula w` equals evaluating `B.init` on
`B.backwardRun w`. -/
theorem eval_runFormula (B : BFA α) (w : List α) (v : Fin B.stateCount → Bool) :
    (B.runFormula w).eval interpretation v = B.init.eval interpretation (B.backwardRun w v) := by
  have hgen : ∀ (G : Formula signature B.stateCount) (u : List α) (x : Fin B.stateCount → Bool),
      (u.foldl B.stepFormula G).eval interpretation x =
        G.eval interpretation (B.backwardRun u x) := by
    intro G u
    induction u generalizing G with
    | nil => intro x; rfl
    | cons a t ih =>
      intro x
      simp only [List.foldl_cons, backwardRun_cons]
      rw [ih (B.stepFormula G a) x, eval_stepFormula]
  exact hgen B.init w v

/-- NFA acceptance of a BFA coincides with Boolean-formula substitution acceptance
(`main.tex:178`). -/
theorem mem_language_toNFA_iff_acceptsSubst (B : BFA α) {w : List α} :
    w ∈ language B.toNFA ↔ B.acceptsSubst w := by
  rw [mem_language_toNFA_iff, acceptsSubst, eval_runFormula]

/-- Disjoint union of two BFAs for union (`B₁ ∪ B₂`, `main.tex:204–205`). -/
@[expose] def union (B₁ B₂ : BFA α) : BFA α where
  stateCount := B₁.stateCount + B₂.stateCount
  init := (B₁.init.rename (Fin.castAdd B₂.stateCount)).or
    (B₂.init.rename (Fin.natAdd B₁.stateCount))
  final := Fin.addCases B₁.final B₂.final
  trans q a := Fin.addCases
    (fun q₁ => (B₁.trans q₁ a).rename (Fin.castAdd B₂.stateCount))
    (fun q₂ => (B₂.trans q₂ a).rename (Fin.natAdd B₁.stateCount)) q

/-- Disjoint union of two BFAs for intersection (`B₁ ∩ B₂`, `main.tex:206–207`). -/
@[expose] def inter (B₁ B₂ : BFA α) : BFA α where
  stateCount := B₁.stateCount + B₂.stateCount
  init := (B₁.init.rename (Fin.castAdd B₂.stateCount)).and
    (B₂.init.rename (Fin.natAdd B₁.stateCount))
  final := Fin.addCases B₁.final B₂.final
  trans q a := Fin.addCases
    (fun q₁ => (B₁.trans q₁ a).rename (Fin.castAdd B₂.stateCount))
    (fun q₂ => (B₂.trans q₂ a).rename (Fin.natAdd B₁.stateCount)) q

/-- Complement of a BFA (`Bᶜ`, `main.tex:208`). -/
@[expose] def compl (B : BFA α) : BFA α where
  stateCount := B.stateCount
  init := B.init.not
  final := B.final
  trans := B.trans

private theorem addCases_comp_castAdd {m n : ℕ} {β : Type*} (f : Fin m → β) (g : Fin n → β) :
    Fin.addCases f g ∘ Fin.castAdd n = f := by
  funext i
  exact Fin.addCases_left (motive := fun _ => β) i

private theorem addCases_comp_natAdd {m n : ℕ} {β : Type*} (f : Fin m → β) (g : Fin n → β) :
    Fin.addCases f g ∘ Fin.natAdd m = g := by
  funext i
  exact Fin.addCases_right (motive := fun _ => β) i

private theorem backwardStep_union (B₁ B₂ : BFA α) (a : α)
    (v₁ : Fin B₁.stateCount → Bool) (v₂ : Fin B₂.stateCount → Bool) :
    (B₁.union B₂).backwardStep a (Fin.addCases v₁ v₂) =
      Fin.addCases (B₁.backwardStep a v₁) (B₂.backwardStep a v₂) := by
  funext q
  refine Fin.addCases (motive := fun q =>
    (B₁.union B₂).backwardStep a (Fin.addCases v₁ v₂) q =
      Fin.addCases (B₁.backwardStep a v₁) (B₂.backwardStep a v₂) q) ?_ ?_ q
  · intro q₁
    simp only [backwardStep, union, Fin.addCases_left, Formula.eval_rename, addCases_comp_castAdd]
  · intro q₂
    simp only [backwardStep, union, Fin.addCases_right, Formula.eval_rename, addCases_comp_natAdd]

private theorem backwardRun_union (B₁ B₂ : BFA α) (w : List α)
    (v₁ : Fin B₁.stateCount → Bool) (v₂ : Fin B₂.stateCount → Bool) :
    (B₁.union B₂).backwardRun w (Fin.addCases v₁ v₂) =
      Fin.addCases (B₁.backwardRun w v₁) (B₂.backwardRun w v₂) := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    change (B₁.union B₂).backwardStep a ((B₁.union B₂).backwardRun t (Fin.addCases v₁ v₂)) =
      Fin.addCases (B₁.backwardStep a (B₁.backwardRun t v₁))
        (B₂.backwardStep a (B₂.backwardRun t v₂))
    rw [ih, backwardStep_union]

private theorem backwardRun_inter (B₁ B₂ : BFA α) (w : List α)
    (v₁ : Fin B₁.stateCount → Bool) (v₂ : Fin B₂.stateCount → Bool) :
    (B₁.inter B₂).backwardRun w (Fin.addCases v₁ v₂) =
      Fin.addCases (B₁.backwardRun w v₁) (B₂.backwardRun w v₂) :=
  backwardRun_union B₁ B₂ w v₁ v₂

/-- Union of BFAs accepts the union of their languages (`main.tex:204–205`). -/
theorem language_union (B₁ B₂ : BFA α) :
    language (B₁.union B₂).toNFA = language B₁.toNFA + language B₂.toNFA := by
  ext w
  rw [Language.mem_add, mem_language_toNFA_iff, mem_language_toNFA_iff, mem_language_toNFA_iff]
  change ((B₁.init.rename (Fin.castAdd B₂.stateCount)).or
      (B₂.init.rename (Fin.natAdd B₁.stateCount))).eval interpretation
        ((B₁.union B₂).backwardRun w (Fin.addCases B₁.final B₂.final)) = true ↔ _
  rw [backwardRun_union, Formula.eval_or, Formula.eval_rename, Formula.eval_rename,
    addCases_comp_castAdd, addCases_comp_natAdd, Bool.or_eq_true]

/-- Intersection of BFAs accepts the intersection of their languages (`main.tex:206–207`). -/
theorem language_inter (B₁ B₂ : BFA α) :
    language (B₁.inter B₂).toNFA = language B₁.toNFA ⊓ language B₂.toNFA := by
  ext w
  change w ∈ language (B₁.inter B₂).toNFA ↔ w ∈ language B₁.toNFA ∧ w ∈ language B₂.toNFA
  rw [mem_language_toNFA_iff, mem_language_toNFA_iff, mem_language_toNFA_iff]
  change ((B₁.init.rename (Fin.castAdd B₂.stateCount)).and
      (B₂.init.rename (Fin.natAdd B₁.stateCount))).eval interpretation
        ((B₁.inter B₂).backwardRun w (Fin.addCases B₁.final B₂.final)) = true ↔ _
  rw [backwardRun_inter, Formula.eval_and, Formula.eval_rename, Formula.eval_rename,
    addCases_comp_castAdd, addCases_comp_natAdd, Bool.and_eq_true]

/-- Complement of a BFA accepts the complement of its language (`main.tex:208`). -/
theorem language_compl (B : BFA α) :
    language B.compl.toNFA = (language B.toNFA)ᶜ := by
  ext w
  change w ∈ language B.compl.toNFA ↔ w ∉ language B.toNFA
  rw [mem_language_toNFA_iff, mem_language_toNFA_iff]
  change (B.init.not).eval interpretation (B.backwardRun w B.final) = true ↔ _
  rw [Formula.eval_not, Bool.not_eq_true', Bool.eq_false_iff]

end BFA

/-! ### Converting an NFA to a BFA (`NFA-to-BFA`) -/

/-- Convert a computable finite NFA `A` into a BFA (`main.tex:180–184`). -/
@[expose] def nfaToBfa {α : Type*} (A : FinNFA α) : BFA α where
  stateCount := A.stateCount
  init := orChain
    (((List.finRange A.stateCount).filter fun q => A.start q).map Formula.input)
  final := A.accept
  trans q a := orChain
    (((List.finRange A.stateCount).filter fun q' => A.step q a q').map Formula.input)

/-- State count of `nfaToBfa A` equals `A.stateCount`. -/
@[simp] theorem nfaToBfa_stateCount {α : Type*} (A : FinNFA α) :
    (nfaToBfa A).stateCount = A.stateCount := rfl

/-- Initial formula of `nfaToBfa A`. -/
theorem nfaToBfa_init {α : Type*} (A : FinNFA α) :
    (nfaToBfa A).init =
      orChain (((List.finRange A.stateCount).filter fun q => A.start q).map Formula.input) := rfl

/-- Final valuation of `nfaToBfa A`. -/
@[simp] theorem nfaToBfa_final {α : Type*} (A : FinNFA α) (q : Fin A.stateCount) :
    (nfaToBfa A).final q = A.accept q := rfl

/-- Transition formula of `nfaToBfa A`. -/
theorem nfaToBfa_trans {α : Type*} (A : FinNFA α) (q : Fin A.stateCount) (a : α) :
    (nfaToBfa A).trans q a =
      orChain (((List.finRange A.stateCount).filter fun q' => A.step q a q').map Formula.input) :=
  rfl

/-- Backward evaluation of `nfaToBfa A` marks exactly the states that can reach an accepting state
along `w`. -/
theorem backwardRun_nfaToBfa_iff {α : Type*} (A : FinNFA α) (w : List α) (q : Fin A.stateCount) :
    (nfaToBfa A).backwardRun w (nfaToBfa A).final q = true ↔
      ∃ q', A.accept q' = true ∧ A.toCslib.MTr q w q' := by
  induction w generalizing q with
  | nil =>
    simp only [BFA.backwardRun_nil, nfaToBfa, LTS.MTr.nil_iff]
    exact ⟨fun h => ⟨q, h, rfl⟩, fun ⟨_, h, heq⟩ => heq ▸ h⟩
  | cons a t ih =>
    simp only [BFA.backwardRun_cons, BFA.backwardStep, nfaToBfa, eval_orChain,
      List.any_map, List.any_eq_true, List.mem_filter, List.mem_finRange, true_and,
      Function.comp_apply, Formula.eval_input, LTS.MTr.cons_iff]
    constructor
    · rintro ⟨q₁, hstep, hrun⟩
      obtain ⟨q', hacc, hmtr⟩ := (ih q₁).mp hrun
      exact ⟨q', hacc, q₁, hstep, hmtr⟩
    · rintro ⟨q', hacc, q₁, hstep, hmtr⟩
      exact ⟨q₁, hstep, (ih q₁).mpr ⟨q', hacc, hmtr⟩⟩

/-- `nfaToBfa` preserves the accepted language (`main.tex:180–184`). -/
theorem language_nfaToBfa {α : Type*} (A : FinNFA α) :
    language (nfaToBfa A).toNFA = A.language := by
  ext w
  rw [BFA.mem_language_toNFA_iff, FinNFA.mem_language_iff]
  simp only [nfaToBfa, eval_orChain, List.any_map, List.any_eq_true, List.mem_filter,
    List.mem_finRange, true_and, Function.comp_apply, Formula.eval_input]
  constructor
  · rintro ⟨q₀, hstart, hrun⟩
    obtain ⟨q', hacc, hmtr⟩ := (backwardRun_nfaToBfa_iff A w q₀).mp hrun
    exact ⟨q₀, hstart, q', hacc, hmtr⟩
  · rintro ⟨q₀, hstart, q', hacc, hmtr⟩
    exact ⟨q₀, hstart, (backwardRun_nfaToBfa_iff A w q₀).mpr ⟨q', hacc, hmtr⟩⟩

/-! ### Bit-Level Hardware Transition Systems (`BFA-to-TS`) -/

/-- Minimal bit-width binary encoding of `i : Fin d` into `Nat.clog 2 d` bits (`main.tex:152`). -/
@[expose] def finToBits (d : ℕ) (i : Fin d) : Fin (Nat.clog 2 d) → Bool :=
  fun j => Nat.testBit i.val j.val

/-- Bit `j` of `finToBits d i` is `Nat.testBit i.val j.val`. -/
theorem finToBits_apply (d : ℕ) (i : Fin d) (j : Fin (Nat.clog 2 d)) :
    finToBits d i j = Nat.testBit i.val j.val := rfl

/-- The minimal binary encoding `finToBits d` is injective. -/
theorem finToBits_injective (d : ℕ) : Function.Injective (finToBits d) := by
  intro a b hab
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro n
  by_cases hn : n < Nat.clog 2 d
  · exact congrFun hab ⟨n, hn⟩
  · have hpow : d ≤ 2 ^ n :=
      (Nat.le_pow_clog (by decide : 1 < 2) d).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hn))
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le a.isLt hpow),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le b.isLt hpow)]

/-- Pack current-state bits, symbol bits, and next-state bits into a single bit vector of width
`m + k + m`. -/
def packStateSymNext {m k : ℕ} (y : Fin m → Bool) (s : Fin k → Bool) (z : Fin m → Bool) :
    Fin (m + k + m) → Bool :=
  Fin.append (Fin.append y s) z

/-- Index of current-state bit `i : Fin m` inside `Fin (m + k + m)`. -/
@[expose] def currStateIdx (m k : ℕ) (i : Fin m) : Fin (m + k + m) :=
  Fin.castAdd m (Fin.castAdd k i)

/-- Index of symbol bit `j : Fin k` inside `Fin (m + k + m)`. -/
@[expose] def symBitIdx (m k : ℕ) (j : Fin k) : Fin (m + k + m) :=
  Fin.castAdd m (Fin.natAdd m j)

/-- Underlying natural index of `symBitIdx m k j`. -/
@[simp] theorem symBitIdx_val (m k : ℕ) (j : Fin k) : (symBitIdx m k j).val = m + j.val := rfl

/-- Index of next-state bit `i : Fin m` inside `Fin (m + k + m)`. -/
@[expose] def nextStateIdx (m k : ℕ) (i : Fin m) : Fin (m + k + m) :=
  Fin.natAdd (m + k) i

/-- Underlying natural index of `nextStateIdx m k i`. -/
@[simp] theorem nextStateIdx_val (m k : ℕ) (i : Fin m) :
    (nextStateIdx m k i).val = m + k + i.val := rfl

/-- Reading `packStateSymNext y s z` at `currStateIdx m k i` recovers `y i`. -/
@[simp] theorem packStateSymNext_currStateIdx {m k : ℕ} (y : Fin m → Bool) (s : Fin k → Bool)
    (z : Fin m → Bool) (i : Fin m) :
    packStateSymNext y s z (currStateIdx m k i) = y i := by
  simp [packStateSymNext, currStateIdx, Fin.append_left]

/-- Reading `packStateSymNext y s z` at `symBitIdx m k j` recovers `s j`. -/
@[simp] theorem packStateSymNext_symBitIdx {m k : ℕ} (y : Fin m → Bool) (s : Fin k → Bool)
    (z : Fin m → Bool) (j : Fin k) :
    packStateSymNext y s z (symBitIdx m k j) = s j := by
  simp [packStateSymNext, symBitIdx, Fin.append_left, Fin.append_right]

/-- Reading `packStateSymNext y s z` at `nextStateIdx m k i` recovers `z i`. -/
@[simp] theorem packStateSymNext_nextStateIdx {m k : ℕ} (y : Fin m → Bool) (s : Fin k → Bool)
    (z : Fin m → Bool) (i : Fin m) :
    packStateSymNext y s z (nextStateIdx m k i) = z i := by
  simp [packStateSymNext, nextStateIdx, Fin.append_right]

/-- Symbolic Boolean formula testing `x = enc a` on the symbol-bit slice of `Fin (m + k + m)`. -/
@[expose] def symEqFormula {α : Type*} (m k : ℕ) (enc : α → Fin k → Bool) (a : α) :
    Formula signature (m + k + m) :=
  andChain ((List.finRange k).map fun j =>
    if enc a j then Formula.input (symBitIdx m k j) else (Formula.input (symBitIdx m k j)).not)

/-- Expansion of `symEqFormula` as an `andChain` over bit literals. -/
theorem symEqFormula_eq_andChain {α : Type*} (m k : ℕ) (enc : α → Fin k → Bool) (a : α) :
    symEqFormula m k enc a =
      andChain ((List.finRange k).map fun j =>
        if enc a j then Formula.input (symBitIdx m k j)
        else (Formula.input (symBitIdx m k j)).not) := rfl

/-- Evaluating `symEqFormula` on `packStateSymNext y s z` tests `s = enc a`. -/
theorem eval_symEqFormula {α : Type*} (m k : ℕ) (enc : α → Fin k → Bool) (a : α)
    (y z : Fin m → Bool) (s : Fin k → Bool) :
    (symEqFormula m k enc a).eval interpretation (packStateSymNext y s z) = true ↔
      s = enc a := by
  simp only [symEqFormula, eval_andChain, List.all_map, List.all_eq_true,
    List.mem_finRange, true_implies, Function.comp_apply]
  constructor
  · intro h
    funext j
    have hj := h j
    cases hbit : enc a j with
    | false =>
      simp only [hbit, Bool.false_eq_true, ↓reduceIte, Formula.eval_not, Formula.eval_input,
        packStateSymNext_symBitIdx, Bool.not_eq_true'] at hj
      exact hj
    | true =>
      simp only [hbit, ↓reduceIte, Formula.eval_input, packStateSymNext_symBitIdx] at hj
      exact hj
  · rintro rfl j
    cases hbit : enc a j <;> simp [hbit]

/-- Size bound on `symEqFormula`: linear in the symbol bit-width `k`. -/
theorem size_symEqFormula_le {α : Type*} (m k : ℕ) (enc : α → Fin k → Bool) (a : α) :
    (symEqFormula m k enc a).size ≤ 2 * k + 1 := by
  let l := (List.finRange k).map fun j =>
    if enc a j then Formula.input (symBitIdx m k j) else (Formula.input (symBitIdx m k j)).not
  change (andChain l).size ≤ 2 * k + 1
  have h1 := size_andChain_le l
  have hlen : l.length = k := by simp [l]
  have hsum : (l.map Formula.size).sum ≤ k := by
    have hsumle := List.sum_le_length_nsmul (l.map Formula.size) 1 (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨F, hF, rfl⟩ := hx
      rw [List.mem_map] at hF
      obtain ⟨j, _, rfl⟩ := hF
      cases enc a j <;> simp)
    simp only [List.length_map, hlen, smul_eq_mul, mul_one] at hsumle
    exact hsumle
  omega

/-- A symbolic hardware transition system with safety property `(Q_B, Σ_B, I_B, P, Δ_B)`
(`main.tex:152–157, 242–258`). -/
structure BoolTS (α : Type*) where
  /-- Number of state bits `m`. -/
  stateBits : ℕ
  /-- Number of symbol bits `k`. -/
  symBits : ℕ
  /-- Bit-level symbol encoding `Σ → {0, 1}^k`. -/
  symEnc : α → Fin symBits → Bool
  /-- Initial-state Boolean formula `I_B` over `Fin stateBits`. -/
  init : Formula signature stateBits
  /-- Safety-property Boolean formula `P` over `Fin stateBits`. -/
  prop : Formula signature stateBits
  /-- Transition-relation Boolean formula `Δ_B` over `(Q_B, Σ_B, Q_B')`. -/
  trans : Formula signature (stateBits + symBits + stateBits)

namespace BoolTS

variable {α : Type*}

/-- Total syntactic size of a symbolic hardware transition system: state/symbol bit counts plus
operation-node counts of `init`, `prop`, and `trans`. -/
@[expose] def size (T : BoolTS α) : ℕ :=
  T.stateBits + T.symBits + T.init.size + T.prop.size + T.trans.size

/-- Additive decomposition of `BoolTS.size`. -/
theorem size_eq_sum (T : BoolTS α) :
    T.size = T.stateBits + T.symBits + T.init.size + T.prop.size + T.trans.size := rfl

/-- Semantics of a symbolic hardware transition system as a canonical `Cslib.Automata.NA`. -/
@[expose] def toNA (T : BoolTS α) : NA (Fin T.stateBits → Bool) α where
  Tr y a z := T.trans.eval interpretation (packStateSymNext y (T.symEnc a) z) = true
  start := { y | T.init.eval interpretation y = true }

/-- The safety invariant set of states `{ y | P(y) = 1 }`. -/
@[expose] def propSet (T : BoolTS α) : Set (Fin T.stateBits → Bool) :=
  { y | T.prop.eval interpretation y = true }

/-- Transition relation of `T.toNA`. -/
@[simp] theorem toNA_tr (T : BoolTS α) (y : Fin T.stateBits → Bool) (a : α)
    (z : Fin T.stateBits → Bool) :
    T.toNA.Tr y a z ↔
      T.trans.eval interpretation (packStateSymNext y (T.symEnc a) z) = true := by rfl

/-- Start-state membership of `T.toNA`. -/
@[simp] theorem mem_toNA_start (T : BoolTS α) (y : Fin T.stateBits → Bool) :
    y ∈ T.toNA.start ↔ T.init.eval interpretation y = true := by rfl

/-- Membership in `T.propSet`. -/
@[simp] theorem mem_propSet (T : BoolTS α) (y : Fin T.stateBits → Bool) :
    y ∈ T.propSet ↔ T.prop.eval interpretation y = true := by rfl

end BoolTS

/-- Translate a Boolean finite automaton `B` into a symbolic hardware transition system and safety
property (`BFA-to-TS`, `main.tex:242–258`). -/
@[expose] def bfaToTs {α : Type*} (syms : List α) (k : ℕ) (enc : α → Fin k → Bool) (B : BFA α) :
    BoolTS α where
  stateBits := B.stateCount
  symBits := k
  symEnc := enc
  init := B.init
  prop := orChain ((List.finRange B.stateCount).map fun q =>
    if B.final q then (Formula.input q).not else Formula.input q)
  trans := andChain ((List.finRange B.stateCount).map fun q =>
    formulaIff (Formula.input (currStateIdx B.stateCount k q))
      (orChain (syms.map fun a =>
        (symEqFormula B.stateCount k enc a).and
          ((B.trans q a).rename (nextStateIdx B.stateCount k)))))

/-- State-bit width of `bfaToTs`. -/
@[simp] theorem bfaToTs_stateBits {α : Type*} (syms : List α) (k : ℕ) (enc : α → Fin k → Bool)
    (B : BFA α) : (bfaToTs syms k enc B).stateBits = B.stateCount := rfl

/-- Initial formula of `bfaToTs`. -/
@[simp] theorem bfaToTs_init {α : Type*} (syms : List α) (k : ℕ) (enc : α → Fin k → Bool)
    (B : BFA α) : (bfaToTs syms k enc B).init = B.init := rfl

/-- Safety-property formula of `bfaToTs`. -/
theorem bfaToTs_prop {α : Type*} (syms : List α) (k : ℕ) (enc : α → Fin k → Bool)
    (B : BFA α) :
    (bfaToTs syms k enc B).prop =
      orChain ((List.finRange B.stateCount).map fun q =>
        if B.final q then (Formula.input q).not else Formula.input q) := rfl

/-- Transition-relation formula of `bfaToTs`. -/
theorem bfaToTs_trans {α : Type*} (syms : List α) (k : ℕ) (enc : α → Fin k → Bool)
    (B : BFA α) :
    (bfaToTs syms k enc B).trans =
      andChain ((List.finRange B.stateCount).map fun q =>
        formulaIff (Formula.input (currStateIdx B.stateCount k q))
          (orChain (syms.map fun a =>
            (symEqFormula B.stateCount k enc a).and
              ((B.trans q a).rename (nextStateIdx B.stateCount k))))) := rfl

/-- The safety property of `bfaToTs` holds on `y` iff `y ≠ B.final` (`main.tex:249–252`). -/
theorem mem_propSet_bfaToTs_iff {α : Type*} (syms : List α) (k : ℕ)
    (enc : α → Fin k → Bool) (B : BFA α) (y : Fin B.stateCount → Bool) :
    y ∈ (bfaToTs syms k enc B).propSet ↔ y ≠ B.final := by
  simp only [BoolTS.propSet, bfaToTs, eval_orChain, List.any_map,
    List.any_eq_true, List.mem_finRange, true_and, Function.comp_apply]
  constructor
  · rintro ⟨q, hq⟩ heq
    subst heq
    cases hb : B.final q <;> simp [hb] at hq
  · intro hne
    have hex : ∃ q, y q ≠ B.final q := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨q, hq⟩ := hex
    refine ⟨q, ?_⟩
    cases hb : B.final q <;> cases hy : y q <;> simp_all

/-- When `syms` covers `α` and `enc` is injective, the transition system of `bfaToTs` has the
exact same transition relation and initial set as `B.toNFA`. -/
theorem bfaToTs_toNA_eq {α : Type*} {syms : List α} {k : ℕ} {enc : α → Fin k → Bool}
    (hsyms : ∀ a : α, a ∈ syms) (henc : Function.Injective enc) (B : BFA α) :
    (bfaToTs syms k enc B).toNA = B.toNFA.toNA := by
  cases B with
  | mk m init final trans =>
    change NA.mk _ _ = NA.mk _ _
    congr 1
    ext (y : Fin m → Bool) a (z : Fin m → Bool)
    simp only [bfaToTs, eval_andChain, List.all_map,
      List.all_eq_true, List.mem_finRange, true_implies, Function.comp_apply, eval_formulaIff,
      Formula.eval_input, packStateSymNext_currStateIdx, beq_iff_eq]
    refine forall_congr' fun q => ?_
    have hrhs : (orChain (syms.map fun σ =>
        (symEqFormula m k enc σ).and ((trans q σ).rename (nextStateIdx m k)))).eval
          interpretation (packStateSymNext y (enc a) z) =
        (trans q a).eval interpretation z := by
      apply Bool.eq_iff_iff.mpr
      simp only [eval_orChain, List.any_map, List.any_eq_true, Function.comp_apply,
        Formula.eval_and, Bool.and_eq_true, Formula.eval_rename]
      have hcomp : packStateSymNext y (enc a) z ∘ nextStateIdx m k = z := by
        funext i; exact packStateSymNext_nextStateIdx y (enc a) z i
      rw [hcomp]
      constructor
      · rintro ⟨σ, _, hσ, heval⟩
        have hσa : a = σ := henc ((eval_symEqFormula m k enc σ y z (enc a)).mp hσ)
        rwa [hσa]
      · intro heval
        exact ⟨a, hsyms a, (eval_symEqFormula m k enc a y z (enc a)).mpr rfl, heval⟩
    rw [hrhs]

/-- A symbol sequence `w` is a counterexample to the safety property of `bfaToTs B` iff `w` is
accepted by `B`. -/
theorem isCounterexample_bfaToTs_iff {α : Type*} {syms : List α} {k : ℕ}
    {enc : α → Fin k → Bool} (hsyms : ∀ a : α, a ∈ syms) (henc : Function.Injective enc)
    (B : BFA α) (w : List α) :
    IsCounterexample (bfaToTs syms k enc B).toNA (bfaToTs syms k enc B).propSet w ↔
      w ∈ language B.toNFA := by
  have hna : (bfaToTs syms k enc B).toNA = B.toNFA.toNA := bfaToTs_toNA_eq hsyms henc B
  have hprop : (bfaToTs syms k enc B).propSet = B.toNFA.acceptᶜ := by
    ext (y : Fin B.stateCount → Bool)
    exact mem_propSet_bfaToTs_iff syms k enc B y
  change IsCounterexample (State := Fin B.stateCount → Bool)
    (bfaToTs syms k enc B).toNA (bfaToTs syms k enc B).propSet w ↔ _
  rw [hna, hprop, ← mem_language_iff_isCounterexample]

end Papers.arxiv_1708_09073
