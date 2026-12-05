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
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Multi-Variable `SMT_RL` Decision Procedure (`MV-Rewrite`)

This module formalizes Section 4.1 (*Multiple variables*) of Cox and Leasure, *Model Checking
Regular Language Constraints* (`arXiv:1708.09073`, `main.tex:288–335`):

* Start- and end-symbol extension `ExtSym α` (`σ_s`, `σ`, `σ_e`) and `extendFinNFA`
  (Figure `fig:nfa-extend`, `main.tex:294–312`).
* Coordinate lifting `liftFinNFA` to product alphabets `∀ v : Var, ExtSym (α v)` (`main.tex:290`).
* Validity constraints `validConstraints` (`⋀_{x ∈ X} x ∈ Σ^*`, `main.tex:324–328`) and the
  `MV-Rewrite` transformation (`main.tex:330`).
* **Theorem 3 (Multi-variable decision procedure)** (`main.tex:332–334`): equisatisfiability
  between `BFA-to-TS ∘ SMT-to-BFA ∘ MV-Rewrite(φ)` and the original multi-variable `SMT_RL`
  problem `φ`.
* Formal verification of the necessity of the validity constraints (`main.tex:324`: `σ_e · σ_s`
  falsifies `x ∈ Σ^*` without them).

## Main definitions

* `Papers.arxiv_1708_09073.ExtSym`: extended alphabet `{σ_s} ⊎ α ⊎ {σ_e}`.
* `Papers.arxiv_1708_09073.ValidPadded`, `Papers.arxiv_1708_09073.stripExt`: valid padded
  words `σ_s^+ · α^* · σ_e^+` and unpadding.
* `Papers.arxiv_1708_09073.extendFinNFA`: Figure `fig:nfa-extend` start/end NFA extension.
* `Papers.arxiv_1708_09073.liftFinNFA`: coordinate-wise projection lift of an NFA.
* `Papers.arxiv_1708_09073.mvRewrite`, `Papers.arxiv_1708_09073.mvSmtToTs`: full
  `MV-Rewrite` and `BFA-to-TS ∘ SMT-to-BFA ∘ MV-Rewrite` pipeline.

## Main results

* `Papers.arxiv_1708_09073.mem_language_extendFinNFA_iff`:
  `L(extendFinNFA A) = {σ_s}^+ · L(A) · {σ_e}^+`.
* `Papers.arxiv_1708_09073.decision_procedure_multi_var` (Theorem 3, `main.tex:332–334`):
  `(∃ x̄, IsCounterexample TS.toNA TS.propSet x̄) ↔ (∃ ρ, φ.Satisfies ρ)`.
* `Papers.arxiv_1708_09073.unconstrained_neg_univ_sat_counterexample`: `σ_e · σ_s` satisfies
  `¬(x ∈ extend(Σ^*))` (`main.tex:324`).
-/

public section

namespace Papers.arxiv_1708_09073

open Cslib Cslib.Automata Cslib.Automata.Acceptor

/-! ### Start/End Extended Alphabet and Valid Padded Words -/

/-- Extended alphabet adjoining dedicated start symbol `σ_s` and end symbol `σ_e`
(`main.tex:292`). -/
inductive ExtSym (α : Type*) : Type _
  /-- Start padding symbol `σ_s`. -/
  | startSym
  /-- Original alphabet symbol `σ ∈ α`. -/
  | sym (a : α)
  /-- End padding symbol `σ_e`. -/
  | endSym
deriving DecidableEq

/-- Strip start and end padding symbols from an extended word (`main.tex:319`). -/
def stripExt {α : Type*} (u : List (ExtSym α)) : List α :=
  u.filterMap fun
    | .sym a => some a
    | _ => none

/-- A word over `ExtSym α` is validly padded if it has the form `σ_s^a · w · σ_e^b` with
`a ≥ 1`, `b ≥ 1`, and `w : List α` (`main.tex:292–328`). -/
def ValidPadded {α : Type*} (u : List (ExtSym α)) : Prop :=
  ∃ (a b : ℕ) (w : List α), 1 ≤ a ∧ 1 ≤ b ∧
    u = List.replicate a .startSym ++ w.map .sym ++ List.replicate b .endSym

private theorem stripExt_append {α : Type*} (u v : List (ExtSym α)) :
    stripExt (u ++ v) = stripExt u ++ stripExt v :=
  List.filterMap_append

private theorem stripExt_replicate_start {α : Type*} (a : ℕ) :
    stripExt (List.replicate a (ExtSym.startSym : ExtSym α)) = [] := by
  induction a with
  | zero => rfl
  | succ n ih => simp [stripExt, List.replicate_succ]

private theorem stripExt_replicate_end {α : Type*} (b : ℕ) :
    stripExt (List.replicate b (ExtSym.endSym : ExtSym α)) = [] := by
  induction b with
  | zero => rfl
  | succ n ih => simp [stripExt, List.replicate_succ]

private theorem stripExt_map_sym {α : Type*} (w : List α) :
    stripExt (w.map ExtSym.sym) = w := by
  induction w with
  | nil => rfl
  | cons x t ih => simp [stripExt]

/-- Stripping padding from `σ_s^a · w · σ_e^b` uniquely recovers `w`. -/
theorem stripExt_padded {α : Type*} (a b : ℕ) (w : List α) :
    stripExt (List.replicate a .startSym ++ w.map .sym ++ List.replicate b .endSym) = w := by
  rw [stripExt_append, stripExt_append, stripExt_replicate_start, stripExt_map_sym,
    stripExt_replicate_end, List.nil_append, List.append_nil]

/-! ### Start-and-End NFA Extension (`fig:nfa-extend`, `main.tex:294–312`) -/

/-- Universal 1-state NFA accepting every word in `List α` (`Σ^*`). -/
@[expose] def univFinNFA (α : Type*) : FinNFA α where
  stateCount := 1
  start _ := true
  accept _ := true
  step _ _ _ := true

/-- `univFinNFA α` accepts every word in `List α`. -/
theorem mem_language_univFinNFA {α : Type*} (w : List α) :
    w ∈ (univFinNFA α).language := by
  rw [FinNFA.mem_language_iff]
  refine ⟨⟨0, Nat.zero_lt_one⟩, rfl, ⟨0, Nat.zero_lt_one⟩, rfl, ?_⟩
  induction w with
  | nil => exact .refl
  | cons a t ih => exact .stepL rfl ih

/-- Computable equivalence `Bool ⊕ Fin n ≃ Fin (2 + n)` for `extendFinNFA`:
`inl false` is the pre-start state `q_pre`, `inl true` is the post-accept state `q_post`, and
`inr q` is an original state of the NFA. -/
@[expose] def extendEquiv (n : ℕ) : Bool ⊕ Fin n ≃ Fin (2 + n) where
  toFun
    | .inl false => ⟨0, by omega⟩
    | .inl true => ⟨1, by omega⟩
    | .inr q => ⟨2 + q.val, by omega⟩
  invFun i :=
    if h0 : i.val = 0 then .inl false
    else if h1 : i.val = 1 then .inl true
    else .inr ⟨i.val - 2, by omega⟩
  left_inv x := by
    rcases x with (_ | _) | q
    · simp
    · simp
    · have h1 : 2 + q.val ≠ 1 := by omega
      simp [h1]
  right_inv i := by
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]; apply Fin.ext; exact h0.symm
    · by_cases h1 : i.val = 1
      · simp only [h1, ↓reduceDIte]; apply Fin.ext; exact h1.symm
      · simp only [h0, h1, ↓reduceDIte]; apply Fin.ext; dsimp only; omega

/-- Extend an NFA `A` with start symbol `σ_s` and end symbol `σ_e` as in Figure `fig:nfa-extend`
(`main.tex:294–312`). -/
@[expose] def extendFinNFA {α : Type*} (A : FinNFA α) : FinNFA (ExtSym α) where
  stateCount := 2 + A.stateCount
  start q := match (extendEquiv A.stateCount).symm q with
    | .inl false => true
    | _ => false
  accept q := match (extendEquiv A.stateCount).symm q with
    | .inl true => true
    | _ => false
  step q s q' :=
    match (extendEquiv A.stateCount).symm q, s, (extendEquiv A.stateCount).symm q' with
    | .inl false, .startSym, .inl false => true
    | .inl false, .startSym, .inr i => A.start i
    | .inr i, .sym a, .inr j => A.step i a j
    | .inr i, .endSym, .inl true => A.accept i
    | .inl true, .endSym, .inl true => true
    | _, _, _ => false

private theorem extendFinNFA_mTr_post {α : Type*} (A : FinNFA α) {u : List (ExtSym α)}
    {t : Fin (2 + A.stateCount)}
    (h : (extendFinNFA A).toCslib.MTr (extendEquiv A.stateCount (.inl true)) u t) :
    t = extendEquiv A.stateCount (.inl true) ∧ u = List.replicate u.length .endSym := by
  induction u with
  | nil =>
    exact ⟨(LTS.MTr.nil_eq _ h).symm, rfl⟩
  | cons c cs ih =>
    obtain ⟨y, htr, hrest⟩ := LTS.MTr.cons_iff.mp h
    have hstep : (extendFinNFA A).step (extendEquiv A.stateCount (.inl true)) c y = true := htr
    simp only [extendFinNFA, Equiv.symm_apply_apply] at hstep
    cases hy : (extendEquiv A.stateCount).symm y with
    | inl b =>
      cases b
      · cases c <;> simp_all
      · cases c with
        | startSym => simp_all
        | sym _ => simp_all
        | endSym =>
          have hy' : y = extendEquiv A.stateCount (.inl true) :=
            (extendEquiv A.stateCount).symm.injective (by simpa using hy)
          subst hy'
          obtain ⟨ht, hcs⟩ := ih hrest
          exact ⟨ht, by rw [List.length_cons, List.replicate_succ, ← hcs]⟩
    | inr _ => cases c <;> simp_all

private theorem extendFinNFA_mTr_inner {α : Type*} (A : FinNFA α) {i : Fin A.stateCount}
    {u : List (ExtSym α)}
    (h : (extendFinNFA A).toCslib.MTr (extendEquiv A.stateCount (.inr i)) u
      (extendEquiv A.stateCount (.inl true))) :
    ∃ (b : ℕ) (w : List α) (j : Fin A.stateCount),
      1 ≤ b ∧ A.accept j = true ∧ A.toCslib.MTr i w j ∧
      u = w.map .sym ++ List.replicate b .endSym := by
  induction u generalizing i with
  | nil =>
    have heq := LTS.MTr.nil_eq _ h
    have hinj := (extendEquiv A.stateCount).injective heq
    cases hinj
  | cons c t ih =>
    obtain ⟨y, htr, hrest⟩ := LTS.MTr.cons_iff.mp h
    have hstep : (extendFinNFA A).step (extendEquiv A.stateCount (.inr i)) c y = true := htr
    simp only [extendFinNFA, Equiv.symm_apply_apply] at hstep
    cases hy : (extendEquiv A.stateCount).symm y with
    | inl b =>
      cases b
      · cases c <;> simp_all
      · cases c with
        | startSym => simp_all
        | sym _ => simp_all
        | endSym =>
          simp only [hy] at hstep
          have hy' : y = extendEquiv A.stateCount (.inl true) :=
            (extendEquiv A.stateCount).symm.injective (by simpa using hy)
          subst hy'
          obtain ⟨_, ht⟩ := extendFinNFA_mTr_post A hrest
          refine ⟨t.length + 1, [], i, by omega, hstep, .refl, ?_⟩
          rw [List.map_nil, List.nil_append, List.replicate_succ, ← ht]
    | inr i' =>
      cases c with
      | startSym => simp_all
      | endSym => simp_all
      | sym a =>
        simp only [hy] at hstep
        have hy' : y = extendEquiv A.stateCount (.inr i') :=
          (extendEquiv A.stateCount).symm.injective (by simpa using hy)
        subst hy'
        obtain ⟨b, w, j, hb, hacc, hmtr, hu⟩ := ih hrest
        refine ⟨b, a :: w, j, hb, hacc, .stepL hstep hmtr, ?_⟩
        simp [hu]

private theorem extendFinNFA_mTr_pre {α : Type*} (A : FinNFA α) {u : List (ExtSym α)}
    (h : (extendFinNFA A).toCslib.MTr (extendEquiv A.stateCount (.inl false)) u
      (extendEquiv A.stateCount (.inl true))) :
    ∃ (a b : ℕ) (w : List α), 1 ≤ a ∧ 1 ≤ b ∧ w ∈ A.language ∧
      u = List.replicate a .startSym ++ w.map .sym ++ List.replicate b .endSym := by
  induction u with
  | nil =>
    have heq := LTS.MTr.nil_eq _ h
    have hinj := (extendEquiv A.stateCount).injective heq
    cases hinj
  | cons c t ih =>
    obtain ⟨y, htr, hrest⟩ := LTS.MTr.cons_iff.mp h
    have hstep : (extendFinNFA A).step (extendEquiv A.stateCount (.inl false)) c y = true := htr
    simp only [extendFinNFA, Equiv.symm_apply_apply] at hstep
    cases hy : (extendEquiv A.stateCount).symm y with
    | inl b =>
      cases b
      · cases c with
        | startSym =>
          have hy' : y = extendEquiv A.stateCount (.inl false) :=
            (extendEquiv A.stateCount).symm.injective (by simpa using hy)
          subst hy'
          obtain ⟨a, b, w, ha, hb, hw, ht⟩ := ih hrest
          refine ⟨a + 1, b, w, by omega, hb, hw, ?_⟩
          simp [List.replicate_succ, ht]
        | sym _ => simp_all
        | endSym => simp_all
      · cases c <;> simp_all
    | inr i =>
      cases c with
      | startSym =>
        simp only [hy] at hstep
        have hy' : y = extendEquiv A.stateCount (.inr i) :=
          (extendEquiv A.stateCount).symm.injective (by simpa using hy)
        subst hy'
        obtain ⟨b, w, j, hb, hacc, hmtr, ht⟩ := extendFinNFA_mTr_inner A hrest
        refine ⟨1, b, w, le_rfl, hb, FinNFA.mem_language_iff.mpr ⟨i, hstep, j, hacc, hmtr⟩, ?_⟩
        simp [ht]
      | sym _ => simp_all
      | endSym => simp_all

private theorem extendFinNFA_mTr_loop_start {α : Type*} (A : FinNFA α) (n : ℕ) :
    (extendFinNFA A).toCslib.MTr (extendEquiv A.stateCount (.inl false))
      (List.replicate n .startSym) (extendEquiv A.stateCount (.inl false)) := by
  induction n with
  | zero => exact .refl
  | succ k ih =>
    rw [List.replicate_succ]
    refine .stepL ?_ ih
    change (extendFinNFA A).step (extendEquiv A.stateCount (.inl false)) .startSym
      (extendEquiv A.stateCount (.inl false)) = true
    simp [extendFinNFA]

private theorem extendFinNFA_mTr_loop_end {α : Type*} (A : FinNFA α) (n : ℕ) :
    (extendFinNFA A).toCslib.MTr (extendEquiv A.stateCount (.inl true))
      (List.replicate n .endSym) (extendEquiv A.stateCount (.inl true)) := by
  induction n with
  | zero => exact .refl
  | succ k ih =>
    rw [List.replicate_succ]
    refine .stepL ?_ ih
    change (extendFinNFA A).step (extendEquiv A.stateCount (.inl true)) .endSym
      (extendEquiv A.stateCount (.inl true)) = true
    simp [extendFinNFA]

private theorem extendFinNFA_mTr_lift_inner {α : Type*} (A : FinNFA α) {i j : Fin A.stateCount}
    {w : List α} (h : A.toCslib.MTr i w j) :
    (extendFinNFA A).toCslib.MTr (extendEquiv A.stateCount (.inr i))
      (w.map .sym) (extendEquiv A.stateCount (.inr j)) := by
  induction h with
  | refl => exact .refl
  | stepL htr _ ih =>
    refine .stepL ?_ ih
    change (extendFinNFA A).step (extendEquiv A.stateCount (.inr _)) (.sym _)
      (extendEquiv A.stateCount (.inr _)) = true
    simpa [extendFinNFA] using htr

/-- Exact language characterization of `extendFinNFA`:
`L(extendFinNFA A) = {σ_s}^+ · L(A) · {σ_e}^+` (`main.tex:292–320`). -/
theorem mem_language_extendFinNFA_iff {α : Type*} (A : FinNFA α) (u : List (ExtSym α)) :
    u ∈ (extendFinNFA A).language ↔
      ∃ (a b : ℕ) (w : List α), 1 ≤ a ∧ 1 ≤ b ∧ w ∈ A.language ∧
        u = List.replicate a .startSym ++ w.map .sym ++ List.replicate b .endSym := by
  rw [FinNFA.mem_language_iff]
  constructor
  · rintro ⟨q₀, hstart, q, hacc, hmtr⟩
    have hq₀ : q₀ = extendEquiv A.stateCount (.inl false) := by
      apply (extendEquiv A.stateCount).symm.injective
      rw [Equiv.symm_apply_apply]
      cases h : (extendEquiv A.stateCount).symm q₀ with
      | inl b => cases b <;> simp_all [extendFinNFA]
      | inr _ => simp_all [extendFinNFA]
    have hq : q = extendEquiv A.stateCount (.inl true) := by
      apply (extendEquiv A.stateCount).symm.injective
      rw [Equiv.symm_apply_apply]
      cases h : (extendEquiv A.stateCount).symm q with
      | inl b => cases b <;> simp_all [extendFinNFA]
      | inr _ => simp_all [extendFinNFA]
    subst hq₀ hq
    exact extendFinNFA_mTr_pre A hmtr
  · rintro ⟨a, b, w, ha, hb, hw, rfl⟩
    obtain ⟨i, hi, j, hj, hmtr⟩ := FinNFA.mem_language_iff.mp hw
    refine ⟨extendEquiv A.stateCount (.inl false), by simp [extendFinNFA],
      extendEquiv A.stateCount (.inl true), by simp [extendFinNFA], ?_⟩
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have h1 : (extendFinNFA A).toCslib.MTr (extendEquiv A.stateCount (.inl false))
        (List.replicate a' .startSym ++ [.startSym]) (extendEquiv A.stateCount (.inr i)) := by
      refine (extendFinNFA_mTr_loop_start A a').comp _ (.single _ ?_)
      change (extendFinNFA A).step (extendEquiv A.stateCount (.inl false)) .startSym
        (extendEquiv A.stateCount (.inr i)) = true
      simpa [extendFinNFA] using hi
    have h2 := extendFinNFA_mTr_lift_inner A hmtr
    have h3 : (extendFinNFA A).toCslib.MTr (extendEquiv A.stateCount (.inr j))
        (.endSym :: List.replicate b' .endSym) (extendEquiv A.stateCount (.inl true)) := by
      refine .stepL ?_ (extendFinNFA_mTr_loop_end A b')
      change (extendFinNFA A).step (extendEquiv A.stateCount (.inr j)) .endSym
        (extendEquiv A.stateCount (.inl true)) = true
      simpa [extendFinNFA] using hj
    have hrep : List.replicate (a' + 1) (ExtSym.startSym : ExtSym α) =
        List.replicate a' .startSym ++ [.startSym] := by
      rw [List.replicate_succ']
    rw [hrep, List.replicate_succ]
    exact (h1.comp _ h2).comp _ h3

/-- On a validly padded word `u`, acceptance by `extendFinNFA A` reduces to acceptance of
`stripExt u` by `A`. -/
theorem mem_language_extendFinNFA_of_validPadded {α : Type*} (A : FinNFA α)
    {u : List (ExtSym α)} (hu : ValidPadded u) :
    u ∈ (extendFinNFA A).language ↔ stripExt u ∈ A.language := by
  obtain ⟨a, b, w, ha, hb, rfl⟩ := hu
  rw [stripExt_padded, mem_language_extendFinNFA_iff]
  constructor
  · rintro ⟨a', b', w', _, _, hw', heq⟩
    have hw : w = w' := by
      have h := congrArg stripExt heq
      simpa only [stripExt_padded] using h
    rwa [hw]
  · intro hw
    exact ⟨a, b, w, ha, hb, hw, rfl⟩

/-- `extendFinNFA (univFinNFA α)` accepts precisely the validly padded words (`main.tex:326–328`).
-/
theorem mem_language_extend_univ_iff {α : Type*} (u : List (ExtSym α)) :
    u ∈ (extendFinNFA (univFinNFA α)).language ↔ ValidPadded u := by
  rw [mem_language_extendFinNFA_iff, ValidPadded]
  exact ⟨fun ⟨a, b, w, ha, hb, _, heq⟩ => ⟨a, b, w, ha, hb, heq⟩,
    fun ⟨a, b, w, ha, hb, heq⟩ => ⟨a, b, w, ha, hb, mem_language_univFinNFA w, heq⟩⟩

/-! ### Lifting to Product Alphabets and `MV-Rewrite` (`main.tex:290, 324–334`) -/

/-- Lift a `FinNFA` on coordinate `v`'s alphabet `β v` to the product alphabet `∀ i : Var, β i`
(`main.tex:290`). -/
@[expose] def liftFinNFA {Var : Type*} {β : Var → Type*} (v : Var) (A : FinNFA (β v)) :
    FinNFA (∀ i : Var, β i) where
  stateCount := A.stateCount
  start := A.start
  accept := A.accept
  step q x q' := A.step q (x v) q'

private theorem liftFinNFA_mTr_iff {Var : Type*} {β : Var → Type*} (v : Var) (A : FinNFA (β v))
    {q q' : Fin A.stateCount} {x : List (∀ i : Var, β i)} :
    (liftFinNFA v A).toCslib.MTr q x q' ↔ A.toCslib.MTr q (x.map fun t => t v) q' := by
  induction x generalizing q with
  | nil =>
    exact (LTS.MTr.nil_iff (liftFinNFA v A).toCslib.toLTS q q').trans
      (LTS.MTr.nil_iff A.toCslib.toLTS q q').symm
  | cons a t ih =>
    rw [List.map_cons]
    refine (LTS.MTr.cons_iff (lts := (liftFinNFA v A).toCslib.toLTS)).trans ?_
    refine (exists_congr fun q₁ => and_congr Iff.rfl ih).trans ?_
    exact (LTS.MTr.cons_iff (lts := A.toCslib.toLTS)).symm

/-- A vector word `x` is accepted by `liftFinNFA v A` iff its `v`-th projection is accepted by `A`.
-/
theorem mem_language_liftFinNFA_iff {Var : Type*} {β : Var → Type*} (v : Var) (A : FinNFA (β v))
    (x : List (∀ i : Var, β i)) :
    x ∈ (liftFinNFA v A).language ↔ (x.map fun t => t v) ∈ A.language := by
  rw [FinNFA.mem_language_iff, FinNFA.mem_language_iff]
  exact exists_congr fun q₀ => and_congr Iff.rfl <|
    exists_congr fun q => and_congr Iff.rfl (liftFinNFA_mTr_iff v A)

/-- Translate a multi-variable `SMT_RL` formula by extending each regex NFA with `σ_s, σ_e` and
lifting to the product alphabet `∀ v : Var, ExtSym (α v)`. -/
def extendSmtFormula {Var : Type*} {α : Var → Type*} [∀ v, DecidableEq (α v)] :
    SmtFormula Var α → NfaFormula (∀ v : Var, ExtSym (α v))
  | .mem v r => .mem (liftFinNFA v (extendFinNFA (reToFinNFA r)))
  | .and φ ψ => .and (extendSmtFormula φ) (extendSmtFormula ψ)
  | .or φ ψ => .or (extendSmtFormula φ) (extendSmtFormula ψ)
  | .not φ => .not (extendSmtFormula φ)

/-- Conjunction of validity constraints `⋀_{v ∈ vars} x_v ∈ extend(Σ_v^*)` (`main.tex:326`). -/
def validConstraints {Var : Type*} {α : Var → Type*} :
    List Var → NfaFormula (∀ v : Var, ExtSym (α v))
  | [] => .mem (univFinNFA (∀ v : Var, ExtSym (α v)))
  | [v] => .mem (liftFinNFA v (extendFinNFA (univFinNFA (α v))))
  | v :: vs => .and (.mem (liftFinNFA v (extendFinNFA (univFinNFA (α v))))) (validConstraints vs)

/-- `validConstraints vars` holds on `x` iff every variable in `vars` projects to a validly padded
word. -/
theorem validConstraints_satisfies_iff {Var : Type*} {α : Var → Type*}
    (vars : List Var) (x : List (∀ v : Var, ExtSym (α v))) :
    (validConstraints (α := α) vars).Satisfies x ↔
      ∀ v ∈ vars, ValidPadded (x.map fun t => t v) := by
  induction vars with
  | nil =>
    simp only [validConstraints, NfaFormula.satisfies_mem, List.not_mem_nil, false_implies,
      implies_true, iff_true]
    exact mem_language_univFinNFA x
  | cons v vs ih =>
    cases vs with
    | nil =>
      simp only [validConstraints, NfaFormula.satisfies_mem, mem_language_liftFinNFA_iff,
        mem_language_extend_univ_iff, List.mem_singleton, forall_eq]
    | cons v' vs' =>
      simp only [validConstraints, NfaFormula.satisfies_and, NfaFormula.satisfies_mem,
        mem_language_liftFinNFA_iff, mem_language_extend_univ_iff, ih, List.mem_cons,
        forall_eq_or_imp]

/-- On any vector word whose coordinates are validly padded, `extendSmtFormula φ` agrees with `φ`
evaluated on the unpadded assignment `v ↦ stripExt (x.map (· v))`. -/
theorem extendSmtFormula_satisfies_iff {Var : Type*} {α : Var → Type*} [∀ v, DecidableEq (α v)]
    (φ : SmtFormula Var α) {x : List (∀ v : Var, ExtSym (α v))}
    (hvalid : ∀ v, ValidPadded (x.map fun t => t v)) :
    (extendSmtFormula φ).Satisfies x ↔ φ.Satisfies (fun v => stripExt (x.map fun t => t v)) := by
  induction φ with
  | mem v r =>
    simp only [extendSmtFormula, NfaFormula.satisfies_mem, SmtFormula.satisfies_mem,
      mem_language_liftFinNFA_iff, mem_language_extendFinNFA_of_validPadded _ (hvalid v),
      language_reToFinNFA]
  | and φ ψ ih₁ ih₂ =>
    simp only [extendSmtFormula, NfaFormula.satisfies_and, SmtFormula.satisfies_and, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ =>
    simp only [extendSmtFormula, NfaFormula.satisfies_or, SmtFormula.satisfies_or, ih₁, ih₂]
  | not φ ih =>
    simp only [extendSmtFormula, NfaFormula.satisfies_not, SmtFormula.satisfies_not, ih]

/-- The `MV-Rewrite` transformation (`main.tex:324–330`): conjoins start/end-extended atoms with
per-variable validity constraints `⋀_{v ∈ vars} v ∈ Σ_v^*`. -/
def mvRewrite {Var : Type*} {α : Var → Type*} [∀ v, DecidableEq (α v)]
    (vars : List Var) (φ : SmtFormula Var α) : NfaFormula (∀ v : Var, ExtSym (α v)) :=
  .and (extendSmtFormula φ) (validConstraints vars)

/-- Full multi-variable pipeline `BFA-to-TS ∘ SMT-to-BFA ∘ MV-Rewrite(φ)` (`main.tex:333`). -/
def mvSmtToTs {Var : Type*} {α : Var → Type*} [∀ v, DecidableEq (α v)]
    (vars : List Var) (syms : List (∀ v : Var, ExtSym (α v))) (k : ℕ)
    (enc : (∀ v : Var, ExtSym (α v)) → Fin k → Bool) (φ : SmtFormula Var α) :
    BoolTS (∀ v : Var, ExtSym (α v)) :=
  bfaToTs syms k enc (nfaFormulaToBfa (mvRewrite vars φ))

private theorem list_le_foldl_max {β : Type*} (l : List β) (f : β → ℕ) (init : ℕ) :
    ∀ x ∈ l, f x ≤ (l.map f).foldl max init := by
  have hgen : ∀ (m : List ℕ) (acc : ℕ), acc ≤ m.foldl max acc ∧ ∀ y ∈ m, y ≤ m.foldl max acc := by
    intro m
    induction m with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => nomatch h⟩
    | cons a t ih =>
      intro acc
      obtain ⟨hacc, hall⟩ := ih (max acc a)
      refine ⟨(le_max_left acc a).trans hacc, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | ht
      · exact (le_max_right acc y).trans hacc
      · exact hall y ht
  intro x hx
  exact (hgen (l.map f) init).2 (f x) (List.mem_map_of_mem hx)

/-- **Theorem (Multi-variable decision procedure)** (`main.tex:332–334`):
for any multi-variable `SMT_RL` formula `φ` over finite variables `vars` and finite per-variable
alphabets, the encoded transition system `TS, P = BFA-to-TS ∘ SMT-to-BFA ∘ MV-Rewrite(φ)` admits a
counterexample `x̄` (violating `P`) iff `φ` has a satisfying string assignment `ρ`. -/
theorem decision_procedure_multi_var {Var : Type*} {α : Var → Type*} [∀ v, DecidableEq (α v)]
    {vars : List Var} (hvars : ∀ v : Var, v ∈ vars)
    {syms : List (∀ v : Var, ExtSym (α v))} (hsyms : ∀ s, s ∈ syms)
    {k : ℕ} {enc : (∀ v : Var, ExtSym (α v)) → Fin k → Bool} (henc : Function.Injective enc)
    (φ : SmtFormula Var α) :
    (∃ x : List (∀ v : Var, ExtSym (α v)),
      IsCounterexample (mvSmtToTs vars syms k enc φ).toNA
        (mvSmtToTs vars syms k enc φ).propSet x) ↔
      ∃ ρ : ∀ v : Var, List (α v), φ.Satisfies ρ := by
  have hiff : ∀ x,
      IsCounterexample (mvSmtToTs vars syms k enc φ).toNA
        (mvSmtToTs vars syms k enc φ).propSet x ↔
      (mvRewrite vars φ).Satisfies x := fun x => by
    rw [mvSmtToTs, isCounterexample_bfaToTs_iff hsyms henc, nfaFormulaToBfa_correct]
  simp only [hiff, mvRewrite, NfaFormula.satisfies_and, validConstraints_satisfies_iff]
  constructor
  · rintro ⟨x, hsat, hval⟩
    have hvalidAll : ∀ v, ValidPadded (x.map fun t => t v) := fun v => hval v (hvars v)
    exact ⟨fun v => stripExt (x.map fun t => t v),
      (extendSmtFormula_satisfies_iff φ hvalidAll).mp hsat⟩
  · rintro ⟨ρ, hρ⟩
    let M : ℕ := (vars.map fun v => (ρ v).length).foldl max 0 + 2
    let x : List (∀ v : Var, ExtSym (α v)) :=
      List.ofFn fun idx : Fin M => fun v =>
        if idx.val = 0 then .startSym
        else if h : idx.val - 1 < (ρ v).length then .sym ((ρ v)[idx.val - 1]'h)
        else .endSym
    have hproj : ∀ v : Var,
        x.map (fun t => t v) =
          List.replicate 1 .startSym ++ (ρ v).map .sym ++
            List.replicate (M - 1 - (ρ v).length) .endSym := by
      intro v
      have hlen : (ρ v).length + 2 ≤ M := by
        have hle := list_le_foldl_max vars (fun u => (ρ u).length) 0 v (hvars v)
        dsimp only [M]
        omega
      apply List.ext_getElem
      · simp only [x, List.length_map, List.length_ofFn, List.length_append, List.length_replicate]
        omega
      · intro i hi₁ hi₂
        simp only [x, List.getElem_map, List.getElem_ofFn]
        by_cases h0 : i = 0
        · subst h0
          simp
        · by_cases hlt : i - 1 < (ρ v).length
          · simp only [h0, ↓reduceIte, hlt, ↓reduceDIte]
            have h1 : 1 ≤ i := by omega
            have hlt' : i < 1 + (ρ v).length := by omega
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp
          · simp only [h0, ↓reduceIte, hlt, ↓reduceDIte]
            rw [List.getElem_append_right (by simp; omega)]
            simp
    have hvalidAll : ∀ v, ValidPadded (x.map fun t => t v) := by
      intro v
      have hlen : (ρ v).length + 2 ≤ M := by
        have hle := list_le_foldl_max vars (fun u => (ρ u).length) 0 v (hvars v)
        dsimp only [M]
        omega
      exact ⟨1, M - 1 - (ρ v).length, ρ v, le_rfl, by omega, hproj v⟩
    refine ⟨x, ?_, fun v _ => hvalidAll v⟩
    rw [extendSmtFormula_satisfies_iff φ hvalidAll]
    have hstrip : (fun v => stripExt (x.map fun t => t v)) = ρ := by
      funext v
      rw [hproj v, stripExt_padded]
    rwa [hstrip]

/-- Formal witness of `main.tex:324`: without the validity constraint `x ∈ Σ^*`, the invalid
sequence `σ_e · σ_s` satisfies `¬(x ∈ extend(Σ^*))` even though `¬(x ∈ Σ^*)` is unsatisfiable. -/
theorem unconstrained_neg_univ_sat_counterexample (α : Type*) :
    (NfaFormula.not (.mem (extendFinNFA (univFinNFA α)))).Satisfies [.endSym, .startSym] := by
  simp only [NfaFormula.satisfies_not, NfaFormula.satisfies_mem, mem_language_extend_univ_iff,
    ValidPadded]
  rintro ⟨a, b, w, ha, _, heq⟩
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have h0 := congrArg List.head? heq
  simp [List.replicate_succ] at h0

end Papers.arxiv_1708_09073
