module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Droste, Werner Kuich, "Weighted
   omega-Restricted One Counter Automata", arXiv:1701.08703, https://arxiv.org/abs/1701.08703,
   DOI: https://doi.org/10.23638/LMCS-14(1:21)2018. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Computability.ContextFreeGrammar

import Mathlib.Tactic.Linarith

/-!
# Leftmost Derivations in Context-Free Grammars

This module provides textbook step-by-step leftmost derivations `⇒_L^*` (`LeftmostStep`,
`LeftmostChain`) over Mathlib's `ContextFreeGrammar`, together with exact decomposition
equivalences across concatenation (`LeftmostChain.appendEquiv`) and single-nonterminal heads
(`LeftmostChain.unconsEquiv`), and the standard equivalence with `ContextFreeGrammar.Derives` and
`ContextFreeGrammar.language`.

## Main definitions

- `LeftmostStep`: a single leftmost rewriting step `u ⇒_L v`.
- `LeftmostChain`: a finite step-by-step leftmost derivation `u ⇒_L^* v`.
- `LeftmostSplit` and `LeftmostUncons`: exact decomposition carriers for concatenation and
  nonterminal-head leftmost derivations.

## Main results

- `LeftmostChain.appendEquiv`: exact bijection decomposing `u₁ ++ u₂ ⇒_L^* w` into `u₁ ⇒_L^* w₁`
  and `u₂ ⇒_L^* w₂` with `w₁ ++ w₂ = w`.
- `LeftmostChain.unconsEquiv`: exact bijection peeling the first leftmost step from
  `[A] ⇒_L^* w`.
- `nonempty_leftmostChain_iff_derives` and `nonempty_leftmostChain_iff_mem_language`: existence of
  a leftmost derivation coincides with Mathlib's `ContextFreeGrammar.Derives` and `.language`.
-/

public section

namespace Papers.arxiv_1701_08703

universe u

section GeneralLeftmost

variable {α : Type u}

/-- A single leftmost rewriting step `u ⇒_L v` in a `ContextFreeGrammar α`: the leftmost
nonterminal in `u` is rewritten using a rule `r ∈ G.rules`. -/
def LeftmostStep (G : ContextFreeGrammar α) (u v : List (Symbol α G.NT)) : Prop :=
  ∃ (r : ContextFreeRule α G.NT), r ∈ G.rules ∧
    ∃ (pre : List α) (suf : List (Symbol α G.NT)),
      u = pre.map Symbol.terminal ++ [Symbol.nonterminal r.input] ++ suf ∧
      v = pre.map Symbol.terminal ++ r.output ++ suf

/-- Characterization of `LeftmostStep`. -/
theorem leftmostStep_iff {G : ContextFreeGrammar α} {u v : List (Symbol α G.NT)} :
    LeftmostStep G u v ↔
      ∃ (r : ContextFreeRule α G.NT), r ∈ G.rules ∧
        ∃ (pre : List α) (suf : List (Symbol α G.NT)),
          u = pre.map Symbol.terminal ++ [Symbol.nonterminal r.input] ++ suf ∧
          v = pre.map Symbol.terminal ++ r.output ++ suf :=
  Iff.rfl

/-- A finite step-by-step leftmost derivation `u ⇒_L^* v` in `G` (`main.tex:1001-1004`). -/
inductive LeftmostChain (G : ContextFreeGrammar α) :
    List (Symbol α G.NT) → List (Symbol α G.NT) → Type u
  | nil (u : List (Symbol α G.NT)) : LeftmostChain G u u
  | cons {u v w : List (Symbol α G.NT)} :
      LeftmostStep G u v → LeftmostChain G v w → LeftmostChain G u w

/-- Number of rewriting steps in a `LeftmostChain`. -/
def LeftmostChain.len {G : ContextFreeGrammar α} :
    {u v : List (Symbol α G.NT)} → LeftmostChain G u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ d => 1 + d.len

/-- Length of a `nil` chain is `0`. -/
@[simp]
theorem LeftmostChain.len_nil {G : ContextFreeGrammar α} (u : List (Symbol α G.NT)) :
    (LeftmostChain.nil (G := G) u).len = 0 := by rfl

/-- Length of a `cons` chain is `1 + tail.len`. -/
@[simp]
theorem LeftmostChain.len_cons {G : ContextFreeGrammar α} {u v w : List (Symbol α G.NT)}
    (h : LeftmostStep G u v) (d : LeftmostChain G v w) :
    (LeftmostChain.cons h d).len = 1 + d.len := by rfl

/-- Casting the start of a `LeftmostChain` preserves its length. -/
theorem LeftmostChain.len_cast_left {G : ContextFreeGrammar α} {u u' v : List (Symbol α G.NT)}
    (h : u = u') (d : LeftmostChain G u v) : (h ▸ d).len = d.len := by
  subst h; rfl

/-- Injectivity of `List.map Symbol.terminal`. -/
private theorem map_terminal_injective {N : Type*} :
    Function.Injective (List.map (Symbol.terminal : α → Symbol α N)) :=
  List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h)

/-- Uniqueness of the split of a sentential form at its leftmost nonterminal. -/
theorem terminal_nonterminal_split_unique {N : Type*} :
    ∀ {p₁ p₂ : List α} {A₁ A₂ : N} {q₁ q₂ : List (Symbol α N)},
      p₁.map Symbol.terminal ++ [Symbol.nonterminal A₁] ++ q₁ =
        p₂.map Symbol.terminal ++ [Symbol.nonterminal A₂] ++ q₂ →
      p₁ = p₂ ∧ A₁ = A₂ ∧ q₁ = q₂
  | [], [], _, _, _, _, h => by
    simp only [List.map_nil, List.nil_append, List.singleton_append, List.cons.injEq,
      Symbol.nonterminal.injEq] at h
    exact ⟨rfl, h.1, h.2⟩
  | [], _ :: _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | a₁ :: p₁, a₂ :: p₂, A₁, A₂, q₁, q₂, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq, Symbol.terminal.injEq] at h
    rcases terminal_nonterminal_split_unique h.2 with ⟨hp, hA, hq⟩
    exact ⟨congrArg₂ List.cons h.1 hp, hA, hq⟩

/-- A purely terminal sentential form admits no leftmost rewriting step. -/
theorem not_leftmostStep_map_terminal {G : ContextFreeGrammar α} (w : List α)
    (v : List (Symbol α G.NT)) : ¬ LeftmostStep G (w.map Symbol.terminal) v := by
  rintro ⟨r, _, pre, suf, hu, _⟩
  have hmem : Symbol.nonterminal r.input ∈ w.map Symbol.terminal := by
    rw [hu]; simp
  rcases List.mem_map.mp hmem with ⟨_, _, ha⟩
  cases ha

private theorem leftmostChain_map_terminal_eq_aux {G : ContextFreeGrammar α} :
    ∀ {s t : List (Symbol α G.NT)} (_ : LeftmostChain G s t) {w₁ w₂ : List α},
      s = w₁.map Symbol.terminal → t = w₂.map Symbol.terminal → w₁ = w₂
  | _, _, .nil _, _, _, hs, ht => map_terminal_injective (hs.symm.trans ht)
  | _, _, .cons hstep _, w₁, _, hs, _ =>
    absurd (hs ▸ hstep) (not_leftmostStep_map_terminal w₁ _)

/-- No nonempty `LeftmostChain` starts from a purely terminal string, so the words coincide. -/
theorem leftmostChain_map_terminal_eq {G : ContextFreeGrammar α} {w₁ w₂ : List α}
    (d : LeftmostChain G (w₁.map Symbol.terminal) (w₂.map Symbol.terminal)) :
    w₁ = w₂ :=
  leftmostChain_map_terminal_eq_aux d rfl rfl

private theorem leftmostChain_map_terminal_eq_nil_aux {G : ContextFreeGrammar α} :
    ∀ {s t : List (Symbol α G.NT)} (d : LeftmostChain G s t) {w : List α},
      s = w.map Symbol.terminal → t = w.map Symbol.terminal →
      HEq d (LeftmostChain.nil (G := G) (w.map Symbol.terminal))
  | _, _, .nil _, _, hs, _ => by subst hs; exact HEq.rfl
  | _, _, .cons hstep _, w, hs, _ =>
    absurd (hs ▸ hstep) (not_leftmostStep_map_terminal w _)

/-- Uniqueness of a `LeftmostChain` from a purely terminal string to itself. -/
theorem leftmostChain_map_terminal_eq_nil {G : ContextFreeGrammar α} {w : List α}
    (d : LeftmostChain G (w.map Symbol.terminal) (w.map Symbol.terminal)) :
    d = .nil (w.map Symbol.terminal) :=
  eq_of_heq (leftmostChain_map_terminal_eq_nil_aux d rfl rfl)

/-- Prepending terminals to a `LeftmostStep`. -/
theorem LeftmostStep.append_left_terminal {G : ContextFreeGrammar α} (p : List α)
    {u v : List (Symbol α G.NT)} (h : LeftmostStep G u v) :
    LeftmostStep G (p.map Symbol.terminal ++ u) (p.map Symbol.terminal ++ v) := by
  rcases h with ⟨r, hr, pre, suf, rfl, rfl⟩
  refine ⟨r, hr, p ++ pre, suf, ?_, ?_⟩
  · simp [List.map_append, List.append_assoc]
  · simp [List.map_append, List.append_assoc]

/-- Appending an arbitrary suffix to a `LeftmostStep`. -/
theorem LeftmostStep.append_right {G : ContextFreeGrammar α}
    {u v : List (Symbol α G.NT)} (h : LeftmostStep G u v) (q : List (Symbol α G.NT)) :
    LeftmostStep G (u ++ q) (v ++ q) := by
  rcases h with ⟨r, hr, pre, suf, rfl, rfl⟩
  exact ⟨r, hr, pre, suf ++ q, by simp [List.append_assoc], by simp [List.append_assoc]⟩

/-- Prepending terminals to a `LeftmostChain`. -/
def LeftmostChain.appendLeftTerminal {G : ContextFreeGrammar α} (p : List α) :
    {u v : List (Symbol α G.NT)} → LeftmostChain G u v →
      LeftmostChain G (p.map Symbol.terminal ++ u) (p.map Symbol.terminal ++ v)
  | _, _, .nil _ => .nil _
  | _, _, .cons h d => .cons (h.append_left_terminal p) (d.appendLeftTerminal p)

/-- Appending a suffix to a `LeftmostChain`. -/
def LeftmostChain.appendRight {G : ContextFreeGrammar α} :
    {u v : List (Symbol α G.NT)} → LeftmostChain G u v → (q : List (Symbol α G.NT)) →
      LeftmostChain G (u ++ q) (v ++ q)
  | _, _, .nil _, _ => .nil _
  | _, _, .cons h d, q => .cons (h.append_right q) (d.appendRight q)

/-- Concatenation of two `LeftmostChain`s. -/
def LeftmostChain.trans {G : ContextFreeGrammar α} :
    {u v w : List (Symbol α G.NT)} → LeftmostChain G u v → LeftmostChain G v w →
      LeftmostChain G u w
  | _, _, _, .nil _, d₂ => d₂
  | _, _, _, .cons h d₁, d₂ => .cons h (d₁.trans d₂)

/-- Every `LeftmostStep` is a `ContextFreeGrammar.Produces` step. -/
theorem LeftmostStep.toProduces {G : ContextFreeGrammar α} {u v : List (Symbol α G.NT)}
    (h : LeftmostStep G u v) : G.Produces u v := by
  rcases h with ⟨r, hr, pre, suf, rfl, rfl⟩
  exact ⟨r, hr, ContextFreeRule.rewrites_of_exists_parts r (pre.map Symbol.terminal) suf⟩

/-- Every `LeftmostChain` induces a `ContextFreeGrammar.Derives` proof. -/
theorem LeftmostChain.toDerives {G : ContextFreeGrammar α} {u v : List (Symbol α G.NT)}
    (d : LeftmostChain G u v) : G.Derives u v := by
  induction d with
  | nil u => exact ContextFreeGrammar.Derives.refl u
  | cons h _ ih => exact h.toProduces.trans_derives ih

@[simp]
theorem LeftmostChain.len_appendLeftTerminal {G : ContextFreeGrammar α} (p : List α) :
    ∀ {u v : List (Symbol α G.NT)} (d : LeftmostChain G u v),
      (d.appendLeftTerminal p).len = d.len
  | _, _, .nil _ => rfl
  | _, _, .cons _ d => by
    simp [LeftmostChain.appendLeftTerminal, LeftmostChain.len, len_appendLeftTerminal p d]

@[simp]
theorem LeftmostChain.len_appendRight {G : ContextFreeGrammar α} :
    ∀ {u v : List (Symbol α G.NT)} (d : LeftmostChain G u v) (q : List (Symbol α G.NT)),
      (d.appendRight q).len = d.len
  | _, _, .nil _, _ => rfl
  | _, _, .cons _ d, q => by
    simp [LeftmostChain.appendRight, LeftmostChain.len, len_appendRight d q]

@[simp]
theorem LeftmostChain.len_trans {G : ContextFreeGrammar α} :
    ∀ {u v w : List (Symbol α G.NT)} (d₁ : LeftmostChain G u v) (d₂ : LeftmostChain G v w),
      (d₁.trans d₂).len = d₁.len + d₂.len
  | _, _, _, .nil _, _ => by simp [LeftmostChain.trans, LeftmostChain.len]
  | _, _, _, .cons _ d₁, d₂ => by
    simp [LeftmostChain.trans, LeftmostChain.len, len_trans d₁ d₂, Nat.add_assoc]

/-! ### Exact head-peeling equivalence for a single nonterminal -/

/-- Decomposition of a terminal `LeftmostChain` starting from a single nonterminal `[A]`. -/
structure LeftmostUncons (G : ContextFreeGrammar α) (A : G.NT) (w : List α) where
  /-- Sentential form immediately after the first step. -/
  mid : List (Symbol α G.NT)
  /-- First leftmost rewriting step `[A] ⇒_L mid`. -/
  step : LeftmostStep G [Symbol.nonterminal A] mid
  /-- Remaining leftmost derivation `mid ⇒_L^* w`. -/
  tail : LeftmostChain G mid (w.map Symbol.terminal)

private def unconsNTAux {G : ContextFreeGrammar α} :
    ∀ {s t : List (Symbol α G.NT)}, LeftmostChain G s t →
      ∀ {A : G.NT} {w : List α},
        s = [Symbol.nonterminal A] → t = w.map Symbol.terminal →
        LeftmostUncons G A w
  | s, _, .nil _, A, w, hs, ht => by
    exfalso
    have hmem : Symbol.nonterminal A ∈ w.map Symbol.terminal := by
      rw [← ht, hs]; simp
    rcases List.mem_map.mp hmem with ⟨_, _, ha⟩
    cases ha
  | _, _, .cons (v := v) hstep d, _, _, hs, ht =>
    ⟨v, hs ▸ hstep, ht ▸ d⟩

/-- Exact bijection peeling the first step of a `LeftmostChain` from `[Symbol.nonterminal A]`
to `w.map Symbol.terminal`. -/
def LeftmostChain.unconsEquiv {G : ContextFreeGrammar α} (A : G.NT) (w : List α) :
    LeftmostChain G [Symbol.nonterminal A] (w.map Symbol.terminal) ≃ LeftmostUncons G A w where
  toFun d := unconsNTAux d rfl rfl
  invFun u := .cons u.step u.tail
  left_inv d := by
    have h : ∀ {s t : List (Symbol α G.NT)} (d : LeftmostChain G s t)
        (hs : s = [Symbol.nonterminal A]) (ht : t = w.map Symbol.terminal),
        LeftmostChain.cons (unconsNTAux d hs ht).step (unconsNTAux d hs ht).tail =
          (hs ▸ ht ▸ d) := by
      intro s t d hs ht
      cases d with
      | nil =>
        exfalso
        have hmem : Symbol.nonterminal A ∈ w.map Symbol.terminal := by
          rw [← ht, hs]; simp
        rcases List.mem_map.mp hmem with ⟨_, _, ha⟩
        cases ha
      | cons hstep d' =>
        subst hs; subst ht; rfl
    exact h d rfl rfl
  right_inv _ := rfl

/-- Forward action of `unconsEquiv` on a `cons` chain. -/
@[simp]
theorem LeftmostChain.unconsEquiv_cons {G : ContextFreeGrammar α} {A : G.NT} {w : List α}
    {v : List (Symbol α G.NT)} (hstep : LeftmostStep G [Symbol.nonterminal A] v)
    (d : LeftmostChain G v (w.map Symbol.terminal)) :
    LeftmostChain.unconsEquiv A w (.cons hstep d) = ⟨v, hstep, d⟩ := by rfl

/-- Inverse action of `unconsEquiv`. -/
@[simp]
theorem LeftmostChain.unconsEquiv_symm_apply {G : ContextFreeGrammar α} {A : G.NT} {w : List α}
    (u : LeftmostUncons G A w) :
    (LeftmostChain.unconsEquiv A w).symm u = .cons u.step u.tail := by rfl

/-- The tail of `unconsEquiv d` has strictly smaller length than `d`. -/
theorem LeftmostChain.len_unconsEquiv {G : ContextFreeGrammar α} {A : G.NT} {w : List α}
    (d : LeftmostChain G [Symbol.nonterminal A] (w.map Symbol.terminal)) :
    (LeftmostChain.unconsEquiv A w d).tail.len + 1 = d.len := by
  have h := (LeftmostChain.unconsEquiv A w).left_inv d
  have hlen := congrArg LeftmostChain.len h
  change 1 + (LeftmostChain.unconsEquiv A w d).tail.len = d.len at hlen
  omega

/-! ### Exact concatenation-splitting equivalence -/

/-- Decomposition of a terminal `LeftmostChain` from `u₁ ++ u₂` into derivations from `u₁`
and `u₂`. -/
structure LeftmostSplit (G : ContextFreeGrammar α)
    (u₁ u₂ : List (Symbol α G.NT)) (w : List α) where
  /-- Terminal word derived from `u₁`. -/
  w₁ : List α
  /-- Terminal word derived from `u₂`. -/
  w₂ : List α
  /-- Concatenation identity `w₁ ++ w₂ = w`. -/
  hcat : w₁ ++ w₂ = w
  /-- Leftmost derivation of `w₁` from `u₁`. -/
  left : LeftmostChain G u₁ (w₁.map Symbol.terminal)
  /-- Leftmost derivation of `w₂` from `u₂`. -/
  right : LeftmostChain G u₂ (w₂.map Symbol.terminal)

private theorem leftmostSplit_ext {G : ContextFreeGrammar α}
    {u₁ u₂ : List (Symbol α G.NT)} {w : List α}
    {x y : LeftmostSplit G u₁ u₂ w}
    (hw₁ : x.w₁ = y.w₁) (hw₂ : x.w₂ = y.w₂)
    (hl : HEq x.left y.left) (hr : HEq x.right y.right) : x = y := by
  cases x; cases y
  dsimp only at hw₁ hw₂ hl hr
  subst hw₁; subst hw₂
  cases eq_of_heq hl
  cases eq_of_heq hr
  rfl

/-- Check constructively whether a sentential form consists solely of terminals. -/
private def allTerminal? {N : Type*} : List (Symbol α N) → Option (List α)
  | [] => some []
  | .terminal a :: rest => (allTerminal? rest).map (a :: ·)
  | .nonterminal _ :: _ => none

private theorem allTerminal?_eq_some_iff {N : Type*} :
    ∀ (u : List (Symbol α N)) (w : List α),
      allTerminal? u = some w ↔ u = w.map Symbol.terminal
  | [], w => by
    cases w <;> simp [allTerminal?]
  | .terminal a :: rest, w => by
    cases w with
    | nil =>
      simp only [allTerminal?, List.map_nil, reduceCtorEq, iff_false]
      cases allTerminal? rest <;> simp
    | cons b ws =>
      simp only [allTerminal?, List.map_cons, List.cons.injEq, Symbol.terminal.injEq,
        Option.map_eq_some_iff]
      constructor
      · rintro ⟨w', hw', ha, hws⟩
        exact ⟨ha, hws ▸ (allTerminal?_eq_some_iff rest w').mp hw'⟩
      · rintro ⟨rfl, hrest⟩
        exact ⟨ws, (allTerminal?_eq_some_iff rest ws).mpr hrest, rfl, rfl⟩
  | .nonterminal _ :: _, w => by
    cases w <;> simp [allTerminal?]

private theorem allTerminal?_eq_none_iff {N : Type*} (u : List (Symbol α N)) :
    allTerminal? u = none ↔
      ∃ (pre : List α) (A : N) (suf : List (Symbol α N)),
        u = pre.map Symbol.terminal ++ [Symbol.nonterminal A] ++ suf := by
  induction u with
  | nil => simp [allTerminal?]
  | cons s rest ih =>
    cases s with
    | terminal a =>
      simp only [allTerminal?, Option.map_eq_none_iff, ih]
      constructor
      · rintro ⟨pre, A, suf, rfl⟩
        exact ⟨a :: pre, A, suf, by simp⟩
      · rintro ⟨pre, A, suf, h⟩
        cases pre with
        | nil => simp at h
        | cons b pre' =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq, Symbol.terminal.injEq] at h
          exact ⟨pre', A, suf, h.2⟩
    | nonterminal A =>
      simp only [allTerminal?, true_iff]
      exact ⟨[], A, rest, rfl⟩

private theorem leftmostStep_append_of_allTerminal {G : ContextFreeGrammar α}
    {w₁ : List α} {u₂ v : List (Symbol α G.NT)}
    (h : LeftmostStep G (w₁.map Symbol.terminal ++ u₂) v) :
    ∃ u₂' : List (Symbol α G.NT),
      LeftmostStep G u₂ u₂' ∧ v = w₁.map Symbol.terminal ++ u₂' := by
  rcases h with ⟨r, hr, pre, suf, hu, hv⟩
  have hlen : w₁.length ≤ pre.length := by
    by_contra hlt
    have hgt : pre.length < w₁.length := by omega
    have h1 := congrArg (fun l ↦ l[pre.length]?) hu
    have hL : (w₁.map Symbol.terminal ++ u₂)[pre.length]? =
        some (Symbol.terminal w₁[pre.length]) := by
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_map,
        List.getElem?_eq_getElem hgt, Option.map_some]
    have hR : (pre.map Symbol.terminal ++ [Symbol.nonterminal r.input] ++ suf)[pre.length]? =
        some (Symbol.nonterminal r.input) := by
      rw [List.append_assoc, List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]
      rfl
    rw [hL, hR] at h1
    cases h1
  have hpre : pre = w₁ ++ pre.drop w₁.length := by
    have htake : (pre.take w₁.length).map (Symbol.terminal : α → Symbol α G.NT) =
        w₁.map Symbol.terminal := by
      have h1 := congrArg (List.take w₁.length) hu
      rw [List.take_left' (by simp), List.append_assoc,
        List.take_append_of_le_length (by simp; omega), ← List.map_take] at h1
      exact h1.symm
    have heq : pre.take w₁.length = w₁ := map_terminal_injective htake
    calc pre = pre.take w₁.length ++ pre.drop w₁.length := (List.take_append_drop _ _).symm
      _ = w₁ ++ pre.drop w₁.length := by rw [heq]
  let pre₂ := pre.drop w₁.length
  have hu₂ : u₂ = pre₂.map Symbol.terminal ++ [Symbol.nonterminal r.input] ++ suf := by
    rw [hpre, List.map_append, List.append_assoc] at hu
    have hu' : w₁.map Symbol.terminal ++ u₂ =
        w₁.map Symbol.terminal ++ (pre₂.map Symbol.terminal ++
          [Symbol.nonterminal r.input] ++ suf) := by
      simpa [pre₂, List.append_assoc] using hu
    exact List.append_cancel_left hu'
  refine ⟨pre₂.map Symbol.terminal ++ r.output ++ suf, ⟨r, hr, pre₂, suf, hu₂, rfl⟩, ?_⟩
  rw [hv, hpre, List.map_append]
  simp [pre₂, List.append_assoc]

private theorem leftmostStep_append_of_nonterminal {G : ContextFreeGrammar α}
    {u₁ u₂ v : List (Symbol α G.NT)} (hnt : allTerminal? u₁ = none)
    (h : LeftmostStep G (u₁ ++ u₂) v) :
    ∃ u₁' : List (Symbol α G.NT),
      LeftmostStep G u₁ u₁' ∧ v = u₁' ++ u₂ := by
  rcases (allTerminal?_eq_none_iff u₁).mp hnt with ⟨p₁, A₁, q₁, rfl⟩
  rcases h with ⟨r, hr, pre, suf, hu, hv⟩
  have hu' : p₁.map Symbol.terminal ++ [Symbol.nonterminal A₁] ++ (q₁ ++ u₂) =
      pre.map Symbol.terminal ++ [Symbol.nonterminal r.input] ++ suf := by
    simpa [List.append_assoc] using hu
  rcases terminal_nonterminal_split_unique hu' with ⟨rfl, rfl, hq⟩
  refine ⟨p₁.map Symbol.terminal ++ r.output ++ q₁, ⟨r, hr, p₁, q₁, rfl, rfl⟩, ?_⟩
  rw [hv, ← hq]
  simp [List.append_assoc]

/-- Joining two terminal `LeftmostChain`s across concatenation `u₁ ++ u₂`. -/
def joinLeftmostChain {G : ContextFreeGrammar α} {u₁ u₂ : List (Symbol α G.NT)}
    {w₁ w₂ w : List α} (hcat : w₁ ++ w₂ = w)
    (d₁ : LeftmostChain G u₁ (w₁.map Symbol.terminal))
    (d₂ : LeftmostChain G u₂ (w₂.map Symbol.terminal)) :
    LeftmostChain G (u₁ ++ u₂) (w.map Symbol.terminal) :=
  have hmap : w₁.map Symbol.terminal ++ w₂.map Symbol.terminal = w.map Symbol.terminal := by
    rw [← List.map_append, hcat]
  (d₁.appendRight u₂).trans (hmap ▸ d₂.appendLeftTerminal w₁)

/-- Zero-step `LeftmostChain` from an equality `u = v`. -/
def LeftmostChain.ofEq {G : ContextFreeGrammar α} {u v : List (Symbol α G.NT)} (h : u = v) :
    LeftmostChain G u v :=
  h ▸ .nil u

private def splitLeftmostChainAux {G : ContextFreeGrammar α} :
    ∀ {s t : List (Symbol α G.NT)}, LeftmostChain G s t →
      ∀ {u₁ u₂ : List (Symbol α G.NT)} {w : List α},
        s = u₁ ++ u₂ → t = w.map Symbol.terminal →
        LeftmostSplit G u₁ u₂ w
  | s, _, .nil _, u₁, u₂, w, hs, ht =>
    let h : u₁ ++ u₂ = w.map Symbol.terminal := hs.symm.trans ht
    let w₁ := w.take u₁.length
    let w₂ := w.drop u₁.length
    have hu₁ : u₁ = w₁.map Symbol.terminal := by
      have h1 := congrArg (List.take u₁.length) h
      rwa [List.take_left, ← List.map_take] at h1
    have hu₂ : u₂ = w₂.map Symbol.terminal := by
      have h2 := congrArg (List.drop u₁.length) h
      rwa [List.drop_left, ← List.map_drop] at h2
    ⟨w₁, w₂, List.take_append_drop u₁.length w, LeftmostChain.ofEq hu₁, LeftmostChain.ofEq hu₂⟩
  | _, _, .cons (v := v) hstep d, u₁, u₂, w, hs, ht =>
    match hopt : allTerminal? u₁ with
    | some w₁ =>
      have hu₁ : u₁ = w₁.map Symbol.terminal := (allTerminal?_eq_some_iff u₁ w₁).mp hopt
      have hstep' : LeftmostStep G (w₁.map Symbol.terminal ++ u₂) v := by
        rwa [hs, hu₁] at hstep
      let u₂' := v.drop w₁.length
      have hv_split : LeftmostStep G u₂ u₂' ∧ v = w₁.map Symbol.terminal ++ u₂' := by
        rcases leftmostStep_append_of_allTerminal hstep' with ⟨u₂'', h2, hv2⟩
        have heq : u₂' = u₂'' := by
          dsimp only [u₂']; rw [hv2, List.drop_left' (by simp)]
        rw [heq]; exact ⟨h2, hv2⟩
      let recRes := splitLeftmostChainAux d hv_split.2 ht
      have hw₁eq : w₁ = recRes.w₁ := leftmostChain_map_terminal_eq recRes.left
      ⟨w₁, recRes.w₂, (congrArg (· ++ recRes.w₂) hw₁eq).trans recRes.hcat,
        LeftmostChain.ofEq hu₁, .cons hv_split.1 recRes.right⟩
    | none =>
      have hstep' : LeftmostStep G (u₁ ++ u₂) v := hs ▸ hstep
      let u₁' := v.take (v.length - u₂.length)
      have hv_split : LeftmostStep G u₁ u₁' ∧ v = u₁' ++ u₂ := by
        rcases leftmostStep_append_of_nonterminal hopt hstep' with ⟨u₁'', h1, hv1⟩
        have hlen : v.length - u₂.length = u₁''.length := by
          rw [hv1, List.length_append]; omega
        have heq : u₁' = u₁'' := by
          dsimp only [u₁']; rw [hlen, hv1, List.take_left]
        rw [heq]; exact ⟨h1, hv1⟩
      let recRes := splitLeftmostChainAux d hv_split.2 ht
      ⟨recRes.w₁, recRes.w₂, recRes.hcat, .cons hv_split.1 recRes.left, recRes.right⟩

private theorem split_join_terminal_left {G : ContextFreeGrammar α} (w₁ : List α)
    {u₂ t₂ : List (Symbol α G.NT)} (d₂ : LeftmostChain G u₂ t₂) :
    ∀ {w₂ w : List α} (ht₂ : t₂ = w₂.map Symbol.terminal) (hcat : w₁ ++ w₂ = w),
      splitLeftmostChainAux
          (joinLeftmostChain hcat (.nil (w₁.map Symbol.terminal)) (ht₂ ▸ d₂)) rfl rfl =
        ⟨w₁, w₂, hcat, .nil (w₁.map Symbol.terminal), ht₂ ▸ d₂⟩ := by
  induction d₂ with
  | nil u₂ =>
    intro w₂ w ht₂ hcat
    subst ht₂; subst hcat
    dsimp only [joinLeftmostChain, LeftmostChain.appendRight, LeftmostChain.appendLeftTerminal,
      LeftmostChain.trans]
    have hmap : (w₁.map (Symbol.terminal : α → Symbol α G.NT) ++
        w₂.map Symbol.terminal) = (w₁ ++ w₂).map Symbol.terminal :=
      (List.map_append).symm
    have hcast : ∀ {t' : List (Symbol α G.NT)}
        (h : w₁.map (Symbol.terminal : α → Symbol α G.NT) ++ w₂.map Symbol.terminal = t')
        (d' : LeftmostChain G (w₁.map Symbol.terminal ++ w₂.map Symbol.terminal) t'),
        (h ▸ LeftmostChain.nil (w₁.map Symbol.terminal ++ w₂.map Symbol.terminal) = d') →
        splitLeftmostChainAux d' rfl (h.symm.trans hmap) =
          ⟨w₁, w₂, rfl, .nil _, .nil _⟩ := by
      intro t' h d' hd'
      subst h; subst hd'
      dsimp only [splitLeftmostChainAux]
      have htake : (w₁ ++ w₂).take (w₁.map (Symbol.terminal : α → Symbol α G.NT)).length = w₁ := by
        rw [List.length_map, List.take_left]
      have hdrop : (w₁ ++ w₂).drop (w₁.map (Symbol.terminal : α → Symbol α G.NT)).length = w₂ := by
        rw [List.length_map, List.drop_left]
      refine leftmostSplit_ext htake hdrop ?_ ?_
      · have h1 : ∀ (a : List α) (ha : a = w₁)
            (d : LeftmostChain G (w₁.map Symbol.terminal) (a.map Symbol.terminal)),
            HEq d (LeftmostChain.nil (G := G) (w₁.map Symbol.terminal)) := by
          intro a ha d; subst ha
          exact heq_of_eq (leftmostChain_map_terminal_eq_nil d)
        exact h1 _ htake _
      · have h2 : ∀ (b : List α) (hb : b = w₂)
            (d : LeftmostChain G (w₂.map Symbol.terminal) (b.map Symbol.terminal)),
            HEq d (LeftmostChain.nil (G := G) (w₂.map Symbol.terminal)) := by
          intro b hb d; subst hb
          exact heq_of_eq (leftmostChain_map_terminal_eq_nil d)
        exact h2 _ hdrop _
    exact hcast hmap _ rfl
  | @cons u₂ v₂ t₂ hstep₂ d₂' ih =>
    intro w₂ w ht₂ hcat
    subst ht₂; subst hcat
    have hopt : allTerminal? (w₁.map (Symbol.terminal : α → Symbol α G.NT)) = some w₁ :=
      (allTerminal?_eq_some_iff (N := G.NT) _ _).mpr rfl
    have hjoin_cons : joinLeftmostChain rfl (.nil (w₁.map Symbol.terminal)) (.cons hstep₂ d₂') =
        .cons (hstep₂.append_left_terminal w₁)
          (joinLeftmostChain rfl (.nil (w₁.map Symbol.terminal)) d₂') := by
      dsimp only [joinLeftmostChain, LeftmostChain.appendRight, LeftmostChain.appendLeftTerminal,
        LeftmostChain.trans]
      have hcast : ∀ {a b : List (Symbol α G.NT)} (hab : a = b)
          (x : LeftmostChain G (w₁.map Symbol.terminal ++ v₂) a),
          (hab ▸ LeftmostChain.cons (hstep₂.append_left_terminal w₁) x) =
            LeftmostChain.cons (hstep₂.append_left_terminal w₁) (hab ▸ x) := by
        intro a b hab x; subst hab; rfl
      exact hcast _ _
    rw [hjoin_cons]
    dsimp only [splitLeftmostChainAux]
    split
    · rename_i w₁' hopt'
      have hw₁' : w₁' = w₁ := Option.some.inj (hopt.symm.trans hopt').symm
      subst w₁'
      have hdrop : (w₁.map (Symbol.terminal : α → Symbol α G.NT) ++ v₂).drop w₁.length = v₂ :=
        List.drop_left' (by simp)
      have hih := ih rfl rfl
      have hgen : ∀ (v' : List (Symbol α G.NT)), v' = v₂ →
          ∀ (hp0 : LeftmostStep G u₂ v')
            (hp1 : w₁.map Symbol.terminal ++ v₂ = w₁.map Symbol.terminal ++ v'),
            let recRes := splitLeftmostChainAux
              (joinLeftmostChain rfl (.nil (w₁.map Symbol.terminal)) d₂') hp1 rfl
            ∀ (hcat' : w₁ ++ recRes.w₂ = w₁ ++ w₂),
              LeftmostSplit.mk (G := G) (u₁ := w₁.map Symbol.terminal) (u₂ := u₂)
                (w := w₁ ++ w₂) w₁ recRes.w₂ hcat' (LeftmostChain.ofEq rfl)
                (.cons hp0 recRes.right) =
              ⟨w₁, w₂, rfl, .nil _, .cons hstep₂ d₂'⟩ := by
        rintro v' rfl hp0 hp1
        intro recRes hcat'
        have hrec : recRes = ⟨w₁, w₂, rfl, .nil _, d₂'⟩ := hih
        generalize hR : recRes = R at hcat' hrec ⊢
        subst hrec
        rfl
      exact hgen _ hdrop _ _ _
    · rename_i hnone
      rw [hopt] at hnone; cases hnone

private theorem splitLeftmostChainAux_join_aux {G : ContextFreeGrammar α}
    {u₁ t₁ : List (Symbol α G.NT)} (d₁ : LeftmostChain G u₁ t₁) :
    ∀ {w₁ : List α} (ht₁ : t₁ = w₁.map Symbol.terminal)
      {u₂ : List (Symbol α G.NT)} {w₂ w : List α} (hcat : w₁ ++ w₂ = w)
      (d₂ : LeftmostChain G u₂ (w₂.map Symbol.terminal)),
      splitLeftmostChainAux
          (joinLeftmostChain hcat (ht₁ ▸ d₁) d₂) rfl rfl =
        ⟨w₁, w₂, hcat, ht₁ ▸ d₁, d₂⟩ := by
  induction d₁ with
  | nil u₁ =>
    intro w₁ ht₁ u₂ w₂ w hcat d₂
    subst ht₁
    exact split_join_terminal_left w₁ d₂ rfl hcat
  | @cons u₁ v₁ t₁ hstep₁ d₁' ih =>
    intro w₁ ht₁ u₂ w₂ w hcat d₂
    subst ht₁
    have hnone : allTerminal? u₁ = none := by
      cases hopt : allTerminal? u₁ with
      | none => rfl
      | some w₀ =>
        have hu₁ := (allTerminal?_eq_some_iff u₁ w₀).mp hopt
        exact absurd (hu₁ ▸ hstep₁) (not_leftmostStep_map_terminal w₀ v₁)
    have hjoin_cons : joinLeftmostChain hcat (.cons hstep₁ d₁') d₂ =
        .cons (hstep₁.append_right u₂) (joinLeftmostChain hcat d₁' d₂) := rfl
    rw [hjoin_cons]
    dsimp only [splitLeftmostChainAux]
    split
    · rename_i w₀ hopt
      rw [hnone] at hopt; cases hopt
    · have htake : (v₁ ++ u₂).take ((v₁ ++ u₂).length - u₂.length) = v₁ := by
        rw [List.length_append, Nat.add_sub_cancel, List.take_left]
      have hih := ih rfl hcat d₂
      have hgen : ∀ (v' : List (Symbol α G.NT)), v' = v₁ →
          ∀ (hp0 : LeftmostStep G u₁ v')
            (hp1 : v₁ ++ u₂ = v' ++ u₂),
            let recRes := splitLeftmostChainAux (joinLeftmostChain hcat d₁' d₂) hp1 rfl
            LeftmostSplit.mk (G := G) (u₁ := u₁) (u₂ := u₂) (w := w)
              recRes.w₁ recRes.w₂ recRes.hcat (.cons hp0 recRes.left) recRes.right =
              ⟨w₁, w₂, hcat, .cons hstep₁ d₁', d₂⟩ := by
        rintro v' rfl hp0 hp1
        intro recRes
        have hrec : recRes = ⟨w₁, w₂, hcat, d₁', d₂⟩ := hih
        generalize hR : recRes = R at hrec ⊢
        subst hrec
        rfl
      exact hgen _ htake _ _

private theorem join_splitLeftmostChainAux {G : ContextFreeGrammar α}
    {s t : List (Symbol α G.NT)} (d : LeftmostChain G s t) :
    ∀ {u₁ u₂ : List (Symbol α G.NT)} {w : List α}
      (hs : s = u₁ ++ u₂) (ht : t = w.map Symbol.terminal),
      let res := splitLeftmostChainAux d hs ht
      joinLeftmostChain res.hcat res.left res.right = (hs ▸ ht ▸ d) := by
  induction d with
  | nil s =>
    intro u₁ u₂ w hs ht
    subst hs
    dsimp only [splitLeftmostChainAux]
    have hu₁ : u₁ = (w.take u₁.length).map Symbol.terminal := by
      have h1 := congrArg (List.take u₁.length) ht
      rw [List.take_left, ← List.map_take] at h1
      exact h1
    have hu₂ : u₂ = (w.drop u₁.length).map Symbol.terminal := by
      have h2 := congrArg (List.drop u₁.length) ht
      rw [List.drop_left, ← List.map_drop] at h2
      exact h2
    have haux : ∀ {a b : List (Symbol α G.NT)} {w₁ w₂ : List α}
        (ha : a = w₁.map Symbol.terminal) (hb : b = w₂.map Symbol.terminal)
        (hcat : w₁ ++ w₂ = w) (hab : a ++ b = w.map Symbol.terminal),
        joinLeftmostChain hcat (LeftmostChain.ofEq ha) (LeftmostChain.ofEq hb) =
          hab ▸ LeftmostChain.nil (a ++ b) := by
      intro a b w₁ w₂ ha hb hcat hab
      subst ha; subst hb; subst hcat
      rfl
    exact haux hu₁ hu₂ (List.take_append_drop u₁.length w) ht
  | @cons s v t hstep d ih =>
    intro u₁ u₂ w hs ht
    subst hs; subst ht
    dsimp only [splitLeftmostChainAux]
    split
    · rename_i w₁ hopt
      dsimp only
      have hu₁ : u₁ = w₁.map Symbol.terminal := (allTerminal?_eq_some_iff u₁ w₁).mp hopt
      subst hu₁
      rcases leftmostStep_append_of_allTerminal hstep with ⟨u₂', _, hv2⟩
      have hdrop : v.drop w₁.length = u₂' := by rw [hv2, List.drop_left' (by simp)]
      have hih := ih hv2 rfl
      have hgen : ∀ (v' : List (Symbol α G.NT)), v' = u₂' →
          ∀ (hp0 : LeftmostStep G u₂ v')
            (hp1 : v = w₁.map Symbol.terminal ++ v'),
            let recRes := splitLeftmostChainAux d hp1 rfl
            ∀ (hcat' : w₁ ++ recRes.w₂ = w),
              joinLeftmostChain hcat' (LeftmostChain.ofEq rfl) (.cons hp0 recRes.right) =
                LeftmostChain.cons hstep d := by
        rintro v' rfl hp0 hp1
        intro recRes hcat'
        dsimp only [joinLeftmostChain, LeftmostChain.ofEq, LeftmostChain.appendRight,
          LeftmostChain.appendLeftTerminal, LeftmostChain.trans]
        have hcast_cons : ∀ {a b : List (Symbol α G.NT)} (hab : a = b)
            (x : LeftmostChain G (w₁.map Symbol.terminal ++ v') a),
            (hab ▸ LeftmostChain.cons (hp0.append_left_terminal w₁) x) =
              LeftmostChain.cons (hp0.append_left_terminal w₁) (hab ▸ x) := by
          intro a b hab x; subst hab; rfl
        rw [hcast_cons]
        have hw1 : w₁ = recRes.w₁ := leftmostChain_map_terminal_eq recRes.left
        have htail : ((by rw [← List.map_append, hcat'] :
            w₁.map Symbol.terminal ++ recRes.w₂.map Symbol.terminal = w.map Symbol.terminal) ▸
            recRes.right.appendLeftTerminal w₁) = hv2 ▸ d := by
          have h1 : ∀ {w₁' : List α} (hw : w₁ = w₁')
              (d₁ : LeftmostChain G (w₁.map Symbol.terminal) (w₁'.map Symbol.terminal))
              (d₂ : LeftmostChain G v' (recRes.w₂.map Symbol.terminal))
              (hcat0 : w₁' ++ recRes.w₂ = w)
              (hmap0 : w₁.map Symbol.terminal ++ recRes.w₂.map Symbol.terminal =
                w.map Symbol.terminal),
              joinLeftmostChain hcat0 d₁ d₂ = hv2 ▸ d →
              (hmap0 ▸ d₂.appendLeftTerminal w₁) = hv2 ▸ d := by
            intro w₁' hw d₁ d₂ hcat0 hmap0 heq
            subst hw
            rw [leftmostChain_map_terminal_eq_nil d₁] at heq
            simpa [joinLeftmostChain, LeftmostChain.appendRight, LeftmostChain.trans] using heq
          exact h1 hw1 recRes.left recRes.right recRes.hcat _ hih
        rw [htail]
        subst hv2
        rfl
      exact hgen _ hdrop _ _ _
    · rename_i hnone
      dsimp only
      rcases leftmostStep_append_of_nonterminal hnone hstep with ⟨u₁', _, hv1⟩
      have htake : v.take (v.length - u₂.length) = u₁' := by
        rw [hv1, List.length_append, Nat.add_sub_cancel, List.take_left]
      have hih := ih hv1 rfl
      have hgen : ∀ (v' : List (Symbol α G.NT)), v' = u₁' →
          ∀ (hp0 : LeftmostStep G u₁ v')
            (hp1 : v = v' ++ u₂),
            let recRes := splitLeftmostChainAux d hp1 rfl
            joinLeftmostChain recRes.hcat (.cons hp0 recRes.left) recRes.right =
              LeftmostChain.cons hstep d := by
        rintro v' rfl hp0 hp1
        intro recRes
        dsimp only [joinLeftmostChain, LeftmostChain.appendRight, LeftmostChain.trans] at hih ⊢
        rw [hih]
        subst hv1
        rfl
      exact hgen _ htake _ _

/-- Exact decomposition of terminal leftmost derivations across sentential-form concatenation. -/
def LeftmostChain.appendEquiv {G : ContextFreeGrammar α}
    (u₁ u₂ : List (Symbol α G.NT)) (w : List α) :
    LeftmostChain G (u₁ ++ u₂) (w.map Symbol.terminal) ≃ LeftmostSplit G u₁ u₂ w where
  toFun d := splitLeftmostChainAux d rfl rfl
  invFun x := joinLeftmostChain x.hcat x.left x.right
  left_inv d := join_splitLeftmostChainAux d rfl rfl
  right_inv x := splitLeftmostChainAux_join_aux x.left rfl x.hcat x.right

/-- Inverse action of `appendEquiv`. -/
@[simp]
theorem LeftmostChain.appendEquiv_symm_apply {G : ContextFreeGrammar α}
    {u₁ u₂ : List (Symbol α G.NT)} {w : List α} (x : LeftmostSplit G u₁ u₂ w) :
    (LeftmostChain.appendEquiv u₁ u₂ w).symm x = joinLeftmostChain x.hcat x.left x.right := by rfl

/-- Evaluating `appendEquiv` on a joined chain recovers the split components. -/
@[simp]
theorem LeftmostChain.appendEquiv_join {G : ContextFreeGrammar α}
    {u₁ u₂ : List (Symbol α G.NT)} {w₁ w₂ w : List α} (hcat : w₁ ++ w₂ = w)
    (d₁ : LeftmostChain G u₁ (w₁.map Symbol.terminal))
    (d₂ : LeftmostChain G u₂ (w₂.map Symbol.terminal)) :
    LeftmostChain.appendEquiv u₁ u₂ w (joinLeftmostChain hcat d₁ d₂) =
      ⟨w₁, w₂, hcat, d₁, d₂⟩ :=
  (LeftmostChain.appendEquiv u₁ u₂ w).right_inv ⟨w₁, w₂, hcat, d₁, d₂⟩

/-- Left-hand join with `nil` reduces to `appendLeftTerminal`. -/
theorem joinLeftmostChain_nil_left {G : ContextFreeGrammar α}
    {u₂ : List (Symbol α G.NT)} {w₁ w₂ w : List α} (hcat : w₁ ++ w₂ = w)
    (d₂ : LeftmostChain G u₂ (w₂.map Symbol.terminal)) :
    joinLeftmostChain hcat (.nil (w₁.map Symbol.terminal)) d₂ =
      (by rw [← List.map_append, hcat] :
        w₁.map (Symbol.terminal : α → Symbol α G.NT) ++ w₂.map Symbol.terminal =
          w.map Symbol.terminal) ▸
        d₂.appendLeftTerminal w₁ := by rfl

/-- Length additivity of `joinLeftmostChain`. -/
theorem LeftmostChain.len_join {G : ContextFreeGrammar α}
    {u₁ u₂ : List (Symbol α G.NT)} {w₁ w₂ w : List α} (hcat : w₁ ++ w₂ = w)
    (d₁ : LeftmostChain G u₁ (w₁.map Symbol.terminal))
    (d₂ : LeftmostChain G u₂ (w₂.map Symbol.terminal)) :
    (joinLeftmostChain hcat d₁ d₂).len = d₁.len + d₂.len := by
  dsimp only [joinLeftmostChain]
  rw [LeftmostChain.len_trans, LeftmostChain.len_appendRight]
  have hcast : ∀ {t' : List (Symbol α G.NT)}
      (h : w₁.map Symbol.terminal ++ w₂.map Symbol.terminal = t')
      (x : LeftmostChain G (w₁.map Symbol.terminal ++ u₂)
        (w₁.map Symbol.terminal ++ w₂.map Symbol.terminal)),
      (h ▸ x).len = x.len := by
    intro t' h x; subst h; rfl
  rw [hcast, LeftmostChain.len_appendLeftTerminal]

/-- Length additivity of `LeftmostChain.appendEquiv`. -/
theorem LeftmostChain.len_split {G : ContextFreeGrammar α}
    {u₁ u₂ : List (Symbol α G.NT)} {w : List α}
    (d : LeftmostChain G (u₁ ++ u₂) (w.map Symbol.terminal)) :
    (LeftmostChain.appendEquiv u₁ u₂ w d).left.len +
      (LeftmostChain.appendEquiv u₁ u₂ w d).right.len = d.len := by
  have h := (LeftmostChain.appendEquiv u₁ u₂ w).left_inv d
  have hlen := congrArg LeftmostChain.len h
  dsimp only [LeftmostChain.appendEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] at hlen ⊢
  rw [LeftmostChain.len_join] at hlen
  exact hlen

/-- Existence of a leftmost derivation to a terminal word coincides with
`ContextFreeGrammar.Derives`. -/
theorem nonempty_leftmostChain_iff_derives {G : ContextFreeGrammar α}
    (s : List (Symbol α G.NT)) (w : List α) :
    Nonempty (LeftmostChain G s (w.map Symbol.terminal)) ↔
      G.Derives s (w.map Symbol.terminal) := by
  constructor
  · rintro ⟨d⟩; exact d.toDerives
  · intro hder
    have hgen : ∀ {s t : List (Symbol α G.NT)}, G.Derives s t → t = w.map Symbol.terminal →
        Nonempty (LeftmostChain G s (w.map Symbol.terminal)) := by
      intro s t h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro ht; subst ht; exact ⟨.nil _⟩
      | @head a b hprod _ ih =>
        intro ht
        rcases ih ht with ⟨db⟩
        rcases hprod with ⟨r, hr, hrew⟩
        rcases hrew.exists_parts with ⟨p, q, rfl, rfl⟩
        have hb : LeftmostChain G (p ++ (r.output ++ q)) (w.map Symbol.terminal) := by
          simpa [List.append_assoc] using db
        let s1 := LeftmostChain.appendEquiv p (r.output ++ q) w hb
        let s2 := LeftmostChain.appendEquiv r.output q s1.w₂ s1.right
        have hstep : LeftmostStep G [Symbol.nonterminal r.input] r.output :=
          ⟨r, hr, [], [], rfl, by simp⟩
        have dmid : LeftmostChain G [Symbol.nonterminal r.input] (s2.w₁.map Symbol.terminal) :=
          .cons hstep s2.left
        have d23' : LeftmostChain G ([Symbol.nonterminal r.input] ++ q)
            (s1.w₂.map Symbol.terminal) :=
          joinLeftmostChain s2.hcat dmid s2.right
        have da : LeftmostChain G (p ++ ([Symbol.nonterminal r.input] ++ q))
            (w.map Symbol.terminal) :=
          joinLeftmostChain s1.hcat s1.left d23'
        exact ⟨by simpa [List.append_assoc] using da⟩
    exact hgen hder rfl

/-- Membership in Mathlib's `ContextFreeGrammar.language` coincides with existence of a
`LeftmostChain` from `[Symbol.nonterminal G.initial]`. -/
theorem nonempty_leftmostChain_iff_mem_language {G : ContextFreeGrammar α} (w : List α) :
    Nonempty (LeftmostChain G [Symbol.nonterminal G.initial] (w.map Symbol.terminal)) ↔
      w ∈ G.language := by
  rw [ContextFreeGrammar.mem_language_iff]
  exact nonempty_leftmostChain_iff_derives _ _

end GeneralLeftmost

end Papers.arxiv_1701_08703
