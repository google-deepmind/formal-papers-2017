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

public import Papers.arxiv_1701_08703.LeftmostDeriv
public import Papers.arxiv_1701_08703.RocAutomata

import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Mixed Context-Free Grammars and the Triple-Pair Construction

This module formalizes the mixed context-free grammar `G_k = (X, Z, Σ, P_X, P_Z, x_0, z_0, k)`
associated to an `S'`-`ω`-roc automaton `𝒞` in Section 4 (`main.tex:936-1045`) of Manfred Droste
and Werner Kuich, *Weighted omega-Restricted One Counter Automata* (`arXiv:1701.08703`, LMCS
14(1:21), 2018), connecting finite leftmost derivations directly to Mathlib's `ContextFreeGrammar`
and defining infinite leftmost derivations under both literal set `P_Z` (`main.tex:990-998`) and
tagged (disjoint-sum) `P_Z`.

## Main definitions

- `FiniteVar` and `InfVar`: variables `X = {x_0} ∪ {[i, p, j]}` and `Z = {z_0} ∪ {[i, p]}`
  (`main.tex:966-967`).
- `associatedFiniteCFG`: Mathlib `ContextFreeGrammar α` encoding `(X, α, P_X, x_0)`
  (`main.tex:979-989`).
- `TripleDeriv` and `StartFinDeriv`: structural leftmost derivations for `[i, p, j] ⇒_L^* u` and
  `x_0 ⇒_L^* w` in `P_X`, tracking rewritten triple states (`main.tex:1020-1023`).
- `TaggedZStep`, `SetZStep`, `TaggedInfDerivFrom`, `TaggedInfLeftmostDeriv`, and
  `SetInfLeftmostDeriv`: infinite leftmost derivations `π_k : z_0 ⇒_L^{ω, k} w`
  (`main.tex:1005-1024`) for tagged `P_Z` and literal set `P_Z`.
- `mixedCFGLanguage`: the language pair `L(G_k)` (`main.tex:1025-1028`).
- `DisjointPushKeep`: sharp support-disjointness condition preventing push-stay (Z2) and keep (Z4)
  collisions in literal set `P_Z`.

## Main results

- `startFinDerivEquivLeftmostChain`: exact bijection between `StartFinDeriv 𝒞 w` and step-by-step
  leftmost derivations in `associatedFiniteCFG 𝒞 hShort`.
- `nonempty_startFinDeriv_iff_mem_language`: `Nonempty (StartFinDeriv 𝒞 w)` coincides with
  membership in Mathlib's `(associatedFiniteCFG 𝒞 hShort).language`.
- `nonempty_setInfLeftmostDeriv_iff_tagged`: unconditional existence equivalence between literal
  set-`P_Z` and tagged-`P_Z` infinite leftmost derivations.
- `taggedInfLeftmostDerivEquivSet`: under `DisjointPushKeep 𝒞`, tagged and literal set-`P_Z`
  infinite leftmost derivations are in exact bijection.
-/

public section

namespace Papers.arxiv_1701_08703

universe u w

/-! ### Variables and finite context-free grammar `(X, α, P_X, x_0)` -/

/-- Variables `X = {x_0} ∪ {[i, p, j] | 1 ≤ i, j ≤ n}` for finite derivations (`main.tex:966`). -/
inductive FiniteVar (n : ℕ) : Type
  | x0 : FiniteVar n
  | triple (i j : Fin n) : FiniteVar n
  deriving DecidableEq

/-- Variables `Z = {z_0} ∪ {[i, p] | 1 ≤ i ≤ n}` for infinite derivations (`main.tex:967`). -/
inductive InfVar (n : ℕ) : Type
  | z0 : InfVar n
  | pair (i : Fin n) : InfVar n
  deriving DecidableEq

section AssociatedGrammar

variable {S : Type w} [Semiring S] {α : Type u}
variable {S' : Set (FormalPowerSeries S α)} {n : ℕ}

/-- Rule `x_0 → a [m₁, p, m₂] b` in `P_X` (`main.tex:980-982`). -/
def startRule (a : List α) (m₁ m₂ : Fin n) (b : List α) : ContextFreeRule α (FiniteVar n) :=
  ⟨.x0, a.map Symbol.terminal ++ [Symbol.nonterminal (.triple m₁ m₂)] ++ b.map Symbol.terminal⟩

/-- Rule `[i, p, j] → a [m₁, p, m₂] [m₂, p, j]` in `P_X` (`main.tex:983-985`). -/
def pushRule (i j : Fin n) (a : List α) (m₁ m₂ : Fin n) : ContextFreeRule α (FiniteVar n) :=
  ⟨.triple i j, a.map Symbol.terminal ++
    [Symbol.nonterminal (.triple m₁ m₂), Symbol.nonterminal (.triple m₂ j)]⟩

/-- Rule `[i, p, j] → a [m, p, j]` in `P_X` (`main.tex:986-987`). -/
def keepRule (i j : Fin n) (a : List α) (m : Fin n) : ContextFreeRule α (FiniteVar n) :=
  ⟨.triple i j, a.map Symbol.terminal ++ [Symbol.nonterminal (.triple m j)]⟩

/-- Rule `[i, p, j] → a` in `P_X` (`main.tex:988-989`). -/
def popRule (i j : Fin n) (a : List α) : ContextFreeRule α (FiniteVar n) :=
  ⟨.triple i j, a.map Symbol.terminal⟩

private theorem startRule_injective {a₁ a₂ b₁ b₂ : List α} {m₁ m₂ m₁' m₂' : Fin n}
    (h : startRule a₁ m₁ m₂ b₁ = startRule a₂ m₁' m₂' b₂) :
    a₁ = a₂ ∧ m₁ = m₁' ∧ m₂ = m₂' ∧ b₁ = b₂ := by
  have hout : a₁.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m₁ m₂)] ++
        b₁.map Symbol.terminal =
      a₂.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m₁' m₂')] ++
        b₂.map Symbol.terminal :=
    congrArg ContextFreeRule.output h
  rcases terminal_nonterminal_split_unique hout with ⟨ha, htr, hb⟩
  have htr' := FiniteVar.triple.inj htr
  exact ⟨ha, htr'.1, htr'.2, List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hb⟩

/-- Encapsulated `Finset` of finite-derivation productions `P_X` (`main.tex:979-989`). -/
noncomputable def associatedFiniteCFGRules
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n)
    (hShort : S' ⊆ ShortSeries S α) : Finset (ContextFreeRule α (FiniteVar n)) := by
  classical
  let supp {f : FormalPowerSeries S α} (hf : f ∈ S') : Finset (List α) :=
    (ShortSeries.finite_support (hShort hf)).toFinset
  let P1 : Finset (ContextFreeRule α (FiniteVar n)) :=
    (Finset.univ : Finset (Fin n × Fin n)).biUnion fun ⟨m₁, m₂⟩ ↦
      ((supp (𝒞.init_mem m₁) ×ˢ supp (𝒞.final_mem m₂)).filter fun ⟨a, b⟩ ↦
          𝒞.initVec m₁ a * 𝒞.finalVec m₂ b ≠ 0).image fun ⟨a, b⟩ ↦ startRule a m₁ m₂ b
  let P2 : Finset (ContextFreeRule α (FiniteVar n)) :=
    (Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)).biUnion fun ⟨i, j, m₁, m₂⟩ ↦
      (supp (𝒞.push_mem i m₁)).image fun a ↦ pushRule i j a m₁ m₂
  let P3 : Finset (ContextFreeRule α (FiniteVar n)) :=
    (Finset.univ : Finset (Fin n × Fin n × Fin n)).biUnion fun ⟨i, j, m⟩ ↦
      (supp (𝒞.keep_mem i m)).image fun a ↦ keepRule i j a m
  let P4 : Finset (ContextFreeRule α (FiniteVar n)) :=
    (Finset.univ : Finset (Fin n × Fin n)).biUnion fun ⟨i, j⟩ ↦
      (supp (𝒞.pop_mem i j)).image fun a ↦ popRule i j a
  exact P1 ∪ (P2 ∪ (P3 ∪ P4))

/-- The finite context-free grammar `G = (X, α, P_X, x_0)` associated to an
`S'`-`ω`-roc automaton `𝒞` with `S' ⊆ ShortSeries S α` (`main.tex:979-989, 1033`). -/
noncomputable abbrev associatedFiniteCFG (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n)
    (hShort : S' ⊆ ShortSeries S α) : ContextFreeGrammar α where
  NT := FiniteVar n
  initial := .x0
  rules := associatedFiniteCFGRules 𝒞 hShort

private theorem mem_associatedFiniteCFG_rules_iff
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (hShort : S' ⊆ ShortSeries S α)
    (r : ContextFreeRule α (FiniteVar n)) :
    r ∈ (associatedFiniteCFG 𝒞 hShort).rules ↔
      (∃ m₁ m₂ a b, 𝒞.initVec m₁ a * 𝒞.finalVec m₂ b ≠ 0 ∧ r = startRule a m₁ m₂ b) ∨
      (∃ i j m₁ m₂ a, 𝒞.trans.pushA i m₁ a ≠ 0 ∧ r = pushRule i j a m₁ m₂) ∨
      (∃ i j m a, 𝒞.trans.keepC i m a ≠ 0 ∧ r = keepRule i j a m) ∨
      (∃ i j a, 𝒞.trans.popB i j a ≠ 0 ∧ r = popRule i j a) := by
  classical
  dsimp only [associatedFiniteCFG, associatedFiniteCFGRules]
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset, Function.mem_support,
    Prod.exists]
  constructor
  · rintro (⟨m₁, m₂, a, b, ⟨_, hnz⟩, rfl⟩ | h)
    · exact Or.inl ⟨m₁, m₂, a, b, hnz, rfl⟩
    · simpa only [eq_comm] using Or.inr h
  · rintro (⟨m₁, m₂, a, b, hnz, rfl⟩ | h)
    · exact Or.inl ⟨m₁, m₂, a, b,
        ⟨⟨fun h0 ↦ hnz (by rw [h0, zero_mul]), fun h0 ↦ hnz (by rw [h0, mul_zero])⟩, hnz⟩, rfl⟩
    · simpa only [eq_comm] using Or.inr h

/-! ### Structural leftmost finite derivations `TripleDeriv` and `StartFinDeriv` -/

/-- A leftmost derivation `[i, p, j] ⇒_L^* u` in `P_X` (`main.tex:983-989`), indexed by its
terminal yield `u : List α`. -/
inductive TripleDeriv (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) :
    Fin n → Fin n → List α → Type u
  | pop {i j : Fin n} (a : List α) (hpop : 𝒞.trans.popB i j a ≠ 0) :
      TripleDeriv 𝒞 i j a
  | keep {i j : Fin n} (a : List α) (m : Fin n) (hkeep : 𝒞.trans.keepC i m a ≠ 0)
      {u : List α} (d : TripleDeriv 𝒞 m j u) :
      TripleDeriv 𝒞 i j (a ++ u)
  | push {i j : Fin n} (a : List α) (m₁ m₂ : Fin n) (hpush : 𝒞.trans.pushA i m₁ a ≠ 0)
      {u₁ u₂ : List α} (d₁ : TripleDeriv 𝒞 m₁ m₂ u₁) (d₂ : TripleDeriv 𝒞 m₂ j u₂) :
      TripleDeriv 𝒞 i j (a ++ u₁ ++ u₂)

/-- Number of rewriting steps in a `TripleDeriv`. -/
def TripleDeriv.stepCount {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n} :
    {i j : Fin n} → {u : List α} → TripleDeriv 𝒞 i j u → ℕ
  | _, _, _, .pop _ _ => 1
  | _, _, _, .keep _ _ _ d => 1 + d.stepCount
  | _, _, _, .push _ _ _ _ d₁ d₂ => 1 + d₁.stepCount + d₂.stepCount

/-- Positive step count of every `TripleDeriv`. -/
theorem TripleDeriv.stepCount_pos {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i j : Fin n} {u : List α} (d : TripleDeriv 𝒞 i j u) : 1 ≤ d.stepCount := by
  cases d with
  | pop => simp [TripleDeriv.stepCount]
  | keep => simp [TripleDeriv.stepCount]
  | push => simp [TripleDeriv.stepCount]; omega

/-- Sequence of first components of variables `[q, p, q'] ∈ X` rewritten in leftmost order
during `d : TripleDeriv 𝒞 i j u` (`main.tex:1020-1021`). -/
def TripleDeriv.states {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n} :
    {i j : Fin n} → {u : List α} → TripleDeriv 𝒞 i j u → List (Fin n)
  | i, _, _, .pop _ _ => [i]
  | i, _, _, .keep _ _ _ d => i :: d.states
  | i, _, _, .push _ _ _ _ d₁ d₂ => i :: (d₁.states ++ d₂.states)

section TripleSimp
variable {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}

@[simp] theorem TripleDeriv.states_pop {i j : Fin n} (a : List α)
    (hpop : 𝒞.trans.popB i j a ≠ 0) : (TripleDeriv.pop a hpop).states = [i] := by rfl
@[simp] theorem TripleDeriv.states_keep {i j : Fin n} {u : List α} (a : List α) (m : Fin n)
    (hkeep : 𝒞.trans.keepC i m a ≠ 0) (d : TripleDeriv 𝒞 m j u) :
    (TripleDeriv.keep a m hkeep d).states = i :: d.states := by rfl
@[simp] theorem TripleDeriv.states_push {i j : Fin n} {u₁ u₂ : List α} (a : List α)
    (m₁ m₂ : Fin n) (hpush : 𝒞.trans.pushA i m₁ a ≠ 0)
    (d₁ : TripleDeriv 𝒞 m₁ m₂ u₁) (d₂ : TripleDeriv 𝒞 m₂ j u₂) :
    (TripleDeriv.push a m₁ m₂ hpush d₁ d₂).states = i :: (d₁.states ++ d₂.states) := by rfl

end TripleSimp

/-- Length of `d.states` equals `d.stepCount`. -/
theorem TripleDeriv.length_states {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i j : Fin n} {u : List α} (d : TripleDeriv 𝒞 i j u) :
    d.states.length = d.stepCount := by
  induction d with
  | pop => rfl
  | keep _ _ _ _ ih => simp [TripleDeriv.states, TripleDeriv.stepCount, ih]; omega
  | push _ _ _ _ _ _ ih₁ ih₂ => simp [TripleDeriv.states, TripleDeriv.stepCount, ih₁, ih₂]; omega

/-- A leftmost derivation `x_0 ⇒_L^* w` in `P_X` (`main.tex:980-989`). -/
structure StartFinDeriv (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (w : List α) where
  /-- First state `m₁` chosen by the initial rule `x_0 → a [m₁, p, m₂] b`. -/
  m₁ : Fin n
  /-- Second state `m₂` chosen by the initial rule `x_0 → a [m₁, p, m₂] b`. -/
  m₂ : Fin n
  /-- Initial short word `a`. -/
  a : List α
  /-- Middle word `u` derived from `[m₁, p, m₂]`. -/
  u : List α
  /-- Final short word `b`. -/
  b : List α
  /-- Concatenation identity `a ++ u ++ b = w`. -/
  hcat : a ++ u ++ b = w
  /-- Nonzero product `(I_{m₁}, a) · (P_{m₂}, b) ≠ 0` (`main.tex:981`). -/
  hinit : 𝒞.initVec m₁ a * 𝒞.finalVec m₂ b ≠ 0
  /-- Sub-derivation `[m₁, p, m₂] ⇒_L^* u`. -/
  deriv : TripleDeriv 𝒞 m₁ m₂ u

/-! ### Exact bijection between `TripleDeriv` / `StartFinDeriv` and `LeftmostChain` -/

private noncomputable def tripleDerivToLeftmostChain
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (hShort : S' ⊆ ShortSeries S α) :
    {i j : Fin n} → {u : List α} → TripleDeriv 𝒞 i j u →
      LeftmostChain (associatedFiniteCFG 𝒞 hShort)
        [Symbol.nonterminal (FiniteVar.triple i j)] (u.map Symbol.terminal)
  | i, j, _, .pop a hpop =>
    have hmem : popRule i j a ∈ (associatedFiniteCFG 𝒞 hShort).rules :=
      (mem_associatedFiniteCFG_rules_iff 𝒞 hShort _).mpr
        (Or.inr (Or.inr (Or.inr ⟨i, j, a, hpop, rfl⟩)))
    have hstep : LeftmostStep (associatedFiniteCFG 𝒞 hShort)
        [Symbol.nonterminal (FiniteVar.triple i j)] (a.map Symbol.terminal) :=
      leftmostStep_iff.mpr ⟨popRule i j a, hmem, [], [], rfl, by simp [popRule]⟩
    .cons hstep (.nil _)
  | i, j, _, .keep a m hkeep d =>
    have hmem : keepRule i j a m ∈ (associatedFiniteCFG 𝒞 hShort).rules :=
      (mem_associatedFiniteCFG_rules_iff 𝒞 hShort _).mpr
        (Or.inr (Or.inr (Or.inl ⟨i, j, m, a, hkeep, rfl⟩)))
    have hstep : LeftmostStep (associatedFiniteCFG 𝒞 hShort)
        [Symbol.nonterminal (FiniteVar.triple i j)]
        (a.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m j)]) :=
      leftmostStep_iff.mpr ⟨keepRule i j a m, hmem, [], [], rfl, by simp [keepRule]⟩
    have d' := tripleDerivToLeftmostChain 𝒞 hShort d
    .cons hstep (joinLeftmostChain rfl (.nil (a.map Symbol.terminal)) d')
  | i, j, _, .push a m₁ m₂ hpush d₁ d₂ =>
    have hmem : pushRule i j a m₁ m₂ ∈ (associatedFiniteCFG 𝒞 hShort).rules :=
      (mem_associatedFiniteCFG_rules_iff 𝒞 hShort _).mpr
        (Or.inr (Or.inl ⟨i, j, m₁, m₂, a, hpush, rfl⟩))
    have hstep : LeftmostStep (associatedFiniteCFG 𝒞 hShort)
        [Symbol.nonterminal (FiniteVar.triple i j)]
        (a.map Symbol.terminal ++
          ([Symbol.nonterminal (FiniteVar.triple m₁ m₂)] ++
            [Symbol.nonterminal (FiniteVar.triple m₂ j)])) :=
      leftmostStep_iff.mpr
        ⟨pushRule i j a m₁ m₂, hmem, [], [], rfl, by simp [pushRule]⟩
    have d₁' := tripleDerivToLeftmostChain 𝒞 hShort d₁
    have d₂' := tripleDerivToLeftmostChain 𝒞 hShort d₂
    have d12 := joinLeftmostChain rfl d₁' d₂'
    have hcat : a ++ (_ ++ _) = a ++ _ ++ _ := (List.append_assoc _ _ _).symm
    .cons hstep (joinLeftmostChain hcat (.nil (a.map Symbol.terminal)) d12)

private theorem leftmostStep_triple_cases
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (hShort : S' ⊆ ShortSeries S α)
    {i j : Fin n} {v : List (Symbol α (FiniteVar n))}
    (h : LeftmostStep (associatedFiniteCFG 𝒞 hShort)
      [Symbol.nonterminal (FiniteVar.triple i j)] v) :
    (∃ a, 𝒞.trans.popB i j a ≠ 0 ∧ v = a.map Symbol.terminal) ∨
    (∃ a m, 𝒞.trans.keepC i m a ≠ 0 ∧
      v = a.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m j)]) ∨
    (∃ a m₁ m₂, 𝒞.trans.pushA i m₁ a ≠ 0 ∧
      v = a.map Symbol.terminal ++
        ([Symbol.nonterminal (FiniteVar.triple m₁ m₂)] ++
          [Symbol.nonterminal (FiniteVar.triple m₂ j)])) := by
  rcases leftmostStep_iff.mp h with ⟨r, hr, pre, suf, hu, hv⟩
  have hu' : ([] : List α).map Symbol.terminal ++
        [Symbol.nonterminal (FiniteVar.triple i j)] ++ [] =
      pre.map Symbol.terminal ++ [Symbol.nonterminal r.input] ++ suf := by
    rw [List.map_nil, List.nil_append, List.append_nil]; exact hu
  rcases terminal_nonterminal_split_unique hu' with ⟨rfl, hinp, rfl⟩
  rw [List.map_nil, List.nil_append, List.append_nil] at hv
  rcases (mem_associatedFiniteCFG_rules_iff 𝒞 hShort r).mp hr with
    ⟨m₁, m₂, a, b, _, rfl⟩ | ⟨i', j', m₁, m₂, a, hnz, rfl⟩ |
    ⟨i', j', m, a, hnz, rfl⟩ | ⟨i', j', a, hnz, rfl⟩
  · cases hinp
  · rcases FiniteVar.triple.inj hinp with ⟨rfl, rfl⟩
    exact Or.inr (Or.inr ⟨a, m₁, m₂, hnz, by simpa [pushRule, List.append_assoc] using hv⟩)
  · rcases FiniteVar.triple.inj hinp with ⟨rfl, rfl⟩
    exact Or.inr (Or.inl ⟨a, m, hnz, by simpa [keepRule] using hv⟩)
  · rcases FiniteVar.triple.inj hinp with ⟨rfl, rfl⟩
    exact Or.inl ⟨a, hnz, by simpa [popRule] using hv⟩

private noncomputable def leftmostUnconsStep
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (hShort : S' ⊆ ShortSeries S α)
    (bound : ℕ)
    (recFn : ∀ {i' j' : Fin n} {u' : List α}
      (d' : LeftmostChain (associatedFiniteCFG 𝒞 hShort)
        [Symbol.nonterminal (FiniteVar.triple i' j')] (u'.map Symbol.terminal)),
      d'.len ≤ bound → TripleDeriv 𝒞 i' j' u')
    {i j : Fin n} {u : List α}
    (unc : LeftmostUncons (associatedFiniteCFG 𝒞 hShort) (FiniteVar.triple i j) u)
    (htail_le : unc.tail.len ≤ bound) : TripleDeriv 𝒞 i j u := by
  classical
  have hcases := leftmostStep_triple_cases 𝒞 hShort unc.step
  by_cases h1 : ∃ a, 𝒞.trans.popB i j a ≠ 0 ∧ unc.mid = a.map Symbol.terminal
  · have ha_eq : u = h1.choose :=
      (leftmostChain_map_terminal_eq (h1.choose_spec.2 ▸ unc.tail)).symm
    exact ha_eq.symm ▸ TripleDeriv.pop h1.choose h1.choose_spec.1
  · by_cases h2 : ∃ a m, 𝒞.trans.keepC i m a ≠ 0 ∧
        unc.mid = a.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m j)]
    · let a := h2.choose
      let m := h2.choose_spec.choose
      have hkeep : 𝒞.trans.keepC i m a ≠ 0 := h2.choose_spec.choose_spec.1
      have hv : unc.mid = a.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m j)] :=
        h2.choose_spec.choose_spec.2
      set res := LeftmostChain.appendEquiv (G := associatedFiniteCFG 𝒞 hShort)
        (a.map Symbol.terminal) [Symbol.nonterminal (FiniteVar.triple m j)] u (hv ▸ unc.tail)
      have hwa : a = res.w₁ := leftmostChain_map_terminal_eq res.left
      have hsub_len : res.right.len ≤ bound := by
        have hsp := LeftmostChain.len_split (hv ▸ unc.tail)
        have hcast_len := LeftmostChain.len_cast_left hv unc.tail
        dsimp only [res]; omega
      let td := recFn res.right hsub_len
      have hcat : a ++ res.w₂ = u := (congrArg (· ++ res.w₂) hwa).trans res.hcat
      exact hcat ▸ TripleDeriv.keep a m hkeep td
    · have h3 : ∃ a m₁ m₂, 𝒞.trans.pushA i m₁ a ≠ 0 ∧
          unc.mid = a.map Symbol.terminal ++
            ([Symbol.nonterminal (FiniteVar.triple m₁ m₂)] ++
              [Symbol.nonterminal (FiniteVar.triple m₂ j)]) := by
        rcases hcases with c1 | c2 | c3
        · exact absurd c1 h1
        · exact absurd c2 h2
        · exact c3
      let a := h3.choose
      let m₁ := h3.choose_spec.choose
      let m₂ := h3.choose_spec.choose_spec.choose
      have hpush : 𝒞.trans.pushA i m₁ a ≠ 0 := h3.choose_spec.choose_spec.choose_spec.1
      have hv : unc.mid = a.map Symbol.terminal ++
          ([Symbol.nonterminal (FiniteVar.triple m₁ m₂)] ++
            [Symbol.nonterminal (FiniteVar.triple m₂ j)]) :=
        h3.choose_spec.choose_spec.choose_spec.2
      set res1 := LeftmostChain.appendEquiv (G := associatedFiniteCFG 𝒞 hShort)
        (a.map Symbol.terminal)
        ([Symbol.nonterminal (FiniteVar.triple m₁ m₂)] ++
          [Symbol.nonterminal (FiniteVar.triple m₂ j)])
        u (hv ▸ unc.tail)
      have hwa : a = res1.w₁ := leftmostChain_map_terminal_eq res1.left
      set res2 := LeftmostChain.appendEquiv (G := associatedFiniteCFG 𝒞 hShort)
        [Symbol.nonterminal (FiniteVar.triple m₁ m₂)]
        [Symbol.nonterminal (FiniteVar.triple m₂ j)] res1.w₂ res1.right
      have hlen1 := LeftmostChain.len_split (hv ▸ unc.tail)
      have hlen2 := LeftmostChain.len_split res1.right
      have hcast_len := LeftmostChain.len_cast_left hv unc.tail
      have hsub1 : res2.left.len ≤ bound := by dsimp only [res2, res1] at hlen2 ⊢; omega
      have hsub2 : res2.right.len ≤ bound := by dsimp only [res2, res1] at hlen2 ⊢; omega
      let td₁ := recFn res2.left hsub1
      let td₂ := recFn res2.right hsub2
      have hcat : a ++ res2.w₁ ++ res2.w₂ = u :=
        (List.append_assoc a res2.w₁ res2.w₂).trans
          ((congrArg (a ++ ·) res2.hcat).trans
            ((congrArg (· ++ res1.w₂) hwa).trans res1.hcat))
      exact hcat ▸ TripleDeriv.push a m₁ m₂ hpush td₁ td₂

private noncomputable def leftmostChainToTripleDerivAux
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (hShort : S' ⊆ ShortSeries S α) :
    ∀ (bound : ℕ) {i j : Fin n} {u : List α}
      (d : LeftmostChain (associatedFiniteCFG 𝒞 hShort)
        [Symbol.nonterminal (FiniteVar.triple i j)] (u.map Symbol.terminal)),
      d.len ≤ bound → TripleDeriv 𝒞 i j u
  | 0, i, j, u, d, hlen => by
    exfalso
    have hpos := LeftmostChain.len_unconsEquiv d
    omega
  | bound + 1, i, j, u, d, hlen =>
    leftmostUnconsStep 𝒞 hShort bound (leftmostChainToTripleDerivAux 𝒞 hShort bound)
      (LeftmostChain.unconsEquiv (G := associatedFiniteCFG 𝒞 hShort) (FiniteVar.triple i j) u d)
      (by have hpos := LeftmostChain.len_unconsEquiv d; omega)

private theorem leftmostChainToTripleDerivAux_cons
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (hShort : S' ⊆ ShortSeries S α)
    (b : ℕ) {i j : Fin n} {u : List α} {v : List (Symbol α (FiniteVar n))}
    (hstep : LeftmostStep (associatedFiniteCFG 𝒞 hShort)
      [Symbol.nonterminal (FiniteVar.triple i j)] v)
    (tail : LeftmostChain (associatedFiniteCFG 𝒞 hShort) v (u.map Symbol.terminal))
    (hb : (LeftmostChain.cons hstep tail).len ≤ b + 1) :
    leftmostChainToTripleDerivAux 𝒞 hShort (b + 1) (.cons hstep tail) hb =
      leftmostUnconsStep 𝒞 hShort b (leftmostChainToTripleDerivAux 𝒞 hShort b)
        ⟨v, hstep, tail⟩ (by dsimp only; rw [LeftmostChain.len_cons] at hb; omega) := by
  dsimp only [leftmostChainToTripleDerivAux]
  have h : LeftmostChain.unconsEquiv (G := associatedFiniteCFG 𝒞 hShort)
      (FiniteVar.triple i j) u (.cons hstep tail) = ⟨v, hstep, tail⟩ :=
    LeftmostChain.unconsEquiv_cons hstep tail
  generalize_proofs hp
  revert hp
  rw [h]
  intro _; rfl

private theorem leftmostChainToTripleDerivAux_toLeftmostChain
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (hShort : S' ⊆ ShortSeries S α) :
    ∀ {i j : Fin n} {u : List α} (d : TripleDeriv 𝒞 i j u) (b : ℕ)
      (hb : (tripleDerivToLeftmostChain 𝒞 hShort d).len ≤ b),
      leftmostChainToTripleDerivAux 𝒞 hShort b (tripleDerivToLeftmostChain 𝒞 hShort d) hb = d
  | i, j, _, .pop a hpop, b, hb => by
    cases b with
    | zero =>
      exfalso; rw [tripleDerivToLeftmostChain, LeftmostChain.len_cons] at hb; omega
    | succ b' =>
      dsimp only [tripleDerivToLeftmostChain] at hb ⊢
      rw [leftmostChainToTripleDerivAux_cons]
      dsimp only [leftmostUnconsStep]
      have h1 : ∃ a', 𝒞.trans.popB i j a' ≠ 0 ∧
          a.map (Symbol.terminal : α → Symbol α (FiniteVar n)) = a'.map Symbol.terminal :=
        ⟨a, hpop, rfl⟩
      split_ifs
      have hch : h1.choose = a :=
        List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) h1.choose_spec.2.symm
      have heq : ∀ (a' : List α) (hp : 𝒞.trans.popB i j a' ≠ 0) (he : a = a'),
          (he.symm ▸ TripleDeriv.pop a' hp : TripleDeriv 𝒞 i j a) = TripleDeriv.pop a hpop := by
        intro a' hp he; subst he; rfl
      exact heq h1.choose h1.choose_spec.1 hch.symm
  | i, j, _, .keep a m hkeep d, b, hb => by
    cases b with
    | zero =>
      exfalso; rw [tripleDerivToLeftmostChain, LeftmostChain.len_cons] at hb; omega
    | succ b' =>
      dsimp only [tripleDerivToLeftmostChain] at hb ⊢
      rw [leftmostChainToTripleDerivAux_cons]
      dsimp only [leftmostUnconsStep]
      have hnot1 : ¬ ∃ a', 𝒞.trans.popB i j a' ≠ 0 ∧
          a.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m j)] =
            a'.map Symbol.terminal := by
        rintro ⟨a', _, h⟩
        have hmem : Symbol.nonterminal (FiniteVar.triple m j) ∈ a'.map Symbol.terminal := by
          rw [← h]; simp
        rcases List.mem_map.mp hmem with ⟨_, _, ha⟩
        cases ha
      have h2 : ∃ a' m', 𝒞.trans.keepC i m' a' ≠ 0 ∧
          a.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m j)] =
            a'.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m' j)] :=
        ⟨a, m, hkeep, rfl⟩
      rw [dite_eq_right_of_eq_false (eq_false hnot1), dite_eq_left_of_eq_true (eq_true h2)]
      have hsplit : a = h2.choose ∧ m = h2.choose_spec.choose := by
        have h := h2.choose_spec.choose_spec.2
        have h' : a.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m j)] ++ [] =
            h2.choose.map Symbol.terminal ++
              [Symbol.nonterminal (FiniteVar.triple h2.choose_spec.choose j)] ++ [] := by
          simpa using h
        rcases terminal_nonterminal_split_unique h' with ⟨ha, htr, _⟩
        exact ⟨ha, (FiniteVar.triple.inj htr).1⟩
      rcases hsplit with ⟨ha_eq, hm_eq⟩
      have haux : ∀ (a' : List α) (m' : Fin n) (hk' : 𝒞.trans.keepC i m' a' ≠ 0)
          (hv : a.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m j)] =
            a'.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m' j)])
          (ha : a = a') (hm : m = m'),
          let res := LeftmostChain.appendEquiv (G := associatedFiniteCFG 𝒞 hShort)
            (a'.map Symbol.terminal) [Symbol.nonterminal (FiniteVar.triple m' j)] (a ++ _)
            (hv ▸ joinLeftmostChain rfl (.nil (a.map Symbol.terminal))
              (tripleDerivToLeftmostChain 𝒞 hShort d))
          ∀ (hsub : res.right.len ≤ b') (hcat : a' ++ res.w₂ = a ++ _),
            (hcat ▸ TripleDeriv.keep a' m' hk'
              (leftmostChainToTripleDerivAux 𝒞 hShort b' res.right hsub) :
              TripleDeriv 𝒞 i j (a ++ _)) = TripleDeriv.keep a m hkeep d := by
        intro a' m' hk' hv ha hm
        subst ha; subst hm
        intro res hsub hcat
        have hres : res = ⟨a, _, rfl, .nil _, tripleDerivToLeftmostChain 𝒞 hShort d⟩ :=
          LeftmostChain.appendEquiv_join rfl (.nil _) (tripleDerivToLeftmostChain 𝒞 hShort d)
        have hih := leftmostChainToTripleDerivAux_toLeftmostChain 𝒞 hShort d b'
        generalize hR : res = R at hsub hcat hres ⊢
        subst hres
        exact congrArg (TripleDeriv.keep a m hkeep) (hih hsub)
      exact haux h2.choose h2.choose_spec.choose h2.choose_spec.choose_spec.1
        h2.choose_spec.choose_spec.2 ha_eq hm_eq _ _
  | i, j, _, .push a m₁ m₂ hpush d₁ d₂, b, hb => by
    cases b with
    | zero =>
      exfalso; rw [tripleDerivToLeftmostChain, LeftmostChain.len_cons] at hb; omega
    | succ b' =>
      dsimp only [tripleDerivToLeftmostChain] at hb ⊢
      rw [leftmostChainToTripleDerivAux_cons]
      dsimp only [leftmostUnconsStep]
      have hnot1 : ¬ ∃ a', 𝒞.trans.popB i j a' ≠ 0 ∧
          a.map Symbol.terminal ++
            ([Symbol.nonterminal (FiniteVar.triple m₁ m₂)] ++
              [Symbol.nonterminal (FiniteVar.triple m₂ j)]) =
            a'.map Symbol.terminal := by
        rintro ⟨a', _, h⟩
        have hmem : Symbol.nonterminal (FiniteVar.triple m₁ m₂) ∈ a'.map Symbol.terminal := by
          rw [← h]; simp
        rcases List.mem_map.mp hmem with ⟨_, _, ha⟩
        cases ha
      have hnot2 : ¬ ∃ a' m', 𝒞.trans.keepC i m' a' ≠ 0 ∧
          a.map Symbol.terminal ++
            ([Symbol.nonterminal (FiniteVar.triple m₁ m₂)] ++
              [Symbol.nonterminal (FiniteVar.triple m₂ j)]) =
            a'.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m' j)] := by
        rintro ⟨a', m', _, h⟩
        have h' : a.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m₁ m₂)] ++
              [Symbol.nonterminal (FiniteVar.triple m₂ j)] =
            a'.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m' j)] ++ [] := by
          simpa [List.append_assoc] using h
        rcases terminal_nonterminal_split_unique h' with ⟨_, _, hq⟩
        simp at hq
      rw [dite_eq_right_of_eq_false (eq_false hnot1), dite_eq_right_of_eq_false (eq_false hnot2)]
      generalize_proofs h3
      have hsplit : a = h3.choose ∧ m₁ = h3.choose_spec.choose ∧
          m₂ = h3.choose_spec.choose_spec.choose := by
        have h := h3.choose_spec.choose_spec.choose_spec.2
        have h' : a.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m₁ m₂)] ++
              [Symbol.nonterminal (FiniteVar.triple m₂ j)] =
            h3.choose.map Symbol.terminal ++
              [Symbol.nonterminal (FiniteVar.triple h3.choose_spec.choose
                h3.choose_spec.choose_spec.choose)] ++
              [Symbol.nonterminal (FiniteVar.triple h3.choose_spec.choose_spec.choose j)] := by
          simpa [List.append_assoc] using h
        rcases terminal_nonterminal_split_unique h' with ⟨ha, htr, _⟩
        rcases FiniteVar.triple.inj htr with ⟨hm1, hm2⟩
        exact ⟨ha, hm1, hm2⟩
      rcases hsplit with ⟨ha_eq, hm1_eq, hm2_eq⟩
      have haux : ∀ (a' : List α) (m₁' m₂' : Fin n) (hp' : 𝒞.trans.pushA i m₁' a' ≠ 0)
          (hv : a.map Symbol.terminal ++
            ([Symbol.nonterminal (FiniteVar.triple m₁ m₂)] ++
              [Symbol.nonterminal (FiniteVar.triple m₂ j)]) =
            a'.map Symbol.terminal ++
              ([Symbol.nonterminal (FiniteVar.triple m₁' m₂')] ++
                [Symbol.nonterminal (FiniteVar.triple m₂' j)]))
          (ha : a = a') (hm1 : m₁ = m₁') (hm2 : m₂ = m₂'),
          let res1 := LeftmostChain.appendEquiv (G := associatedFiniteCFG 𝒞 hShort)
            (a'.map Symbol.terminal)
            ([Symbol.nonterminal (FiniteVar.triple m₁' m₂')] ++
              [Symbol.nonterminal (FiniteVar.triple m₂' j)])
            (a ++ _ ++ _)
            (hv ▸ joinLeftmostChain (List.append_assoc _ _ _).symm (.nil (a.map Symbol.terminal))
              (joinLeftmostChain rfl (tripleDerivToLeftmostChain 𝒞 hShort d₁)
                (tripleDerivToLeftmostChain 𝒞 hShort d₂)))
          let res2 := LeftmostChain.appendEquiv (G := associatedFiniteCFG 𝒞 hShort)
            [Symbol.nonterminal (FiniteVar.triple m₁' m₂')]
            [Symbol.nonterminal (FiniteVar.triple m₂' j)] res1.w₂ res1.right
          ∀ (hsub1 : res2.left.len ≤ b') (hsub2 : res2.right.len ≤ b')
            (hcat : a' ++ res2.w₁ ++ res2.w₂ = a ++ _ ++ _),
            (hcat ▸ TripleDeriv.push a' m₁' m₂' hp'
              (leftmostChainToTripleDerivAux 𝒞 hShort b' res2.left hsub1)
              (leftmostChainToTripleDerivAux 𝒞 hShort b' res2.right hsub2) :
              TripleDeriv 𝒞 i j (a ++ _ ++ _)) = TripleDeriv.push a m₁ m₂ hpush d₁ d₂ := by
        intro a' m₁' m₂' hp' hv ha hm1 hm2
        subst ha; subst hm1; subst hm2
        intro res1 res2 hsub1 hsub2 hcat
        have hres1 : res1 = ⟨a, _ ++ _, (List.append_assoc _ _ _).symm, .nil _,
            joinLeftmostChain rfl (tripleDerivToLeftmostChain 𝒞 hShort d₁)
              (tripleDerivToLeftmostChain 𝒞 hShort d₂)⟩ :=
          LeftmostChain.appendEquiv_join _ (.nil _) _
        have hih1 := leftmostChainToTripleDerivAux_toLeftmostChain 𝒞 hShort d₁ b'
        have hih2 := leftmostChainToTripleDerivAux_toLeftmostChain 𝒞 hShort d₂ b'
        dsimp only [res2] at hsub1 hsub2 hcat ⊢
        clear res2
        generalize hR1 : res1 = R1 at hsub1 hsub2 hcat hres1 ⊢
        subst hres1
        have hres2 : LeftmostChain.appendEquiv (G := associatedFiniteCFG 𝒞 hShort)
            [Symbol.nonterminal (FiniteVar.triple m₁ m₂)]
            [Symbol.nonterminal (FiniteVar.triple m₂ j)] (_ ++ _)
            (joinLeftmostChain rfl (tripleDerivToLeftmostChain 𝒞 hShort d₁)
              (tripleDerivToLeftmostChain 𝒞 hShort d₂)) =
            ⟨_, _, rfl, tripleDerivToLeftmostChain 𝒞 hShort d₁,
              tripleDerivToLeftmostChain 𝒞 hShort d₂⟩ :=
          LeftmostChain.appendEquiv_join rfl _ _
        generalize hR2 : LeftmostChain.appendEquiv _ _ _ _ = R2 at hsub1 hsub2 hcat hres2 ⊢
        subst hres2
        exact congrArg₂ (TripleDeriv.push a m₁ m₂ hpush) (hih1 hsub1) (hih2 hsub2)
      exact haux h3.choose h3.choose_spec.choose h3.choose_spec.choose_spec.choose
        h3.choose_spec.choose_spec.choose_spec.1 h3.choose_spec.choose_spec.choose_spec.2
        ha_eq hm1_eq hm2_eq _ _ _

private theorem toLeftmostChain_leftmostChainToTripleDerivAux
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (hShort : S' ⊆ ShortSeries S α) :
    ∀ (b : ℕ) {i j : Fin n} {u : List α}
      (d : LeftmostChain (associatedFiniteCFG 𝒞 hShort)
        [Symbol.nonterminal (FiniteVar.triple i j)] (u.map Symbol.terminal))
      (hb : d.len ≤ b),
      tripleDerivToLeftmostChain 𝒞 hShort (leftmostChainToTripleDerivAux 𝒞 hShort b d hb) = d
  | 0, i, j, u, d, hb => by
    exfalso
    have hpos := LeftmostChain.len_unconsEquiv d
    omega
  | b + 1, i, j, u, d, hb => by
    have hunc := (LeftmostChain.unconsEquiv (G := associatedFiniteCFG 𝒞 hShort)
      (FiniteVar.triple i j) u).symm_apply_apply d
    rw [LeftmostChain.unconsEquiv_symm_apply] at hunc
    set unc := LeftmostChain.unconsEquiv (G := associatedFiniteCFG 𝒞 hShort)
      (FiniteVar.triple i j) u d
    revert hb
    rw [← hunc]
    intro hb
    rw [leftmostChainToTripleDerivAux_cons]
    dsimp only [leftmostUnconsStep]
    split_ifs with h1 h2
    · have hv : unc.mid = h1.choose.map Symbol.terminal := h1.choose_spec.2
      have hu : u = h1.choose := (leftmostChain_map_terminal_eq (hv ▸ unc.tail)).symm
      have haux : ∀ (a : List α) (hp : 𝒞.trans.popB i j a ≠ 0)
          (mid : List (Symbol α (FiniteVar n)))
          (hstep : LeftmostStep (associatedFiniteCFG 𝒞 hShort)
            [Symbol.nonterminal (FiniteVar.triple i j)] mid)
          (tail : LeftmostChain (associatedFiniteCFG 𝒞 hShort) mid (u.map Symbol.terminal))
          (hv' : mid = a.map Symbol.terminal) (hu' : u = a),
          tripleDerivToLeftmostChain 𝒞 hShort (hu'.symm ▸ TripleDeriv.pop a hp) =
            .cons hstep tail := by
        intro a hp mid hstep tail hv' hu'
        subst hv'; subst hu'
        dsimp only [tripleDerivToLeftmostChain]
        rw [leftmostChain_map_terminal_eq_nil tail]
      exact haux h1.choose h1.choose_spec.1 unc.mid unc.step unc.tail hv hu
    · have hkeep : 𝒞.trans.keepC i h2.choose_spec.choose h2.choose ≠ 0 :=
        h2.choose_spec.choose_spec.1
      have hv : unc.mid = h2.choose.map Symbol.terminal ++
          [Symbol.nonterminal (FiniteVar.triple h2.choose_spec.choose j)] :=
        h2.choose_spec.choose_spec.2
      have haux : ∀ (a : List α) (m : Fin n) (hk : 𝒞.trans.keepC i m a ≠ 0)
          (mid : List (Symbol α (FiniteVar n)))
          (hstep : LeftmostStep (associatedFiniteCFG 𝒞 hShort)
            [Symbol.nonterminal (FiniteVar.triple i j)] mid)
          (tail : LeftmostChain (associatedFiniteCFG 𝒞 hShort) mid (u.map Symbol.terminal))
          (hv' : mid = a.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m j)]),
          let res := LeftmostChain.appendEquiv (G := associatedFiniteCFG 𝒞 hShort)
            (a.map Symbol.terminal) [Symbol.nonterminal (FiniteVar.triple m j)] u (hv' ▸ tail)
          ∀ (hsub : res.right.len ≤ b) (hcat : a ++ res.w₂ = u),
            tripleDerivToLeftmostChain 𝒞 hShort
              (hcat ▸ TripleDeriv.keep a m hk
                (leftmostChainToTripleDerivAux 𝒞 hShort b res.right hsub)) =
            .cons hstep tail := by
        intro a m hk mid hstep tail hv'
        subst hv'
        intro res hsub hcat
        have hih := toLeftmostChain_leftmostChainToTripleDerivAux 𝒞 hShort b res.right hsub
        have hleft := (LeftmostChain.appendEquiv (G := associatedFiniteCFG 𝒞 hShort)
          (a.map Symbol.terminal) [Symbol.nonterminal (FiniteVar.triple m j)] u).symm_apply_apply
          tail
        rw [LeftmostChain.appendEquiv_symm_apply] at hleft
        have hwa : a = res.w₁ := leftmostChain_map_terminal_eq res.left
        have hjoin : joinLeftmostChain hcat (.nil (a.map Symbol.terminal)) res.right = tail := by
          have h1' : ∀ {w₁ : List α} (hw : a = w₁)
              (d₁ : LeftmostChain (associatedFiniteCFG 𝒞 hShort)
                (a.map Symbol.terminal) (w₁.map Symbol.terminal))
              (hcat' : w₁ ++ res.w₂ = u),
              joinLeftmostChain hcat' d₁ res.right = tail →
              joinLeftmostChain ((congrArg (· ++ res.w₂) hw).trans hcat')
                (.nil (a.map Symbol.terminal)) res.right = tail := by
            intro w₁ hw d₁ hcat' heq
            subst hw
            rw [leftmostChain_map_terminal_eq_nil d₁] at heq
            exact heq
          exact h1' hwa res.left res.hcat hleft
        have hcast : ∀ {u' : List α} (hc : u' = u) (td : TripleDeriv 𝒞 i j u'),
            tripleDerivToLeftmostChain 𝒞 hShort (hc ▸ td) =
              (by rw [hc] : u'.map Symbol.terminal = u.map Symbol.terminal) ▸
                tripleDerivToLeftmostChain 𝒞 hShort td := by
          intro u' hc td; subst hc; rfl
        rw [hcast hcat]
        dsimp only [tripleDerivToLeftmostChain]
        rw [hih]
        have hcons_cast : ∀ {u' : List α} (hc : u' = u)
            (x : LeftmostChain (associatedFiniteCFG 𝒞 hShort)
              (a.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m j)])
              (u'.map Symbol.terminal))
            (hstep0 : LeftmostStep (associatedFiniteCFG 𝒞 hShort)
              [Symbol.nonterminal (FiniteVar.triple i j)]
              (a.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m j)])),
            ((by rw [hc] : u'.map Symbol.terminal = u.map Symbol.terminal) ▸
              LeftmostChain.cons hstep0 x) =
              LeftmostChain.cons hstep0
                ((by rw [hc] : u'.map Symbol.terminal = u.map Symbol.terminal) ▸ x) := by
          intro u' hc x hstep0; subst hc; rfl
        rw [hcons_cast hcat]
        congr 1
        have hcast_eq : ∀ {u' : List α} (hcu : a ++ res.w₂ = u'),
            ((by rw [hcu] : (a ++ res.w₂).map Symbol.terminal = u'.map Symbol.terminal) ▸
              joinLeftmostChain rfl (.nil (a.map Symbol.terminal)) res.right) =
            joinLeftmostChain hcu (.nil (a.map Symbol.terminal)) res.right := by
          intro u' hcu; subst hcu; rfl
        exact (hcast_eq hcat).trans hjoin
      exact haux h2.choose h2.choose_spec.choose hkeep unc.mid unc.step unc.tail hv _ _
    · generalize_proofs h3
      have hpush : 𝒞.trans.pushA i h3.choose_spec.choose h3.choose ≠ 0 :=
        h3.choose_spec.choose_spec.choose_spec.1
      have hv : unc.mid = h3.choose.map Symbol.terminal ++
          ([Symbol.nonterminal (FiniteVar.triple h3.choose_spec.choose
              h3.choose_spec.choose_spec.choose)] ++
            [Symbol.nonterminal (FiniteVar.triple h3.choose_spec.choose_spec.choose j)]) :=
        h3.choose_spec.choose_spec.choose_spec.2
      have haux : ∀ (a : List α) (m₁ m₂ : Fin n) (hp : 𝒞.trans.pushA i m₁ a ≠ 0)
          (mid : List (Symbol α (FiniteVar n)))
          (hstep : LeftmostStep (associatedFiniteCFG 𝒞 hShort)
            [Symbol.nonterminal (FiniteVar.triple i j)] mid)
          (tail : LeftmostChain (associatedFiniteCFG 𝒞 hShort) mid (u.map Symbol.terminal))
          (hv' : mid = a.map Symbol.terminal ++
            ([Symbol.nonterminal (FiniteVar.triple m₁ m₂)] ++
              [Symbol.nonterminal (FiniteVar.triple m₂ j)])),
          let res1 := LeftmostChain.appendEquiv (G := associatedFiniteCFG 𝒞 hShort)
            (a.map Symbol.terminal)
            ([Symbol.nonterminal (FiniteVar.triple m₁ m₂)] ++
              [Symbol.nonterminal (FiniteVar.triple m₂ j)])
            u (hv' ▸ tail)
          let res2 := LeftmostChain.appendEquiv (G := associatedFiniteCFG 𝒞 hShort)
            [Symbol.nonterminal (FiniteVar.triple m₁ m₂)]
            [Symbol.nonterminal (FiniteVar.triple m₂ j)] res1.w₂ res1.right
          ∀ (hsub1 : res2.left.len ≤ b) (hsub2 : res2.right.len ≤ b)
            (hcat : a ++ res2.w₁ ++ res2.w₂ = u),
            tripleDerivToLeftmostChain 𝒞 hShort
              (hcat ▸ TripleDeriv.push a m₁ m₂ hp
                (leftmostChainToTripleDerivAux 𝒞 hShort b res2.left hsub1)
                (leftmostChainToTripleDerivAux 𝒞 hShort b res2.right hsub2)) =
            .cons hstep tail := by
        intro a m₁ m₂ hp mid hstep tail hv'
        subst hv'
        intro res1 res2 hsub1 hsub2 hcat
        have hih1 := toLeftmostChain_leftmostChainToTripleDerivAux 𝒞 hShort b res2.left hsub1
        have hih2 := toLeftmostChain_leftmostChainToTripleDerivAux 𝒞 hShort b res2.right hsub2
        have hleft1 := (LeftmostChain.appendEquiv (G := associatedFiniteCFG 𝒞 hShort)
          (a.map Symbol.terminal)
          ([Symbol.nonterminal (FiniteVar.triple m₁ m₂)] ++
            [Symbol.nonterminal (FiniteVar.triple m₂ j)])
          u).symm_apply_apply tail
        have hleft2 := (LeftmostChain.appendEquiv (G := associatedFiniteCFG 𝒞 hShort)
          [Symbol.nonterminal (FiniteVar.triple m₁ m₂)]
          [Symbol.nonterminal (FiniteVar.triple m₂ j)] res1.w₂).symm_apply_apply res1.right
        rw [LeftmostChain.appendEquiv_symm_apply] at hleft1 hleft2
        have hwa : a = res1.w₁ := leftmostChain_map_terminal_eq res1.left
        have hcast : ∀ {u' : List α} (hc : u' = u) (td : TripleDeriv 𝒞 i j u'),
            tripleDerivToLeftmostChain 𝒞 hShort (hc ▸ td) =
              (by rw [hc] : u'.map Symbol.terminal = u.map Symbol.terminal) ▸
                tripleDerivToLeftmostChain 𝒞 hShort td := by
          intro u' hc td; subst hc; rfl
        rw [hcast hcat]
        dsimp only [tripleDerivToLeftmostChain]
        rw [hih1, hih2]
        have hcons_cast : ∀ {u' : List α} (hc : u' = u)
            (x : LeftmostChain (associatedFiniteCFG 𝒞 hShort)
              (a.map Symbol.terminal ++
                ([Symbol.nonterminal (FiniteVar.triple m₁ m₂)] ++
                  [Symbol.nonterminal (FiniteVar.triple m₂ j)]))
              (u'.map Symbol.terminal))
            (hstep0 : LeftmostStep (associatedFiniteCFG 𝒞 hShort)
              [Symbol.nonterminal (FiniteVar.triple i j)]
              (a.map Symbol.terminal ++
                ([Symbol.nonterminal (FiniteVar.triple m₁ m₂)] ++
                  [Symbol.nonterminal (FiniteVar.triple m₂ j)]))),
            ((by rw [hc] : u'.map Symbol.terminal = u.map Symbol.terminal) ▸
              LeftmostChain.cons hstep0 x) =
              LeftmostChain.cons hstep0
                ((by rw [hc] : u'.map Symbol.terminal = u.map Symbol.terminal) ▸ x) := by
          intro u' hc x hstep0; subst hc; rfl
        rw [hcons_cast hcat]
        congr 1
        have h12 : ∀ (w12 : List α) (hw12 : res2.w₁ ++ res2.w₂ = w12)
            (x : LeftmostChain (associatedFiniteCFG 𝒞 hShort)
              ([Symbol.nonterminal (FiniteVar.triple m₁ m₂)] ++
                [Symbol.nonterminal (FiniteVar.triple m₂ j)])
              (w12.map Symbol.terminal))
            (hx : joinLeftmostChain hw12 res2.left res2.right = x)
            (hcat1 : res1.w₁ ++ w12 = u)
            (hd' : joinLeftmostChain hcat1 res1.left x = tail),
            ((by rw [hcat] :
              (a ++ res2.w₁ ++ res2.w₂).map Symbol.terminal = u.map Symbol.terminal) ▸
              joinLeftmostChain (List.append_assoc a res2.w₁ res2.w₂).symm
                (.nil (a.map Symbol.terminal))
                (joinLeftmostChain rfl res2.left res2.right)) = tail := by
          intro w12 hw12 x hx hcat1 hd'
          subst hw12; subst hx
          have h1' : ∀ {w₁ : List α} (hw : a = w₁)
              (d₁ : LeftmostChain (associatedFiniteCFG 𝒞 hShort)
                (a.map Symbol.terminal) (w₁.map Symbol.terminal))
              (hcat1' : w₁ ++ (res2.w₁ ++ res2.w₂) = u)
              (hd'' : joinLeftmostChain hcat1' d₁
                (joinLeftmostChain rfl res2.left res2.right) = tail),
              ((by rw [hcat] :
                (a ++ res2.w₁ ++ res2.w₂).map Symbol.terminal = u.map Symbol.terminal) ▸
                joinLeftmostChain (List.append_assoc a res2.w₁ res2.w₂).symm
                  (.nil (a.map Symbol.terminal))
                  (joinLeftmostChain rfl res2.left res2.right)) = tail := by
            intro w₁ hw d₁ hcat1' hd''
            subst hw
            rw [leftmostChain_map_terminal_eq_nil d₁] at hd''
            rw [← hd'']
            have hcast_eq : ∀ {u' : List α} (hcu : a ++ res2.w₁ ++ res2.w₂ = u')
                (hcu' : a ++ (res2.w₁ ++ res2.w₂) = u'),
                ((by rw [hcu] :
                  (a ++ res2.w₁ ++ res2.w₂).map Symbol.terminal = u'.map Symbol.terminal) ▸
                  joinLeftmostChain (List.append_assoc a res2.w₁ res2.w₂).symm
                    (.nil (a.map Symbol.terminal))
                    (joinLeftmostChain rfl res2.left res2.right)) =
                joinLeftmostChain hcu' (.nil (a.map Symbol.terminal))
                  (joinLeftmostChain rfl res2.left res2.right) := by
              intro u' hcu hcu'; subst hcu; rfl
            exact hcast_eq hcat hcat1'
          exact h1' hwa res1.left hcat1 hd'
        exact h12 res1.w₂ res2.hcat res1.right hleft2 res1.hcat hleft1
      exact haux h3.choose h3.choose_spec.choose h3.choose_spec.choose_spec.choose hpush
        unc.mid unc.step unc.tail hv _ _ _

private noncomputable def tripleDerivEquivLeftmostChain
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (hShort : S' ⊆ ShortSeries S α)
    (i j : Fin n) (u : List α) :
    TripleDeriv 𝒞 i j u ≃
      LeftmostChain (associatedFiniteCFG 𝒞 hShort)
        [Symbol.nonterminal (FiniteVar.triple i j)] (u.map Symbol.terminal) where
  toFun d := tripleDerivToLeftmostChain 𝒞 hShort d
  invFun d := leftmostChainToTripleDerivAux 𝒞 hShort d.len d (le_refl _)
  left_inv d := leftmostChainToTripleDerivAux_toLeftmostChain 𝒞 hShort d _ (le_refl _)
  right_inv d := toLeftmostChain_leftmostChainToTripleDerivAux 𝒞 hShort d.len d (le_refl _)

private theorem tripleDerivToLeftmostChain_symm
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (hShort : S' ⊆ ShortSeries S α)
    (i j : Fin n) (u : List α)
    (d : LeftmostChain (associatedFiniteCFG 𝒞 hShort)
      [Symbol.nonterminal (FiniteVar.triple i j)] (u.map Symbol.terminal)) :
    tripleDerivToLeftmostChain 𝒞 hShort
      ((tripleDerivEquivLeftmostChain 𝒞 hShort i j u).symm d) = d :=
  (tripleDerivEquivLeftmostChain 𝒞 hShort i j u).right_inv d

private theorem startRule_of_leftmostStep
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (hShort : S' ⊆ ShortSeries S α)
    {mid : List (Symbol α (FiniteVar n))}
    (hstep : LeftmostStep (associatedFiniteCFG 𝒞 hShort)
      [Symbol.nonterminal (associatedFiniteCFG 𝒞 hShort).initial] mid) :
    ∃ m₁ m₂ a b, 𝒞.initVec m₁ a * 𝒞.finalVec m₂ b ≠ 0 ∧
      mid = (a.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m₁ m₂)]) ++
        b.map Symbol.terminal := by
  rcases leftmostStep_iff.mp hstep with ⟨r, hr, pre, suf, hu, hv⟩
  have hu' : ([] : List α).map Symbol.terminal ++
        [Symbol.nonterminal (FiniteVar.x0 (n := n))] ++ [] =
      pre.map Symbol.terminal ++ [Symbol.nonterminal r.input] ++ suf := by
    rw [List.map_nil, List.nil_append, List.append_nil]; exact hu
  rcases terminal_nonterminal_split_unique hu' with ⟨rfl, hinp, rfl⟩
  rw [List.map_nil, List.nil_append, List.append_nil] at hv
  rcases (mem_associatedFiniteCFG_rules_iff 𝒞 hShort r).mp hr with
    ⟨m₁, m₂, a, b, hnz, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact ⟨m₁, m₂, a, b, hnz, by simpa [startRule] using hv⟩
  · cases hinp
  · cases hinp
  · cases hinp

private noncomputable def startFinDerivToLeftmostChain
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (hShort : S' ⊆ ShortSeries S α)
    (w : List α) (s : StartFinDeriv 𝒞 w) :
    LeftmostChain (associatedFiniteCFG 𝒞 hShort)
      [Symbol.nonterminal (associatedFiniteCFG 𝒞 hShort).initial] (w.map Symbol.terminal) :=
  have hmem : startRule s.a s.m₁ s.m₂ s.b ∈ (associatedFiniteCFG 𝒞 hShort).rules :=
    (mem_associatedFiniteCFG_rules_iff 𝒞 hShort _).mpr
      (Or.inl ⟨s.m₁, s.m₂, s.a, s.b, s.hinit, rfl⟩)
  have hstep : LeftmostStep (associatedFiniteCFG 𝒞 hShort)
      [Symbol.nonterminal (associatedFiniteCFG 𝒞 hShort).initial]
      ((s.a.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple s.m₁ s.m₂)]) ++
        s.b.map Symbol.terminal) :=
    leftmostStep_iff.mpr ⟨startRule s.a s.m₁ s.m₂ s.b, hmem, [], [], rfl, by
      change ((s.a.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple s.m₁ s.m₂)]) ++
          s.b.map Symbol.terminal) =
        ([] : List α).map Symbol.terminal ++ (startRule s.a s.m₁ s.m₂ s.b).output ++ []
      simp [startRule]⟩
  let d1 := joinLeftmostChain (G := associatedFiniteCFG 𝒞 hShort) rfl
    (.nil (s.a.map Symbol.terminal)) (tripleDerivToLeftmostChain 𝒞 hShort s.deriv)
  let d2 := joinLeftmostChain (G := associatedFiniteCFG 𝒞 hShort) s.hcat
    d1 (.nil (s.b.map Symbol.terminal))
  .cons hstep d2

private noncomputable def startFinDerivOfData
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (hShort : S' ⊆ ShortSeries S α)
    (w : List α) (m₁ m₂ : Fin n) (a b : List α)
    (hinit : 𝒞.initVec m₁ a * 𝒞.finalVec m₂ b ≠ 0)
    (tail : LeftmostChain (associatedFiniteCFG 𝒞 hShort)
      ((a.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m₁ m₂)]) ++
        b.map Symbol.terminal) (w.map Symbol.terminal)) : StartFinDeriv 𝒞 w :=
  let res1 := LeftmostChain.appendEquiv (G := associatedFiniteCFG 𝒞 hShort)
    (a.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m₁ m₂)])
    (b.map Symbol.terminal) w tail
  let res2 := LeftmostChain.appendEquiv (G := associatedFiniteCFG 𝒞 hShort)
    (a.map Symbol.terminal) [Symbol.nonterminal (FiniteVar.triple m₁ m₂)] res1.w₁ res1.left
  ⟨m₁, m₂, a, res2.w₂, b,
    (congrArg (· ++ b) ((congrArg (· ++ res2.w₂)
      (leftmostChain_map_terminal_eq res2.left)).trans res2.hcat)).trans
      ((congrArg (res1.w₁ ++ ·) (leftmostChain_map_terminal_eq res1.right)).trans res1.hcat),
    hinit, (tripleDerivEquivLeftmostChain 𝒞 hShort m₁ m₂ res2.w₂).symm res2.right⟩

private noncomputable def startFinDerivOfUncons
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (hShort : S' ⊆ ShortSeries S α)
    (w : List α) :
    LeftmostUncons (associatedFiniteCFG 𝒞 hShort)
      (associatedFiniteCFG 𝒞 hShort).initial w → StartFinDeriv 𝒞 w
  | ⟨_, step, tail⟩ =>
    let hv := startRule_of_leftmostStep 𝒞 hShort step
    startFinDerivOfData 𝒞 hShort w
      hv.choose hv.choose_spec.choose hv.choose_spec.choose_spec.choose
      hv.choose_spec.choose_spec.choose_spec.choose
      hv.choose_spec.choose_spec.choose_spec.choose_spec.1
      (hv.choose_spec.choose_spec.choose_spec.choose_spec.2 ▸ tail)

private theorem startFinDerivOfUncons_eq
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (hShort : S' ⊆ ShortSeries S α)
    (w : List α) {m₁ m₂ : Fin n} {a b : List α}
    (hinit : 𝒞.initVec m₁ a * 𝒞.finalVec m₂ b ≠ 0)
    (hstep : LeftmostStep (associatedFiniteCFG 𝒞 hShort)
      [Symbol.nonterminal (associatedFiniteCFG 𝒞 hShort).initial]
      ((a.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m₁ m₂)]) ++
        b.map Symbol.terminal))
    (tail : LeftmostChain (associatedFiniteCFG 𝒞 hShort)
      ((a.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m₁ m₂)]) ++
        b.map Symbol.terminal) (w.map Symbol.terminal)) :
    startFinDerivOfUncons 𝒞 hShort w ⟨_, hstep, tail⟩ =
      startFinDerivOfData 𝒞 hShort w m₁ m₂ a b hinit tail := by
  dsimp only [startFinDerivOfUncons]
  set hv := startRule_of_leftmostStep 𝒞 hShort hstep
  have hspec := hv.choose_spec.choose_spec.choose_spec.choose_spec.2
  have hrule_eq : startRule a m₁ m₂ b =
      startRule hv.choose_spec.choose_spec.choose
        hv.choose hv.choose_spec.choose
        hv.choose_spec.choose_spec.choose_spec.choose := by
    refine ContextFreeRule.ext rfl ?_
    simpa [startRule] using hspec
  rcases startRule_injective hrule_eq with ⟨ha, hm1, hm2, hb⟩
  have haux : ∀ (m₁' m₂' : Fin n) (a' b' : List α)
      (hinit' : 𝒞.initVec m₁' a' * 𝒞.finalVec m₂' b' ≠ 0)
      (heq : (a.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m₁ m₂)]) ++
          b.map Symbol.terminal =
        (a'.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m₁' m₂')]) ++
          b'.map Symbol.terminal),
      a = a' → m₁ = m₁' → m₂ = m₂' → b = b' →
      startFinDerivOfData 𝒞 hShort w m₁' m₂' a' b' hinit' (heq ▸ tail) =
        startFinDerivOfData 𝒞 hShort w m₁ m₂ a b hinit tail := by
    rintro _ _ _ _ _ _ rfl rfl rfl rfl; rfl
  exact haux hv.choose hv.choose_spec.choose hv.choose_spec.choose_spec.choose
    hv.choose_spec.choose_spec.choose_spec.choose
    hv.choose_spec.choose_spec.choose_spec.choose_spec.1 hspec ha hm1 hm2 hb

/-- Exact bijection between `StartFinDeriv 𝒞 w` and step-by-step leftmost derivations
`x_0 ⇒_L^* w` in Mathlib's `associatedFiniteCFG 𝒞 hShort` (`main.tex:980-989, 1001-1004`). -/
noncomputable def startFinDerivEquivLeftmostChain
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (hShort : S' ⊆ ShortSeries S α)
    (w : List α) :
    StartFinDeriv 𝒞 w ≃
      LeftmostChain (associatedFiniteCFG 𝒞 hShort)
        [Symbol.nonterminal (associatedFiniteCFG 𝒞 hShort).initial] (w.map Symbol.terminal) where
  toFun := startFinDerivToLeftmostChain 𝒞 hShort w
  invFun d :=
    startFinDerivOfUncons 𝒞 hShort w
      (LeftmostChain.unconsEquiv (G := associatedFiniteCFG 𝒞 hShort)
        (associatedFiniteCFG 𝒞 hShort).initial w d)
  left_inv s := by
    rcases s with ⟨m₁, m₂, a, u, b, hcat, hinit, td⟩
    dsimp only [startFinDerivToLeftmostChain]
    rw [LeftmostChain.unconsEquiv_cons, startFinDerivOfUncons_eq 𝒞 hShort w hinit]
    dsimp only [startFinDerivOfData]
    have hres1 : LeftmostChain.appendEquiv (G := associatedFiniteCFG 𝒞 hShort)
        (a.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m₁ m₂)])
        (b.map Symbol.terminal) w
        (joinLeftmostChain hcat
          (joinLeftmostChain rfl (.nil (a.map Symbol.terminal))
            (tripleDerivToLeftmostChain 𝒞 hShort td))
          (.nil (b.map Symbol.terminal))) =
        ⟨a ++ u, b, hcat,
          joinLeftmostChain rfl (.nil (a.map Symbol.terminal))
            (tripleDerivToLeftmostChain 𝒞 hShort td),
          .nil (b.map Symbol.terminal)⟩ :=
      LeftmostChain.appendEquiv_join hcat _ (.nil _)
    have hstep1 : ∀ (R1 : LeftmostSplit (associatedFiniteCFG 𝒞 hShort)
        (a.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m₁ m₂)])
        (b.map Symbol.terminal) w),
        R1 = ⟨a ++ u, b, hcat,
          joinLeftmostChain rfl (.nil (a.map Symbol.terminal))
            (tripleDerivToLeftmostChain 𝒞 hShort td),
          .nil (b.map Symbol.terminal)⟩ →
        let R2 := LeftmostChain.appendEquiv (G := associatedFiniteCFG 𝒞 hShort)
          (a.map Symbol.terminal) [Symbol.nonterminal (FiniteVar.triple m₁ m₂)] R1.w₁ R1.left
        ∀ (hc : a ++ R2.w₂ ++ b = w),
          StartFinDeriv.mk m₁ m₂ a R2.w₂ b hc hinit
            ((tripleDerivEquivLeftmostChain 𝒞 hShort m₁ m₂ R2.w₂).symm R2.right) =
          StartFinDeriv.mk m₁ m₂ a u b hcat hinit td := by
      intro R1 hR1
      subst hR1
      intro R2 hc
      have hres2 : R2 = ⟨a, u, rfl, .nil (a.map Symbol.terminal),
          tripleDerivToLeftmostChain 𝒞 hShort td⟩ :=
        LeftmostChain.appendEquiv_join rfl (.nil _) _
      have hstep2 : ∀ (S2 : LeftmostSplit (associatedFiniteCFG 𝒞 hShort)
          (a.map Symbol.terminal) [Symbol.nonterminal (FiniteVar.triple m₁ m₂)] (a ++ u)),
          S2 = ⟨a, u, rfl, .nil (a.map Symbol.terminal),
            tripleDerivToLeftmostChain 𝒞 hShort td⟩ →
          ∀ (hc' : a ++ S2.w₂ ++ b = w),
            StartFinDeriv.mk m₁ m₂ a S2.w₂ b hc' hinit
              ((tripleDerivEquivLeftmostChain 𝒞 hShort m₁ m₂ S2.w₂).symm S2.right) =
            StartFinDeriv.mk m₁ m₂ a u b hcat hinit td := by
        intro S2 hS2
        subst hS2
        intro hc'
        have htd := (tripleDerivEquivLeftmostChain 𝒞 hShort m₁ m₂ u).left_inv td
        change (tripleDerivEquivLeftmostChain 𝒞 hShort m₁ m₂ u).symm
          (tripleDerivToLeftmostChain 𝒞 hShort td) = td at htd
        rw [htd]
      exact hstep2 R2 hres2 hc
    exact hstep1 _ hres1 _
  right_inv d := by
    have hunc := (LeftmostChain.unconsEquiv (G := associatedFiniteCFG 𝒞 hShort)
      (associatedFiniteCFG 𝒞 hShort).initial w).symm_apply_apply d
    rw [LeftmostChain.unconsEquiv_symm_apply] at hunc
    set unc := LeftmostChain.unconsEquiv (G := associatedFiniteCFG 𝒞 hShort)
      (associatedFiniteCFG 𝒞 hShort).initial w d
    rw [← hunc]
    rcases unc with ⟨mid, hstep, tail⟩
    dsimp only
    rw [LeftmostChain.unconsEquiv_cons]
    rcases startRule_of_leftmostStep 𝒞 hShort hstep with ⟨m₁, m₂, a, b, hinit, rfl⟩
    rw [startFinDerivOfUncons_eq 𝒞 hShort w hinit]
    dsimp only [startFinDerivToLeftmostChain, startFinDerivOfData]
    congr 1
    set res1 := LeftmostChain.appendEquiv (G := associatedFiniteCFG 𝒞 hShort)
      (a.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m₁ m₂)])
      (b.map Symbol.terminal) w tail
    set res2 := LeftmostChain.appendEquiv (G := associatedFiniteCFG 𝒞 hShort)
      (a.map Symbol.terminal) [Symbol.nonterminal (FiniteVar.triple m₁ m₂)] res1.w₁ res1.left
    rw [tripleDerivToLeftmostChain_symm]
    have hleft1 := (LeftmostChain.appendEquiv (G := associatedFiniteCFG 𝒞 hShort)
      (a.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m₁ m₂)])
      (b.map Symbol.terminal) w).symm_apply_apply tail
    have hleft2 := (LeftmostChain.appendEquiv (G := associatedFiniteCFG 𝒞 hShort)
      (a.map Symbol.terminal) [Symbol.nonterminal (FiniteVar.triple m₁ m₂)]
      res1.w₁).symm_apply_apply res1.left
    rw [LeftmostChain.appendEquiv_symm_apply] at hleft1 hleft2
    have hwa : a = res2.w₁ := leftmostChain_map_terminal_eq res2.left
    have hwb : b = res1.w₂ := leftmostChain_map_terminal_eq res1.right
    have hstep1 : ∀ {w₁ : List α} (hw₁ : a = w₁)
        (d₁ : LeftmostChain (associatedFiniteCFG 𝒞 hShort)
          (a.map Symbol.terminal) (w₁.map Symbol.terminal))
        (hcat2 : w₁ ++ res2.w₂ = res1.w₁),
        joinLeftmostChain hcat2 d₁ res2.right = res1.left →
        joinLeftmostChain ((congrArg (· ++ res2.w₂) hw₁).trans hcat2)
          (.nil (a.map Symbol.terminal)) res2.right = res1.left := by
      intro w₁ hw₁ d₁ hcat2 heq'
      subst hw₁
      rw [leftmostChain_map_terminal_eq_nil d₁] at heq'
      exact heq'
    have h2eq := hstep1 hwa res2.left res2.hcat hleft2
    have hstep2 : ∀ {w₁ w₂ : List α} (hw₁ : a ++ res2.w₂ = w₁) (hw₂ : b = w₂)
        (d₁ : LeftmostChain (associatedFiniteCFG 𝒞 hShort)
          (a.map Symbol.terminal ++ [Symbol.nonterminal (FiniteVar.triple m₁ m₂)])
          (w₁.map Symbol.terminal))
        (d₂ : LeftmostChain (associatedFiniteCFG 𝒞 hShort)
          (b.map Symbol.terminal) (w₂.map Symbol.terminal))
        (hcat1 : w₁ ++ w₂ = w),
        joinLeftmostChain hw₁ (.nil (a.map Symbol.terminal)) res2.right = d₁ →
        joinLeftmostChain hcat1 d₁ d₂ = tail →
        ∀ (hcat0 : a ++ res2.w₂ ++ b = w),
          joinLeftmostChain hcat0
            (joinLeftmostChain rfl (.nil (a.map Symbol.terminal)) res2.right)
            (.nil (b.map Symbol.terminal)) = tail := by
      intro w₁ w₂ hw₁ hw₂ d₁ d₂ hcat1 hd1 hd2 hcat0
      subst hw₁; subst hw₂; subst hd1
      rw [leftmostChain_map_terminal_eq_nil d₂] at hd2
      exact hd2
    exact hstep2 ((congrArg (· ++ res2.w₂) hwa).trans res2.hcat) hwb
      res1.left res1.right res1.hcat h2eq hleft1 _

/-- Existence of a `StartFinDeriv` coincides with membership in Mathlib's
`(associatedFiniteCFG 𝒞 hShort).language`. -/
theorem nonempty_startFinDeriv_iff_mem_language
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (hShort : S' ⊆ ShortSeries S α)
    (w : List α) :
    Nonempty (StartFinDeriv 𝒞 w) ↔ w ∈ (associatedFiniteCFG 𝒞 hShort).language := by
  rw [← nonempty_leftmostChain_iff_mem_language]
  exact (startFinDerivEquivLeftmostChain 𝒞 hShort w).nonempty_congr

/-! ### Block-indexing and flattened state sequences for infinite derivations -/

/-- Cumulative starting index of block `m` when block `m` has size `1 + len m`. -/
def blockStartLen (len : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => blockStartLen len m + (1 + len m)

@[simp]
theorem blockStartLen_zero (len : ℕ → ℕ) : blockStartLen len 0 = 0 := by rfl

@[simp]
theorem blockStartLen_succ (len : ℕ → ℕ) (m : ℕ) :
    blockStartLen len (m + 1) = blockStartLen len m + (1 + len m) := by rfl

/-- `blockStartLen len` is strictly monotone. -/
theorem blockStartLen_strictMono (len : ℕ → ℕ) : StrictMono (blockStartLen len) := by
  refine strictMono_nat_of_lt_succ (fun m ↦ ?_)
  dsimp only [blockStartLen]; omega

/-- `m ≤ blockStartLen len m`. -/
theorem le_blockStartLen (len : ℕ → ℕ) (m : ℕ) : m ≤ blockStartLen len m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih => dsimp only [blockStartLen]; omega

/-- Pair `(m, r)` such that `t = blockStartLen len m + r` with `r < 1 + len m`. -/
def locOfBlock (len : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t + 1 =>
    let p := locOfBlock len t
    if p.2 + 1 < 1 + len p.1 then (p.1, p.2 + 1) else (p.1 + 1, 0)

/-- Exact invariant of `locOfBlock len t`: `r < 1 + len m` and `t = blockStartLen len m + r`. -/
theorem locOfBlock_spec (len : ℕ → ℕ) (t : ℕ) :
    (locOfBlock len t).2 < 1 + len (locOfBlock len t).1 ∧
      t = blockStartLen len (locOfBlock len t).1 + (locOfBlock len t).2 := by
  induction t with
  | zero =>
    dsimp only [locOfBlock, blockStartLen]
    exact ⟨by omega, rfl⟩
  | succ t ih =>
    dsimp only [locOfBlock]
    split_ifs with hlt
    · exact ⟨hlt, by dsimp only; omega⟩
    · refine ⟨by omega, ?_⟩
      dsimp only [blockStartLen]
      omega

/-- Exact evaluation `locOfBlock len (blockStartLen len m + r) = (m, r)` for `r < 1 + len m`. -/
theorem locOfBlock_add (len : ℕ → ℕ) (m r : ℕ) (hr : r < 1 + len m) :
    locOfBlock len (blockStartLen len m + r) = (m, r) := by
  have hspec := locOfBlock_spec len (blockStartLen len m + r)
  set m' := (locOfBlock len (blockStartLen len m + r)).1
  set r' := (locOfBlock len (blockStartLen len m + r)).2
  have hm : m' = m := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : blockStartLen len (m' + 1) ≤ blockStartLen len m :=
        (blockStartLen_strictMono len).monotone (by omega)
      dsimp only [blockStartLen] at h1
      omega
    · have h1 : blockStartLen len (m + 1) ≤ blockStartLen len m' :=
        (blockStartLen_strictMono len).monotone (by omega)
      dsimp only [blockStartLen] at h1
      omega
  have hr' : r' = r := by rw [hm] at hspec; omega
  exact Prod.ext hm hr'

/-- Flattened sequence `i_0, i_1^1, ..., i_1^{t_1}, i_1, i_2^1, ..., i_2^{t_2}, i_2, ...`
from `states : ℕ → Fin n` (`m ↦ i_m`) and `blocks : ℕ → List (Fin n)`
(`m ↦ [i_{m+1}^1, ..., i_{m+1}^{t_{m+1}}]`) (`main.tex:1020-1023`). -/
def flattenStateSeq (states : ℕ → Fin n) (blocks : ℕ → List (Fin n)) (t : ℕ) : Fin n :=
  let len := fun m ↦ (blocks m).length
  let p := locOfBlock len t
  if h : p.2 = 0 then states p.1
  else (blocks p.1)[p.2 - 1]'(by
    have hlt := (locOfBlock_spec len t).1
    dsimp only [p, len] at h hlt ⊢
    omega)

/-- Value of `flattenStateSeq` at the head of block `m`. -/
theorem flattenStateSeq_head (states : ℕ → Fin n) (blocks : ℕ → List (Fin n)) (m : ℕ) :
    flattenStateSeq states blocks (blockStartLen (fun k ↦ (blocks k).length) m) = states m := by
  unfold flattenStateSeq
  have hloc : locOfBlock (fun k ↦ (blocks k).length)
      (blockStartLen (fun k ↦ (blocks k).length) m) = (m, 0) := by
    simpa using locOfBlock_add (fun k ↦ (blocks k).length) m 0 (by omega)
  simp [hloc]

/-- Value of `flattenStateSeq` at entry `k < (blocks m).length` inside block `m`. -/
theorem flattenStateSeq_block (states : ℕ → Fin n) (blocks : ℕ → List (Fin n))
    (m k : ℕ) (hk : k < (blocks m).length) :
    flattenStateSeq states blocks
        (blockStartLen (fun j ↦ (blocks j).length) m + (k + 1)) =
      (blocks m)[k]'hk := by
  unfold flattenStateSeq
  have hloc : locOfBlock (fun j ↦ (blocks j).length)
      (blockStartLen (fun j ↦ (blocks j).length) m + (k + 1)) = (m, k + 1) :=
    locOfBlock_add (fun j ↦ (blocks j).length) m (k + 1) (by omega)
  have hne : (locOfBlock (fun j ↦ (blocks j).length)
      (blockStartLen (fun j ↦ (blocks j).length) m + (k + 1))).2 ≠ 0 := by
    rw [hloc]; simp
  simp only [hne, ↓reduceDIte]
  have h1 : (locOfBlock (fun j ↦ (blocks j).length)
      (blockStartLen (fun j ↦ (blocks j).length) m + (k + 1))).1 = m := by rw [hloc]
  have h2 : (locOfBlock (fun j ↦ (blocks j).length)
      (blockStartLen (fun j ↦ (blocks j).length) m + (k + 1))).2 - 1 = k := by rw [hloc]; simp
  generalize_proofs hp
  revert hp
  rw [h1, h2]
  intro _; rfl

/-! ### Infinite leftmost derivations: tagged `P_Z` vs. literal set `P_Z` -/

/-- A single `[i, p]`-rewriting step in the **tagged (disjoint-sum)** `P_Z` together with any
sub-derivation `α_{m+1} ⇒_L^* w_{m+1}` (`main.tex:992-998, 1008-1016`), keeping push-stay (Z2)
and keep (Z4) productions distinct. -/
inductive TaggedZStep (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (i : Fin n) : Type u
  | pushStay (a : List α) (next : Fin n) (hpush : 𝒞.trans.pushA i next a ≠ 0) :
      TaggedZStep 𝒞 i
  | pushReturn (a : List α) (m₁ next : Fin n) (hpush : 𝒞.trans.pushA i m₁ a ≠ 0)
      (u : List α) (d : TripleDeriv 𝒞 m₁ next u) :
      TaggedZStep 𝒞 i
  | keep (a : List α) (next : Fin n) (hkeep : 𝒞.trans.keepC i next a ≠ 0) :
      TaggedZStep 𝒞 i

/-- Target pair state `i_{m+1}` of a `TaggedZStep`. -/
def TaggedZStep.nextState {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n} {i : Fin n} :
    TaggedZStep 𝒞 i → Fin n
  | .pushStay _ next _ => next
  | .pushReturn _ _ next _ _ _ => next
  | .keep _ next _ => next

/-- Terminal word `w_{m+1}` generated by a `TaggedZStep` and its `TripleDeriv`. -/
def TaggedZStep.word {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n} {i : Fin n} :
    TaggedZStep 𝒞 i → List α
  | .pushStay a _ _ => a
  | .pushReturn a _ _ _ u _ => a ++ u
  | .keep a _ _ => a

/-- Sequence of first components of `X`-variables rewritten in a `TaggedZStep`
(`main.tex:1020-1021`). -/
def TaggedZStep.tripleStates {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n} {i : Fin n} :
    TaggedZStep 𝒞 i → List (Fin n)
  | .pushStay _ _ _ => []
  | .pushReturn _ _ _ _ _ d => d.states
  | .keep _ _ _ => []

section TaggedSimp
variable {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n} {i : Fin n}

@[simp] theorem TaggedZStep.nextState_pushStay (a : List α) (next : Fin n)
    (h : 𝒞.trans.pushA i next a ≠ 0) : (TaggedZStep.pushStay a next h).nextState = next := by rfl
@[simp] theorem TaggedZStep.nextState_pushReturn (a : List α) (m₁ next : Fin n)
    (h : 𝒞.trans.pushA i m₁ a ≠ 0) (u : List α) (d : TripleDeriv 𝒞 m₁ next u) :
    (TaggedZStep.pushReturn a m₁ next h u d).nextState = next := by rfl
@[simp] theorem TaggedZStep.nextState_keep (a : List α) (next : Fin n)
    (h : 𝒞.trans.keepC i next a ≠ 0) : (TaggedZStep.keep a next h).nextState = next := by rfl
@[simp] theorem TaggedZStep.word_pushStay (a : List α) (next : Fin n)
    (h : 𝒞.trans.pushA i next a ≠ 0) : (TaggedZStep.pushStay a next h).word = a := by rfl
@[simp] theorem TaggedZStep.word_pushReturn (a : List α) (m₁ next : Fin n)
    (h : 𝒞.trans.pushA i m₁ a ≠ 0) (u : List α) (d : TripleDeriv 𝒞 m₁ next u) :
    (TaggedZStep.pushReturn a m₁ next h u d).word = a ++ u := by rfl
@[simp] theorem TaggedZStep.word_keep (a : List α) (next : Fin n)
    (h : 𝒞.trans.keepC i next a ≠ 0) : (TaggedZStep.keep a next h).word = a := by rfl
@[simp] theorem TaggedZStep.tripleStates_pushStay (a : List α) (next : Fin n)
    (h : 𝒞.trans.pushA i next a ≠ 0) : (TaggedZStep.pushStay a next h).tripleStates = [] := by rfl
@[simp] theorem TaggedZStep.tripleStates_pushReturn (a : List α) (m₁ next : Fin n)
    (h : 𝒞.trans.pushA i m₁ a ≠ 0) (u : List α) (d : TripleDeriv 𝒞 m₁ next u) :
    (TaggedZStep.pushReturn a m₁ next h u d).tripleStates = d.states := by rfl
@[simp] theorem TaggedZStep.tripleStates_keep (a : List α) (next : Fin n)
    (h : 𝒞.trans.keepC i next a ≠ 0) : (TaggedZStep.keep a next h).tripleStates = [] := by rfl

end TaggedSimp

/-- A single `[i, p]`-rewriting step in the **literal set** `P_Z` (`main.tex:992-998`), where
`[i, p] → a [m, p]` is a single production whenever `(a_{im}, a) ≠ 0 ∨ (c_{im}, a) ≠ 0`. -/
inductive SetZStep (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (i : Fin n) : Type u
  | pairStay (a : List α) (next : Fin n)
      (hstay : 𝒞.trans.pushA i next a ≠ 0 ∨ 𝒞.trans.keepC i next a ≠ 0) :
      SetZStep 𝒞 i
  | pairPush (a : List α) (m₁ next : Fin n) (hpush : 𝒞.trans.pushA i m₁ a ≠ 0)
      (u : List α) (d : TripleDeriv 𝒞 m₁ next u) :
      SetZStep 𝒞 i

/-- Target pair state `i_{m+1}` of a `SetZStep`. -/
def SetZStep.nextState {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n} {i : Fin n} :
    SetZStep 𝒞 i → Fin n
  | .pairStay _ next _ => next
  | .pairPush _ _ next _ _ _ => next

/-- Terminal word `w_{m+1}` generated by a `SetZStep` and its `TripleDeriv`. -/
def SetZStep.word {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n} {i : Fin n} :
    SetZStep 𝒞 i → List α
  | .pairStay a _ _ => a
  | .pairPush a _ _ _ u _ => a ++ u

/-- Sequence of first components of `X`-variables rewritten in a `SetZStep`
(`main.tex:1020-1021`). -/
def SetZStep.tripleStates {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n} {i : Fin n} :
    SetZStep 𝒞 i → List (Fin n)
  | .pairStay _ _ _ => []
  | .pairPush _ _ _ _ _ d => d.states

section SetZStepSimp
variable {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n} {i : Fin n}

@[simp] theorem SetZStep.nextState_pairStay (a : List α) (next : Fin n)
    (h : 𝒞.trans.pushA i next a ≠ 0 ∨ 𝒞.trans.keepC i next a ≠ 0) :
    (SetZStep.pairStay a next h).nextState = next := by rfl
@[simp] theorem SetZStep.nextState_pairPush (a : List α) (m₁ next : Fin n)
    (h : 𝒞.trans.pushA i m₁ a ≠ 0) (u : List α) (d : TripleDeriv 𝒞 m₁ next u) :
    (SetZStep.pairPush a m₁ next h u d).nextState = next := by rfl
@[simp] theorem SetZStep.word_pairStay (a : List α) (next : Fin n)
    (h : 𝒞.trans.pushA i next a ≠ 0 ∨ 𝒞.trans.keepC i next a ≠ 0) :
    (SetZStep.pairStay a next h).word = a := by rfl
@[simp] theorem SetZStep.word_pairPush (a : List α) (m₁ next : Fin n)
    (h : 𝒞.trans.pushA i m₁ a ≠ 0) (u : List α) (d : TripleDeriv 𝒞 m₁ next u) :
    (SetZStep.pairPush a m₁ next h u d).word = a ++ u := by rfl
@[simp] theorem SetZStep.tripleStates_pairStay (a : List α) (next : Fin n)
    (h : 𝒞.trans.pushA i next a ≠ 0 ∨ 𝒞.trans.keepC i next a ≠ 0) :
    (SetZStep.pairStay a next h).tripleStates = [] := by rfl
@[simp] theorem SetZStep.tripleStates_pairPush (a : List α) (m₁ next : Fin n)
    (h : 𝒞.trans.pushA i m₁ a ≠ 0) (u : List α) (d : TripleDeriv 𝒞 m₁ next u) :
    (SetZStep.pairPush a m₁ next h u d).tripleStates = d.states := by rfl

end SetZStepSimp

/-- Forgetful projection from tagged `P_Z` steps to literal set `P_Z` steps. -/
def TaggedZStep.toSetZStep {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n} {i : Fin n} :
    TaggedZStep 𝒞 i → SetZStep 𝒞 i
  | .pushStay a next hpush => .pairStay a next (Or.inl hpush)
  | .pushReturn a m₁ next hpush u d => .pairPush a m₁ next hpush u d
  | .keep a next hkeep => .pairStay a next (Or.inr hkeep)

@[simp] theorem TaggedZStep.toSetZStep_nextState
    {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n} {i : Fin n} (s : TaggedZStep 𝒞 i) :
    s.toSetZStep.nextState = s.nextState := by cases s <;> rfl
@[simp] theorem TaggedZStep.toSetZStep_word
    {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n} {i : Fin n} (s : TaggedZStep 𝒞 i) :
    s.toSetZStep.word = s.word := by cases s <;> rfl
@[simp] theorem TaggedZStep.toSetZStep_tripleStates
    {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n} {i : Fin n} (s : TaggedZStep 𝒞 i) :
    s.toSetZStep.tripleStates = s.tripleStates := by cases s <;> rfl

/-- An infinite leftmost derivation starting from `[i, p]` in tagged `P_Z`
(`main.tex:1008-1024`). -/
structure TaggedInfDerivFrom (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n)
    (i : Fin n) (w : Cslib.ωSequence α) where
  /-- Sequence of pair states `m ↦ i_m`. -/
  states : ℕ → Fin n
  /-- Starting pair state `i_0 = i`. -/
  states_zero : states 0 = i
  /-- Step `m` rewriting `[i_m, p]` via tagged `P_Z` and deriving its finite variables. -/
  steps : (m : ℕ) → TaggedZStep 𝒞 (states m)
  /-- State transition compatibility `(steps m).nextState = states (m + 1)`. -/
  steps_next : ∀ m, (steps m).nextState = states (m + 1)
  /-- Word factorization `w_1 w_2 ... = w`. -/
  hfac : IsOmegaFactorization (fun m ↦ (steps m).word) w
  /-- Büchi condition `i_0, i_1^1, ..., i_1^{t_1}, i_1, ... ∈ P_k` (`main.tex:1022-1023`). -/
  hbuchi : InfOftenLt 𝒞.repeatedCount (flattenStateSeq states (fun m ↦ (steps m).tripleStates))

/-- An infinite leftmost derivation `π_k : z_0 ⇒_L^{ω, k} w` in **tagged** `P_Z`
(`main.tex:1005-1024`). -/
structure TaggedInfLeftmostDeriv (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n)
    (w : Cslib.ωSequence α) where
  /-- Initial pair state `i_0` chosen by `z_0 → a_0 [i_0, p]`. -/
  initState : Fin n
  /-- Initial short word `a_0 = w_0`. -/
  initWord : List α
  /-- Nonzero initial weight `(I_{i_0}, a_0) ≠ 0` (`main.tex:990`). -/
  hinit : 𝒞.initVec initState initWord ≠ 0
  /-- Sequence of pair states `m ↦ i_m`. -/
  states : ℕ → Fin n
  /-- Starting pair state `states 0 = initState`. -/
  states_zero : states 0 = initState
  /-- Step `m` rewriting `[i_m, p]` via tagged `P_Z`. -/
  steps : (m : ℕ) → TaggedZStep 𝒞 (states m)
  /-- State transition compatibility `(steps m).nextState = states (m + 1)`. -/
  steps_next : ∀ m, (steps m).nextState = states (m + 1)
  /-- Word factorization `w_0 w_1 w_2 ... = w` (`main.tex:1016`). -/
  hfac : IsOmegaFactorization (seqCons initWord (fun m ↦ (steps m).word)) w
  /-- Büchi condition `i_0, i_1^1, ..., i_1^{t_1}, i_1, ... ∈ P_k` (`main.tex:1022-1023`). -/
  hbuchi : InfOftenLt 𝒞.repeatedCount (flattenStateSeq states (fun m ↦ (steps m).tripleStates))

/-- An infinite leftmost derivation `π_k : z_0 ⇒_L^{ω, k} w` in **literal set** `P_Z`
(`main.tex:990-998, 1005-1024`). -/
structure SetInfLeftmostDeriv (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n)
    (w : Cslib.ωSequence α) where
  /-- Initial pair state `i_0` chosen by `z_0 → a_0 [i_0, p]`. -/
  initState : Fin n
  /-- Initial short word `a_0 = w_0`. -/
  initWord : List α
  /-- Nonzero initial weight `(I_{i_0}, a_0) ≠ 0` (`main.tex:990`). -/
  hinit : 𝒞.initVec initState initWord ≠ 0
  /-- Sequence of pair states `m ↦ i_m`. -/
  states : ℕ → Fin n
  /-- Starting pair state `states 0 = initState`. -/
  states_zero : states 0 = initState
  /-- Step `m` rewriting `[i_m, p]` via literal set `P_Z`. -/
  steps : (m : ℕ) → SetZStep 𝒞 (states m)
  /-- State transition compatibility `(steps m).nextState = states (m + 1)`. -/
  steps_next : ∀ m, (steps m).nextState = states (m + 1)
  /-- Word factorization `w_0 w_1 w_2 ... = w` (`main.tex:1016`). -/
  hfac : IsOmegaFactorization (seqCons initWord (fun m ↦ (steps m).word)) w
  /-- Büchi condition `i_0, i_1^1, ..., i_1^{t_1}, i_1, ... ∈ P_k` (`main.tex:1022-1023`). -/
  hbuchi : InfOftenLt 𝒞.repeatedCount (flattenStateSeq states (fun m ↦ (steps m).tripleStates))

/-- The language pair `L(G_k) = ({w ∈ α^* | x_0 ⇒_L^* w}, {w ∈ α^ω | π : z_0 ⇒_L^{ω, k} w})`
of the associated mixed context-free grammar `G_k` under literal set `P_X, P_Z`
(`main.tex:1025-1028`). -/
noncomputable def mixedCFGLanguage (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n)
    (hShort : S' ⊆ ShortSeries S α) : Language α × Cslib.ωLanguage α :=
  ((associatedFiniteCFG 𝒞 hShort).language,
   Cslib.ωLanguage.ofSet {w : Cslib.ωSequence α | Nonempty (SetInfLeftmostDeriv 𝒞 w)})

/-- Expansion of `mixedCFGLanguage`. -/
theorem mixedCFGLanguage_eq (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n)
    (hShort : S' ⊆ ShortSeries S α) :
    mixedCFGLanguage 𝒞 hShort = ((associatedFiniteCFG 𝒞 hShort).language,
      Cslib.ωLanguage.ofSet {w : Cslib.ωSequence α | Nonempty (SetInfLeftmostDeriv 𝒞 w)}) := by
  rfl

/-- Sharp disjoint-support condition ensuring push-stay (Z2) and keep (Z4) productions do not
collide in the literal set union `P_Z` (`main.tex:992-998`). -/
def DisjointPushKeep (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) : Prop :=
  ∀ (i m : Fin n) (a : List α), ¬ (𝒞.trans.pushA i m a ≠ 0 ∧ 𝒞.trans.keepC i m a ≠ 0)

/-- Characterization of `DisjointPushKeep`. -/
theorem disjointPushKeep_iff (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) :
    DisjointPushKeep 𝒞 ↔
      ∀ (i m : Fin n) (a : List α), ¬ (𝒞.trans.pushA i m a ≠ 0 ∧ 𝒞.trans.keepC i m a ≠ 0) := by
  rfl

private noncomputable def SetZStep.toTaggedZStep
    {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n} {i : Fin n} :
    SetZStep 𝒞 i → TaggedZStep 𝒞 i
  | .pairStay a next hstay => by
    classical
    exact if hp : 𝒞.trans.pushA i next a ≠ 0 then .pushStay a next hp
      else .keep a next (hstay.resolve_left hp)
  | .pairPush a m₁ next hpush u td => .pushReturn a m₁ next hpush u td

private theorem SetZStep.toTaggedZStep_props
    {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n} {i : Fin n} (s : SetZStep 𝒞 i) :
    s.toTaggedZStep.nextState = s.nextState ∧
      s.toTaggedZStep.word = s.word ∧
      s.toTaggedZStep.tripleStates = s.tripleStates := by
  classical
  cases s with
  | pairStay => dsimp only [SetZStep.toTaggedZStep]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  | pairPush => exact ⟨rfl, rfl, rfl⟩

private noncomputable def setToTagged {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {w : Cslib.ωSequence α} (d : SetInfLeftmostDeriv 𝒞 w) : TaggedInfLeftmostDeriv 𝒞 w :=
  have hword : (fun m ↦ (d.steps m).toTaggedZStep.word) = (fun m ↦ (d.steps m).word) :=
    funext (fun m ↦ (d.steps m).toTaggedZStep_props.2.1)
  have hts : (fun m ↦ (d.steps m).toTaggedZStep.tripleStates) =
      (fun m ↦ (d.steps m).tripleStates) :=
    funext (fun m ↦ (d.steps m).toTaggedZStep_props.2.2)
  ⟨d.initState, d.initWord, d.hinit, d.states, d.states_zero, fun m ↦ (d.steps m).toTaggedZStep,
    fun m ↦ ((d.steps m).toTaggedZStep_props.1).trans (d.steps_next m),
    hword ▸ d.hfac, hts ▸ d.hbuchi⟩

private def taggedToSet {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {w : Cslib.ωSequence α} (d : TaggedInfLeftmostDeriv 𝒞 w) : SetInfLeftmostDeriv 𝒞 w :=
  ⟨d.initState, d.initWord, d.hinit, d.states, d.states_zero, fun m ↦ (d.steps m).toSetZStep,
    fun m ↦ by simp [d.steps_next m], by simpa using d.hfac, by simpa using d.hbuchi⟩

/-- Unconditional existence equivalence between literal set-`P_Z` and tagged-`P_Z` infinite
leftmost derivations. -/
theorem nonempty_setInfLeftmostDeriv_iff_tagged
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (w : Cslib.ωSequence α) :
    Nonempty (SetInfLeftmostDeriv 𝒞 w) ↔ Nonempty (TaggedInfLeftmostDeriv 𝒞 w) :=
  ⟨fun ⟨d⟩ ↦ ⟨setToTagged d⟩, fun ⟨d⟩ ↦ ⟨taggedToSet d⟩⟩

/-- Exact bijection between tagged and literal set-`P_Z` infinite leftmost derivations whenever
`DisjointPushKeep 𝒞` holds. -/
noncomputable def taggedInfLeftmostDerivEquivSet
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (hdisj : DisjointPushKeep 𝒞)
    (w : Cslib.ωSequence α) :
    TaggedInfLeftmostDeriv 𝒞 w ≃ SetInfLeftmostDeriv 𝒞 w where
  toFun := taggedToSet
  invFun := setToTagged
  left_inv d := by
    classical
    rcases d with ⟨i₀, a₀, hinit, st, hst0, steps, hnext, hfac, hbuchi⟩
    dsimp only [taggedToSet, setToTagged]; congr 1; funext m
    cases hs : steps m with
    | pushStay a next hpush => simp [TaggedZStep.toSetZStep, SetZStep.toTaggedZStep, hpush]
    | pushReturn => simp [TaggedZStep.toSetZStep, SetZStep.toTaggedZStep]
    | keep a next hkeep =>
      have hnp : ¬ 𝒞.trans.pushA (st m) next a ≠ 0 := fun hp ↦ hdisj (st m) next a ⟨hp, hkeep⟩
      simp [TaggedZStep.toSetZStep, SetZStep.toTaggedZStep, hnp]
  right_inv d := by
    classical
    rcases d with ⟨i₀, a₀, hinit, st, hst0, steps, hnext, hfac, hbuchi⟩
    dsimp only [taggedToSet, setToTagged]; congr 1; funext m
    cases hs : steps m with
    | pairStay => dsimp only [SetZStep.toTaggedZStep]; split_ifs <;> rfl
    | pairPush => rfl

end AssociatedGrammar

end Papers.arxiv_1701_08703
