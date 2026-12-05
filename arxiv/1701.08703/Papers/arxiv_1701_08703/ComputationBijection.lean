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

public import Papers.arxiv_1701_08703.MixedGrammar

import Mathlib.Tactic.Linarith

/-!
# Finite Computations of `ω`-roc Automata and Exact Bijection with Leftmost Derivations

This module formalizes finite runs and finite accepting computations of weighted `ω`-restricted
one-counter automata (`main.tex:1060-1154`) and establishes exact bijections with leftmost
derivations in the associated finite context-free grammar `P_X`.

## Main definitions

- `TripleRun`: a finite roc-automaton run from `(i, p)` to `(j, ε)` consuming a finite word `u`.
- `TripleRun.visitedStates`: sequence of source states visited along a `TripleRun`.
- `FiniteComputation`: a finite accepting computation of `𝒞` consuming `w ∈ α^*`.

## Main results

- `tripleRunEquivTripleDeriv`: exact bijection `TripleRun 𝒞 i j u ≃ TripleDeriv 𝒞 i j u`.
- `tripleRunEquivTripleDeriv_visitedStates`: `tripleRunEquivTripleDeriv` preserves visited source
  states (`(tripleRunEquivTripleDeriv 𝒞 i j u r).states = r.visitedStates`).
- `finiteComputationEquivStartFinDeriv`: exact bijection
  `FiniteComputation 𝒞 w ≃ StartFinDeriv 𝒞 w`.
-/

public section

namespace Papers.arxiv_1701_08703

universe u w

section FiniteComputations

variable {S : Type w} [Semiring S] {α : Type u}
  {S' : Set (FormalPowerSeries S α)} {n : ℕ}

/-! ### Finite roc-automaton runs and accepting computations -/

/-- A finite run of an `ω`-roc automaton `𝒞` from configuration `(i, p)` (height `1`) to
configuration `(j, ε)` (height `0`) consuming finite word `u : List α`. -/
structure TripleRun (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n)
    (i j : Fin n) (u : List α) where
  /-- Number of interior configurations (`len + 1` transition steps total). -/
  len : ℕ
  /-- Interior counter heights `c_1, ..., c_{len}` (`c_0 = 1`, `c_{len + 1} = 0`). -/
  heights : Fin len → ℕ
  /-- Interior control states `q_1, ..., q_{len}` (`q_0 = i`, `q_{len + 1} = j`). -/
  states : Fin len → Fin n
  /-- Finite words consumed at each of the `len + 1` transition steps. -/
  words : Fin (len + 1) → List α
  /-- Every step has nonzero transition weight in `𝒞.trans`. -/
  hstep : ∀ t : Fin (len + 1),
    𝒞.trans.toBlock (pathVertex 1 0 heights t.1) (pathVertex 1 0 heights (t.1 + 1))
      (pathVertex i j states t.1) (pathVertex i j states (t.1 + 1)) (words t) ≠ 0
  /-- Concatenation of step words equals `u`. -/
  hcat : (List.ofFn words).flatten = u

/-- Sequence of source states visited by the `len + 1` steps of a `TripleRun`. -/
def TripleRun.visitedStates {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i j : Fin n} {u : List α} (r : TripleRun 𝒞 i j u) : List (Fin n) :=
  List.ofFn (fun t : Fin (r.len + 1) ↦ pathVertex i j r.states t.1)

/-- Length of `TripleRun.visitedStates` is `r.len + 1`. -/
@[simp]
theorem TripleRun.length_visitedStates {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i j : Fin n} {u : List α} (r : TripleRun 𝒞 i j u) :
    r.visitedStates.length = r.len + 1 := by
  simp [TripleRun.visitedStates]

/-- Entry `k` of `TripleRun.visitedStates` is `pathVertex i j r.states k`. -/
theorem TripleRun.getElem_visitedStates {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i j : Fin n} {u : List α} (r : TripleRun 𝒞 i j u) {k : ℕ}
    (hk : k < r.visitedStates.length) :
    r.visitedStates[k]'hk = pathVertex i j r.states k := by
  simp only [TripleRun.visitedStates, List.getElem_ofFn]

/-- Extensionality for `TripleRun` from equal length, heights, states, and step words. -/
theorem TripleRun.eq_of_data {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i j : Fin n} {u : List α} {r₁ r₂ : TripleRun 𝒞 i j u}
    (hlen : r₁.len = r₂.len)
    (hh : ∀ t : Fin r₁.len, r₁.heights t = r₂.heights ⟨t.1, hlen ▸ t.2⟩)
    (hs : ∀ t : Fin r₁.len, r₁.states t = r₂.states ⟨t.1, hlen ▸ t.2⟩)
    (hw : ∀ t : Fin (r₁.len + 1), r₁.words t = r₂.words ⟨t.1, by omega⟩) :
    r₁ = r₂ := by
  rcases r₁ with ⟨l₁, h₁, s₁, w₁, hs₁, hc₁⟩
  rcases r₂ with ⟨l₂, h₂, s₂, w₂, hs₂, hc₂⟩
  dsimp only at hlen hh hs hw
  subst hlen
  have eh : h₁ = h₂ := funext hh
  have es : s₁ = s₂ := funext hs
  have ew : w₁ = w₂ := funext hw
  subst eh; subst es; subst ew; rfl

/-- Every interior counter height of a `TripleRun` is at least `1`. -/
theorem TripleRun.height_pos {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i j : Fin n} {u : List α} (r : TripleRun 𝒞 i j u) (t : Fin r.len) :
    1 ≤ r.heights t := by
  by_contra hlt
  have hz : r.heights t = 0 := by omega
  have hst := r.hstep ⟨t.1 + 1, by omega⟩
  rw [pathVertex_mid 1 0 r.heights t.2, hz] at hst
  exact hst (by simp)

/-- A finite accepting computation of `𝒞` on `w : List α` (`main.tex:1129-1136`): initial short
word `a`, finite run from `(m₁, p)` to `(m₂, ε)` on `u`, and final short word `b` with
`a ++ u ++ b = w` and `(I_{m₁}, a) * (P_{m₂}, b) ≠ 0`. -/
structure FiniteComputation (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n)
    (w : List α) where
  /-- Initial state `m₁`. -/
  m₁ : Fin n
  /-- Final state `m₂`. -/
  m₂ : Fin n
  /-- Initial word `a`. -/
  a : List α
  /-- Word `u` consumed by the roc run from `(m₁, p)` to `(m₂, ε)`. -/
  u : List α
  /-- Final word `b`. -/
  b : List α
  /-- Word decomposition `a ++ u ++ b = w`. -/
  hcat : a ++ u ++ b = w
  /-- Nonzero combined initial/final weight `(I_{m₁}, a) * (P_{m₂}, b) ≠ 0`. -/
  hinit : 𝒞.initVec m₁ a * 𝒞.finalVec m₂ b ≠ 0
  /-- Underlying roc run from `(m₁, p)` to `(m₂, ε)`. -/
  run : TripleRun 𝒞 m₁ m₂ u

/-! ### Exact bijection `TripleRun 𝒞 i j u ≃ TripleDeriv 𝒞 i j u` -/

private theorem TripleRun.step_height_bounds {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i j : Fin n} {u : List α} (r : TripleRun 𝒞 i j u) (t : Fin (r.len + 1)) :
    pathVertex 1 0 r.heights (t.1 + 1) ≤ pathVertex 1 0 r.heights t.1 + 1 ∧
      pathVertex 1 0 r.heights t.1 ≤ pathVertex 1 0 r.heights (t.1 + 1) + 1 := by
  have hst := r.hstep t
  constructor
  · by_contra hgt
    have hz := 𝒞.trans.toBlock_eq_zero_of_gt (k := pathVertex 1 0 r.heights t.1)
      (j := pathVertex 1 0 r.heights (t.1 + 1)) (by omega)
    rw [hz] at hst
    exact hst (by simp)
  · by_contra hlt
    have hz := 𝒞.trans.toBlock_eq_zero_of_lt (k := pathVertex 1 0 r.heights t.1)
      (j := pathVertex 1 0 r.heights (t.1 + 1)) (by omega)
    rw [hz] at hst
    exact hst (by simp)

private theorem TripleRun.exists_first_height_one
    {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n} {i j : Fin n} {u : List α}
    (r : TripleRun 𝒞 i j u) (hr : 0 < r.len) (h0 : r.heights ⟨0, hr⟩ = 2) :
    ∃ k : Fin r.len, 1 ≤ k.1 ∧ r.heights k = 1 ∧
      ∀ t : Fin r.len, t.1 < k.1 → 2 ≤ r.heights t := by
  classical
  have hex : ∃ m, m ≤ r.len ∧ pathVertex 1 0 r.heights (m + 1) ≤ 1 :=
    ⟨r.len, le_refl _, by rw [pathVertex_end]; exact Nat.zero_le 1⟩
  set k₀ := Nat.find hex
  have hspec : k₀ ≤ r.len ∧ pathVertex 1 0 r.heights (k₀ + 1) ≤ 1 := Nat.find_spec hex
  have hk0_pos : 1 ≤ k₀ := by
    by_contra hlt
    have hz : k₀ = 0 := by omega
    have h1 := hspec.2
    rw [hz, Nat.zero_add, pathVertex_mid 1 0 r.heights hr, h0] at h1
    omega
  have hprev_ge : 2 ≤ pathVertex 1 0 r.heights k₀ := by
    have hmin := Nat.find_min hex (m := k₀ - 1) (by omega)
    have hle : k₀ - 1 ≤ r.len := by omega
    have hgt : ¬ pathVertex 1 0 r.heights (k₀ - 1 + 1) ≤ 1 := fun h ↦ hmin ⟨hle, h⟩
    rw [show k₀ - 1 + 1 = k₀ by omega] at hgt
    omega
  have hstep := r.step_height_bounds ⟨k₀, by omega⟩
  dsimp only at hstep
  have heq1 : pathVertex 1 0 r.heights (k₀ + 1) = 1 := by omega
  have hk0_lt : k₀ < r.len := by
    by_contra hge
    have heq : k₀ = r.len := by omega
    rw [heq, pathVertex_end] at heq1
    omega
  refine ⟨⟨k₀, hk0_lt⟩, hk0_pos, ?_, fun t ht ↦ ?_⟩
  · simpa [pathVertex_mid 1 0 r.heights hk0_lt] using heq1
  · have hmin := Nat.find_min hex (m := t.1) ht
    have hgt : ¬ pathVertex 1 0 r.heights (t.1 + 1) ≤ 1 := fun h ↦ hmin ⟨by omega, h⟩
    rw [pathVertex_mid 1 0 r.heights t.2] at hgt
    have heta : (⟨t.1, t.2⟩ : Fin r.len) = t := rfl
    rw [heta] at hgt
    omega

private def tripleRunPushConcat {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i j m₁ m₂ : Fin n} {u₁ u₂ : List α} (a : List α)
    (hpush : 𝒞.trans.pushA i m₁ a ≠ 0)
    (r₁ : TripleRun 𝒞 m₁ m₂ u₁) (r₂ : TripleRun 𝒞 m₂ j u₂) :
    TripleRun 𝒞 i j (a ++ u₁ ++ u₂) :=
  let H : Fin (r₁.len + r₂.len + 2) → ℕ := fun t ↦
    if ht1 : t.1 < r₁.len + 1 then
      pathVertex 1 0 r₁.heights t.1 + 1
    else if ht2 : t.1 = r₁.len + 1 then 1
    else r₂.heights ⟨t.1 - (r₁.len + 2), by omega⟩
  let Q : Fin (r₁.len + r₂.len + 2) → Fin n := fun t ↦
    if ht1 : t.1 < r₁.len + 1 then
      pathVertex m₁ m₂ r₁.states t.1
    else if ht2 : t.1 = r₁.len + 1 then m₂
    else r₂.states ⟨t.1 - (r₁.len + 2), by omega⟩
  let W : Fin (r₁.len + r₂.len + 2 + 1) → List α := fun t ↦
    if ht0 : t.1 = 0 then a
    else if ht1 : t.1 - 1 < r₁.len + 1 then r₁.words ⟨t.1 - 1, ht1⟩
    else r₂.words ⟨t.1 - (r₁.len + 2), by omega⟩
  { len := r₁.len + r₂.len + 2
    heights := H
    states := Q
    words := W
    hstep := fun t ↦ by
      by_cases ht0 : t.1 = 0
      · simp only [ht0, pathVertex_zero, Nat.zero_add,
          pathVertex_mid _ _ _ (by omega : 0 < r₁.len + r₂.len + 2)]
        have hH0 : H ⟨0, by omega⟩ = 2 := by
          dsimp only [H]
          rw [dite_eq_left_of_eq_true (eq_true (Nat.zero_lt_succ r₁.len)), pathVertex_zero]
        have hQ0 : Q ⟨0, by omega⟩ = m₁ := by
          dsimp only [Q]
          rw [dite_eq_left_of_eq_true (eq_true (Nat.zero_lt_succ r₁.len)), pathVertex_zero]
        have hW : W t = a := by
          dsimp only [W]; rw [dite_eq_left_of_eq_true (eq_true ht0)]
        rw [hH0, hQ0, hW, RocMatrix.toBlock_one_two]
        exact hpush
      · by_cases ht1 : t.1 - 1 < r₁.len + 1
        · have hk1 : t.1 - 1 < r₁.len + r₂.len + 2 := by omega
          have hv1 : pathVertex 1 0 H t.1 = pathVertex 1 0 r₁.heights (t.1 - 1) + 1 := by
            conv_lhs => rw [show t.1 = (t.1 - 1) + 1 by omega]
            rw [pathVertex_mid 1 0 H hk1]
            dsimp only [H]
            rw [dite_eq_left_of_eq_true (eq_true ht1)]
          have hv2 : pathVertex 1 0 H (t.1 + 1) =
              pathVertex 1 0 r₁.heights ((t.1 - 1) + 1) + 1 := by
            rw [pathVertex_mid 1 0 H (by omega : t.1 < r₁.len + r₂.len + 2)]
            dsimp only [H]
            by_cases hlt : t.1 < r₁.len + 1
            · rw [dite_eq_left_of_eq_true (eq_true hlt), show (t.1 - 1) + 1 = t.1 by omega]
            · have heq : t.1 = r₁.len + 1 := by omega
              rw [dite_eq_right_of_eq_false (eq_false hlt), dite_eq_left_of_eq_true (eq_true heq),
                show t.1 - 1 + 1 = r₁.len + 1 by omega, pathVertex_end]
          have hs1 : pathVertex i j Q t.1 = pathVertex m₁ m₂ r₁.states (t.1 - 1) := by
            conv_lhs => rw [show t.1 = (t.1 - 1) + 1 by omega]
            rw [pathVertex_mid i j Q hk1]
            dsimp only [Q]
            rw [dite_eq_left_of_eq_true (eq_true ht1)]
          have hs2 : pathVertex i j Q (t.1 + 1) =
              pathVertex m₁ m₂ r₁.states ((t.1 - 1) + 1) := by
            rw [pathVertex_mid i j Q (by omega : t.1 < r₁.len + r₂.len + 2)]
            dsimp only [Q]
            by_cases hlt : t.1 < r₁.len + 1
            · rw [dite_eq_left_of_eq_true (eq_true hlt), show (t.1 - 1) + 1 = t.1 by omega]
            · have heq : t.1 = r₁.len + 1 := by omega
              rw [dite_eq_right_of_eq_false (eq_false hlt), dite_eq_left_of_eq_true (eq_true heq),
                show t.1 - 1 + 1 = r₁.len + 1 by omega, pathVertex_end]
          have hw : W t = r₁.words ⟨t.1 - 1, ht1⟩ := by
            dsimp only [W]
            rw [dite_eq_right_of_eq_false (eq_false ht0), dite_eq_left_of_eq_true (eq_true ht1)]
          have hpos1 : 1 ≤ pathVertex 1 0 r₁.heights (t.1 - 1) := by
            cases h : t.1 - 1 with
            | zero => simp
            | succ k =>
              rw [pathVertex_mid 1 0 r₁.heights (by omega)]
              exact r₁.height_pos ⟨k, by omega⟩
          rw [hv1, hv2, hs1, hs2, hw, RocMatrix.toBlock_shift _ hpos1 1]
          exact r₁.hstep ⟨t.1 - 1, ht1⟩
        · have hk2 : t.1 - (r₁.len + 2) < r₂.len + 1 := by omega
          have hv1 : pathVertex 1 0 H t.1 = pathVertex 1 0 r₂.heights (t.1 - (r₁.len + 2)) := by
            conv_lhs => rw [show t.1 = (t.1 - 1) + 1 by omega]
            rw [pathVertex_mid 1 0 H (by omega : t.1 - 1 < r₁.len + r₂.len + 2)]
            dsimp only [H]
            rw [dite_eq_right_of_eq_false (eq_false ht1)]
            by_cases heq : t.1 - 1 = r₁.len + 1
            · rw [dite_eq_left_of_eq_true (eq_true heq),
                show t.1 - (r₁.len + 2) = 0 by omega, pathVertex_zero]
            · rw [dite_eq_right_of_eq_false (eq_false heq),
                show t.1 - (r₁.len + 2) = (t.1 - 1 - (r₁.len + 2)) + 1 by omega,
                pathVertex_mid 1 0 r₂.heights (by omega)]
          have hv2 : pathVertex 1 0 H (t.1 + 1) =
              pathVertex 1 0 r₂.heights (t.1 - (r₁.len + 2) + 1) := by
            by_cases hlt : t.1 < r₁.len + r₂.len + 2
            · rw [pathVertex_mid 1 0 H hlt]
              have hnot1 : ¬ t.1 < r₁.len + 1 := by omega
              have hnot2 : t.1 ≠ r₁.len + 1 := by omega
              dsimp only [H]
              rw [dite_eq_right_of_eq_false (eq_false hnot1),
                dite_eq_right_of_eq_false (eq_false hnot2),
                show t.1 - (r₁.len + 2) + 1 = (t.1 - (r₁.len + 2)) + 1 by omega,
                pathVertex_mid 1 0 r₂.heights (by omega)]
            · have heq : t.1 = r₁.len + r₂.len + 2 := by omega
              rw [heq, pathVertex_end,
                show r₁.len + r₂.len + 2 - (r₁.len + 2) + 1 = r₂.len + 1 by omega,
                pathVertex_end]
          have hs1 : pathVertex i j Q t.1 = pathVertex m₂ j r₂.states (t.1 - (r₁.len + 2)) := by
            conv_lhs => rw [show t.1 = (t.1 - 1) + 1 by omega]
            rw [pathVertex_mid i j Q (by omega : t.1 - 1 < r₁.len + r₂.len + 2)]
            dsimp only [Q]
            rw [dite_eq_right_of_eq_false (eq_false ht1)]
            by_cases heq : t.1 - 1 = r₁.len + 1
            · rw [dite_eq_left_of_eq_true (eq_true heq),
                show t.1 - (r₁.len + 2) = 0 by omega, pathVertex_zero]
            · rw [dite_eq_right_of_eq_false (eq_false heq),
                show t.1 - (r₁.len + 2) = (t.1 - 1 - (r₁.len + 2)) + 1 by omega,
                pathVertex_mid m₂ j r₂.states (by omega)]
          have hs2 : pathVertex i j Q (t.1 + 1) =
              pathVertex m₂ j r₂.states (t.1 - (r₁.len + 2) + 1) := by
            by_cases hlt : t.1 < r₁.len + r₂.len + 2
            · rw [pathVertex_mid i j Q hlt]
              have hnot1 : ¬ t.1 < r₁.len + 1 := by omega
              have hnot2 : t.1 ≠ r₁.len + 1 := by omega
              dsimp only [Q]
              rw [dite_eq_right_of_eq_false (eq_false hnot1),
                dite_eq_right_of_eq_false (eq_false hnot2),
                show t.1 - (r₁.len + 2) + 1 = (t.1 - (r₁.len + 2)) + 1 by omega,
                pathVertex_mid m₂ j r₂.states (by omega)]
            · have heq : t.1 = r₁.len + r₂.len + 2 := by omega
              rw [heq, pathVertex_end,
                show r₁.len + r₂.len + 2 - (r₁.len + 2) + 1 = r₂.len + 1 by omega,
                pathVertex_end]
          have hw : W t = r₂.words ⟨t.1 - (r₁.len + 2), hk2⟩ := by
            dsimp only [W]
            rw [dite_eq_right_of_eq_false (eq_false ht0),
              dite_eq_right_of_eq_false (eq_false ht1)]
          rw [hv1, hv2, hs1, hs2, hw]
          exact r₂.hstep ⟨t.1 - (r₁.len + 2), hk2⟩
    hcat := by
      rw [List.ofFn_succ, List.flatten_cons]
      have hW0 : W 0 = a := by simp [W]
      rw [hW0]
      have htail : List.ofFn (fun t : Fin (r₁.len + r₂.len + 2) ↦ W t.succ) =
          List.ofFn r₁.words ++ List.ofFn r₂.words := by
        apply List.ext_getElem
        · simp; omega
        · intro k h1 h2
          simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, W, Fin.val_succ,
            Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
          split_ifs with hlt
          · rfl
          · congr 1; apply Fin.ext; dsimp only; omega
      rw [htail, List.flatten_append, r₁.hcat, r₂.hcat, List.append_assoc] }

private def tripleRunKeepCons
    {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i j m : Fin n} {u : List α} (a : List α)
    (hkeep : 𝒞.trans.keepC i m a ≠ 0) (r : TripleRun 𝒞 m j u) :
    TripleRun 𝒞 i j (a ++ u) where
  len := r.len + 1
  heights := Fin.cons 1 r.heights
  states := Fin.cons m r.states
  words := Fin.cons a r.words
  hstep := fun t ↦ by
    cases t using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, pathVertex_zero, Nat.zero_add,
        pathVertex_mid _ _ _ (Nat.zero_lt_succ r.len), Fin.cons_zero]
      simpa [RocMatrix.toBlock_one_one] using hkeep
    | succ k =>
      have h1 : pathVertex 1 0 (Fin.cons 1 r.heights) (k.1 + 1) =
          pathVertex 1 0 r.heights k.1 := by
        cases hk : k.1 with
        | zero =>
          rw [Nat.zero_add, pathVertex_mid 1 0 (Fin.cons 1 r.heights) (Nat.zero_lt_succ _),
            pathVertex_zero]; rfl
        | succ k' =>
          have hk' : k' < r.len := by omega
          rw [pathVertex_mid 1 0 (Fin.cons 1 r.heights) (by omega),
            pathVertex_mid 1 0 r.heights hk']
          rfl
      have h2 : pathVertex 1 0 (Fin.cons 1 r.heights) (k.1 + 1 + 1) =
          pathVertex 1 0 r.heights (k.1 + 1) := by
        by_cases hk : k.1 < r.len
        · rw [pathVertex_mid 1 0 (Fin.cons 1 r.heights) (by omega),
            pathVertex_mid 1 0 r.heights hk]
          rfl
        · have heq : k.1 = r.len := by omega
          rw [heq, pathVertex_end, pathVertex_end]
      have s1 : pathVertex i j (Fin.cons m r.states) (k.1 + 1) =
          pathVertex m j r.states k.1 := by
        cases hk : k.1 with
        | zero =>
          rw [Nat.zero_add, pathVertex_mid i j (Fin.cons m r.states) (Nat.zero_lt_succ _),
            pathVertex_zero]; rfl
        | succ k' =>
          have hk' : k' < r.len := by omega
          rw [pathVertex_mid i j (Fin.cons m r.states) (by omega),
            pathVertex_mid m j r.states hk']
          rfl
      have s2 : pathVertex i j (Fin.cons m r.states) (k.1 + 1 + 1) =
          pathVertex m j r.states (k.1 + 1) := by
        by_cases hk : k.1 < r.len
        · rw [pathVertex_mid i j (Fin.cons m r.states) (by omega),
            pathVertex_mid m j r.states hk]
          rfl
        · have heq : k.1 = r.len := by omega
          rw [heq, pathVertex_end, pathVertex_end]
      simp only [Fin.val_succ, Fin.cons_succ]
      rw [h1, h2, s1, s2]
      exact r.hstep k
  hcat := by
    rw [List.ofFn_succ, List.flatten_cons, Fin.cons_zero]
    simpa [Fin.cons_succ] using congrArg (a ++ ·) r.hcat

private def tripleDerivToTripleRun
    {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n} :
    {i j : Fin n} → {u : List α} → TripleDeriv 𝒞 i j u → TripleRun 𝒞 i j u
  | i, j, _, .pop a hpop =>
    { len := 0
      heights := Fin.elim0
      states := Fin.elim0
      words := fun _ ↦ a
      hstep := fun t ↦ by
        have ht : t.1 = 0 := by omega
        simp only [ht, pathVertex_zero, Nat.zero_add, pathVertex_end]
        simpa [RocMatrix.toBlock_one_zero] using hpop
      hcat := by simp }
  | _, _, _, .keep a _ hkeep d =>
    tripleRunKeepCons a hkeep (tripleDerivToTripleRun d)
  | _, _, _, .push a _ _ hpush d₁ d₂ =>
    tripleRunPushConcat a hpush (tripleDerivToTripleRun d₁) (tripleDerivToTripleRun d₂)

private theorem tripleDerivToTripleRun_visitedStates
    {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i j : Fin n} {u : List α} (d : TripleDeriv 𝒞 i j u) :
    (tripleDerivToTripleRun d).visitedStates = d.states := by
  induction d with
  | pop a hpop =>
    simp [tripleDerivToTripleRun, TripleRun.visitedStates]
  | keep a m hkeep d ih =>
    rw [TripleDeriv.states_keep, ← ih]
    dsimp only [tripleDerivToTripleRun, tripleRunKeepCons, TripleRun.visitedStates]
    rw [List.ofFn_succ, Fin.val_zero, pathVertex_zero]
    congr 1
    apply List.ext_getElem
    · simp
    · intro k h1 h2
      simp only [List.getElem_ofFn, Fin.val_succ]
      cases k with
      | zero =>
        rw [Nat.zero_add, pathVertex_mid _ _ _ (Nat.zero_lt_succ _), pathVertex_zero]; rfl
      | succ k' =>
        have hk' : k' < (tripleDerivToTripleRun d).len := by
          simp only [List.length_ofFn] at h2; omega
        rw [pathVertex_mid _ _ _ (by omega), pathVertex_mid _ _ _ hk']
        rfl
  | push a m₁ m₂ hpush d₁ d₂ ih₁ ih₂ =>
    rw [TripleDeriv.states_push, ← ih₁, ← ih₂]
    dsimp only [tripleDerivToTripleRun, tripleRunPushConcat, TripleRun.visitedStates]
    rw [List.ofFn_succ, Fin.val_zero, pathVertex_zero]
    congr 1
    apply List.ext_getElem
    · simp; omega
    · intro k h1 h2
      have h1' : k < (tripleDerivToTripleRun d₁).len + (tripleDerivToTripleRun d₂).len + 2 := by
        simpa only [List.length_ofFn] using h1
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, Fin.val_succ]
      rw [pathVertex_mid _ _ _ h1']
      by_cases hlt1 : k < (tripleDerivToTripleRun d₁).len + 1
      · simp only [hlt1, ↓reduceDIte]
      · simp only [hlt1, ↓reduceDIte]
        by_cases hlt2 : k = (tripleDerivToTripleRun d₁).len + 1
        · simp only [hlt2, ↓reduceDIte, Nat.sub_self, pathVertex_zero]
        · simp only [hlt2, ↓reduceDIte]
          have hk' : k - ((tripleDerivToTripleRun d₁).len + 2) <
              (tripleDerivToTripleRun d₂).len := by omega
          rw [show k - ((tripleDerivToTripleRun d₁).len + 1) =
              (k - ((tripleDerivToTripleRun d₁).len + 2)) + 1 by omega,
            pathVertex_mid _ _ _ hk']

private def tripleRunKeepSub {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i j : Fin n} {u : List α} (r : TripleRun 𝒞 i j u) (hr : 0 < r.len)
    (h0 : r.heights ⟨0, hr⟩ = 1) :
    TripleRun 𝒞 (r.states ⟨0, hr⟩) j (List.ofFn (fun t : Fin r.len ↦ r.words t.succ)).flatten where
  len := r.len - 1
  heights := fun t ↦ r.heights ⟨t.1 + 1, by omega⟩
  states := fun t ↦ r.states ⟨t.1 + 1, by omega⟩
  words := fun t ↦ r.words ⟨t.1 + 1, by omega⟩
  hstep := fun t ↦ by
    have hv1 : pathVertex 1 0 (fun t : Fin (r.len - 1) ↦ r.heights ⟨t.1 + 1, by omega⟩) t.1 =
        pathVertex 1 0 r.heights (t.1 + 1) := by
      cases hk : t.1 with
      | zero => rw [pathVertex_zero, Nat.zero_add, pathVertex_mid 1 0 r.heights hr, h0]
      | succ k' =>
        rw [pathVertex_mid _ _ _ (by omega), pathVertex_mid 1 0 r.heights (by omega)]
    have hv2 : pathVertex 1 0 (fun t : Fin (r.len - 1) ↦ r.heights ⟨t.1 + 1, by omega⟩) (t.1 + 1) =
        pathVertex 1 0 r.heights (t.1 + 2) := by
      by_cases hlt : t.1 < r.len - 1
      · rw [pathVertex_mid _ _ _ hlt, pathVertex_mid 1 0 r.heights (by omega)]
      · have heq : t.1 = r.len - 1 := by omega
        rw [heq, pathVertex_end, show r.len - 1 + 2 = r.len + 1 by omega, pathVertex_end]
    have hs1 : pathVertex (r.states ⟨0, hr⟩) j
        (fun t : Fin (r.len - 1) ↦ r.states ⟨t.1 + 1, by omega⟩) t.1 =
        pathVertex i j r.states (t.1 + 1) := by
      cases hk : t.1 with
      | zero => rw [pathVertex_zero, Nat.zero_add, pathVertex_mid i j r.states hr]
      | succ k' =>
        rw [pathVertex_mid _ _ _ (by omega), pathVertex_mid i j r.states (by omega)]
    have hs2 : pathVertex (r.states ⟨0, hr⟩) j
        (fun t : Fin (r.len - 1) ↦ r.states ⟨t.1 + 1, by omega⟩) (t.1 + 1) =
        pathVertex i j r.states (t.1 + 2) := by
      by_cases hlt : t.1 < r.len - 1
      · rw [pathVertex_mid _ _ _ hlt, pathVertex_mid i j r.states (by omega)]
      · have heq : t.1 = r.len - 1 := by omega
        rw [heq, pathVertex_end, show r.len - 1 + 2 = r.len + 1 by omega, pathVertex_end]
    rw [hv1, hv2, hs1, hs2]
    exact r.hstep ⟨t.1 + 1, by omega⟩
  hcat := by
    congr 1
    apply List.ext_getElem
    · simp; omega
    · intro k h1 h2
      simp only [List.getElem_ofFn]; rfl

private def tripleRunPushLeft {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i j : Fin n} {u : List α} (r : TripleRun 𝒞 i j u) (hr : 0 < r.len)
    (h0 : r.heights ⟨0, hr⟩ = 2) (k : Fin r.len) (hk_pos : 1 ≤ k.1) (hk_eq : r.heights k = 1)
    (hk_min : ∀ t : Fin r.len, t.1 < k.1 → 2 ≤ r.heights t) :
    TripleRun 𝒞 (r.states ⟨0, hr⟩) (r.states k)
      (List.ofFn (fun t : Fin k.1 ↦ r.words ⟨t.1 + 1, by omega⟩)).flatten where
  len := k.1 - 1
  heights := fun t ↦ r.heights ⟨t.1 + 1, by omega⟩ - 1
  states := fun t ↦ r.states ⟨t.1 + 1, by omega⟩
  words := fun t ↦ r.words ⟨t.1 + 1, by omega⟩
  hstep := fun t ↦ by
    have hv1 : pathVertex 1 0 (fun t : Fin (k.1 - 1) ↦ r.heights ⟨t.1 + 1, by omega⟩ - 1) t.1 + 1 =
        pathVertex 1 0 r.heights (t.1 + 1) := by
      cases h : t.1 with
      | zero => rw [pathVertex_zero, Nat.zero_add, pathVertex_mid 1 0 r.heights hr, h0]
      | succ k' =>
        have hlt : k' < k.1 - 1 := by omega
        rw [pathVertex_mid _ _ _ hlt, pathVertex_mid 1 0 r.heights (by omega)]
        have hge := hk_min ⟨k' + 1, by omega⟩ (by dsimp only; omega)
        dsimp only at hge ⊢; omega
    have hv2 : pathVertex 1 0 (fun t : Fin (k.1 - 1) ↦
          r.heights ⟨t.1 + 1, by omega⟩ - 1) (t.1 + 1) + 1 =
        pathVertex 1 0 r.heights (t.1 + 2) := by
      by_cases hlt : t.1 < k.1 - 1
      · rw [pathVertex_mid _ _ _ hlt, pathVertex_mid 1 0 r.heights (by omega)]
        have hge := hk_min ⟨t.1 + 1, by omega⟩ (by dsimp only; omega)
        dsimp only at hge ⊢; omega
      · have heq : t.1 = k.1 - 1 := by omega
        rw [heq, pathVertex_end, show k.1 - 1 + 2 = k.1 + 1 by omega,
          pathVertex_mid 1 0 r.heights k.2, hk_eq]
    have hpos1 : 1 ≤ pathVertex 1 0 (fun t : Fin (k.1 - 1) ↦
        r.heights ⟨t.1 + 1, by omega⟩ - 1) t.1 := by
      cases h : t.1 with
      | zero => simp
      | succ k' =>
        rw [pathVertex_mid _ _ _ (by omega)]
        have hge := hk_min ⟨k' + 1, by omega⟩ (by dsimp only; omega)
        dsimp only at hge ⊢; omega
    have hs1 : pathVertex (r.states ⟨0, hr⟩) (r.states k)
        (fun t : Fin (k.1 - 1) ↦ r.states ⟨t.1 + 1, by omega⟩) t.1 =
        pathVertex i j r.states (t.1 + 1) := by
      cases h : t.1 with
      | zero => rw [pathVertex_zero, Nat.zero_add, pathVertex_mid i j r.states hr]
      | succ k' =>
        rw [pathVertex_mid _ _ _ (by omega), pathVertex_mid i j r.states (by omega)]
    have hs2 : pathVertex (r.states ⟨0, hr⟩) (r.states k)
        (fun t : Fin (k.1 - 1) ↦ r.states ⟨t.1 + 1, by omega⟩) (t.1 + 1) =
        pathVertex i j r.states (t.1 + 2) := by
      by_cases hlt : t.1 < k.1 - 1
      · rw [pathVertex_mid _ _ _ hlt, pathVertex_mid i j r.states (by omega)]
      · have heq : t.1 = k.1 - 1 := by omega
        rw [heq, pathVertex_end, show k.1 - 1 + 2 = k.1 + 1 by omega,
          pathVertex_mid i j r.states k.2]
    rw [← RocMatrix.toBlock_shift _ hpos1 1, hv1, hv2, hs1, hs2]
    exact r.hstep ⟨t.1 + 1, by omega⟩
  hcat := by
    congr 1
    apply List.ext_getElem
    · simp; omega
    · intro j' h1 h2
      simp only [List.getElem_ofFn]

private def tripleRunPushRight {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i j : Fin n} {u : List α} (r : TripleRun 𝒞 i j u) (k : Fin r.len) (hk_eq : r.heights k = 1) :
    TripleRun 𝒞 (r.states k) j
      (List.ofFn (fun t : Fin (r.len - k.1) ↦ r.words ⟨k.1 + 1 + t.1, by omega⟩)).flatten where
  len := r.len - k.1 - 1
  heights := fun t ↦ r.heights ⟨k.1 + 1 + t.1, by omega⟩
  states := fun t ↦ r.states ⟨k.1 + 1 + t.1, by omega⟩
  words := fun t ↦ r.words ⟨k.1 + 1 + t.1, by omega⟩
  hstep := fun t ↦ by
    have hv1 : pathVertex 1 0 (fun t : Fin (r.len - k.1 - 1) ↦
          r.heights ⟨k.1 + 1 + t.1, by omega⟩) t.1 =
        pathVertex 1 0 r.heights (k.1 + 1 + t.1) := by
      cases h : t.1 with
      | zero => rw [pathVertex_zero, Nat.add_zero, pathVertex_mid 1 0 r.heights k.2, hk_eq]
      | succ k' =>
        rw [pathVertex_mid _ _ _ (by omega),
          show k.1 + 1 + (k' + 1) = (k.1 + 1 + k') + 1 by omega,
          pathVertex_mid 1 0 r.heights (by omega)]
    have hv2 : pathVertex 1 0 (fun t : Fin (r.len - k.1 - 1) ↦
          r.heights ⟨k.1 + 1 + t.1, by omega⟩) (t.1 + 1) =
        pathVertex 1 0 r.heights (k.1 + 1 + t.1 + 1) := by
      by_cases hlt : t.1 < r.len - k.1 - 1
      · rw [pathVertex_mid _ _ _ hlt, pathVertex_mid 1 0 r.heights (by omega)]
      · have heq : t.1 = r.len - k.1 - 1 := by omega
        rw [heq, pathVertex_end, show k.1 + 1 + (r.len - k.1 - 1) + 1 = r.len + 1 by omega,
          pathVertex_end]
    have hs1 : pathVertex (r.states k) j
        (fun t : Fin (r.len - k.1 - 1) ↦ r.states ⟨k.1 + 1 + t.1, by omega⟩) t.1 =
        pathVertex i j r.states (k.1 + 1 + t.1) := by
      cases h : t.1 with
      | zero => rw [pathVertex_zero, Nat.add_zero, pathVertex_mid i j r.states k.2]
      | succ k' =>
        rw [pathVertex_mid _ _ _ (by omega),
          show k.1 + 1 + (k' + 1) = (k.1 + 1 + k') + 1 by omega,
          pathVertex_mid i j r.states (by omega)]
    have hs2 : pathVertex (r.states k) j
        (fun t : Fin (r.len - k.1 - 1) ↦ r.states ⟨k.1 + 1 + t.1, by omega⟩) (t.1 + 1) =
        pathVertex i j r.states (k.1 + 1 + t.1 + 1) := by
      by_cases hlt : t.1 < r.len - k.1 - 1
      · rw [pathVertex_mid _ _ _ hlt, pathVertex_mid i j r.states (by omega)]
      · have heq : t.1 = r.len - k.1 - 1 := by omega
        rw [heq, pathVertex_end, show k.1 + 1 + (r.len - k.1 - 1) + 1 = r.len + 1 by omega,
          pathVertex_end]
    rw [hv1, hv2, hs1, hs2]
    exact r.hstep ⟨k.1 + 1 + t.1, by omega⟩
  hcat := by
    congr 1
    apply List.ext_getElem
    · simp; omega
    · intro j' h1 h2
      simp only [List.getElem_ofFn]

private noncomputable def tripleRunToTripleDerivAux
    {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n} :
    ∀ (bound : ℕ) {i j : Fin n} {u : List α} (r : TripleRun 𝒞 i j u),
      r.len ≤ bound → TripleDeriv 𝒞 i j u
  | 0, i, j, u, r, hlen =>
    have hz : r.len = 0 := Nat.eq_zero_of_le_zero hlen
    have hpop : 𝒞.trans.popB i j (r.words ⟨0, by omega⟩) ≠ 0 := by
      have hst := r.hstep ⟨0, by omega⟩
      simp only [pathVertex_zero, Nat.zero_add] at hst
      have hv : pathVertex 1 0 r.heights 1 = 0 := by
        rw [show (1 : ℕ) = r.len + 1 by omega, pathVertex_end]
      have hs : pathVertex i j r.states 1 = j := by
        rw [show (1 : ℕ) = r.len + 1 by omega, pathVertex_end]
      rw [hv, hs, RocMatrix.toBlock_one_zero] at hst
      exact hst
    have hcat : r.words ⟨0, by omega⟩ = u := by
      have hc := r.hcat
      have hof : List.ofFn r.words = [r.words ⟨0, by omega⟩] := by
        apply List.ext_getElem
        · simp [hz]
        · intro k h1 h2
          have hk0 : k = 0 := by simp only [List.length_singleton, Nat.lt_one_iff] at h2; exact h2
          subst hk0; simp
      rw [hof, List.flatten_singleton] at hc
      exact hc
    hcat ▸ TripleDeriv.pop (r.words ⟨0, by omega⟩) hpop
  | bound + 1, i, j, u, r, hlen =>
    if hz : r.len = 0 then
      tripleRunToTripleDerivAux 0 r (le_of_eq hz)
    else if h1 : r.heights ⟨0, Nat.pos_of_ne_zero hz⟩ = 1 then
      have hr : 0 < r.len := Nat.pos_of_ne_zero hz
      have hkeep : 𝒞.trans.keepC i (r.states ⟨0, hr⟩) (r.words ⟨0, by omega⟩) ≠ 0 := by
        have hst := r.hstep ⟨0, by omega⟩
        simp only [pathVertex_zero, Nat.zero_add, pathVertex_mid _ _ _ hr, h1,
          RocMatrix.toBlock_one_one] at hst
        exact hst
      let r' := tripleRunKeepSub r hr h1
      let d' := tripleRunToTripleDerivAux bound r' (by dsimp only [r', tripleRunKeepSub]; omega)
      have hcat : r.words ⟨0, by omega⟩ ++
          (List.ofFn (fun t : Fin r.len ↦ r.words t.succ)).flatten = u := by
        refine Eq.trans ?_ r.hcat
        rw [List.ofFn_succ, List.flatten_cons]; rfl
      hcat ▸ TripleDeriv.keep (r.words ⟨0, by omega⟩) (r.states ⟨0, hr⟩) hkeep d'
    else
      have hr : 0 < r.len := Nat.pos_of_ne_zero hz
      have h2 : r.heights ⟨0, hr⟩ = 2 := by
        have hpos := r.height_pos ⟨0, hr⟩
        have hb := (r.step_height_bounds ⟨0, by omega⟩).1
        simp only [pathVertex_zero, Nat.zero_add, pathVertex_mid 1 0 r.heights hr] at hb
        omega
      have hpush : 𝒞.trans.pushA i (r.states ⟨0, hr⟩) (r.words ⟨0, by omega⟩) ≠ 0 := by
        have hst := r.hstep ⟨0, by omega⟩
        simp only [pathVertex_zero, Nat.zero_add, pathVertex_mid _ _ _ hr, h2,
          RocMatrix.toBlock_one_two] at hst
        exact hst
      have hex := r.exists_first_height_one hr h2
      let k := hex.choose
      have hk_pos : 1 ≤ k.1 := hex.choose_spec.1
      have hk_eq : r.heights k = 1 := hex.choose_spec.2.1
      have hk_min : ∀ t : Fin r.len, t.1 < k.1 → 2 ≤ r.heights t := hex.choose_spec.2.2
      let r₁ := tripleRunPushLeft r hr h2 k hk_pos hk_eq hk_min
      let r₂ := tripleRunPushRight r k hk_eq
      let d₁ := tripleRunToTripleDerivAux bound r₁ (by dsimp only [r₁, tripleRunPushLeft]; omega)
      let d₂ := tripleRunToTripleDerivAux bound r₂ (by dsimp only [r₂, tripleRunPushRight]; omega)
      have hcat : r.words ⟨0, by omega⟩ ++
          (List.ofFn (fun t : Fin k.1 ↦ r.words ⟨t.1 + 1, by omega⟩)).flatten ++
          (List.ofFn (fun t : Fin (r.len - k.1) ↦ r.words ⟨k.1 + 1 + t.1, by omega⟩)).flatten =
          u := by
        refine Eq.trans ?_ r.hcat
        rw [List.ofFn_succ, List.flatten_cons, List.append_assoc]
        congr 1
        rw [← List.flatten_append]
        congr 1
        apply List.ext_getElem
        · simp
        · intro t h1' h2'
          simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
          split_ifs with hlt
          · rfl
          · congr 1; apply Fin.ext; dsimp only [Fin.val_succ]; omega
      hcat ▸ TripleDeriv.push (r.words ⟨0, by omega⟩) (r.states ⟨0, hr⟩) (r.states k) hpush d₁ d₂

private theorem tripleRunToTripleDerivAux_bound_irrel
    {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n} :
    ∀ (b₁ b₂ : ℕ) {i j : Fin n} {u : List α} (r : TripleRun 𝒞 i j u)
      (h₁ : r.len ≤ b₁) (h₂ : r.len ≤ b₂),
      tripleRunToTripleDerivAux b₁ r h₁ = tripleRunToTripleDerivAux b₂ r h₂
  | 0, 0, _, _, _, _, _, _ => rfl
  | 0, b₂ + 1, _, _, _, r, h₁, _ => by
    have hz : r.len = 0 := Nat.eq_zero_of_le_zero h₁
    simp [tripleRunToTripleDerivAux, hz]
  | b₁ + 1, 0, _, _, _, r, _, h₂ => by
    have hz : r.len = 0 := Nat.eq_zero_of_le_zero h₂
    simp [tripleRunToTripleDerivAux, hz]
  | b₁ + 1, b₂ + 1, _, _, _, r, h₁, h₂ => by
    rw [tripleRunToTripleDerivAux, tripleRunToTripleDerivAux]
    by_cases hz : r.len = 0
    · simp only [hz, ↓reduceDIte]
    · simp only [hz, ↓reduceDIte]
      by_cases h1' : r.heights ⟨0, Nat.pos_of_ne_zero hz⟩ = 1
      · simp only [h1', ↓reduceDIte]
        congr 2
        exact tripleRunToTripleDerivAux_bound_irrel b₁ b₂ _ _ _
      · simp only [h1', ↓reduceDIte]
        congr 2
        · exact tripleRunToTripleDerivAux_bound_irrel b₁ b₂ _ _ _
        · exact tripleRunToTripleDerivAux_bound_irrel b₁ b₂ _ _ _

private theorem tripleRunToTripleDerivAux_toTripleRun
    {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n} :
    ∀ {i j : Fin n} {u : List α} (d : TripleDeriv 𝒞 i j u) (b : ℕ)
      (hb : (tripleDerivToTripleRun d).len ≤ b),
      tripleRunToTripleDerivAux b (tripleDerivToTripleRun d) hb = d
  | i, j, _, .pop a hpop, b, hb => by
    have h0 : (tripleDerivToTripleRun (.pop a hpop : TripleDeriv 𝒞 i j a)).len ≤ 0 := le_refl 0
    rw [tripleRunToTripleDerivAux_bound_irrel b 0 _ hb h0, tripleRunToTripleDerivAux]
    rfl
  | i, j, _, .keep a m hkeep d, b, hb => by
    cases b with
    | zero =>
      exfalso; dsimp only [tripleDerivToTripleRun, tripleRunKeepCons] at hb; omega
    | succ b' =>
      rw [tripleRunToTripleDerivAux]
      have hnz : ¬ (tripleDerivToTripleRun (TripleDeriv.keep a m hkeep d)).len = 0 := by
        dsimp only [tripleDerivToTripleRun, tripleRunKeepCons]; omega
      have h1 : (tripleDerivToTripleRun (TripleDeriv.keep a m hkeep d)).heights
          ⟨0, Nat.pos_of_ne_zero hnz⟩ = 1 := rfl
      rw [dite_eq_right_of_eq_false (eq_false hnz), dite_eq_left_of_eq_true (eq_true h1)]
      have hcat_eq := (tripleDerivToTripleRun d).hcat
      have hsub_eq : (tripleRunKeepSub (tripleDerivToTripleRun (TripleDeriv.keep a m hkeep d))
          (Nat.pos_of_ne_zero hnz) h1 : TripleRun 𝒞 m j _) =
          (hcat_eq.symm ▸ (tripleDerivToTripleRun d : TripleRun 𝒞 m j _)) := by
        have haux : ∀ (w' : List α) (hw : _ = w')
            (r' : TripleRun 𝒞 m j w')
            (hlen : r'.len = (tripleDerivToTripleRun d).len)
            (hh : ∀ t : Fin r'.len,
              r'.heights t = (tripleDerivToTripleRun d).heights ⟨t.1, hlen ▸ t.2⟩)
            (hs : ∀ t : Fin r'.len,
              r'.states t = (tripleDerivToTripleRun d).states ⟨t.1, hlen ▸ t.2⟩)
            (hwd : ∀ t : Fin (r'.len + 1),
              r'.words t = (tripleDerivToTripleRun d).words ⟨t.1, by omega⟩),
            r' = (hw ▸ tripleDerivToTripleRun d) := by
          intro w' hw r' hlen hh hs hwd
          subst hw
          exact TripleRun.eq_of_data hlen hh hs hwd
        exact haux _ hcat_eq.symm _ (Nat.add_sub_cancel _ 1)
          (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      have htr : ∀ (w' : List α) (hw : _ = w') (r' : TripleRun 𝒞 m j w')
          (h' : r'.len ≤ b') (hr' : r' = hw ▸ tripleDerivToTripleRun d)
          (hc : a ++ w' = a ++ _),
          (hc ▸ TripleDeriv.keep a m hkeep (tripleRunToTripleDerivAux b' r' h') :
            TripleDeriv 𝒞 i j (a ++ _)) = TripleDeriv.keep a m hkeep d := by
        intro w' hw r' h' hr' hc
        subst hw; subst hr'
        exact congrArg (TripleDeriv.keep a m hkeep)
          (tripleRunToTripleDerivAux_toTripleRun d b' h')
      exact htr _ _ _ _ hsub_eq _
  | i, j, _, .push a m₁ m₂ hpush (u₁ := u₁) (u₂ := u₂) d₁ d₂, b, hb => by
    cases b with
    | zero =>
      exfalso; dsimp only [tripleDerivToTripleRun, tripleRunPushConcat] at hb; omega
    | succ b' =>
      set r₁ := tripleDerivToTripleRun d₁
      set r₂ := tripleDerivToTripleRun d₂
      rw [tripleRunToTripleDerivAux]
      have hnz : ¬ (tripleDerivToTripleRun (TripleDeriv.push a m₁ m₂ hpush d₁ d₂)).len = 0 := by
        dsimp only [tripleDerivToTripleRun, tripleRunPushConcat]; omega
      have hnot1 : ¬ (tripleDerivToTripleRun (TripleDeriv.push a m₁ m₂ hpush d₁ d₂)).heights
          ⟨0, Nat.pos_of_ne_zero hnz⟩ = 1 := by
        dsimp only [tripleDerivToTripleRun, tripleRunPushConcat]; simp
      rw [dite_eq_right_of_eq_false (eq_false hnz), dite_eq_right_of_eq_false (eq_false hnot1)]
      have h2 : (tripleDerivToTripleRun (TripleDeriv.push a m₁ m₂ hpush d₁ d₂)).heights
          ⟨0, Nat.pos_of_ne_zero hnz⟩ = 2 := by
        dsimp only [tripleDerivToTripleRun, tripleRunPushConcat]; simp
      have hex :=
        (tripleDerivToTripleRun (TripleDeriv.push a m₁ m₂ hpush d₁ d₂)).exists_first_height_one
          (Nat.pos_of_ne_zero hnz) h2
      have hk_val : hex.choose = ⟨r₁.len + 1, by
          dsimp only [r₁, tripleDerivToTripleRun, tripleRunPushConcat]; omega⟩ := by
        have hk_eq := hex.choose_spec.2.1
        have hk_min := hex.choose_spec.2.2
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · dsimp only [tripleDerivToTripleRun, tripleRunPushConcat] at hk_eq
          change hex.choose.1 < (tripleDerivToTripleRun d₁).len + 1 at hlt
          split_ifs at hk_eq with hlt'
          · change pathVertex 1 0 (tripleDerivToTripleRun d₁).heights hex.choose.1 + 1 = 1 at hk_eq
            have hpos : 1 ≤ pathVertex 1 0 r₁.heights hex.choose.1 := by
              cases h : hex.choose.1 with
              | zero => simp
              | succ k' =>
                rw [pathVertex_mid 1 0 r₁.heights (by dsimp only [r₁]; omega)]
                exact r₁.height_pos ⟨k', by dsimp only [r₁]; omega⟩
            dsimp only [r₁] at hpos
            omega
          · exact absurd hlt hlt'
          · exact absurd hlt hlt'
        · have hge := hk_min ⟨r₁.len + 1, by
              dsimp only [r₁, tripleDerivToTripleRun, tripleRunPushConcat]; omega⟩ hgt
          dsimp only [r₁, tripleDerivToTripleRun, tripleRunPushConcat] at hge
          simp only [lt_irrefl, ↓reduceDIte] at hge
          omega
      have htr : ∀ (k : Fin (r₁.len + r₂.len + 2)) (hk_eq_val : k = ⟨r₁.len + 1, by omega⟩)
          (hk_pos : 1 ≤ k.1)
          (hk_eq : (tripleDerivToTripleRun (TripleDeriv.push a m₁ m₂ hpush d₁ d₂)).heights k = 1)
          (hk_min : ∀ t : Fin (r₁.len + r₂.len + 2), t.1 < k.1 →
            2 ≤ (tripleDerivToTripleRun (TripleDeriv.push a m₁ m₂ hpush d₁ d₂)).heights t)
          (hpush' : 𝒞.trans.pushA i
            ((tripleDerivToTripleRun (TripleDeriv.push a m₁ m₂ hpush d₁ d₂)).states
              ⟨0, Nat.pos_of_ne_zero hnz⟩)
            ((tripleDerivToTripleRun (TripleDeriv.push a m₁ m₂ hpush d₁ d₂)).words
              ⟨0, by dsimp only [tripleDerivToTripleRun, tripleRunPushConcat]; omega⟩) ≠ 0)
          (hb1 : (tripleRunPushLeft (tripleDerivToTripleRun (TripleDeriv.push a m₁ m₂ hpush d₁ d₂))
            (Nat.pos_of_ne_zero hnz) h2 k hk_pos hk_eq hk_min).len ≤ b')
          (hb2 : (tripleRunPushRight (tripleDerivToTripleRun (TripleDeriv.push a m₁ m₂ hpush d₁ d₂))
            k hk_eq).len ≤ b')
          (hc : (tripleDerivToTripleRun (TripleDeriv.push a m₁ m₂ hpush d₁ d₂)).words
            ⟨0, by dsimp only [tripleDerivToTripleRun, tripleRunPushConcat]; omega⟩ ++
            (List.ofFn (fun t : Fin k.1 ↦
              (tripleDerivToTripleRun (TripleDeriv.push a m₁ m₂ hpush d₁ d₂)).words
                ⟨t.1 + 1, by
                  have hk2 : k.1 < (tripleDerivToTripleRun d₁).len +
                      (tripleDerivToTripleRun d₂).len + 2 := k.2
                  dsimp only [tripleDerivToTripleRun, tripleRunPushConcat]; omega⟩)).flatten
            ++
            (List.ofFn (fun t : Fin (r₁.len + r₂.len + 2 - k.1) ↦
              (tripleDerivToTripleRun (TripleDeriv.push a m₁ m₂ hpush d₁ d₂)).words
                ⟨k.1 + 1 + t.1, by
                  have hk2 : k.1 < (tripleDerivToTripleRun d₁).len +
                      (tripleDerivToTripleRun d₂).len + 2 := k.2
                  have ht2 : t.1 < (tripleDerivToTripleRun d₁).len +
                      (tripleDerivToTripleRun d₂).len + 2 - k.1 := t.2
                  dsimp only [tripleDerivToTripleRun, tripleRunPushConcat]; omega⟩)).flatten
            = a ++ u₁ ++ u₂),
          (hc ▸ TripleDeriv.push
            ((tripleDerivToTripleRun (TripleDeriv.push a m₁ m₂ hpush d₁ d₂)).words
              ⟨0, by dsimp only [tripleDerivToTripleRun, tripleRunPushConcat]; omega⟩)
            ((tripleDerivToTripleRun (TripleDeriv.push a m₁ m₂ hpush d₁ d₂)).states
              ⟨0, Nat.pos_of_ne_zero hnz⟩)
            ((tripleDerivToTripleRun (TripleDeriv.push a m₁ m₂ hpush d₁ d₂)).states k)
            hpush'
            (tripleRunToTripleDerivAux b'
              (tripleRunPushLeft (tripleDerivToTripleRun (TripleDeriv.push a m₁ m₂ hpush d₁ d₂))
                (Nat.pos_of_ne_zero hnz) h2 k hk_pos hk_eq hk_min) hb1)
            (tripleRunToTripleDerivAux b'
              (tripleRunPushRight (tripleDerivToTripleRun (TripleDeriv.push a m₁ m₂ hpush d₁ d₂))
                k hk_eq) hb2) : TripleDeriv 𝒞 i j (a ++ u₁ ++ u₂)) =
          TripleDeriv.push a m₁ m₂ hpush d₁ d₂ := by
        intro k hk_eq_val hk_pos hk_eq hk_min hpush' hb1 hb2 hc
        subst hk_eq_val
        have hst0 : (tripleDerivToTripleRun (TripleDeriv.push a m₁ m₂ hpush d₁ d₂)).states
            ⟨0, by dsimp only [tripleDerivToTripleRun, tripleRunPushConcat]; omega⟩ = m₁ := by
          simp [tripleDerivToTripleRun, tripleRunPushConcat]
        have hstk : (tripleDerivToTripleRun (TripleDeriv.push a m₁ m₂ hpush d₁ d₂)).states
            ⟨r₁.len + 1, by
              dsimp only [r₁, tripleDerivToTripleRun, tripleRunPushConcat]; omega⟩ = m₂ := by
          simp [r₁, tripleDerivToTripleRun, tripleRunPushConcat]
        have hw0 : (tripleDerivToTripleRun (TripleDeriv.push a m₁ m₂ hpush d₁ d₂)).words
            ⟨0, by dsimp only [tripleDerivToTripleRun, tripleRunPushConcat]; omega⟩ = a := by
          simp [tripleDerivToTripleRun, tripleRunPushConcat]
        have hL_cat : (List.ofFn (fun t : Fin (r₁.len + 1) ↦
            (tripleDerivToTripleRun (TripleDeriv.push a m₁ m₂ hpush d₁ d₂)).words
              ⟨t.1 + 1, by
                dsimp only [r₁, r₂, tripleDerivToTripleRun, tripleRunPushConcat]; omega⟩)).flatten =
            u₁ := by
          have : (fun t : Fin (r₁.len + 1) ↦
              (tripleDerivToTripleRun (TripleDeriv.push a m₁ m₂ hpush d₁ d₂)).words
                ⟨t.1 + 1, by
                  dsimp only [r₁, r₂, tripleDerivToTripleRun, tripleRunPushConcat]; omega⟩) =
              r₁.words := by
            funext t
            have ht : t.1 < (tripleDerivToTripleRun d₁).len + 1 := t.2
            simp [r₁, tripleDerivToTripleRun, tripleRunPushConcat, ht]
          rw [this, r₁.hcat]
        have hR_cat : (List.ofFn (fun t : Fin (r₁.len + r₂.len + 2 - (r₁.len + 1)) ↦
            (tripleDerivToTripleRun (TripleDeriv.push a m₁ m₂ hpush d₁ d₂)).words
              ⟨r₁.len + 1 + 1 + t.1, by
                have ht2 : t.1 < (tripleDerivToTripleRun d₁).len +
                    (tripleDerivToTripleRun d₂).len + 2 -
                    ((tripleDerivToTripleRun d₁).len + 1) := t.2
                dsimp only [r₁, tripleDerivToTripleRun, tripleRunPushConcat]; omega⟩)).flatten =
            u₂ := by
          refine Eq.trans ?_ r₂.hcat
          congr 1
          apply List.ext_getElem
          · simp; omega
          · intro t h1' h2'
            simp only [List.getElem_ofFn, tripleDerivToTripleRun, tripleRunPushConcat,
              Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, ↓reduceDIte]
            have hnot : ¬ (r₁.len + 1 + 1 + t - 1 < (tripleDerivToTripleRun d₁).len + 1) := by
              dsimp only [r₁]; omega
            simp only [hnot, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only [r₁, r₂]; omega
        have hgen : ∀ (a' : List α) (m₁' m₂' : Fin n) (hp' : 𝒞.trans.pushA i m₁' a' ≠ 0)
            (w₁' w₂' : List α) (ha' : a = a') (hm1' : m₁ = m₁') (hm2' : m₂ = m₂')
            (hw1' : u₁ = w₁') (hw2' : u₂ = w₂')
            (rl : TripleRun 𝒞 m₁' m₂' w₁') (rr : TripleRun 𝒞 m₂' j w₂')
            (hbl : rl.len ≤ b') (hbr : rr.len ≤ b')
            (hcat' : a' ++ w₁' ++ w₂' = a ++ u₁ ++ u₂)
            (hl1 : rl.len = r₁.len) (hl2 : rr.len = r₂.len),
            (∀ t : Fin rl.len, rl.heights t = r₁.heights ⟨t.1, hl1 ▸ t.2⟩) →
            (∀ t : Fin rl.len, rl.states t = r₁.states ⟨t.1, hl1 ▸ t.2⟩) →
            (∀ t : Fin (rl.len + 1), rl.words t = r₁.words ⟨t.1, by omega⟩) →
            (∀ t : Fin rr.len, rr.heights t = r₂.heights ⟨t.1, hl2 ▸ t.2⟩) →
            (∀ t : Fin rr.len, rr.states t = r₂.states ⟨t.1, hl2 ▸ t.2⟩) →
            (∀ t : Fin (rr.len + 1), rr.words t = r₂.words ⟨t.1, by omega⟩) →
            (hcat' ▸ TripleDeriv.push a' m₁' m₂' hp'
              (tripleRunToTripleDerivAux b' rl hbl)
              (tripleRunToTripleDerivAux b' rr hbr) : TripleDeriv 𝒞 i j (a ++ u₁ ++ u₂)) =
            TripleDeriv.push a m₁ m₂ hpush d₁ d₂ := by
          intro a' m₁' m₂' hp' w₁' w₂' ha' hm1' hm2' hw1' hw2' rl rr hbl hbr hcat' hl1 hl2
            hh1 hs1 hwd1 hh2 hs2 hwd2
          subst ha'; subst hm1'; subst hm2'; subst hw1'; subst hw2'
          have hrl : rl = r₁ := TripleRun.eq_of_data hl1 hh1 hs1 hwd1
          have hrr : rr = r₂ := TripleRun.eq_of_data hl2 hh2 hs2 hwd2
          subst hrl; subst hrr
          exact congrArg₂ (TripleDeriv.push a m₁ m₂ hpush)
            (tripleRunToTripleDerivAux_toTripleRun d₁ b' hbl)
            (tripleRunToTripleDerivAux_toTripleRun d₂ b' hbr)
        refine hgen _ _ _ hpush' _ _ hw0.symm hst0.symm hstk.symm hL_cat.symm hR_cat.symm
          _ _ hb1 hb2 hc
          (by dsimp only [tripleRunPushLeft]; omega)
          (by dsimp only [r₁, r₂, tripleRunPushRight, tripleDerivToTripleRun, tripleRunPushConcat]
              omega)
          ?_ ?_ ?_ ?_ ?_ ?_
        · rintro ⟨tv, htv⟩
          dsimp only [r₁, tripleRunPushLeft, tripleDerivToTripleRun, tripleRunPushConcat] at htv ⊢
          have hlt : tv + 1 < (tripleDerivToTripleRun d₁).len + 1 := by omega
          have hlt2 : tv < (tripleDerivToTripleRun d₁).len := by omega
          simp only [hlt, ↓reduceDIte]
          rw [pathVertex_mid 1 0 (tripleDerivToTripleRun d₁).heights hlt2]
          omega
        · rintro ⟨tv, htv⟩
          dsimp only [r₁, tripleRunPushLeft, tripleDerivToTripleRun, tripleRunPushConcat] at htv ⊢
          have hlt : tv + 1 < (tripleDerivToTripleRun d₁).len + 1 := by omega
          have hlt2 : tv < (tripleDerivToTripleRun d₁).len := by omega
          simp only [hlt, ↓reduceDIte]
          rw [pathVertex_mid m₁ m₂ (tripleDerivToTripleRun d₁).states hlt2]
        · rintro ⟨tv, htv⟩
          dsimp only [r₁, tripleRunPushLeft, tripleDerivToTripleRun, tripleRunPushConcat] at htv ⊢
          have hlt : tv + 1 - 1 < (tripleDerivToTripleRun d₁).len + 1 := by omega
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hlt]
          congr 1
        · rintro ⟨tv, htv⟩
          dsimp only [r₁, r₂, tripleRunPushRight, tripleDerivToTripleRun, tripleRunPushConcat]
            at htv ⊢
          have hnot1 : ¬ ((tripleDerivToTripleRun d₁).len + 1 + 1 + tv <
              (tripleDerivToTripleRun d₁).len + 1) := by omega
          have hnot2 : (tripleDerivToTripleRun d₁).len + 1 + 1 + tv ≠
              (tripleDerivToTripleRun d₁).len + 1 := by omega
          simp only [hnot1, hnot2, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
        · rintro ⟨tv, htv⟩
          dsimp only [r₁, r₂, tripleRunPushRight, tripleDerivToTripleRun, tripleRunPushConcat]
            at htv ⊢
          have hnot1 : ¬ ((tripleDerivToTripleRun d₁).len + 1 + 1 + tv <
              (tripleDerivToTripleRun d₁).len + 1) := by omega
          have hnot2 : (tripleDerivToTripleRun d₁).len + 1 + 1 + tv ≠
              (tripleDerivToTripleRun d₁).len + 1 := by omega
          simp only [hnot1, hnot2, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
        · rintro ⟨tv, htv⟩
          dsimp only [r₁, r₂, tripleRunPushRight, tripleDerivToTripleRun, tripleRunPushConcat]
            at htv ⊢
          have hnot0 : (tripleDerivToTripleRun d₁).len + 1 + 1 + tv ≠ 0 := by omega
          have hnot1 : ¬ ((tripleDerivToTripleRun d₁).len + 1 + 1 + tv - 1 <
              (tripleDerivToTripleRun d₁).len + 1) := by omega
          simp only [hnot0, hnot1, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
      exact htr hex.choose hk_val hex.choose_spec.1 hex.choose_spec.2.1 hex.choose_spec.2.2
        _ _ _ _

private theorem TripleRun.cast_eq_of_data
    {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i j : Fin n} {u w' : List α} (hc : w' = u)
    (r' : TripleRun 𝒞 i j w') (r : TripleRun 𝒞 i j u)
    (hl : r'.len = r.len)
    (hh : ∀ t : Fin r'.len, r'.heights t = r.heights ⟨t.1, hl ▸ t.2⟩)
    (hs : ∀ t : Fin r'.len, r'.states t = r.states ⟨t.1, hl ▸ t.2⟩)
    (hw : ∀ t : Fin (r'.len + 1), r'.words t = r.words ⟨t.1, by omega⟩) :
    (hc ▸ r' : TripleRun 𝒞 i j u) = r := by
  subst hc
  exact TripleRun.eq_of_data hl hh hs hw

private theorem toTripleRun_tripleRunToTripleDerivAux
    {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n} :
    ∀ (b : ℕ) {i j : Fin n} {u : List α} (r : TripleRun 𝒞 i j u) (hb : r.len ≤ b),
      tripleDerivToTripleRun (tripleRunToTripleDerivAux b r hb) = r
  | 0, i, j, u, r, hb => by
    have hz : r.len = 0 := Nat.eq_zero_of_le_zero hb
    rw [tripleRunToTripleDerivAux]
    have hcast : ∀ (w' : List α) (hc : w' = u) (d : TripleDeriv 𝒞 i j w'),
        tripleDerivToTripleRun (hc ▸ d) = hc ▸ tripleDerivToTripleRun d := by
      intro w' hc d; subst hc; rfl
    rw [hcast]
    refine TripleRun.cast_eq_of_data _ _ r hz.symm (fun t ↦ t.elim0) (fun t ↦ t.elim0) (fun t ↦ ?_)
    dsimp only [tripleDerivToTripleRun]
    congr 1; apply Fin.ext; dsimp only; omega
  | b + 1, i, j, u, r, hb => by
    rw [tripleRunToTripleDerivAux]
    by_cases hz : r.len = 0
    · rw [dite_eq_left_of_eq_true (eq_true hz)]
      exact toTripleRun_tripleRunToTripleDerivAux 0 r (le_of_eq hz)
    · rw [dite_eq_right_of_eq_false (eq_false hz)]
      have hr : 0 < r.len := Nat.pos_of_ne_zero hz
      by_cases h1 : r.heights ⟨0, hr⟩ = 1
      · rw [dite_eq_left_of_eq_true (eq_true h1)]
        have hcast : ∀ (w' : List α) (hc : w' = u) (d : TripleDeriv 𝒞 i j w'),
            tripleDerivToTripleRun (hc ▸ d) = hc ▸ tripleDerivToTripleRun d := by
          intro w' hc d; subst hc; rfl
        rw [hcast]
        have hih := toTripleRun_tripleRunToTripleDerivAux b (tripleRunKeepSub r hr h1)
          (by dsimp only [tripleRunKeepSub]; omega)
        dsimp only [tripleDerivToTripleRun]
        rw [hih]
        refine TripleRun.cast_eq_of_data _ _ r
          (by dsimp only [tripleRunKeepCons, tripleRunKeepSub]; omega) ?_ ?_ ?_
        · intro t
          dsimp only [tripleRunKeepCons, tripleRunKeepSub] at t ⊢
          cases t using Fin.cases with
          | zero => simp [h1]
          | succ k => simp
        · intro t
          dsimp only [tripleRunKeepCons, tripleRunKeepSub] at t ⊢
          cases t using Fin.cases with
          | zero => simp
          | succ k => simp
        · intro t
          dsimp only [tripleRunKeepCons, tripleRunKeepSub] at t ⊢
          cases t using Fin.cases with
          | zero => simp
          | succ k => simp
      · rw [dite_eq_right_of_eq_false (eq_false h1)]
        have hcast : ∀ (w' : List α) (hc : w' = u) (d : TripleDeriv 𝒞 i j w'),
            tripleDerivToTripleRun (hc ▸ d) = hc ▸ tripleDerivToTripleRun d := by
          intro w' hc d; subst hc; rfl
        rw [hcast]
        have h2 : r.heights ⟨0, hr⟩ = 2 := by
          have hpos := r.height_pos ⟨0, hr⟩
          have hb' := (r.step_height_bounds ⟨0, by omega⟩).1
          simp only [pathVertex_zero, Nat.zero_add, pathVertex_mid 1 0 r.heights hr] at hb'
          omega
        have hex := r.exists_first_height_one hr h2
        set k := hex.choose
        have hk_pos : 1 ≤ k.1 := hex.choose_spec.1
        have hk_eq : r.heights k = 1 := hex.choose_spec.2.1
        have hk_min : ∀ t : Fin r.len, t.1 < k.1 → 2 ≤ r.heights t := hex.choose_spec.2.2
        have hih1 := toTripleRun_tripleRunToTripleDerivAux b
          (tripleRunPushLeft r hr h2 k hk_pos hk_eq hk_min)
          (by dsimp only [tripleRunPushLeft]; omega)
        have hih2 := toTripleRun_tripleRunToTripleDerivAux b
          (tripleRunPushRight r k hk_eq)
          (by dsimp only [tripleRunPushRight]; omega)
        dsimp only [tripleDerivToTripleRun]
        rw [hih1, hih2]
        refine TripleRun.cast_eq_of_data _ _ r
          (by dsimp only [tripleRunPushConcat, tripleRunPushLeft, tripleRunPushRight]; omega)
          ?_ ?_ ?_
        · rintro ⟨tv, htv⟩
          dsimp only [tripleRunPushConcat, tripleRunPushLeft, tripleRunPushRight] at htv ⊢
          by_cases hlt1 : tv < k.1 - 1 + 1
          · rw [dite_eq_left_of_eq_true (eq_true hlt1)]
            cases tv with
            | zero => simp [h2]
            | succ m =>
              rw [pathVertex_mid _ _ _ (by omega)]
              have hge := hk_min ⟨m + 1, by omega⟩ (by dsimp only; omega)
              dsimp only at hge ⊢; omega
          · rw [dite_eq_right_of_eq_false (eq_false hlt1)]
            by_cases heq : tv = k.1 - 1 + 1
            · rw [dite_eq_left_of_eq_true (eq_true heq)]
              have hkeq : (⟨tv, by omega⟩ : Fin r.len) = k := Fin.ext (by dsimp only; omega)
              rw [hkeq, hk_eq]
            · rw [dite_eq_right_of_eq_false (eq_false heq)]
              congr 1; apply Fin.ext; dsimp only; omega
        · rintro ⟨tv, htv⟩
          dsimp only [tripleRunPushConcat, tripleRunPushLeft, tripleRunPushRight] at htv ⊢
          by_cases hlt1 : tv < k.1 - 1 + 1
          · rw [dite_eq_left_of_eq_true (eq_true hlt1)]
            cases tv with
            | zero => simp
            | succ m => rw [pathVertex_mid _ _ _ (by omega)]
          · rw [dite_eq_right_of_eq_false (eq_false hlt1)]
            by_cases heq : tv = k.1 - 1 + 1
            · rw [dite_eq_left_of_eq_true (eq_true heq)]
              congr 1; apply Fin.ext; dsimp only; omega
            · rw [dite_eq_right_of_eq_false (eq_false heq)]
              congr 1; apply Fin.ext; dsimp only; omega
        · rintro ⟨tv, htv⟩
          dsimp only [tripleRunPushConcat, tripleRunPushLeft, tripleRunPushRight] at htv ⊢
          by_cases ht0 : tv = 0
          · rw [dite_eq_left_of_eq_true (eq_true ht0)]
            congr 1; apply Fin.ext; exact ht0.symm
          · rw [dite_eq_right_of_eq_false (eq_false ht0)]
            by_cases hlt1 : tv - 1 < k.1 - 1 + 1
            · rw [dite_eq_left_of_eq_true (eq_true hlt1)]
              congr 1; apply Fin.ext; dsimp only; omega
            · rw [dite_eq_right_of_eq_false (eq_false hlt1)]
              congr 1; apply Fin.ext; dsimp only; omega

/-- Exact bijection between finite roc-automaton runs `TripleRun 𝒞 i j u` and triple leftmost
derivations `TripleDeriv 𝒞 i j u`. -/
noncomputable def tripleRunEquivTripleDeriv
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (i j : Fin n) (u : List α) :
    TripleRun 𝒞 i j u ≃ TripleDeriv 𝒞 i j u where
  toFun r := tripleRunToTripleDerivAux r.len r (le_refl _)
  invFun d := tripleDerivToTripleRun d
  left_inv r := toTripleRun_tripleRunToTripleDerivAux r.len r (le_refl _)
  right_inv d := tripleRunToTripleDerivAux_toTripleRun d _ (le_refl _)

/-- `tripleRunEquivTripleDeriv` preserves the sequence of visited source states. -/
theorem tripleRunEquivTripleDeriv_visitedStates
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (i j : Fin n) (u : List α)
    (r : TripleRun 𝒞 i j u) :
    (tripleRunEquivTripleDeriv 𝒞 i j u r).states = r.visitedStates := by
  have h := tripleDerivToTripleRun_visitedStates (tripleRunEquivTripleDeriv 𝒞 i j u r)
  have hinv := (tripleRunEquivTripleDeriv 𝒞 i j u).left_inv r
  change tripleDerivToTripleRun (tripleRunEquivTripleDeriv 𝒞 i j u r) = r at hinv
  rw [hinv] at h
  exact h.symm

/-- Inverse direction of `tripleRunEquivTripleDeriv_visitedStates`. -/
theorem tripleRunEquivTripleDeriv_symm_visitedStates
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (i j : Fin n) (u : List α)
    (d : TripleDeriv 𝒞 i j u) :
    ((tripleRunEquivTripleDeriv 𝒞 i j u).symm d).visitedStates = d.states := by
  have h := tripleRunEquivTripleDeriv_visitedStates 𝒞 i j u
    ((tripleRunEquivTripleDeriv 𝒞 i j u).symm d)
  rw [(tripleRunEquivTripleDeriv 𝒞 i j u).apply_symm_apply] at h
  exact h.symm

/-- Exact bijection between finite accepting computations `FiniteComputation 𝒞 w` and
`StartFinDeriv 𝒞 w`. -/
noncomputable def finiteComputationEquivStartFinDeriv
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (w : List α) :
    FiniteComputation 𝒞 w ≃ StartFinDeriv 𝒞 w where
  toFun c := ⟨c.m₁, c.m₂, c.a, c.u, c.b, c.hcat, c.hinit,
    tripleRunEquivTripleDeriv 𝒞 c.m₁ c.m₂ c.u c.run⟩
  invFun d := ⟨d.m₁, d.m₂, d.a, d.u, d.b, d.hcat, d.hinit,
    (tripleRunEquivTripleDeriv 𝒞 d.m₁ d.m₂ d.u).symm d.deriv⟩
  left_inv c := by
    cases c
    dsimp only
    rw [(tripleRunEquivTripleDeriv 𝒞 _ _ _).symm_apply_apply]
  right_inv d := by
    cases d
    dsimp only
    rw [(tripleRunEquivTripleDeriv 𝒞 _ _ _).apply_symm_apply]

end FiniteComputations

end Papers.arxiv_1701_08703
