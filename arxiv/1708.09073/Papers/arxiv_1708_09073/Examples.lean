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

public import Papers.arxiv_1708_09073.PolyTime
public import Papers.arxiv_1708_09073.MultiVar
public import Papers.arxiv_1708_09073.AnchorsAndReverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Worked Examples, Source Discrepancy Witnesses, and Non-Vacuity Witnesses

This module formalizes:
1. The worked examples from Cox and Leasure, *Model Checking Regular Language Constraints*
   (`arXiv:1708.09073`): `A₁` / `A₂` (`fig:automaton-aa`, `fig:automaton-aaa`), `B₁`, `B₂`, `B₃`
   (`main.tex:186–240`), `BFA-to-TS` on `B₃` (`main.tex:260–267`), start/end padding
   (`main.tex:314–320`), and practical anchor handling (`main.tex:352–369`).
2. Unconditional counterexample theorems (under standard Lean axioms) witnessing the two minor
   source-text discrepancies documented in `README.md ## Formalization Notes`:
   - `counterexample_literal_bfa_to_nfa` (`main.tex:175`: swapped valuation variables in the
     printed BFA-to-NFA transition relation);
   - `counterexample_literal_anchor_ts` (`main.tex:359–367`: omitted `x = σ_s ∧ Q_B^1` disjunct
     in the printed `Q_B^2'` equation), together with the repaired transition system
     `repairedAnchorTS` matching Figure `fig:automaton-anchored` (`main.tex:407`).
3. Non-degenerate joint-hypothesis non-vacuity witnesses for Theorems 1, 2, 3, and the Section 5
   reversed-BFA decision procedure.

## Main definitions

* `Papers.arxiv_1708_09073.nfaEvenA`, `Papers.arxiv_1708_09073.nfaMult3A`,
  `Papers.arxiv_1708_09073.bfa1`, `Papers.arxiv_1708_09073.bfa2`,
  `Papers.arxiv_1708_09073.bfa3`, `Papers.arxiv_1708_09073.ts3`: worked examples from
  Sections 2–3.
* `Papers.arxiv_1708_09073.nfaAB`: 3-state NFA accepting `{ab}` used to refute the literal
  `main.tex:175` BFA-to-NFA transition relation.
* `Papers.arxiv_1708_09073.anchoredExampleRegex`, `Papers.arxiv_1708_09073.literalAnchorTS`,
  `Papers.arxiv_1708_09073.repairedAnchorTS`: Section 5 anchor-handling example and repair.

## Main results

* `Papers.arxiv_1708_09073.example_bfa1_accepts_even`,
  `Papers.arxiv_1708_09073.example_bfa3_language`,
  `Papers.arxiv_1708_09073.example_ts3_counterexamples`.
* `Papers.arxiv_1708_09073.example_start_end_extension`.
* `Papers.arxiv_1708_09073.counterexample_literal_bfa_to_nfa` (`main.tex:175`).
* `Papers.arxiv_1708_09073.example_anchored_regex_length3`,
  `Papers.arxiv_1708_09073.counterexample_literal_anchor_ts` (`main.tex:359–367`),
  `Papers.arxiv_1708_09073.example_repaired_anchor_ts`.
* `Papers.arxiv_1708_09073.witness_theorem1_and_theorem2`,
  `Papers.arxiv_1708_09073.witness_theorem3_multi_var`.
-/

public section

namespace Papers.arxiv_1708_09073

open Cslib Cslib.Automata Cslib.Automata.Acceptor Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Worked Examples from Sections 2–3 (`main.tex:186–267`) -/

/-- The single symbol `a` in the unary alphabet `Fin 1`. -/
@[expose] def symA : Fin 1 := 0

/-- NFA `A₁` from Figure `fig:automaton-aa` accepting even-length strings `(aa)*`
(`main.tex:186–192`). -/
@[expose] def nfaEvenA : FinNFA (Fin 1) where
  stateCount := 2
  start q := q.val == 0
  accept q := q.val == 0
  step q _ q' := (q.val == 0 && q'.val == 1) || (q.val == 1 && q'.val == 0)

/-- NFA `A₂` from Figure `fig:automaton-aaa` accepting strings of length divisible by `3`, `(aaa)*`
(`main.tex:212–221`). -/
@[expose] def nfaMult3A : FinNFA (Fin 1) where
  stateCount := 3
  start q := q.val == 0
  accept q := q.val == 0
  step q _ q' :=
    (q.val == 0 && q'.val == 1) ||
    (q.val == 1 && q'.val == 2) ||
    (q.val == 2 && q'.val == 0)

/-- BFA `B₁ = NFA-to-BFA(A₁)` (`main.tex:189–191`). -/
@[expose] def bfa1 : BFA (Fin 1) := nfaToBfa nfaEvenA

/-- BFA `B₂ = NFA-to-BFA(A₂)` (`main.tex:217`). -/
@[expose] def bfa2 : BFA (Fin 1) := nfaToBfa nfaMult3A

/-- Combined BFA `B₃ = B₁ᶜ ∪ B₂` (`ex:bfa-combination`, `main.tex:214–220`). -/
@[expose] def bfa3 : BFA (Fin 1) := bfa1.compl.union bfa2

/-- Hardware transition system `BFA-to-TS(B₃)` (`main.tex:260–267`). -/
@[expose] def ts3 : BoolTS (Fin 1) := bfaToTs (List.finRange 1) (Nat.clog 2 1) (finToBits 1) bfa3

private theorem nfaEvenA_mTr_iff (w : List (Fin 1)) (q q' : Fin nfaEvenA.stateCount) :
    nfaEvenA.toCslib.MTr q w q' ↔ (q.val + w.length) % 2 = q'.val := by
  induction w generalizing q with
  | nil =>
    rw [LTS.MTr.nil_iff]
    constructor
    · rintro rfl
      have hq : q.val < 2 := q.isLt
      simp [Nat.mod_eq_of_lt hq]
    · intro h
      have hq : q.val < 2 := q.isLt
      apply Fin.ext
      simpa [Nat.mod_eq_of_lt hq] using h
  | cons a t ih =>
    rw [LTS.MTr.cons_iff]
    constructor
    · rintro ⟨q₁, hstep, hrest⟩
      have hq : q.val < 2 := q.isLt
      have hq₁ : q₁.val < 2 := q₁.isLt
      have h1 : (q.val + 1) % 2 = q₁.val := by
        change nfaEvenA.step q a q₁ = true at hstep
        simp only [nfaEvenA] at hstep
        rcases q with ⟨v, hv⟩
        rcases q₁ with ⟨v₁, hv₁⟩
        change v < 2 at hv; change v₁ < 2 at hv₁
        interval_cases v <;> interval_cases v₁ <;> simp at hstep ⊢
      have h2 := (ih q₁).mp hrest
      simp only [List.length_cons]
      omega
    · intro h
      let q₁ : Fin nfaEvenA.stateCount := ⟨(q.val + 1) % 2, Nat.mod_lt _ (by decide)⟩
      refine ⟨q₁, ?_, (ih q₁).mpr ?_⟩
      · change nfaEvenA.step q a q₁ = true
        simp only [nfaEvenA, q₁]
        rcases q with ⟨v, hv⟩
        change v < 2 at hv
        interval_cases v <;> simp
      · simp only [q₁, List.length_cons] at h ⊢
        omega

private theorem nfaMult3A_mTr_iff (w : List (Fin 1)) (q q' : Fin nfaMult3A.stateCount) :
    nfaMult3A.toCslib.MTr q w q' ↔ (q.val + w.length) % 3 = q'.val := by
  induction w generalizing q with
  | nil =>
    rw [LTS.MTr.nil_iff]
    constructor
    · rintro rfl
      have hq : q.val < 3 := q.isLt
      simp [Nat.mod_eq_of_lt hq]
    · intro h
      have hq : q.val < 3 := q.isLt
      apply Fin.ext
      simpa [Nat.mod_eq_of_lt hq] using h
  | cons a t ih =>
    rw [LTS.MTr.cons_iff]
    constructor
    · rintro ⟨q₁, hstep, hrest⟩
      have h1 : (q.val + 1) % 3 = q₁.val := by
        change nfaMult3A.step q a q₁ = true at hstep
        simp only [nfaMult3A] at hstep
        rcases q with ⟨v, hv⟩
        rcases q₁ with ⟨v₁, hv₁⟩
        change v < 3 at hv; change v₁ < 3 at hv₁
        interval_cases v <;> interval_cases v₁ <;> simp at hstep ⊢
      have h2 := (ih q₁).mp hrest
      simp only [List.length_cons]
      omega
    · intro h
      let q₁ : Fin nfaMult3A.stateCount := ⟨(q.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
      refine ⟨q₁, ?_, (ih q₁).mpr ?_⟩
      · change nfaMult3A.step q a q₁ = true
        simp only [nfaMult3A, q₁]
        rcases q with ⟨v, hv⟩
        change v < 3 at hv
        interval_cases v <;> simp
      · simp only [q₁, List.length_cons] at h ⊢
        omega

/-- `A₁` and `B₁` accept exactly the even-length strings over `{a}` (`main.tex:195`). -/
theorem example_bfa1_accepts_even (w : List (Fin 1)) :
    w ∈ language bfa1.toNFA ↔ w.length % 2 = 0 := by
  rw [bfa1, language_nfaToBfa, FinNFA.mem_language_iff]
  let z0 : Fin nfaEvenA.stateCount := ⟨0, by decide⟩
  constructor
  · rintro ⟨q₀, h₀, q', h', hm⟩
    have hq₀ : q₀ = z0 := by
      apply Fin.ext; simpa [nfaEvenA, z0] using h₀
    have hq' : q' = z0 := by
      apply Fin.ext; simpa [nfaEvenA, z0] using h'
    subst hq₀; subst hq'
    simpa [z0] using (nfaEvenA_mTr_iff w z0 z0).mp hm
  · intro h
    exact ⟨z0, rfl, z0, rfl, (nfaEvenA_mTr_iff w z0 z0).mpr (by simpa [z0] using h)⟩

/-- Substitution trace of `B₁` (`main.tex:194–200`): `""` and `"aa"` are accepted, `"a"` is
rejected. -/
theorem example_bfa1_substitution_trace :
    bfa1.acceptsSubst [] ∧ ¬ bfa1.acceptsSubst [symA] ∧ bfa1.acceptsSubst [symA, symA] := by
  simp only [← BFA.mem_language_toNFA_iff_acceptsSubst, example_bfa1_accepts_even,
    List.length_nil, List.length_cons]
  decide

/-- `A₂` and `B₂` accept exactly strings of length divisible by `3` (`main.tex:217`). -/
theorem example_bfa2_accepts_mult3 (w : List (Fin 1)) :
    w ∈ language bfa2.toNFA ↔ w.length % 3 = 0 := by
  rw [bfa2, language_nfaToBfa, FinNFA.mem_language_iff]
  let z0 : Fin nfaMult3A.stateCount := ⟨0, by decide⟩
  constructor
  · rintro ⟨q₀, h₀, q', h', hm⟩
    have hq₀ : q₀ = z0 := by
      apply Fin.ext; simpa [nfaMult3A, z0] using h₀
    have hq' : q' = z0 := by
      apply Fin.ext; simpa [nfaMult3A, z0] using h'
    subst hq₀; subst hq'
    simpa [z0] using (nfaMult3A_mTr_iff w z0 z0).mp hm
  · intro h
    exact ⟨z0, rfl, z0, rfl, (nfaMult3A_mTr_iff w z0 z0).mpr (by simpa [z0] using h)⟩

/-- Combined BFA `B₃ = B₁ᶜ ∪ B₂` accepts strings whose length is odd or divisible by `3`
(`ex:bfa-combination`, `main.tex:212–221, 235–240`). -/
theorem example_bfa3_language (w : List (Fin 1)) :
    w ∈ language bfa3.toNFA ↔ w.length % 2 ≠ 0 ∨ w.length % 3 = 0 := by
  rw [bfa3, BFA.language_union, BFA.language_compl, Language.mem_add]
  change (w ∉ language bfa1.toNFA) ∨ (w ∈ language bfa2.toNFA) ↔ _
  rw [example_bfa1_accepts_even, example_bfa2_accepts_mult3]

/-- Counterexample characterization for `ts3 = BFA-to-TS(B₃)` (`main.tex:260–267`):
`a` and `aaaaaa` are counterexamples, while `aa` satisfies the safety invariant. -/
theorem example_ts3_counterexamples :
    IsCounterexample ts3.toNA ts3.propSet [symA] ∧
    ¬ IsCounterexample ts3.toNA ts3.propSet [symA, symA] ∧
    IsCounterexample ts3.toNA ts3.propSet [symA, symA, symA, symA, symA, symA] := by
  have hiff : ∀ w, IsCounterexample ts3.toNA ts3.propSet w ↔
      w.length % 2 ≠ 0 ∨ w.length % 3 = 0 := by
    intro w
    rw [ts3, isCounterexample_bfaToTs_iff (fun a => List.mem_finRange a) (finToBits_injective 1),
      example_bfa3_language]
  simp only [hiff, List.length_cons, List.length_nil]
  decide

/-! ### Worked Example from Section 4.1: Start and End Extension (`main.tex:314–320`) -/

/-- Start-and-end padding example (`main.tex:314–320`):
`x₁ = σ_s · a · a · σ_e · σ_e` and `x₂ = σ_s · a · a · a · σ_e` have equal length `5`,
belong to `extend(A₁)` and `extend(A₂)` respectively, and strip to `aa` and `aaa`. -/
theorem example_start_end_extension :
    let x₁ : List (ExtSym (Fin 1)) := [.startSym, .sym symA, .sym symA, .endSym, .endSym]
    let x₂ : List (ExtSym (Fin 1)) := [.startSym, .sym symA, .sym symA, .sym symA, .endSym]
    x₁.length = x₂.length ∧
    x₁ ∈ (extendFinNFA nfaEvenA).language ∧
    x₂ ∈ (extendFinNFA nfaMult3A).language ∧
    stripExt x₁ = [symA, symA] ∧
    stripExt x₂ = [symA, symA, symA] := by
  dsimp only
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · rw [mem_language_extendFinNFA_iff]
    refine ⟨1, 2, [symA, symA], by omega, by omega, ?_, rfl⟩
    rw [← language_nfaToBfa, ← bfa1, example_bfa1_accepts_even]
    decide
  · rw [mem_language_extendFinNFA_iff]
    refine ⟨1, 1, [symA, symA, symA], by omega, by omega, ?_, rfl⟩
    rw [← language_nfaToBfa, ← bfa2, example_bfa2_accepts_mult3]
    decide
  · exact stripExt_padded 1 2 [symA, symA]
  · exact stripExt_padded 1 1 [symA, symA, symA]

/-! ### Source Discrepancy Witness 1: Literal BFA-to-NFA (`main.tex:175`) -/

/-- A 3-state NFA over `{0, 1}` accepting the singleton language `{[0, 1]}`. -/
@[expose] def nfaAB : FinNFA (Fin 2) where
  stateCount := 3
  start q := q.val == 0
  accept q := q.val == 2
  step q a q' :=
    (q.val == 0 && a.val == 0 && q'.val == 1) ||
    (q.val == 1 && a.val == 1 && q'.val == 2)

/-- **Counterexample to the literal BFA-to-NFA transition relation at `main.tex:175`**:
for the 3-state NFA `nfaAB` accepting `{[0, 1]}`, its BFA `B = nfaToBfa nfaAB` accepts `[0, 1]`
under both substitution semantics (`B.acceptsSubst`, `main.tex:178`) and the backward-functional
interpretation `B.toNFA`, whereas under the literal swapped relation `B.toNFALiteralSource`
(`∀ q, z q = Δ̃(q, σ)(y)`, `main.tex:175`), `B.toNFALiteralSource` accepts **no** non-empty word
and in fact has empty language (`[0, 1] ∉ language B.toNFALiteralSource`). -/
theorem counterexample_literal_bfa_to_nfa :
    let B := nfaToBfa nfaAB
    [(0 : Fin 2), 1] ∈ nfaAB.language ∧
    B.acceptsSubst [(0 : Fin 2), 1] ∧
    [(0 : Fin 2), 1] ∈ language B.toNFA ∧
    [(0 : Fin 2), 1] ∉ language B.toNFALiteralSource := by
  dsimp only
  have hmem : [(0 : Fin 2), 1] ∈ nfaAB.language := by
    rw [FinNFA.mem_language_iff]
    let q0 : Fin nfaAB.stateCount := ⟨0, by decide⟩
    let q1 : Fin nfaAB.stateCount := ⟨1, by decide⟩
    let q2 : Fin nfaAB.stateCount := ⟨2, by decide⟩
    refine ⟨q0, rfl, q2, rfl, ?_⟩
    exact LTS.MTr.stepL (s2 := q1) rfl (LTS.MTr.stepL (s2 := q2) rfl LTS.MTr.refl)
  have hbfa : [(0 : Fin 2), 1] ∈ language (nfaToBfa nfaAB).toNFA := by
    rwa [language_nfaToBfa]
  refine ⟨hmem, (BFA.mem_language_toNFA_iff_acceptsSubst _).mp hbfa, hbfa, ?_⟩
  intro hlit
  rcases hlit with ⟨y, _, z, hz, hmtr⟩
  have hzf : z = (nfaToBfa nfaAB).final := Set.mem_singleton_iff.mp hz
  subst hzf
  obtain ⟨u, _, hmtr1⟩ := LTS.MTr.cons_iff.mp hmtr
  obtain ⟨v, hstep2, hmtr0⟩ := LTS.MTr.cons_iff.mp hmtr1
  have hv : v = (nfaToBfa nfaAB).final :=
    (LTS.MTr.nil_iff (nfaToBfa nfaAB).toNFALiteralSource.toLTS v _).mp hmtr0
  subst hv
  let q2 : Fin (nfaToBfa nfaAB).stateCount := ⟨2, by decide⟩
  have hq2 := hstep2 q2
  have hfalse : ((nfaToBfa nfaAB).trans q2 (1 : Fin 2)).eval interpretation u = false := rfl
  have htrue : (nfaToBfa nfaAB).final q2 = true := rfl
  rw [htrue, hfalse] at hq2
  exact Bool.false_ne_true hq2.symm

/-! ### Worked Example 7 and Source Discrepancy Witness 2: Practical Anchor Handling
(`main.tex:352–369`) -/

/-- Character `a` in the 3-symbol alphabet `{a, b, c} = Fin 3`. -/
@[expose] def chA : Fin 3 := 0
/-- Character `b` in the 3-symbol alphabet `{a, b, c} = Fin 3`. -/
@[expose] def chB : Fin 3 := 1
/-- Character `c` in the 3-symbol alphabet `{a, b, c} = Fin 3`. -/
@[expose] def chC : Fin 3 := 2

/-- The anchored regular expression `(a | (^ · b) | (c · $))*` from Example *Practical anchor
handling* (`main.tex:353`). -/
@[expose] def anchoredExampleRegex : AnchoredRegex (Fin 3) :=
  .star (.plus (.char chA)
    (.plus (.comp .startAnchor (.char chB)) (.comp (.char chC) .endAnchor)))

private theorem anchoredExample_body_matchesAt (w : List (Fin 3)) (i j : ℕ) :
    (AnchoredRegex.plus (.char chA)
      (.plus (.comp .startAnchor (.char chB)) (.comp (.char chC) .endAnchor))).MatchesAt w i j ↔
      (j = i + 1 ∧ i < w.length ∧
        (w[i]? = some chA ∨ (i = 0 ∧ w[i]? = some chB) ∨
          (j = w.length ∧ w[i]? = some chC))) := by
  simp only [AnchoredRegex.matchesAt_plus, AnchoredRegex.matchesAt_char,
    AnchoredRegex.matchesAt_comp, AnchoredRegex.matchesAt_startAnchor,
    AnchoredRegex.matchesAt_endAnchor, List.getElem?_eq_some_iff]
  constructor
  · rintro (⟨heq, hlt, hch⟩ | (⟨k, ⟨rfl, rfl⟩, heq, hlt, hch⟩ | ⟨k, ⟨heq, hlt, hch⟩, hk, hlen⟩))
    · exact ⟨heq, hlt, .inl ⟨hlt, hch⟩⟩
    · exact ⟨heq, hlt, .inr (.inl ⟨rfl, hlt, hch⟩)⟩
    · exact ⟨hlen.trans (hk.symm.trans heq), hlt, .inr (.inr ⟨hlen, hlt, hch⟩)⟩
  · rintro ⟨rfl, hlt, ⟨_, hch⟩ | ⟨rfl, _, hch⟩ | ⟨hlen, _, hch⟩⟩
    · exact .inl ⟨rfl, hlt, hch⟩
    · exact .inr (.inl ⟨0, ⟨rfl, rfl⟩, rfl, hlt, hch⟩)
    · exact .inr (.inr ⟨i + 1, ⟨rfl, hlt, hch⟩, hlen, hlen⟩)

private theorem anchoredExample_matchesAt_iff (w : List (Fin 3)) (i j : ℕ) :
    anchoredExampleRegex.MatchesAt w i j ↔
      i ≤ j ∧ j ≤ w.length ∧
        ∀ p, i ≤ p → p < j →
          w[p]? = some chA ∨ (p = 0 ∧ w[p]? = some chB) ∨
            (p + 1 = w.length ∧ w[p]? = some chC) := by
  unfold anchoredExampleRegex
  simp only [AnchoredRegex.matchesAt_star]
  constructor
  · rintro ⟨hi, hrt⟩
    induction hrt using Relation.ReflTransGen.head_induction_on with
    | refl =>
      exact ⟨le_rfl, hi, fun p h1 h2 => (Nat.not_lt_of_ge h1 h2).elim⟩
    | @head u v hbody _ ih =>
      obtain ⟨rfl, hlt, hpos⟩ := (anchoredExample_body_matchesAt w u v).mp hbody
      obtain ⟨hle, hlelen, hall⟩ := ih (by omega)
      refine ⟨by omega, hlelen, fun p hp1 hp2 => ?_⟩
      by_cases hpeq : p = u
      · subst hpeq; exact hpos
      · exact hall p (by omega) hp2
  · rintro ⟨hle, hlen, hall⟩
    refine ⟨by omega, ?_⟩
    have hdiff : ∀ d i, i + d ≤ w.length →
        (∀ p, i ≤ p → p < i + d →
          w[p]? = some chA ∨ (p = 0 ∧ w[p]? = some chB) ∨
            (p + 1 = w.length ∧ w[p]? = some chC)) →
        Relation.ReflTransGen
          (fun u v => (AnchoredRegex.plus (.char chA)
            (.plus (.comp .startAnchor (.char chB))
              (.comp (.char chC) .endAnchor))).MatchesAt w u v)
          i (i + d) := by
      intro d
      induction d with
      | zero =>
        intro i _ _
        exact Relation.ReflTransGen.refl
      | succ d ih =>
        intro i hi hcond
        have hstep := (anchoredExample_body_matchesAt w i (i + 1)).mpr
          ⟨rfl, by omega, hcond i le_rfl (by omega)⟩
        have hrest := ih (i + 1) (by omega) (fun p hp1 hp2 => hcond p (by omega) (by omega))
        have heq : i + (d + 1) = i + 1 + d := by omega
        rw [heq]
        exact Relation.ReflTransGen.head hstep hrest
    have heq : j = i + (j - i) := by omega
    rw [heq]
    exact hdiff (j - i) i (by omega) (fun p hp1 hp2 => hall p hp1 (by omega))

/-- **Example *Practical anchor handling* (`main.tex:353`)**:
a length-3 string over `{a, b, c}` matches `(a | (^ · b) | (c · $))*` iff it is one of
`aaa`, `baa`, `aac`, `bac` (and in particular `cab` does not match). -/
theorem example_anchored_regex_length3 (c₀ c₁ c₂ : Fin 3) :
    anchoredExampleRegex.Matches [c₀, c₁, c₂] ↔
      [c₀, c₁, c₂] = [chA, chA, chA] ∨
      [c₀, c₁, c₂] = [chB, chA, chA] ∨
      [c₀, c₁, c₂] = [chA, chA, chC] ∨
      [c₀, c₁, c₂] = [chB, chA, chC] := by
  rw [AnchoredRegex.matches_iff, anchoredExample_matchesAt_iff]
  have hchar : (0 ≤ [c₀, c₁, c₂].length ∧ [c₀, c₁, c₂].length ≤ [c₀, c₁, c₂].length ∧
      ∀ p, 0 ≤ p → p < [c₀, c₁, c₂].length →
        [c₀, c₁, c₂][p]? = some chA ∨ (p = 0 ∧ [c₀, c₁, c₂][p]? = some chB) ∨
          (p + 1 = [c₀, c₁, c₂].length ∧ [c₀, c₁, c₂][p]? = some chC)) ↔
      ((c₀ = chA ∨ c₀ = chB) ∧ c₁ = chA ∧ (c₂ = chA ∨ c₂ = chC)) := by
    constructor
    · rintro ⟨_, _, hall⟩
      have h0 := hall 0 (by omega) (by simp)
      have h1 := hall 1 (by omega) (by simp)
      have h2 := hall 2 (by omega) (by simp)
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.length_cons,
        List.length_nil, Option.some.injEq] at h0 h1 h2
      refine ⟨?_, ?_, ?_⟩ <;> omega
    · rintro ⟨h0, h1, h2⟩
      refine ⟨Nat.zero_le _, le_rfl, fun p _ hp => ?_⟩
      simp only [List.length_cons, List.length_nil] at hp
      interval_cases p <;> simp [h0, h1, h2]
  rw [hchar]
  fin_cases c₀ <;> fin_cases c₁ <;> fin_cases c₂ <;> decide

/-- State `(q₁, q₂, q₄, q₅, hist)` of the reversed history-register transition system in
Example *Practical anchor handling* (`main.tex:359–367`). -/
abbrev AnchorTSState := Bool × Bool × Bool × Bool × ExtSym (Fin 3)

/-- Safety property `P = ¬Q_B^5` from `main.tex:359`. -/
@[expose] def anchorProp : Set AnchorTSState :=
  { s | s.2.2.2.1 = false }

/-- Initial state `(Q_B^1=1, Q_B^2=0, Q_B^4=0, Q_B^5=0, Q_B^Σ=σ_s)` from `main.tex:359`. -/
@[expose] def anchorInitState : AnchorTSState :=
  (true, false, false, false, .startSym)

/-- Literal transition function printed at `main.tex:360–367`, where `Q_B^2'` omits the incoming
disjunct `(x = σ_s ∧ Q_B^1)` corresponding to edge `1 --σ_s--> 2` in Figure
`fig:automaton-anchored` (`main.tex:407`). -/
@[expose] def literalAnchorStep (s : AnchorTSState) (x : ExtSym (Fin 3)) : AnchorTSState :=
  let (q₁, q₂, q₄, q₅, hist) := s
  (decide (x = .startSym) && q₁,
   (decide (x = .sym chA) && q₂) ||
     (decide (x = .sym chB) && decide (hist = .startSym) && q₂),
   decide (x = .sym chC) && q₂,
   (decide (x = .endSym) && q₅) ||
     (decide (x = .endSym) && q₄) ||
     (decide (x = .endSym) && q₂),
   x)

/-- Literal transition system printed at `main.tex:359–367`. -/
@[expose] def literalAnchorTS : NA AnchorTSState (ExtSym (Fin 3)) where
  Tr s x s' := s' = literalAnchorStep s x
  start := { anchorInitState }

/-- Repaired transition function restoring `(x = σ_s ∧ Q_B^1)` into `Q_B^2'` to match Figure
`fig:automaton-anchored` (`main.tex:407`). -/
@[expose] def repairedAnchorStep (s : AnchorTSState) (x : ExtSym (Fin 3)) : AnchorTSState :=
  let (q₁, q₂, q₄, q₅, hist) := s
  (decide (x = .startSym) && q₁,
   (decide (x = .startSym) && q₁) ||
     (decide (x = .sym chA) && q₂) ||
     (decide (x = .sym chB) && decide (hist = .startSym) && q₂),
   decide (x = .sym chC) && q₂,
   (decide (x = .endSym) && q₅) ||
     (decide (x = .endSym) && q₄) ||
     (decide (x = .endSym) && q₂),
   x)

/-- Repaired deterministic transition system for Example *Practical anchor handling*
(`main.tex:359–367, 407`). -/
@[expose] def repairedAnchorTS : NA AnchorTSState (ExtSym (Fin 3)) where
  Tr s x s' := s' = repairedAnchorStep s x
  start := { anchorInitState }

/-- **Counterexample to the literal displayed transition equation at `main.tex:359–367`**:
because the printed equation for `Q_B^2'` omits the `(x = σ_s ∧ Q_B^1)` disjunct from Figure
`fig:automaton-anchored` (`main.tex:407`), `Q_B^2 = Q_B^4 = Q_B^5 = false` is preserved by every
transition from `anchorInitState`. Hence `P = ¬Q_B^5` is unconditionally invariant in
`literalAnchorTS`, and in particular the valid padded match `σ_s · a · a · a · σ_e` is **not** a
counterexample. -/
theorem counterexample_literal_anchor_ts :
    IsInvariantValid literalAnchorTS anchorProp ∧
    ¬ IsCounterexample literalAnchorTS anchorProp
        [.startSym, .sym chA, .sym chA, .sym chA, .endSym] := by
  have hinv : ∀ (w : List (ExtSym (Fin 3))) (s s' : AnchorTSState),
      s.2.1 = false → s.2.2.1 = false → s.2.2.2.1 = false →
      literalAnchorTS.MTr s w s' →
      s'.2.1 = false ∧ s'.2.2.1 = false ∧ s'.2.2.2.1 = false := by
    intro w
    induction w with
    | nil =>
      intro s s' h2 h4 h5 hm
      have hss := (LTS.MTr.nil_iff literalAnchorTS.toLTS s s').mp hm
      subst hss
      exact ⟨h2, h4, h5⟩
    | cons a t ih =>
      intro s s' h2 h4 h5 hm
      obtain ⟨u, rfl, hrest⟩ := LTS.MTr.cons_iff.mp hm
      rcases s with ⟨q₁, q₂, q₄, q₅, hist⟩
      dsimp only at h2 h4 h5
      subst h2; subst h4; subst h5
      exact ih _ s' (by simp [literalAnchorStep]) (by simp [literalAnchorStep])
        (by simp [literalAnchorStep]) hrest
  have hvalid : IsInvariantValid literalAnchorTS anchorProp := by
    intro s hs w s' hm
    have hinit : s = anchorInitState := Set.mem_singleton_iff.mp hs
    subst hinit
    exact (hinv w anchorInitState s' rfl rfl rfl hm).2.2
  refine ⟨hvalid, ?_⟩
  intro hcex
  exact isInvariantValid_iff_not_exists_counterexample.mp hvalid ⟨_, hcex⟩

private theorem repairedAnchorTS_mTr_iff (w : List (ExtSym (Fin 3))) (s s' : AnchorTSState) :
    repairedAnchorTS.MTr s w s' ↔ s' = w.foldl repairedAnchorStep s := by
  induction w generalizing s with
  | nil =>
    simpa [List.foldl_nil] using (LTS.MTr.nil_iff repairedAnchorTS.toLTS s s').trans eq_comm
  | cons a t ih =>
    rw [LTS.MTr.cons_iff, List.foldl_cons]
    constructor
    · rintro ⟨u, rfl, hrest⟩
      exact (ih (repairedAnchorStep s a)).mp hrest
    · rintro rfl
      exact ⟨repairedAnchorStep s a, rfl, (ih _).mpr rfl⟩

/-- **Repaired Section 5 transition system (`main.tex:359–367, 407`)**:
`repairedAnchorTS` is deterministic, yields counterexamples for padded `aaa`, `baa`, `aac`, `bac`,
and rejects padded `cab`. -/
theorem example_repaired_anchor_ts :
    let pad (w : List (Fin 3)) : List (ExtSym (Fin 3)) :=
      [.startSym] ++ w.map .sym ++ [.endSym]
    repairedAnchorTS.toLTS.Deterministic ∧
    IsCounterexample repairedAnchorTS anchorProp (pad [chA, chA, chA]) ∧
    IsCounterexample repairedAnchorTS anchorProp (pad [chB, chA, chA]) ∧
    IsCounterexample repairedAnchorTS anchorProp (pad [chA, chA, chC]) ∧
    IsCounterexample repairedAnchorTS anchorProp (pad [chB, chA, chC]) ∧
    ¬ IsCounterexample repairedAnchorTS anchorProp (pad [chC, chA, chB]) := by
  dsimp only
  have hdet : repairedAnchorTS.toLTS.Deterministic :=
    ⟨fun _ _ _ _ h₁ h₂ => h₁.trans h₂.symm⟩
  have hcex_iff : ∀ u : List (ExtSym (Fin 3)),
      IsCounterexample repairedAnchorTS anchorProp u ↔
        (u.foldl repairedAnchorStep anchorInitState).2.2.2.1 = true := by
    intro u
    rw [isCounterexample_iff]
    simp only [repairedAnchorTS_mTr_iff, anchorProp, Set.mem_ofPred_eq, Bool.not_eq_false]
    change (∃ q₀ ∈ ({anchorInitState} : Set AnchorTSState),
      ∃ q, q = u.foldl repairedAnchorStep q₀ ∧ q.2.2.2.1 = true) ↔ _
    simp
  refine ⟨hdet, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcex_iff]; simp [repairedAnchorStep, anchorInitState, chA, chB, chC]
  · rw [hcex_iff]; simp [repairedAnchorStep, anchorInitState, chA, chB, chC]
  · rw [hcex_iff]; simp [repairedAnchorStep, anchorInitState, chA, chB, chC]
  · rw [hcex_iff]; simp [repairedAnchorStep, anchorInitState, chA, chB, chC]
  · rw [hcex_iff]; simp [repairedAnchorStep, anchorInitState, chA, chB, chC]

/-! ### Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses for Theorems 1–3 -/

/-- Non-degenerate joint-hypothesis witness for **Theorem 1** (`smtToTsFin_size_le`,
`polynomial_time_encoding`), **Theorem 2** (`decision_procedure_single_var_fin`), and
**Section 5** (`decision_procedure_rev_single_var`) over a 2-symbol alphabet (`Fin 2`):
`φ = (x ∈ L(0*)) ∧ ¬(x ∈ L(ε))` has `smtToTsFin 2 φ` accepting `[0, 0]`, rejecting `[]` and
`[0, 1]`, and obeying the explicit polynomial size bound. -/
theorem witness_theorem1_and_theorem2 :
    let φ : SingleSmtFormula (Fin 2) := .and (.mem (.star (.char 0))) (.not (.mem .epsilon))
    let T := smtToTsFin 2 φ
    let Trev := revSmtToTs (List.finRange 2) (Nat.clog 2 2) (finToBits 2) φ
    φ.Satisfies [(0 : Fin 2), 0] ∧
    ¬ φ.Satisfies ([] : List (Fin 2)) ∧
    ¬ φ.Satisfies [(0 : Fin 2), 1] ∧
    IsCounterexample T.toNA T.propSet [(0 : Fin 2), 0] ∧
    ¬ IsCounterexample T.toNA T.propSet [] ∧
    IsCounterexample Trev.toNA Trev.propSet [(0 : Fin 2), 0] ∧
    Trev.toNA.toLTS.Deterministic ∧
    T.size ≤ Nat.clog 2 2 + 9 * φ.size + 2 +
      2 * φ.size * (2 * 2 * (2 * φ.size + 2 * Nat.clog 2 2 + 4) + 8) ∧
    Cslib.WordRAM.UniformComputableListInPolyTime .standard
      (fun ψ : SingleSmtFormula (Fin 2) => encodeTSList (smtToTsFin 2 ψ))
      (fun _ ψ => smtToRPN ψ) SingleSmtFormula.size := by
  dsimp only
  have hsat :
      (SingleSmtFormula.and (.mem (.star (.char (0 : Fin 2)))) (.not (.mem .epsilon))).Satisfies
        [(0 : Fin 2), 0] := by
    refine ⟨?_, ?_⟩
    · simp only [SingleSmtFormula.satisfies_mem, RegularExpression.matches'_star,
        Language.mem_kstar]
      refine ⟨[[(0 : Fin 2)], [0]], rfl, ?_⟩
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> simp
    · simp [SingleSmtFormula.satisfies_not, SingleSmtFormula.satisfies_mem,
        RegularExpression.matches']
  have hnot_nil : ¬ (SingleSmtFormula.and (.mem (.star (.char (0 : Fin 2))))
      (.not (.mem .epsilon))).Satisfies [] := by
    rintro ⟨_, hne⟩
    exact hne (by simp [SingleSmtFormula.satisfies_mem, RegularExpression.matches'])
  have hnot_01 : ¬ (SingleSmtFormula.and (.mem (.star (.char (0 : Fin 2))))
      (.not (.mem .epsilon))).Satisfies [(0 : Fin 2), 1] := by
    rintro ⟨hstar, _⟩
    simp only [SingleSmtFormula.satisfies_mem, RegularExpression.matches'_star,
      Language.mem_kstar] at hstar
    rcases hstar with ⟨L, hjoin, hL⟩
    have hmem1 : (1 : Fin 2) ∈ L.flatten := by rw [← hjoin]; simp
    rw [List.mem_flatten] at hmem1
    rcases hmem1 with ⟨w, hwL, h1w⟩
    have hw : w = [(0 : Fin 2)] := by simpa [RegularExpression.matches'] using hL w hwL
    subst hw
    simp at h1w
  refine ⟨hsat, hnot_nil, hnot_01, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (decision_procedure_single_var_fin 2 _ _).mp hsat
  · exact mt (decision_procedure_single_var_fin 2 _ _).mpr hnot_nil
  · exact (decision_procedure_rev_single_var (fun a => List.mem_finRange a)
      (finToBits_injective 2) _ _).mp hsat
  · exact revBfaToTs_deterministic (fun a => List.mem_finRange a) (finToBits_injective 2) _
  · exact smtToTsFin_size_le 2 _
  · exact polynomial_time_encoding 2

/-- Non-degenerate joint-hypothesis witness for **Theorem 3 (Multi-variable decision procedure)**
(`decision_procedure_multi_var`, `main.tex:332–334`) with two distinct variables (`Fin 2`), a
non-trivial alphabet `Fin 2`, and a satisfying assignment whose components have **different**
lengths (`ρ 0 = [0, 0]` of length `2`, `ρ 1 = [1]` of length `1`), confirming both satisfiability
and the existence of a valid padded counterexample in `mvSmtToTs`. -/
theorem witness_theorem3_multi_var :
    let α : Fin 2 → Type := fun _ => Fin 2
    let φ : SmtFormula (Fin 2) α :=
      .and (.mem 0 (.comp (.char 0) (.star (.char 0)))) (.not (.mem 1 (.star (.char 0))))
    let extList : List (ExtSym (Fin 2)) := [.startSym, .sym 0, .sym 1, .endSym]
    let syms : List (∀ v : Fin 2, ExtSym (α v)) :=
      extList.flatMap fun e₀ => extList.map fun e₁ =>
        fun v : Fin 2 => if v = 0 then e₀ else e₁
    let enc1 : ExtSym (Fin 2) → Bool × Bool := fun
      | .startSym => (false, false)
      | .sym 0 => (true, false)
      | .sym 1 => (false, true)
      | .endSym => (true, true)
    let enc : (∀ v : Fin 2, ExtSym (α v)) → Fin 4 → Bool := fun x j =>
      match j.val with
      | 0 => (enc1 (x 0)).1
      | 1 => (enc1 (x 0)).2
      | 2 => (enc1 (x 1)).1
      | _ => (enc1 (x 1)).2
    let T := mvSmtToTs (List.finRange 2) syms 4 enc φ
    (∃ ρ : ∀ v : Fin 2, List (α v),
      (ρ 0).length ≠ (ρ 1).length ∧ φ.Satisfies ρ) ∧
    (∃ xbar, IsCounterexample T.toNA T.propSet xbar) := by
  dsimp only
  let α : Fin 2 → Type := fun _ => Fin 2
  let φ : SmtFormula (Fin 2) α :=
    .and (.mem 0 (.comp (.char 0) (.star (.char 0)))) (.not (.mem 1 (.star (.char 0))))
  let ρ : ∀ v : Fin 2, List (α v) := fun v => if v.val = 0 then [0, 0] else [1]
  have hsat : φ.Satisfies ρ := by
    refine ⟨?_, ?_⟩
    · simp only [SmtFormula.satisfies_mem, RegularExpression.matches', Language.mem_mul,
        Language.mem_kstar, ρ]
      refine ⟨[(0 : Fin 2)], rfl, [(0 : Fin 2)], ⟨[[(0 : Fin 2)]], rfl, ?_⟩, rfl⟩
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl
      rfl
    · simp only [SmtFormula.satisfies_not, SmtFormula.satisfies_mem,
        RegularExpression.matches'_star, Language.mem_kstar]
      rintro ⟨L, hjoin, hL⟩
      have hmem1 : (1 : Fin 2) ∈ L.flatten := by rw [← hjoin]; simp [ρ]
      rw [List.mem_flatten] at hmem1
      rcases hmem1 with ⟨w, hwL, h1w⟩
      have hw : w = [(0 : Fin 2)] := by simpa [RegularExpression.matches'] using hL w hwL
      subst hw
      simp at h1w
  have hlen : (ρ 0).length ≠ (ρ 1).length := by decide
  refine ⟨⟨ρ, hlen, hsat⟩, ?_⟩
  have hvars : ∀ v : Fin 2, v ∈ List.finRange 2 := fun v => List.mem_finRange v
  let extList : List (ExtSym (Fin 2)) := [.startSym, .sym 0, .sym 1, .endSym]
  have hmemExt : ∀ e : ExtSym (Fin 2), e ∈ extList := by
    intro e
    cases e with
    | startSym => simp [extList]
    | sym x => fin_cases x <;> simp [extList]
    | endSym => simp [extList]
  have hsyms : ∀ x : (∀ v : Fin 2, ExtSym (α v)),
      x ∈ extList.flatMap fun e₀ => extList.map fun e₁ =>
        fun v : Fin 2 => if v = 0 then e₀ else e₁ := by
    intro x
    rw [List.mem_flatMap]
    refine ⟨x 0, hmemExt (x 0), ?_⟩
    rw [List.mem_map]
    refine ⟨x 1, hmemExt (x 1), ?_⟩
    funext v
    fin_cases v <;> rfl
  let enc1 : ExtSym (Fin 2) → Bool × Bool := fun
    | .startSym => (false, false)
    | .sym 0 => (true, false)
    | .sym 1 => (false, true)
    | .endSym => (true, true)
  have henc1 : Function.Injective enc1 := by
    intro a b h
    cases a with
    | startSym =>
      cases b with
      | startSym => rfl
      | sym x => fin_cases x <;> cases h
      | endSym => cases h
    | sym x =>
      fin_cases x <;> cases b with
      | startSym => cases h
      | sym y => fin_cases y <;> first | rfl | cases h
      | endSym => cases h
    | endSym =>
      cases b with
      | startSym => cases h
      | sym x => fin_cases x <;> cases h
      | endSym => rfl
  have henc : Function.Injective (fun x : (∀ v : Fin 2, ExtSym (α v)) =>
      fun j : Fin 4 =>
        match j.val with
        | 0 => (enc1 (x 0)).1
        | 1 => (enc1 (x 0)).2
        | 2 => (enc1 (x 1)).1
        | _ => (enc1 (x 1)).2) := by
    intro a b hab
    have h0 : a 0 = b 0 := henc1 (Prod.ext (congrFun hab 0) (congrFun hab 1))
    have h1 : a 1 = b 1 := henc1 (Prod.ext (congrFun hab 2) (congrFun hab 3))
    funext v
    fin_cases v
    · exact h0
    · exact h1
  exact (decision_procedure_multi_var hvars hsyms henc φ).mpr ⟨ρ, hsat⟩

end Papers.arxiv_1708_09073
