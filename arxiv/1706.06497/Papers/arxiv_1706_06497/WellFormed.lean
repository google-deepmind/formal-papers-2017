module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Härmel Nestra, "Alignment Elimination from
   Adams' Grammars", arXiv:1706.06497, https://arxiv.org/abs/1706.06497. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1706_06497.Semantics

/-!
# Approximation Semantics, Well-Formedness, and Strict Semantics

Formalizes Sections 3.1 and 3.5 of Härmel Nestra, *Alignment Elimination from Adams' Grammars*
(`arXiv:1706.06497`):

* Approximation semantics `e ⇀_G n` for `n ∈ {-1, 0, 1}` (`main.tex:945-997`).
* Theorem 3.1 (`main.tex:1007-1022`): soundness of approximation semantics under `ℜ⁺(ℕ)`
  indentation relations, plus a counterexample showing that clause 2 fails without `ℜ⁺(ℕ)`
  indentation relations.
* Well-formedness predicate `WF_G` and well-formed grammars (`main.tex:1024-1075`).
* Strict parsing semantics `e, t ⊢!_G s → o` (`main.tex:1082-1110`).
* Theorem 3.2 (`elim:wf:strict`, `main.tex:1112-1125`): termination of strict parsing (and hence
  standard parsing) for expressions whose subexpressions are well-formed in a well-formed grammar.
* Section 3.5 (`main.tex:1393-1429`): the counterexample showing `p / q ↦ p / (!p) q` can break
  well-formedness under `Appr`, and the modified approximation semantics `ApprMod` restoring
  equivalence of `p / q` and `p / (!p) q`.
-/

public section

namespace Papers.arxiv_1706_06497

/-! ### Approximation semantics (`main.tex:945-997`) -/

/-- The three approximation outcomes `{-1, 0, 1}` (`main.tex:948-952`):
`fail` (`-1`, may fail), `zero` (`0`, may succeed without changing state), and
`pos` (`1`, may succeed while strictly advancing state). -/
inductive ApprResult : Type
  /-- `-1`: parsing may fail. -/
  | fail : ApprResult
  /-- `0`: parsing may succeed without consuming input. -/
  | zero : ApprResult
  /-- `1`: parsing may succeed while consuming input. -/
  | pos : ApprResult
  deriving DecidableEq

/-- Inductive approximation semantics `e ⇀_G n` (`main.tex:956-997`). -/
inductive Appr {N T : Type*} (g : AdamsGrammar N T) : Expr N T → ApprResult → Prop
  /-- Clause 1: `ε ⇀ 0`. -/
  | eps : Appr g .eps .zero
  /-- Clause 2a: `a ⇀ 1`. -/
  | term_pos (a : T) : Appr g (.term a) .pos
  /-- Clause 2b: `a ⇀ -1`. -/
  | term_fail (a : T) : Appr g (.term a) .fail
  /-- Clause 3: `X ⇀ n` if `d(X) ⇀ n`. -/
  | nonterm {x : N} {n : ApprResult} : Appr g (g.prod x) n → Appr g (.nonterm x) n
  /-- Clause 4a: `p q ⇀ 0` if `p ⇀ 0` and `q ⇀ 0`. -/
  | seq_zero {p q : Expr N T} : Appr g p .zero → Appr g q .zero → Appr g (.seq p q) .zero
  /-- Clause 4b: `p q ⇀ 1` if `p ⇀ n'`, `q ⇀ n''` with `n', n'' ∈ {0, 1}` and `1 ∈ {n', n''}`. -/
  | seq_pos {p q : Expr N T} {n' n'' : ApprResult} :
      (n' = .zero ∨ n' = .pos) → (n'' = .zero ∨ n'' = .pos) → (n' = .pos ∨ n'' = .pos) →
      Appr g p n' → Appr g q n'' → Appr g (.seq p q) .pos
  /-- Clause 4c: `p q ⇀ -1` if `p ⇀ n'` (`n' ∈ {0, 1}`) and `q ⇀ -1`. -/
  | seq_fail_right {p q : Expr N T} {n' : ApprResult} :
      (n' = .zero ∨ n' = .pos) → Appr g p n' → Appr g q .fail → Appr g (.seq p q) .fail
  /-- Clause 4d: `p q ⇀ -1` if `p ⇀ -1`. -/
  | seq_fail_left {p q : Expr N T} : Appr g p .fail → Appr g (.seq p q) .fail
  /-- Clause 5a: `p / q ⇀ n` if `p ⇀ n` and `n ∈ {0, 1}`. -/
  | choice_left {p q : Expr N T} {n : ApprResult} :
      (n = .zero ∨ n = .pos) → Appr g p n → Appr g (.choice p q) n
  /-- Clause 5b: `p / q ⇀ n` if `p ⇀ -1` and `q ⇀ n`. -/
  | choice_right {p q : Expr N T} {n : ApprResult} :
      Appr g p .fail → Appr g q n → Appr g (.choice p q) n
  /-- Clause 6a: `!p ⇀ 0` if `p ⇀ -1`. -/
  | not_zero {p : Expr N T} : Appr g p .fail → Appr g (.not p) .zero
  /-- Clause 6b: `!p ⇀ -1` if `p ⇀ n'` for `n' ∈ {0, 1}`. -/
  | not_fail {p : Expr N T} {n' : ApprResult} :
      (n' = .zero ∨ n' = .pos) → Appr g p n' → Appr g (.not p) .fail
  /-- Clause 7a: `p* ⇀ 0` if `p ⇀ -1`. -/
  | star_zero {p : Expr N T} : Appr g p .fail → Appr g (.star p) .zero
  /-- Clause 7b: `p* ⇀ 1` if `p ⇀ -1` and `p ⇀ 1`. -/
  | star_pos {p : Expr N T} : Appr g p .fail → Appr g p .pos → Appr g (.star p) .pos
  /-- Clause 8: `p^r ⇀ n` if `p ⇀ n`. -/
  | indent {r : SetRel ℕ ℕ} {p : Expr N T} {n : ApprResult} :
      Appr g p n → Appr g (.indent r p) n
  /-- Clause 9: `p_s ⇀ n` if `p ⇀ n`. -/
  | pos {s : SetRel ℕ ℕ} {p : Expr N T} {n : ApprResult} :
      Appr g p n → Appr g (.pos s p) n
  /-- Clause 10: `¦p¦ ⇀ n` if `p ⇀ n`. -/
  | align {p : Expr N T} {n : ApprResult} :
      Appr g p n → Appr g (.align p) n

/-- Parsing of `p*` never fails (`o ≠ none`). -/
private theorem parse_star_ne_none {N T : Type*} {g : AdamsGrammar N T} {p : Expr N T}
    {t : SetRel ℕ ℕ} {s : State T} {o : Option (State T)}
    (h : Parse g (.star p) t s o) : o ≠ none := by
  generalize heq : Expr.star p = e at h
  induction h with
  | star_fail => exact Option.some_ne_none _
  | star_step _ _ _ ihr => exact ihr heq
  | eps | term_succ | term_fail | nonterm | seq_succ | seq_fail | choice_left
  | choice_right | not_succ | not_fail | indent_succ | indent_fail | pos
  | align_succ | align_fail => cases heq

/-- **Theorem 3.1 (`main.tex:1007-1022`)**: Soundness of approximation semantics.
Assuming all indentation relations in `g` and `e` belong to `ℜ⁺(ℕ)` and `e, t ⊢_g s → o`:
1. If `o = ⊤(s)`, then `e ⇀_g 0`.
2. If `o = ⊤(s')` with `s' ≠ s`, then `e ⇀_g 1`.
3. If `o = ⊥`, then `e ⇀_g -1`. -/
theorem appr_sound {N T : Type*} {g : AdamsGrammar N T} (hg : g.AllIndentRelPlus)
    {e : Expr N T} (he : e.AllIndentRelPlus) {t : SetRel ℕ ℕ} {s : State T}
    {o : Option (State T)} (h : Parse g e t s o) :
    (o = some s → Appr g e .zero) ∧
    (∀ s', o = some s' → s' ≠ s → Appr g e .pos) ∧
    (o = none → Appr g e .fail) := by
  induction h with
  | eps =>
    refine ⟨fun _ ↦ .eps, fun s' ho hne ↦ ?_, fun ho ↦ by cases ho⟩
    injection ho with hs
    exact False.elim (hne hs.symm)
  | @term_succ _ a s i w' _ hm =>
    refine ⟨fun ho ↦ ?_, fun _ _ _ ↦ .term_pos a, fun ho ↦ by cases ho⟩
    injection ho with hs
    rw [termMatch_iff] at hm
    have hlen := congrArg (fun st : State T ↦ st.input.length) hs
    dsimp only at hlen
    rw [hm.1] at hlen
    simp at hlen
  | term_fail =>
    exact ⟨fun ho ↦ (by cases ho), fun _ ho _ ↦ (by cases ho), fun _ ↦ .term_fail _⟩
  | nonterm _ ih =>
    obtain ⟨h0, h1, hf⟩ := ih (AdamsGrammar.allIndentRelPlus_iff.mp hg _)
    exact ⟨fun ho ↦ .nonterm (h0 ho), fun s' ho hne ↦ .nonterm (h1 s' ho hne),
      fun ho ↦ .nonterm (hf ho)⟩
  | @seq_succ _ _ _ s s₁ _ hp hq ihp ihq =>
    cases he with
    | seq hep heq =>
      obtain ⟨hp0, hp1, _⟩ := ihp hep
      obtain ⟨hq0, hq1, hqf⟩ := ihq heq
      have hle₁ := parse_le hp
      refine ⟨fun ho ↦ ?_, fun s₂ ho hne ↦ ?_, fun ho ↦ ?_⟩
      · subst ho
        have hle₂ := parse_le hq
        have hs₁ : s₁ = s := le_antisymm hle₁ hle₂
        subst hs₁
        exact .seq_zero (hp0 rfl) (hq0 rfl)
      · subst ho
        by_cases hs₁ : s₁ = s
        · subst hs₁
          exact .seq_pos (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (hp0 rfl) (hq1 s₂ rfl hne)
        · by_cases hs₂ : s₂ = s₁
          · subst hs₂
            exact .seq_pos (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (hp1 s₂ rfl hs₁) (hq0 rfl)
          · exact .seq_pos (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (hp1 s₁ rfl hs₁)
              (hq1 s₂ rfl hs₂)
      · subst ho
        by_cases hs₁ : s₁ = s
        · subst hs₁
          exact .seq_fail_right (Or.inl rfl) (hp0 rfl) (hqf rfl)
        · exact .seq_fail_right (Or.inr rfl) (hp1 s₁ rfl hs₁) (hqf rfl)
  | seq_fail _ ihp =>
    cases he with
    | seq hep _ =>
      obtain ⟨_, _, hpf⟩ := ihp hep
      exact ⟨fun ho ↦ (by cases ho), fun _ ho _ ↦ (by cases ho),
        fun _ ↦ .seq_fail_left (hpf rfl)⟩
  | choice_left _ ihp =>
    cases he with
    | choice hep _ =>
      obtain ⟨hp0, hp1, _⟩ := ihp hep
      exact ⟨fun ho ↦ .choice_left (Or.inl rfl) (hp0 ho),
        fun s' ho hne ↦ .choice_left (Or.inr rfl) (hp1 s' ho hne),
        fun ho ↦ by cases ho⟩
  | choice_right _ _ ihp ihq =>
    cases he with
    | choice hep heq =>
      obtain ⟨_, _, hpf⟩ := ihp hep
      obtain ⟨hq0, hq1, hqf⟩ := ihq heq
      exact ⟨fun ho ↦ .choice_right (hpf rfl) (hq0 ho),
        fun s' ho hne ↦ .choice_right (hpf rfl) (hq1 s' ho hne),
        fun ho ↦ .choice_right (hpf rfl) (hqf ho)⟩
  | not_succ _ ihp =>
    cases he with
    | not hep =>
      obtain ⟨_, _, hpf⟩ := ihp hep
      refine ⟨fun _ ↦ .not_zero (hpf rfl), fun s' ho hne ↦ ?_, fun ho ↦ by cases ho⟩
      injection ho with hs
      exact False.elim (hne hs.symm)
  | @not_fail _ _ s s₁ _ ihp =>
    cases he with
    | not hep =>
      obtain ⟨hp0, hp1, _⟩ := ihp hep
      refine ⟨fun ho ↦ (by cases ho), fun _ ho _ ↦ (by cases ho), fun _ ↦ ?_⟩
      by_cases hs₁ : s₁ = s
      · subst hs₁; exact .not_fail (Or.inl rfl) (hp0 rfl)
      · exact .not_fail (Or.inr rfl) (hp1 s₁ rfl hs₁)
  | star_fail _ ihp =>
    cases he with
    | star hep =>
      obtain ⟨_, _, hpf⟩ := ihp hep
      refine ⟨fun _ ↦ .star_zero (hpf rfl), fun s' ho hne ↦ ?_, fun ho ↦ by cases ho⟩
      injection ho with hs
      exact False.elim (hne hs.symm)
  | @star_step _ _ s s₁ o hp hr ihp ihr =>
    cases he with
    | star hep =>
      obtain ⟨_, hp1, _⟩ := ihp hep
      obtain ⟨hr0, hr1, _⟩ := ihr (.star hep)
      have hle₁ := parse_le hp
      refine ⟨fun ho ↦ ?_, fun s₂ ho hne ↦ ?_, fun ho ↦ False.elim (parse_star_ne_none hr ho)⟩
      · subst ho
        have hle₂ := parse_le hr
        have hs₁ : s₁ = s := le_antisymm hle₁ hle₂
        subst hs₁
        exact hr0 rfl
      · subst ho
        by_cases hs₂ : s₂ = s₁
        · subst hs₂
          have hstar0 : Appr g (.star _) .zero := hr0 rfl
          cases hstar0 with
          | star_zero hpf => exact .star_pos hpf (hp1 s₂ rfl hne)
        · exact hr1 s₂ rfl hs₂
  | @indent_succ r p _ w w' I I' b b' hp ihp =>
    cases he with
    | indent hr hep =>
      obtain ⟨hp0, hp1, _⟩ := ihp hep
      refine ⟨fun ho ↦ ?_, fun s' ho hne ↦ ?_, fun ho ↦ by cases ho⟩
      · injection ho with hs
        injection hs with hw _ hb
        by_cases hinner : (⟨w', I', b'⟩ : State T) = ⟨w, r.inv.image I, b⟩
        · exact .indent (hp0 (congrArg some hinner))
        · have hprog := (parse_progress_and_nonempty hg hep hp).1 (Ne.symm hinner)
          have hlen := congrArg List.length hw
          dsimp only at hprog
          omega
      · injection ho with hs
        have hinner : (⟨w', I', b'⟩ : State T) ≠ ⟨w, r.inv.image I, b⟩ := by
          intro heq
          injection heq with hw hI hb
          apply hne
          rw [← hs]
          ext1
          · exact hw
          · dsimp only
            rw [hI, inter_image_inv_image_of_isRelPlus hr]
          · exact hb
        exact .indent (hp1 _ rfl hinner)
  | indent_fail _ ihp =>
    cases he with
    | indent _ hep =>
      obtain ⟨_, _, hpf⟩ := ihp hep
      exact ⟨fun ho ↦ (by cases ho), fun _ ho _ ↦ (by cases ho), fun _ ↦ .indent (hpf rfl)⟩
  | pos _ ihp =>
    cases he with
    | pos _ hep =>
      obtain ⟨hp0, hp1, hpf⟩ := ihp hep
      exact ⟨fun ho ↦ .pos (hp0 ho), fun s' ho hne ↦ .pos (hp1 s' ho hne),
        fun ho ↦ .pos (hpf ho)⟩
  | @align_succ p _ w w' I I' b b' hp ihp =>
    cases he with
    | align hep =>
      obtain ⟨hp0, hp1, _⟩ := ihp hep
      refine ⟨fun ho ↦ ?_, fun s' ho hne ↦ ?_, fun ho ↦ by cases ho⟩
      · injection ho with hs
        injection hs with hw _ _
        by_cases hinner : (⟨w', I', b'⟩ : State T) = ⟨w, I, true⟩
        · exact .align (hp0 (congrArg some hinner))
        · have hprog := (parse_progress_and_nonempty hg hep hp).1 (Ne.symm hinner)
          have hlen := congrArg List.length hw
          dsimp only at hprog
          omega
      · injection ho with hs
        have hinner : (⟨w', I', b'⟩ : State T) ≠ ⟨w, I, true⟩ := by
          intro heq
          injection heq with hw hI hb
          apply hne
          rw [← hs]
          ext1
          · exact hw
          · exact hI
          · dsimp only
            rw [hb, Bool.and_true]
        exact .align (hp1 _ rfl hinner)
  | align_fail _ ihp =>
    cases he with
    | align hep =>
      obtain ⟨_, _, hpf⟩ := ihp hep
      exact ⟨fun ho ↦ (by cases ho), fun _ ho _ ↦ (by cases ho), fun _ ↦ .align (hpf rfl)⟩

/-- Counterexample showing that Clause 2 of Theorem 3.1 (`main.tex:1013-1014`) fails without
requiring indentation relations inside `e` to belong to `ℜ⁺(ℕ)`: for `e = ε^∅`, `t = △`,
`s = (ε, {0}, ff)`, parsing yields `s' = (ε, ∅, ff) ≠ s`, yet `¬ Appr g (ε^∅) .pos`. -/
theorem appr_sound_counterexample_without_relPlus :
    ∃ (g : AdamsGrammar Empty Empty) (e : Expr Empty Empty) (t : SetRel ℕ ℕ)
      (s s' : State Empty),
      IsRelPlus t ∧ Parse g e t s (some s') ∧ s' ≠ s ∧ ¬ Appr g e .pos := by
  let g : AdamsGrammar Empty Empty := ⟨Empty.elim, .eps⟩
  let e : Expr Empty Empty := .indent ∅ .eps
  let s : State Empty := ⟨[], {0}, false⟩
  let s' : State Empty := ⟨[], ∅, false⟩
  have hparse : Parse g e SetRel.id s (some s') := by
    have hinner : Parse g .eps SetRel.id ⟨[], (∅ : SetRel ℕ ℕ).inv.image {0}, false⟩
        (some ⟨[], (∅ : SetRel ℕ ℕ).inv.image {0}, false⟩) := .eps _ _
    have hstep := Parse.indent_succ (r := (∅ : SetRel ℕ ℕ)) hinner
    have hempty : ({0} : Set ℕ) ∩ (∅ : SetRel ℕ ℕ).image ((∅ : SetRel ℕ ℕ).inv.image {0}) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, SetRel.mem_image, Set.mem_empty_iff_false, exists_false,
        and_false]
    rw [hempty] at hstep
    exact hstep
  refine ⟨g, e, SetRel.id, s, s', isRelPlus_id, hparse, ?_, ?_⟩
  · intro heq
    have h0 : (0 : ℕ) ∈ s.indents := Set.mem_singleton 0
    rw [← heq] at h0
    exact h0
  · intro happr
    dsimp only [e] at happr
    cases happr with
    | indent h => cases h

/-! ### Well-formed expressions and grammars (`main.tex:1024-1075`) -/

/-- Inductive well-formedness predicate `WF_G` on parsing expressions (`main.tex:1031-1052`). -/
inductive WF {N T : Type*} (g : AdamsGrammar N T) : Expr N T → Prop
  /-- Clause 1: `ε ∈ WF_G`. -/
  | eps : WF g .eps
  /-- Clause 2: `a ∈ WF_G`. -/
  | term (a : T) : WF g (.term a)
  /-- Clause 3: `X ∈ WF_G` if `d(X) ∈ WF_G`. -/
  | nonterm {x : N} : WF g (g.prod x) → WF g (.nonterm x)
  /-- Clause 4: `p q ∈ WF_G` if `p ∈ WF_G` and `p ⇀ 0 → q ∈ WF_G`. -/
  | seq {p q : Expr N T} : WF g p → (Appr g p .zero → WF g q) → WF g (.seq p q)
  /-- Clause 5: `p / q ∈ WF_G` if `p ∈ WF_G` and `p ⇀ -1 → q ∈ WF_G`. -/
  | choice {p q : Expr N T} : WF g p → (Appr g p .fail → WF g q) → WF g (.choice p q)
  /-- Clause 6: `!p ∈ WF_G` if `p ∈ WF_G`. -/
  | not {p : Expr N T} : WF g p → WF g (.not p)
  /-- Clause 7: `p* ∈ WF_G` if `¬(p ⇀ 0)` and `p ∈ WF_G`. -/
  | star {p : Expr N T} : ¬ Appr g p .zero → WF g p → WF g (.star p)
  /-- Clause 8: `p^r ∈ WF_G` if `r ∈ ℜ⁺(ℕ)` and `p ∈ WF_G`. -/
  | indent {r : SetRel ℕ ℕ} {p : Expr N T} : IsRelPlus r → WF g p → WF g (.indent r p)
  /-- Clause 9: `p_s ∈ WF_G` if `s ∈ ℜ⁺(ℕ)` and `p ∈ WF_G`. -/
  | pos {s : SetRel ℕ ℕ} {p : Expr N T} : IsRelPlus s → WF g p → WF g (.pos s p)
  /-- Clause 10: `¦p¦ ∈ WF_G` if `p ∈ WF_G`. -/
  | align {p : Expr N T} : WF g p → WF g (.align p)

/-- Every subexpression of `e` is well-formed in `g` (`main.tex:1074, 1114`). -/
def AllSubexprWF {N T : Type*} (g : AdamsGrammar N T) (e : Expr N T) : Prop :=
  ∀ q : Expr N T, q.Subexpr e → WF g q

/-- Characterization of `AllSubexprWF`. -/
theorem allSubexprWF_iff {N T : Type*} {g : AdamsGrammar N T} {e : Expr N T} :
    AllSubexprWF g e ↔ ∀ q : Expr N T, q.Subexpr e → WF g q :=
  Iff.rfl

/-- An expression whose subexpressions are all well-formed is itself well-formed. -/
theorem AllSubexprWF.wf {N T : Type*} {g : AdamsGrammar N T} {e : Expr N T}
    (h : AllSubexprWF g e) : WF g e :=
  h e (.refl e)

/-- `AllSubexprWF` transfers downward to any subexpression. -/
theorem AllSubexprWF.subexpr {N T : Type*} {g : AdamsGrammar N T} {p e : Expr N T}
    (h : AllSubexprWF g e) (hsub : p.Subexpr e) : AllSubexprWF g p :=
  fun q hqp ↦ h q (hqp.trans hsub)

/-- Every expression with `AllSubexprWF g e` uses only relations in `ℜ⁺(ℕ)`. -/
theorem AllSubexprWF.allRelPlus {N T : Type*} {g : AdamsGrammar N T} {e : Expr N T}
    (h : AllSubexprWF g e) : e.AllRelPlus := by
  induction e with
  | eps => exact .eps
  | term a => exact .term a
  | nonterm x => exact .nonterm x
  | seq _ _ ihp ihq =>
    exact .seq (ihp (h.subexpr (.seq_left (.refl _)))) (ihq (h.subexpr (.seq_right (.refl _))))
  | choice _ _ ihp ihq =>
    exact .choice (ihp (h.subexpr (.choice_left (.refl _))))
      (ihq (h.subexpr (.choice_right (.refl _))))
  | not _ ih => exact .not (ih (h.subexpr (.not_body (.refl _))))
  | star _ ih => exact .star (ih (h.subexpr (.star_body (.refl _))))
  | indent r p ih =>
    have hwf : WF g (.indent r p) := h.wf
    cases hwf with
    | indent hr _ => exact .indent hr (ih (h.subexpr (.indent_body (.refl _))))
  | pos s p ih =>
    have hwf : WF g (.pos s p) := h.wf
    cases hwf with
    | pos hs _ => exact .pos hs (ih (h.subexpr (.pos_body (.refl _))))
  | align _ ih => exact .align (ih (h.subexpr (.align_body (.refl _))))

/-- A `PEG^>` grammar `g` is well-formed iff every subexpression of every `g.prod x` and of
`g.start` belongs to `WF g` (`main.tex:1073-1075`). -/
def WellFormed {N T : Type*} (g : AdamsGrammar N T) : Prop :=
  (∀ x : N, AllSubexprWF g (g.prod x)) ∧ AllSubexprWF g g.start

/-- Characterization of `WellFormed`. -/
theorem wellFormed_iff {N T : Type*} {g : AdamsGrammar N T} :
    WellFormed g ↔ (∀ x : N, AllSubexprWF g (g.prod x)) ∧ AllSubexprWF g g.start :=
  Iff.rfl

/-- Every well-formed grammar has all indentation and position relations in `ℜ⁺(ℕ)`. -/
theorem WellFormed.allRelPlus {N T : Type*} {g : AdamsGrammar N T} (h : WellFormed g) :
    g.AllRelPlus :=
  AdamsGrammar.allRelPlus_iff.mpr ⟨fun x ↦ (h.1 x).allRelPlus, h.2.allRelPlus⟩

/-- Every well-formed grammar has all indentation relations in `ℜ⁺(ℕ)`. -/
theorem WellFormed.allIndentRelPlus {N T : Type*} {g : AdamsGrammar N T} (h : WellFormed g) :
    g.AllIndentRelPlus :=
  h.allRelPlus.toIndent

/-- In a well-formed grammar, every repetition-free expression whose indentation and position
relations lie in `ℜ⁺(ℕ)` has all of its subexpressions well-formed (`main.tex:1217-1219`). -/
theorem WellFormed.allSubexprWF_of_repFree {N T : Type*} {g : AdamsGrammar N T}
    (hg : WellFormed g) {e : Expr N T} (hrep : e.RepFree) (hrel : e.AllRelPlus) :
    AllSubexprWF g e := by
  have hwf : ∀ {e' : Expr N T}, e'.RepFree → e'.AllRelPlus → WF g e' := by
    intro e' hr hrl
    induction hr with
    | eps => exact .eps
    | term a => exact .term a
    | nonterm x => exact .nonterm (hg.1 x).wf
    | seq _ _ ihp ihq =>
      cases hrl with
      | seq hrlp hrlq => exact .seq (ihp hrlp) (fun _ ↦ ihq hrlq)
    | choice _ _ ihp ihq =>
      cases hrl with
      | choice hrlp hrlq => exact .choice (ihp hrlp) (fun _ ↦ ihq hrlq)
    | not _ ih =>
      cases hrl with | not hrlp => exact .not (ih hrlp)
    | indent _ _ ih =>
      cases hrl with | indent hri hrlp => exact .indent hri (ih hrlp)
    | pos _ _ ih =>
      cases hrl with | pos hsi hrlp => exact .pos hsi (ih hrlp)
    | align _ ih =>
      cases hrl with | align hrlp => exact .align (ih hrlp)
  intro q hsub
  induction hsub with
  | refl => exact hwf hrep hrel
  | seq_left _ ih =>
    cases hrep with | seq hrp _ =>
      cases hrel with | seq hrlp _ => exact ih hrp hrlp
  | seq_right _ ih =>
    cases hrep with | seq _ hrq =>
      cases hrel with | seq _ hrlq => exact ih hrq hrlq
  | choice_left _ ih =>
    cases hrep with | choice hrp _ =>
      cases hrel with | choice hrlp _ => exact ih hrp hrlp
  | choice_right _ ih =>
    cases hrep with | choice _ hrq =>
      cases hrel with | choice _ hrlq => exact ih hrq hrlq
  | not_body _ ih =>
    cases hrep with | not hrp =>
      cases hrel with | not hrlp => exact ih hrp hrlp
  | star_body _ _ => cases hrep
  | indent_body _ ih =>
    cases hrep with | indent _ hrp =>
      cases hrel with | indent _ hrlp => exact ih hrp hrlp
  | pos_body _ ih =>
    cases hrep with | pos _ hrp =>
      cases hrel with | pos _ hrlp => exact ih hrp hrlp
  | align_body _ ih =>
    cases hrep with | align hrp =>
      cases hrel with | align hrlp => exact ih hrp hrlp

/-! ### Strict semantics and Theorem 3.2 (`elim:wf:strict`, `main.tex:1082-1125`) -/

/-- Strict big-step parsing semantics `e, t ⊢!_G s → o` (`main.tex:1082-1110`): identical to
`Parse` except that `p / q` succeeding via `p` also requires `q` to terminate whenever
`p ⇀_G -1`. -/
inductive StrictParse {N T : Type*} (g : AdamsGrammar N T) :
    Expr N T → SetRel ℕ ℕ → State T → Option (State T) → Prop
  /-- Clause 1: empty string `ε`. -/
  | eps (t : SetRel ℕ ℕ) (s : State T) :
      StrictParse g .eps t s (some s)
  /-- Clause 2 (success): terminal `a`. -/
  | term_succ {t : SetRel ℕ ℕ} {a : T} {s : State T} {i : ℕ} {w' : List (T × ℕ)} {I' : Set ℕ}
      (h : TermMatch t a s i w' I') :
      StrictParse g (.term a) t s (some ⟨w', I', false⟩)
  /-- Clause 2 (failure): terminal `a`. -/
  | term_fail {t : SetRel ℕ ℕ} {a : T} {s : State T}
      (h : ¬ ∃ i w' I', TermMatch t a s i w' I') :
      StrictParse g (.term a) t s none
  /-- Clause 3: non-terminal `X`. -/
  | nonterm {x : N} {t : SetRel ℕ ℕ} {s : State T} {o : Option (State T)}
      (h : StrictParse g (g.prod x) t s o) :
      StrictParse g (.nonterm x) t s o
  /-- Clause 4 (success): concatenation `p q`. -/
  | seq_succ {p q : Expr N T} {t : SetRel ℕ ℕ} {s s' : State T} {o : Option (State T)}
      (hp : StrictParse g p t s (some s')) (hq : StrictParse g q t s' o) :
      StrictParse g (.seq p q) t s o
  /-- Clause 4 (failure): concatenation `p q`. -/
  | seq_fail {p q : Expr N T} {t : SetRel ℕ ℕ} {s : State T}
      (hp : StrictParse g p t s none) :
      StrictParse g (.seq p q) t s none
  /-- Clause 5 (strict left-success, `p` cannot fail in `Appr`): ordered choice `p / q`. -/
  | choice_left_nofail {p q : Expr N T} {t : SetRel ℕ ℕ} {s s' : State T}
      (hp : StrictParse g p t s (some s')) (hnf : ¬ Appr g p .fail) :
      StrictParse g (.choice p q) t s (some s')
  /-- Clause 5 (strict left-success, `q` also terminates with some `o'`): ordered choice `p / q`.
  -/
  | choice_left_with {p q : Expr N T} {t : SetRel ℕ ℕ} {s s' : State T} {o' : Option (State T)}
      (hp : StrictParse g p t s (some s')) (hq : StrictParse g q t s o') :
      StrictParse g (.choice p q) t s (some s')
  /-- Clause 5 (right): ordered choice `p / q`. -/
  | choice_right {p q : Expr N T} {t : SetRel ℕ ℕ} {s : State T} {o : Option (State T)}
      (hp : StrictParse g p t s none) (hq : StrictParse g q t s o) :
      StrictParse g (.choice p q) t s o
  /-- Clause 6 (success): negation `!p`. -/
  | not_succ {p : Expr N T} {t : SetRel ℕ ℕ} {s : State T}
      (hp : StrictParse g p t s none) :
      StrictParse g (.not p) t s (some s)
  /-- Clause 6 (failure): negation `!p`. -/
  | not_fail {p : Expr N T} {t : SetRel ℕ ℕ} {s s' : State T}
      (hp : StrictParse g p t s (some s')) :
      StrictParse g (.not p) t s none
  /-- Clause 7 (base): repetition `p*`. -/
  | star_fail {p : Expr N T} {t : SetRel ℕ ℕ} {s : State T}
      (hp : StrictParse g p t s none) :
      StrictParse g (.star p) t s (some s)
  /-- Clause 7 (step): repetition `p*`. -/
  | star_step {p : Expr N T} {t : SetRel ℕ ℕ} {s s' : State T} {o : Option (State T)}
      (hp : StrictParse g p t s (some s')) (hr : StrictParse g (.star p) t s' o) :
      StrictParse g (.star p) t s o
  /-- Clause 8 (success): indentation `p^r`. -/
  | indent_succ {r : SetRel ℕ ℕ} {p : Expr N T} {t : SetRel ℕ ℕ}
      {w w' : List (T × ℕ)} {I I' : Set ℕ} {b b' : Bool}
      (hp : StrictParse g p t ⟨w, r.inv.image I, b⟩ (some ⟨w', I', b'⟩)) :
      StrictParse g (.indent r p) t ⟨w, I, b⟩ (some ⟨w', I ∩ r.image I', b'⟩)
  /-- Clause 8 (failure): indentation `p^r`. -/
  | indent_fail {r : SetRel ℕ ℕ} {p : Expr N T} {t : SetRel ℕ ℕ}
      {w : List (T × ℕ)} {I : Set ℕ} {b : Bool}
      (hp : StrictParse g p t ⟨w, r.inv.image I, b⟩ none) :
      StrictParse g (.indent r p) t ⟨w, I, b⟩ none
  /-- Clause 9: token position `p_r`. -/
  | pos {r : SetRel ℕ ℕ} {p : Expr N T} {t : SetRel ℕ ℕ} {s : State T} {o : Option (State T)}
      (hp : StrictParse g p r s o) :
      StrictParse g (.pos r p) t s o
  /-- Clause 10 (success): alignment `¦p¦`. -/
  | align_succ {p : Expr N T} {t : SetRel ℕ ℕ}
      {w w' : List (T × ℕ)} {I I' : Set ℕ} {b b' : Bool}
      (hp : StrictParse g p t ⟨w, I, true⟩ (some ⟨w', I', b'⟩)) :
      StrictParse g (.align p) t ⟨w, I, b⟩ (some ⟨w', I', b && b'⟩)
  /-- Clause 10 (failure): alignment `¦p¦`. -/
  | align_fail {p : Expr N T} {t : SetRel ℕ ℕ}
      {w : List (T × ℕ)} {I : Set ℕ} {b : Bool}
      (hp : StrictParse g p t ⟨w, I, true⟩ none) :
      StrictParse g (.align p) t ⟨w, I, b⟩ none

/-- Every strict parsing derivation yields a standard parsing derivation with the same outcome
(`main.tex:1104-1106`). -/
theorem StrictParse.toParse {N T : Type*} {g : AdamsGrammar N T} {e : Expr N T}
    {t : SetRel ℕ ℕ} {s : State T} {o : Option (State T)}
    (h : StrictParse g e t s o) : Parse g e t s o := by
  induction h with
  | eps => exact .eps _ _
  | term_succ h => exact .term_succ h
  | term_fail h => exact .term_fail h
  | nonterm _ ih => exact .nonterm ih
  | seq_succ _ _ ihp ihq => exact .seq_succ ihp ihq
  | seq_fail _ ih => exact .seq_fail ih
  | choice_left_nofail _ _ ihp => exact .choice_left ihp
  | choice_left_with _ _ ihp _ => exact .choice_left ihp
  | choice_right _ _ ihp ihq => exact .choice_right ihp ihq
  | not_succ _ ih => exact .not_succ ih
  | not_fail _ ih => exact .not_fail ih
  | star_fail _ ih => exact .star_fail ih
  | star_step _ _ ihp ihr => exact .star_step ihp ihr
  | indent_succ _ ih => exact .indent_succ ih
  | indent_fail _ ih => exact .indent_fail ih
  | pos _ ih => exact .pos ih
  | align_succ _ ih => exact .align_succ ih
  | align_fail _ ih => exact .align_fail ih

/-- **Theorem 3.2 (`elim:wf:strict`, `main.tex:1112-1125`)**: In a well-formed `PEG^>` grammar
`g`, every expression `e` whose subexpressions are all well-formed terminates under the strict
semantics for every token mode `t ∈ ℜ⁺(ℕ)` and every operation state `s`. -/
theorem elim_wf_strict {N T : Type*} {g : AdamsGrammar N T} (hg : WellFormed g)
    {e : Expr N T} (he : AllSubexprWF g e) {t : SetRel ℕ ℕ} (ht : IsRelPlus t) (s : State T) :
    ∃ o : Option (State T), StrictParse g e t s o := by
  have hgInd := hg.allIndentRelPlus
  suffices hmain : ∀ n : ℕ, ∀ (e : Expr N T), AllSubexprWF g e →
      ∀ (t : SetRel ℕ ℕ), IsRelPlus t → ∀ (s : State T), s.input.length = n →
        ∃ o, StrictParse g e t s o from
    hmain s.input.length e he t ht s rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ihn =>
    intro e he t ht s hlen
    have hwf : WF g e := he.wf
    induction hwf generalizing t s with
    | eps => exact ⟨some s, .eps t s⟩
    | term a =>
      by_cases hmatch : ∃ i w' I', TermMatch t a s i w' I'
      · obtain ⟨i, w', I', hm⟩ := hmatch
        exact ⟨some ⟨w', I', false⟩, .term_succ hm⟩
      · exact ⟨none, .term_fail hmatch⟩
    | @nonterm x _ ih =>
      obtain ⟨o, ho⟩ := ih (hg.1 x) t ht s hlen
      exact ⟨o, .nonterm ho⟩
    | @seq p q _ hq_wf ihp ihq =>
      have hep : AllSubexprWF g p := he.subexpr (.seq_left (.refl p))
      have heq : AllSubexprWF g q := he.subexpr (.seq_right (.refl q))
      obtain ⟨o₁, ho₁⟩ := ihp hep t ht s hlen
      cases o₁ with
      | none => exact ⟨none, .seq_fail ho₁⟩
      | some s₁ =>
        by_cases hs₁ : s₁ = s
        · subst hs₁
          have happr0 : Appr g p .zero :=
            (appr_sound hgInd hep.allRelPlus.toIndent ho₁.toParse).1 rfl
          obtain ⟨o₂, ho₂⟩ := ihq happr0 heq t ht s₁ hlen
          exact ⟨o₂, .seq_succ ho₁ ho₂⟩
        · have hlt : s₁.input.length < n := by
            rw [← hlen]
            exact (parse_progress_and_nonempty hgInd hep.allRelPlus.toIndent
              ho₁.toParse).1 (Ne.symm hs₁) |>.1
          obtain ⟨o₂, ho₂⟩ := ihn s₁.input.length hlt q heq t ht s₁ rfl
          exact ⟨o₂, .seq_succ ho₁ ho₂⟩
    | @choice p q _ _ ihp ihq =>
      have hep : AllSubexprWF g p := he.subexpr (.choice_left (.refl p))
      have heq : AllSubexprWF g q := he.subexpr (.choice_right (.refl q))
      obtain ⟨o₁, ho₁⟩ := ihp hep t ht s hlen
      cases o₁ with
      | some s₁ =>
        by_cases hfail : Appr g p .fail
        · obtain ⟨o₂, ho₂⟩ := ihq hfail heq t ht s hlen
          exact ⟨some s₁, .choice_left_with ho₁ ho₂⟩
        · exact ⟨some s₁, .choice_left_nofail ho₁ hfail⟩
      | none =>
        have hfail : Appr g p .fail :=
          (appr_sound hgInd hep.allRelPlus.toIndent ho₁.toParse).2.2 rfl
        obtain ⟨o₂, ho₂⟩ := ihq hfail heq t ht s hlen
        exact ⟨o₂, .choice_right ho₁ ho₂⟩
    | @not p _ ihp =>
      have hep : AllSubexprWF g p := he.subexpr (.not_body (.refl p))
      obtain ⟨o₁, ho₁⟩ := ihp hep t ht s hlen
      cases o₁ with
      | none => exact ⟨some s, .not_succ ho₁⟩
      | some _ => exact ⟨none, .not_fail ho₁⟩
    | @star p hnot0 _ ihp =>
      have hep : AllSubexprWF g p := he.subexpr (.star_body (.refl p))
      obtain ⟨o₁, ho₁⟩ := ihp hep t ht s hlen
      cases o₁ with
      | none => exact ⟨some s, .star_fail ho₁⟩
      | some s₁ =>
        have hs₁ : s₁ ≠ s := by
          intro hEq
          subst hEq
          exact hnot0 ((appr_sound hgInd hep.allRelPlus.toIndent ho₁.toParse).1 rfl)
        have hlt : s₁.input.length < n := by
          rw [← hlen]
          exact (parse_progress_and_nonempty hgInd hep.allRelPlus.toIndent
            ho₁.toParse).1 hs₁.symm |>.1
        obtain ⟨o₂, ho₂⟩ := ihn s₁.input.length hlt (.star p) he t ht s₁ rfl
        exact ⟨o₂, .star_step ho₁ ho₂⟩
    | @indent r p _ _ ihp =>
      rcases s with ⟨w, I, b⟩
      have hep : AllSubexprWF g p := he.subexpr (.indent_body (.refl p))
      obtain ⟨o₁, ho₁⟩ := ihp hep t ht ⟨w, r.inv.image I, b⟩ hlen
      cases o₁ with
      | none => exact ⟨none, .indent_fail ho₁⟩
      | some s' =>
        rcases s' with ⟨w', I', b'⟩
        exact ⟨some ⟨w', I ∩ r.image I', b'⟩, .indent_succ ho₁⟩
    | @pos r p hr _ ihp =>
      have hep : AllSubexprWF g p := he.subexpr (.pos_body (.refl p))
      obtain ⟨o₁, ho₁⟩ := ihp hep r hr s hlen
      exact ⟨o₁, .pos ho₁⟩
    | @align p _ ihp =>
      rcases s with ⟨w, I, b⟩
      have hep : AllSubexprWF g p := he.subexpr (.align_body (.refl p))
      obtain ⟨o₁, ho₁⟩ := ihp hep t ht ⟨w, I, true⟩ hlen
      cases o₁ with
      | none => exact ⟨none, .align_fail ho₁⟩
      | some s' =>
        rcases s' with ⟨w', I', b'⟩
        exact ⟨some ⟨w', I', b && b'⟩, .align_succ ho₁⟩

/-- Corollary of Theorem 3.2: standard parsing terminates for every expression with well-formed
subexpressions in a well-formed grammar (`main.tex:1106-1108`). -/
theorem parse_terminates_of_wf {N T : Type*} {g : AdamsGrammar N T} (hg : WellFormed g)
    {e : Expr N T} (he : AllSubexprWF g e) {t : SetRel ℕ ℕ} (ht : IsRelPlus t) (s : State T) :
    ∃ o : Option (State T), Parse g e t s o := by
  obtain ⟨o, ho⟩ := elim_wf_strict hg he ht s
  exact ⟨o, ho.toParse⟩

/-- Corollary of Theorems 2.1 and 3.2 (`main.tex:1220-1221`): for expressions whose subexpressions
are well-formed in a well-formed grammar, standard parsing implies strict parsing with the same
outcome. -/
theorem strictParse_of_parse_of_wf {N T : Type*} {g : AdamsGrammar N T} (hg : WellFormed g)
    {e : Expr N T} (he : AllSubexprWF g e) {t : SetRel ℕ ℕ} (ht : IsRelPlus t) {s : State T}
    {o : Option (State T)} (h : Parse g e t s o) : StrictParse g e t s o := by
  obtain ⟨o', ho'⟩ := elim_wf_strict hg he ht s
  have hEq : o' = o := parse_unique ho'.toParse h
  rwa [hEq] at ho'

/-! ### Section 3.5: Disjointifying choices and modified approximation (`main.tex:1393-1429`) -/

/-- Section 3.5 counterexample (`main.tex:1399-1407`): replacing `a / ε` with `a / (!a) ε` in
`d(X) = !(a / ε) X` breaks well-formedness (`X ∈ WF_g` but `X ∉ WF_g'`). -/
theorem disjointify_breaks_wf_example :
    ∃ (g g' : AdamsGrammar Unit Unit),
      g.prod () = .seq (.not (.choice (.term ()) .eps)) (.nonterm ()) ∧
      g'.prod () = .seq (.not (.choice (.term ()) (.seq (.not (.term ())) .eps))) (.nonterm ()) ∧
      WF g (.nonterm ()) ∧ ¬ WF g' (.nonterm ()) := by
  let g : AdamsGrammar Unit Unit :=
    ⟨fun _ ↦ .seq (.not (.choice (.term ()) .eps)) (.nonterm ()), .nonterm ()⟩
  let g' : AdamsGrammar Unit Unit :=
    ⟨fun _ ↦ .seq (.not (.choice (.term ()) (.seq (.not (.term ())) .eps))) (.nonterm ()),
      .nonterm ()⟩
  refine ⟨g, g', rfl, rfl, ?_, ?_⟩
  · apply WF.nonterm
    apply WF.seq
    · exact .not (.choice (.term ()) (fun _ ↦ .eps))
    · intro h0
      cases h0 with
      | not_zero hf =>
        cases hf with
        | choice_left h _ => rcases h with h | h <;> cases h
        | choice_right _ h => cases h
  · intro hwf
    have hloop : ∀ e, WF g' e → e ≠ .nonterm () ∧ e ≠ g'.prod () := by
      intro e he
      induction he with
      | @nonterm x _ ih =>
        cases x
        exact ⟨fun _ ↦ ih.2 rfl, fun h ↦ (by cases h)⟩
      | @seq p q _ _ _ ihq =>
        refine ⟨fun h ↦ (by cases h), fun h ↦ ?_⟩
        injection h with hp hq
        subst hp hq
        have happr : Appr g' (.not (.choice (.term ()) (.seq (.not (.term ())) .eps))) .zero :=
          .not_zero (.choice_right (.term_fail ()) (.seq_fail_left (.not_fail (Or.inr rfl)
            (.term_pos ()))))
        exact (ihq happr).1 rfl
      | eps | term _ | choice _ _ | not _ | star _ _ | indent _ _ | pos _ _ | align _ =>
        exact ⟨fun h ↦ (by cases h), fun h ↦ (by cases h)⟩
    exact (hloop (.nonterm ()) hwf).1 rfl

/-- Modified approximation semantics (`main.tex:1413-1429`), adding Clause 0:
`e ⇀ -1` whenever `e ⇀ 0` or `e ⇀ 1`. -/
inductive ApprMod {N T : Type*} (g : AdamsGrammar N T) : Expr N T → ApprResult → Prop
  /-- Clause 0 (`main.tex:1417-1418`): `e ⇀ -1` if `e ⇀ 0` or `e ⇀ 1`. -/
  | fail_of_succ {e : Expr N T} {n : ApprResult} :
      (n = .zero ∨ n = .pos) → ApprMod g e n → ApprMod g e .fail
  /-- Clause 1: `ε ⇀ 0`. -/
  | eps : ApprMod g .eps .zero
  /-- Clause 2a: `a ⇀ 1`. -/
  | term_pos (a : T) : ApprMod g (.term a) .pos
  /-- Clause 2b: `a ⇀ -1`. -/
  | term_fail (a : T) : ApprMod g (.term a) .fail
  /-- Clause 3: `X ⇀ n` if `d(X) ⇀ n`. -/
  | nonterm {x : N} {n : ApprResult} : ApprMod g (g.prod x) n → ApprMod g (.nonterm x) n
  /-- Clause 4a: `p q ⇀ 0`. -/
  | seq_zero {p q : Expr N T} : ApprMod g p .zero → ApprMod g q .zero → ApprMod g (.seq p q) .zero
  /-- Clause 4b: `p q ⇀ 1`. -/
  | seq_pos {p q : Expr N T} {n' n'' : ApprResult} :
      (n' = .zero ∨ n' = .pos) → (n'' = .zero ∨ n'' = .pos) → (n' = .pos ∨ n'' = .pos) →
      ApprMod g p n' → ApprMod g q n'' → ApprMod g (.seq p q) .pos
  /-- Clause 4c: `p q ⇀ -1` from `q ⇀ -1`. -/
  | seq_fail_right {p q : Expr N T} {n' : ApprResult} :
      (n' = .zero ∨ n' = .pos) → ApprMod g p n' → ApprMod g q .fail → ApprMod g (.seq p q) .fail
  /-- Clause 4d: `p q ⇀ -1` from `p ⇀ -1`. -/
  | seq_fail_left {p q : Expr N T} : ApprMod g p .fail → ApprMod g (.seq p q) .fail
  /-- Clause 5a: `p / q ⇀ n` (`n ∈ {0, 1}`). -/
  | choice_left {p q : Expr N T} {n : ApprResult} :
      (n = .zero ∨ n = .pos) → ApprMod g p n → ApprMod g (.choice p q) n
  /-- Clause 5b: `p / q ⇀ n` from `p ⇀ -1` and `q ⇀ n`. -/
  | choice_right {p q : Expr N T} {n : ApprResult} :
      ApprMod g p .fail → ApprMod g q n → ApprMod g (.choice p q) n
  /-- Clause 6a: `!p ⇀ 0` from `p ⇀ -1`. -/
  | not_zero {p : Expr N T} : ApprMod g p .fail → ApprMod g (.not p) .zero
  /-- Clause 6b: `!p ⇀ -1` from `p ⇀ n'` (`n' ∈ {0, 1}`). -/
  | not_fail {p : Expr N T} {n' : ApprResult} :
      (n' = .zero ∨ n' = .pos) → ApprMod g p n' → ApprMod g (.not p) .fail
  /-- Clause 7a: `p* ⇀ 0`. -/
  | star_zero {p : Expr N T} : ApprMod g p .fail → ApprMod g (.star p) .zero
  /-- Clause 7b: `p* ⇀ 1`. -/
  | star_pos {p : Expr N T} : ApprMod g p .fail → ApprMod g p .pos → ApprMod g (.star p) .pos
  /-- Clause 8: `p^r ⇀ n`. -/
  | indent {r : SetRel ℕ ℕ} {p : Expr N T} {n : ApprResult} :
      ApprMod g p n → ApprMod g (.indent r p) n
  /-- Clause 9: `p_s ⇀ n`. -/
  | pos {s : SetRel ℕ ℕ} {p : Expr N T} {n : ApprResult} :
      ApprMod g p n → ApprMod g (.pos s p) n
  /-- Clause 10: `¦p¦ ⇀ n`. -/
  | align {p : Expr N T} {n : ApprResult} :
      ApprMod g p n → ApprMod g (.align p) n

/-- Under `ApprMod`, whenever `q` admits some approximation outcome (as holds for every
well-formed expression), `p / q` and `p / (!p) q` have identical approximation outcomes
(`main.tex:1420-1422`). -/
theorem apprMod_choice_disjointify_iff {N T : Type*} (g : AdamsGrammar N T)
    (p q : Expr N T) (hq : ∃ m, ApprMod g q m) (n : ApprResult) :
    ApprMod g (.choice p q) n ↔ ApprMod g (.choice p (.seq (.not p) q)) n := by
  have hqf_of : ApprMod g q .fail := by
    obtain ⟨m, hm⟩ := hq
    cases m with
    | fail => exact hm
    | zero => exact .fail_of_succ (Or.inl rfl) hm
    | pos => exact .fail_of_succ (Or.inr rfl) hm
  constructor
  · intro h
    cases h with
    | fail_of_succ hn hs =>
      cases hs with
      | fail_of_succ => rcases hn with h | h <;> cases h
      | choice_left hn' hp => exact .fail_of_succ hn (.choice_left hn' hp)
      | choice_right hpf hqn =>
        rcases hn with rfl | rfl
        · exact .fail_of_succ (Or.inl rfl)
            (.choice_right hpf (.seq_zero (.not_zero hpf) hqn))
        · exact .fail_of_succ (Or.inr rfl)
            (.choice_right hpf (.seq_pos (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
              (.not_zero hpf) hqn))
    | choice_left hn hp => exact .choice_left hn hp
    | choice_right hpf hqn =>
      cases n with
      | zero => exact .choice_right hpf (.seq_zero (.not_zero hpf) hqn)
      | pos =>
        exact .choice_right hpf (.seq_pos (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
          (.not_zero hpf) hqn)
      | fail => exact .choice_right hpf (.seq_fail_right (Or.inl rfl) (.not_zero hpf) hqn)
  · intro h
    cases h with
    | fail_of_succ hn hs =>
      cases hs with
      | fail_of_succ => rcases hn with h | h <;> cases h
      | choice_left hn' hp => exact .fail_of_succ hn (.choice_left hn' hp)
      | choice_right hpf hseq =>
        cases hseq with
        | fail_of_succ | seq_fail_right | seq_fail_left => rcases hn with h | h <;> cases h
        | seq_zero _ hq0 => exact .fail_of_succ (Or.inl rfl) (.choice_right hpf hq0)
        | seq_pos hn' _ h1 hnot hq =>
          cases hnot with
          | fail_of_succ | not_fail => rcases hn' with h | h <;> cases h
          | not_zero _ =>
            rcases h1 with h1 | h1
            · cases h1
            · subst h1; exact .fail_of_succ (Or.inr rfl) (.choice_right hpf hq)
    | choice_left hn hp => exact .choice_left hn hp
    | choice_right hpf hseq =>
      cases hseq with
      | fail_of_succ hn' hs' =>
        cases hs' with
        | fail_of_succ | seq_fail_right | seq_fail_left => rcases hn' with h | h <;> cases h
        | seq_zero _ hq0 => exact .fail_of_succ (Or.inl rfl) (.choice_right hpf hq0)
        | seq_pos hn1 _ h1 hnot hq =>
          cases hnot with
          | fail_of_succ | not_fail => rcases hn1 with h | h <;> cases h
          | not_zero _ =>
            rcases h1 with h1 | h1
            · cases h1
            · subst h1; exact .fail_of_succ (Or.inr rfl) (.choice_right hpf hq)
      | seq_zero _ hq0 => exact .choice_right hpf hq0
      | seq_pos hn1 _ h1 hnot hq =>
        cases hnot with
        | fail_of_succ | not_fail => rcases hn1 with h | h <;> cases h
        | not_zero _ =>
          rcases h1 with h1 | h1
          · cases h1
          · subst h1; exact .choice_right hpf hq
      | seq_fail_right _ _ hqf => exact .choice_right hpf hqf
      | seq_fail_left _ => exact .choice_right hpf hqf_of

/-- Counterexample showing that the nonemptiness hypothesis `∃ m, ApprMod g q m` in
`apprMod_choice_disjointify_iff` (`main.tex:1413-1423`) is necessary for arbitrary grammars:
taking `g` with `d(()) = ()`, `p = ()_t ()`, and `q = ()`, we have
`ApprMod g (p / !p q) .fail` (via Clause 0 on `!p`) whereas `¬ ApprMod g (p / q) .fail`. -/
theorem apprMod_choice_disjointify_counterexample :
    ∃ (g : AdamsGrammar Unit Unit) (p q : Expr Unit Unit),
      g.AllRelPlus ∧
      ApprMod g (.choice p (.seq (.not p) q)) .fail ∧
      ¬ ApprMod g (.choice p q) .fail := by
  let g : AdamsGrammar Unit Unit := ⟨fun _ ↦ .nonterm (), .nonterm ()⟩
  let p : Expr Unit Unit := .seq (.term ()) (.nonterm ())
  let q : Expr Unit Unit := .nonterm ()
  have hno_nt : ∀ e n, ApprMod g e n → e ≠ .nonterm () := by
    intro e n h
    induction h with
    | fail_of_succ _ _ ih => exact ih
    | nonterm _ ih => intro heq; cases heq; exact ih rfl
    | eps | term_pos | term_fail | seq_zero | seq_pos | seq_fail_left | seq_fail_right
    | choice_left | choice_right | not_zero | not_fail | star_zero | star_pos
    | indent | pos | align => intro heq; cases heq
  have hp_only_fail : ∀ n, ApprMod g p n → n = .fail := by
    intro n h
    dsimp only [p] at h
    cases h with
    | fail_of_succ _ _ => rfl
    | seq_zero _ hq => exact False.elim (hno_nt _ _ hq rfl)
    | seq_pos _ _ _ _ hq => exact False.elim (hno_nt _ _ hq rfl)
    | seq_fail_left _ => rfl
    | seq_fail_right _ _ _ => rfl
  refine ⟨g, p, q, ?_, ?_, ?_⟩
  · rw [AdamsGrammar.allRelPlus_iff]
    exact ⟨fun _ ↦ .nonterm (), .nonterm ()⟩
  · have hpf : ApprMod g p .fail := .seq_fail_left (.term_fail ())
    exact .choice_right hpf (.seq_fail_left (.fail_of_succ (Or.inl rfl) (.not_zero hpf)))
  · intro h
    cases h with
    | fail_of_succ hn hs =>
      cases hs with
      | fail_of_succ => rcases hn with h | h <;> cases h
      | choice_left hn' hp =>
        have hpf := hp_only_fail _ hp
        subst hpf
        rcases hn' with h | h <;> cases h
      | choice_right _ hq => exact hno_nt _ _ hq rfl
    | choice_left hn _ => rcases hn with h | h <;> cases h
    | choice_right _ hq => exact hno_nt _ _ hq rfl

end Papers.arxiv_1706_06497

end
