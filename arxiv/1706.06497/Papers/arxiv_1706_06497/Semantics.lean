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

public import Papers.arxiv_1706_06497.Defs
import Mathlib.Order.Lattice

/-!
# Properties of `PEG^>` Semantics and Semantic Equivalences

Formalizes Sections 2.2 and 2.3 of Härmel Nestra, *Alignment Elimination from Adams' Grammars*
(`arXiv:1706.06497`):

* Theorem 2.1 (`sem:uniq`, `main.tex:594-607`): uniqueness of parsing outcomes, monotonicity of
  operation states, strict progress (`w > w' ∧ b' = ff`) and nonemptiness preservation under
  `ℜ⁺(ℕ)` indentation relations, plus a counterexample showing the `ℜ⁺(ℕ)` condition on
  grammar indentation relations is necessary for the latter two claims.
* The abstract `(α, γ)` meet-semilattice framework (`main.tex:609-650`).
* Theorem 2.2 (`sem:maineq`, `main.tex:677-707`): distributivity laws for position, indentation,
  and alignment, plus the counterexample to indentation-concatenation distributivity
  (`main.tex:709-731`).
* Theorem 2.3 (`sem:absorb`, `main.tex:734-810`): identity, composition (repaired order `r ○ s`
  for `main.tex:386`'s left-to-right relational composition, together with a disproof of the
  literal `s ○ r` order), indentation-alignment commutativity, alignment idempotence, token-mode
  cancellation, and terminal alignment.
* Theorem 2.4 (`sem:alnhelp`, `main.tex:823-839`): moving alignment across concatenation for
  zero-consuming and strictly consuming first operands (plus a counterexample showing the `ℜ⁺(ℕ)`
  indentation condition is needed in part 2, and the analogous indentation remark
  `main.tex:841-842`).
* Theorem 2.5 (`sem:locind`, `main.tex:847-857`): equivalence of terminal position and terminal
  indentation at token mode `△` and alignment flag `ff`.
-/

public section

namespace Papers.arxiv_1706_06497

/-! ### Abstract `(α, γ)` meet-semilattice laws (`main.tex:626-650, 784-793`) -/

/-- If `γ` preserves `⊤` and satisfies `x ⊓ γ y ≤ γ (α x ⊓ y)`, then `x ≤ γ (α x)`
(`main.tex:646-647`). -/
theorem semilattice_le_gamma_alpha {L : Type*} [SemilatticeInf L] [OrderTop L]
    {α γ : L → L} (hγ_top : γ ⊤ = ⊤) (hax : ∀ x y, x ⊓ γ y ≤ γ (α x ⊓ y)) (x : L) :
    x ≤ γ (α x) := by
  calc
    x = x ⊓ ⊤ := (inf_top_eq x).symm
    _ = x ⊓ γ ⊤ := by rw [hγ_top]
    _ ≤ γ (α x ⊓ ⊤) := hax x ⊤
    _ = γ (α x) := by rw [inf_top_eq]

/-- Composition simplification for `(α, γ)` pairs (`main.tex:784-793`):
`x ⊓ γ (α x ⊓ y) = x ⊓ γ y`. -/
theorem semilattice_inf_gamma_alpha_inf {L : Type*} [SemilatticeInf L]
    {α γ : L → L} (hγ_mono : Monotone γ)
    (hax : ∀ x y, x ⊓ γ y ≤ γ (α x ⊓ y)) (x y : L) :
    x ⊓ γ (α x ⊓ y) = x ⊓ γ y := by
  apply le_antisymm
  · exact inf_le_inf_left x (hγ_mono inf_le_right)
  · exact le_inf inf_le_left (hax x y)

/-- For any relation `r`, `(r.inv.image, r.image)` satisfies the `(α, γ)` composition identity on
`Set ℕ` (`main.tex:636-638, 784-793`). -/
theorem setRel_inter_image_inv_image_inter (r : SetRel ℕ ℕ) (I J : Set ℕ) :
    I ∩ r.image (r.inv.image I ∩ J) = I ∩ r.image J :=
  semilattice_inf_gamma_alpha_inf (L := Set ℕ)
    (fun _ _ h ↦ SetRel.image_subset_image h)
    (inter_image_subset_image_inv_image_inter r) I J

/-! ### Theorem 2.1 (`sem:uniq`, `main.tex:594-607`) -/

/-- Uniqueness of parsing outcomes in `PEG^>` (first part of Theorem 2.1, `main.tex:598`).
Holds unconditionally for every `PEG^>` grammar and every token mode `t ∈ ℜ(ℕ)`. -/
theorem parse_unique {N T : Type*} {g : AdamsGrammar N T} {e : Expr N T}
    {t : SetRel ℕ ℕ} {s : State T} {o₁ o₂ : Option (State T)}
    (h₁ : Parse g e t s o₁) (h₂ : Parse g e t s o₂) : o₁ = o₂ := by
  induction h₁ generalizing o₂ with
  | eps =>
    cases h₂; rfl
  | term_succ hm₁ =>
    cases h₂ with
    | term_succ hm₂ =>
      obtain ⟨_, rfl, rfl⟩ := hm₁.unique hm₂
      rfl
    | term_fail hnf =>
      exact False.elim (hnf ⟨_, _, _, hm₁⟩)
  | term_fail hnf =>
    cases h₂ with
    | term_succ hm₂ =>
      exact False.elim (hnf ⟨_, _, _, hm₂⟩)
    | term_fail => rfl
  | nonterm _ ih =>
    cases h₂ with | nonterm h₂' => exact ih h₂'
  | seq_succ _ _ ihp ihq =>
    cases h₂ with
    | seq_succ hp₂ hq₂ =>
      have hEq := ihp hp₂
      injection hEq with hs
      subst hs
      exact ihq hq₂
    | seq_fail hp₂ =>
      have hEq := ihp hp₂
      cases hEq
  | seq_fail _ ihp =>
    cases h₂ with
    | seq_succ hp₂ _ =>
      have hEq := ihp hp₂
      cases hEq
    | seq_fail => rfl
  | choice_left _ ihp =>
    cases h₂ with
    | choice_left hp₂ => exact ihp hp₂
    | choice_right hp₂ _ =>
      have hEq := ihp hp₂
      cases hEq
  | choice_right _ _ ihp ihq =>
    cases h₂ with
    | choice_left hp₂ =>
      have hEq := ihp hp₂
      cases hEq
    | choice_right _ hq₂ => exact ihq hq₂
  | not_succ _ ihp =>
    cases h₂ with
    | not_succ => rfl
    | not_fail hp₂ =>
      have hEq := ihp hp₂
      cases hEq
  | not_fail _ ihp =>
    cases h₂ with
    | not_succ hp₂ =>
      have hEq := ihp hp₂
      cases hEq
    | not_fail => rfl
  | star_fail _ ihp =>
    cases h₂ with
    | star_fail => rfl
    | star_step hp₂ _ =>
      have hEq := ihp hp₂
      cases hEq
  | star_step _ _ ihp ihr =>
    cases h₂ with
    | star_fail hp₂ =>
      have hEq := ihp hp₂
      cases hEq
    | star_step hp₂ hr₂ =>
      have hEq := ihp hp₂
      injection hEq with hs
      subst hs
      exact ihr hr₂
  | indent_succ _ ihp =>
    cases h₂ with
    | indent_succ hp₂ =>
      have hEq := ihp hp₂
      injection hEq with hs
      cases hs
      rfl
    | indent_fail hp₂ =>
      have hEq := ihp hp₂
      cases hEq
  | indent_fail _ ihp =>
    cases h₂ with
    | indent_succ hp₂ =>
      have hEq := ihp hp₂
      cases hEq
    | indent_fail => rfl
  | pos _ ihp =>
    cases h₂ with | pos hp₂ => exact ihp hp₂
  | align_succ _ ihp =>
    cases h₂ with
    | align_succ hp₂ =>
      have hEq := ihp hp₂
      injection hEq with hs
      cases hs
      rfl
    | align_fail hp₂ =>
      have hEq := ihp hp₂
      cases hEq
  | align_fail _ ihp =>
    cases h₂ with
    | align_succ hp₂ =>
      have hEq := ihp hp₂
      cases hEq
    | align_fail => rfl

/-- Monotonicity of operation states during parsing (second part of Theorem 2.1, `main.tex:599`):
if `e, t ⊢_g s → ⊤(s')`, then `s' ≤ s` (i.e. `s ⩾ s'`). Holds unconditionally for every `PEG^>`
grammar and every token mode `t ∈ ℜ(ℕ)`. -/
theorem parse_le {N T : Type*} {g : AdamsGrammar N T} {e : Expr N T}
    {t : SetRel ℕ ℕ} {s s' : State T} (h : Parse g e t s (some s')) : s' ≤ s := by
  generalize ho : some s' = o at h
  induction h generalizing s' with
  | eps =>
    injection ho with hs; subst hs; exact le_rfl
  | term_succ hm =>
    injection ho with hs; subst hs
    rw [termMatch_iff] at hm
    rw [state_le_iff]
    refine ⟨?_, ?_, Bool.false_le _⟩
    · rw [hm.1]; exact List.suffix_cons _ _
    · rcases hm.2 with ⟨_, _, hI⟩ | ⟨_, hi, hI⟩
      · rw [hI]; exact Set.inter_subset_left
      · rw [hI]; exact Set.singleton_subset_iff.mpr hi
  | term_fail => cases ho
  | nonterm _ ih => exact ih ho
  | seq_succ _ _ ihp ihq => exact (ihq ho).trans (ihp rfl)
  | seq_fail => cases ho
  | choice_left _ ihp => exact ihp ho
  | choice_right _ _ _ ihq => exact ihq ho
  | not_succ => injection ho with hs; subst hs; exact le_rfl
  | not_fail => cases ho
  | star_fail => injection ho with hs; subst hs; exact le_rfl
  | star_step _ _ ihp ihr => exact (ihr ho).trans (ihp rfl)
  | indent_succ _ ihp =>
    injection ho with hs; subst hs
    have hsub := ihp rfl
    rw [state_le_iff] at hsub ⊢
    exact ⟨hsub.1, Set.inter_subset_left, hsub.2.2⟩
  | indent_fail => cases ho
  | pos _ ihp => exact ihp ho
  | align_succ _ ihp =>
    injection ho with hs; subst hs
    have hsub := ihp rfl
    rw [state_le_iff] at hsub ⊢
    refine ⟨hsub.1, hsub.2.1, ?_⟩
    cases ‹Bool› <;> simp
  | align_fail => cases ho

/-- Strict progress and nonemptiness preservation during parsing (third and fourth parts of
Theorem 2.1, `main.tex:599-601`): if all indentation relations in `g` and `e` belong to `ℜ⁺(ℕ)`
and `e, t ⊢_g s → ⊤(s')`, then `s ≠ s'` implies `s'.input.length < s.input.length` (strict suffix)
and `s'.aligned = false`, and `s.indents.Nonempty` implies `s'.indents.Nonempty`. -/
theorem parse_progress_and_nonempty {N T : Type*} {g : AdamsGrammar N T}
    (hg : g.AllIndentRelPlus) {e : Expr N T} (he : e.AllIndentRelPlus)
    {t : SetRel ℕ ℕ} {s s' : State T} (h : Parse g e t s (some s')) :
    (s ≠ s' → s'.input.length < s.input.length ∧ s'.aligned = false) ∧
    (s.indents.Nonempty → s'.indents.Nonempty) := by
  generalize ho : some s' = o at h
  induction h generalizing s' with
  | eps =>
    injection ho with hs; subst hs
    exact ⟨fun hne ↦ False.elim (hne rfl), id⟩
  | term_succ hm =>
    injection ho with hs; subst hs
    rw [termMatch_iff] at hm
    refine ⟨fun _ ↦ ⟨?_, rfl⟩, fun _ ↦ ?_⟩
    · rw [hm.1]; simp
    · rcases hm.2 with ⟨_, hi, hI⟩ | ⟨_, hi, hI⟩
      · rw [hI]
        obtain ⟨j, hjI, hji⟩ := SetRel.mem_image.mp hi
        exact ⟨j, hjI, SetRel.mem_image.mpr ⟨_, Set.mem_singleton _, SetRel.mem_inv.mp hji⟩⟩
      · rw [hI]; exact Set.singleton_nonempty _
  | term_fail => cases ho
  | nonterm _ ih =>
    exact ih (AdamsGrammar.allIndentRelPlus_iff.mp hg _) ho
  | @seq_succ _ _ _ _ s₁ _ hp _ ihp ihq =>
    cases he with
    | seq hep heq =>
      obtain ⟨hprog₁, hne₁⟩ := ihp hep rfl
      obtain ⟨hprog₂, hne₂⟩ := ihq heq ho
      have hle₁ := parse_le hp
      refine ⟨fun hne ↦ ?_, fun hI ↦ hne₂ (hne₁ hI)⟩
      by_cases h₂ : s₁ = s'
      · subst h₂
        exact hprog₁ hne
      · obtain ⟨hlen₂, hb₂⟩ := hprog₂ h₂
        exact ⟨Nat.lt_of_lt_of_le hlen₂ hle₁.1.length_le, hb₂⟩
  | seq_fail => cases ho
  | choice_left _ ihp =>
    cases he with | choice hep _ => exact ihp hep ho
  | choice_right _ _ _ ihq =>
    cases he with | choice _ heq => exact ihq heq ho
  | not_succ =>
    injection ho with hs; subst hs
    exact ⟨fun hne ↦ False.elim (hne rfl), id⟩
  | not_fail => cases ho
  | star_fail =>
    injection ho with hs; subst hs
    exact ⟨fun hne ↦ False.elim (hne rfl), id⟩
  | @star_step _ _ _ s₁ _ hp _ ihp ihr =>
    cases he with
    | star hep =>
      obtain ⟨hprog₁, hne₁⟩ := ihp hep rfl
      obtain ⟨hprog₂, hne₂⟩ := ihr (.star hep) ho
      have hle₁ := parse_le hp
      refine ⟨fun hne ↦ ?_, fun hI ↦ hne₂ (hne₁ hI)⟩
      by_cases h₂ : s₁ = s'
      · subst h₂
        exact hprog₁ hne
      · obtain ⟨hlen₂, hb₂⟩ := hprog₂ h₂
        exact ⟨Nat.lt_of_lt_of_le hlen₂ hle₁.1.length_le, hb₂⟩
  | @indent_succ r _ _ w w' I I' b b' hp ihp =>
    cases he with
    | indent hr hep =>
      injection ho with hs; subst hs
      obtain ⟨hprog, hne⟩ := ihp hep rfl
      have hle := parse_le hp
      refine ⟨fun hne_st ↦ ?_, fun hI ↦ ?_⟩
      · have hinner_ne : (⟨w, r.inv.image I, b⟩ : State T) ≠ ⟨w', I', b'⟩ := by
          intro heq
          injection heq with hw hIeq hb
          apply hne_st
          ext1
          · exact hw
          · dsimp only
            rw [← hIeq, inter_image_inv_image_of_isRelPlus hr]
          · exact hb
        exact hprog hinner_ne
      · exact inter_image_nonempty_of_subset_inv_image hle.2.1
          (hne (inv_image_nonempty_of_isRelPlus hr hI))
  | indent_fail => cases ho
  | pos _ ihp =>
    cases he with | pos _ hep => exact ihp hep ho
  | @align_succ _ _ w w' I I' b b' _ ihp =>
    cases he with
    | align hep =>
      injection ho with hs; subst hs
      obtain ⟨hprog, hne⟩ := ihp hep rfl
      refine ⟨fun hne_st ↦ ?_, hne⟩
      have hinner_ne : (⟨w, I, true⟩ : State T) ≠ ⟨w', I', b'⟩ := by
        intro heq
        injection heq with hw hIeq hb
        apply hne_st
        ext1
        · exact hw
        · exact hIeq
        · dsimp only
          rw [← hb, Bool.and_true]
      obtain ⟨hlen, hb'⟩ := hprog hinner_ne
      dsimp only at hb'
      exact ⟨hlen, by rw [hb', Bool.and_false]⟩
  | align_fail => cases ho

/-- **Theorem 2.1 (`sem:uniq`, `main.tex:594-607`)**: For a `PEG^>` grammar `g` and expression `e`
whose indentation relations lie in `ℜ⁺(ℕ)` (matching the `main.tex:584` standing qualification),
any token mode `t : SetRel ℕ ℕ` (in particular any `t ∈ ℜ⁺(ℕ)`), and any state `s`, parsing yields
at most one outcome `o`, and whenever `o = ⊤(s')`, we have `s' ≤ s`, `s ≠ s' → (s'.input <:+
s.input ∧ s'.input.length < s.input.length ∧ s'.aligned = false)`, and `s.indents.Nonempty →
s'.indents.Nonempty`. -/
theorem sem_uniq {N T : Type*} (g : AdamsGrammar N T) (hg : g.AllIndentRelPlus)
    (e : Expr N T) (he : e.AllIndentRelPlus) (t : SetRel ℕ ℕ) (s : State T) :
    (∀ o₁ o₂, Parse g e t s o₁ → Parse g e t s o₂ → o₁ = o₂) ∧
    (∀ s', Parse g e t s (some s') →
      s' ≤ s ∧
      (s ≠ s' → s'.input <:+ s.input ∧ s'.input.length < s.input.length ∧ s'.aligned = false) ∧
      (s.indents.Nonempty → s'.indents.Nonempty)) := by
  refine ⟨fun _ _ h₁ h₂ ↦ parse_unique h₁ h₂, fun s' h ↦ ?_⟩
  have hle := parse_le h
  obtain ⟨hprog, hne⟩ := parse_progress_and_nonempty hg he h
  exact ⟨hle, fun hne_st ↦ ⟨hle.1, (hprog hne_st).1, (hprog hne_st).2⟩, hne⟩

/-- Counterexample showing that the strict-progress and nonemptiness-preservation clauses of
Theorem 2.1 (`sem:uniq`, `main.tex:594-602`) fail without requiring indentation relations inside
`e` to belong to `ℜ⁺(ℕ)`: for `e = ε^∅`, `t = △ ∈ ℜ⁺(ℕ)`, and `s = (ε, {0}, tt)`, parsing yields
`s' = (ε, ∅, tt) ≠ s` with unchanged input `ε`, `s'.aligned = true`, and empty `s'.indents`. -/
theorem sem_uniq_counterexample_without_relPlus :
    ∃ (g : AdamsGrammar Empty Empty) (e : Expr Empty Empty) (t : SetRel ℕ ℕ)
      (s s' : State Empty),
      IsRelPlus t ∧ Parse g e t s (some s') ∧
      s ≠ s' ∧ s'.input = s.input ∧ s'.aligned = true ∧
      s.indents.Nonempty ∧ s'.indents = ∅ := by
  let g : AdamsGrammar Empty Empty := ⟨Empty.elim, .eps⟩
  let e : Expr Empty Empty := .indent ∅ .eps
  let s : State Empty := ⟨[], {0}, true⟩
  let s' : State Empty := ⟨[], ∅, true⟩
  have hparse : Parse g e SetRel.id s (some s') := by
    have hinner : Parse g .eps SetRel.id ⟨[], (∅ : SetRel ℕ ℕ).inv.image {0}, true⟩
        (some ⟨[], (∅ : SetRel ℕ ℕ).inv.image {0}, true⟩) := .eps _ _
    have hstep := Parse.indent_succ (r := (∅ : SetRel ℕ ℕ)) hinner
    have hempty : ({0} : Set ℕ) ∩ (∅ : SetRel ℕ ℕ).image ((∅ : SetRel ℕ ℕ).inv.image {0}) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, SetRel.mem_image, Set.mem_empty_iff_false, exists_false,
        and_false]
    rw [hempty] at hstep
    exact hstep
  refine ⟨g, e, SetRel.id, s, s', isRelPlus_id, hparse, ?_, rfl, rfl, Set.singleton_nonempty 0,
    rfl⟩
  intro heq
  have h0 : (0 : ℕ) ∈ s.indents := Set.mem_singleton 0
  rw [heq] at h0
  exact h0

/-! ### Theorem 2.2 (`sem:maineq`, `main.tex:677-707`) -/

/-- Theorem 2.2 (1a): `ε_s ~_g ε` (`main.tex:681`). -/
theorem sem_maineq_pos_eps {N T : Type*} (g : AdamsGrammar N T) (s : SetRel ℕ ℕ) :
    SemEquiv g (.pos s .eps) .eps := by
  rw [semEquiv_iff]
  intro t _ st o
  simp only [parse_pos_iff, parse_eps_iff]

/-- Theorem 2.2 (1b): `(p q)_s ~_g p_s q_s` (`main.tex:682`). -/
theorem sem_maineq_pos_seq {N T : Type*} (g : AdamsGrammar N T) (s : SetRel ℕ ℕ)
    (p q : Expr N T) :
    SemEquiv g (.pos s (.seq p q)) (.seq (.pos s p) (.pos s q)) := by
  rw [semEquiv_iff]
  intro t _ st o
  simp only [parse_pos_iff, parse_seq_iff]

/-- Theorem 2.2 (1c): `(p / q)_s ~_g p_s / q_s` (`main.tex:683`). -/
theorem sem_maineq_pos_choice {N T : Type*} (g : AdamsGrammar N T) (s : SetRel ℕ ℕ)
    (p q : Expr N T) :
    SemEquiv g (.pos s (.choice p q)) (.choice (.pos s p) (.pos s q)) := by
  rw [semEquiv_iff]
  intro t _ st o
  simp only [parse_pos_iff, parse_choice_iff]

/-- Theorem 2.2 (1d): `(!p)_s ~_g !(p_s)` (`main.tex:684`). -/
theorem sem_maineq_pos_not {N T : Type*} (g : AdamsGrammar N T) (s : SetRel ℕ ℕ)
    (p : Expr N T) :
    SemEquiv g (.pos s (.not p)) (.not (.pos s p)) := by
  rw [semEquiv_iff]
  intro t _ st o
  simp only [parse_pos_iff, parse_not_iff]

/-- Theorem 2.2 (1e): `(p*)_s ~_g (p_s)*` (`main.tex:685`). -/
theorem sem_maineq_pos_star {N T : Type*} (g : AdamsGrammar N T) (s : SetRel ℕ ℕ)
    (p : Expr N T) :
    SemEquiv g (.pos s (.star p)) (.star (.pos s p)) := by
  rw [semEquiv_iff]
  intro t _ st o
  rw [parse_pos_iff]
  constructor
  · intro h
    generalize heq : Expr.star p = e at h
    induction h with
    | star_fail hp =>
      injection heq with hp'; subst hp'
      exact .star_fail (.pos hp)
    | star_step hp _ _ ihr =>
      injection heq with hp'; subst hp'
      exact .star_step (.pos hp) (ihr rfl)
    | eps | term_succ | term_fail | nonterm | seq_succ | seq_fail | choice_left
    | choice_right | not_succ | not_fail | indent_succ | indent_fail | pos
    | align_succ | align_fail => cases heq
  · intro h
    have hrev : ∀ {t₀ : SetRel ℕ ℕ} {st₀ : State T} {o₀ : Option (State T)},
        Parse g (.star (.pos s p)) t₀ st₀ o₀ → Parse g (.star p) s st₀ o₀ := by
      intro t₀ st₀ o₀ h₀
      generalize heq : Expr.star (.pos s p) = e at h₀
      induction h₀ with
      | star_fail hp =>
        injection heq with hp'; subst hp'
        cases hp with | pos hp' => exact .star_fail hp'
      | star_step hp _ _ ihr =>
        injection heq with hp'; subst hp'
        cases hp with | pos hp' => exact .star_step hp' (ihr rfl)
      | eps | term_succ | term_fail | nonterm | seq_succ | seq_fail | choice_left
      | choice_right | not_succ | not_fail | indent_succ | indent_fail | pos
      | align_succ | align_fail => cases heq
    exact hrev h

/-- Theorem 2.2 (1f): `(p^r)_s ~_g (p_s)^r` (`main.tex:686`). -/
theorem sem_maineq_pos_indent {N T : Type*} (g : AdamsGrammar N T) (s r : SetRel ℕ ℕ)
    (p : Expr N T) :
    SemEquiv g (.pos s (.indent r p)) (.indent r (.pos s p)) := by
  rw [semEquiv_iff]
  intro t _ st o
  simp only [parse_pos_iff, parse_indent_iff]

/-- Theorem 2.2 (1g): `¦p¦_s ~_g ¦p_s¦` (`main.tex:687`). -/
theorem sem_maineq_pos_align {N T : Type*} (g : AdamsGrammar N T) (s : SetRel ℕ ℕ)
    (p : Expr N T) :
    SemEquiv g (.pos s (.align p)) (.align (.pos s p)) := by
  rw [semEquiv_iff]
  intro t _ st o
  simp only [parse_pos_iff, parse_align_iff]

/-- Theorem 2.2 (2a): `ε^r ~_g ε` for `r ∈ ℜ⁺(ℕ)` (`main.tex:689`). -/
theorem sem_maineq_indent_eps {N T : Type*} (g : AdamsGrammar N T) {r : SetRel ℕ ℕ}
    (hr : IsRelPlus r) :
    SemEquiv g (.indent r .eps) .eps := by
  rw [semEquiv_iff]
  intro t _ st o
  rcases st with ⟨w, I, b⟩
  simp only [parse_indent_iff, parse_eps_iff, exists_eq_left, indentOutcome_some,
    inter_image_inv_image_of_isRelPlus hr]

/-- Theorem 2.2 (2b): `(p / q)^r ~_g p^r / q^r` (`main.tex:690`). -/
theorem sem_maineq_indent_choice {N T : Type*} (g : AdamsGrammar N T) (r : SetRel ℕ ℕ)
    (p q : Expr N T) :
    SemEquiv g (.indent r (.choice p q)) (.choice (.indent r p) (.indent r q)) := by
  rw [semEquiv_iff]
  intro t _ st o
  rcases st with ⟨w, I, b⟩
  simp only [parse_indent_iff, parse_choice_iff]
  constructor
  · rintro ⟨o', (⟨s', hp, rfl⟩ | ⟨hp, hq⟩), rfl⟩
    · exact Or.inl ⟨⟨s'.input, I ∩ r.image s'.indents, s'.aligned⟩,
        ⟨some s', hp, (indentOutcome_some r I s').symm⟩, indentOutcome_some r I s'⟩
    · exact Or.inr ⟨⟨none, hp, (indentOutcome_none r I).symm⟩, ⟨o', hq, rfl⟩⟩
  · rintro (⟨s₁, ⟨o', hp, hEq⟩, rfl⟩ | ⟨⟨o₁, hp, hEq⟩, ⟨o₂, hq, rfl⟩⟩)
    · cases o' with
      | none => simp only [indentOutcome_none] at hEq; cases hEq
      | some s' =>
        simp only [indentOutcome_some] at hEq
        injection hEq with hs₁
        exact ⟨some s', Or.inl ⟨s', hp, rfl⟩, by simp only [indentOutcome_some, hs₁]⟩
    · cases o₁ with
      | none => exact ⟨o₂, Or.inr ⟨hp, hq⟩, rfl⟩
      | some _ => simp only [indentOutcome_some] at hEq; cases hEq

/-- Theorem 2.2 (2c): `(!p)^r ~_g !(p^r)` for `r ∈ ℜ⁺(ℕ)` (`main.tex:691`). -/
theorem sem_maineq_indent_not {N T : Type*} (g : AdamsGrammar N T) {r : SetRel ℕ ℕ}
    (hr : IsRelPlus r) (p : Expr N T) :
    SemEquiv g (.indent r (.not p)) (.not (.indent r p)) := by
  rw [semEquiv_iff]
  intro t _ st o
  rcases st with ⟨w, I, b⟩
  simp only [parse_indent_iff, parse_not_iff]
  constructor
  · rintro ⟨o', (⟨hp, rfl⟩ | ⟨⟨s', hp⟩, rfl⟩), rfl⟩
    · exact Or.inl ⟨⟨none, hp, (indentOutcome_none r I).symm⟩, by
        simp only [indentOutcome_some, inter_image_inv_image_of_isRelPlus hr]⟩
    · exact Or.inr ⟨⟨⟨s'.input, I ∩ r.image s'.indents, s'.aligned⟩,
        ⟨some s', hp, (indentOutcome_some r I s').symm⟩⟩, indentOutcome_none r I⟩
  · rintro (⟨⟨o₁, hp, hEq⟩, rfl⟩ | ⟨⟨s₁, ⟨o₁, hp, hEq⟩⟩, rfl⟩)
    · cases o₁ with
      | none =>
        exact ⟨some ⟨w, r.inv.image I, b⟩, Or.inl ⟨hp, rfl⟩, by
          simp only [indentOutcome_some, inter_image_inv_image_of_isRelPlus hr]⟩
      | some _ => simp only [indentOutcome_some] at hEq; cases hEq
    · cases o₁ with
      | none => simp only [indentOutcome_none] at hEq; cases hEq
      | some s' => exact ⟨none, Or.inr ⟨⟨s', hp⟩, rfl⟩, (indentOutcome_none r I).symm⟩

/-- Theorem 2.2 (2d): `(p_s)^r ~_g (p^r)_s` (`main.tex:692`). -/
theorem sem_maineq_indent_pos {N T : Type*} (g : AdamsGrammar N T) (r s : SetRel ℕ ℕ)
    (p : Expr N T) :
    SemEquiv g (.indent r (.pos s p)) (.pos s (.indent r p)) :=
  (sem_maineq_pos_indent g s r p).symm

/-- Theorem 2.2 (3a): `¦ε¦ ~_g ε` (`main.tex:694`). -/
theorem sem_maineq_align_eps {N T : Type*} (g : AdamsGrammar N T) :
    SemEquiv g (.align .eps) .eps := by
  rw [semEquiv_iff]
  intro t _ st o
  rcases st with ⟨w, I, b⟩
  simp only [parse_align_iff, parse_eps_iff, exists_eq_left, alignOutcome_some, Bool.and_true]

/-- Theorem 2.2 (3b): `¦p / q¦ ~_g ¦p¦ / ¦q¦` (`main.tex:695`). -/
theorem sem_maineq_align_choice {N T : Type*} (g : AdamsGrammar N T) (p q : Expr N T) :
    SemEquiv g (.align (.choice p q)) (.choice (.align p) (.align q)) := by
  rw [semEquiv_iff]
  intro t _ st o
  rcases st with ⟨w, I, b⟩
  simp only [parse_align_iff, parse_choice_iff]
  constructor
  · rintro ⟨o', (⟨s', hp, rfl⟩ | ⟨hp, hq⟩), rfl⟩
    · exact Or.inl ⟨⟨s'.input, s'.indents, b && s'.aligned⟩,
        ⟨some s', hp, (alignOutcome_some b s').symm⟩, alignOutcome_some b s'⟩
    · exact Or.inr ⟨⟨none, hp, (alignOutcome_none b).symm⟩, ⟨o', hq, rfl⟩⟩
  · rintro (⟨s₁, ⟨o', hp, hEq⟩, rfl⟩ | ⟨⟨o₁, hp, hEq⟩, ⟨o₂, hq, rfl⟩⟩)
    · cases o' with
      | none => simp only [alignOutcome_none] at hEq; cases hEq
      | some s' =>
        simp only [alignOutcome_some] at hEq
        injection hEq with hs₁
        exact ⟨some s', Or.inl ⟨s', hp, rfl⟩, by simp only [alignOutcome_some, hs₁]⟩
    · cases o₁ with
      | none => exact ⟨o₂, Or.inr ⟨hp, hq⟩, rfl⟩
      | some _ => simp only [alignOutcome_some] at hEq; cases hEq

/-- Theorem 2.2 (3c): `¦!p¦ ~_g !¦p¦` (`main.tex:696`). -/
theorem sem_maineq_align_not {N T : Type*} (g : AdamsGrammar N T) (p : Expr N T) :
    SemEquiv g (.align (.not p)) (.not (.align p)) := by
  rw [semEquiv_iff]
  intro t _ st o
  rcases st with ⟨w, I, b⟩
  simp only [parse_align_iff, parse_not_iff]
  constructor
  · rintro ⟨o', (⟨hp, rfl⟩ | ⟨⟨s', hp⟩, rfl⟩), rfl⟩
    · exact Or.inl ⟨⟨none, hp, (alignOutcome_none b).symm⟩, by
        simp only [alignOutcome_some, Bool.and_true]⟩
    · exact Or.inr ⟨⟨⟨s'.input, s'.indents, b && s'.aligned⟩,
        ⟨some s', hp, (alignOutcome_some b s').symm⟩⟩, alignOutcome_none b⟩
  · rintro (⟨⟨o₁, hp, hEq⟩, rfl⟩ | ⟨⟨s₁, ⟨o₁, hp, hEq⟩⟩, rfl⟩)
    · cases o₁ with
      | none =>
        exact ⟨some ⟨w, I, true⟩, Or.inl ⟨hp, rfl⟩, by
          simp only [alignOutcome_some, Bool.and_true]⟩
      | some _ => simp only [alignOutcome_some] at hEq; cases hEq
    · cases o₁ with
      | none => simp only [alignOutcome_none] at hEq; cases hEq
      | some s' => exact ⟨none, Or.inr ⟨⟨s', hp⟩, rfl⟩, (alignOutcome_none b).symm⟩

/-- Theorem 2.2 (3d): `¦p_s¦ ~_g ¦p¦_s` (`main.tex:697`). -/
theorem sem_maineq_align_pos {N T : Type*} (g : AdamsGrammar N T) (s : SetRel ℕ ℕ)
    (p : Expr N T) :
    SemEquiv g (.align (.pos s p)) (.pos s (.align p)) :=
  (sem_maineq_pos_align g s p).symm

/-- **Theorem 2.2 (`sem:maineq`, `main.tex:677-707`)**: Combined distributivity laws for position
(1), indentation (2), and alignment (3). -/
theorem sem_maineq {N T : Type*} (g : AdamsGrammar N T) (p q : Expr N T) :
    (∀ s : SetRel ℕ ℕ, IsRelPlus s → ∀ r : SetRel ℕ ℕ,
      SemEquiv g (.pos s .eps) .eps ∧
      SemEquiv g (.pos s (.seq p q)) (.seq (.pos s p) (.pos s q)) ∧
      SemEquiv g (.pos s (.choice p q)) (.choice (.pos s p) (.pos s q)) ∧
      SemEquiv g (.pos s (.not p)) (.not (.pos s p)) ∧
      SemEquiv g (.pos s (.star p)) (.star (.pos s p)) ∧
      SemEquiv g (.pos s (.indent r p)) (.indent r (.pos s p)) ∧
      SemEquiv g (.pos s (.align p)) (.align (.pos s p))) ∧
    (∀ r : SetRel ℕ ℕ, IsRelPlus r → ∀ s : SetRel ℕ ℕ,
      SemEquiv g (.indent r .eps) .eps ∧
      SemEquiv g (.indent r (.choice p q)) (.choice (.indent r p) (.indent r q)) ∧
      SemEquiv g (.indent r (.not p)) (.not (.indent r p)) ∧
      SemEquiv g (.indent r (.pos s p)) (.pos s (.indent r p))) ∧
    (∀ s : SetRel ℕ ℕ,
      SemEquiv g (.align .eps) .eps ∧
      SemEquiv g (.align (.choice p q)) (.choice (.align p) (.align q)) ∧
      SemEquiv g (.align (.not p)) (.not (.align p)) ∧
      SemEquiv g (.align (.pos s p)) (.pos s (.align p))) :=
  ⟨fun s _ r ↦ ⟨sem_maineq_pos_eps g s, sem_maineq_pos_seq g s p q,
      sem_maineq_pos_choice g s p q, sem_maineq_pos_not g s p, sem_maineq_pos_star g s p,
      sem_maineq_pos_indent g s r p, sem_maineq_pos_align g s p⟩,
   fun r hr s ↦ ⟨sem_maineq_indent_eps g hr, sem_maineq_indent_choice g r p q,
      sem_maineq_indent_not g hr p, sem_maineq_indent_pos g r s p⟩,
   fun s ↦ ⟨sem_maineq_align_eps g, sem_maineq_align_choice g p q,
      sem_maineq_align_not g p, sem_maineq_align_pos g s p⟩⟩

/-- Non-distributivity of indentation over concatenation (`main.tex:709-731`):
`(a b)^> ≁_g a^> b^>` on `(a^1 b^2, ℕ, ff)` under token mode `△`. -/
theorem indent_seq_not_semEquiv :
    ∃ (g : AdamsGrammar Empty Bool),
      ¬ SemEquiv g (.indent gtRel (.seq (.term false) (.term true)))
        (.seq (.indent gtRel (.term false)) (.indent gtRel (.term true))) := by
  let g : AdamsGrammar Empty Bool := ⟨Empty.elim, .eps⟩
  refine ⟨g, fun h ↦ ?_⟩
  let st : State Bool := ⟨[(false, 1), (true, 2)], Set.univ, false⟩
  have h1 : (1 : ℕ) ∈ gtRel.inv.image Set.univ :=
    SetRel.mem_image.mpr ⟨0, trivial, SetRel.mem_inv.mpr (mem_gtRel.mpr (by omega))⟩
  have hgt1 : gtRel.image {1} = {0} := by
    ext x
    simp only [SetRel.mem_image, Set.mem_singleton_iff, mem_gtRel, exists_eq_left]
    omega
  have ha_inner : Parse g (.term false) SetRel.id
      ⟨[(false, 1), (true, 2)], gtRel.inv.image Set.univ, false⟩
      (some ⟨[(true, 2)], {1}, false⟩) := by
    have hm : TermMatch SetRel.id false
        ⟨[(false, 1), (true, 2)], gtRel.inv.image Set.univ, false⟩ 1 [(true, 2)] {1} := by
      rw [termMatch_iff]
      refine ⟨rfl, Or.inl ⟨rfl, by rw [SetRel.inv_id, SetRel.image_id]; exact h1, ?_⟩⟩
      rw [SetRel.image_id, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h1)]
    exact .term_succ hm
  have ha_ind : Parse g (.indent gtRel (.term false)) SetRel.id st
      (some ⟨[(true, 2)], {0}, false⟩) := by
    have hstep := Parse.indent_succ (r := gtRel) ha_inner
    have hI : Set.univ ∩ gtRel.image {1} = {0} := by rw [Set.univ_inter, hgt1]
    rw [hI] at hstep
    exact hstep
  have h2 : (2 : ℕ) ∈ gtRel.inv.image {0} :=
    SetRel.mem_image.mpr ⟨0, Set.mem_singleton 0, SetRel.mem_inv.mpr (mem_gtRel.mpr (by omega))⟩
  have hb_inner : Parse g (.term true) SetRel.id
      ⟨[(true, 2)], gtRel.inv.image {0}, false⟩ (some ⟨[], {2}, false⟩) := by
    have hm : TermMatch SetRel.id true
        ⟨[(true, 2)], gtRel.inv.image {0}, false⟩ 2 [] {2} := by
      rw [termMatch_iff]
      refine ⟨rfl, Or.inl ⟨rfl, by rw [SetRel.inv_id, SetRel.image_id]; exact h2, ?_⟩⟩
      rw [SetRel.image_id, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h2)]
    exact .term_succ hm
  have hb_ind : Parse g (.indent gtRel (.term true)) SetRel.id
      ⟨[(true, 2)], {0}, false⟩ (some ⟨[], {0}, false⟩) := by
    have hstep := Parse.indent_succ (r := gtRel) hb_inner
    have hI : ({0} : Set ℕ) ∩ gtRel.image {2} = {0} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, SetRel.mem_image, mem_gtRel,
        exists_eq_left]
      omega
    rw [hI] at hstep
    exact hstep
  have hrhs : Parse g (.seq (.indent gtRel (.term false)) (.indent gtRel (.term true)))
      SetRel.id st (some ⟨[], {0}, false⟩) :=
    .seq_succ ha_ind hb_ind
  have hlhs := (semEquiv_iff.mp h SetRel.id isRelPlus_id st (some ⟨[], {0}, false⟩)).mpr hrhs
  rw [parse_indent_iff] at hlhs
  rcases hlhs with ⟨o', hseq, hEq⟩
  cases o' with
  | none => simp only [indentOutcome_none] at hEq; cases hEq
  | some s' =>
    cases hseq with
    | seq_succ hpa hpb =>
      have hEq1 := parse_unique hpa ha_inner
      injection hEq1 with hs₁
      rw [hs₁] at hpb
      cases hpb with
      | @term_succ _ _ _ i w' I' hm =>
        rw [termMatch_iff] at hm
        have hw : [(true, 2)] = (true, i) :: w' := hm.1
        injection hw with hhd _
        injection hhd with _ hi
        subst hi
        rcases hm.2 with ⟨_, hmem, _⟩ | ⟨hb, _, _⟩
        · rw [SetRel.inv_id, SetRel.image_id] at hmem
          simp only [Set.mem_singleton_iff] at hmem
          omega
        · cases hb

/-! ### Theorem 2.3 (`sem:absorb`, `main.tex:734-810`) -/

/-- Theorem 2.3 (1): Identity indentation law `p^△ ~_g p` (`main.tex:737`). -/
theorem sem_absorb_indent_id {N T : Type*} (g : AdamsGrammar N T) (p : Expr N T) :
    SemEquiv g (.indent SetRel.id p) p := by
  rw [semEquiv_iff]
  intro t _ st o
  rcases st with ⟨w, I, b⟩
  rw [parse_indent_iff]
  simp only [SetRel.inv_id, SetRel.image_id]
  constructor
  · rintro ⟨o', hp, rfl⟩
    cases o' with
    | none => simp only [indentOutcome_none]; exact hp
    | some s' =>
      simp only [indentOutcome_some, SetRel.image_id]
      have hsub := (parse_le hp).2.1
      rw [Set.inter_eq_right.mpr hsub]
      exact hp
  · intro hp
    cases o with
    | none => exact ⟨none, hp, (indentOutcome_none SetRel.id I).symm⟩
    | some s' =>
      refine ⟨some s', hp, ?_⟩
      simp only [indentOutcome_some, SetRel.image_id]
      have hsub := (parse_le hp).2.1
      rw [Set.inter_eq_right.mpr hsub]

/-- Theorem 2.3 (2) (repaired order): Composition law of indentations
`(p^r)^s ~_g p^(r ○ s)` for all `r, s : SetRel ℕ ℕ` (in particular `r, s ∈ ℜ⁺(ℕ)`,
`main.tex:738-739, 386`). Under `main.tex:386`'s left-to-right relational composition
`SetRel.comp r s = {(x, z) | ∃ y, (x, y) ∈ r ∧ (y, z) ∈ s}`, the inner relation `r` applies first
and the outer relation `s` second, giving `r ○ s` rather than `s ○ r`. -/
theorem sem_absorb_indent_comp {N T : Type*} (g : AdamsGrammar N T)
    (r s : SetRel ℕ ℕ) (p : Expr N T) :
    SemEquiv g (.indent s (.indent r p)) (.indent (SetRel.comp r s) p) := by
  rw [semEquiv_iff]
  intro t _ st o
  rcases st with ⟨w, I, b⟩
  simp only [parse_indent_iff, SetRel.inv_comp, setRel_comp_image]
  constructor
  · rintro ⟨o₁, ⟨o₂, hp, rfl⟩, rfl⟩
    refine ⟨o₂, hp, ?_⟩
    cases o₂ with
    | none => simp only [indentOutcome_none]
    | some s'' =>
      simp only [indentOutcome_some]
      rw [setRel_inter_image_inv_image_inter s, setRel_comp_image]
  · rintro ⟨o₂, hp, rfl⟩
    refine ⟨indentOutcome r (s.inv.image I) o₂, ⟨o₂, hp, rfl⟩, ?_⟩
    cases o₂ with
    | none => simp only [indentOutcome_none]
    | some s'' =>
      simp only [indentOutcome_some]
      rw [setRel_inter_image_inv_image_inter s, setRel_comp_image]

/-- Counterexample disproving the literal order `(p^r)^s ~_g p^(s ○ r)` in Theorem 2.3 (2)
(`main.tex:738-739`) under `main.tex:386`'s relational composition `SetRel.comp s r =
{(x, z) | ∃ y, (x, y) ∈ s ∧ (y, z) ∈ r}`: taking bijections `r = swap 0 1` and `s = swap 1 2`
in `ℜ⁺(ℕ)`, on `(a^0, {2}, ff)` under mode `△`, `(a^r)^s` succeeds while `a^(s ○ r)` fails. -/
theorem sem_absorb_indent_comp_literal_counterexample :
    ∃ (g : AdamsGrammar Empty Unit) (p : Expr Empty Unit) (r s : SetRel ℕ ℕ),
      IsRelPlus r ∧ IsRelPlus s ∧
      ¬ SemEquiv g (.indent s (.indent r p)) (.indent (SetRel.comp s r) p) := by
  let fR : ℕ → ℕ := fun n ↦ if n = 0 then 1 else if n = 1 then 0 else n
  let fS : ℕ → ℕ := fun n ↦ if n = 1 then 2 else if n = 2 then 1 else n
  let r : SetRel ℕ ℕ := {p | p.2 = fR p.1}
  let s : SetRel ℕ ℕ := {p | p.2 = fS p.1}
  have hr : IsRelPlus r := by
    rw [isRelPlus_iff]
    intro x
    refine ⟨fR x, ?_⟩
    change x = fR (fR x)
    rcases x with _ | _ | n <;> simp [fR]
  have hs : IsRelPlus s := by
    rw [isRelPlus_iff]
    intro x
    refine ⟨fS x, ?_⟩
    change x = fS (fS x)
    rcases x with _ | _ | _ | n <;> simp [fS]
  let g : AdamsGrammar Empty Unit := ⟨Empty.elim, .eps⟩
  let st : State Unit := ⟨[((), 0)], {2}, false⟩
  refine ⟨g, .term (), r, s, hr, hs, fun heq ↦ ?_⟩
  have hs_inv : s.inv.image {2} = {1} := by
    ext x
    simp only [SetRel.mem_image, Set.mem_singleton_iff, SetRel.mem_inv, exists_eq_left]
    change (2 : ℕ) = fS x ↔ x = 1
    rcases x with _ | _ | _ | n <;> simp [fS]
  have hr_inv : r.inv.image {1} = {0} := by
    ext x
    simp only [SetRel.mem_image, Set.mem_singleton_iff, SetRel.mem_inv, exists_eq_left]
    change (1 : ℕ) = fR x ↔ x = 0
    rcases x with _ | _ | n <;> simp [fR]
  have hterm : Parse g (.term ()) SetRel.id ⟨[((), 0)], {0}, false⟩ (some ⟨[], {0}, false⟩) := by
    refine .term_succ (termMatch_iff.mpr ⟨rfl, Or.inl ⟨rfl, ?_, ?_⟩⟩)
    · rw [SetRel.inv_id, SetRel.image_id]; exact Set.mem_singleton 0
    · rw [SetRel.image_id, Set.inter_self]
  have hr_img : r.image {0} = {1} := by
    ext x
    simp only [SetRel.mem_image, Set.mem_singleton_iff, exists_eq_left]
    change x = fR 0 ↔ x = 1
    rfl
  have hs_img : s.image {1} = {2} := by
    ext x
    simp only [SetRel.mem_image, Set.mem_singleton_iff, exists_eq_left]
    change x = fS 1 ↔ x = 2
    rfl
  have hlhs : Parse g (.indent s (.indent r (.term ()))) SetRel.id st (some ⟨[], {2}, false⟩) := by
    have h1 : Parse g (.indent r (.term ())) SetRel.id ⟨[((), 0)], s.inv.image {2}, false⟩
        (some ⟨[], {1}, false⟩) := by
      rw [hs_inv]
      have hstep := Parse.indent_succ (r := r) (by rw [hr_inv]; exact hterm)
      rw [hr_img, Set.inter_self] at hstep
      exact hstep
    have h2 := Parse.indent_succ (r := s) h1
    rw [hs_img, Set.inter_self] at h2
    exact h2
  have hrhs := (semEquiv_iff.mp heq SetRel.id isRelPlus_id st (some ⟨[], {2}, false⟩)).mp hlhs
  rw [parse_indent_iff] at hrhs
  rcases hrhs with ⟨o', ht, hEq⟩
  cases o' with
  | none => simp only [indentOutcome_none] at hEq; cases hEq
  | some s' =>
    dsimp only [st] at ht
    cases ht with
    | @term_succ _ _ _ i w' I' hm =>
      rw [termMatch_iff] at hm
      have hw : [((), 0)] = ((), i) :: w' := hm.1
      injection hw with hhd _
      injection hhd with _ hi
      subst hi
      rcases hm.2 with ⟨_, hmem, _⟩ | ⟨hb, _, _⟩
      · rw [SetRel.inv_id, SetRel.image_id, SetRel.inv_comp, setRel_comp_image] at hmem
        obtain ⟨y, hy, h0y⟩ := SetRel.mem_image.mp hmem
        obtain ⟨z, hz, hyz⟩ := SetRel.mem_image.mp hy
        rw [Set.mem_singleton_iff.mp hz] at hyz
        have h1 : (2 : ℕ) = fR y := SetRel.mem_inv.mp hyz
        have h2 : y = fS 0 := SetRel.mem_inv.mp h0y
        have hy0 : y = 0 := h2
        subst hy0
        have h21 : (2 : ℕ) = 1 := h1
        omega
      · cases hb

/-- Theorem 2.3 (3): Distributivity (commutativity) of indentation and alignment
`¦p¦^r ~_g ¦p^r¦` (`main.tex:740-741`). -/
theorem sem_absorb_indent_align {N T : Type*} (g : AdamsGrammar N T) (r : SetRel ℕ ℕ)
    (p : Expr N T) :
    SemEquiv g (.indent r (.align p)) (.align (.indent r p)) := by
  rw [semEquiv_iff]
  intro t _ st o
  rcases st with ⟨w, I, b⟩
  simp only [parse_indent_iff, parse_align_iff]
  constructor
  · rintro ⟨o₁, ⟨o₂, hp, rfl⟩, rfl⟩
    refine ⟨indentOutcome r I o₂, ⟨o₂, hp, rfl⟩, ?_⟩
    cases o₂ <;> simp only [alignOutcome_none, alignOutcome_some, indentOutcome_none,
      indentOutcome_some]
  · rintro ⟨o₁, ⟨o₂, hp, rfl⟩, rfl⟩
    refine ⟨alignOutcome b o₂, ⟨o₂, hp, rfl⟩, ?_⟩
    cases o₂ <;> simp only [alignOutcome_none, alignOutcome_some, indentOutcome_none,
      indentOutcome_some]

/-- Theorem 2.3 (4): Idempotence of alignment `¦¦p¦¦ ~_g ¦p¦` (`main.tex:742`). -/
theorem sem_absorb_align_align {N T : Type*} (g : AdamsGrammar N T) (p : Expr N T) :
    SemEquiv g (.align (.align p)) (.align p) := by
  rw [semEquiv_iff]
  intro t _ st o
  rcases st with ⟨w, I, b⟩
  simp only [parse_align_iff]
  constructor
  · rintro ⟨o₁, ⟨o₂, hp, rfl⟩, rfl⟩
    refine ⟨o₂, hp, ?_⟩
    cases o₂ with
    | none => simp only [alignOutcome_none]
    | some s' => simp only [alignOutcome_some, Bool.true_and]
  · rintro ⟨o₂, hp, rfl⟩
    refine ⟨alignOutcome true o₂, ⟨o₂, hp, rfl⟩, ?_⟩
    cases o₂ with
    | none => simp only [alignOutcome_none]
    | some s' => simp only [alignOutcome_some, Bool.true_and]

/-- Theorem 2.3 (5) (`sem:absorb:loc`): Cancellation of outer token modes `(p_s)_t ~_g p_s`
(`main.tex:743-746`). -/
theorem sem_absorb_pos_pos {N T : Type*} (g : AdamsGrammar N T) (s r : SetRel ℕ ℕ)
    (p : Expr N T) :
    SemEquiv g (.pos r (.pos s p)) (.pos s p) := by
  rw [semEquiv_iff]
  intro t _ st o
  simp only [parse_pos_iff]

/-- Theorem 2.3 (6): Terminal alignment property `¦a¦ ~_g a_△` (`main.tex:747-748`). -/
theorem sem_absorb_align_term {N T : Type*} (g : AdamsGrammar N T) (a : T) :
    SemEquiv g (.align (.term a)) (.pos SetRel.id (.term a)) := by
  rw [semEquiv_iff]
  intro t _ st o
  rcases st with ⟨w, I, b⟩
  rw [parse_align_iff, parse_pos_iff]
  have hmatch : ∀ i w' I',
      TermMatch t a ⟨w, I, true⟩ i w' I' ↔ TermMatch SetRel.id a ⟨w, I, b⟩ i w' I' := by
    intro i w' I'
    simp only [termMatch_iff, SetRel.inv_id, SetRel.image_id]
    constructor
    · rintro ⟨hw, ⟨hfalse, _⟩ | ⟨_, hi, hI⟩⟩
      · cases hfalse
      · refine ⟨hw, ?_⟩
        cases b
        · exact Or.inl ⟨rfl, hi, by
            rw [hI, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hi)]⟩
        · exact Or.inr ⟨rfl, hi, hI⟩
    · rintro ⟨hw, ⟨_, hi, hI⟩ | ⟨_, hi, hI⟩⟩
      · exact ⟨hw, Or.inr ⟨trivial, hi, by
          rw [hI, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hi)]⟩⟩
      · exact ⟨hw, Or.inr ⟨trivial, hi, hI⟩⟩
  constructor
  · rintro ⟨o', hp, rfl⟩
    cases hp with
    | term_succ hm =>
      simp only [alignOutcome_some, Bool.and_false]
      exact .term_succ ((hmatch _ _ _).mp hm)
    | term_fail hnf =>
      simp only [alignOutcome_none]
      exact .term_fail (fun ⟨i, w', I', hm⟩ ↦ hnf ⟨i, w', I', (hmatch i w' I').mpr hm⟩)
  · intro hp
    cases hp with
    | term_succ hm =>
      exact ⟨some ⟨_, _, false⟩, .term_succ ((hmatch _ _ _).mpr hm), by
        simp only [alignOutcome_some, Bool.and_false]⟩
    | term_fail hnf =>
      exact ⟨none, .term_fail (fun ⟨i, w', I', hm⟩ ↦ hnf ⟨i, w', I', (hmatch i w' I').mp hm⟩),
        (alignOutcome_none b).symm⟩

/-- **Theorem 2.3 (`sem:absorb`, `main.tex:733-749`)**: Combined absorption, composition (repaired
order `r ○ s`), commutativity, idempotence, cancellation, and terminal-alignment laws. -/
theorem sem_absorb {N T : Type*} (g : AdamsGrammar N T) (p : Expr N T) (a : T)
    (r s : SetRel ℕ ℕ) :
    SemEquiv g (.indent SetRel.id p) p ∧
    SemEquiv g (.indent s (.indent r p)) (.indent (SetRel.comp r s) p) ∧
    SemEquiv g (.indent r (.align p)) (.align (.indent r p)) ∧
    SemEquiv g (.align (.align p)) (.align p) ∧
    SemEquiv g (.pos r (.pos s p)) (.pos s p) ∧
    SemEquiv g (.align (.term a)) (.pos SetRel.id (.term a)) :=
  ⟨sem_absorb_indent_id g p, sem_absorb_indent_comp g r s p, sem_absorb_indent_align g r p,
   sem_absorb_align_align g p, sem_absorb_pos_pos g s r p, sem_absorb_align_term g a⟩

/-! ### Theorem 2.4 (`sem:alnhelp`, `main.tex:823-842`) -/

/-- Theorem 2.4 (1): If `p` is zero-consuming, then `¦p q¦ ~_g ¦p¦ ¦q¦` (`main.tex:827-830`). -/
theorem sem_alnhelp_zero {N T : Type*} (g : AdamsGrammar N T) {p q : Expr N T}
    (hp0 : ZeroConsuming g p) :
    SemEquiv g (.align (.seq p q)) (.seq (.align p) (.align q)) := by
  rw [semEquiv_iff]
  intro t ht st o
  rcases st with ⟨w, I, b⟩
  simp only [parse_align_iff, parse_seq_iff]
  constructor
  · rintro ⟨o', (⟨s₁, hp, hq⟩ | ⟨hp, rfl⟩), rfl⟩
    · have hs₁ : s₁ = ⟨w, I, true⟩ := zeroConsuming_iff.mp hp0 t ht ⟨w, I, true⟩ s₁ hp
      subst hs₁
      exact Or.inl ⟨⟨w, I, b⟩, ⟨some ⟨w, I, true⟩, hp, by
        simp only [alignOutcome_some, Bool.and_true]⟩, ⟨o', hq, rfl⟩⟩
    · exact Or.inr ⟨⟨none, hp, (alignOutcome_none b).symm⟩, alignOutcome_none b⟩
  · rintro (⟨s₁, ⟨o₁, hp, hEq₁⟩, ⟨o₂, hq, rfl⟩⟩ | ⟨⟨o₁, hp, hEq₁⟩, rfl⟩)
    · cases o₁ with
      | none => simp only [alignOutcome_none] at hEq₁; cases hEq₁
      | some s' =>
        have hs' : s' = ⟨w, I, true⟩ := zeroConsuming_iff.mp hp0 t ht ⟨w, I, true⟩ s' hp
        subst hs'
        simp only [alignOutcome_some, Bool.and_true] at hEq₁
        injection hEq₁ with hs₁
        subst hs₁
        exact ⟨o₂, Or.inl ⟨⟨w, I, true⟩, hp, hq⟩, rfl⟩
    · cases o₁ with
      | none => exact ⟨none, Or.inr ⟨hp, rfl⟩, (alignOutcome_none b).symm⟩
      | some _ => simp only [alignOutcome_some] at hEq₁; cases hEq₁

/-- Theorem 2.4 (2): If `g` and `p` have all indentation relations in `ℜ⁺(ℕ)` and `p` is strictly
consuming, then `¦p q¦ ~_g ¦p¦ q` (`main.tex:831-834`). -/
theorem sem_alnhelp_pos {N T : Type*} (g : AdamsGrammar N T)
    (hg : g.AllIndentRelPlus) {p q : Expr N T} (hep : p.AllIndentRelPlus)
    (hp1 : PosConsuming g p) :
    SemEquiv g (.align (.seq p q)) (.seq (.align p) q) := by
  rw [semEquiv_iff]
  intro t ht st o
  rcases st with ⟨w, I, b⟩
  simp only [parse_align_iff, parse_seq_iff]
  constructor
  · rintro ⟨o', (⟨s₁, hp, hq⟩ | ⟨hp, rfl⟩), rfl⟩
    · have hne : (⟨w, I, true⟩ : State T) ≠ s₁ :=
        (posConsuming_iff.mp hp1 t ht ⟨w, I, true⟩ s₁ hp).symm
      have hb₁ : s₁.aligned = false :=
        (parse_progress_and_nonempty hg hep hp).1 hne |>.2
      have hs₁_eq : (⟨s₁.input, s₁.indents, b && s₁.aligned⟩ : State T) = s₁ := by
        rcases s₁ with ⟨w₁, I₁, b₁⟩
        dsimp only at hb₁
        subst hb₁
        simp only [Bool.and_false]
      have ho'_eq : alignOutcome b o' = o' := by
        cases o' with
        | none => exact alignOutcome_none b
        | some s₂ =>
          have hb₂ : s₂.aligned = false := by
            have hle := (parse_le hq).2.2
            rw [hb₁] at hle
            cases hb : s₂.aligned
            · rfl
            · rw [hb] at hle; exact (hle rfl).symm
          rcases s₂ with ⟨w₂, I₂, b₂⟩
          dsimp only at hb₂
          subst hb₂
          simp only [alignOutcome_some, Bool.and_false]
      rw [ho'_eq]
      exact Or.inl ⟨s₁, ⟨some s₁, hp, by simp only [alignOutcome_some, hs₁_eq]⟩, hq⟩
    · exact Or.inr ⟨⟨none, hp, (alignOutcome_none b).symm⟩, alignOutcome_none b⟩
  · rintro (⟨s₁, ⟨o₁, hp, hEq₁⟩, hq⟩ | ⟨⟨o₁, hp, hEq₁⟩, rfl⟩)
    · cases o₁ with
      | none => simp only [alignOutcome_none] at hEq₁; cases hEq₁
      | some s' =>
        have hne : (⟨w, I, true⟩ : State T) ≠ s' :=
          (posConsuming_iff.mp hp1 t ht ⟨w, I, true⟩ s' hp).symm
        have hb' : s'.aligned = false :=
          (parse_progress_and_nonempty hg hep hp).1 hne |>.2
        simp only [alignOutcome_some, hb', Bool.and_false] at hEq₁
        injection hEq₁ with hs₁
        have hs₁' : s₁ = s' := by
          rcases s' with ⟨w', I', b'⟩
          dsimp only at hb'
          subst hb'
          exact hs₁
        subst hs₁'
        have ho_eq : alignOutcome b o = o := by
          cases o with
          | none => exact alignOutcome_none b
          | some s₂ =>
            have hb₂ : s₂.aligned = false := by
              have hle := (parse_le hq).2.2
              rw [hb'] at hle
              cases hb : s₂.aligned
              · rfl
              · rw [hb] at hle; exact (hle rfl).symm
            rcases s₂ with ⟨w₂, I₂, b₂⟩
            dsimp only at hb₂
            subst hb₂
            simp only [alignOutcome_some, Bool.and_false]
        exact ⟨o, Or.inl ⟨s₁, hp, hq⟩, ho_eq.symm⟩
    · cases o₁ with
      | none => exact ⟨none, Or.inr ⟨hp, rfl⟩, (alignOutcome_none b).symm⟩
      | some _ => simp only [alignOutcome_some] at hEq₁; cases hEq₁

/-- Counterexample showing Theorem 2.4 (2) (`sem:alnhelp`, `main.tex:831-834`) fails without
requiring indentation relations inside `p` to belong to `ℜ⁺(ℕ)`. -/
theorem sem_alnhelp_pos_counterexample_without_relPlus :
    ∃ (g : AdamsGrammar Empty Unit) (p q : Expr Empty Unit),
      PosConsuming g p ∧ ¬ SemEquiv g (.align (.seq p q)) (.seq (.align p) q) := by
  let S : SetRel ℕ ℕ := {(0, 1)}
  let R : SetRel ℕ ℕ := {(0, 0)}
  let g : AdamsGrammar Empty Unit := ⟨Empty.elim, .eps⟩
  let p : Expr Empty Unit := .seq (.not (.not (.indent S (.term ())))) (.indent R .eps)
  let q : Expr Empty Unit := .term ()
  have hp1 : PosConsuming g p := by
    rw [posConsuming_iff]
    intro t _ s s' hp
    rcases s with ⟨w, I, b⟩
    dsimp only [p] at hp
    cases hp with
    | seq_succ hnn hind =>
      cases hnn with
      | not_succ hnot =>
        cases hnot with
        | not_fail hS =>
          cases hS with
          | indent_succ hterm =>
            have h1I : 1 ∈ I := by
              cases hterm with
              | term_succ hm =>
                rw [termMatch_iff] at hm
                have hne : (S.inv.image I).Nonempty := by
                  rcases hm.2 with ⟨_, hi, _⟩ | ⟨_, hi, _⟩
                  · obtain ⟨j, hj, _⟩ := SetRel.mem_image.mp hi
                    exact ⟨j, hj⟩
                  · exact ⟨_, hi⟩
                obtain ⟨y, hy⟩ := hne
                obtain ⟨x, hx, hxy⟩ := SetRel.mem_image.mp hy
                have hpair : (y, x) = (0, 1) := SetRel.mem_inv.mp hxy
                injection hpair with _ hx1
                rwa [← hx1]
            cases hind with
            | indent_succ heps =>
              cases heps
              intro heq
              have h1' : (1 : ℕ) ∈ I ∩ R.image (R.inv.image I) := by
                have := congrArg State.indents heq
                dsimp only at this
                rw [this]
                exact h1I
              obtain ⟨_, hy⟩ := h1'
              obtain ⟨y, _, hy1⟩ := SetRel.mem_image.mp hy
              have hpair : (y, 1) = (0, 0) := hy1
              injection hpair with _ h01
              omega
  refine ⟨g, p, q, hp1, fun heq ↦ ?_⟩
  let st : State Unit := ⟨[((), 0)], {0, 1}, false⟩
  have hS_inv : S.inv.image ({0, 1} : Set ℕ) = {0} := by
    ext x
    simp only [SetRel.mem_image, SetRel.mem_inv, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, _ | _, hxy⟩
      · have hpair : (x, y) = (0, 1) := hxy
        exact congrArg Prod.fst hpair
      · have hpair : (x, y) = (0, 1) := hxy
        exact congrArg Prod.fst hpair
    · rintro rfl
      exact ⟨1, Or.inr rfl, rfl⟩
  have hR_img : ({0, 1} : Set ℕ) ∩ R.image (R.inv.image {0, 1}) = {0} := by
    ext x
    simp only [Set.mem_inter_iff, SetRel.mem_image, SetRel.mem_inv, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, y, _, hyx⟩
      have hpair : (y, x) = (0, 0) := hyx
      exact congrArg Prod.snd hpair
    · rintro rfl
      exact ⟨Or.inl rfl, 0, ⟨0, Or.inl rfl, rfl⟩, rfl⟩
  have hterm0 : Parse g (.term ()) gtRel ⟨[((), 0)], {0}, true⟩ (some ⟨[], {0}, false⟩) :=
    .term_succ (termMatch_iff.mpr ⟨rfl, Or.inr ⟨rfl, Set.mem_singleton 0, rfl⟩⟩)
  have hp_true : Parse g p gtRel ⟨[((), 0)], {0, 1}, true⟩ (some ⟨[((), 0)], {0}, true⟩) := by
    have hS_parse := Parse.indent_succ (r := S) (by rw [hS_inv]; exact hterm0)
    refine .seq_succ (.not_succ (.not_fail hS_parse)) ?_
    have hstep := Parse.indent_succ (r := R)
      (Parse.eps (g := g) gtRel ⟨[((), 0)], R.inv.image {0, 1}, true⟩)
    rw [hR_img] at hstep
    exact hstep
  have hlhs : Parse g (.align (.seq p q)) gtRel st (some ⟨[], {0}, false⟩) := by
    have hstep := Parse.align_succ (b := false) (.seq_succ hp_true hterm0)
    simp only [Bool.and_false] at hstep
    exact hstep
  have hrhs := (semEquiv_iff.mp heq gtRel isRelPlus_gtRel st (some ⟨[], {0}, false⟩)).mp hlhs
  dsimp only [st] at hrhs
  cases hrhs with
  | seq_succ halnp hq =>
    cases halnp with
    | align_succ hp' =>
      have hEq := parse_unique hp' hp_true
      injection hEq with hs₁
      injection hs₁ with hw' hI' hb'
      subst hw' hI' hb'
      simp only [Bool.false_and] at hq
      dsimp only [q] at hq
      cases hq with
      | @term_succ _ _ _ i _ _ hm =>
        rw [termMatch_iff] at hm
        have hw : [((), 0)] = [((), i)] := hm.1
        injection hw with hhd _
        injection hhd with _ hi
        subst hi
        rcases hm.2 with ⟨_, hmem, _⟩ | ⟨hb, _, _⟩
        · obtain ⟨j, hj, h0j⟩ := SetRel.mem_image.mp hmem
          rw [Set.mem_singleton_iff.mp hj] at h0j
          have hgt : 0 > 0 := mem_gtRel.mp (SetRel.mem_inv.mp h0j)
          omega
        · cases hb

/-- Remark after Theorem 2.4 (`main.tex:841-842`): if `r ∈ ℜ⁺(ℕ)` and `p` is zero-consuming, then
`(p q)^r ~_g p^r q^r`. -/
theorem sem_indent_seq_zero {N T : Type*} (g : AdamsGrammar N T) {r : SetRel ℕ ℕ}
    (hr : IsRelPlus r) {p q : Expr N T} (hp0 : ZeroConsuming g p) :
    SemEquiv g (.indent r (.seq p q)) (.seq (.indent r p) (.indent r q)) := by
  rw [semEquiv_iff]
  intro t ht st o
  rcases st with ⟨w, I, b⟩
  simp only [parse_indent_iff, parse_seq_iff]
  constructor
  · rintro ⟨o', (⟨s₁, hp, hq⟩ | ⟨hp, rfl⟩), rfl⟩
    · have hs₁ : s₁ = ⟨w, r.inv.image I, b⟩ :=
        zeroConsuming_iff.mp hp0 t ht ⟨w, r.inv.image I, b⟩ s₁ hp
      subst hs₁
      exact Or.inl ⟨⟨w, I, b⟩, ⟨some ⟨w, r.inv.image I, b⟩, hp, by
        simp only [indentOutcome_some, inter_image_inv_image_of_isRelPlus hr]⟩, ⟨o', hq, rfl⟩⟩
    · exact Or.inr ⟨⟨none, hp, (indentOutcome_none r I).symm⟩, indentOutcome_none r I⟩
  · rintro (⟨s₁, ⟨o₁, hp, hEq₁⟩, ⟨o₂, hq, rfl⟩⟩ | ⟨⟨o₁, hp, hEq₁⟩, rfl⟩)
    · cases o₁ with
      | none => simp only [indentOutcome_none] at hEq₁; cases hEq₁
      | some s' =>
        have hs' : s' = ⟨w, r.inv.image I, b⟩ :=
          zeroConsuming_iff.mp hp0 t ht ⟨w, r.inv.image I, b⟩ s' hp
        subst hs'
        simp only [indentOutcome_some, inter_image_inv_image_of_isRelPlus hr] at hEq₁
        injection hEq₁ with hs₁
        subst hs₁
        exact ⟨o₂, Or.inl ⟨⟨w, r.inv.image I, b⟩, hp, hq⟩, rfl⟩
    · cases o₁ with
      | none => exact ⟨none, Or.inr ⟨hp, rfl⟩, (indentOutcome_none r I).symm⟩
      | some _ => simp only [indentOutcome_some] at hEq₁; cases hEq₁

/-! ### Theorem 2.5 (`sem:locind`, `main.tex:847-857`) -/

/-- **Theorem 2.5 (`sem:locind`, `main.tex:847-857`)**: Position and indentation of a terminal
agree when the alignment flag is `ff` and the token mode is `△` (holding for every
`s : SetRel ℕ ℕ`, and in particular every `s ∈ ℜ⁺(ℕ)`). -/
theorem sem_locind {N T : Type*} (g : AdamsGrammar N T) (a : T) (s : SetRel ℕ ℕ)
    (w : List (T × ℕ)) (I : Set ℕ) (o : Option (State T)) :
    Parse g (.pos s (.term a)) SetRel.id ⟨w, I, false⟩ o ↔
    Parse g (.indent s (.term a)) SetRel.id ⟨w, I, false⟩ o := by
  rw [parse_pos_iff, parse_indent_iff]
  have hmatch : ∀ i w',
      (∃ I', TermMatch s a ⟨w, I, false⟩ i w' I') ↔
      (∃ I', TermMatch SetRel.id a ⟨w, s.inv.image I, false⟩ i w' I') := by
    intro i w'
    simp only [termMatch_iff, SetRel.inv_id, SetRel.image_id, Bool.false_eq_true, false_and,
      or_false, true_and]
    constructor
    · rintro ⟨_, hw, hi, _⟩
      exact ⟨s.inv.image I ∩ {i}, hw, hi, rfl⟩
    · rintro ⟨_, hw, hi, _⟩
      exact ⟨I ∩ s.image {i}, hw, hi, rfl⟩
  constructor
  · intro hp
    cases hp with
    | @term_succ _ _ _ i w' I' hm =>
      rw [termMatch_iff] at hm
      rcases hm with ⟨hw, ⟨_, hi, hI'⟩ | ⟨hfalse, _⟩⟩
      · have hm' : TermMatch SetRel.id a ⟨w, s.inv.image I, false⟩ i w' {i} := by
          rw [termMatch_iff]
          refine ⟨hw, Or.inl ⟨rfl, ?_, ?_⟩⟩
          · rw [SetRel.inv_id, SetRel.image_id]; exact hi
          · rw [SetRel.image_id, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hi)]
        exact ⟨some ⟨w', {i}, false⟩, .term_succ hm', by
          simp only [indentOutcome_some, hI']⟩
      · cases hfalse
    | term_fail hnf =>
      refine ⟨none, .term_fail ?_, (indentOutcome_none s I).symm⟩
      rintro ⟨i, w', I', hm'⟩
      obtain ⟨I'', hm''⟩ := (hmatch i w').mpr ⟨I', hm'⟩
      exact hnf ⟨i, w', I'', hm''⟩
  · rintro ⟨o', hp, rfl⟩
    cases hp with
    | @term_succ _ _ _ i w' I' hm' =>
      rw [termMatch_iff] at hm'
      rcases hm' with ⟨hw, ⟨_, hi, hI'⟩ | ⟨hfalse, _⟩⟩
      · rw [SetRel.inv_id, SetRel.image_id] at hi
        rw [SetRel.image_id, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hi)] at hI'
        simp only [indentOutcome_some, hI']
        exact .term_succ (termMatch_iff.mpr ⟨hw, Or.inl ⟨rfl, hi, rfl⟩⟩)
      · cases hfalse
    | term_fail hnf =>
      simp only [indentOutcome_none]
      refine .term_fail ?_
      rintro ⟨i, w', I', hm⟩
      obtain ⟨I'', hm''⟩ := (hmatch i w').mp ⟨I', hm⟩
      exact hnf ⟨i, w', I'', hm''⟩

/-! ### Toy example from Section 2.1 (`main.tex:551-569`) -/

/-- Verification of the Section 2.1 toy example (`main.tex:551-569`): parsing `¦a b¦^>` on
`(a^2 b^3, ℕ, ff)` under token mode `≥` succeeds with `(ε, {0, 1}, ff)`. -/
theorem toy_example_parse :
    ∀ g : AdamsGrammar Empty Bool,
      Parse g (.indent gtRel (.align (.seq (.term false) (.term true)))) geRel
        ⟨[(false, 2), (true, 3)], Set.univ, false⟩
        (some ⟨[], {0, 1}, false⟩) := by
  intro g
  have h2 : (2 : ℕ) ∈ gtRel.inv.image Set.univ :=
    SetRel.mem_image.mpr ⟨0, trivial, SetRel.mem_inv.mpr (mem_gtRel.mpr (by omega))⟩
  have ha : Parse g (.term false) geRel
      ⟨[(false, 2), (true, 3)], gtRel.inv.image Set.univ, true⟩
      (some ⟨[(true, 3)], {2}, false⟩) :=
    .term_succ (termMatch_iff.mpr ⟨rfl, Or.inr ⟨rfl, h2, rfl⟩⟩)
  have h3 : (3 : ℕ) ∈ geRel.inv.image {2} :=
    SetRel.mem_image.mpr ⟨2, Set.mem_singleton 2, SetRel.mem_inv.mpr (mem_geRel.mpr (by omega))⟩
  have hI2 : ({2} : Set ℕ) ∩ geRel.image {3} = {2} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, SetRel.mem_image, mem_geRel,
      exists_eq_left]
    omega
  have hb : Parse g (.term true) geRel ⟨[(true, 3)], {2}, false⟩ (some ⟨[], {2}, false⟩) :=
    .term_succ (termMatch_iff.mpr ⟨rfl, Or.inl ⟨rfl, h3, hI2.symm⟩⟩)
  have haln : Parse g (.align (.seq (.term false) (.term true))) geRel
      ⟨[(false, 2), (true, 3)], gtRel.inv.image Set.univ, false⟩ (some ⟨[], {2}, false⟩) := by
    have h := Parse.align_succ (b := false) (.seq_succ ha hb)
    simp only [Bool.and_false] at h
    exact h
  have hstep := Parse.indent_succ (r := gtRel) haln
  have h01 : Set.univ ∩ gtRel.image {2} = {0, 1} := by
    ext x
    simp only [Set.univ_inter, SetRel.mem_image, Set.mem_singleton_iff, mem_gtRel,
      exists_eq_left, Set.mem_insert_iff]
    omega
  rw [h01] at hstep
  exact hstep

end Papers.arxiv_1706_06497

end
