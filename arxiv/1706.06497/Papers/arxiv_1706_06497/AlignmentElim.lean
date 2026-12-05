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

public import Papers.arxiv_1706_06497.Splitting

/-!
# General Grammar Replacement and Alignment Elimination

Formalizes Section 3.3 of Härmel Nestra, *Alignment Elimination from Adams' Grammars*
(`arXiv:1706.06497`, `main.tex:1238-1314`):

* `SemEquiv.parse_iff_all`: semantic equivalence over `ℜ⁺(ℕ)` automatically holds for every
  binary relation `t ∈ ℜ(ℕ)` via column-bounded relation padding.
* Theorem 3.4 (`trans:align:gen`, `main.tex:1260-1271`): general soundness theorem for replacing
  grammar productions by semantically equivalent ones.
* Alignment elimination `elimAlign` (`f(e)`), `elimAlignA` (`f(¦e¦)`), Step 1 grammar
  `alignStep1Grammar`, and alignment-free grammar `alignElimGrammar` (`G'`).
* Theorem 3.5 (`trans:align:thm`, `main.tex:1294-1313`): `f(¦e¦) ~_{G'} ¦f(e)¦`.
* Full semantic equivalence of `g` and `alignElimGrammar g` (`alignElimGrammar_start_iff`) and
  alignment-freeness (`alignElimGrammar_alignFree`).
-/

public section

namespace Papers.arxiv_1706_06497

/-! ### Padding arbitrary token modes into `ℜ⁺(ℕ)` and Theorem 3.4 (`trans:align:gen`) -/

/-- Pad a binary relation `t : SetRel ℕ ℕ` at a fresh column `M` so that the result lies in
`ℜ⁺(ℕ)` while agreeing with `t` on all pairs whose first coordinate is `< M`. -/
private def padRel (M : ℕ) (t : SetRel ℕ ℕ) : SetRel ℕ ℕ :=
  t ∪ {p | p.1 = M}

private theorem isRelPlus_padRel (M : ℕ) (t : SetRel ℕ ℕ) : IsRelPlus (padRel M t) := by
  rw [isRelPlus_iff]
  intro x
  exact ⟨M, Or.inr rfl⟩

private theorem termMatch_padRel_iff {T : Type*} {M : ℕ} {t : SetRel ℕ ℕ} {a : T} {s : State T}
    (hbound : ∀ p ∈ s.input, p.2 < M) {i : ℕ} {w' : List (T × ℕ)} {I' : Set ℕ} :
    TermMatch t a s i w' I' ↔ TermMatch (padRel M t) a s i w' I' := by
  simp only [termMatch_iff]
  constructor <;> rintro ⟨hw, hcase⟩
  · have hiM : i < M := hbound (a, i) (by rw [hw]; exact List.mem_cons_self)
    refine ⟨hw, ?_⟩
    rcases hcase with ⟨hb, hi, hI⟩ | ⟨hb, hi, hI⟩
    · refine Or.inl ⟨hb, ?_, ?_⟩
      · obtain ⟨j, hj, hji⟩ := SetRel.mem_image.mp hi
        exact SetRel.mem_image.mpr ⟨j, hj, SetRel.mem_inv.mpr (Or.inl (SetRel.mem_inv.mp hji))⟩
      · rw [hI]
        congr 1
        ext j
        simp only [SetRel.mem_image, Set.mem_singleton_iff, exists_eq_left, padRel,
          Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · exact Or.inl
        · rintro (h | h)
          · exact h
          · omega
    · exact Or.inr ⟨hb, hi, hI⟩
  · have hiM : i < M := hbound (a, i) (by rw [hw]; exact List.mem_cons_self)
    refine ⟨hw, ?_⟩
    rcases hcase with ⟨hb, hi, hI⟩ | ⟨hb, hi, hI⟩
    · refine Or.inl ⟨hb, ?_, ?_⟩
      · obtain ⟨j, hj, hji⟩ := SetRel.mem_image.mp hi
        have hmem : (i, j) ∈ padRel M t := SetRel.mem_inv.mp hji
        rcases hmem with ht | hM
        · exact SetRel.mem_image.mpr ⟨j, hj, SetRel.mem_inv.mpr ht⟩
        · change i = M at hM; omega
      · rw [hI]
        congr 1
        ext j
        simp only [SetRel.mem_image, Set.mem_singleton_iff, exists_eq_left, padRel,
          Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro (h | h)
          · exact h
          · omega
        · exact Or.inl
    · exact Or.inr ⟨hb, hi, hI⟩

private theorem parse_padRel_iff {N T : Type*} {g : AdamsGrammar N T} {M : ℕ}
    {e : Expr N T} {t : SetRel ℕ ℕ} {s : State T} {o : Option (State T)}
    (hbound : ∀ p ∈ s.input, p.2 < M) :
    Parse g e t s o ↔ Parse g e (padRel M t) s o := by
  have hsub_bound : ∀ {s₁ s₂ : State T}, s₂ ≤ s₁ → (∀ p ∈ s₁.input, p.2 < M) →
      ∀ p ∈ s₂.input, p.2 < M := by
    intro s₁ s₂ hle hb p hp
    exact hb p (hle.1.subset hp)
  constructor
  · intro h
    induction h with
    | eps => exact .eps _ _
    | term_succ hm => exact .term_succ ((termMatch_padRel_iff hbound).mp hm)
    | term_fail hnf =>
      exact .term_fail (fun ⟨i, w', I', hm⟩ ↦ hnf ⟨i, w', I', (termMatch_padRel_iff hbound).mpr hm⟩)
    | nonterm _ ih => exact .nonterm (ih hbound)
    | seq_succ hp _ ihp ihq =>
      exact .seq_succ (ihp hbound) (ihq (hsub_bound (parse_le hp) hbound))
    | seq_fail _ ihp => exact .seq_fail (ihp hbound)
    | choice_left _ ihp => exact .choice_left (ihp hbound)
    | choice_right _ _ ihp ihq => exact .choice_right (ihp hbound) (ihq hbound)
    | not_succ _ ihp => exact .not_succ (ihp hbound)
    | not_fail _ ihp => exact .not_fail (ihp hbound)
    | star_fail _ ihp => exact .star_fail (ihp hbound)
    | star_step hp _ ihp ihr =>
      exact .star_step (ihp hbound) (ihr (hsub_bound (parse_le hp) hbound))
    | indent_succ _ ihp => exact .indent_succ (ihp hbound)
    | indent_fail _ ihp => exact .indent_fail (ihp hbound)
    | pos hp => exact .pos hp
    | align_succ _ ihp => exact .align_succ (ihp hbound)
    | align_fail _ ihp => exact .align_fail (ihp hbound)
  · intro h
    generalize hpad : padRel M t = t' at h
    induction h with
    | eps => exact .eps _ _
    | term_succ hm =>
      subst hpad
      exact .term_succ ((termMatch_padRel_iff hbound).mpr hm)
    | term_fail hnf =>
      subst hpad
      exact .term_fail (fun ⟨i, w', I', hm⟩ ↦ hnf ⟨i, w', I', (termMatch_padRel_iff hbound).mp hm⟩)
    | nonterm _ ih => exact .nonterm (ih hbound hpad)
    | seq_succ hp _ ihp ihq =>
      exact .seq_succ (ihp hbound hpad) (ihq (hsub_bound (parse_le hp) hbound) hpad)
    | seq_fail _ ihp => exact .seq_fail (ihp hbound hpad)
    | choice_left _ ihp => exact .choice_left (ihp hbound hpad)
    | choice_right _ _ ihp ihq => exact .choice_right (ihp hbound hpad) (ihq hbound hpad)
    | not_succ _ ihp => exact .not_succ (ihp hbound hpad)
    | not_fail _ ihp => exact .not_fail (ihp hbound hpad)
    | star_fail _ ihp => exact .star_fail (ihp hbound hpad)
    | star_step hp _ ihp ihr =>
      exact .star_step (ihp hbound hpad) (ihr (hsub_bound (parse_le hp) hbound) hpad)
    | indent_succ _ ihp => exact .indent_succ (ihp hbound hpad)
    | indent_fail _ ihp => exact .indent_fail (ihp hbound hpad)
    | pos hp => exact .pos hp
    | align_succ _ ihp => exact .align_succ (ihp hbound hpad)
    | align_fail _ ihp => exact .align_fail (ihp hbound hpad)

private theorem exists_strict_col_bound {T : Type*} (w : List (T × ℕ)) :
    ∃ M : ℕ, ∀ p ∈ w, p.2 < M := by
  induction w with
  | nil => exact ⟨0, fun _ h ↦ by cases h⟩
  | cons hd tl ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨max (hd.2 + 1) M, fun p hp ↦ ?_⟩
    rcases List.mem_cons.mp hp with rfl | htl
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (hM p htl) (Nat.le_max_right _ _)

/-- Semantic equivalence over `ℜ⁺(ℕ)` automatically extends to every binary relation `t ∈ ℜ(ℕ)`
because any finite input string has a bounded set of column indices. -/
theorem SemEquiv.parse_iff_all {N T : Type*} {g : AdamsGrammar N T} {p q : Expr N T}
    (h : SemEquiv g p q) (t : SetRel ℕ ℕ) (s : State T) (o : Option (State T)) :
    Parse g p t s o ↔ Parse g q t s o := by
  obtain ⟨M, hM⟩ := exists_strict_col_bound s.input
  rw [parse_padRel_iff hM, semEquiv_iff.mp h (padRel M t) (isRelPlus_padRel M t) s o,
    ← parse_padRel_iff hM]

/-- `ZeroConsuming` over `ℜ⁺(ℕ)` automatically extends to every binary relation `t ∈ ℜ(ℕ)`. -/
theorem ZeroConsuming.parse_eq_all {N T : Type*} {g : AdamsGrammar N T} {p : Expr N T}
    (h : ZeroConsuming g p) (t : SetRel ℕ ℕ) (s s' : State T) (hp : Parse g p t s (some s')) :
    s' = s := by
  obtain ⟨M, hM⟩ := exists_strict_col_bound s.input
  exact zeroConsuming_iff.mp h (padRel M t) (isRelPlus_padRel M t) s s'
    ((parse_padRel_iff hM).mp hp)

/-- `PosConsuming` over `ℜ⁺(ℕ)` automatically extends to every binary relation `t ∈ ℜ(ℕ)`. -/
theorem PosConsuming.parse_ne_all {N T : Type*} {g : AdamsGrammar N T} {p : Expr N T}
    (h : PosConsuming g p) (t : SetRel ℕ ℕ) (s s' : State T) (hp : Parse g p t s (some s')) :
    s' ≠ s := by
  obtain ⟨M, hM⟩ := exists_strict_col_bound s.input
  exact posConsuming_iff.mp h (padRel M t) (isRelPlus_padRel M t) s s'
    ((parse_padRel_iff hM).mp hp)

/-- **Theorem 3.4 (`trans:align:gen`, `main.tex:1260-1271`)**: If two `PEG^>` grammars `g₁, g₂`
over the same non-terminals and terminals satisfy `d₁(X) ~_{g₁} d₂(X)` for every `X ∈ N`, then
every parsing derivation in `g₂` is also valid in `g₁` (for every expression `e`, token mode `t`,
state `s`, and outcome `o`). -/
theorem trans_align_gen {N T : Type*} (g₁ g₂ : AdamsGrammar N T)
    (hprod : ∀ x : N, SemEquiv g₁ (g₁.prod x) (g₂.prod x))
    {e : Expr N T} {t : SetRel ℕ ℕ} {s : State T} {o : Option (State T)}
    (h : Parse g₂ e t s o) : Parse g₁ e t s o := by
  induction h with
  | eps => exact .eps _ _
  | term_succ hm => exact .term_succ hm
  | term_fail hnf => exact .term_fail hnf
  | @nonterm x _ _ _ _ ih =>
    exact .nonterm ((hprod x).parse_iff_all _ _ _ |>.mpr ih)
  | seq_succ _ _ ihp ihq => exact .seq_succ ihp ihq
  | seq_fail _ ihp => exact .seq_fail ihp
  | choice_left _ ihp => exact .choice_left ihp
  | choice_right _ _ ihp ihq => exact .choice_right ihp ihq
  | not_succ _ ihp => exact .not_succ ihp
  | not_fail _ ihp => exact .not_fail ihp
  | star_fail _ ihp => exact .star_fail ihp
  | star_step _ _ ihp ihr => exact .star_step ihp ihr
  | indent_succ _ ihp => exact .indent_succ ihp
  | indent_fail _ ihp => exact .indent_fail ihp
  | pos _ ihp => exact .pos ihp
  | align_succ _ ihp => exact .align_succ ihp
  | align_fail _ ihp => exact .align_fail ihp

/-! ### Section 3.3: Alignment elimination and Theorem 3.5 (`trans:align:thm`) -/

/-- Step 1 grammar of alignment elimination (`main.tex:1244-1245`): adds a copy `Sum.inr x` for
each non-terminal `Sum.inl x` with production `¦d(x)¦`. -/
def alignStep1Grammar {N T : Type*} (g : AdamsGrammar N T) : AdamsGrammar (N ⊕ N) T where
  prod
    | Sum.inl x => (g.prod x).mapNT Sum.inl
    | Sum.inr x => .align ((g.prod x).mapNT Sum.inl)
  start := g.start.mapNT Sum.inl

/- Mutual definition of `elimAlign` (`f(e)`) and `elimAlignA` (`f(¦e¦)`) implementing Steps 2–3
of alignment elimination (`main.tex:1246-1255, 1273-1276`). -/
mutual
  /-- Alignment-eliminating translation `f(e)` of an unaligned expression `e`. -/
  noncomputable def elimAlign {N T : Type*} (g : AdamsGrammar N T) :
      Expr N T → Expr (N ⊕ N) T
    | .eps => .eps
    | .term a => .term a
    | .nonterm x => .nonterm (Sum.inl x)
    | .seq p q => .seq (elimAlign g p) (elimAlign g q)
    | .choice p q => .choice (elimAlign g p) (elimAlign g q)
    | .not p => .not (elimAlign g p)
    | .star p => .star (elimAlign g p)
    | .indent r p => .indent r (elimAlign g p)
    | .pos s p => .pos s (elimAlign g p)
    | .align p => elimAlignA g p

  /-- Alignment-eliminating translation `f(¦e¦)` pushing an outer alignment down to terminals
  (`a_△`) and aligned non-terminal copies (`Sum.inr x`). -/
  noncomputable def elimAlignA {N T : Type*} (g : AdamsGrammar N T) :
      Expr N T → Expr (N ⊕ N) T
    | .eps => .eps
    | .term a => .pos SetRel.id (.term a)
    | .nonterm x => .nonterm (Sum.inr x)
    | .seq p q =>
      @ite _ (ZeroConsuming g p) (Classical.propDecidable _)
        (.seq (elimAlignA g p) (elimAlignA g q))
        (.seq (elimAlignA g p) (elimAlign g q))
    | .choice p q => .choice (elimAlignA g p) (elimAlignA g q)
    | .not p => .not (elimAlignA g p)
    | .star p => .star (elimAlign g p)
    | .indent r p => .indent r (elimAlignA g p)
    | .pos s p => .pos s (elimAlignA g p)
    | .align p => elimAlignA g p
end

@[simp] theorem elimAlign_eps {N T : Type*} (g : AdamsGrammar N T) :
    elimAlign g .eps = .eps := by rfl
@[simp] theorem elimAlign_term {N T : Type*} (g : AdamsGrammar N T) (a : T) :
    elimAlign g (.term a) = .term a := by rfl
@[simp] theorem elimAlign_nonterm {N T : Type*} (g : AdamsGrammar N T) (x : N) :
    elimAlign g (.nonterm x) = .nonterm (Sum.inl x) := by rfl
@[simp] theorem elimAlign_seq {N T : Type*} (g : AdamsGrammar N T) (p q : Expr N T) :
    elimAlign g (.seq p q) = .seq (elimAlign g p) (elimAlign g q) := by rfl
@[simp] theorem elimAlign_choice {N T : Type*} (g : AdamsGrammar N T) (p q : Expr N T) :
    elimAlign g (.choice p q) = .choice (elimAlign g p) (elimAlign g q) := by rfl
@[simp] theorem elimAlign_not {N T : Type*} (g : AdamsGrammar N T) (p : Expr N T) :
    elimAlign g (.not p) = .not (elimAlign g p) := by rfl
@[simp] theorem elimAlign_indent {N T : Type*} (g : AdamsGrammar N T) (r : SetRel ℕ ℕ)
    (p : Expr N T) : elimAlign g (.indent r p) = .indent r (elimAlign g p) := by rfl
@[simp] theorem elimAlign_pos {N T : Type*} (g : AdamsGrammar N T) (s : SetRel ℕ ℕ)
    (p : Expr N T) : elimAlign g (.pos s p) = .pos s (elimAlign g p) := by rfl
@[simp] theorem elimAlign_align {N T : Type*} (g : AdamsGrammar N T) (p : Expr N T) :
    elimAlign g (.align p) = elimAlignA g p := by rfl

@[simp] theorem elimAlignA_eps {N T : Type*} (g : AdamsGrammar N T) :
    elimAlignA g .eps = .eps := by rfl
@[simp] theorem elimAlignA_term {N T : Type*} (g : AdamsGrammar N T) (a : T) :
    elimAlignA g (.term a) = .pos SetRel.id (.term a) := by rfl
@[simp] theorem elimAlignA_nonterm {N T : Type*} (g : AdamsGrammar N T) (x : N) :
    elimAlignA g (.nonterm x) = .nonterm (Sum.inr x) := by rfl
@[simp] theorem elimAlignA_choice {N T : Type*} (g : AdamsGrammar N T) (p q : Expr N T) :
    elimAlignA g (.choice p q) = .choice (elimAlignA g p) (elimAlignA g q) := by rfl
@[simp] theorem elimAlignA_not {N T : Type*} (g : AdamsGrammar N T) (p : Expr N T) :
    elimAlignA g (.not p) = .not (elimAlignA g p) := by rfl
@[simp] theorem elimAlignA_indent {N T : Type*} (g : AdamsGrammar N T) (r : SetRel ℕ ℕ)
    (p : Expr N T) : elimAlignA g (.indent r p) = .indent r (elimAlignA g p) := by rfl
@[simp] theorem elimAlignA_pos {N T : Type*} (g : AdamsGrammar N T) (s : SetRel ℕ ℕ)
    (p : Expr N T) : elimAlignA g (.pos s p) = .pos s (elimAlignA g p) := by rfl
@[simp] theorem elimAlignA_align {N T : Type*} (g : AdamsGrammar N T) (p : Expr N T) :
    elimAlignA g (.align p) = elimAlignA g p := by rfl

/-- Equation for `elimAlignA g (p q)` when `p` is zero-consuming. -/
theorem elimAlignA_seq_of_zero {N T : Type*} (g : AdamsGrammar N T) {p q : Expr N T}
    (hp0 : ZeroConsuming g p) :
    elimAlignA g (.seq p q) = .seq (elimAlignA g p) (elimAlignA g q) := by
  change (@ite _ (ZeroConsuming g p) (Classical.propDecidable _) _ _) = _
  simp only [hp0, ↓reduceIte]

/-- Equation for `elimAlignA g (p q)` when `p` is not zero-consuming. -/
theorem elimAlignA_seq_of_not_zero {N T : Type*} (g : AdamsGrammar N T) {p q : Expr N T}
    (hnp0 : ¬ ZeroConsuming g p) :
    elimAlignA g (.seq p q) = .seq (elimAlignA g p) (elimAlign g q) := by
  change (@ite _ (ZeroConsuming g p) (Classical.propDecidable _) _ _) = _
  simp only [hnp0, ↓reduceIte]

/-- The alignment-free grammar `G'` produced by Steps 1–3 of alignment elimination
(`main.tex:1244-1255, 1276`). -/
noncomputable def alignElimGrammar {N T : Type*} (g : AdamsGrammar N T) :
    AdamsGrammar (N ⊕ N) T where
  prod
    | Sum.inl x => elimAlign g (g.prod x)
    | Sum.inr x => elimAlignA g (g.prod x)
  start := elimAlign g g.start

/-- Production equation of `alignElimGrammar` on original non-terminals. -/
@[simp]
theorem alignElimGrammar_prod_inl {N T : Type*} (g : AdamsGrammar N T) (x : N) :
    (alignElimGrammar g).prod (Sum.inl x) = elimAlign g (g.prod x) := by rfl

/-- Production equation of `alignElimGrammar` on aligned non-terminal copies. -/
@[simp]
theorem alignElimGrammar_prod_inr {N T : Type*} (g : AdamsGrammar N T) (x : N) :
    (alignElimGrammar g).prod (Sum.inr x) = elimAlignA g (g.prod x) := by rfl

/-- Start expression equation of `alignElimGrammar`. -/
@[simp]
theorem alignElimGrammar_start {N T : Type*} (g : AdamsGrammar N T) :
    (alignElimGrammar g).start = elimAlign g g.start := by rfl

/-- Both `elimAlign` and `elimAlignA` produce alignment-free expressions. -/
theorem elimAlign_and_A_alignFree {N T : Type*} (g : AdamsGrammar N T) (e : Expr N T) :
    (elimAlign g e).AlignFree ∧ (elimAlignA g e).AlignFree := by
  induction e with
  | eps => exact ⟨.eps, .eps⟩
  | term a => exact ⟨.term a, .pos SetRel.id (.term a)⟩
  | nonterm x => exact ⟨.nonterm _, .nonterm _⟩
  | seq p q ihp ihq =>
    refine ⟨.seq ihp.1 ihq.1, ?_⟩
    by_cases hp0 : ZeroConsuming g p
    · rw [elimAlignA_seq_of_zero g hp0]; exact .seq ihp.2 ihq.2
    · rw [elimAlignA_seq_of_not_zero g hp0]; exact .seq ihp.2 ihq.1
  | choice _ _ ihp ihq => exact ⟨.choice ihp.1 ihq.1, .choice ihp.2 ihq.2⟩
  | not _ ihp => exact ⟨.not ihp.1, .not ihp.2⟩
  | star _ ihp => exact ⟨.star ihp.1, .star ihp.1⟩
  | indent r _ ihp => exact ⟨.indent r ihp.1, .indent r ihp.2⟩
  | pos s _ ihp => exact ⟨.pos s ihp.1, .pos s ihp.2⟩
  | align _ ihp => exact ⟨ihp.2, ihp.2⟩

/-- `alignElimGrammar g` is alignment-free (`main.tex:1241`). -/
theorem alignElimGrammar_alignFree {N T : Type*} (g : AdamsGrammar N T) :
    (alignElimGrammar g).AlignFree := by
  rw [AdamsGrammar.alignFree_iff]
  refine ⟨fun y ↦ ?_, (elimAlign_and_A_alignFree g g.start).1⟩
  cases y with
  | inl x => exact (elimAlign_and_A_alignFree g (g.prod x)).1
  | inr x => exact (elimAlign_and_A_alignFree g (g.prod x)).2

/-- `elimAlign` and `elimAlignA` preserve `AllIndentRelPlus`. -/
theorem elimAlign_and_A_allIndentRelPlus {N T : Type*} (g : AdamsGrammar N T) {e : Expr N T}
    (he : e.AllIndentRelPlus) :
    (elimAlign g e).AllIndentRelPlus ∧ (elimAlignA g e).AllIndentRelPlus := by
  induction he with
  | eps => exact ⟨.eps, .eps⟩
  | term a => exact ⟨.term a, .pos SetRel.id (.term a)⟩
  | nonterm x => exact ⟨.nonterm _, .nonterm _⟩
  | @seq p q _ _ ihp ihq =>
    refine ⟨.seq ihp.1 ihq.1, ?_⟩
    by_cases hp0 : ZeroConsuming g p
    · rw [elimAlignA_seq_of_zero g hp0]; exact .seq ihp.2 ihq.2
    · rw [elimAlignA_seq_of_not_zero g hp0]; exact .seq ihp.2 ihq.1
  | choice _ _ ihp ihq => exact ⟨.choice ihp.1 ihq.1, .choice ihp.2 ihq.2⟩
  | not _ ihp => exact ⟨.not ihp.1, .not ihp.2⟩
  | star _ ihp => exact ⟨.star ihp.1, .star ihp.1⟩
  | indent hr _ ihp => exact ⟨.indent hr ihp.1, .indent hr ihp.2⟩
  | pos s _ ihp => exact ⟨.pos s ihp.1, .pos s ihp.2⟩
  | align _ ihp => exact ⟨ihp.2, ihp.2⟩

/-- `alignElimGrammar g` preserves `AllIndentRelPlus`. -/
theorem alignElimGrammar_allIndentRelPlus {N T : Type*} {g : AdamsGrammar N T}
    (hg : g.AllIndentRelPlus) : (alignElimGrammar g).AllIndentRelPlus := by
  rw [AdamsGrammar.allIndentRelPlus_iff]
  intro y
  cases y with
  | inl x =>
    exact (elimAlign_and_A_allIndentRelPlus g (AdamsGrammar.allIndentRelPlus_iff.mp hg x)).1
  | inr x =>
    exact (elimAlign_and_A_allIndentRelPlus g (AdamsGrammar.allIndentRelPlus_iff.mp hg x)).2

/-- Step 1 grammar preserves parsing of all expressions from `g` (`main.tex:1277-1278`). -/
theorem alignStep1Grammar_parse_mapNT {N T : Type*} (g : AdamsGrammar N T)
    {e : Expr N T} {t : SetRel ℕ ℕ} {s : State T} {o : Option (State T)} :
    Parse (alignStep1Grammar g) (e.mapNT Sum.inl) t s o ↔ Parse g e t s o :=
  parse_mapNT_iff Sum.inl g (alignStep1Grammar g) (fun _ ↦ rfl)

private theorem alignStep1Grammar_allIndentRelPlus {N T : Type*} {g : AdamsGrammar N T}
    (hg : g.AllIndentRelPlus) : (alignStep1Grammar g).AllIndentRelPlus := by
  rw [AdamsGrammar.allIndentRelPlus_iff]
  intro y
  cases y with
  | inl x => exact (AdamsGrammar.allIndentRelPlus_iff.mp hg x).mapNT
  | inr x => exact .align (AdamsGrammar.allIndentRelPlus_iff.mp hg x).mapNT

/-- In Step 1 grammar `G₁`, `elimAlign g e ~_{G₁} e.mapNT inl` and
`elimAlignA g e ~_{G₁} ¦e.mapNT inl¦` (`main.tex:1278-1280`). -/
private theorem elimAlign_semEquiv_step1 {N T : Type*} {g : AdamsGrammar N T}
    (hg_ind : g.AllIndentRelPlus) {e : Expr N T}
    (he_rep : e.RepFree) (he_ind : e.AllIndentRelPlus) (he_split : e.SplitConcat g) :
    SemEquiv (alignStep1Grammar g) (elimAlign g e) (e.mapNT Sum.inl) ∧
    SemEquiv (alignStep1Grammar g) (elimAlignA g e) (.align (e.mapNT Sum.inl)) := by
  induction he_rep with
  | eps =>
    simp only [elimAlign_eps, elimAlignA_eps, Expr.mapNT_eps]
    exact ⟨SemEquiv.refl _, (sem_maineq_align_eps (alignStep1Grammar g)).symm⟩
  | term a =>
    simp only [elimAlign_term, elimAlignA_term, Expr.mapNT_term]
    exact ⟨SemEquiv.refl _, (sem_absorb_align_term (alignStep1Grammar g) a).symm⟩
  | nonterm x =>
    simp only [elimAlign_nonterm, elimAlignA_nonterm, Expr.mapNT_nonterm]
    refine ⟨SemEquiv.refl _, ?_⟩
    rw [semEquiv_iff]
    intro t _ st o
    rw [parse_nonterm_iff, parse_align_iff]
    change Parse (alignStep1Grammar g) (.align ((g.prod x).mapNT Sum.inl)) t st o ↔ _
    rw [parse_align_iff]
    constructor
    · rintro ⟨o', hp, rfl⟩
      exact ⟨o', .nonterm hp, rfl⟩
    · rintro ⟨o', hp, rfl⟩
      exact ⟨o', parse_nonterm_iff.mp hp, rfl⟩
  | @seq p q _ _ ihp ihq =>
    cases he_ind with | seq hip hiq =>
    cases he_split with | seq hsp hsp_p hsp_q =>
    obtain ⟨hp_eq, hpA_eq⟩ := ihp hip hsp_p
    obtain ⟨hq_eq, hqA_eq⟩ := ihq hiq hsp_q
    simp only [elimAlign_seq, Expr.mapNT_seq]
    refine ⟨hp_eq.seq hq_eq, ?_⟩
    by_cases hp0 : ZeroConsuming g p
    · rw [elimAlignA_seq_of_zero g hp0]
      have hp0_step1 : ZeroConsuming (alignStep1Grammar g) (p.mapNT Sum.inl) := by
        rw [zeroConsuming_iff]
        intro t ht s s' hp
        exact zeroConsuming_iff.mp hp0 t ht s s' ((alignStep1Grammar_parse_mapNT g).mp hp)
      exact (hpA_eq.seq hqA_eq).trans (sem_alnhelp_zero (alignStep1Grammar g) hp0_step1).symm
    · rw [elimAlignA_seq_of_not_zero g hp0]
      have hp1 : PosConsuming g p := hsp.resolve_left hp0
      have hp1_step1 : PosConsuming (alignStep1Grammar g) (p.mapNT Sum.inl) := by
        rw [posConsuming_iff]
        intro t ht s s' hp
        exact posConsuming_iff.mp hp1 t ht s s' ((alignStep1Grammar_parse_mapNT g).mp hp)
      exact (hpA_eq.seq hq_eq).trans
        (sem_alnhelp_pos (alignStep1Grammar g) (alignStep1Grammar_allIndentRelPlus hg_ind)
          hip.mapNT hp1_step1).symm
  | choice _ _ ihp ihq =>
    cases he_ind with | choice hip hiq =>
    cases he_split with | choice hsp_p hsp_q =>
    obtain ⟨hp_eq, hpA_eq⟩ := ihp hip hsp_p
    obtain ⟨hq_eq, hqA_eq⟩ := ihq hiq hsp_q
    simp only [elimAlign_choice, elimAlignA_choice, Expr.mapNT_choice]
    exact ⟨hp_eq.choice hq_eq,
      (hpA_eq.choice hqA_eq).trans (sem_maineq_align_choice (alignStep1Grammar g) _ _).symm⟩
  | not _ ihp =>
    cases he_ind with | not hip =>
    cases he_split with | not hsp_p =>
    obtain ⟨hp_eq, hpA_eq⟩ := ihp hip hsp_p
    simp only [elimAlign_not, elimAlignA_not, Expr.mapNT_not]
    exact ⟨hp_eq.not, hpA_eq.not.trans (sem_maineq_align_not (alignStep1Grammar g) _).symm⟩
  | indent r _ ihp =>
    cases he_ind with | indent _ hip =>
    cases he_split with | indent _ hsp_p =>
    obtain ⟨hp_eq, hpA_eq⟩ := ihp hip hsp_p
    simp only [elimAlign_indent, elimAlignA_indent, Expr.mapNT_indent]
    exact ⟨hp_eq.indent,
      hpA_eq.indent.trans (sem_absorb_indent_align (alignStep1Grammar g) r _)⟩
  | pos s _ ihp =>
    cases he_ind with | pos _ hip =>
    cases he_split with | pos _ hsp_p =>
    obtain ⟨hp_eq, hpA_eq⟩ := ihp hip hsp_p
    simp only [elimAlign_pos, elimAlignA_pos, Expr.mapNT_pos]
    have hpos : ∀ {a b : Expr (N ⊕ N) T},
        SemEquiv (alignStep1Grammar g) a b →
        SemEquiv (alignStep1Grammar g) (.pos s a) (.pos s b) := by
      intro a b hab
      rw [semEquiv_iff]
      intro t _ st o
      simp only [parse_pos_iff]
      exact hab.parse_iff_all s st o
    exact ⟨hpos hp_eq,
      (hpos hpA_eq).trans (sem_maineq_align_pos (alignStep1Grammar g) s _).symm⟩
  | align _ ihp =>
    cases he_ind with | align hip =>
    cases he_split with | align hsp_p =>
    obtain ⟨_, hpA_eq⟩ := ihp hip hsp_p
    simp only [elimAlign_align, elimAlignA_align, Expr.mapNT_align]
    exact ⟨hpA_eq, hpA_eq.trans (sem_absorb_align_align (alignStep1Grammar g) _).symm⟩

/-- Forward inclusion `Parse (alignElimGrammar g) → Parse (alignStep1Grammar g)` via Theorem 3.4
(`main.tex:1280-1284`). -/
private theorem alignElimGrammar_to_step1 {N T : Type*} {g : AdamsGrammar N T}
    (hg_rep : g.RepFree) (hg_ind : g.AllIndentRelPlus) (hg_split : g.SplitConcat)
    {e' : Expr (N ⊕ N) T} {t : SetRel ℕ ℕ} {s : State T} {o : Option (State T)}
    (h : Parse (alignElimGrammar g) e' t s o) :
    Parse (alignStep1Grammar g) e' t s o := by
  apply trans_align_gen (alignStep1Grammar g) (alignElimGrammar g) _ h
  intro y
  cases y with
  | inl x =>
    exact (elimAlign_semEquiv_step1 hg_ind ((AdamsGrammar.repFree_iff.mp hg_rep).1 x)
      (AdamsGrammar.allIndentRelPlus_iff.mp hg_ind x)
      ((AdamsGrammar.splitConcat_iff.mp hg_split).1 x)).1.symm
  | inr x =>
    exact (elimAlign_semEquiv_step1 hg_ind ((AdamsGrammar.repFree_iff.mp hg_rep).1 x)
      (AdamsGrammar.allIndentRelPlus_iff.mp hg_ind x)
      ((AdamsGrammar.splitConcat_iff.mp hg_split).1 x)).2.symm

private theorem zeroConsuming_in_alignElim {N T : Type*} {g : AdamsGrammar N T}
    (hg_rep : g.RepFree) (hg_ind : g.AllIndentRelPlus) (hg_split : g.SplitConcat)
    {p : Expr N T} (hp_rep : p.RepFree) (hp_ind : p.AllIndentRelPlus)
    (hp_split : p.SplitConcat g) (hp0 : ZeroConsuming g p) :
    ZeroConsuming (alignElimGrammar g) (elimAlign g p) ∧
    ZeroConsuming (alignElimGrammar g) (elimAlignA g p) := by
  obtain ⟨h1, h2⟩ := elimAlign_semEquiv_step1 hg_ind hp_rep hp_ind hp_split
  constructor
  · rw [zeroConsuming_iff]
    intro t ht s s' hparse
    have hstep1 := (semEquiv_iff.mp h1 t ht s (some s')).mp
      (alignElimGrammar_to_step1 hg_rep hg_ind hg_split hparse)
    exact zeroConsuming_iff.mp hp0 t ht s s' ((alignStep1Grammar_parse_mapNT g).mp hstep1)
  · rw [zeroConsuming_iff]
    intro t ht s s' hparse
    rcases s with ⟨w, I, b⟩
    have hstep1 := (semEquiv_iff.mp h2 t ht ⟨w, I, b⟩ (some s')).mp
      (alignElimGrammar_to_step1 hg_rep hg_ind hg_split hparse)
    rw [parse_align_iff] at hstep1
    obtain ⟨o', hp', hEq⟩ := hstep1
    cases o' with
    | none => simp only [alignOutcome_none] at hEq; cases hEq
    | some s₁ =>
      have hs₁ : s₁ = ⟨w, I, true⟩ :=
        zeroConsuming_iff.mp hp0 t ht ⟨w, I, true⟩ s₁ ((alignStep1Grammar_parse_mapNT g).mp hp')
      subst hs₁
      simp only [alignOutcome_some, Bool.and_true] at hEq
      cases hEq
      rfl

private theorem posConsuming_in_alignElim {N T : Type*} {g : AdamsGrammar N T}
    (hg_rep : g.RepFree) (hg_ind : g.AllIndentRelPlus) (hg_split : g.SplitConcat)
    {p : Expr N T} (hp_rep : p.RepFree) (hp_ind : p.AllIndentRelPlus)
    (hp_split : p.SplitConcat g) (hp1 : PosConsuming g p) :
    PosConsuming (alignElimGrammar g) (elimAlign g p) ∧
    PosConsuming (alignElimGrammar g) (elimAlignA g p) := by
  obtain ⟨h1, h2⟩ := elimAlign_semEquiv_step1 hg_ind hp_rep hp_ind hp_split
  constructor
  · rw [posConsuming_iff]
    intro t ht s s' hparse
    have hstep1 := (semEquiv_iff.mp h1 t ht s (some s')).mp
      (alignElimGrammar_to_step1 hg_rep hg_ind hg_split hparse)
    exact posConsuming_iff.mp hp1 t ht s s' ((alignStep1Grammar_parse_mapNT g).mp hstep1)
  · rw [posConsuming_iff]
    intro t ht s s' hparse
    rcases s with ⟨w, I, b⟩
    have hstep1 := (semEquiv_iff.mp h2 t ht ⟨w, I, b⟩ (some s')).mp
      (alignElimGrammar_to_step1 hg_rep hg_ind hg_split hparse)
    rw [parse_align_iff] at hstep1
    obtain ⟨o', hp', hEq⟩ := hstep1
    cases o' with
    | none => simp only [alignOutcome_none] at hEq; cases hEq
    | some s₁ =>
      have hp_g : Parse g p t ⟨w, I, true⟩ (some s₁) := (alignStep1Grammar_parse_mapNT g).mp hp'
      have hne : s₁ ≠ ⟨w, I, true⟩ := posConsuming_iff.mp hp1 t ht ⟨w, I, true⟩ s₁ hp_g
      have hlen : s₁.input.length < w.length :=
        (parse_progress_and_nonempty hg_ind hp_ind hp_g).1 hne.symm |>.1
      simp only [alignOutcome_some] at hEq
      injection hEq with hs'
      intro heq_s
      rw [heq_s] at hs'
      have := congrArg (fun st : State T ↦ st.input.length) hs'
      dsimp only at this
      omega

/-- First lemma in the proof of Theorem 3.5 (`main.tex:1303-1305`):
if `f(¦e¦), t ⊢_{G'} s → o`, then `¦f(e)¦, t ⊢_{G'} s → o` and `¦f(¦e¦)¦, t ⊢_{G'} s → o`. -/
private theorem trans_align_lemmaA {N T : Type*} {g : AdamsGrammar N T}
    (hg_rep : g.RepFree) (hg_ind : g.AllIndentRelPlus) (hg_split : g.SplitConcat) :
    ∀ n : ℕ, ∀ (e : Expr N T), e.RepFree → e.AllIndentRelPlus → e.SplitConcat g →
      ∀ (t : SetRel ℕ ℕ) (s : State T) (o : Option (State T)),
        ParseSized (alignElimGrammar g) n (elimAlignA g e) t s o →
        Parse (alignElimGrammar g) (.align (elimAlign g e)) t s o ∧
        Parse (alignElimGrammar g) (.align (elimAlignA g e)) t s o := by
  have hg'_ind := alignElimGrammar_allIndentRelPlus hg_ind
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ihn =>
    intro e he_rep he_ind he_split t s o h
    induction he_rep generalizing t s o with
    | eps =>
      have hp := h.toParse
      exact ⟨(sem_maineq_align_eps _).parse_iff_all t s o |>.mpr hp,
        (sem_maineq_align_eps _).parse_iff_all t s o |>.mpr hp⟩
    | term a =>
      have hp := h.toParse
      have h1 : Parse (alignElimGrammar g) (.align (.term a)) t s o :=
        (sem_absorb_align_term _ a).parse_iff_all t s o |>.mpr hp
      have h2 : Parse (alignElimGrammar g) (.align (.pos SetRel.id (.term a))) t s o := by
        have heq := (sem_maineq_align_pos (alignElimGrammar g) SetRel.id (.term a)).trans
          ((SemEquiv.pos isRelPlus_id (sem_absorb_align_term (alignElimGrammar g) a)).trans
            (sem_absorb_pos_pos (alignElimGrammar g) SetRel.id SetRel.id (.term a)))
        exact (heq.parse_iff_all t s o).mpr hp
      exact ⟨h1, h2⟩
    | nonterm x =>
      cases h with
      | @nonterm m _ _ _ _ hm =>
        obtain ⟨h1, h2⟩ := ihn m (Nat.lt_succ_self m) (g.prod x)
          ((AdamsGrammar.repFree_iff.mp hg_rep).1 x)
          (AdamsGrammar.allIndentRelPlus_iff.mp hg_ind x)
          ((AdamsGrammar.splitConcat_iff.mp hg_split).1 x) t s o hm
        constructor
        · rw [parse_align_iff] at h1 ⊢
          obtain ⟨o', hp', rfl⟩ := h1
          exact ⟨o', .nonterm hp', rfl⟩
        · rw [parse_align_iff] at h2 ⊢
          obtain ⟨o', hp', rfl⟩ := h2
          exact ⟨o', .nonterm hp', rfl⟩
    | @seq p q hrp hrq _ _ =>
      cases he_ind with | seq hip hiq =>
      cases he_split with | seq hsp hsp_p hsp_q =>
      by_cases hp0 : ZeroConsuming g p
      · rw [elimAlignA_seq_of_zero g hp0] at h ⊢
        obtain ⟨hp0_u, hp0_a⟩ := zeroConsuming_in_alignElim hg_rep hg_ind hg_split hrp hip hsp_p hp0
        have heq_u := sem_alnhelp_zero (alignElimGrammar g) (q := elimAlign g q) hp0_u
        have heq_a := sem_alnhelp_zero (alignElimGrammar g) (q := elimAlignA g q) hp0_a
        cases h with
        | @seq_succ m₁ m₂ _ _ _ _ s₁ _ hm₁ hm₂ =>
          have h1 := ihn m₁ (Nat.lt_succ_of_le (Nat.le_max_left m₁ m₂)) p hrp hip hsp_p t s
            (some s₁) hm₁
          have h2 := ihn m₂ (Nat.lt_succ_of_le (Nat.le_max_right m₁ m₂)) q hrq hiq hsp_q t s₁
            o hm₂
          exact ⟨(heq_u.parse_iff_all t s o).mpr (.seq_succ h1.1 h2.1),
            (heq_a.parse_iff_all t s o).mpr (.seq_succ h1.2 h2.2)⟩
        | @seq_fail m _ _ _ _ hm =>
          have h1 := ihn m (Nat.lt_succ_self m) p hrp hip hsp_p t s none hm
          exact ⟨(heq_u.parse_iff_all t s none).mpr (.seq_fail h1.1),
            (heq_a.parse_iff_all t s none).mpr (.seq_fail h1.2)⟩
      · rw [elimAlignA_seq_of_not_zero g hp0] at h ⊢
        have hp1 : PosConsuming g p := hsp.resolve_left hp0
        obtain ⟨hp1_u, hp1_a⟩ := posConsuming_in_alignElim hg_rep hg_ind hg_split hrp hip hsp_p hp1
        have hp_ind_u := (elimAlign_and_A_allIndentRelPlus g hip).1
        have hp_ind_a := (elimAlign_and_A_allIndentRelPlus g hip).2
        have heq_u := sem_alnhelp_pos (alignElimGrammar g) hg'_ind (q := elimAlign g q)
          hp_ind_u hp1_u
        have heq_a := sem_alnhelp_pos (alignElimGrammar g) hg'_ind (q := elimAlign g q)
          hp_ind_a hp1_a
        cases h with
        | @seq_succ m₁ m₂ _ _ _ _ s₁ _ hm₁ hm₂ =>
          have h1 := ihn m₁ (Nat.lt_succ_of_le (Nat.le_max_left m₁ m₂)) p hrp hip hsp_p t s
            (some s₁) hm₁
          exact ⟨(heq_u.parse_iff_all t s o).mpr (.seq_succ h1.1 hm₂.toParse),
            (heq_a.parse_iff_all t s o).mpr (.seq_succ h1.2 hm₂.toParse)⟩
        | @seq_fail m _ _ _ _ hm =>
          have h1 := ihn m (Nat.lt_succ_self m) p hrp hip hsp_p t s none hm
          exact ⟨(heq_u.parse_iff_all t s none).mpr (.seq_fail h1.1),
            (heq_a.parse_iff_all t s none).mpr (.seq_fail h1.2)⟩
    | @choice p q hrp hrq _ _ =>
      cases he_ind with | choice hip hiq =>
      cases he_split with | choice hsp_p hsp_q =>
      cases h with
      | @choice_left m _ _ _ _ s₁ hm =>
        have h1 := ihn m (Nat.lt_succ_self m) p hrp hip hsp_p t s (some s₁) hm
        exact ⟨((sem_maineq_align_choice _ _ _).parse_iff_all t s _).mpr (.choice_left h1.1),
          ((sem_maineq_align_choice _ _ _).parse_iff_all t s _).mpr (.choice_left h1.2)⟩
      | @choice_right m₁ m₂ _ _ _ _ _ hm₁ hm₂ =>
        have h1 := ihn m₁ (Nat.lt_succ_of_le (Nat.le_max_left m₁ m₂)) p hrp hip hsp_p t s none hm₁
        have h2 := ihn m₂ (Nat.lt_succ_of_le (Nat.le_max_right m₁ m₂)) q hrq hiq hsp_q t s o hm₂
        exact ⟨((sem_maineq_align_choice _ _ _).parse_iff_all t s o).mpr (.choice_right h1.1 h2.1),
          ((sem_maineq_align_choice _ _ _).parse_iff_all t s o).mpr (.choice_right h1.2 h2.2)⟩
    | @not p hrp _ =>
      cases he_ind with | not hip =>
      cases he_split with | not hsp_p =>
      cases h with
      | @not_succ m _ _ _ hm =>
        have h1 := ihn m (Nat.lt_succ_self m) p hrp hip hsp_p t s none hm
        exact ⟨((sem_maineq_align_not _ _).parse_iff_all t s (some s)).mpr (.not_succ h1.1),
          ((sem_maineq_align_not _ _).parse_iff_all t s (some s)).mpr (.not_succ h1.2)⟩
      | @not_fail m _ _ _ s₁ hm =>
        have h1 := ihn m (Nat.lt_succ_self m) p hrp hip hsp_p t s (some s₁) hm
        exact ⟨((sem_maineq_align_not _ _).parse_iff_all t s none).mpr (.not_fail h1.1),
          ((sem_maineq_align_not _ _).parse_iff_all t s none).mpr (.not_fail h1.2)⟩
    | @indent r p hrp _ =>
      cases he_ind with | indent _ hip =>
      cases he_split with | indent _ hsp_p =>
      cases h with
      | @indent_succ m _ _ _ w w' I I' b b' hm =>
        have h1 := ihn m (Nat.lt_succ_self m) p hrp hip hsp_p t ⟨w, r.inv.image I, b⟩
          (some ⟨w', I', b'⟩) hm
        exact ⟨((sem_absorb_indent_align _ r _).parse_iff_all t _ _).mp (.indent_succ h1.1),
          ((sem_absorb_indent_align _ r _).parse_iff_all t _ _).mp (.indent_succ h1.2)⟩
      | @indent_fail m _ _ _ w I b hm =>
        have h1 := ihn m (Nat.lt_succ_self m) p hrp hip hsp_p t ⟨w, r.inv.image I, b⟩ none hm
        exact ⟨((sem_absorb_indent_align _ r _).parse_iff_all t _ _).mp (.indent_fail h1.1),
          ((sem_absorb_indent_align _ r _).parse_iff_all t _ _).mp (.indent_fail h1.2)⟩
    | @pos r p hrp _ =>
      cases he_ind with | pos _ hip =>
      cases he_split with | pos _ hsp_p =>
      cases h with
      | @pos m _ _ _ _ _ hm =>
        have h1 := ihn m (Nat.lt_succ_self m) p hrp hip hsp_p r s o hm
        exact ⟨((sem_maineq_align_pos _ r _).parse_iff_all t s o).mpr (.pos h1.1),
          ((sem_maineq_align_pos _ r _).parse_iff_all t s o).mpr (.pos h1.2)⟩
    | @align p _ ihp =>
      cases he_ind with | align hip =>
      cases he_split with | align hsp_p =>
      have hp := ihp hip hsp_p t s o h
      exact ⟨hp.2, hp.2⟩

/-- Second lemma in the proof of Theorem 3.5 (`main.tex:1306-1308`), stated in terms of the inner
height-indexed derivation at alignment flag `true`: if either `f(e)` or `f(¦e¦)` parses at
`(w, I, true)` with outcome `o₁`, then `f(¦e¦)` parses at `(w, I, b)` with `alignOutcome b o₁`. -/
private theorem trans_align_lemmaB {N T : Type*} {g : AdamsGrammar N T}
    (hg_rep : g.RepFree) (hg_ind : g.AllIndentRelPlus) (hg_split : g.SplitConcat) :
    ∀ n : ℕ, ∀ (e : Expr N T), e.RepFree → e.AllIndentRelPlus → e.SplitConcat g →
      ∀ (t : SetRel ℕ ℕ) (w : List (T × ℕ)) (I : Set ℕ) (b : Bool) (o₁ : Option (State T)),
        (ParseSized (alignElimGrammar g) n (elimAlign g e) t ⟨w, I, true⟩ o₁ ∨
         ParseSized (alignElimGrammar g) n (elimAlignA g e) t ⟨w, I, true⟩ o₁) →
        Parse (alignElimGrammar g) (elimAlignA g e) t ⟨w, I, b⟩ (alignOutcome b o₁) := by
  have hg'_ind := alignElimGrammar_allIndentRelPlus hg_ind
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ihn =>
    intro e he_rep he_ind he_split t w I b o₁ h
    induction he_rep generalizing t w I b o₁ with
    | eps =>
      rcases h with h | h <;> cases h <;>
        · simp only [elimAlignA_eps, alignOutcome_some, Bool.and_true]
          exact .eps t ⟨w, I, b⟩
    | term a =>
      rcases h with h | h
      · have haln : Parse (alignElimGrammar g) (.align (.term a)) t ⟨w, I, b⟩ (alignOutcome b o₁) :=
          parse_align_iff.mpr ⟨o₁, h.toParse, rfl⟩
        exact (sem_absorb_align_term (alignElimGrammar g) a).parse_iff_all t ⟨w, I, b⟩ _ |>.mp haln
      · have haln : Parse (alignElimGrammar g) (.align (.pos SetRel.id (.term a))) t ⟨w, I, b⟩
            (alignOutcome b o₁) :=
          parse_align_iff.mpr ⟨o₁, h.toParse, rfl⟩
        have heq := (sem_maineq_align_pos (alignElimGrammar g) SetRel.id (.term a)).trans
          ((SemEquiv.pos isRelPlus_id (sem_absorb_align_term (alignElimGrammar g) a)).trans
            (sem_absorb_pos_pos (alignElimGrammar g) SetRel.id SetRel.id (.term a)))
        exact (heq.parse_iff_all t ⟨w, I, b⟩ _).mp haln
    | nonterm x =>
      rcases h with h | h
      · cases h with
        | @nonterm m _ _ _ _ hm =>
          have hres := ihn m (Nat.lt_succ_self m) (g.prod x)
            ((AdamsGrammar.repFree_iff.mp hg_rep).1 x)
            (AdamsGrammar.allIndentRelPlus_iff.mp hg_ind x)
            ((AdamsGrammar.splitConcat_iff.mp hg_split).1 x) t w I b o₁ (Or.inl hm)
          exact .nonterm hres
      · cases h with
        | @nonterm m _ _ _ _ hm =>
          have hres := ihn m (Nat.lt_succ_self m) (g.prod x)
            ((AdamsGrammar.repFree_iff.mp hg_rep).1 x)
            (AdamsGrammar.allIndentRelPlus_iff.mp hg_ind x)
            ((AdamsGrammar.splitConcat_iff.mp hg_split).1 x) t w I b o₁ (Or.inr hm)
          exact .nonterm hres
    | @seq p q hrp hrq _ _ =>
      cases he_ind with | seq hip hiq =>
      cases he_split with | seq hsp hsp_p hsp_q =>
      by_cases hp0 : ZeroConsuming g p
      · rw [elimAlignA_seq_of_zero g hp0] at h ⊢
        obtain ⟨hp0_u, hp0_a⟩ := zeroConsuming_in_alignElim hg_rep hg_ind hg_split hrp hip hsp_p hp0
        rcases h with h | h
        · cases h with
          | @seq_succ m₁ m₂ _ _ _ _ s₁ _ hm₁ hm₂ =>
            have hs₁ : s₁ = ⟨w, I, true⟩ := hp0_u.parse_eq_all t ⟨w, I, true⟩ s₁ hm₁.toParse
            subst hs₁
            have h1 := ihn m₁ (Nat.lt_succ_of_le (Nat.le_max_left m₁ m₂)) p hrp hip hsp_p
              t w I b (some ⟨w, I, true⟩) (Or.inl hm₁)
            simp only [alignOutcome_some, Bool.and_true] at h1
            have h2 := ihn m₂ (Nat.lt_succ_of_le (Nat.le_max_right m₁ m₂)) q hrq hiq hsp_q
              t w I b o₁ (Or.inl hm₂)
            exact .seq_succ h1 h2
          | @seq_fail m _ _ _ _ hm =>
            have h1 := ihn m (Nat.lt_succ_self m) p hrp hip hsp_p t w I b none (Or.inl hm)
            simp only [alignOutcome_none] at h1 ⊢
            exact .seq_fail h1
        · cases h with
          | @seq_succ m₁ m₂ _ _ _ _ s₁ _ hm₁ hm₂ =>
            have hs₁ : s₁ = ⟨w, I, true⟩ := hp0_a.parse_eq_all t ⟨w, I, true⟩ s₁ hm₁.toParse
            subst hs₁
            have h1 := ihn m₁ (Nat.lt_succ_of_le (Nat.le_max_left m₁ m₂)) p hrp hip hsp_p
              t w I b (some ⟨w, I, true⟩) (Or.inr hm₁)
            simp only [alignOutcome_some, Bool.and_true] at h1
            have h2 := ihn m₂ (Nat.lt_succ_of_le (Nat.le_max_right m₁ m₂)) q hrq hiq hsp_q
              t w I b o₁ (Or.inr hm₂)
            exact .seq_succ h1 h2
          | @seq_fail m _ _ _ _ hm =>
            have h1 := ihn m (Nat.lt_succ_self m) p hrp hip hsp_p t w I b none (Or.inr hm)
            simp only [alignOutcome_none] at h1 ⊢
            exact .seq_fail h1
      · rw [elimAlignA_seq_of_not_zero g hp0] at h ⊢
        have hp1 : PosConsuming g p := hsp.resolve_left hp0
        obtain ⟨hp1_u, hp1_a⟩ := posConsuming_in_alignElim hg_rep hg_ind hg_split hrp hip hsp_p hp1
        have hp_ind_u := (elimAlign_and_A_allIndentRelPlus g hip).1
        have hp_ind_a := (elimAlign_and_A_allIndentRelPlus g hip).2
        have hstep : ∀ {m₁ m₂ : ℕ} {p' : Expr (N ⊕ N) T} {s₁ : State T},
            m₁ < n →
            (p' = elimAlign g p ∨ p' = elimAlignA g p) →
            p'.AllIndentRelPlus → PosConsuming (alignElimGrammar g) p' →
            ParseSized (alignElimGrammar g) m₁ p' t ⟨w, I, true⟩ (some s₁) →
            ParseSized (alignElimGrammar g) m₂ (elimAlign g q) t s₁ o₁ →
            Parse (alignElimGrammar g) (.seq (elimAlignA g p) (elimAlign g q)) t ⟨w, I, b⟩
              (alignOutcome b o₁) := by
          intro m₁ m₂ p' s₁ hm₁_lt hp'_eq hp'_ind hp'_pos hm₁ hm₂
          have hne : s₁ ≠ ⟨w, I, true⟩ := hp'_pos.parse_ne_all t ⟨w, I, true⟩ s₁ hm₁.toParse
          have hb₁ : s₁.aligned = false :=
            (parse_progress_and_nonempty hg'_ind hp'_ind hm₁.toParse).1 hne.symm |>.2
          have h1 : Parse (alignElimGrammar g) (elimAlignA g p) t ⟨w, I, b⟩
              (alignOutcome b (some s₁)) := by
            rcases hp'_eq with rfl | rfl
            · exact ihn m₁ hm₁_lt p hrp hip hsp_p t w I b (some s₁) (Or.inl hm₁)
            · exact ihn m₁ hm₁_lt p hrp hip hsp_p t w I b (some s₁) (Or.inr hm₁)
          have hs₁_eq : alignOutcome b (some s₁) = some s₁ := by
            rcases s₁ with ⟨w₁, I₁, b₁⟩
            dsimp only at hb₁
            subst hb₁
            simp only [alignOutcome_some, Bool.and_false]
          rw [hs₁_eq] at h1
          have ho₁_eq : alignOutcome b o₁ = o₁ := by
            cases o₁ with
            | none => exact alignOutcome_none b
            | some s₂ =>
              have hb₂ : s₂.aligned = false := by
                have hle := (parse_le hm₂.toParse).2.2
                rw [hb₁] at hle
                cases hb : s₂.aligned
                · rfl
                · rw [hb] at hle; exact (hle rfl).symm
              rcases s₂ with ⟨w₂, I₂, b₂⟩
              dsimp only at hb₂
              subst hb₂
              simp only [alignOutcome_some, Bool.and_false]
          rw [ho₁_eq]
          exact .seq_succ h1 hm₂.toParse
        rcases h with h | h
        · cases h with
          | @seq_succ m₁ m₂ _ _ _ _ s₁ _ hm₁ hm₂ =>
            exact hstep (Nat.lt_succ_of_le (Nat.le_max_left m₁ m₂)) (Or.inl rfl) hp_ind_u hp1_u
              hm₁ hm₂
          | @seq_fail m _ _ _ _ hm =>
            have h1 := ihn m (Nat.lt_succ_self m) p hrp hip hsp_p t w I b none (Or.inl hm)
            simp only [alignOutcome_none] at h1 ⊢
            exact .seq_fail h1
        · cases h with
          | @seq_succ m₁ m₂ _ _ _ _ s₁ _ hm₁ hm₂ =>
            exact hstep (Nat.lt_succ_of_le (Nat.le_max_left m₁ m₂)) (Or.inr rfl) hp_ind_a hp1_a
              hm₁ hm₂
          | @seq_fail m _ _ _ _ hm =>
            have h1 := ihn m (Nat.lt_succ_self m) p hrp hip hsp_p t w I b none (Or.inr hm)
            simp only [alignOutcome_none] at h1 ⊢
            exact .seq_fail h1
    | @choice p q hrp hrq _ _ =>
      cases he_ind with | choice hip hiq =>
      cases he_split with | choice hsp_p hsp_q =>
      rcases h with h | h
      · cases h with
        | @choice_left m _ _ _ _ s₁ hm =>
          have h1 := ihn m (Nat.lt_succ_self m) p hrp hip hsp_p t w I b (some s₁) (Or.inl hm)
          simp only [alignOutcome_some] at h1 ⊢
          exact .choice_left h1
        | @choice_right m₁ m₂ _ _ _ _ _ hm₁ hm₂ =>
          have h1 := ihn m₁ (Nat.lt_succ_of_le (Nat.le_max_left m₁ m₂)) p hrp hip hsp_p
            t w I b none (Or.inl hm₁)
          simp only [alignOutcome_none] at h1
          have h2 := ihn m₂ (Nat.lt_succ_of_le (Nat.le_max_right m₁ m₂)) q hrq hiq hsp_q
            t w I b o₁ (Or.inl hm₂)
          exact .choice_right h1 h2
      · cases h with
        | @choice_left m _ _ _ _ s₁ hm =>
          have h1 := ihn m (Nat.lt_succ_self m) p hrp hip hsp_p t w I b (some s₁) (Or.inr hm)
          simp only [alignOutcome_some] at h1 ⊢
          exact .choice_left h1
        | @choice_right m₁ m₂ _ _ _ _ _ hm₁ hm₂ =>
          have h1 := ihn m₁ (Nat.lt_succ_of_le (Nat.le_max_left m₁ m₂)) p hrp hip hsp_p
            t w I b none (Or.inr hm₁)
          simp only [alignOutcome_none] at h1
          have h2 := ihn m₂ (Nat.lt_succ_of_le (Nat.le_max_right m₁ m₂)) q hrq hiq hsp_q
            t w I b o₁ (Or.inr hm₂)
          exact .choice_right h1 h2
    | @not p hrp _ =>
      cases he_ind with | not hip =>
      cases he_split with | not hsp_p =>
      rcases h with h | h
      · cases h with
        | @not_succ m _ _ _ hm =>
          have h1 := ihn m (Nat.lt_succ_self m) p hrp hip hsp_p t w I b none (Or.inl hm)
          simp only [alignOutcome_none] at h1
          simp only [alignOutcome_some, Bool.and_true]
          exact .not_succ h1
        | @not_fail m _ _ _ s₁ hm =>
          have h1 := ihn m (Nat.lt_succ_self m) p hrp hip hsp_p t w I b (some s₁) (Or.inl hm)
          simp only [alignOutcome_some] at h1
          simp only [alignOutcome_none]
          exact .not_fail h1
      · cases h with
        | @not_succ m _ _ _ hm =>
          have h1 := ihn m (Nat.lt_succ_self m) p hrp hip hsp_p t w I b none (Or.inr hm)
          simp only [alignOutcome_none] at h1
          simp only [alignOutcome_some, Bool.and_true]
          exact .not_succ h1
        | @not_fail m _ _ _ s₁ hm =>
          have h1 := ihn m (Nat.lt_succ_self m) p hrp hip hsp_p t w I b (some s₁) (Or.inr hm)
          simp only [alignOutcome_some] at h1
          simp only [alignOutcome_none]
          exact .not_fail h1
    | @indent r p hrp _ =>
      cases he_ind with | indent _ hip =>
      cases he_split with | indent _ hsp_p =>
      rcases h with h | h
      · cases h with
        | @indent_succ m _ _ _ _ w' _ I' _ b' hm =>
          have h1 := ihn m (Nat.lt_succ_self m) p hrp hip hsp_p t w (r.inv.image I) b
            (some ⟨w', I', b'⟩) (Or.inl hm)
          simp only [alignOutcome_some] at h1 ⊢
          exact .indent_succ h1
        | @indent_fail m _ _ _ _ _ _ hm =>
          have h1 := ihn m (Nat.lt_succ_self m) p hrp hip hsp_p t w (r.inv.image I) b
            none (Or.inl hm)
          simp only [alignOutcome_none] at h1 ⊢
          exact .indent_fail h1
      · cases h with
        | @indent_succ m _ _ _ _ w' _ I' _ b' hm =>
          have h1 := ihn m (Nat.lt_succ_self m) p hrp hip hsp_p t w (r.inv.image I) b
            (some ⟨w', I', b'⟩) (Or.inr hm)
          simp only [alignOutcome_some] at h1 ⊢
          exact .indent_succ h1
        | @indent_fail m _ _ _ _ _ _ hm =>
          have h1 := ihn m (Nat.lt_succ_self m) p hrp hip hsp_p t w (r.inv.image I) b
            none (Or.inr hm)
          simp only [alignOutcome_none] at h1 ⊢
          exact .indent_fail h1
    | @pos r p hrp _ =>
      cases he_ind with | pos _ hip =>
      cases he_split with | pos _ hsp_p =>
      rcases h with h | h
      · cases h with
        | @pos m _ _ _ _ _ hm =>
          exact .pos (ihn m (Nat.lt_succ_self m) p hrp hip hsp_p r w I b o₁ (Or.inl hm))
      · cases h with
        | @pos m _ _ _ _ _ hm =>
          exact .pos (ihn m (Nat.lt_succ_self m) p hrp hip hsp_p r w I b o₁ (Or.inr hm))
    | @align p _ ihp =>
      cases he_ind with | align hip =>
      cases he_split with | align hsp_p =>
      simp only [elimAlign_align, elimAlignA_align] at h ⊢
      rcases h with h | h
      · exact ihp hip hsp_p t w I b o₁ (Or.inr h)
      · exact ihp hip hsp_p t w I b o₁ (Or.inr h)

/-- **Theorem 3.5 (`trans:align:thm`, `main.tex:1294-1313`)**: For a repetition-free, split-concat
grammar `g` whose indentation relations lie in `ℜ⁺(ℕ)` (as produced by splitting in Section 3.2),
and every repetition-free, split-concat expression `e` whose indentation relations lie in `ℜ⁺(ℕ)`,
`f(¦e¦) ~_{G'} ¦f(e)¦` in the alignment-eliminated grammar `G' = alignElimGrammar g`. -/
theorem trans_align_thm {N T : Type*} {g : AdamsGrammar N T}
    (hg_rep : g.RepFree) (hg_ind : g.AllIndentRelPlus) (hg_split : g.SplitConcat)
    {e : Expr N T} (he_rep : e.RepFree) (he_ind : e.AllIndentRelPlus)
    (he_split : e.SplitConcat g) :
    SemEquiv (alignElimGrammar g) (elimAlignA g e) (.align (elimAlign g e)) := by
  rw [semEquiv_iff]
  intro t _ st o
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_parseSized
    exact (trans_align_lemmaA hg_rep hg_ind hg_split n e he_rep he_ind he_split t st o hn).1
  · intro h
    rcases st with ⟨w, I, b⟩
    rw [parse_align_iff] at h
    obtain ⟨o₁, hp₁, rfl⟩ := h
    obtain ⟨n, hn⟩ := hp₁.exists_parseSized
    exact trans_align_lemmaB hg_rep hg_ind hg_split n e he_rep he_ind he_split t w I b o₁
      (Or.inl hn)

/-- In `G' = alignElimGrammar g`, every embedded expression `e.mapNT Sum.inl` is semantically
equivalent to `elimAlign g e` (`main.tex:1287-1292`). -/
private theorem elimAlign_semEquiv_final {N T : Type*} {g : AdamsGrammar N T}
    (hg_rep : g.RepFree) (hg_ind : g.AllIndentRelPlus) (hg_split : g.SplitConcat)
    {e : Expr N T} (he_rep : e.RepFree) (he_ind : e.AllIndentRelPlus)
    (he_split : e.SplitConcat g) :
    SemEquiv (alignElimGrammar g) (elimAlign g e) (e.mapNT Sum.inl) := by
  induction he_rep with
  | eps =>
    simp only [elimAlign_eps, Expr.mapNT_eps]
    exact SemEquiv.refl _
  | term _ =>
    simp only [elimAlign_term, Expr.mapNT_term]
    exact SemEquiv.refl _
  | nonterm _ =>
    simp only [elimAlign_nonterm, Expr.mapNT_nonterm]
    exact SemEquiv.refl _
  | seq _ _ ihp ihq =>
    cases he_ind with | seq hip hiq =>
    cases he_split with | seq _ hsp_p hsp_q =>
    simp only [elimAlign_seq, Expr.mapNT_seq]
    exact (ihp hip hsp_p).seq (ihq hiq hsp_q)
  | choice _ _ ihp ihq =>
    cases he_ind with | choice hip hiq =>
    cases he_split with | choice hsp_p hsp_q =>
    simp only [elimAlign_choice, Expr.mapNT_choice]
    exact (ihp hip hsp_p).choice (ihq hiq hsp_q)
  | not _ ihp =>
    cases he_ind with | not hip =>
    cases he_split with | not hsp_p =>
    simp only [elimAlign_not, Expr.mapNT_not]
    exact (ihp hip hsp_p).not
  | indent _ _ ihp =>
    cases he_ind with | indent _ hip =>
    cases he_split with | indent _ hsp_p =>
    simp only [elimAlign_indent, Expr.mapNT_indent]
    exact (ihp hip hsp_p).indent
  | pos s _ ihp =>
    cases he_ind with | pos _ hip =>
    cases he_split with | pos _ hsp_p =>
    rw [semEquiv_iff]
    intro t _ st o
    simp only [elimAlign_pos, Expr.mapNT_pos, parse_pos_iff]
    exact (ihp hip hsp_p).parse_iff_all s st o
  | @align p hrp ihp =>
    cases he_ind with | align hip =>
    cases he_split with | align hsp_p =>
    simp only [elimAlign_align, Expr.mapNT_align]
    exact (trans_align_thm hg_rep hg_ind hg_split hrp hip hsp_p).trans (ihp hip hsp_p).align

/-- Full equivalence of `g` and its alignment-free grammar `alignElimGrammar g`
(`main.tex:1284-1292`): for every qualifying expression `e` (and in particular `g.start`),
`e` in `g` has identical parsing outcomes to `elimAlign g e` in `alignElimGrammar g`. -/
theorem alignElimGrammar_parse_iff {N T : Type*} {g : AdamsGrammar N T}
    (hg_rep : g.RepFree) (hg_ind : g.AllIndentRelPlus) (hg_split : g.SplitConcat)
    {e : Expr N T} (he_rep : e.RepFree) (he_ind : e.AllIndentRelPlus)
    (he_split : e.SplitConcat g)
    {t : SetRel ℕ ℕ} {s : State T} {o : Option (State T)} :
    Parse g e t s o ↔ Parse (alignElimGrammar g) (elimAlign g e) t s o := by
  have hrev_prod : ∀ y : N ⊕ N,
      SemEquiv (alignElimGrammar g) ((alignElimGrammar g).prod y)
        ((alignStep1Grammar g).prod y) := by
    intro y
    cases y with
    | inl x =>
      exact elimAlign_semEquiv_final hg_rep hg_ind hg_split
        ((AdamsGrammar.repFree_iff.mp hg_rep).1 x)
        (AdamsGrammar.allIndentRelPlus_iff.mp hg_ind x)
        ((AdamsGrammar.splitConcat_iff.mp hg_split).1 x)
    | inr x =>
      exact (trans_align_thm hg_rep hg_ind hg_split
        ((AdamsGrammar.repFree_iff.mp hg_rep).1 x)
        (AdamsGrammar.allIndentRelPlus_iff.mp hg_ind x)
        ((AdamsGrammar.splitConcat_iff.mp hg_split).1 x)).trans
        (elimAlign_semEquiv_final hg_rep hg_ind hg_split
          ((AdamsGrammar.repFree_iff.mp hg_rep).1 x)
          (AdamsGrammar.allIndentRelPlus_iff.mp hg_ind x)
          ((AdamsGrammar.splitConcat_iff.mp hg_split).1 x)).align
  constructor
  · intro hp
    have hstep1 : Parse (alignStep1Grammar g) (e.mapNT Sum.inl) t s o :=
      (alignStep1Grammar_parse_mapNT g).mpr hp
    have hfinal : Parse (alignElimGrammar g) (e.mapNT Sum.inl) t s o :=
      trans_align_gen (alignElimGrammar g) (alignStep1Grammar g) hrev_prod hstep1
    exact ((elimAlign_semEquiv_final hg_rep hg_ind hg_split he_rep he_ind he_split).parse_iff_all
      t s o).mpr hfinal
  · intro hp
    have hstep1 : Parse (alignStep1Grammar g) (elimAlign g e) t s o :=
      alignElimGrammar_to_step1 hg_rep hg_ind hg_split hp
    have hmap : Parse (alignStep1Grammar g) (e.mapNT Sum.inl) t s o :=
      ((elimAlign_semEquiv_step1 hg_ind he_rep he_ind he_split).1.parse_iff_all t s o).mp hstep1
    exact (alignStep1Grammar_parse_mapNT g).mp hmap

/-- Start-expression equivalence of `g` and `alignElimGrammar g`. -/
theorem alignElimGrammar_start_iff {N T : Type*} {g : AdamsGrammar N T}
    (hg_rep : g.RepFree) (hg_ind : g.AllIndentRelPlus) (hg_start_ind : g.start.AllIndentRelPlus)
    (hg_split : g.SplitConcat) {t : SetRel ℕ ℕ} {s : State T} {o : Option (State T)} :
    Parse g g.start t s o ↔ Parse (alignElimGrammar g) (alignElimGrammar g).start t s o :=
  alignElimGrammar_parse_iff hg_rep hg_ind hg_split
    (AdamsGrammar.repFree_iff.mp hg_rep).2 hg_start_ind
    (AdamsGrammar.splitConcat_iff.mp hg_split).2

end Papers.arxiv_1706_06497

end
