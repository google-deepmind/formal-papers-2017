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

public import Papers.arxiv_1706_06497.AlignmentElim

/-!
# Position Operator Elimination

Formalizes Section 3.4 of Härmel Nestra, *Alignment Elimination from Adams' Grammars*
(`arXiv:1706.06497`, `main.tex:1315-1375`):

* Steps 1–3 position distribution: `posStep1Grammar`, `elimPosP` (`f(e_s)`), `elimPos` (`f(e)`),
  and `posStep3Grammar` (`G'`).
* Theorem 3.6 (`elim:loc:thm`, `main.tex:1345-1369`): `f(e_s) ~_{G'} (f(e))_s`, yielding full
  semantic equivalence of `g` and `posStep3Grammar g` (`posStep3Grammar_start_iff`).
* Step 4 (`main.tex:1331-1332, 1371-1375`): `posTermToIndent`, `posElimStep4Grammar`, and
  `posElimGrammar`, proving alignment-freeness (`posElimGrammar_alignFree`), position-freeness
  (`posElimGrammar_posFree`), and equivalence at token mode `△` and alignment flag `ff`
  (`posElimGrammar_start_iff`).
-/

public section

namespace Papers.arxiv_1706_06497

/-! ### Steps 1–3 of position operator elimination (`main.tex:1317-1340`) -/

/-- Step 1 grammar of position elimination (`main.tex:1322-1325`): extends `N` with pairs
`Sum.inr (x, r)` having production `(d(x))_r`. -/
def posStep1Grammar {N T : Type*} (g : AdamsGrammar N T) :
    AdamsGrammar (N ⊕ (N × SetRel ℕ ℕ)) T where
  prod
    | Sum.inl x => (g.prod x).mapNT Sum.inl
    | Sum.inr (x, r) => .pos r ((g.prod x).mapNT Sum.inl)
  start := g.start.mapNT Sum.inl

/-- Embedding `g` into `posStep1Grammar g` via `Sum.inl` preserves parsing outcomes identically. -/
theorem posStep1Grammar_parse_mapNT {N T : Type*} (g : AdamsGrammar N T)
    {e : Expr N T} {t : SetRel ℕ ℕ} {s : State T} {o : Option (State T)} :
    Parse (posStep1Grammar g) (e.mapNT Sum.inl) t s o ↔ Parse g e t s o :=
  parse_mapNT_iff Sum.inl g (posStep1Grammar g) (fun _ ↦ rfl)

/-- Position-distributing translation `f(e_s)` (`main.tex:1326-1330, 1335-1338`): pushes an outer
position operator `_s` down to terminals (`a_s`) and non-terminals (`Sum.inr (x, s)`), cancelling
outer position operators across inner `.pos r p`. -/
def elimPosP {N T : Type*} (s : SetRel ℕ ℕ) :
    Expr N T → Expr (N ⊕ (N × SetRel ℕ ℕ)) T
  | .eps => .eps
  | .term a => .pos s (.term a)
  | .nonterm x => .nonterm (Sum.inr (x, s))
  | .seq p q => .seq (elimPosP s p) (elimPosP s q)
  | .choice p q => .choice (elimPosP s p) (elimPosP s q)
  | .not p => .not (elimPosP s p)
  | .star p => .star (elimPosP s p)
  | .indent r p => .indent r (elimPosP s p)
  | .pos r p => elimPosP r p
  | .align p => .align (elimPosP s p)

/-- Position-distributing translation `f(e)` (`main.tex:1326-1330, 1335-1338`) on an expression
without an outer position operator. -/
def elimPos {N T : Type*} : Expr N T → Expr (N ⊕ (N × SetRel ℕ ℕ)) T
  | .eps => .eps
  | .term a => .term a
  | .nonterm x => .nonterm (Sum.inl x)
  | .seq p q => .seq (elimPos p) (elimPos q)
  | .choice p q => .choice (elimPos p) (elimPos q)
  | .not p => .not (elimPos p)
  | .star p => .star (elimPos p)
  | .indent r p => .indent r (elimPos p)
  | .pos s p => elimPosP s p
  | .align p => .align (elimPos p)

@[simp] theorem elimPosP_eps {N T : Type*} (s : SetRel ℕ ℕ) :
    (elimPosP s (.eps : Expr N T)) = .eps := by rfl

@[simp] theorem elimPosP_term {N T : Type*} (s : SetRel ℕ ℕ) (a : T) :
    (elimPosP s (.term a : Expr N T)) = .pos s (.term a) := by rfl

@[simp] theorem elimPosP_nonterm {N T : Type*} (s : SetRel ℕ ℕ) (x : N) :
    (elimPosP s (.nonterm x : Expr N T)) = .nonterm (Sum.inr (x, s)) := by rfl

@[simp] theorem elimPosP_seq {N T : Type*} (s : SetRel ℕ ℕ) (p q : Expr N T) :
    elimPosP s (.seq p q) = .seq (elimPosP s p) (elimPosP s q) := by rfl

@[simp] theorem elimPosP_choice {N T : Type*} (s : SetRel ℕ ℕ) (p q : Expr N T) :
    elimPosP s (.choice p q) = .choice (elimPosP s p) (elimPosP s q) := by rfl

@[simp] theorem elimPosP_not {N T : Type*} (s : SetRel ℕ ℕ) (p : Expr N T) :
    elimPosP s (.not p) = .not (elimPosP s p) := by rfl

@[simp] theorem elimPosP_star {N T : Type*} (s : SetRel ℕ ℕ) (p : Expr N T) :
    elimPosP s (.star p) = .star (elimPosP s p) := by rfl

@[simp] theorem elimPosP_indent {N T : Type*} (s r : SetRel ℕ ℕ) (p : Expr N T) :
    elimPosP s (.indent r p) = .indent r (elimPosP s p) := by rfl

@[simp] theorem elimPosP_pos {N T : Type*} (s r : SetRel ℕ ℕ) (p : Expr N T) :
    elimPosP s (.pos r p) = elimPosP r p := by rfl

@[simp] theorem elimPosP_align {N T : Type*} (s : SetRel ℕ ℕ) (p : Expr N T) :
    elimPosP s (.align p) = .align (elimPosP s p) := by rfl

@[simp] theorem elimPos_eps {N T : Type*} :
    (elimPos (.eps : Expr N T)) = .eps := by rfl

@[simp] theorem elimPos_term {N T : Type*} (a : T) :
    (elimPos (.term a : Expr N T)) = .term a := by rfl

@[simp] theorem elimPos_nonterm {N T : Type*} (x : N) :
    (elimPos (.nonterm x : Expr N T)) = .nonterm (Sum.inl x) := by rfl

@[simp] theorem elimPos_seq {N T : Type*} (p q : Expr N T) :
    elimPos (.seq p q) = .seq (elimPos p) (elimPos q) := by rfl

@[simp] theorem elimPos_choice {N T : Type*} (p q : Expr N T) :
    elimPos (.choice p q) = .choice (elimPos p) (elimPos q) := by rfl

@[simp] theorem elimPos_not {N T : Type*} (p : Expr N T) :
    elimPos (.not p) = .not (elimPos p) := by rfl

@[simp] theorem elimPos_star {N T : Type*} (p : Expr N T) :
    elimPos (.star p) = .star (elimPos p) := by rfl

@[simp] theorem elimPos_indent {N T : Type*} (r : SetRel ℕ ℕ) (p : Expr N T) :
    elimPos (.indent r p) = .indent r (elimPos p) := by rfl

@[simp] theorem elimPos_pos {N T : Type*} (s : SetRel ℕ ℕ) (p : Expr N T) :
    elimPos (.pos s p) = elimPosP s p := by rfl

@[simp] theorem elimPos_align {N T : Type*} (p : Expr N T) :
    elimPos (.align p) = .align (elimPos p) := by rfl

/-- Grammar `G'` obtained after Step 3 of position elimination (`main.tex:1339-1340`): all
position operators have been pushed down to terminals. -/
def posStep3Grammar {N T : Type*} (g : AdamsGrammar N T) :
    AdamsGrammar (N ⊕ (N × SetRel ℕ ℕ)) T where
  prod
    | Sum.inl x => elimPos (g.prod x)
    | Sum.inr (x, s) => elimPosP s (g.prod x)
  start := elimPos g.start

@[simp] theorem posStep3Grammar_prod_inl {N T : Type*} (g : AdamsGrammar N T) (x : N) :
    (posStep3Grammar g).prod (Sum.inl x) = elimPos (g.prod x) := by rfl

@[simp] theorem posStep3Grammar_prod_inr {N T : Type*} (g : AdamsGrammar N T)
    (x : N) (s : SetRel ℕ ℕ) :
    (posStep3Grammar g).prod (Sum.inr (x, s)) = elimPosP s (g.prod x) := by rfl

@[simp] theorem posStep3Grammar_start {N T : Type*} (g : AdamsGrammar N T) :
    (posStep3Grammar g).start = elimPos g.start := by rfl

/-! ### Syntactic properties of `elimPos` and `posStep3Grammar` -/

/-- `elimPosP s e` only applies position operators directly to terminals. -/
theorem elimPosP_posOnlyOnTerm {N T : Type*} (s : SetRel ℕ ℕ) (e : Expr N T) :
    (elimPosP s e).PosOnlyOnTerm := by
  induction e generalizing s with
  | eps => exact .eps
  | term a => exact .pos_term s a
  | nonterm x => exact .nonterm (Sum.inr (x, s))
  | seq _ _ ihp ihq => exact .seq (ihp s) (ihq s)
  | choice _ _ ihp ihq => exact .choice (ihp s) (ihq s)
  | not _ ihp => exact .not (ihp s)
  | star _ ihp => exact .star (ihp s)
  | indent r _ ihp => exact .indent r (ihp s)
  | pos r _ ihp => exact ihp r
  | align _ ihp => exact .align (ihp s)

/-- `elimPos e` only applies position operators directly to terminals. -/
theorem elimPos_posOnlyOnTerm {N T : Type*} (e : Expr N T) : (elimPos e).PosOnlyOnTerm := by
  induction e with
  | eps => exact .eps
  | term a => exact .term a
  | nonterm x => exact .nonterm (Sum.inl x)
  | seq _ _ ihp ihq => exact .seq ihp ihq
  | choice _ _ ihp ihq => exact .choice ihp ihq
  | not _ ihp => exact .not ihp
  | star _ ihp => exact .star ihp
  | indent r _ ihp => exact .indent r ihp
  | pos s p _ => exact elimPosP_posOnlyOnTerm s p
  | align _ ihp => exact .align ihp

/-- Every production and start expression of `posStep3Grammar g` satisfies `PosOnlyOnTerm`. -/
theorem posStep3Grammar_posOnlyOnTerm {N T : Type*} (g : AdamsGrammar N T) :
    (posStep3Grammar g).PosOnlyOnTerm := by
  rw [AdamsGrammar.posOnlyOnTerm_iff]
  refine ⟨fun y ↦ ?_, elimPos_posOnlyOnTerm g.start⟩
  cases y with
  | inl x => exact elimPos_posOnlyOnTerm (g.prod x)
  | inr p => exact elimPosP_posOnlyOnTerm p.2 (g.prod p.1)

/-- `elimPosP` preserves alignment-freeness. -/
theorem elimPosP_alignFree {N T : Type*} {e : Expr N T} (h : e.AlignFree) (s : SetRel ℕ ℕ) :
    (elimPosP s e).AlignFree := by
  induction h generalizing s with
  | eps => exact .eps
  | term a => exact .pos s (.term a)
  | nonterm x => exact .nonterm (Sum.inr (x, s))
  | seq _ _ ihp ihq => exact .seq (ihp s) (ihq s)
  | choice _ _ ihp ihq => exact .choice (ihp s) (ihq s)
  | not _ ihp => exact .not (ihp s)
  | star _ ihp => exact .star (ihp s)
  | indent r _ ihp => exact .indent r (ihp s)
  | pos r _ ihp => exact ihp r

/-- `elimPos` preserves alignment-freeness. -/
theorem elimPos_alignFree {N T : Type*} {e : Expr N T} (h : e.AlignFree) :
    (elimPos e).AlignFree := by
  induction h with
  | eps => exact .eps
  | term a => exact .term a
  | nonterm x => exact .nonterm (Sum.inl x)
  | seq _ _ ihp ihq => exact .seq ihp ihq
  | choice _ _ ihp ihq => exact .choice ihp ihq
  | not _ ihp => exact .not ihp
  | star _ ihp => exact .star ihp
  | indent r _ ihp => exact .indent r ihp
  | pos s hp _ => exact elimPosP_alignFree hp s

/-- `posStep3Grammar` preserves alignment-freeness. -/
theorem posStep3Grammar_alignFree {N T : Type*} {g : AdamsGrammar N T} (hg : g.AlignFree) :
    (posStep3Grammar g).AlignFree := by
  rw [AdamsGrammar.alignFree_iff] at hg ⊢
  refine ⟨fun y ↦ ?_, elimPos_alignFree hg.2⟩
  cases y with
  | inl x => exact elimPos_alignFree (hg.1 x)
  | inr p => exact elimPosP_alignFree (hg.1 p.1) p.2

/-! ### Step 1 equivalence and Theorem 3.6 (`elim:loc:thm`, `main.tex:1345-1369`) -/

private theorem semEquiv_pos_all {N T : Type*} {g : AdamsGrammar N T} {s : SetRel ℕ ℕ}
    {p q : Expr N T} (h : SemEquiv g p q) :
    SemEquiv g (.pos s p) (.pos s q) := by
  rw [semEquiv_iff]
  intro t _ st o
  simp only [parse_pos_iff]
  exact h.parse_iff_all s st o

private theorem elimPosP_semEquiv_step1 {N T : Type*} (g : AdamsGrammar N T)
    (s : SetRel ℕ ℕ) (e : Expr N T) :
    SemEquiv (posStep1Grammar g) (elimPosP s e) (.pos s (e.mapNT Sum.inl)) := by
  induction e generalizing s with
  | eps =>
    simp only [elimPosP_eps, Expr.mapNT_eps]
    exact (sem_maineq_pos_eps (posStep1Grammar g) s).symm
  | term a =>
    simp only [elimPosP_term, Expr.mapNT_term]
    exact SemEquiv.refl _
  | nonterm x =>
    simp only [elimPosP_nonterm, Expr.mapNT_nonterm]
    rw [semEquiv_iff]
    intro t _ st o
    rw [parse_nonterm_iff, parse_pos_iff]
    change Parse (posStep1Grammar g) (.pos s ((g.prod x).mapNT Sum.inl)) t st o ↔ _
    rw [parse_pos_iff, parse_nonterm_iff]
    rfl
  | seq p q ihp ihq =>
    simp only [elimPosP_seq, Expr.mapNT_seq]
    exact ((ihp s).seq (ihq s)).trans (sem_maineq_pos_seq (posStep1Grammar g) s _ _).symm
  | choice p q ihp ihq =>
    simp only [elimPosP_choice, Expr.mapNT_choice]
    exact ((ihp s).choice (ihq s)).trans (sem_maineq_pos_choice (posStep1Grammar g) s _ _).symm
  | not p ihp =>
    simp only [elimPosP_not, Expr.mapNT_not]
    exact (ihp s).not.trans (sem_maineq_pos_not (posStep1Grammar g) s _).symm
  | star p ihp =>
    simp only [elimPosP_star, Expr.mapNT_star]
    exact (ihp s).star.trans (sem_maineq_pos_star (posStep1Grammar g) s _).symm
  | indent r p ihp =>
    simp only [elimPosP_indent, Expr.mapNT_indent]
    exact (ihp s).indent.trans (sem_maineq_pos_indent (posStep1Grammar g) s r _).symm
  | pos r p ihp =>
    simp only [elimPosP_pos, Expr.mapNT_pos]
    exact (ihp r).trans (sem_absorb_pos_pos (posStep1Grammar g) r s _).symm
  | align p ihp =>
    simp only [elimPosP_align, Expr.mapNT_align]
    exact (ihp s).align.trans (sem_maineq_pos_align (posStep1Grammar g) s _).symm

private theorem elimPos_semEquiv_step1 {N T : Type*} (g : AdamsGrammar N T) (e : Expr N T) :
    SemEquiv (posStep1Grammar g) (elimPos e) (e.mapNT Sum.inl) := by
  induction e with
  | eps =>
    simp only [elimPos_eps, Expr.mapNT_eps]
    exact SemEquiv.refl _
  | term a =>
    simp only [elimPos_term, Expr.mapNT_term]
    exact SemEquiv.refl _
  | nonterm x =>
    simp only [elimPos_nonterm, Expr.mapNT_nonterm]
    exact SemEquiv.refl _
  | seq _ _ ihp ihq =>
    simp only [elimPos_seq, Expr.mapNT_seq]
    exact ihp.seq ihq
  | choice _ _ ihp ihq =>
    simp only [elimPos_choice, Expr.mapNT_choice]
    exact ihp.choice ihq
  | not _ ihp =>
    simp only [elimPos_not, Expr.mapNT_not]
    exact ihp.not
  | star _ ihp =>
    simp only [elimPos_star, Expr.mapNT_star]
    exact ihp.star
  | indent _ _ ihp =>
    simp only [elimPos_indent, Expr.mapNT_indent]
    exact ihp.indent
  | pos s p _ =>
    simp only [elimPos_pos, Expr.mapNT_pos]
    exact elimPosP_semEquiv_step1 g s p
  | align _ ihp =>
    simp only [elimPos_align, Expr.mapNT_align]
    exact ihp.align

/-- First lemma in the proof of Theorem 3.6 (`main.tex:1356-1359`):
if `f(e_s), t ⊢_{G'} st → o`, then `f(e), s ⊢_{G'} st → o` and `f(e_s), u ⊢_{G'} st → o` for
every `u`. -/
private theorem elim_loc_lemmaA {N T : Type*} (g : AdamsGrammar N T) :
    ∀ n : ℕ, ∀ (e : Expr N T) (s t : SetRel ℕ ℕ) (st : State T) (o : Option (State T)),
      ParseSized (posStep3Grammar g) n (elimPosP s e) t st o →
      Parse (posStep3Grammar g) (elimPos e) s st o ∧
      ∀ u : SetRel ℕ ℕ, Parse (posStep3Grammar g) (elimPosP s e) u st o := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ihn =>
    intro e s t st o h
    induction e generalizing s t st o with
    | eps =>
      cases h
      exact ⟨.eps s st, fun u ↦ .eps u st⟩
    | term a =>
      have hp : Parse (posStep3Grammar g) (.term a) s st o := parse_pos_iff.mp h.toParse
      exact ⟨hp, fun u ↦ .pos hp⟩
    | nonterm x =>
      cases h with
      | @nonterm m _ _ _ _ hm =>
        obtain ⟨h1, h2⟩ := ihn m (Nat.lt_succ_self m) (g.prod x) s t st o hm
        exact ⟨.nonterm h1, fun u ↦ .nonterm (h2 u)⟩
    | seq p q _ _ =>
      cases h with
      | @seq_succ m₁ m₂ _ _ _ _ s₁ _ hm₁ hm₂ =>
        obtain ⟨hp1, hp2⟩ :=
          ihn m₁ (Nat.lt_succ_of_le (Nat.le_max_left m₁ m₂)) p s t st (some s₁) hm₁
        obtain ⟨hq1, hq2⟩ :=
          ihn m₂ (Nat.lt_succ_of_le (Nat.le_max_right m₁ m₂)) q s t s₁ o hm₂
        exact ⟨.seq_succ hp1 hq1, fun u ↦ .seq_succ (hp2 u) (hq2 u)⟩
      | @seq_fail m _ _ _ _ hm =>
        obtain ⟨hp1, hp2⟩ := ihn m (Nat.lt_succ_self m) p s t st none hm
        exact ⟨.seq_fail hp1, fun u ↦ .seq_fail (hp2 u)⟩
    | choice p q _ _ =>
      cases h with
      | @choice_left m _ _ _ _ s₁ hm =>
        obtain ⟨hp1, hp2⟩ := ihn m (Nat.lt_succ_self m) p s t st (some s₁) hm
        exact ⟨.choice_left hp1, fun u ↦ .choice_left (hp2 u)⟩
      | @choice_right m₁ m₂ _ _ _ _ _ hm₁ hm₂ =>
        obtain ⟨hp1, hp2⟩ :=
          ihn m₁ (Nat.lt_succ_of_le (Nat.le_max_left m₁ m₂)) p s t st none hm₁
        obtain ⟨hq1, hq2⟩ :=
          ihn m₂ (Nat.lt_succ_of_le (Nat.le_max_right m₁ m₂)) q s t st o hm₂
        exact ⟨.choice_right hp1 hq1, fun u ↦ .choice_right (hp2 u) (hq2 u)⟩
    | not p _ =>
      cases h with
      | @not_succ m _ _ _ hm =>
        obtain ⟨hp1, hp2⟩ := ihn m (Nat.lt_succ_self m) p s t st none hm
        exact ⟨.not_succ hp1, fun u ↦ .not_succ (hp2 u)⟩
      | @not_fail m _ _ _ s₁ hm =>
        obtain ⟨hp1, hp2⟩ := ihn m (Nat.lt_succ_self m) p s t st (some s₁) hm
        exact ⟨.not_fail hp1, fun u ↦ .not_fail (hp2 u)⟩
    | star p _ =>
      cases h with
      | @star_fail m _ _ _ hm =>
        obtain ⟨hp1, hp2⟩ := ihn m (Nat.lt_succ_self m) p s t st none hm
        exact ⟨.star_fail hp1, fun u ↦ .star_fail (hp2 u)⟩
      | @star_step m₁ m₂ _ _ _ s₁ _ hm₁ hm₂ =>
        obtain ⟨hp1, hp2⟩ :=
          ihn m₁ (Nat.lt_succ_of_le (Nat.le_max_left m₁ m₂)) p s t st (some s₁) hm₁
        obtain ⟨hr1, hr2⟩ :=
          ihn m₂ (Nat.lt_succ_of_le (Nat.le_max_right m₁ m₂)) (.star p) s t s₁ o hm₂
        exact ⟨.star_step hp1 hr1, fun u ↦ .star_step (hp2 u) (hr2 u)⟩
    | indent r p _ =>
      cases h with
      | @indent_succ m _ _ _ _ _ _ _ _ _ hm =>
        obtain ⟨hp1, hp2⟩ := ihn m (Nat.lt_succ_self m) p s t _ _ hm
        exact ⟨.indent_succ hp1, fun u ↦ .indent_succ (hp2 u)⟩
      | @indent_fail m _ _ _ _ _ _ hm =>
        obtain ⟨hp1, hp2⟩ := ihn m (Nat.lt_succ_self m) p s t _ none hm
        exact ⟨.indent_fail hp1, fun u ↦ .indent_fail (hp2 u)⟩
    | pos r p ihp =>
      obtain ⟨_, h2⟩ := ihp r t st o h
      exact ⟨h2 s, h2⟩
    | align p _ =>
      cases h with
      | @align_succ m _ _ _ _ _ _ _ _ hm =>
        obtain ⟨hp1, hp2⟩ := ihn m (Nat.lt_succ_self m) p s t _ _ hm
        exact ⟨.align_succ hp1, fun u ↦ .align_succ (hp2 u)⟩
      | @align_fail m _ _ _ _ _ hm =>
        obtain ⟨hp1, hp2⟩ := ihn m (Nat.lt_succ_self m) p s t _ none hm
        exact ⟨.align_fail hp1, fun u ↦ .align_fail (hp2 u)⟩

/-- Second lemma in the proof of Theorem 3.6 (`main.tex:1360-1363`):
if `f(e), s ⊢_{G'} st → o` or `f(e_s), u ⊢_{G'} st → o`, then `f(e_s), t ⊢_{G'} st → o`. -/
private theorem elim_loc_lemmaB {N T : Type*} (g : AdamsGrammar N T) :
    ∀ n : ℕ, ∀ (e : Expr N T) (s t u : SetRel ℕ ℕ) (st : State T) (o : Option (State T)),
      (ParseSized (posStep3Grammar g) n (elimPos e) s st o ∨
       ParseSized (posStep3Grammar g) n (elimPosP s e) u st o) →
      Parse (posStep3Grammar g) (elimPosP s e) t st o := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ihn =>
    intro e s t u st o h
    induction e generalizing s t u st o with
    | eps =>
      rcases h with h | h <;> cases h <;> exact .eps t st
    | term a =>
      rcases h with h | h
      · exact .pos h.toParse
      · exact .pos (parse_pos_iff.mp h.toParse)
    | nonterm x =>
      rcases h with h | h
      · cases h with
        | @nonterm m _ _ _ _ hm =>
          exact .nonterm (ihn m (Nat.lt_succ_self m) (g.prod x) s t u st o (Or.inl hm))
      · cases h with
        | @nonterm m _ _ _ _ hm =>
          exact .nonterm (ihn m (Nat.lt_succ_self m) (g.prod x) s t u st o (Or.inr hm))
    | seq p q _ _ =>
      rcases h with h | h
      · cases h with
        | @seq_succ m₁ m₂ _ _ _ _ s₁ _ hm₁ hm₂ =>
          exact .seq_succ
            (ihn m₁ (Nat.lt_succ_of_le (Nat.le_max_left m₁ m₂)) p s t u st (some s₁) (Or.inl hm₁))
            (ihn m₂ (Nat.lt_succ_of_le (Nat.le_max_right m₁ m₂)) q s t u s₁ o (Or.inl hm₂))
        | @seq_fail m _ _ _ _ hm =>
          exact .seq_fail (ihn m (Nat.lt_succ_self m) p s t u st none (Or.inl hm))
      · cases h with
        | @seq_succ m₁ m₂ _ _ _ _ s₁ _ hm₁ hm₂ =>
          exact .seq_succ
            (ihn m₁ (Nat.lt_succ_of_le (Nat.le_max_left m₁ m₂)) p s t u st (some s₁) (Or.inr hm₁))
            (ihn m₂ (Nat.lt_succ_of_le (Nat.le_max_right m₁ m₂)) q s t u s₁ o (Or.inr hm₂))
        | @seq_fail m _ _ _ _ hm =>
          exact .seq_fail (ihn m (Nat.lt_succ_self m) p s t u st none (Or.inr hm))
    | choice p q _ _ =>
      rcases h with h | h
      · cases h with
        | @choice_left m _ _ _ _ s₁ hm =>
          exact .choice_left (ihn m (Nat.lt_succ_self m) p s t u st (some s₁) (Or.inl hm))
        | @choice_right m₁ m₂ _ _ _ _ _ hm₁ hm₂ =>
          exact .choice_right
            (ihn m₁ (Nat.lt_succ_of_le (Nat.le_max_left m₁ m₂)) p s t u st none (Or.inl hm₁))
            (ihn m₂ (Nat.lt_succ_of_le (Nat.le_max_right m₁ m₂)) q s t u st o (Or.inl hm₂))
      · cases h with
        | @choice_left m _ _ _ _ s₁ hm =>
          exact .choice_left (ihn m (Nat.lt_succ_self m) p s t u st (some s₁) (Or.inr hm))
        | @choice_right m₁ m₂ _ _ _ _ _ hm₁ hm₂ =>
          exact .choice_right
            (ihn m₁ (Nat.lt_succ_of_le (Nat.le_max_left m₁ m₂)) p s t u st none (Or.inr hm₁))
            (ihn m₂ (Nat.lt_succ_of_le (Nat.le_max_right m₁ m₂)) q s t u st o (Or.inr hm₂))
    | not p _ =>
      rcases h with h | h
      · cases h with
        | @not_succ m _ _ _ hm =>
          exact .not_succ (ihn m (Nat.lt_succ_self m) p s t u st none (Or.inl hm))
        | @not_fail m _ _ _ s₁ hm =>
          exact .not_fail (ihn m (Nat.lt_succ_self m) p s t u st (some s₁) (Or.inl hm))
      · cases h with
        | @not_succ m _ _ _ hm =>
          exact .not_succ (ihn m (Nat.lt_succ_self m) p s t u st none (Or.inr hm))
        | @not_fail m _ _ _ s₁ hm =>
          exact .not_fail (ihn m (Nat.lt_succ_self m) p s t u st (some s₁) (Or.inr hm))
    | star p _ =>
      rcases h with h | h
      · cases h with
        | @star_fail m _ _ _ hm =>
          exact .star_fail (ihn m (Nat.lt_succ_self m) p s t u st none (Or.inl hm))
        | @star_step m₁ m₂ _ _ _ s₁ _ hm₁ hm₂ =>
          exact .star_step
            (ihn m₁ (Nat.lt_succ_of_le (Nat.le_max_left m₁ m₂)) p s t u st (some s₁) (Or.inl hm₁))
            (ihn m₂ (Nat.lt_succ_of_le (Nat.le_max_right m₁ m₂)) (.star p) s t u s₁ o
              (Or.inl hm₂))
      · cases h with
        | @star_fail m _ _ _ hm =>
          exact .star_fail (ihn m (Nat.lt_succ_self m) p s t u st none (Or.inr hm))
        | @star_step m₁ m₂ _ _ _ s₁ _ hm₁ hm₂ =>
          exact .star_step
            (ihn m₁ (Nat.lt_succ_of_le (Nat.le_max_left m₁ m₂)) p s t u st (some s₁) (Or.inr hm₁))
            (ihn m₂ (Nat.lt_succ_of_le (Nat.le_max_right m₁ m₂)) (.star p) s t u s₁ o
              (Or.inr hm₂))
    | indent r p _ =>
      rcases h with h | h
      · cases h with
        | @indent_succ m _ _ _ _ _ _ _ _ _ hm =>
          exact .indent_succ (ihn m (Nat.lt_succ_self m) p s t u _ _ (Or.inl hm))
        | @indent_fail m _ _ _ _ _ _ hm =>
          exact .indent_fail (ihn m (Nat.lt_succ_self m) p s t u _ none (Or.inl hm))
      · cases h with
        | @indent_succ m _ _ _ _ _ _ _ _ _ hm =>
          exact .indent_succ (ihn m (Nat.lt_succ_self m) p s t u _ _ (Or.inr hm))
        | @indent_fail m _ _ _ _ _ _ hm =>
          exact .indent_fail (ihn m (Nat.lt_succ_self m) p s t u _ none (Or.inr hm))
    | pos r p ihp =>
      rcases h with h | h
      · exact ihp r t s st o (Or.inr h)
      · exact ihp r t u st o (Or.inr h)
    | align p _ =>
      rcases h with h | h
      · cases h with
        | @align_succ m _ _ _ _ _ _ _ _ hm =>
          exact .align_succ (ihn m (Nat.lt_succ_self m) p s t u _ _ (Or.inl hm))
        | @align_fail m _ _ _ _ _ hm =>
          exact .align_fail (ihn m (Nat.lt_succ_self m) p s t u _ none (Or.inl hm))
      · cases h with
        | @align_succ m _ _ _ _ _ _ _ _ hm =>
          exact .align_succ (ihn m (Nat.lt_succ_self m) p s t u _ _ (Or.inr hm))
        | @align_fail m _ _ _ _ _ hm =>
          exact .align_fail (ihn m (Nat.lt_succ_self m) p s t u _ none (Or.inr hm))

/-- **Theorem 3.6 (`elim:loc:thm`, `main.tex:1345-1369`)**: For every `PEG^>` grammar `g`,
expression `e`, and relation `s : SetRel ℕ ℕ` (in particular for every `s ∈ ℜ⁺(ℕ)`),
`f(e_s) ~_{G'} (f(e))_s` in the Step 3 grammar `G' = posStep3Grammar g`. -/
theorem elim_loc_thm {N T : Type*} (g : AdamsGrammar N T) (e : Expr N T) (s : SetRel ℕ ℕ) :
    SemEquiv (posStep3Grammar g) (elimPosP s e) (.pos s (elimPos e)) := by
  rw [semEquiv_iff]
  intro t _ st o
  rw [parse_pos_iff]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_parseSized
    exact (elim_loc_lemmaA g n e s t st o hn).1
  · intro h
    obtain ⟨n, hn⟩ := h.exists_parseSized
    exact elim_loc_lemmaB g n e s t t st o (Or.inl hn)

private theorem elimPos_semEquiv_final {N T : Type*} (g : AdamsGrammar N T) (e : Expr N T) :
    SemEquiv (posStep3Grammar g) (elimPos e) (e.mapNT Sum.inl) := by
  induction e with
  | eps =>
    simp only [elimPos_eps, Expr.mapNT_eps]
    exact SemEquiv.refl _
  | term a =>
    simp only [elimPos_term, Expr.mapNT_term]
    exact SemEquiv.refl _
  | nonterm x =>
    simp only [elimPos_nonterm, Expr.mapNT_nonterm]
    exact SemEquiv.refl _
  | seq _ _ ihp ihq =>
    simp only [elimPos_seq, Expr.mapNT_seq]
    exact ihp.seq ihq
  | choice _ _ ihp ihq =>
    simp only [elimPos_choice, Expr.mapNT_choice]
    exact ihp.choice ihq
  | not _ ihp =>
    simp only [elimPos_not, Expr.mapNT_not]
    exact ihp.not
  | star _ ihp =>
    simp only [elimPos_star, Expr.mapNT_star]
    exact ihp.star
  | indent _ _ ihp =>
    simp only [elimPos_indent, Expr.mapNT_indent]
    exact ihp.indent
  | pos s p ihp =>
    simp only [elimPos_pos, Expr.mapNT_pos]
    exact (elim_loc_thm g p s).trans (semEquiv_pos_all ihp)
  | align _ ihp =>
    simp only [elimPos_align, Expr.mapNT_align]
    exact ihp.align

/-- Full equivalence of `g` and `posStep3Grammar g` (`main.tex:1341-1343`): Steps 1–3 of position
elimination preserve all parsing derivations across every expression, token mode, and state. -/
theorem posStep3Grammar_parse_iff {N T : Type*} (g : AdamsGrammar N T) (e : Expr N T)
    {t : SetRel ℕ ℕ} {st : State T} {o : Option (State T)} :
    Parse g e t st o ↔ Parse (posStep3Grammar g) (elimPos e) t st o := by
  have hrev_prod : ∀ y : N ⊕ (N × SetRel ℕ ℕ),
      SemEquiv (posStep3Grammar g) ((posStep3Grammar g).prod y) ((posStep1Grammar g).prod y) := by
    intro y
    cases y with
    | inl x => exact elimPos_semEquiv_final g (g.prod x)
    | inr p =>
      exact (elim_loc_thm g (g.prod p.1) p.2).trans
        (semEquiv_pos_all (elimPos_semEquiv_final g (g.prod p.1)))
  have hfwd_prod : ∀ y : N ⊕ (N × SetRel ℕ ℕ),
      SemEquiv (posStep1Grammar g) ((posStep1Grammar g).prod y) ((posStep3Grammar g).prod y) := by
    intro y
    cases y with
    | inl x => exact (elimPos_semEquiv_step1 g (g.prod x)).symm
    | inr p => exact (elimPosP_semEquiv_step1 g p.2 (g.prod p.1)).symm
  constructor
  · intro h
    have h1 : Parse (posStep1Grammar g) (e.mapNT Sum.inl) t st o :=
      (posStep1Grammar_parse_mapNT g).mpr h
    have h2 : Parse (posStep3Grammar g) (e.mapNT Sum.inl) t st o :=
      trans_align_gen (posStep3Grammar g) (posStep1Grammar g) hrev_prod h1
    exact ((elimPos_semEquiv_final g e).parse_iff_all t st o).mpr h2
  · intro h
    have h1 : Parse (posStep1Grammar g) (elimPos e) t st o :=
      trans_align_gen (posStep1Grammar g) (posStep3Grammar g) hfwd_prod h
    have h2 : Parse (posStep1Grammar g) (e.mapNT Sum.inl) t st o :=
      ((elimPos_semEquiv_step1 g e).parse_iff_all t st o).mp h1
    exact (posStep1Grammar_parse_mapNT g).mp h2

/-- Equivalence of the start expressions of `g` and `posStep3Grammar g` (`main.tex:1341-1343`). -/
theorem posStep3Grammar_start_iff {N T : Type*} (g : AdamsGrammar N T)
    {t : SetRel ℕ ℕ} {st : State T} {o : Option (State T)} :
    Parse g g.start t st o ↔ Parse (posStep3Grammar g) (posStep3Grammar g).start t st o :=
  posStep3Grammar_parse_iff g g.start

/-! ### Step 4: Replacing terminal position operators `a_r` with `a^r` (`main.tex:1331-1332`) -/

/-- Step 4 syntactic rewrite (`main.tex:1331-1332`): replaces every terminal position operator
`a_r` by the indentation operator `a^r`. -/
def posTermToIndent {N T : Type*} : Expr N T → Expr N T
  | .eps => .eps
  | .term a => .term a
  | .nonterm x => .nonterm x
  | .seq p q => .seq (posTermToIndent p) (posTermToIndent q)
  | .choice p q => .choice (posTermToIndent p) (posTermToIndent q)
  | .not p => .not (posTermToIndent p)
  | .star p => .star (posTermToIndent p)
  | .indent r p => .indent r (posTermToIndent p)
  | .pos r (.term a) => .indent r (.term a)
  | .pos r p => .pos r (posTermToIndent p)
  | .align p => .align (posTermToIndent p)

@[simp] theorem posTermToIndent_eps {N T : Type*} :
    (posTermToIndent (.eps : Expr N T)) = .eps := by rfl

@[simp] theorem posTermToIndent_term {N T : Type*} (a : T) :
    (posTermToIndent (.term a : Expr N T)) = .term a := by rfl

@[simp] theorem posTermToIndent_nonterm {N T : Type*} (x : N) :
    (posTermToIndent (.nonterm x : Expr N T)) = .nonterm x := by rfl

@[simp] theorem posTermToIndent_seq {N T : Type*} (p q : Expr N T) :
    posTermToIndent (.seq p q) = .seq (posTermToIndent p) (posTermToIndent q) := by rfl

@[simp] theorem posTermToIndent_choice {N T : Type*} (p q : Expr N T) :
    posTermToIndent (.choice p q) = .choice (posTermToIndent p) (posTermToIndent q) := by rfl

@[simp] theorem posTermToIndent_not {N T : Type*} (p : Expr N T) :
    posTermToIndent (.not p) = .not (posTermToIndent p) := by rfl

@[simp] theorem posTermToIndent_star {N T : Type*} (p : Expr N T) :
    posTermToIndent (.star p) = .star (posTermToIndent p) := by rfl

@[simp] theorem posTermToIndent_indent {N T : Type*} (r : SetRel ℕ ℕ) (p : Expr N T) :
    posTermToIndent (.indent r p) = .indent r (posTermToIndent p) := by rfl

@[simp] theorem posTermToIndent_pos_term {N T : Type*} (r : SetRel ℕ ℕ) (a : T) :
    posTermToIndent (.pos r (.term a) : Expr N T) = .indent r (.term a) := by rfl

@[simp] theorem posTermToIndent_align {N T : Type*} (p : Expr N T) :
    posTermToIndent (.align p) = .align (posTermToIndent p) := by rfl

/-- Step 4 eliminates all position operators from any expression satisfying `PosOnlyOnTerm`. -/
theorem posTermToIndent_posFree {N T : Type*} {e : Expr N T} (h : e.PosOnlyOnTerm) :
    (posTermToIndent e).PosFree := by
  induction h with
  | eps => exact .eps
  | term a => exact .term a
  | nonterm x => exact .nonterm x
  | seq _ _ ihp ihq => exact .seq ihp ihq
  | choice _ _ ihp ihq => exact .choice ihp ihq
  | not _ ihp => exact .not ihp
  | star _ ihp => exact .star ihp
  | indent r _ ihp => exact .indent r ihp
  | pos_term r a => exact .indent r (.term a)
  | align _ ihp => exact .align ihp

/-- Step 4 preserves alignment-freeness. -/
theorem posTermToIndent_alignFree {N T : Type*} {e : Expr N T} (h : e.AlignFree) :
    (posTermToIndent e).AlignFree := by
  induction h with
  | eps => exact .eps
  | term a => exact .term a
  | nonterm x => exact .nonterm x
  | seq _ _ ihp ihq => exact .seq ihp ihq
  | choice _ _ ihp ihq => exact .choice ihp ihq
  | not _ ihp => exact .not ihp
  | star _ ihp => exact .star ihp
  | indent r _ ihp => exact .indent r ihp
  | @pos s p _ ihp =>
    cases p with
    | term a => exact .indent s (.term a)
    | eps | nonterm _ | seq _ _ | choice _ _ | not _ | star _ | indent _ _ | pos _ _ | align _ =>
      exact .pos s ihp

/-- Step 4 grammar transformation (`main.tex:1331-1332`). -/
def posElimStep4Grammar {N T : Type*} (g : AdamsGrammar N T) : AdamsGrammar N T where
  prod x := posTermToIndent (g.prod x)
  start := posTermToIndent g.start

@[simp] theorem posElimStep4Grammar_prod {N T : Type*} (g : AdamsGrammar N T) (x : N) :
    (posElimStep4Grammar g).prod x = posTermToIndent (g.prod x) := by rfl

@[simp] theorem posElimStep4Grammar_start {N T : Type*} (g : AdamsGrammar N T) :
    (posElimStep4Grammar g).start = posTermToIndent g.start := by rfl

/-- Complete position-operator-eliminating grammar transformation (`main.tex:1317-1333`):
composes Steps 1–3 (`posStep3Grammar`) with Step 4 (`posElimStep4Grammar`). -/
def posElimGrammar {N T : Type*} (g : AdamsGrammar N T) :
    AdamsGrammar (N ⊕ (N × SetRel ℕ ℕ)) T :=
  posElimStep4Grammar (posStep3Grammar g)

@[simp] theorem posElimGrammar_prod_inl {N T : Type*} (g : AdamsGrammar N T) (x : N) :
    (posElimGrammar g).prod (Sum.inl x) = posTermToIndent (elimPos (g.prod x)) := by rfl

@[simp] theorem posElimGrammar_prod_inr {N T : Type*} (g : AdamsGrammar N T)
    (x : N) (s : SetRel ℕ ℕ) :
    (posElimGrammar g).prod (Sum.inr (x, s)) = posTermToIndent (elimPosP s (g.prod x)) := by rfl

@[simp] theorem posElimGrammar_start {N T : Type*} (g : AdamsGrammar N T) :
    (posElimGrammar g).start = posTermToIndent (elimPos g.start) := by rfl

/-- `posElimGrammar g` is completely position-free. -/
theorem posElimGrammar_posFree {N T : Type*} (g : AdamsGrammar N T) :
    (posElimGrammar g).PosFree := by
  have h3 := AdamsGrammar.posOnlyOnTerm_iff.mp (posStep3Grammar_posOnlyOnTerm g)
  rw [AdamsGrammar.posFree_iff]
  exact ⟨fun y ↦ posTermToIndent_posFree (h3.1 y), posTermToIndent_posFree h3.2⟩

/-- `posElimGrammar` preserves alignment-freeness. -/
theorem posElimGrammar_alignFree {N T : Type*} {g : AdamsGrammar N T} (hg : g.AlignFree) :
    (posElimGrammar g).AlignFree := by
  have h3 := AdamsGrammar.alignFree_iff.mp (posStep3Grammar_alignFree hg)
  rw [AdamsGrammar.alignFree_iff]
  exact ⟨fun y ↦ posTermToIndent_alignFree (h3.1 y), posTermToIndent_alignFree h3.2⟩

private theorem parse_term_change_grammar {N₁ N₂ T : Type*}
    (g₁ : AdamsGrammar N₁ T) (g₂ : AdamsGrammar N₂ T) (a : T)
    (t : SetRel ℕ ℕ) (st : State T) (o : Option (State T)) :
    Parse g₁ (.term a) t st o ↔ Parse g₂ (.term a) t st o := by
  constructor <;> intro h <;> cases h with
  | term_succ hm => exact .term_succ hm
  | term_fail hnf => exact .term_fail hnf

private theorem aligned_false_of_parse {N T : Type*} {g : AdamsGrammar N T} {e : Expr N T}
    {t : SetRel ℕ ℕ} {w : List (T × ℕ)} {I : Set ℕ} {s₁ : State T}
    (hp : Parse g e t ⟨w, I, false⟩ (some s₁)) :
    s₁.aligned = false := by
  have hle : s₁.aligned ≤ false := (parse_le hp).2.2
  cases hb : s₁.aligned with
  | false => rfl
  | true => rw [hb] at hle; exact absurd hle (by decide)

private theorem posTermToIndent_fwd {N T : Type*} {g : AdamsGrammar N T}
    (hg_aln : g.AlignFree) (hg_pos : g.PosOnlyOnTerm) :
    ∀ n : ℕ, ∀ (e : Expr N T), e.AlignFree → e.PosOnlyOnTerm →
      ∀ (w : List (T × ℕ)) (I : Set ℕ) (o : Option (State T)),
        ParseSized g n e SetRel.id ⟨w, I, false⟩ o →
        Parse (posElimStep4Grammar g) (posTermToIndent e) SetRel.id ⟨w, I, false⟩ o := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ihn =>
    intro e he_aln he_pos w I o h
    induction he_pos generalizing w I o with
    | eps =>
      cases h
      exact .eps SetRel.id ⟨w, I, false⟩
    | term a =>
      exact (parse_term_change_grammar g (posElimStep4Grammar g) a SetRel.id ⟨w, I, false⟩ o).mp
        h.toParse
    | nonterm x =>
      cases h with
      | @nonterm m _ _ _ _ hm =>
        exact .nonterm (ihn m (Nat.lt_succ_self m) (g.prod x)
          ((AdamsGrammar.alignFree_iff.mp hg_aln).1 x)
          ((AdamsGrammar.posOnlyOnTerm_iff.mp hg_pos).1 x) w I o hm)
    | seq hp_pos hq_pos _ _ =>
      cases he_aln with | seq hp_aln hq_aln =>
      cases h with
      | @seq_succ m₁ m₂ _ _ _ _ s₁ _ hm₁ hm₂ =>
        have hb₁ : s₁.aligned = false := aligned_false_of_parse hm₁.toParse
        rcases s₁ with ⟨w₁, I₁, b₁⟩
        dsimp only at hb₁
        subst hb₁
        exact .seq_succ
          (ihn m₁ (Nat.lt_succ_of_le (Nat.le_max_left m₁ m₂)) _ hp_aln hp_pos w I
            (some ⟨w₁, I₁, false⟩) hm₁)
          (ihn m₂ (Nat.lt_succ_of_le (Nat.le_max_right m₁ m₂)) _ hq_aln hq_pos w₁ I₁ o hm₂)
      | @seq_fail m _ _ _ _ hm =>
        exact .seq_fail (ihn m (Nat.lt_succ_self m) _ hp_aln hp_pos w I none hm)
    | choice hp_pos hq_pos _ _ =>
      cases he_aln with | choice hp_aln hq_aln =>
      cases h with
      | @choice_left m _ _ _ _ s₁ hm =>
        exact .choice_left (ihn m (Nat.lt_succ_self m) _ hp_aln hp_pos w I (some s₁) hm)
      | @choice_right m₁ m₂ _ _ _ _ _ hm₁ hm₂ =>
        exact .choice_right
          (ihn m₁ (Nat.lt_succ_of_le (Nat.le_max_left m₁ m₂)) _ hp_aln hp_pos w I none hm₁)
          (ihn m₂ (Nat.lt_succ_of_le (Nat.le_max_right m₁ m₂)) _ hq_aln hq_pos w I o hm₂)
    | not hp_pos _ =>
      cases he_aln with | not hp_aln =>
      cases h with
      | @not_succ m _ _ _ hm =>
        exact .not_succ (ihn m (Nat.lt_succ_self m) _ hp_aln hp_pos w I none hm)
      | @not_fail m _ _ _ s₁ hm =>
        exact .not_fail (ihn m (Nat.lt_succ_self m) _ hp_aln hp_pos w I (some s₁) hm)
    | star hp_pos _ =>
      cases he_aln with | star hp_aln =>
      cases h with
      | @star_fail m _ _ _ hm =>
        exact .star_fail (ihn m (Nat.lt_succ_self m) _ hp_aln hp_pos w I none hm)
      | @star_step m₁ m₂ _ _ _ s₁ _ hm₁ hm₂ =>
        have hb₁ : s₁.aligned = false := aligned_false_of_parse hm₁.toParse
        rcases s₁ with ⟨w₁, I₁, b₁⟩
        dsimp only at hb₁
        subst hb₁
        exact .star_step
          (ihn m₁ (Nat.lt_succ_of_le (Nat.le_max_left m₁ m₂)) _ hp_aln hp_pos w I
            (some ⟨w₁, I₁, false⟩) hm₁)
          (ihn m₂ (Nat.lt_succ_of_le (Nat.le_max_right m₁ m₂)) _ (.star hp_aln) (.star hp_pos)
            w₁ I₁ o hm₂)
    | indent r hp_pos _ =>
      cases he_aln with | indent _ hp_aln =>
      cases h with
      | @indent_succ m _ _ _ _ _ _ _ _ _ hm =>
        exact .indent_succ (ihn m (Nat.lt_succ_self m) _ hp_aln hp_pos w (r.inv.image I) _ hm)
      | @indent_fail m _ _ _ _ _ _ hm =>
        exact .indent_fail (ihn m (Nat.lt_succ_self m) _ hp_aln hp_pos w (r.inv.image I) none hm)
    | pos_term r a =>
      have hp : Parse (posElimStep4Grammar g) (.pos r (.term a)) SetRel.id ⟨w, I, false⟩ o :=
        .pos ((parse_term_change_grammar g (posElimStep4Grammar g) a r ⟨w, I, false⟩ o).mp
          (parse_pos_iff.mp h.toParse))
      exact (sem_locind (posElimStep4Grammar g) a r w I o).mp hp
    | align _ _ => cases he_aln

private theorem posTermToIndent_bwd {N T : Type*} {g : AdamsGrammar N T}
    (hg_aln : g.AlignFree) (hg_pos : g.PosOnlyOnTerm) :
    ∀ n : ℕ, ∀ (e : Expr N T), e.AlignFree → e.PosOnlyOnTerm →
      ∀ (w : List (T × ℕ)) (I : Set ℕ) (o : Option (State T)),
        ParseSized (posElimStep4Grammar g) n (posTermToIndent e) SetRel.id ⟨w, I, false⟩ o →
        Parse g e SetRel.id ⟨w, I, false⟩ o := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ihn =>
    intro e he_aln he_pos w I o h
    induction he_pos generalizing w I o with
    | eps =>
      cases h
      exact .eps SetRel.id ⟨w, I, false⟩
    | term a =>
      exact (parse_term_change_grammar (posElimStep4Grammar g) g a SetRel.id ⟨w, I, false⟩ o).mp
        h.toParse
    | nonterm x =>
      cases h with
      | @nonterm m _ _ _ _ hm =>
        exact .nonterm (ihn m (Nat.lt_succ_self m) (g.prod x)
          ((AdamsGrammar.alignFree_iff.mp hg_aln).1 x)
          ((AdamsGrammar.posOnlyOnTerm_iff.mp hg_pos).1 x) w I o hm)
    | seq hp_pos hq_pos _ _ =>
      cases he_aln with | seq hp_aln hq_aln =>
      cases h with
      | @seq_succ m₁ m₂ _ _ _ _ s₁ _ hm₁ hm₂ =>
        have hb₁ : s₁.aligned = false := aligned_false_of_parse hm₁.toParse
        rcases s₁ with ⟨w₁, I₁, b₁⟩
        dsimp only at hb₁
        subst hb₁
        exact .seq_succ
          (ihn m₁ (Nat.lt_succ_of_le (Nat.le_max_left m₁ m₂)) _ hp_aln hp_pos w I
            (some ⟨w₁, I₁, false⟩) hm₁)
          (ihn m₂ (Nat.lt_succ_of_le (Nat.le_max_right m₁ m₂)) _ hq_aln hq_pos w₁ I₁ o hm₂)
      | @seq_fail m _ _ _ _ hm =>
        exact .seq_fail (ihn m (Nat.lt_succ_self m) _ hp_aln hp_pos w I none hm)
    | choice hp_pos hq_pos _ _ =>
      cases he_aln with | choice hp_aln hq_aln =>
      cases h with
      | @choice_left m _ _ _ _ s₁ hm =>
        exact .choice_left (ihn m (Nat.lt_succ_self m) _ hp_aln hp_pos w I (some s₁) hm)
      | @choice_right m₁ m₂ _ _ _ _ _ hm₁ hm₂ =>
        exact .choice_right
          (ihn m₁ (Nat.lt_succ_of_le (Nat.le_max_left m₁ m₂)) _ hp_aln hp_pos w I none hm₁)
          (ihn m₂ (Nat.lt_succ_of_le (Nat.le_max_right m₁ m₂)) _ hq_aln hq_pos w I o hm₂)
    | not hp_pos _ =>
      cases he_aln with | not hp_aln =>
      cases h with
      | @not_succ m _ _ _ hm =>
        exact .not_succ (ihn m (Nat.lt_succ_self m) _ hp_aln hp_pos w I none hm)
      | @not_fail m _ _ _ s₁ hm =>
        exact .not_fail (ihn m (Nat.lt_succ_self m) _ hp_aln hp_pos w I (some s₁) hm)
    | star hp_pos _ =>
      cases he_aln with | star hp_aln =>
      cases h with
      | @star_fail m _ _ _ hm =>
        exact .star_fail (ihn m (Nat.lt_succ_self m) _ hp_aln hp_pos w I none hm)
      | @star_step m₁ m₂ _ _ _ s₁ _ hm₁ hm₂ =>
        have hb₁ : s₁.aligned = false := aligned_false_of_parse hm₁.toParse
        rcases s₁ with ⟨w₁, I₁, b₁⟩
        dsimp only at hb₁
        subst hb₁
        exact .star_step
          (ihn m₁ (Nat.lt_succ_of_le (Nat.le_max_left m₁ m₂)) _ hp_aln hp_pos w I
            (some ⟨w₁, I₁, false⟩) hm₁)
          (ihn m₂ (Nat.lt_succ_of_le (Nat.le_max_right m₁ m₂)) _ (.star hp_aln) (.star hp_pos)
            w₁ I₁ o hm₂)
    | indent r hp_pos _ =>
      cases he_aln with | indent _ hp_aln =>
      cases h with
      | @indent_succ m _ _ _ _ _ _ _ _ _ hm =>
        exact .indent_succ (ihn m (Nat.lt_succ_self m) _ hp_aln hp_pos w (r.inv.image I) _ hm)
      | @indent_fail m _ _ _ _ _ _ hm =>
        exact .indent_fail (ihn m (Nat.lt_succ_self m) _ hp_aln hp_pos w (r.inv.image I) none hm)
    | pos_term r a =>
      have hp : Parse (posElimStep4Grammar g) (.pos r (.term a)) SetRel.id ⟨w, I, false⟩ o :=
        (sem_locind (posElimStep4Grammar g) a r w I o).mpr h.toParse
      exact .pos ((parse_term_change_grammar (posElimStep4Grammar g) g a r ⟨w, I, false⟩ o).mp
        (parse_pos_iff.mp hp))
    | align _ _ => cases he_aln

/-- Correctness of Step 4 (`main.tex:1371-1375`): for any alignment-free grammar `g` whose
position operators occur only on terminals, replacing `a_r` by `a^r` preserves all parsing
outcomes under token mode `△` (`SetRel.id`) and alignment flag `ff` (`false`). -/
theorem posElimStep4Grammar_parse_iff {N T : Type*} {g : AdamsGrammar N T}
    (hg_aln : g.AlignFree) (hg_pos : g.PosOnlyOnTerm)
    {e : Expr N T} (he_aln : e.AlignFree) (he_pos : e.PosOnlyOnTerm)
    {w : List (T × ℕ)} {I : Set ℕ} {o : Option (State T)} :
    Parse g e SetRel.id ⟨w, I, false⟩ o ↔
      Parse (posElimStep4Grammar g) (posTermToIndent e) SetRel.id ⟨w, I, false⟩ o := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_parseSized
    exact posTermToIndent_fwd hg_aln hg_pos n e he_aln he_pos w I o hn
  · intro h
    obtain ⟨n, hn⟩ := h.exists_parseSized
    exact posTermToIndent_bwd hg_aln hg_pos n e he_aln he_pos w I o hn

/-- Full correctness of Section 3.4 position elimination (`main.tex:1315-1375`): for any
alignment-free `PEG^>` grammar `g`, `posElimGrammar g` is alignment-free and position-free and
matches `g` on all parsing derivations at token mode `△` (`SetRel.id`) and alignment flag `ff`. -/
theorem posElimGrammar_start_iff {N T : Type*} {g : AdamsGrammar N T} (hg_aln : g.AlignFree)
    {w : List (T × ℕ)} {I : Set ℕ} {o : Option (State T)} :
    Parse g g.start SetRel.id ⟨w, I, false⟩ o ↔
      Parse (posElimGrammar g) (posElimGrammar g).start SetRel.id ⟨w, I, false⟩ o := by
  have h3_aln := posStep3Grammar_alignFree hg_aln
  have h3_pos := posStep3Grammar_posOnlyOnTerm g
  rw [posStep3Grammar_start_iff g]
  exact posElimStep4Grammar_parse_iff h3_aln h3_pos
    (AdamsGrammar.alignFree_iff.mp h3_aln).2
    (AdamsGrammar.posOnlyOnTerm_iff.mp h3_pos).2

end Papers.arxiv_1706_06497

end
