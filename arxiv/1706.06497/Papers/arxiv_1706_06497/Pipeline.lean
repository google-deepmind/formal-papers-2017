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

public import Papers.arxiv_1706_06497.PositionElim

/-!
# End-to-End Alignment & Position Elimination Pipeline and Non-Degenerate Witness

Composes Stages 1–3 of Härmel Nestra, *Alignment Elimination from Adams' Grammars*
(`arXiv:1706.06497`, `main.tex:1126-1375`) into a single end-to-end equivalence theorem and
certifies joint non-vacuity of all pipeline preconditions on a concrete Haskell-style `do`-block
grammar:

* `alignElimGrammar_allRelPlus`: alignment elimination preserves `AllRelPlus` on repetition-free
  grammars.
* `posElimGrammarRelPlus`: restriction of `posElimGrammar` to non-terminals indexed strictly by
  relations in `ℜ⁺(ℕ)`, preserving `AllRelPlus`, `AllIndentRelPlus`, `AlignFree`, `PosFree`, and
  start-expression parsing outcomes.
* `full_alignment_and_position_elimination`: full end-to-end soundness of Stages 1–3.
* `doBlockGrammar` and `intended_domain_witness`: concrete non-degenerate 3-non-terminal,
  2-terminal grammar jointly satisfying `WellFormed`, `RepFree`, `DisjointChoices`, and
  `AtomsNegated`, with verified positive aligned and negative misaligned parse traces before and
  after full elimination.
-/

public section

namespace Papers.arxiv_1706_06497

/-! ### Preservation of `AllRelPlus` through Stages 2–3 -/

private theorem elimAlign_allRelPlus_aux {N T : Type*} (g : AdamsGrammar N T) {e : Expr N T}
    (hrep : e.RepFree) (he : e.AllRelPlus) :
    (elimAlign g e).AllRelPlus ∧ (elimAlignA g e).AllRelPlus := by
  induction hrep with
  | eps =>
    simp only [elimAlign_eps, elimAlignA_eps]
    exact ⟨.eps, .eps⟩
  | term a =>
    simp only [elimAlign_term, elimAlignA_term]
    exact ⟨.term a, .pos isRelPlus_id (.term a)⟩
  | nonterm x =>
    simp only [elimAlign_nonterm, elimAlignA_nonterm]
    exact ⟨.nonterm (Sum.inl x), .nonterm (Sum.inr x)⟩
  | @seq p q _ _ ihp ihq =>
    cases he with | seq hp hq =>
    obtain ⟨hp1, hp2⟩ := ihp hp
    obtain ⟨hq1, hq2⟩ := ihq hq
    simp only [elimAlign_seq]
    refine ⟨.seq hp1 hq1, ?_⟩
    by_cases h0 : ZeroConsuming g p
    · rw [elimAlignA_seq_of_zero g h0]; exact .seq hp2 hq2
    · rw [elimAlignA_seq_of_not_zero g h0]; exact .seq hp2 hq1
  | choice _ _ ihp ihq =>
    cases he with | choice hp hq =>
    obtain ⟨hp1, hp2⟩ := ihp hp
    obtain ⟨hq1, hq2⟩ := ihq hq
    simp only [elimAlign_choice, elimAlignA_choice]
    exact ⟨.choice hp1 hq1, .choice hp2 hq2⟩
  | not _ ihp =>
    cases he with | not hp =>
    obtain ⟨hp1, hp2⟩ := ihp hp
    simp only [elimAlign_not, elimAlignA_not]
    exact ⟨.not hp1, .not hp2⟩
  | indent _ _ ihp =>
    cases he with | indent hr hp =>
    obtain ⟨hp1, hp2⟩ := ihp hp
    simp only [elimAlign_indent, elimAlignA_indent]
    exact ⟨.indent hr hp1, .indent hr hp2⟩
  | pos _ _ ihp =>
    cases he with | pos hs hp =>
    obtain ⟨hp1, hp2⟩ := ihp hp
    simp only [elimAlign_pos, elimAlignA_pos]
    exact ⟨.pos hs hp1, .pos hs hp2⟩
  | align _ ihp =>
    cases he with | align hp =>
    obtain ⟨_, hp2⟩ := ihp hp
    simp only [elimAlign_align, elimAlignA_align]
    exact ⟨hp2, hp2⟩

/-- Alignment elimination preserves `AllRelPlus` on repetition-free grammars. -/
theorem alignElimGrammar_allRelPlus {N T : Type*} {g : AdamsGrammar N T}
    (hg_rep : g.RepFree) (hg : g.AllRelPlus) :
    (alignElimGrammar g).AllRelPlus := by
  rw [AdamsGrammar.allRelPlus_iff] at hg ⊢
  have hrep := AdamsGrammar.repFree_iff.mp hg_rep
  refine ⟨fun y ↦ ?_, ?_⟩
  · cases y with
    | inl x =>
      simp only [alignElimGrammar_prod_inl]
      exact (elimAlign_allRelPlus_aux g (hrep.1 x) (hg.1 x)).1
    | inr x =>
      simp only [alignElimGrammar_prod_inr]
      exact (elimAlign_allRelPlus_aux g (hrep.1 x) (hg.1 x)).2
  · simp only [alignElimGrammar_start]
    exact (elimAlign_allRelPlus_aux g hrep.2 hg.2).1

private theorem elimPosP_allRelPlus {N T : Type*} {s : SetRel ℕ ℕ} (hs : IsRelPlus s)
    {e : Expr N T} (he : e.AllRelPlus) :
    (elimPosP s e).AllRelPlus := by
  induction he generalizing s with
  | eps => simp only [elimPosP_eps]; exact .eps
  | term a => simp only [elimPosP_term]; exact .pos hs (.term a)
  | nonterm x => simp only [elimPosP_nonterm]; exact .nonterm (Sum.inr (x, s))
  | seq _ _ ihp ihq => simp only [elimPosP_seq]; exact .seq (ihp hs) (ihq hs)
  | choice _ _ ihp ihq => simp only [elimPosP_choice]; exact .choice (ihp hs) (ihq hs)
  | not _ ihp => simp only [elimPosP_not]; exact .not (ihp hs)
  | star _ ihp => simp only [elimPosP_star]; exact .star (ihp hs)
  | indent hr _ ihp => simp only [elimPosP_indent]; exact .indent hr (ihp hs)
  | pos hr _ ihp => simp only [elimPosP_pos]; exact ihp hr
  | align _ ihp => simp only [elimPosP_align]; exact .align (ihp hs)

private theorem elimPos_allRelPlus {N T : Type*} {e : Expr N T} (he : e.AllRelPlus) :
    (elimPos e).AllRelPlus := by
  induction he with
  | eps => simp only [elimPos_eps]; exact .eps
  | term a => simp only [elimPos_term]; exact .term a
  | nonterm x => simp only [elimPos_nonterm]; exact .nonterm (Sum.inl x)
  | seq _ _ ihp ihq => simp only [elimPos_seq]; exact .seq ihp ihq
  | choice _ _ ihp ihq => simp only [elimPos_choice]; exact .choice ihp ihq
  | not _ ihp => simp only [elimPos_not]; exact .not ihp
  | star _ ihp => simp only [elimPos_star]; exact .star ihp
  | indent hr _ ihp => simp only [elimPos_indent]; exact .indent hr ihp
  | pos hs hp _ => simp only [elimPos_pos]; exact elimPosP_allRelPlus hs hp
  | align _ ihp => simp only [elimPos_align]; exact .align ihp

private theorem posTermToIndent_allRelPlus {N T : Type*} {e : Expr N T}
    (hpos : e.PosOnlyOnTerm) (he : e.AllRelPlus) :
    (posTermToIndent e).AllRelPlus := by
  induction hpos with
  | eps => simp only [posTermToIndent_eps]; exact .eps
  | term a => simp only [posTermToIndent_term]; exact .term a
  | nonterm x => simp only [posTermToIndent_nonterm]; exact .nonterm x
  | seq _ _ ihp ihq =>
    cases he with | seq hp hq =>
    simp only [posTermToIndent_seq]; exact .seq (ihp hp) (ihq hq)
  | choice _ _ ihp ihq =>
    cases he with | choice hp hq =>
    simp only [posTermToIndent_choice]; exact .choice (ihp hp) (ihq hq)
  | not _ ihp =>
    cases he with | not hp =>
    simp only [posTermToIndent_not]; exact .not (ihp hp)
  | star _ ihp =>
    cases he with | star hp =>
    simp only [posTermToIndent_star]; exact .star (ihp hp)
  | indent _ _ ihp =>
    cases he with | indent hr hp =>
    simp only [posTermToIndent_indent]; exact .indent hr (ihp hp)
  | pos_term _ a =>
    cases he with | pos hs _ =>
    simp only [posTermToIndent_pos_term]; exact .indent hs (.term a)
  | align _ ihp =>
    cases he with | align hp =>
    simp only [posTermToIndent_align]; exact .align (ihp hp)

/-! ### Restricting position-indexed non-terminals to `ℜ⁺(ℕ)` -/

/-- Non-terminal type indexed only by relations in `ℜ⁺(ℕ)`. -/
abbrev PosRelPlusNT (N : Type*) := N ⊕ (N × {r : SetRel ℕ ℕ // IsRelPlus r})

private def embedRelPlus {N : Type*} : PosRelPlusNT N → N ⊕ (N × SetRel ℕ ℕ)
  | Sum.inl x => Sum.inl x
  | Sum.inr (x, r) => Sum.inr (x, r.1)

private noncomputable def projRelPlus {N : Type*} : N ⊕ (N × SetRel ℕ ℕ) → PosRelPlusNT N
  | Sum.inl x => Sum.inl x
  | Sum.inr (x, r) =>
    Sum.inr (x, @dite _ (IsRelPlus r) (Classical.propDecidable _)
      (fun h ↦ ⟨r, h⟩) (fun _ ↦ ⟨SetRel.id, isRelPlus_id⟩))

private inductive OnlyRelPlusNT {N T : Type*} : Expr (N ⊕ (N × SetRel ℕ ℕ)) T → Prop
  | eps : OnlyRelPlusNT .eps
  | term (a : T) : OnlyRelPlusNT (.term a)
  | nonterm_inl (x : N) : OnlyRelPlusNT (.nonterm (Sum.inl x))
  | nonterm_inr (x : N) {r : SetRel ℕ ℕ} : IsRelPlus r → OnlyRelPlusNT (.nonterm (Sum.inr (x, r)))
  | seq {p q} : OnlyRelPlusNT p → OnlyRelPlusNT q → OnlyRelPlusNT (.seq p q)
  | choice {p q} : OnlyRelPlusNT p → OnlyRelPlusNT q → OnlyRelPlusNT (.choice p q)
  | not {p} : OnlyRelPlusNT p → OnlyRelPlusNT (.not p)
  | star {p} : OnlyRelPlusNT p → OnlyRelPlusNT (.star p)
  | indent (r : SetRel ℕ ℕ) {p} : OnlyRelPlusNT p → OnlyRelPlusNT (.indent r p)
  | pos (s : SetRel ℕ ℕ) {p} : OnlyRelPlusNT p → OnlyRelPlusNT (.pos s p)
  | align {p} : OnlyRelPlusNT p → OnlyRelPlusNT (.align p)

private theorem mapNT_embed_proj {N T : Type*} {e : Expr (N ⊕ (N × SetRel ℕ ℕ)) T}
    (he : OnlyRelPlusNT e) :
    (e.mapNT projRelPlus).mapNT embedRelPlus = e := by
  induction he with
  | eps => simp only [Expr.mapNT_eps]
  | term a => simp only [Expr.mapNT_term]
  | nonterm_inl x => simp only [Expr.mapNT_nonterm, projRelPlus, embedRelPlus]
  | nonterm_inr x hr =>
    simp only [Expr.mapNT_nonterm, projRelPlus, hr, ↓reduceDIte, embedRelPlus]
  | seq _ _ ihp ihq => simp only [Expr.mapNT_seq, ihp, ihq]
  | choice _ _ ihp ihq => simp only [Expr.mapNT_choice, ihp, ihq]
  | not _ ihp => simp only [Expr.mapNT_not, ihp]
  | star _ ihp => simp only [Expr.mapNT_star, ihp]
  | indent r _ ihp => simp only [Expr.mapNT_indent, ihp]
  | pos s _ ihp => simp only [Expr.mapNT_pos, ihp]
  | align _ ihp => simp only [Expr.mapNT_align, ihp]

private theorem elimPosP_onlyRelPlusNT {N T : Type*} {s : SetRel ℕ ℕ} (hs : IsRelPlus s)
    {e : Expr N T} (he : e.AllRelPlus) :
    OnlyRelPlusNT (elimPosP s e) := by
  induction he generalizing s with
  | eps => simp only [elimPosP_eps]; exact .eps
  | term a => simp only [elimPosP_term]; exact .pos s (.term a)
  | nonterm x => simp only [elimPosP_nonterm]; exact .nonterm_inr x hs
  | seq _ _ ihp ihq => simp only [elimPosP_seq]; exact .seq (ihp hs) (ihq hs)
  | choice _ _ ihp ihq => simp only [elimPosP_choice]; exact .choice (ihp hs) (ihq hs)
  | not _ ihp => simp only [elimPosP_not]; exact .not (ihp hs)
  | star _ ihp => simp only [elimPosP_star]; exact .star (ihp hs)
  | @indent r _ _ _ ihp => simp only [elimPosP_indent]; exact .indent r (ihp hs)
  | pos hr _ ihp => simp only [elimPosP_pos]; exact ihp hr
  | align _ ihp => simp only [elimPosP_align]; exact .align (ihp hs)

private theorem elimPos_onlyRelPlusNT {N T : Type*} {e : Expr N T} (he : e.AllRelPlus) :
    OnlyRelPlusNT (elimPos e) := by
  induction he with
  | eps => simp only [elimPos_eps]; exact .eps
  | term a => simp only [elimPos_term]; exact .term a
  | nonterm x => simp only [elimPos_nonterm]; exact .nonterm_inl x
  | seq _ _ ihp ihq => simp only [elimPos_seq]; exact .seq ihp ihq
  | choice _ _ ihp ihq => simp only [elimPos_choice]; exact .choice ihp ihq
  | not _ ihp => simp only [elimPos_not]; exact .not ihp
  | star _ ihp => simp only [elimPos_star]; exact .star ihp
  | @indent r _ _ _ ihp => simp only [elimPos_indent]; exact .indent r ihp
  | pos hs hp _ => simp only [elimPos_pos]; exact elimPosP_onlyRelPlusNT hs hp
  | align _ ihp => simp only [elimPos_align]; exact .align ihp

private theorem posTermToIndent_onlyRelPlusNT {N T : Type*}
    {e : Expr (N ⊕ (N × SetRel ℕ ℕ)) T} (hpos : e.PosOnlyOnTerm) (he : OnlyRelPlusNT e) :
    OnlyRelPlusNT (posTermToIndent e) := by
  induction hpos with
  | eps => simp only [posTermToIndent_eps]; exact .eps
  | term a => simp only [posTermToIndent_term]; exact .term a
  | nonterm _ =>
    cases he with
    | nonterm_inl x => simp only [posTermToIndent_nonterm]; exact .nonterm_inl x
    | nonterm_inr x hr => simp only [posTermToIndent_nonterm]; exact .nonterm_inr x hr
  | seq _ _ ihp ihq =>
    cases he with | seq hp hq =>
    simp only [posTermToIndent_seq]; exact .seq (ihp hp) (ihq hq)
  | choice _ _ ihp ihq =>
    cases he with | choice hp hq =>
    simp only [posTermToIndent_choice]; exact .choice (ihp hp) (ihq hq)
  | not _ ihp =>
    cases he with | not hp =>
    simp only [posTermToIndent_not]; exact .not (ihp hp)
  | star _ ihp =>
    cases he with | star hp =>
    simp only [posTermToIndent_star]; exact .star (ihp hp)
  | indent r _ ihp =>
    cases he with | indent _ hp =>
    simp only [posTermToIndent_indent]; exact .indent r (ihp hp)
  | pos_term r a =>
    simp only [posTermToIndent_pos_term]; exact .indent r (.term a)
  | align _ ihp =>
    cases he with | align hp =>
    simp only [posTermToIndent_align]; exact .align (ihp hp)

private theorem mapNT_posFree {N₁ N₂ T : Type*} {f : N₁ → N₂} {e : Expr N₁ T} (he : e.PosFree) :
    (e.mapNT f).PosFree := by
  induction he with
  | eps => simp only [Expr.mapNT_eps]; exact .eps
  | term a => simp only [Expr.mapNT_term]; exact .term a
  | nonterm x => simp only [Expr.mapNT_nonterm]; exact .nonterm (f x)
  | seq _ _ ihp ihq => simp only [Expr.mapNT_seq]; exact .seq ihp ihq
  | choice _ _ ihp ihq => simp only [Expr.mapNT_choice]; exact .choice ihp ihq
  | not _ ihp => simp only [Expr.mapNT_not]; exact .not ihp
  | star _ ihp => simp only [Expr.mapNT_star]; exact .star ihp
  | indent r _ ihp => simp only [Expr.mapNT_indent]; exact .indent r ihp
  | align _ ihp => simp only [Expr.mapNT_align]; exact .align ihp

/-- Restriction of `posElimGrammar g` to non-terminals indexed strictly by relations in `ℜ⁺(ℕ)`
(`main.tex:1322-1325`). Every production and start expression has all indentation relations in
`ℜ⁺(ℕ)` whenever `g.AllRelPlus`. -/
noncomputable def posElimGrammarRelPlus {N T : Type*} (g : AdamsGrammar N T) :
    AdamsGrammar (PosRelPlusNT N) T where
  prod y := ((posElimGrammar g).prod (embedRelPlus y)).mapNT projRelPlus
  start := (posElimGrammar g).start.mapNT projRelPlus

/-- `posElimGrammarRelPlus g` is position-free. -/
theorem posElimGrammarRelPlus_posFree {N T : Type*} (g : AdamsGrammar N T) :
    (posElimGrammarRelPlus g).PosFree := by
  have h := AdamsGrammar.posFree_iff.mp (posElimGrammar_posFree g)
  rw [AdamsGrammar.posFree_iff]
  exact ⟨fun y ↦ mapNT_posFree (h.1 (embedRelPlus y)), mapNT_posFree h.2⟩

/-- `posElimGrammarRelPlus` preserves alignment-freeness. -/
theorem posElimGrammarRelPlus_alignFree {N T : Type*} {g : AdamsGrammar N T} (hg : g.AlignFree) :
    (posElimGrammarRelPlus g).AlignFree := by
  have h := AdamsGrammar.alignFree_iff.mp (posElimGrammar_alignFree hg)
  rw [AdamsGrammar.alignFree_iff]
  exact ⟨fun y ↦ (h.1 (embedRelPlus y)).mapNT, h.2.mapNT⟩

/-- `posElimGrammarRelPlus` preserves `AllRelPlus` (and hence `AllIndentRelPlus`). -/
theorem posElimGrammarRelPlus_allRelPlus {N T : Type*} {g : AdamsGrammar N T}
    (hg : g.AllRelPlus) :
    (posElimGrammarRelPlus g).AllRelPlus := by
  have h := AdamsGrammar.allRelPlus_iff.mp hg
  rw [AdamsGrammar.allRelPlus_iff]
  refine ⟨fun y ↦ ?_, ?_⟩
  · cases y with
    | inl x =>
      change ((posElimGrammar g).prod (Sum.inl x) |>.mapNT projRelPlus).AllRelPlus
      rw [posElimGrammar_prod_inl]
      exact (posTermToIndent_allRelPlus (elimPos_posOnlyOnTerm _)
        (elimPos_allRelPlus (h.1 x))).mapNT
    | inr p =>
      change ((posElimGrammar g).prod (Sum.inr (p.1, p.2.1)) |>.mapNT projRelPlus).AllRelPlus
      rw [posElimGrammar_prod_inr]
      exact (posTermToIndent_allRelPlus (elimPosP_posOnlyOnTerm _ _)
        (elimPosP_allRelPlus p.2.2 (h.1 p.1))).mapNT
  · change ((posElimGrammar g).start.mapNT projRelPlus).AllRelPlus
    rw [posElimGrammar_start]
    exact (posTermToIndent_allRelPlus (elimPos_posOnlyOnTerm _) (elimPos_allRelPlus h.2)).mapNT

/-- `posElimGrammarRelPlus g` has identical start-expression parsing outcomes to
`posElimGrammar g` whenever `g.AllRelPlus`. -/
theorem posElimGrammarRelPlus_start_iff {N T : Type*} {g : AdamsGrammar N T}
    (hg_rel : g.AllRelPlus) {t : SetRel ℕ ℕ} {st : State T} {o : Option (State T)} :
    Parse (posElimGrammar g) (posElimGrammar g).start t st o ↔
      Parse (posElimGrammarRelPlus g) (posElimGrammarRelPlus g).start t st o := by
  have hrel := AdamsGrammar.allRelPlus_iff.mp hg_rel
  have hprod : ∀ y : PosRelPlusNT N,
      (posElimGrammar g).prod (embedRelPlus y) =
        ((posElimGrammarRelPlus g).prod y).mapNT embedRelPlus := by
    intro y
    cases y with
    | inl x =>
      change (posElimGrammar g).prod (Sum.inl x) =
        (((posElimGrammar g).prod (Sum.inl x)).mapNT projRelPlus).mapNT embedRelPlus
      rw [posElimGrammar_prod_inl]
      exact (mapNT_embed_proj (posTermToIndent_onlyRelPlusNT (elimPos_posOnlyOnTerm _)
        (elimPos_onlyRelPlusNT (hrel.1 x)))).symm
    | inr p =>
      change (posElimGrammar g).prod (Sum.inr (p.1, p.2.1)) =
        (((posElimGrammar g).prod (Sum.inr (p.1, p.2.1))).mapNT projRelPlus).mapNT embedRelPlus
      rw [posElimGrammar_prod_inr]
      exact (mapNT_embed_proj (posTermToIndent_onlyRelPlusNT (elimPosP_posOnlyOnTerm _ _)
        (elimPosP_onlyRelPlusNT p.2.2 (hrel.1 p.1)))).symm
  have hstart : (posElimGrammar g).start =
      (posElimGrammarRelPlus g).start.mapNT embedRelPlus := by
    change (posElimGrammar g).start =
      ((posElimGrammar g).start.mapNT projRelPlus).mapNT embedRelPlus
    rw [posElimGrammar_start]
    exact (mapNT_embed_proj (posTermToIndent_onlyRelPlusNT (elimPos_posOnlyOnTerm _)
      (elimPos_onlyRelPlusNT hrel.2))).symm
  conv_lhs => rw [hstart]
  exact parse_mapNT_iff embedRelPlus (posElimGrammarRelPlus g) (posElimGrammar g) hprod

/-! ### End-to-end alignment and position elimination pipeline (`main.tex:1126-1375`) -/

/-- End-to-end composition of Stages 1–3 (`main.tex:1126-1375`): given any well-formed,
repetition-free `PEG^>` grammar `g` with disjoint choices and negations applied only to atoms:

1. `g₂ := alignElimGrammar (splitGrammar g hg)` is alignment-free, has all relations in `ℜ⁺(ℕ)`,
   and is semantically equivalent to `g` across all `t ∈ ℜ⁺(ℕ)` and states `s`.
2. `g₃ := posElimGrammarRelPlus g₂` is both alignment-free and position-free, has all relations
   (in particular all indentation relations) in `ℜ⁺(ℕ)`, and matches `g` on all derivations at
   token mode `△` (`SetRel.id`) and alignment flag `ff` (`false`). -/
theorem full_alignment_and_position_elimination {N T : Type*} (g : AdamsGrammar N T)
    (hg : WellFormed g) (hg_rep : g.RepFree) (hg_disj : g.DisjointChoices)
    (hg_atom : g.AtomsNegated) :
    let g₁ := splitGrammar g hg
    let g₂ := alignElimGrammar g₁
    let g₃ := posElimGrammarRelPlus g₂
    g₂.AlignFree ∧ g₂.AllRelPlus ∧
    (∀ t : SetRel ℕ ℕ, IsRelPlus t → ∀ (s : State T) (o : Option (State T)),
      Parse g g.start t s o ↔ Parse g₂ g₂.start t s o) ∧
    g₃.AlignFree ∧ g₃.PosFree ∧ g₃.AllRelPlus ∧ g₃.AllIndentRelPlus ∧
    (∀ (w : List (T × ℕ)) (I : Set ℕ) (o : Option (State T)),
      Parse g g.start SetRel.id ⟨w, I, false⟩ o ↔
      Parse g₃ g₃.start SetRel.id ⟨w, I, false⟩ o) := by
  dsimp only
  set g₁ := splitGrammar g hg
  set g₂ := alignElimGrammar g₁
  set g₃ := posElimGrammarRelPlus g₂
  have hg₁_rep : g₁.RepFree := splitGrammar_repFree hg hg_rep
  have hg₁_rel : g₁.AllRelPlus := splitGrammar_allRelPlus hg
  have hg₁_ind : g₁.AllIndentRelPlus := by
    rw [AdamsGrammar.allIndentRelPlus_iff]
    intro x
    exact ((AdamsGrammar.allRelPlus_iff.mp hg₁_rel).1 x).toIndent
  have hg₁_split : g₁.SplitConcat := splitGrammar_splitConcat hg hg_rep hg_disj hg_atom
  have hg₂_aln : g₂.AlignFree := alignElimGrammar_alignFree g₁
  have hg₂_rel : g₂.AllRelPlus := alignElimGrammar_allRelPlus hg₁_rep hg₁_rel
  have hg₂_eq : ∀ t : SetRel ℕ ℕ, IsRelPlus t → ∀ (s : State T) (o : Option (State T)),
      Parse g g.start t s o ↔ Parse g₂ g₂.start t s o := by
    intro t ht s o
    rw [splitGrammar_start_iff hg hg_rep hg_disj hg_atom ht]
    exact alignElimGrammar_start_iff hg₁_rep hg₁_ind
      ((AdamsGrammar.allRelPlus_iff.mp hg₁_rel).2.toIndent) hg₁_split
  have hg₃_aln : g₃.AlignFree := posElimGrammarRelPlus_alignFree hg₂_aln
  have hg₃_pos : g₃.PosFree := posElimGrammarRelPlus_posFree g₂
  have hg₃_rel : g₃.AllRelPlus := posElimGrammarRelPlus_allRelPlus hg₂_rel
  have hg₃_ind : g₃.AllIndentRelPlus := by
    rw [AdamsGrammar.allIndentRelPlus_iff]
    intro y
    exact ((AdamsGrammar.allRelPlus_iff.mp hg₃_rel).1 y).toIndent
  refine ⟨hg₂_aln, hg₂_rel, hg₂_eq, hg₃_aln, hg₃_pos, hg₃_rel, hg₃_ind, ?_⟩
  intro w I o
  rw [hg₂_eq SetRel.id isRelPlus_id ⟨w, I, false⟩ o, posElimGrammar_start_iff hg₂_aln]
  exact posElimGrammarRelPlus_start_iff hg₂_rel

/-! ### Concrete non-degenerate joint-hypothesis witness (Haskell `do`-block grammar) -/

/-- A concrete, non-degenerate `PEG^>` grammar modelling a Haskell-style indented `do`-block
(`Block → do (Stmts^>)`, `Stmts → AStmt Stmts / !AStmt ε`, `AStmt → ¦stmt¦`) with 3 non-terminals
(`0 = Block`, `1 = Stmts`, `2 = AStmt`) and 2 terminals (`0 = do`, `1 = stmt`). -/
def doBlockGrammar : AdamsGrammar (Fin 3) (Fin 2) where
  prod
    | ⟨0, _⟩ => .seq (.term 0) (.indent gtRel (.nonterm 1))
    | ⟨1, _⟩ => .choice (.seq (.nonterm 2) (.nonterm 1)) (.seq (.not (.nonterm 2)) .eps)
    | ⟨2, _⟩ => .align (.term 1)
  start := .nonterm 0

private theorem doBlockGrammar_astmt_not_zero :
    ¬ Appr doBlockGrammar (.nonterm 2) .zero := by
  intro h0
  cases h0 with
  | nonterm h1 =>
    change Appr doBlockGrammar (.align (.term 1)) .zero at h1
    cases h1 with
    | align h2 => cases h2

private theorem doBlockGrammar_wf_of_repFree {e : Expr (Fin 3) (Fin 2)}
    (hwf : ∀ x : Fin 3, WF doBlockGrammar (.nonterm x))
    (hrep : e.RepFree) (hrel : e.AllRelPlus) :
    WF doBlockGrammar e := by
  induction hrep with
  | eps => exact .eps
  | term a => exact .term a
  | nonterm x => exact hwf x
  | seq _ _ ihp ihq =>
    cases hrel with | seq hp hq =>
    exact .seq (ihp hp) (fun _ ↦ ihq hq)
  | choice _ _ ihp ihq =>
    cases hrel with | choice hp hq =>
    exact .choice (ihp hp) (fun _ ↦ ihq hq)
  | not _ ihp =>
    cases hrel with | not hp =>
    exact .not (ihp hp)
  | indent _ _ ihp =>
    cases hrel with | indent hr hp =>
    exact .indent hr (ihp hp)
  | pos _ _ ihp =>
    cases hrel with | pos hs hp =>
    exact .pos hs (ihp hp)
  | align _ ihp =>
    cases hrel with | align hp =>
    exact .align (ihp hp)

private theorem subexpr_repFree_allRelPlus {N T : Type*} {p e : Expr N T}
    (hsub : p.Subexpr e) (hrep : e.RepFree) (hrel : e.AllRelPlus) :
    p.RepFree ∧ p.AllRelPlus := by
  induction hsub with
  | refl => exact ⟨hrep, hrel⟩
  | seq_left _ ih => cases hrep with | seq hp _ => cases hrel with | seq hrp _ => exact ih hp hrp
  | seq_right _ ih => cases hrep with | seq _ hq => cases hrel with | seq _ hrq => exact ih hq hrq
  | choice_left _ ih =>
    cases hrep with | choice hp _ => cases hrel with | choice hrp _ => exact ih hp hrp
  | choice_right _ ih =>
    cases hrep with | choice _ hq => cases hrel with | choice _ hrq => exact ih hq hrq
  | not_body _ ih => cases hrep with | not hp => cases hrel with | not hrp => exact ih hp hrp
  | star_body _ _ => cases hrep
  | indent_body _ ih =>
    cases hrep with | indent _ hp => cases hrel with | indent _ hrp => exact ih hp hrp
  | pos_body _ ih =>
    cases hrep with | pos _ hp => cases hrel with | pos _ hrp => exact ih hp hrp
  | align_body _ ih => cases hrep with | align hp => cases hrel with | align hrp => exact ih hp hrp

/-- `doBlockGrammar` is repetition-free. -/
theorem doBlockGrammar_repFree : doBlockGrammar.RepFree := by
  rw [AdamsGrammar.repFree_iff]
  refine ⟨fun x ↦ ?_, .nonterm 0⟩
  rcases x with ⟨_ | _ | _ | k, hk⟩
  · exact .seq (.term 0) (.indent gtRel (.nonterm 1))
  · exact .choice (.seq (.nonterm 2) (.nonterm 1)) (.seq (.not (.nonterm 2)) .eps)
  · exact .align (.term 1)
  · omega

/-- `doBlockGrammar` has all relations in `ℜ⁺(ℕ)`. -/
theorem doBlockGrammar_allRelPlus : doBlockGrammar.AllRelPlus := by
  rw [AdamsGrammar.allRelPlus_iff]
  refine ⟨fun x ↦ ?_, .nonterm 0⟩
  rcases x with ⟨_ | _ | _ | k, hk⟩
  · exact .seq (.term 0) (.indent isRelPlus_gtRel (.nonterm 1))
  · exact .choice (.seq (.nonterm 2) (.nonterm 1)) (.seq (.not (.nonterm 2)) .eps)
  · exact .align (.term 1)
  · omega

/-- `doBlockGrammar` is well-formed. -/
theorem doBlockGrammar_wellFormed : WellFormed doBlockGrammar := by
  have hwf2 : WF doBlockGrammar (.nonterm 2) :=
    .nonterm (.align (.term 1))
  have hwf1 : WF doBlockGrammar (.nonterm 1) :=
    .nonterm (.choice
      (.seq hwf2 (fun h0 ↦ absurd h0 doBlockGrammar_astmt_not_zero))
      (fun _ ↦ .seq (.not hwf2) (fun _ ↦ .eps)))
  have hwf0 : WF doBlockGrammar (.nonterm 0) :=
    .nonterm (.seq (.term 0) (fun _ ↦ .indent isRelPlus_gtRel hwf1))
  have hwf_all : ∀ x : Fin 3, WF doBlockGrammar (.nonterm x) := by
    intro x
    rcases x with ⟨_ | _ | _ | k, hk⟩
    · exact hwf0
    · exact hwf1
    · exact hwf2
    · omega
  have hrep := AdamsGrammar.repFree_iff.mp doBlockGrammar_repFree
  have hrel := AdamsGrammar.allRelPlus_iff.mp doBlockGrammar_allRelPlus
  simp only [wellFormed_iff, allSubexprWF_iff]
  refine ⟨fun x q hq ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨hqr, hql⟩ := subexpr_repFree_allRelPlus hq (hrep.1 x) (hrel.1 x)
    exact doBlockGrammar_wf_of_repFree hwf_all hqr hql
  · obtain ⟨hqr, hql⟩ := subexpr_repFree_allRelPlus hq hrep.2 hrel.2
    exact doBlockGrammar_wf_of_repFree hwf_all hqr hql

/-- `doBlockGrammar` has disjoint choices. -/
theorem doBlockGrammar_disjointChoices : doBlockGrammar.DisjointChoices := by
  rw [AdamsGrammar.disjointChoices_iff]
  refine ⟨fun x ↦ ?_, .nonterm 0⟩
  rcases x with ⟨_ | _ | _ | k, hk⟩
  · exact .seq (.term 0) (.indent gtRel (.nonterm 1))
  · refine .choice ?_ (.seq (.nonterm 2) (.nonterm 1)) (.seq (.not (.nonterm 2)) .eps)
    rw [isDisjointChoice_iff]
    intro t _ s s₁ s₂ h₁ h₂
    cases h₁ with | seq_succ hp₁ _ =>
    cases h₂ with | seq_succ hnot _ =>
    cases hnot with | not_succ hp₂ =>
    have hEq := parse_unique hp₁ hp₂
    cases hEq
  · exact .align (.term 1)
  · omega

/-- `doBlockGrammar` applies negations only to atoms. -/
theorem doBlockGrammar_atomsNegated : doBlockGrammar.AtomsNegated := by
  rw [AdamsGrammar.atomsNegated_iff]
  refine ⟨fun x ↦ ?_, .nonterm 0⟩
  rcases x with ⟨_ | _ | _ | k, hk⟩
  · exact .seq (.term 0) (.indent gtRel (.nonterm 1))
  · exact .choice (.seq (.nonterm 2) (.nonterm 1))
      (.seq (.not (.nonterm 2) (.nonterm 2)) .eps)
  · exact .align (.term 1)
  · omega

/-- Non-degenerate joint-hypothesis witness for the full alignment and position elimination
pipeline (`doBlockGrammar`):

1. `doBlockGrammar` jointly satisfies `WellFormed`, `RepFree`, `DisjointChoices`, and
   `AtomsNegated`.
2. On the multi-line aligned block `[(0, 1), (1, 3), (1, 3)]` (`do` at column 1 followed by two
   aligned `stmt`s at column 3), both `doBlockGrammar` and its fully eliminated alignment-free,
   position-free grammar `posElimGrammarRelPlus (alignElimGrammar (splitGrammar doBlockGrammar _))`
   parse the entire block to `some ⟨[], {1}, false⟩`.
3. On the misaligned input `[(0, 1), (1, 3), (1, 2)]`, the block stops before the column-2 token
   and does not consume the full input (`¬ Parse ... (some ⟨[], {1}, false⟩)`). -/
theorem intended_domain_witness :
    let g := doBlockGrammar
    let hwf := doBlockGrammar_wellFormed
    let g₃ := posElimGrammarRelPlus (alignElimGrammar (splitGrammar g hwf))
    WellFormed g ∧ g.RepFree ∧ g.DisjointChoices ∧ g.AtomsNegated ∧
    g₃.AlignFree ∧ g₃.PosFree ∧ g₃.AllRelPlus ∧
    Parse g g.start SetRel.id ⟨[(0, 1), (1, 3), (1, 3)], {1}, false⟩
      (some ⟨[], {1}, false⟩) ∧
    Parse g₃ g₃.start SetRel.id ⟨[(0, 1), (1, 3), (1, 3)], {1}, false⟩
      (some ⟨[], {1}, false⟩) ∧
    ¬ Parse g₃ g₃.start SetRel.id ⟨[(0, 1), (1, 3), (1, 2)], {1}, false⟩
      (some ⟨[], {1}, false⟩) := by
  dsimp only
  set g := doBlockGrammar
  set hwf := doBlockGrammar_wellFormed
  set g₃ := posElimGrammarRelPlus (alignElimGrammar (splitGrammar g hwf))
  have hpipe := full_alignment_and_position_elimination g hwf doBlockGrammar_repFree
    doBlockGrammar_disjointChoices doBlockGrammar_atomsNegated
  obtain ⟨_, _, _, hg₃_aln, hg₃_pos, hg₃_rel, _, hg₃_eq⟩ := hpipe
  have hdo : ∀ tl : List (Fin 2 × ℕ),
      Parse g (.term 0) SetRel.id ⟨(0, 1) :: tl, {1}, false⟩ (some ⟨tl, {1}, false⟩) := by
    intro tl
    refine .term_succ (termMatch_iff.mpr ⟨rfl, Or.inl ⟨rfl, ?_, ?_⟩⟩)
    · rw [SetRel.inv_id, SetRel.image_id]; exact Set.mem_singleton 1
    · rw [SetRel.image_id, Set.inter_self]
  have hgt13 : (3 : ℕ) ∈ gtRel.inv.image {1} :=
    SetRel.mem_image.mpr ⟨1, Set.mem_singleton 1, SetRel.mem_inv.mpr (mem_gtRel.mpr (by omega))⟩
  have h1gt3 : ({1} : Set ℕ) ∩ gtRel.image {3} = {1} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, SetRel.mem_image, mem_gtRel,
      exists_eq_left]
    omega
  have hastmt_succ : ∀ (I : Set ℕ) (tl : List (Fin 2 × ℕ)), 3 ∈ I →
      Parse g (.nonterm 2) SetRel.id ⟨(1, 3) :: tl, I, false⟩ (some ⟨tl, {3}, false⟩) := by
    intro I tl h3
    refine .nonterm (Parse.align_succ (b := false) (b' := false) ?_)
    exact .term_succ (termMatch_iff.mpr ⟨rfl, Or.inr ⟨rfl, h3, rfl⟩⟩)
  have hastmt_nil : ∀ I : Set ℕ,
      Parse g (.nonterm 2) SetRel.id ⟨[], I, false⟩ none := by
    intro I
    refine .nonterm (Parse.align_fail (b := false) ?_)
    refine .term_fail ?_
    rintro ⟨_, _, _, hm⟩
    have hw := (termMatch_iff.mp hm).1
    cases hw
  have hstmts_nil : Parse g (.nonterm 1) SetRel.id ⟨[], {3}, false⟩ (some ⟨[], {3}, false⟩) :=
    .nonterm (.choice_right (.seq_fail (hastmt_nil {3}))
      (.seq_succ (.not_succ (hastmt_nil {3})) (.eps _ _)))
  have hstmts_one : Parse g (.nonterm 1) SetRel.id ⟨[(1, 3)], {3}, false⟩
      (some ⟨[], {3}, false⟩) :=
    .nonterm (.choice_left (.seq_succ (hastmt_succ {3} [] (Set.mem_singleton 3)) hstmts_nil))
  have hstmts_two : Parse g (.nonterm 1) SetRel.id ⟨[(1, 3), (1, 3)], gtRel.inv.image {1}, false⟩
      (some ⟨[], {3}, false⟩) :=
    .nonterm (.choice_left (.seq_succ (hastmt_succ _ [(1, 3)] hgt13) hstmts_one))
  have hgood : Parse g g.start SetRel.id ⟨[(0, 1), (1, 3), (1, 3)], {1}, false⟩
      (some ⟨[], {1}, false⟩) := by
    refine .nonterm (.seq_succ (hdo [(1, 3), (1, 3)]) ?_)
    have hind := Parse.indent_succ (r := gtRel) hstmts_two
    rw [h1gt3] at hind
    exact hind
  have hmis_astmt : Parse g (.nonterm 2) SetRel.id ⟨[(1, 2)], {3}, false⟩ none := by
    refine .nonterm (Parse.align_fail (b := false) ?_)
    refine .term_fail ?_
    rintro ⟨i, _, _, hm⟩
    rcases termMatch_iff.mp hm with ⟨hw, ⟨hb, _⟩ | ⟨_, hi, _⟩⟩
    · cases hb
    · injection hw with hhd _
      injection hhd with _ hi2
      subst hi2
      have h23 : (2 : ℕ) = 3 := Set.mem_singleton_iff.mp hi
      omega
  have hmis_stmts_tail : Parse g (.nonterm 1) SetRel.id ⟨[(1, 2)], {3}, false⟩
      (some ⟨[(1, 2)], {3}, false⟩) :=
    .nonterm (.choice_right (.seq_fail hmis_astmt)
      (.seq_succ (.not_succ hmis_astmt) (.eps _ _)))
  have hmis_stmts : Parse g (.nonterm 1) SetRel.id ⟨[(1, 3), (1, 2)], gtRel.inv.image {1}, false⟩
      (some ⟨[(1, 2)], {3}, false⟩) :=
    .nonterm (.choice_left (.seq_succ (hastmt_succ _ [(1, 2)] hgt13) hmis_stmts_tail))
  have hmis_g : Parse g g.start SetRel.id ⟨[(0, 1), (1, 3), (1, 2)], {1}, false⟩
      (some ⟨[(1, 2)], {1}, false⟩) := by
    refine .nonterm (.seq_succ (hdo [(1, 3), (1, 2)]) ?_)
    have hind := Parse.indent_succ (r := gtRel) hmis_stmts
    rw [h1gt3] at hind
    exact hind
  have hbad : ¬ Parse g₃ g₃.start SetRel.id ⟨[(0, 1), (1, 3), (1, 2)], {1}, false⟩
      (some ⟨[], {1}, false⟩) := by
    intro hparse
    have hg_parse := (hg₃_eq [(0, 1), (1, 3), (1, 2)] {1} (some ⟨[], {1}, false⟩)).mpr hparse
    have hEq := parse_unique hmis_g hg_parse
    injection hEq with hs
    have hlist := congrArg State.input hs
    cases hlist
  exact ⟨hwf, doBlockGrammar_repFree, doBlockGrammar_disjointChoices, doBlockGrammar_atomsNegated,
    hg₃_aln, hg₃_pos, hg₃_rel, hgood,
    (hg₃_eq [(0, 1), (1, 3), (1, 3)] {1} (some ⟨[], {1}, false⟩)).mp hgood, hbad⟩

end Papers.arxiv_1706_06497

end
