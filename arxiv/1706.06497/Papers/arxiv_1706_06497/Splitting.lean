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

public import Papers.arxiv_1706_06497.WellFormed

/-!
# Splitting Transformation for Well-Formed `PEG^>` Grammars

Formalizes Section 3.2 of Härmel Nestra, *Alignment Elimination from Adams' Grammars*
(`arXiv:1706.06497`, `main.tex:1127-1237`):

* The well-founded recursion step `WFStep` showing every `WF g e` proof yields accessibility for
  defining `splitZero` (`g₀ : WF_G → ℰ_G`) independently of the derivation tree.
* The splitting maps `splitZero` (`g₀`) and `splitOne` (`g₁`), together with exact definitional
  equations matching `main.tex:1151-1175`, and the split grammar `splitGrammar` (`G'`).
* Theorem 3.3 (`trans:split:inv`, `main.tex:1198-1225`): the splitting invariant proved via
  induction on strict parsing derivations (`StrictParse`).
* Downstream corollaries establishing full grammar equivalence (`splitGrammar_start_iff`),
  zero- and positive-consumption separation (`splitZero_zeroConsuming`, `splitOne_posConsuming`),
  and the `SplitConcat` precondition required by alignment elimination (Section 3.3).
-/

public section

namespace Papers.arxiv_1706_06497

/-! ### Well-founded recursion for `g₀` and definitions of `g₀`, `g₁`, `G'`
(`main.tex:1144-1188`) -/

/-- Direct dependency relation for recursive calls of `splitZero` (`g₀`) on well-formed
expressions (`main.tex:1151-1183`). -/
inductive WFStep {N T : Type*} (g : AdamsGrammar N T) : Expr N T → Expr N T → Prop
  /-- Non-terminal `X` recurses to `d(X)`. -/
  | nonterm (x : N) : WFStep g (g.prod x) (.nonterm x)
  /-- Concatenation `p q` recurses to `p`. -/
  | seq_left (p q : Expr N T) : WFStep g p (.seq p q)
  /-- Concatenation `p q` recurses to `q` when `p ⇀ 0`. -/
  | seq_right {p q : Expr N T} : Appr g p .zero → WFStep g q (.seq p q)
  /-- Choice `p / q` recurses to `p`. -/
  | choice_left (p q : Expr N T) : WFStep g p (.choice p q)
  /-- Choice `p / q` recurses to `q` when `p ⇀ -1`. -/
  | choice_right {p q : Expr N T} : Appr g p .fail → WFStep g q (.choice p q)
  /-- Negation `!p` recurses to `p`. -/
  | not_body (p : Expr N T) : WFStep g p (.not p)
  /-- Repetition `p*` recurses to `p`. -/
  | star_body (p : Expr N T) : WFStep g p (.star p)
  /-- Indentation `p^r` recurses to `p`. -/
  | indent_body (r : SetRel ℕ ℕ) (p : Expr N T) : WFStep g p (.indent r p)
  /-- Token position `p_s` recurses to `p`. -/
  | pos_body (s : SetRel ℕ ℕ) (p : Expr N T) : WFStep g p (.pos s p)
  /-- Alignment `¦p¦` recurses to `p`. -/
  | align_body (p : Expr N T) : WFStep g p (.align p)

/-- Every well-formed expression is accessible under `WFStep g` (`main.tex:1177-1178`). -/
theorem WF.acc {N T : Type*} {g : AdamsGrammar N T} {e : Expr N T} (h : WF g e) :
    Acc (WFStep g) e := by
  induction h with
  | eps =>
    exact Acc.intro _ (fun _ hstep ↦ by cases hstep)
  | term _ =>
    exact Acc.intro _ (fun _ hstep ↦ by cases hstep)
  | nonterm _ ih =>
    exact Acc.intro _ (fun _ hstep ↦ by cases hstep; exact ih)
  | seq _ _ ihp ihq =>
    exact Acc.intro _ (fun _ hstep ↦ by
      cases hstep with
      | seq_left => exact ihp
      | seq_right hp0 => exact ihq hp0)
  | choice _ _ ihp ihq =>
    exact Acc.intro _ (fun _ hstep ↦ by
      cases hstep with
      | choice_left => exact ihp
      | choice_right hpf => exact ihq hpf)
  | not _ ih =>
    exact Acc.intro _ (fun _ hstep ↦ by cases hstep; exact ih)
  | star _ _ ih =>
    exact Acc.intro _ (fun _ hstep ↦ by cases hstep; exact ih)
  | indent _ _ ih =>
    exact Acc.intro _ (fun _ hstep ↦ by cases hstep; exact ih)
  | pos _ _ ih =>
    exact Acc.intro _ (fun _ hstep ↦ by cases hstep; exact ih)
  | align _ ih =>
    exact Acc.intro _ (fun _ hstep ↦ by cases hstep; exact ih)

/-- Value of `g₁` on atomic expressions (`main.tex:1153-1155, 1179-1182`):
`ε ↦ F`, `a ↦ a`, `X ↦ X` (returning `F` on non-atoms, which are never negated). -/
def splitOneAtom {N T : Type*} : Expr N T → Expr N T
  | .eps => failExpr
  | .term a => .term a
  | .nonterm x => .nonterm x
  | _ => failExpr

/-- Auxiliary worker for `splitZero` by `Acc` recursion on `WFStep g`. -/
private noncomputable def splitZeroAux {N T : Type*} (g : AdamsGrammar N T)
    (e : Expr N T) (hacc : Acc (WFStep g) e) : Expr N T :=
  Acc.recOn hacc fun e _ rec ↦
    match e with
    | .eps => .eps
    | .term _ => failExpr
    | .nonterm x => rec (g.prod x) (.nonterm x)
    | .seq p q =>
      @dite _ (Appr g p .zero) (Classical.propDecidable _)
        (fun hp0 ↦ .seq (rec p (.seq_left p q)) (rec q (.seq_right hp0)))
        (fun _ ↦ failExpr)
    | .choice p q =>
      @dite _ (Appr g p .fail) (Classical.propDecidable _)
        (fun hpf ↦ .choice (rec p (.choice_left p q)) (rec q (.choice_right hpf)))
        (fun _ ↦ rec p (.choice_left p q))
    | .not p => .not (.choice (splitOneAtom p) (rec p (.not_body p)))
    | .star _ => failExpr
    | .indent r p => .indent r (rec p (.indent_body r p))
    | .pos s p => .pos s (rec p (.pos_body s p))
    | .align p => .align (rec p (.align_body p))

/-- Zero-consuming splitting map `g₀ : WF_G → ℰ_G` (`main.tex:1148-1175`). -/
noncomputable def splitZero {N T : Type*} (g : AdamsGrammar N T)
    (e : Expr N T) (h : WF g e) : Expr N T :=
  splitZeroAux g e h.acc

/-- Helper unfolding `splitZeroAux` by one `Acc` step. -/
private theorem splitZeroAux_eq {N T : Type*} (g : AdamsGrammar N T)
    (e : Expr N T) (hacc : Acc (WFStep g) e) :
    splitZeroAux g e hacc =
      match e with
      | .eps => .eps
      | .term _ => failExpr
      | .nonterm x => splitZeroAux g (g.prod x) (Acc.inv hacc (.nonterm x))
      | .seq p q =>
        @dite _ (Appr g p .zero) (Classical.propDecidable _)
          (fun hp0 ↦ .seq (splitZeroAux g p (Acc.inv hacc (.seq_left p q)))
            (splitZeroAux g q (Acc.inv hacc (.seq_right hp0))))
          (fun _ ↦ failExpr)
      | .choice p q =>
        @dite _ (Appr g p .fail) (Classical.propDecidable _)
          (fun hpf ↦ .choice (splitZeroAux g p (Acc.inv hacc (.choice_left p q)))
            (splitZeroAux g q (Acc.inv hacc (.choice_right hpf))))
          (fun _ ↦ splitZeroAux g p (Acc.inv hacc (.choice_left p q)))
      | .not p => .not (.choice (splitOneAtom p) (splitZeroAux g p (Acc.inv hacc (.not_body p))))
      | .star _ => failExpr
      | .indent r p => .indent r (splitZeroAux g p (Acc.inv hacc (.indent_body r p)))
      | .pos s p => .pos s (splitZeroAux g p (Acc.inv hacc (.pos_body s p)))
      | .align p => .align (splitZeroAux g p (Acc.inv hacc (.align_body p))) := by
  cases hacc
  cases e <;> rfl

/-- Equation for `g₀(ε) = ε` (`main.tex:1153`). -/
@[simp]
theorem splitZero_eps {N T : Type*} (g : AdamsGrammar N T) (h : WF g .eps) :
    splitZero g .eps h = .eps := by
  rw [splitZero, splitZeroAux_eq]

/-- Equation for `g₀(a) = F` (`main.tex:1154`). -/
@[simp]
theorem splitZero_term {N T : Type*} (g : AdamsGrammar N T) (a : T) (h : WF g (.term a)) :
    splitZero g (.term a) h = failExpr := by
  rw [splitZero, splitZeroAux_eq]

/-- Equation for `g₀(X) = g₀(d(X))` (`main.tex:1155`). -/
theorem splitZero_nonterm {N T : Type*} (g : AdamsGrammar N T) (x : N)
    (h : WF g (.nonterm x)) (hx : WF g (g.prod x)) :
    splitZero g (.nonterm x) h = splitZero g (g.prod x) hx := by
  rw [splitZero, splitZeroAux_eq, splitZero]

/-- Equation for `g₀(p q) = g₀(p) g₀(q)` when `p ⇀ 0` (`main.tex:1158`). -/
theorem splitZero_seq_of_appr {N T : Type*} (g : AdamsGrammar N T) {p q : Expr N T}
    (h : WF g (.seq p q)) (hp : WF g p) (hq : WF g q) (hp0 : Appr g p .zero) :
    splitZero g (.seq p q) h = .seq (splitZero g p hp) (splitZero g q hq) := by
  rw [splitZero, splitZeroAux_eq]
  simp only [hp0, ↓reduceDIte, splitZero]

/-- Equation for `g₀(p q) = F` when `¬(p ⇀ 0)` (`main.tex:1159`). -/
theorem splitZero_seq_of_not_appr {N T : Type*} (g : AdamsGrammar N T) {p q : Expr N T}
    (h : WF g (.seq p q)) (hnp0 : ¬ Appr g p .zero) :
    splitZero g (.seq p q) h = failExpr := by
  rw [splitZero, splitZeroAux_eq]
  simp only [hnp0, ↓reduceDIte]

/-- Equation for `g₀(p / q) = g₀(p) / g₀(q)` when `p ⇀ -1` (`main.tex:1162`). -/
theorem splitZero_choice_of_appr {N T : Type*} (g : AdamsGrammar N T) {p q : Expr N T}
    (h : WF g (.choice p q)) (hp : WF g p) (hq : WF g q) (hpf : Appr g p .fail) :
    splitZero g (.choice p q) h = .choice (splitZero g p hp) (splitZero g q hq) := by
  rw [splitZero, splitZeroAux_eq]
  simp only [hpf, ↓reduceDIte, splitZero]

/-- Equation for `g₀(p / q) = g₀(p)` when `¬(p ⇀ -1)` (`main.tex:1163`). -/
theorem splitZero_choice_of_not_appr {N T : Type*} (g : AdamsGrammar N T) {p q : Expr N T}
    (h : WF g (.choice p q)) (hp : WF g p) (hnpf : ¬ Appr g p .fail) :
    splitZero g (.choice p q) h = splitZero g p hp := by
  rw [splitZero, splitZeroAux_eq]
  simp only [hnpf, ↓reduceDIte, splitZero]

/-- Equation for `g₀(!p) = !(g₁_atom(p) / g₀(p))` (`main.tex:1170`). -/
theorem splitZero_not {N T : Type*} (g : AdamsGrammar N T) {p : Expr N T}
    (h : WF g (.not p)) (hp : WF g p) :
    splitZero g (.not p) h = .not (.choice (splitOneAtom p) (splitZero g p hp)) := by
  rw [splitZero, splitZeroAux_eq, splitZero]

/-- Equation for `g₀(p^r) = (g₀(p))^r` (`main.tex:1171`). -/
theorem splitZero_indent {N T : Type*} (g : AdamsGrammar N T) {r : SetRel ℕ ℕ} {p : Expr N T}
    (h : WF g (.indent r p)) (hp : WF g p) :
    splitZero g (.indent r p) h = .indent r (splitZero g p hp) := by
  rw [splitZero, splitZeroAux_eq, splitZero]

/-- Equation for `g₀(p_s) = (g₀(p))_s` (`main.tex:1172`). -/
theorem splitZero_pos {N T : Type*} (g : AdamsGrammar N T) {s : SetRel ℕ ℕ} {p : Expr N T}
    (h : WF g (.pos s p)) (hp : WF g p) :
    splitZero g (.pos s p) h = .pos s (splitZero g p hp) := by
  rw [splitZero, splitZeroAux_eq, splitZero]

/-- Equation for `g₀(¦p¦) = ¦g₀(p)¦` (`main.tex:1173`). -/
theorem splitZero_align {N T : Type*} (g : AdamsGrammar N T) {p : Expr N T}
    (h : WF g (.align p)) (hp : WF g p) :
    splitZero g (.align p) h = .align (splitZero g p hp) := by
  rw [splitZero, splitZeroAux_eq, splitZero]

/-- Strictly consuming splitting map `g₁ : ℰ_G → ℰ_G` on expressions whose subexpressions are
well-formed (`main.tex:1148-1175`). -/
noncomputable def splitOne {N T : Type*} (g : AdamsGrammar N T) :
    (e : Expr N T) → AllSubexprWF g e → Expr N T
  | .eps, _ => failExpr
  | .term a, _ => .term a
  | .nonterm x, _ => .nonterm x
  | .seq p q, h =>
    let hp := h.subexpr (.seq_left (.refl p))
    let hq := h.subexpr (.seq_right (.refl q))
    .choice (.choice (.seq (splitOne g p hp) (splitOne g q hq))
      (.seq (splitOne g p hp) (splitZero g q hq.wf)))
      (.seq (splitZero g p hp.wf) (splitOne g q hq))
  | .choice p q, h => by
    classical
    let hp := h.subexpr (.choice_left (.refl p))
    let hq := h.subexpr (.choice_right (.refl q))
    exact if Appr g p .fail then .choice (splitOne g p hp) (splitOne g q hq) else splitOne g p hp
  | .not _, _ => failExpr
  | .star _, _ => failExpr
  | .indent r p, h => .indent r (splitOne g p (h.subexpr (.indent_body (.refl p))))
  | .pos s p, h => .pos s (splitOne g p (h.subexpr (.pos_body (.refl p))))
  | .align p, h => .align (splitOne g p (h.subexpr (.align_body (.refl p))))

/-- Equation for `g₁(ε) = F` (`main.tex:1153`). -/
@[simp]
theorem splitOne_eps {N T : Type*} (g : AdamsGrammar N T) (h : AllSubexprWF g .eps) :
    splitOne g .eps h = failExpr := by rfl

/-- Equation for `g₁(a) = a` (`main.tex:1154`). -/
@[simp]
theorem splitOne_term {N T : Type*} (g : AdamsGrammar N T) (a : T)
    (h : AllSubexprWF g (.term a)) :
    splitOne g (.term a) h = .term a := by rfl

/-- Equation for `g₁(X) = X` (`main.tex:1155`). -/
@[simp]
theorem splitOne_nonterm {N T : Type*} (g : AdamsGrammar N T) (x : N)
    (h : AllSubexprWF g (.nonterm x)) :
    splitOne g (.nonterm x) h = .nonterm x := by rfl

/-- Equation for `g₁(p q)` (`main.tex:1159`). -/
theorem splitOne_seq {N T : Type*} (g : AdamsGrammar N T) {p q : Expr N T}
    (h : AllSubexprWF g (.seq p q)) (hp : AllSubexprWF g p) (hq : AllSubexprWF g q) :
    splitOne g (.seq p q) h =
      .choice (.choice (.seq (splitOne g p hp) (splitOne g q hq))
        (.seq (splitOne g p hp) (splitZero g q hq.wf)))
        (.seq (splitZero g p hp.wf) (splitOne g q hq)) := by rfl

/-- Equation for `g₁(p / q) = g₁(p) / g₁(q)` when `p ⇀ -1` (`main.tex:1166`). -/
theorem splitOne_choice_of_appr {N T : Type*} (g : AdamsGrammar N T) {p q : Expr N T}
    (h : AllSubexprWF g (.choice p q)) (hp : AllSubexprWF g p) (hq : AllSubexprWF g q)
    (hpf : Appr g p .fail) :
    splitOne g (.choice p q) h = .choice (splitOne g p hp) (splitOne g q hq) := by
  change (@ite _ (Appr g p .fail) (Classical.propDecidable _) _ _) = _
  simp only [hpf, ↓reduceIte]

/-- Equation for `g₁(p / q) = g₁(p)` when `¬(p ⇀ -1)` (`main.tex:1167`). -/
theorem splitOne_choice_of_not_appr {N T : Type*} (g : AdamsGrammar N T) {p q : Expr N T}
    (h : AllSubexprWF g (.choice p q)) (hp : AllSubexprWF g p)
    (hnpf : ¬ Appr g p .fail) :
    splitOne g (.choice p q) h = splitOne g p hp := by
  change (@ite _ (Appr g p .fail) (Classical.propDecidable _) _ _) = _
  simp only [hnpf, ↓reduceIte]

/-- Equation for `g₁(!p) = F` (`main.tex:1170`). -/
@[simp]
theorem splitOne_not {N T : Type*} (g : AdamsGrammar N T) {p : Expr N T}
    (h : AllSubexprWF g (.not p)) :
    splitOne g (.not p) h = failExpr := by rfl

/-- Equation for `g₁(p^r) = (g₁(p))^r` (`main.tex:1171`). -/
theorem splitOne_indent {N T : Type*} (g : AdamsGrammar N T) {r : SetRel ℕ ℕ} {p : Expr N T}
    (h : AllSubexprWF g (.indent r p)) (hp : AllSubexprWF g p) :
    splitOne g (.indent r p) h = .indent r (splitOne g p hp) := by rfl

/-- Equation for `g₁(p_s) = (g₁(p))_s` (`main.tex:1172`). -/
theorem splitOne_pos {N T : Type*} (g : AdamsGrammar N T) {s : SetRel ℕ ℕ} {p : Expr N T}
    (h : AllSubexprWF g (.pos s p)) (hp : AllSubexprWF g p) :
    splitOne g (.pos s p) h = .pos s (splitOne g p hp) := by rfl

/-- Equation for `g₁(¦p¦) = ¦g₁(p)¦` (`main.tex:1173`). -/
theorem splitOne_align {N T : Type*} (g : AdamsGrammar N T) {p : Expr N T}
    (h : AllSubexprWF g (.align p)) (hp : AllSubexprWF g p) :
    splitOne g (.align p) h = .align (splitOne g p hp) := by rfl

/-- On atomic expressions, `splitOneAtom` agrees identically with `splitOne`
(`main.tex:1179-1182`). -/
theorem splitOneAtom_eq_splitOne {N T : Type*} (g : AdamsGrammar N T) {p : Expr N T}
    (ha : p.IsAtom) (hp : AllSubexprWF g p) :
    splitOneAtom p = splitOne g p hp := by
  cases ha <;> rfl

/-- On negated atomic expressions `!p`, `g₀(!p) = !(g₁(p) / g₀(p))` (`main.tex:1170`). -/
theorem splitZero_not_of_atom {N T : Type*} (g : AdamsGrammar N T) {p : Expr N T}
    (ha : p.IsAtom) (h : WF g (.not p)) (hp : AllSubexprWF g p) :
    splitZero g (.not p) h = .not (.choice (splitOne g p hp) (splitZero g p hp.wf)) := by
  rw [splitZero_not g h hp.wf, splitOneAtom_eq_splitOne g ha hp]

/-- The split grammar `G' = (N, T, d', s')` with `d'(X) = g₁(d(X))` and `s' = g₁(s) / g₀(s)`
(`main.tex:1185-1187`). -/
noncomputable def splitGrammar {N T : Type*} (g : AdamsGrammar N T) (hg : WellFormed g) :
    AdamsGrammar N T where
  prod x := splitOne g (g.prod x) ((wellFormed_iff.mp hg).1 x)
  start := .choice (splitOne g g.start (wellFormed_iff.mp hg).2)
    (splitZero g g.start (wellFormed_iff.mp hg).2.wf)

/-- Production equation of `splitGrammar`. -/
theorem splitGrammar_prod {N T : Type*} (g : AdamsGrammar N T) (hg : WellFormed g) (x : N) :
    (splitGrammar g hg).prod x = splitOne g (g.prod x) ((wellFormed_iff.mp hg).1 x) := by rfl

/-- Start expression equation of `splitGrammar`. -/
theorem splitGrammar_start {N T : Type*} (g : AdamsGrammar N T) (hg : WellFormed g) :
    (splitGrammar g hg).start =
      .choice (splitOne g g.start (wellFormed_iff.mp hg).2)
        (splitZero g g.start (wellFormed_iff.mp hg).2.wf) := by
  rfl

/-! ### Preservation of `RepFree` and `AllRelPlus` under splitting -/

/-- `splitZero` produces a repetition-free expression whenever `g` and `e` are repetition-free. -/
theorem splitZero_repFree {N T : Type*} {g : AdamsGrammar N T}
    (hg_rep : g.RepFree) {e : Expr N T} (he_rep : e.RepFree) (h : WF g e) :
    (splitZero g e h).RepFree := by
  induction h with
  | eps => rw [splitZero_eps]; exact .eps
  | term a => rw [splitZero_term]; exact failExpr_repFree
  | nonterm hprod ih =>
    rw [splitZero_nonterm g _ _ hprod]
    exact ih ((AdamsGrammar.repFree_iff.mp hg_rep).1 _)
  | @seq p q hp hq ihp ihq =>
    cases he_rep with
    | seq hrp hrq =>
      by_cases hp0 : Appr g p .zero
      · rw [splitZero_seq_of_appr g _ hp (hq hp0) hp0]
        exact .seq (ihp hrp) (ihq hp0 hrq)
      · rw [splitZero_seq_of_not_appr g _ hp0]
        exact failExpr_repFree
  | @choice p q hp hq ihp ihq =>
    cases he_rep with
    | choice hrp hrq =>
      by_cases hpf : Appr g p .fail
      · rw [splitZero_choice_of_appr g _ hp (hq hpf) hpf]
        exact .choice (ihp hrp) (ihq hpf hrq)
      · rw [splitZero_choice_of_not_appr g _ hp hpf]
        exact ihp hrp
  | @not p hp ihp =>
    cases he_rep with
    | not hrp =>
      rw [splitZero_not g _ hp]
      refine .not (.choice ?_ (ihp hrp))
      cases p <;> first | exact failExpr_repFree | exact .term _ | exact .nonterm _
  | star => cases he_rep
  | @indent r p _ hp ihp =>
    cases he_rep with
    | indent _ hrp =>
      rw [splitZero_indent g _ hp]
      exact .indent r (ihp hrp)
  | @pos s p _ hp ihp =>
    cases he_rep with
    | pos _ hrp =>
      rw [splitZero_pos g _ hp]
      exact .pos s (ihp hrp)
  | @align p hp ihp =>
    cases he_rep with
    | align hrp =>
      rw [splitZero_align g _ hp]
      exact .align (ihp hrp)

/-- `splitOne` produces a repetition-free expression whenever `g` and `e` are repetition-free. -/
theorem splitOne_repFree {N T : Type*} {g : AdamsGrammar N T}
    (hg_rep : g.RepFree) {e : Expr N T} (he_rep : e.RepFree) (h : AllSubexprWF g e) :
    (splitOne g e h).RepFree := by
  induction he_rep with
  | eps => rw [splitOne_eps]; exact failExpr_repFree
  | term a => rw [splitOne_term]; exact .term a
  | nonterm x => rw [splitOne_nonterm]; exact .nonterm x
  | @seq p q hrp hrq ihp ihq =>
    have hp := h.subexpr (.seq_left (.refl p))
    have hq := h.subexpr (.seq_right (.refl q))
    rw [splitOne_seq g h hp hq]
    exact .choice (.choice (.seq (ihp hp) (ihq hq))
      (.seq (ihp hp) (splitZero_repFree hg_rep hrq hq.wf)))
      (.seq (splitZero_repFree hg_rep hrp hp.wf) (ihq hq))
  | @choice p q _ _ ihp ihq =>
    have hp := h.subexpr (.choice_left (.refl p))
    have hq := h.subexpr (.choice_right (.refl q))
    by_cases hpf : Appr g p .fail
    · rw [splitOne_choice_of_appr g h hp hq hpf]
      exact .choice (ihp hp) (ihq hq)
    · rw [splitOne_choice_of_not_appr g h hp hpf]
      exact ihp hp
  | not => rw [splitOne_not]; exact failExpr_repFree
  | @indent r p _ ihp =>
    have hp := h.subexpr (.indent_body (.refl p))
    rw [splitOne_indent g h hp]
    exact .indent r (ihp hp)
  | @pos s p _ ihp =>
    have hp := h.subexpr (.pos_body (.refl p))
    rw [splitOne_pos g h hp]
    exact .pos s (ihp hp)
  | @align p _ ihp =>
    have hp := h.subexpr (.align_body (.refl p))
    rw [splitOne_align g h hp]
    exact .align (ihp hp)

/-- `splitGrammar` is repetition-free whenever `g` is repetition-free. -/
theorem splitGrammar_repFree {N T : Type*} {g : AdamsGrammar N T}
    (hg : WellFormed g) (hg_rep : g.RepFree) :
    (splitGrammar g hg).RepFree := by
  rw [AdamsGrammar.repFree_iff]
  refine ⟨fun x ↦ splitOne_repFree hg_rep ((AdamsGrammar.repFree_iff.mp hg_rep).1 x)
    ((wellFormed_iff.mp hg).1 x), ?_⟩
  rw [splitGrammar_start]
  exact .choice
    (splitOne_repFree hg_rep (AdamsGrammar.repFree_iff.mp hg_rep).2 (wellFormed_iff.mp hg).2)
    (splitZero_repFree hg_rep (AdamsGrammar.repFree_iff.mp hg_rep).2 (wellFormed_iff.mp hg).2.wf)

/-- `splitZero` preserves `AllRelPlus`. -/
theorem splitZero_allRelPlus {N T : Type*} {g : AdamsGrammar N T}
    {e : Expr N T} (h : WF g e) : (splitZero g e h).AllRelPlus := by
  induction h with
  | eps => rw [splitZero_eps]; exact .eps
  | term => rw [splitZero_term]; exact failExpr_allRelPlus
  | nonterm hprod ih =>
    rw [splitZero_nonterm g _ _ hprod]; exact ih
  | @seq p q hp hq ihp ihq =>
    by_cases hp0 : Appr g p .zero
    · rw [splitZero_seq_of_appr g _ hp (hq hp0) hp0]; exact .seq ihp (ihq hp0)
    · rw [splitZero_seq_of_not_appr g _ hp0]; exact failExpr_allRelPlus
  | @choice p q hp hq ihp ihq =>
    by_cases hpf : Appr g p .fail
    · rw [splitZero_choice_of_appr g _ hp (hq hpf) hpf]; exact .choice ihp (ihq hpf)
    · rw [splitZero_choice_of_not_appr g _ hp hpf]; exact ihp
  | @not p hp ihp =>
    rw [splitZero_not g _ hp]
    refine .not (.choice ?_ ihp)
    cases p <;> first | exact failExpr_allRelPlus | exact .term _ | exact .nonterm _
  | star =>
    rw [splitZero, splitZeroAux_eq]; exact failExpr_allRelPlus
  | @indent r p hr hp ihp =>
    rw [splitZero_indent g _ hp]; exact .indent hr ihp
  | @pos s p hs hp ihp =>
    rw [splitZero_pos g _ hp]; exact .pos hs ihp
  | @align p hp ihp =>
    rw [splitZero_align g _ hp]; exact .align ihp

/-- `splitOne` preserves `AllRelPlus`. -/
theorem splitOne_allRelPlus {N T : Type*} {g : AdamsGrammar N T}
    {e : Expr N T} (h : AllSubexprWF g e) : (splitOne g e h).AllRelPlus := by
  induction e with
  | eps => rw [splitOne_eps]; exact failExpr_allRelPlus
  | term a => rw [splitOne_term]; exact .term a
  | nonterm x => rw [splitOne_nonterm]; exact .nonterm x
  | seq p q ihp ihq =>
    have hp := h.subexpr (.seq_left (.refl p))
    have hq := h.subexpr (.seq_right (.refl q))
    rw [splitOne_seq g h hp hq]
    exact .choice (.choice (.seq (ihp hp) (ihq hq))
      (.seq (ihp hp) (splitZero_allRelPlus hq.wf)))
      (.seq (splitZero_allRelPlus hp.wf) (ihq hq))
  | choice p q ihp ihq =>
    have hp := h.subexpr (.choice_left (.refl p))
    have hq := h.subexpr (.choice_right (.refl q))
    by_cases hpf : Appr g p .fail
    · rw [splitOne_choice_of_appr g h hp hq hpf]; exact .choice (ihp hp) (ihq hq)
    · rw [splitOne_choice_of_not_appr g h hp hpf]; exact ihp hp
  | not => rw [splitOne_not]; exact failExpr_allRelPlus
  | star => exact failExpr_allRelPlus
  | indent r p ihp =>
    have hp := h.subexpr (.indent_body (.refl p))
    have hwf := h.wf
    cases hwf with
    | indent hr _ => rw [splitOne_indent g h hp]; exact .indent hr (ihp hp)
  | pos s p ihp =>
    have hp := h.subexpr (.pos_body (.refl p))
    have hwf := h.wf
    cases hwf with
    | pos hs _ => rw [splitOne_pos g h hp]; exact .pos hs (ihp hp)
  | align p ihp =>
    have hp := h.subexpr (.align_body (.refl p))
    rw [splitOne_align g h hp]; exact .align (ihp hp)

/-- `splitGrammar` has all indentation and position relations in `ℜ⁺(ℕ)`. -/
theorem splitGrammar_allRelPlus {N T : Type*} {g : AdamsGrammar N T} (hg : WellFormed g) :
    (splitGrammar g hg).AllRelPlus := by
  rw [AdamsGrammar.allRelPlus_iff]
  refine ⟨fun x ↦ splitOne_allRelPlus ((wellFormed_iff.mp hg).1 x), ?_⟩
  rw [splitGrammar_start]
  exact .choice (splitOne_allRelPlus (wellFormed_iff.mp hg).2)
    (splitZero_allRelPlus (wellFormed_iff.mp hg).2.wf)

/-! ### Theorem 3.3 (`trans:split:inv`, `main.tex:1198-1225`) -/

/-- Core induction for Theorem 3.3 on strict parsing derivations (`main.tex:1220-1225`). -/
private theorem strict_split_inv {N T : Type*} {g : AdamsGrammar N T}
    (hg : WellFormed g) (hg_rep : g.RepFree) (hg_disj : g.DisjointChoices)
    (hg_atom : g.AtomsNegated) {e : Expr N T} {t : SetRel ℕ ℕ} {s : State T}
    {o : Option (State T)} (h : StrictParse g e t s o)
    (he_wf : AllSubexprWF g e) (he_rep : e.RepFree) (he_disj : e.DisjointChoices g)
    (he_atom : e.AtomsNegated) (ht : IsRelPlus t) :
    (o = some s →
      Parse (splitGrammar g hg) (splitZero g e he_wf.wf) t s (some s) ∧
      Parse (splitGrammar g hg) (splitOne g e he_wf) t s none) ∧
    (∀ s', o = some s' → s' ≠ s →
      Parse (splitGrammar g hg) (splitZero g e he_wf.wf) t s none ∧
      Parse (splitGrammar g hg) (splitOne g e he_wf) t s (some s')) ∧
    (o = none →
      Parse (splitGrammar g hg) (splitZero g e he_wf.wf) t s none ∧
      Parse (splitGrammar g hg) (splitOne g e he_wf) t s none) := by
  have hgInd := hg.allIndentRelPlus
  induction h with
  | eps =>
    refine ⟨fun _ ↦ ?_, fun s' ho hne ↦ ?_, fun ho ↦ (by cases ho)⟩
    · rw [splitZero_eps, splitOne_eps]
      exact ⟨.eps _ _, parse_failExpr_iff.mpr rfl⟩
    · injection ho with hs
      exact False.elim (hne hs.symm)
  | @term_succ _ a s i w' I' hm =>
    refine ⟨fun ho ↦ ?_, fun s' ho _ ↦ ?_, fun ho ↦ (by cases ho)⟩
    · injection ho with hs
      rw [termMatch_iff] at hm
      have hlen := congrArg (fun st : State T ↦ st.input.length) hs
      dsimp only at hlen
      rw [hm.1] at hlen
      simp at hlen
    · injection ho with hs; subst hs
      rw [splitZero_term, splitOne_term]
      exact ⟨parse_failExpr_iff.mpr rfl, .term_succ hm⟩
  | term_fail hnf =>
    refine ⟨fun ho ↦ (by cases ho), fun _ ho _ ↦ (by cases ho), fun _ ↦ ?_⟩
    rw [splitZero_term, splitOne_term]
    exact ⟨parse_failExpr_iff.mpr rfl, .term_fail hnf⟩
  | @nonterm x _ _ _ _ ih =>
    have hprod_wf := (wellFormed_iff.mp hg).1 x
    have hprod_rep := (AdamsGrammar.repFree_iff.mp hg_rep).1 x
    have hprod_disj := (AdamsGrammar.disjointChoices_iff.mp hg_disj).1 x
    have hprod_atom := (AdamsGrammar.atomsNegated_iff.mp hg_atom).1 x
    obtain ⟨h0, h1, hf⟩ := ih hprod_wf hprod_rep hprod_disj hprod_atom ht
    rw [splitZero_nonterm g x he_wf.wf hprod_wf.wf, splitOne_nonterm]
    refine ⟨fun ho ↦ ⟨(h0 ho).1, .nonterm (by rw [splitGrammar_prod]; exact (h0 ho).2)⟩,
      fun s' ho hne ↦ ⟨(h1 s' ho hne).1,
        .nonterm (by rw [splitGrammar_prod]; exact (h1 s' ho hne).2)⟩,
      fun ho ↦ ⟨(hf ho).1, .nonterm (by rw [splitGrammar_prod]; exact (hf ho).2)⟩⟩
  | @seq_succ p q t s s₁ o hp hq ihp ihq =>
    have hep_wf := he_wf.subexpr (.seq_left (.refl p))
    have heq_wf := he_wf.subexpr (.seq_right (.refl q))
    cases he_rep with | seq hrp hrq =>
    cases he_disj with | seq hdp hdq =>
    cases he_atom with | seq hap haq =>
    obtain ⟨hp0, hp1, _⟩ := ihp hep_wf hrp hdp hap ht
    obtain ⟨hq0, hq1, hqf⟩ := ihq heq_wf hrq hdq haq ht
    have hle₁ := parse_le hp.toParse
    rw [splitOne_seq g he_wf hep_wf heq_wf]
    refine ⟨fun ho ↦ ?_, fun s₂ ho hne ↦ ?_, fun ho ↦ ?_⟩
    · -- Case 1: `o = some s`, so `s₁ = s` by antisymmetry
      subst ho
      have hle₂ := parse_le hq.toParse
      have hs₁ : s₁ = s := le_antisymm hle₁ hle₂
      subst hs₁
      have happr0 : Appr g p .zero :=
        (appr_sound hgInd hep_wf.allRelPlus.toIndent hp.toParse).1 rfl
      rw [splitZero_seq_of_appr g he_wf.wf hep_wf.wf heq_wf.wf happr0]
      obtain ⟨hpz, hpo⟩ := hp0 rfl
      obtain ⟨hqz, hqo⟩ := hq0 rfl
      exact ⟨.seq_succ hpz hqz,
        .choice_right (.choice_right (.seq_fail hpo) (.seq_fail hpo)) (.seq_succ hpz hqo)⟩
    · -- Case 2: `o = some s₂` with `s₂ ≠ s`
      subst ho
      by_cases hs₁ : s₁ = s
      · subst hs₁
        have happr0 : Appr g p .zero :=
          (appr_sound hgInd hep_wf.allRelPlus.toIndent hp.toParse).1 rfl
        rw [splitZero_seq_of_appr g he_wf.wf hep_wf.wf heq_wf.wf happr0]
        obtain ⟨hpz, hpo⟩ := hp0 rfl
        obtain ⟨hqz, hqo⟩ := hq1 s₂ rfl hne
        exact ⟨.seq_succ hpz hqz,
          .choice_right (.choice_right (.seq_fail hpo) (.seq_fail hpo)) (.seq_succ hpz hqo)⟩
      · obtain ⟨hpz, hpo⟩ := hp1 s₁ rfl hs₁
        have hzero_fail : Parse (splitGrammar g hg) (splitZero g (.seq p q) he_wf.wf) t s none := by
          by_cases happr0 : Appr g p .zero
          · rw [splitZero_seq_of_appr g he_wf.wf hep_wf.wf heq_wf.wf happr0]
            exact .seq_fail hpz
          · rw [splitZero_seq_of_not_appr g he_wf.wf happr0]
            exact parse_failExpr_iff.mpr rfl
        refine ⟨hzero_fail, ?_⟩
        by_cases hs₂ : s₂ = s₁
        · subst hs₂
          obtain ⟨hqz, hqo⟩ := hq0 rfl
          exact .choice_left (.choice_right (.seq_succ hpo hqo) (.seq_succ hpo hqz))
        · obtain ⟨_, hqo⟩ := hq1 s₂ rfl hs₂
          exact .choice_left (.choice_left (.seq_succ hpo hqo))
    · -- Case 3: `o = none`
      subst ho
      obtain ⟨hqz, hqo⟩ := hqf rfl
      by_cases hs₁ : s₁ = s
      · subst hs₁
        have happr0 : Appr g p .zero :=
          (appr_sound hgInd hep_wf.allRelPlus.toIndent hp.toParse).1 rfl
        rw [splitZero_seq_of_appr g he_wf.wf hep_wf.wf heq_wf.wf happr0]
        obtain ⟨hpz, hpo⟩ := hp0 rfl
        exact ⟨.seq_succ hpz hqz,
          .choice_right (.choice_right (.seq_fail hpo) (.seq_fail hpo)) (.seq_succ hpz hqo)⟩
      · obtain ⟨hpz, hpo⟩ := hp1 s₁ rfl hs₁
        have hzero_fail : Parse (splitGrammar g hg) (splitZero g (.seq p q) he_wf.wf) t s none := by
          by_cases happr0 : Appr g p .zero
          · rw [splitZero_seq_of_appr g he_wf.wf hep_wf.wf heq_wf.wf happr0]
            exact .seq_fail hpz
          · rw [splitZero_seq_of_not_appr g he_wf.wf happr0]
            exact parse_failExpr_iff.mpr rfl
        exact ⟨hzero_fail,
          .choice_right (.choice_right (.seq_succ hpo hqo) (.seq_succ hpo hqz)) (.seq_fail hpz)⟩
  | @seq_fail p q t s _ ihp =>
    have hep_wf := he_wf.subexpr (.seq_left (.refl p))
    have heq_wf := he_wf.subexpr (.seq_right (.refl q))
    cases he_rep with | seq hrp _ =>
    cases he_disj with | seq hdp _ =>
    cases he_atom with | seq hap _ =>
    obtain ⟨_, _, hpf⟩ := ihp hep_wf hrp hdp hap ht
    obtain ⟨hpz, hpo⟩ := hpf rfl
    refine ⟨fun ho ↦ (by cases ho), fun _ ho _ ↦ (by cases ho), fun _ ↦ ?_⟩
    rw [splitOne_seq g he_wf hep_wf heq_wf]
    have hzero_fail : Parse (splitGrammar g hg) (splitZero g (.seq p q) he_wf.wf) t s none := by
      by_cases happr0 : Appr g p .zero
      · rw [splitZero_seq_of_appr g he_wf.wf hep_wf.wf heq_wf.wf happr0]
        exact .seq_fail hpz
      · rw [splitZero_seq_of_not_appr g he_wf.wf happr0]
        exact parse_failExpr_iff.mpr rfl
    exact ⟨hzero_fail,
      .choice_right (.choice_right (.seq_fail hpo) (.seq_fail hpo)) (.seq_fail hpz)⟩
  | @choice_left_nofail p q t s s' _ hnf ihp =>
    have hep_wf := he_wf.subexpr (.choice_left (.refl p))
    cases he_rep with | choice hrp _ =>
    cases he_disj with | choice _ hdp _ =>
    cases he_atom with | choice hap _ =>
    obtain ⟨hp0, hp1, _⟩ := ihp hep_wf hrp hdp hap ht
    rw [splitZero_choice_of_not_appr g he_wf.wf hep_wf.wf hnf,
      splitOne_choice_of_not_appr g he_wf hep_wf hnf]
    exact ⟨hp0, hp1, fun ho ↦ (by cases ho)⟩
  | @choice_left_with p q t s s' o' hp hq ihp ihq =>
    have hep_wf := he_wf.subexpr (.choice_left (.refl p))
    have heq_wf := he_wf.subexpr (.choice_right (.refl q))
    cases he_rep with | choice hrp hrq =>
    cases he_disj with | choice hdisj hdp hdq =>
    cases he_atom with | choice hap haq =>
    obtain ⟨hp0, hp1, _⟩ := ihp hep_wf hrp hdp hap ht
    obtain ⟨_, _, hqf⟩ := ihq heq_wf hrq hdq haq ht
    have ho'_none : o' = none := by
      cases o' with
      | none => rfl
      | some s₂ =>
        exact False.elim (isDisjointChoice_iff.mp hdisj t ht s s' s₂ hp.toParse hq.toParse)
    obtain ⟨hqz, hqo⟩ := hqf ho'_none
    by_cases hpf : Appr g p .fail
    · rw [splitZero_choice_of_appr g he_wf.wf hep_wf.wf heq_wf.wf hpf,
        splitOne_choice_of_appr g he_wf hep_wf heq_wf hpf]
      refine ⟨fun ho ↦ ?_, fun s₂ ho hne ↦ ?_, fun ho ↦ (by cases ho)⟩
      · obtain ⟨hpz, hpo⟩ := hp0 ho
        exact ⟨.choice_left hpz, .choice_right hpo hqo⟩
      · obtain ⟨hpz, hpo⟩ := hp1 s₂ ho hne
        exact ⟨.choice_right hpz hqz, .choice_left hpo⟩
    · rw [splitZero_choice_of_not_appr g he_wf.wf hep_wf.wf hpf,
        splitOne_choice_of_not_appr g he_wf hep_wf hpf]
      exact ⟨hp0, hp1, fun ho ↦ (by cases ho)⟩
  | @choice_right p q t s o hp _ ihp ihq =>
    have hep_wf := he_wf.subexpr (.choice_left (.refl p))
    have heq_wf := he_wf.subexpr (.choice_right (.refl q))
    cases he_rep with | choice hrp hrq =>
    cases he_disj with | choice _ hdp hdq =>
    cases he_atom with | choice hap haq =>
    obtain ⟨_, _, hpf_ih⟩ := ihp hep_wf hrp hdp hap ht
    obtain ⟨hq0, hq1, hqf⟩ := ihq heq_wf hrq hdq haq ht
    have hpf : Appr g p .fail :=
      (appr_sound hgInd hep_wf.allRelPlus.toIndent hp.toParse).2.2 rfl
    obtain ⟨hpz, hpo⟩ := hpf_ih rfl
    rw [splitZero_choice_of_appr g he_wf.wf hep_wf.wf heq_wf.wf hpf,
      splitOne_choice_of_appr g he_wf hep_wf heq_wf hpf]
    exact ⟨fun ho ↦ ⟨.choice_right hpz (hq0 ho).1, .choice_right hpo (hq0 ho).2⟩,
      fun s' ho hne ↦ ⟨.choice_right hpz (hq1 s' ho hne).1, .choice_right hpo (hq1 s' ho hne).2⟩,
      fun ho ↦ ⟨.choice_right hpz (hqf ho).1, .choice_right hpo (hqf ho).2⟩⟩
  | @not_succ p t s _ ihp =>
    have hep_wf := he_wf.subexpr (.not_body (.refl p))
    cases he_rep with | not hrp =>
    cases he_disj with | not hdp =>
    cases he_atom with | not hatom hap =>
    obtain ⟨_, _, hpf⟩ := ihp hep_wf hrp hdp hap ht
    obtain ⟨hpz, hpo⟩ := hpf rfl
    rw [splitZero_not_of_atom g hatom he_wf.wf hep_wf, splitOne_not]
    refine ⟨fun _ ↦ ⟨.not_succ (.choice_right hpo hpz), parse_failExpr_iff.mpr rfl⟩,
      fun s' ho hne ↦ ?_, fun ho ↦ (by cases ho)⟩
    injection ho with hs
    exact False.elim (hne hs.symm)
  | @not_fail p t s s' _ ihp =>
    have hep_wf := he_wf.subexpr (.not_body (.refl p))
    cases he_rep with | not hrp =>
    cases he_disj with | not hdp =>
    cases he_atom with | not hatom hap =>
    obtain ⟨hp0, hp1, _⟩ := ihp hep_wf hrp hdp hap ht
    rw [splitZero_not_of_atom g hatom he_wf.wf hep_wf, splitOne_not]
    refine ⟨fun ho ↦ (by cases ho), fun _ ho _ ↦ (by cases ho), fun _ ↦ ⟨?_,
      parse_failExpr_iff.mpr rfl⟩⟩
    by_cases hs' : s' = s
    · subst hs'
      obtain ⟨hpz, hpo⟩ := hp0 rfl
      exact .not_fail (.choice_right hpo hpz)
    · obtain ⟨_, hpo⟩ := hp1 s' rfl hs'
      exact .not_fail (.choice_left hpo)
  | star_fail => cases he_rep
  | star_step => cases he_rep
  | @indent_succ r p t w w' I I' b b' hp ihp =>
    have hep_wf := he_wf.subexpr (.indent_body (.refl p))
    cases he_rep with | indent _ hrp =>
    cases he_disj with | indent _ hdp =>
    cases he_atom with | indent _ hap =>
    have hr : IsRelPlus r := by
      have hwf := he_wf.wf
      cases hwf with | indent hr _ => exact hr
    obtain ⟨hp0, hp1, _⟩ := ihp hep_wf hrp hdp hap ht
    rw [splitZero_indent g he_wf.wf hep_wf.wf, splitOne_indent g he_wf hep_wf]
    refine ⟨fun ho ↦ ?_, fun s' ho hne ↦ ?_, fun ho ↦ (by cases ho)⟩
    · injection ho with hs
      injection hs with hw _ _
      by_cases hinner : (⟨w', I', b'⟩ : State T) = ⟨w, r.inv.image I, b⟩
      · obtain ⟨hpz, hpo⟩ := hp0 (congrArg some hinner)
        have hstep := Parse.indent_succ (r := r) hpz
        rw [inter_image_inv_image_of_isRelPlus hr] at hstep
        exact ⟨hstep, .indent_fail hpo⟩
      · have hprog := (parse_progress_and_nonempty hgInd hep_wf.allRelPlus.toIndent
          hp.toParse).1 (Ne.symm hinner)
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
      obtain ⟨hpz, hpo⟩ := hp1 _ rfl hinner
      rw [← hs]
      exact ⟨.indent_fail hpz, .indent_succ hpo⟩
  | @indent_fail r p t w I b _ ihp =>
    have hep_wf := he_wf.subexpr (.indent_body (.refl p))
    cases he_rep with | indent _ hrp =>
    cases he_disj with | indent _ hdp =>
    cases he_atom with | indent _ hap =>
    obtain ⟨_, _, hpf⟩ := ihp hep_wf hrp hdp hap ht
    obtain ⟨hpz, hpo⟩ := hpf rfl
    rw [splitZero_indent g he_wf.wf hep_wf.wf, splitOne_indent g he_wf hep_wf]
    exact ⟨fun ho ↦ (by cases ho), fun _ ho _ ↦ (by cases ho),
      fun _ ↦ ⟨.indent_fail hpz, .indent_fail hpo⟩⟩
  | @pos r p t s o _ ihp =>
    have hep_wf := he_wf.subexpr (.pos_body (.refl p))
    cases he_rep with | pos _ hrp =>
    cases he_disj with | pos _ hdp =>
    cases he_atom with | pos _ hap =>
    have hr : IsRelPlus r := by
      have hwf := he_wf.wf
      cases hwf with | pos hr _ => exact hr
    obtain ⟨hp0, hp1, hpf⟩ := ihp hep_wf hrp hdp hap hr
    rw [splitZero_pos g he_wf.wf hep_wf.wf, splitOne_pos g he_wf hep_wf]
    exact ⟨fun ho ↦ ⟨.pos (hp0 ho).1, .pos (hp0 ho).2⟩,
      fun s' ho hne ↦ ⟨.pos (hp1 s' ho hne).1, .pos (hp1 s' ho hne).2⟩,
      fun ho ↦ ⟨.pos (hpf ho).1, .pos (hpf ho).2⟩⟩
  | @align_succ p t w w' I I' b b' hp ihp =>
    have hep_wf := he_wf.subexpr (.align_body (.refl p))
    cases he_rep with | align hrp =>
    cases he_disj with | align hdp =>
    cases he_atom with | align hap =>
    obtain ⟨hp0, hp1, _⟩ := ihp hep_wf hrp hdp hap ht
    rw [splitZero_align g he_wf.wf hep_wf.wf, splitOne_align g he_wf hep_wf]
    refine ⟨fun ho ↦ ?_, fun s' ho hne ↦ ?_, fun ho ↦ (by cases ho)⟩
    · injection ho with hs
      injection hs with hw _ _
      by_cases hinner : (⟨w', I', b'⟩ : State T) = ⟨w, I, true⟩
      · obtain ⟨hpz, hpo⟩ := hp0 (congrArg some hinner)
        have hstep := Parse.align_succ (b := b) hpz
        simp only [Bool.and_true] at hstep
        exact ⟨hstep, .align_fail hpo⟩
      · have hprog := (parse_progress_and_nonempty hgInd hep_wf.allRelPlus.toIndent
          hp.toParse).1 (Ne.symm hinner)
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
      obtain ⟨hpz, hpo⟩ := hp1 _ rfl hinner
      rw [← hs]
      exact ⟨.align_fail hpz, .align_succ hpo⟩
  | @align_fail p t w I b _ ihp =>
    have hep_wf := he_wf.subexpr (.align_body (.refl p))
    cases he_rep with | align hrp =>
    cases he_disj with | align hdp =>
    cases he_atom with | align hap =>
    obtain ⟨_, _, hpf⟩ := ihp hep_wf hrp hdp hap ht
    obtain ⟨hpz, hpo⟩ := hpf rfl
    rw [splitZero_align g he_wf.wf hep_wf.wf, splitOne_align g he_wf hep_wf]
    exact ⟨fun ho ↦ (by cases ho), fun _ ho _ ↦ (by cases ho),
      fun _ ↦ ⟨.align_fail hpz, .align_fail hpo⟩⟩

/-- **Theorem 3.3 (`trans:split:inv`, `main.tex:1198-1225`)**: Splitting invariant for a
well-formed, repetition-free `PEG^>` grammar `g` with disjoint choices and negations applied only
to atoms. For every repetition-free expression `e` with relations in `ℜ⁺(ℕ)`, disjoint choices,
and atomic negations, and every `t ∈ ℜ⁺(ℕ)` with `e, t ⊢_g s → o`:
1. If `o = ⊤(s)`, then `g₀(e), t ⊢_{g'} s → ⊤(s)` and `g₁(e), t ⊢_{g'} s → ⊥`.
2. If `o = ⊤(s')` with `s' ≠ s`, then `g₀(e), t ⊢_{g'} s → ⊥` and `g₁(e), t ⊢_{g'} s → ⊤(s')`.
3. If `o = ⊥`, then `g₀(e), t ⊢_{g'} s → ⊥` and `g₁(e), t ⊢_{g'} s → ⊥`. -/
theorem trans_split_inv {N T : Type*} {g : AdamsGrammar N T}
    (hg : WellFormed g) (hg_rep : g.RepFree) (hg_disj : g.DisjointChoices)
    (hg_atom : g.AtomsNegated) {e : Expr N T} (he_rep : e.RepFree) (he_rel : e.AllRelPlus)
    (he_disj : e.DisjointChoices g) (he_atom : e.AtomsNegated)
    {t : SetRel ℕ ℕ} (ht : IsRelPlus t) {s : State T} {o : Option (State T)}
    (h : Parse g e t s o) :
    let he_wf := hg.allSubexprWF_of_repFree he_rep he_rel
    (o = some s →
      Parse (splitGrammar g hg) (splitZero g e he_wf.wf) t s (some s) ∧
      Parse (splitGrammar g hg) (splitOne g e he_wf) t s none) ∧
    (∀ s', o = some s' → s' ≠ s →
      Parse (splitGrammar g hg) (splitZero g e he_wf.wf) t s none ∧
      Parse (splitGrammar g hg) (splitOne g e he_wf) t s (some s')) ∧
    (o = none →
      Parse (splitGrammar g hg) (splitZero g e he_wf.wf) t s none ∧
      Parse (splitGrammar g hg) (splitOne g e he_wf) t s none) := by
  have he_wf := hg.allSubexprWF_of_repFree he_rep he_rel
  have hstrict := strictParse_of_parse_of_wf hg he_wf ht h
  exact strict_split_inv hg hg_rep hg_disj hg_atom hstrict he_wf he_rep he_disj he_atom ht

/-! ### Grammar equivalence and `SplitConcat` corollaries for Section 3.3 -/

/-- Exact semantic equivalence of any qualifying expression `e` in `g` with `g₁(e) / g₀(e)` in
`splitGrammar g hg` (`main.tex:1188-1193`). -/
theorem splitGrammar_parse_iff {N T : Type*} {g : AdamsGrammar N T}
    (hg : WellFormed g) (hg_rep : g.RepFree) (hg_disj : g.DisjointChoices)
    (hg_atom : g.AtomsNegated) {e : Expr N T} (he_rep : e.RepFree) (he_rel : e.AllRelPlus)
    (he_disj : e.DisjointChoices g) (he_atom : e.AtomsNegated)
    {t : SetRel ℕ ℕ} (ht : IsRelPlus t) {s : State T} {o : Option (State T)} :
    Parse g e t s o ↔
      Parse (splitGrammar g hg)
        (.choice (splitOne g e (hg.allSubexprWF_of_repFree he_rep he_rel))
          (splitZero g e (hg.allSubexprWF_of_repFree he_rep he_rel).wf)) t s o := by
  have he_wf := hg.allSubexprWF_of_repFree he_rep he_rel
  have hfwd : ∀ o', Parse g e t s o' →
      Parse (splitGrammar g hg)
        (.choice (splitOne g e he_wf) (splitZero g e he_wf.wf)) t s o' := by
    intro o' hp
    obtain ⟨h0, h1, hf⟩ :=
      trans_split_inv hg hg_rep hg_disj hg_atom he_rep he_rel he_disj he_atom ht hp
    cases o' with
    | none =>
      obtain ⟨hz, h1f⟩ := hf rfl
      exact .choice_right h1f hz
    | some s' =>
      by_cases hs' : s' = s
      · subst hs'
        obtain ⟨hz, h1f⟩ := h0 rfl
        exact .choice_right h1f hz
      · obtain ⟨_, h1s⟩ := h1 s' rfl hs'
        exact .choice_left h1s
  constructor
  · exact hfwd o
  · intro hsplit
    obtain ⟨o', ho'⟩ := parse_terminates_of_wf hg he_wf ht s
    have hsplit' := hfwd o' ho'
    have hEq := parse_unique hsplit' hsplit
    rwa [← hEq]

/-- Equivalence of the start expressions of `g` and `splitGrammar g hg` (`main.tex:1185-1193`). -/
theorem splitGrammar_start_iff {N T : Type*} {g : AdamsGrammar N T}
    (hg : WellFormed g) (hg_rep : g.RepFree) (hg_disj : g.DisjointChoices)
    (hg_atom : g.AtomsNegated) {t : SetRel ℕ ℕ} (ht : IsRelPlus t) {s : State T}
    {o : Option (State T)} :
    Parse g g.start t s o ↔ Parse (splitGrammar g hg) (splitGrammar g hg).start t s o := by
  rw [splitGrammar_start]
  exact splitGrammar_parse_iff hg hg_rep hg_disj hg_atom
    (AdamsGrammar.repFree_iff.mp hg_rep).2 (AdamsGrammar.allRelPlus_iff.mp hg.allRelPlus).2
    (AdamsGrammar.disjointChoices_iff.mp hg_disj).2
    (AdamsGrammar.atomsNegated_iff.mp hg_atom).2 ht

/-- Every `g₀(e)` is zero-consuming in `splitGrammar g hg`. -/
theorem splitZero_zeroConsuming {N T : Type*} {g : AdamsGrammar N T}
    (hg : WellFormed g) (hg_rep : g.RepFree) (hg_disj : g.DisjointChoices)
    (hg_atom : g.AtomsNegated) {e : Expr N T} (he_rep : e.RepFree) (he_rel : e.AllRelPlus)
    (he_disj : e.DisjointChoices g) (he_atom : e.AtomsNegated) :
    ZeroConsuming (splitGrammar g hg)
      (splitZero g e (hg.allSubexprWF_of_repFree he_rep he_rel).wf) := by
  rw [zeroConsuming_iff]
  intro t ht s s' hparse
  have he_wf := hg.allSubexprWF_of_repFree he_rep he_rel
  obtain ⟨o, ho⟩ := parse_terminates_of_wf hg he_wf ht s
  obtain ⟨h0, h1, hf⟩ :=
    trans_split_inv hg hg_rep hg_disj hg_atom he_rep he_rel he_disj he_atom ht ho
  cases o with
  | none =>
    have hEq := parse_unique hparse (hf rfl).1
    cases hEq
  | some s'' =>
    by_cases hs'' : s'' = s
    · subst hs''
      have hEq := parse_unique hparse (h0 rfl).1
      injection hEq
    · have hEq := parse_unique hparse (h1 s'' rfl hs'').1
      cases hEq

/-- Every `g₁(e)` is strictly consuming in `splitGrammar g hg`. -/
theorem splitOne_posConsuming {N T : Type*} {g : AdamsGrammar N T}
    (hg : WellFormed g) (hg_rep : g.RepFree) (hg_disj : g.DisjointChoices)
    (hg_atom : g.AtomsNegated) {e : Expr N T} (he_rep : e.RepFree) (he_rel : e.AllRelPlus)
    (he_disj : e.DisjointChoices g) (he_atom : e.AtomsNegated) :
    PosConsuming (splitGrammar g hg)
      (splitOne g e (hg.allSubexprWF_of_repFree he_rep he_rel)) := by
  rw [posConsuming_iff]
  intro t ht s s' hparse
  have he_wf := hg.allSubexprWF_of_repFree he_rep he_rel
  obtain ⟨o, ho⟩ := parse_terminates_of_wf hg he_wf ht s
  obtain ⟨h0, h1, hf⟩ :=
    trans_split_inv hg hg_rep hg_disj hg_atom he_rep he_rel he_disj he_atom ht ho
  cases o with
  | none =>
    have hEq := parse_unique hparse (hf rfl).2
    cases hEq
  | some s'' =>
    by_cases hs'' : s'' = s
    · subst hs''
      have hEq := parse_unique hparse (h0 rfl).2
      cases hEq
    · have hEq := parse_unique hparse (h1 s'' rfl hs'').2
      injection hEq with hss'
      rwa [hss']

/-- `splitZero g e` has split concatenations in `splitGrammar g hg`. -/
theorem splitZero_splitConcat {N T : Type*} {g : AdamsGrammar N T}
    (hg : WellFormed g) (hg_rep : g.RepFree) (hg_disj : g.DisjointChoices)
    (hg_atom : g.AtomsNegated) {e : Expr N T} (he_rep : e.RepFree) (he_rel : e.AllRelPlus)
    (he_disj : e.DisjointChoices g) (he_atom : e.AtomsNegated) (h : WF g e) :
    (splitZero g e h).SplitConcat (splitGrammar g hg) := by
  induction h with
  | eps => rw [splitZero_eps]; exact .eps
  | term => rw [splitZero_term]; exact failExpr_splitConcat _
  | @nonterm x hprod ih =>
    rw [splitZero_nonterm g x _ hprod]
    exact ih ((AdamsGrammar.repFree_iff.mp hg_rep).1 x)
      ((AdamsGrammar.allRelPlus_iff.mp hg.allRelPlus).1 x)
      ((AdamsGrammar.disjointChoices_iff.mp hg_disj).1 x)
      ((AdamsGrammar.atomsNegated_iff.mp hg_atom).1 x)
  | @seq p q hp hq ihp ihq =>
    cases he_rep with | seq hrp hrq =>
    cases he_rel with | seq hrlp hrlq =>
    cases he_disj with | seq hdp hdq =>
    cases he_atom with | seq hap haq =>
    by_cases hp0 : Appr g p .zero
    · rw [splitZero_seq_of_appr g _ hp (hq hp0) hp0]
      exact .seq (Or.inl (splitZero_zeroConsuming hg hg_rep hg_disj hg_atom hrp hrlp hdp hap))
        (ihp hrp hrlp hdp hap) (ihq hp0 hrq hrlq hdq haq)
    · rw [splitZero_seq_of_not_appr g _ hp0]
      exact failExpr_splitConcat _
  | @choice p q hp hq ihp ihq =>
    cases he_rep with | choice hrp hrq =>
    cases he_rel with | choice hrlp hrlq =>
    cases he_disj with | choice _ hdp hdq =>
    cases he_atom with | choice hap haq =>
    by_cases hpf : Appr g p .fail
    · rw [splitZero_choice_of_appr g _ hp (hq hpf) hpf]
      exact .choice (ihp hrp hrlp hdp hap) (ihq hpf hrq hrlq hdq haq)
    · rw [splitZero_choice_of_not_appr g _ hp hpf]
      exact ihp hrp hrlp hdp hap
  | @not p hp ihp =>
    cases he_rep with | not hrp =>
    cases he_rel with | not hrlp =>
    cases he_disj with | not hdp =>
    cases he_atom with | not _ hap =>
    rw [splitZero_not g _ hp]
    refine .not (.choice ?_ (ihp hrp hrlp hdp hap))
    cases p <;> first | exact failExpr_splitConcat _ | exact .term _ | exact .nonterm _
  | star => cases he_rep
  | @indent r p _ hp ihp =>
    cases he_rep with | indent _ hrp =>
    cases he_rel with | indent _ hrlp =>
    cases he_disj with | indent _ hdp =>
    cases he_atom with | indent _ hap =>
    rw [splitZero_indent g _ hp]
    exact .indent r (ihp hrp hrlp hdp hap)
  | @pos s p _ hp ihp =>
    cases he_rep with | pos _ hrp =>
    cases he_rel with | pos _ hrlp =>
    cases he_disj with | pos _ hdp =>
    cases he_atom with | pos _ hap =>
    rw [splitZero_pos g _ hp]
    exact .pos s (ihp hrp hrlp hdp hap)
  | @align p hp ihp =>
    cases he_rep with | align hrp =>
    cases he_rel with | align hrlp =>
    cases he_disj with | align hdp =>
    cases he_atom with | align hap =>
    rw [splitZero_align g _ hp]
    exact .align (ihp hrp hrlp hdp hap)

/-- `splitOne g e` has split concatenations in `splitGrammar g hg`. -/
theorem splitOne_splitConcat {N T : Type*} {g : AdamsGrammar N T}
    (hg : WellFormed g) (hg_rep : g.RepFree) (hg_disj : g.DisjointChoices)
    (hg_atom : g.AtomsNegated) {e : Expr N T} (he_rep : e.RepFree) (he_rel : e.AllRelPlus)
    (he_disj : e.DisjointChoices g) (he_atom : e.AtomsNegated) (h : AllSubexprWF g e) :
    (splitOne g e h).SplitConcat (splitGrammar g hg) := by
  induction he_rep with
  | eps => rw [splitOne_eps]; exact failExpr_splitConcat _
  | term a => rw [splitOne_term]; exact .term a
  | nonterm x => rw [splitOne_nonterm]; exact .nonterm x
  | @seq p q hrp hrq ihp ihq =>
    cases he_rel with | seq hrlp hrlq =>
    cases he_disj with | seq hdp hdq =>
    cases he_atom with | seq hap haq =>
    have hp := h.subexpr (.seq_left (.refl p))
    have hq := h.subexpr (.seq_right (.refl q))
    rw [splitOne_seq g h hp hq]
    have hp0 := splitZero_zeroConsuming hg hg_rep hg_disj hg_atom hrp hrlp hdp hap
    have hp1 := splitOne_posConsuming hg hg_rep hg_disj hg_atom hrp hrlp hdp hap
    have hsp1 := ihp hrlp hdp hap hp
    have hsq1 := ihq hrlq hdq haq hq
    have hsp0 := splitZero_splitConcat hg hg_rep hg_disj hg_atom hrp hrlp hdp hap hp.wf
    have hsq0 := splitZero_splitConcat hg hg_rep hg_disj hg_atom hrq hrlq hdq haq hq.wf
    exact .choice (.choice (.seq (Or.inr hp1) hsp1 hsq1) (.seq (Or.inr hp1) hsp1 hsq0))
      (.seq (Or.inl hp0) hsp0 hsq1)
  | @choice p q _ _ ihp ihq =>
    cases he_rel with | choice hrlp hrlq =>
    cases he_disj with | choice _ hdp hdq =>
    cases he_atom with | choice hap haq =>
    have hp := h.subexpr (.choice_left (.refl p))
    have hq := h.subexpr (.choice_right (.refl q))
    by_cases hpf : Appr g p .fail
    · rw [splitOne_choice_of_appr g h hp hq hpf]
      exact .choice (ihp hrlp hdp hap hp) (ihq hrlq hdq haq hq)
    · rw [splitOne_choice_of_not_appr g h hp hpf]
      exact ihp hrlp hdp hap hp
  | not => rw [splitOne_not]; exact failExpr_splitConcat _
  | @indent r p _ ihp =>
    cases he_rel with | indent _ hrlp =>
    cases he_disj with | indent _ hdp =>
    cases he_atom with | indent _ hap =>
    have hp := h.subexpr (.indent_body (.refl p))
    rw [splitOne_indent g h hp]
    exact .indent r (ihp hrlp hdp hap hp)
  | @pos s p _ ihp =>
    cases he_rel with | pos _ hrlp =>
    cases he_disj with | pos _ hdp =>
    cases he_atom with | pos _ hap =>
    have hp := h.subexpr (.pos_body (.refl p))
    rw [splitOne_pos g h hp]
    exact .pos s (ihp hrlp hdp hap hp)
  | @align p _ ihp =>
    cases he_rel with | align hrlp =>
    cases he_disj with | align hdp =>
    cases he_atom with | align hap =>
    have hp := h.subexpr (.align_body (.refl p))
    rw [splitOne_align g h hp]
    exact .align (ihp hrlp hdp hap hp)

/-- The split grammar `splitGrammar g hg` satisfies `SplitConcat` (every concatenation's left
operand is either zero-consuming or strictly consuming), preparing it for alignment elimination
(Section 3.3). -/
theorem splitGrammar_splitConcat {N T : Type*} {g : AdamsGrammar N T}
    (hg : WellFormed g) (hg_rep : g.RepFree) (hg_disj : g.DisjointChoices)
    (hg_atom : g.AtomsNegated) :
    (splitGrammar g hg).SplitConcat := by
  rw [AdamsGrammar.splitConcat_iff]
  refine ⟨fun x ↦ splitOne_splitConcat hg hg_rep hg_disj hg_atom
    ((AdamsGrammar.repFree_iff.mp hg_rep).1 x)
    ((AdamsGrammar.allRelPlus_iff.mp hg.allRelPlus).1 x)
    ((AdamsGrammar.disjointChoices_iff.mp hg_disj).1 x)
    ((AdamsGrammar.atomsNegated_iff.mp hg_atom).1 x) ((wellFormed_iff.mp hg).1 x), ?_⟩
  rw [splitGrammar_start]
  exact .choice
    (splitOne_splitConcat hg hg_rep hg_disj hg_atom
      (AdamsGrammar.repFree_iff.mp hg_rep).2 (AdamsGrammar.allRelPlus_iff.mp hg.allRelPlus).2
      (AdamsGrammar.disjointChoices_iff.mp hg_disj).2
      (AdamsGrammar.atomsNegated_iff.mp hg_atom).2 (wellFormed_iff.mp hg).2)
    (splitZero_splitConcat hg hg_rep hg_disj hg_atom
      (AdamsGrammar.repFree_iff.mp hg_rep).2 (AdamsGrammar.allRelPlus_iff.mp hg.allRelPlus).2
      (AdamsGrammar.disjointChoices_iff.mp hg_disj).2
      (AdamsGrammar.atomsNegated_iff.mp hg_atom).2 (wellFormed_iff.mp hg).2.wf)

end Papers.arxiv_1706_06497

end
