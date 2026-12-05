module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans van Ditmarsch, Tim French,
   "Quantifying over Boolean announcements", arXiv:1712.05310, https://arxiv.org/abs/1712.05310,
   DOI: https://doi.org/10.46298/lmcs-18(1:20)2022. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Lattice.Image
public import PaperLib.Logic.Modal.EpistemicKripke

/-!
# Syntax of Boolean Arbitrary Public Announcement Logic (BAPAL)

This module formalizes Section 2.1 (Syntax) of Hans van Ditmarsch and Tim French,
*Quantifying over boolean announcements* (`arXiv:1712.05310`, `3bapal.tex` lines 366–384):
the full logical language (`Formula`), its propositional boolean fragment (`BoolFormula`), the
recalled multi-agent epistemic fragment (`EpistemicFormula`), syntactic fragment predicates
(`IsPropositional`, `IsEpistemic`, `IsBoxFree`), syntactic measures (`varSet`, `vars`, `modalDepth`,
`quantDepth`, `size`), and atom renaming and substitution (`mapAtom`, `bindAtom`, `substAtom`).
Arbitrary announcement normal form (`AanfFormula`) and necessity/possibility forms (`NecForm`,
`PosForm`) are formalized in `Papers.arxiv_1712_05310.NormalForms`.

## Main definitions

* `Papers.arxiv_1712_05310.Formula`: formulas of BAPAL over agent type `A` and atom type `P`.
* `Papers.arxiv_1712_05310.BoolFormula`: purely propositional boolean formulas over `P`.
* `Papers.arxiv_1712_05310.EpistemicFormula`: 1-to-1 recall of `PaperLib.EpistemicFormula`.
* `Papers.arxiv_1712_05310.Formula.IsPropositional`, `IsEpistemic`, `IsBoxFree`: syntactic
  fragments `\langpl`, `\langel`, and the `□`-free fragment.
-/

public section

namespace Papers.arxiv_1712_05310

open PaperLib

universe u v w

/-- Recall of multi-agent epistemic formulas (`\langel`) from `PaperLib.EpistemicFormula`. -/
abbrev EpistemicFormula (A : Type u) (P : Type v) : Type (max u v) :=
  PaperLib.EpistemicFormula A P

/-- Formulas of boolean arbitrary public announcement logic (`\langbapal`, `3bapal.tex:367-370`)
over agents `A` and propositional atoms `P`. -/
inductive Formula (A : Type u) (P : Type v) : Type (max u v)
  | atom (p : P)
  | neg (φ : Formula A P)
  | and (φ ψ : Formula A P)
  | know (a : A) (φ : Formula A P)
  | ann (φ ψ : Formula A P)
  | box (φ : Formula A P)
  deriving DecidableEq

namespace Formula

section Derived

variable {A : Type u} {P : Type v}

instance instInhabited [Inhabited P] : Inhabited (Formula A P) :=
  ⟨.atom default⟩

/-- Material implication `φ → ψ`, defined by abbreviation as `¬(φ ∧ ¬ψ)`. -/
@[expose]
def imp (φ ψ : Formula A P) : Formula A P := (φ.and ψ.neg).neg

/-- Disjunction `φ ∨ ψ`, defined by abbreviation as `¬(¬φ ∧ ¬ψ)`. -/
@[expose]
def or (φ ψ : Formula A P) : Formula A P := (φ.neg.and ψ.neg).neg

/-- Biconditional `φ ↔ ψ`, defined by abbreviation as `(φ → ψ) ∧ (ψ → φ)`. -/
@[expose]
def iff (φ ψ : Formula A P) : Formula A P := (φ.imp ψ).and (ψ.imp φ)

/-- Dual epistemic possibility modality `K̂_a φ := ¬K_a ¬φ` (`3bapal.tex:371`). -/
@[expose]
def hatK (a : A) (φ : Formula A P) : Formula A P := (know a φ.neg).neg

/-- Dual public announcement modality `⟨φ⟩ψ := ¬[φ]¬ψ` (`3bapal.tex:371`). -/
@[expose]
def diaAnn (φ ψ : Formula A P) : Formula A P := (ann φ ψ.neg).neg

/-- Dual arbitrary boolean announcement modality `◇φ := ¬□¬φ` (`3bapal.tex:371`). -/
@[expose]
def dia (φ : Formula A P) : Formula A P := (box φ.neg).neg

/-- Canonical tautology `⊤` built from a chosen atom `p : P`, defined as `p → p`. -/
@[expose]
def topOf (p : P) : Formula A P := (atom p).imp (atom p)

/-- Canonical falsum `⊥` built from a chosen atom `p : P`, defined as `¬⊤`. -/
@[expose]
def botOf (p : P) : Formula A P := (topOf p).neg

/-- Canonical tautology `⊤` using `[Inhabited P]`. -/
@[expose]
def top [Inhabited P] : Formula A P := topOf default

/-- Canonical falsum `⊥` using `[Inhabited P]`. -/
@[expose]
def bot [Inhabited P] : Formula A P := botOf default

end Derived

end Formula

/-- Purely propositional (boolean) formulas (`\langpl`, `3bapal.tex:373`) over atoms `P`. -/
inductive BoolFormula (P : Type v) : Type v
  | atom (p : P)
  | neg (φ : BoolFormula P)
  | and (φ ψ : BoolFormula P)
  deriving DecidableEq

namespace BoolFormula

section Basic

variable {A : Type u} {P : Type v} {Q : Type w}

instance instInhabited [Inhabited P] : Inhabited (BoolFormula P) :=
  ⟨.atom default⟩

/-- Material implication on boolean formulas. -/
@[expose]
def imp (φ ψ : BoolFormula P) : BoolFormula P := (φ.and ψ.neg).neg

/-- Disjunction on boolean formulas. -/
@[expose]
def or (φ ψ : BoolFormula P) : BoolFormula P := (φ.neg.and ψ.neg).neg

/-- Tautology `⊤` in boolean formulas built from `p : P`. -/
@[expose]
def topOf (p : P) : BoolFormula P := (atom p).imp (atom p)

/-- Falsum `⊥` in boolean formulas built from `p : P`. -/
@[expose]
def botOf (p : P) : BoolFormula P := (topOf p).neg

/-- Embed a boolean formula into `Formula A P`. -/
@[expose, simp]
def toFormula : BoolFormula P → Formula A P
  | .atom p => .atom p
  | .neg φ => φ.toFormula.neg
  | .and φ ψ => φ.toFormula.and ψ.toFormula

/-- Truth evaluation of a boolean formula under an atom truth assignment `v : P → Prop`. -/
@[expose, simp]
def eval (v : P → Prop) : BoolFormula P → Prop
  | .atom p => v p
  | .neg φ => ¬ φ.eval v
  | .and φ ψ => φ.eval v ∧ ψ.eval v

/-- Set of propositional atoms occurring in a boolean formula. -/
@[expose, simp]
def varSet : BoolFormula P → Set P
  | .atom p => {p}
  | .neg φ => φ.varSet
  | .and φ ψ => φ.varSet ∪ ψ.varSet

/-- Finite set of propositional atoms occurring in a boolean formula. -/
@[expose, simp]
def vars [DecidableEq P] : BoolFormula P → Finset P
  | .atom p => {p}
  | .neg φ => φ.vars
  | .and φ ψ => φ.vars ∪ ψ.vars

/-- Rename atoms in a boolean formula along `f : P → Q`. -/
@[expose, simp]
def mapAtom (f : P → Q) : BoolFormula P → BoolFormula Q
  | .atom p => .atom (f p)
  | .neg φ => (φ.mapAtom f).neg
  | .and φ ψ => (φ.mapAtom f).and (ψ.mapAtom f)

/-- Monadic substitution of boolean formulas for atoms along `f : P → BoolFormula Q`. -/
@[expose, simp]
def bindAtom (f : P → BoolFormula Q) : BoolFormula P → BoolFormula Q
  | .atom p => f p
  | .neg φ => (φ.bindAtom f).neg
  | .and φ ψ => (φ.bindAtom f).and (ψ.bindAtom f)

/-- Conjunction of a list of boolean formulas, returning `topOf p₀` on the empty list. -/
def conjList (p₀ : P) : List (BoolFormula P) → BoolFormula P
  | [] => topOf p₀
  | [φ] => φ
  | φ :: ψ :: l => φ.and (conjList p₀ (ψ :: l))

/-- Disjunction of a list of boolean formulas, returning `botOf p₀` on the empty list. -/
def disjList (p₀ : P) : List (BoolFormula P) → BoolFormula P
  | [] => botOf p₀
  | [φ] => φ
  | φ :: ψ :: l => φ.or (disjList p₀ (ψ :: l))

@[simp]
lemma toFormula_imp (φ ψ : BoolFormula P) :
    (φ.imp ψ).toFormula = (φ.toFormula : Formula A P).imp ψ.toFormula := by rfl

@[simp]
lemma toFormula_or (φ ψ : BoolFormula P) :
    (φ.or ψ).toFormula = (φ.toFormula : Formula A P).or ψ.toFormula := by rfl

@[simp]
lemma toFormula_topOf (p : P) :
    (BoolFormula.topOf p).toFormula = (Formula.topOf p : Formula A P) := by rfl

@[simp]
lemma toFormula_botOf (p : P) :
    (BoolFormula.botOf p).toFormula = (Formula.botOf p : Formula A P) := by rfl

/-- `BoolFormula.toFormula` is injective. -/
lemma toFormula_injective : Function.Injective (toFormula (A := A) (P := P)) := by
  intro φ ψ h
  induction φ generalizing ψ with
  | atom p => cases ψ <;> simp_all
  | neg _ ih =>
    cases ψ with
    | neg ψ =>
      simp only [toFormula, Formula.neg.injEq] at h
      exact congrArg BoolFormula.neg (ih h)
    | _ => cases h
  | and _ _ ih₁ ih₂ =>
    cases ψ with
    | and ψ₁ ψ₂ =>
      simp only [toFormula, Formula.and.injEq] at h
      exact congrArg₂ BoolFormula.and (ih₁ h.1) (ih₂ h.2)
    | _ => cases h

@[simp]
lemma eval_imp (v : P → Prop) (φ ψ : BoolFormula P) :
    (φ.imp ψ).eval v ↔ (φ.eval v → ψ.eval v) := by simp [imp]

@[simp]
lemma eval_or (v : P → Prop) (φ ψ : BoolFormula P) :
    (φ.or ψ).eval v ↔ φ.eval v ∨ ψ.eval v := by
  simp only [or, eval]
  tauto

@[simp]
lemma eval_topOf (v : P → Prop) (p : P) : (BoolFormula.topOf p).eval v := by simp [topOf]

@[simp]
lemma eval_botOf (v : P → Prop) (p : P) : ¬ (BoolFormula.botOf p).eval v := by simp [botOf]

@[simp]
lemma varSet_topOf (p : P) : (BoolFormula.topOf p).varSet = {p} := by simp [topOf, imp]

@[simp]
lemma varSet_botOf (p : P) : (BoolFormula.botOf p).varSet = {p} := by simp [botOf]

@[simp]
lemma vars_topOf [DecidableEq P] (p : P) : (BoolFormula.topOf p).vars = {p} := by
  simp [topOf, imp]

@[simp]
lemma vars_botOf [DecidableEq P] (p : P) : (BoolFormula.botOf p).vars = {p} := by
  simp [botOf]

/-- Membership in `BoolFormula.vars` agrees with `BoolFormula.varSet`. -/
lemma mem_vars_iff_mem_varSet [DecidableEq P] (φ : BoolFormula P) (p : P) :
    p ∈ φ.vars ↔ p ∈ φ.varSet := by
  induction φ with
  | atom _ => simp
  | neg _ ih => exact ih
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Every boolean formula contains at least one propositional variable. -/
lemma vars_nonempty [DecidableEq P] (φ : BoolFormula P) : φ.vars.Nonempty := by
  induction φ with
  | atom p => exact ⟨p, by simp⟩
  | neg _ ih => exact ih
  | and _ _ ih _ =>
    rcases ih with ⟨p, hp⟩
    exact ⟨p, Finset.mem_union_left _ hp⟩

/-- `BoolFormula.varSet` is nonempty for every boolean formula. -/
lemma varSet_nonempty (φ : BoolFormula P) : φ.varSet.Nonempty := by
  induction φ with
  | atom p => exact ⟨p, Set.mem_singleton p⟩
  | neg _ ih => exact ih
  | and _ _ ih _ =>
    rcases ih with ⟨p, hp⟩
    exact ⟨p, Or.inl hp⟩

/-- Evaluation of a boolean formula depends only on the valuation of its occurring atoms. -/
lemma eval_congr {v₁ v₂ : P → Prop} (φ : BoolFormula P)
    (h : ∀ p ∈ φ.varSet, v₁ p ↔ v₂ p) : φ.eval v₁ ↔ φ.eval v₂ := by
  induction φ with
  | atom p => exact h p (Set.mem_singleton p)
  | neg _ ih => exact not_congr (ih h)
  | and _ _ ih₁ ih₂ =>
    exact and_congr (ih₁ fun p hp ↦ h p (Or.inl hp)) (ih₂ fun p hp ↦ h p (Or.inr hp))

@[simp]
lemma mapAtom_id (φ : BoolFormula P) : φ.mapAtom id = φ := by
  induction φ <;> simp_all

/-- Composition law for `BoolFormula.mapAtom`. -/
lemma mapAtom_comp {R : Type*} (g : Q → R) (f : P → Q) (φ : BoolFormula P) :
    (φ.mapAtom f).mapAtom g = φ.mapAtom (g ∘ f) := by
  induction φ <;> simp_all

@[simp]
lemma eval_mapAtom (v : Q → Prop) (f : P → Q) (φ : BoolFormula P) :
    (φ.mapAtom f).eval v ↔ φ.eval (v ∘ f) := by
  induction φ with
  | atom _ => rfl
  | neg _ ih => exact not_congr ih
  | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂

@[simp]
lemma varSet_mapAtom (f : P → Q) (φ : BoolFormula P) :
    (φ.mapAtom f).varSet = f '' φ.varSet := by
  induction φ with
  | atom _ => simp
  | neg _ ih => exact ih
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂, Set.image_union]

@[simp]
lemma eval_bindAtom (v : Q → Prop) (f : P → BoolFormula Q) (φ : BoolFormula P) :
    (φ.bindAtom f).eval v ↔ φ.eval (fun p ↦ (f p).eval v) := by
  induction φ with
  | atom _ => rfl
  | neg _ ih => exact not_congr ih
  | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂

/-- Atoms of `φ.bindAtom f` are contained in the union of `(f p).varSet` over `p ∈ φ.varSet`. -/
lemma bindAtom_varSet_subset (f : P → BoolFormula Q) (φ : BoolFormula P) :
    (φ.bindAtom f).varSet ⊆ ⋃ p ∈ φ.varSet, (f p).varSet := by
  induction φ with
  | atom p => simp
  | neg _ ih => exact ih
  | and _ _ ih₁ ih₂ =>
    intro q hq
    rcases hq with hq | hq
    · rcases Set.mem_iUnion₂.mp (ih₁ hq) with ⟨p, hp, hqp⟩
      exact Set.mem_iUnion₂.mpr ⟨p, Or.inl hp, hqp⟩
    · rcases Set.mem_iUnion₂.mp (ih₂ hq) with ⟨p, hp, hqp⟩
      exact Set.mem_iUnion₂.mpr ⟨p, Or.inr hp, hqp⟩

/-- `BoolFormula.mapAtom` is `BoolFormula.bindAtom` with atomic substitutions. -/
lemma mapAtom_eq_bindAtom (f : P → Q) (φ : BoolFormula P) :
    φ.mapAtom f = φ.bindAtom (fun p ↦ .atom (f p)) := by
  induction φ <;> simp_all

@[simp]
lemma eval_conjList (v : P → Prop) (p₀ : P) (l : List (BoolFormula P)) :
    (conjList p₀ l).eval v ↔ ∀ φ ∈ l, φ.eval v := by
  match l with
  | [] => simp [conjList]
  | [φ] => simp [conjList]
  | φ :: ψ :: l => simp [conjList, eval_conjList v p₀ (ψ :: l)]

@[simp]
lemma eval_disjList (v : P → Prop) (p₀ : P) (l : List (BoolFormula P)) :
    (disjList p₀ l).eval v ↔ ∃ φ ∈ l, φ.eval v := by
  match l with
  | [] => simp [disjList]
  | [φ] => simp [disjList]
  | φ :: ψ :: l => simp [disjList, eval_disjList v p₀ (ψ :: l)]

/-- Atoms of `conjList p₀ l` lie in `{p₀}` together with the atoms of formulas in `l`. -/
lemma varSet_conjList_subset (p₀ : P) (l : List (BoolFormula P)) :
    (conjList p₀ l).varSet ⊆ {p₀} ∪ ⋃ φ ∈ l, φ.varSet := by
  match l with
  | [] => simp [conjList]
  | [φ] =>
    intro p hp
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨φ, by simp, hp⟩)
  | φ :: ψ :: l =>
    intro p hp
    simp only [conjList, varSet, Set.mem_union] at hp
    rcases hp with hp | hp
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨φ, by simp, hp⟩)
    · rcases varSet_conjList_subset p₀ (ψ :: l) hp with hp₀ | hrest
      · exact Or.inl hp₀
      · rcases Set.mem_iUnion₂.mp hrest with ⟨χ, hχ, hpχ⟩
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨χ, List.mem_cons_of_mem _ hχ, hpχ⟩)

/-- Atoms of `disjList p₀ l` lie in `{p₀}` together with the atoms of formulas in `l`. -/
lemma varSet_disjList_subset (p₀ : P) (l : List (BoolFormula P)) :
    (disjList p₀ l).varSet ⊆ {p₀} ∪ ⋃ φ ∈ l, φ.varSet := by
  match l with
  | [] => simp [disjList]
  | [φ] =>
    intro p hp
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨φ, by simp, hp⟩)
  | φ :: ψ :: l =>
    intro p hp
    simp only [disjList, or, varSet, Set.mem_union] at hp
    rcases hp with hp | hp
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨φ, by simp, hp⟩)
    · rcases varSet_disjList_subset p₀ (ψ :: l) hp with hp₀ | hrest
      · exact Or.inl hp₀
      · rcases Set.mem_iUnion₂.mp hrest with ⟨χ, hχ, hpχ⟩
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨χ, List.mem_cons_of_mem _ hχ, hpχ⟩)

/-- For a nonempty list `l`, `(conjList p₀ l).varSet` equals `⋃ φ ∈ l, φ.varSet`. -/
lemma varSet_conjList_ne (p₀ : P) {l : List (BoolFormula P)} (hl : l ≠ []) :
    (conjList p₀ l).varSet = ⋃ φ ∈ l, φ.varSet := by
  match l with
  | [] => exact (hl rfl).elim
  | [φ] => simp [conjList]
  | φ :: ψ :: l =>
    ext p
    simp [conjList, varSet_conjList_ne p₀ (l := ψ :: l) (List.cons_ne_nil _ _)]

end Basic

end BoolFormula

namespace Formula

section Fragments

variable {A : Type u} {P : Type v}

/-- Propositional (boolean) formulas (`\langpl`): atoms, negation, and conjunction only. -/
inductive IsPropositional : Formula A P → Prop
  | atom (p : P) : IsPropositional (.atom p)
  | neg {φ : Formula A P} : IsPropositional φ → IsPropositional φ.neg
  | and {φ ψ : Formula A P} : IsPropositional φ → IsPropositional ψ → IsPropositional (φ.and ψ)

/-- Epistemic formulas (`\langel`): no announcement or `□` modalities. -/
inductive IsEpistemic : Formula A P → Prop
  | atom (p : P) : IsEpistemic (.atom p)
  | neg {φ : Formula A P} : IsEpistemic φ → IsEpistemic φ.neg
  | and {φ ψ : Formula A P} : IsEpistemic φ → IsEpistemic ψ → IsEpistemic (φ.and ψ)
  | know (a : A) {φ : Formula A P} : IsEpistemic φ → IsEpistemic (.know a φ)

/-- Quantifier-free (`□`-free) formulas. -/
inductive IsBoxFree : Formula A P → Prop
  | atom (p : P) : IsBoxFree (.atom p)
  | neg {φ : Formula A P} : IsBoxFree φ → IsBoxFree φ.neg
  | and {φ ψ : Formula A P} : IsBoxFree φ → IsBoxFree ψ → IsBoxFree (φ.and ψ)
  | know (a : A) {φ : Formula A P} : IsBoxFree φ → IsBoxFree (.know a φ)
  | ann {φ ψ : Formula A P} : IsBoxFree φ → IsBoxFree ψ → IsBoxFree (.ann φ ψ)

/-- Every propositional formula is epistemic. -/
lemma IsPropositional.isEpistemic {φ : Formula A P} (h : φ.IsPropositional) : φ.IsEpistemic := by
  induction h with
  | atom p => exact .atom p
  | neg _ ih => exact .neg ih
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂

/-- Every epistemic formula is `□`-free. -/
lemma IsEpistemic.isBoxFree {φ : Formula A P} (h : φ.IsEpistemic) : φ.IsBoxFree := by
  induction h with
  | atom p => exact .atom p
  | neg _ ih => exact .neg ih
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | know a _ ih => exact .know a ih

/-- Every propositional formula is `□`-free. -/
lemma IsPropositional.isBoxFree {φ : Formula A P} (h : φ.IsPropositional) : φ.IsBoxFree :=
  h.isEpistemic.isBoxFree

@[simp]
lemma isPropositional_atom (p : P) : (Formula.atom p : Formula A P).IsPropositional := .atom p

@[simp]
lemma isPropositional_neg_iff (φ : Formula A P) :
    φ.neg.IsPropositional ↔ φ.IsPropositional :=
  ⟨fun h ↦ by cases h; assumption, .neg⟩

lemma isPropositional_and_iff (φ ψ : Formula A P) :
    (φ.and ψ).IsPropositional ↔ φ.IsPropositional ∧ ψ.IsPropositional :=
  ⟨fun h ↦ by cases h; exact ⟨‹_›, ‹_›⟩, fun ⟨h₁, h₂⟩ ↦ .and h₁ h₂⟩

@[simp]
lemma not_isPropositional_know (a : A) (φ : Formula A P) :
    ¬ (Formula.know a φ).IsPropositional := fun h ↦ by cases h

@[simp]
lemma not_isPropositional_ann (φ ψ : Formula A P) :
    ¬ (Formula.ann φ ψ).IsPropositional := fun h ↦ by cases h

@[simp]
lemma not_isPropositional_box (φ : Formula A P) :
    ¬ (Formula.box φ).IsPropositional := fun h ↦ by cases h

@[simp]
lemma isEpistemic_atom (p : P) : (Formula.atom p : Formula A P).IsEpistemic := .atom p

@[simp]
lemma isEpistemic_neg_iff (φ : Formula A P) :
    φ.neg.IsEpistemic ↔ φ.IsEpistemic :=
  ⟨fun h ↦ by cases h; assumption, .neg⟩

lemma isEpistemic_and_iff (φ ψ : Formula A P) :
    (φ.and ψ).IsEpistemic ↔ φ.IsEpistemic ∧ ψ.IsEpistemic :=
  ⟨fun h ↦ by cases h; exact ⟨‹_›, ‹_›⟩, fun ⟨h₁, h₂⟩ ↦ .and h₁ h₂⟩

@[simp]
lemma isEpistemic_know_iff (a : A) (φ : Formula A P) :
    (Formula.know a φ).IsEpistemic ↔ φ.IsEpistemic :=
  ⟨fun h ↦ by cases h; assumption, .know a⟩

@[simp]
lemma not_isEpistemic_ann (φ ψ : Formula A P) :
    ¬ (Formula.ann φ ψ).IsEpistemic := fun h ↦ by cases h

@[simp]
lemma not_isEpistemic_box (φ : Formula A P) :
    ¬ (Formula.box φ).IsEpistemic := fun h ↦ by cases h

@[simp]
lemma isBoxFree_atom (p : P) : (Formula.atom p : Formula A P).IsBoxFree := .atom p

@[simp]
lemma isBoxFree_neg_iff (φ : Formula A P) :
    φ.neg.IsBoxFree ↔ φ.IsBoxFree :=
  ⟨fun h ↦ by cases h; assumption, .neg⟩

lemma isBoxFree_and_iff (φ ψ : Formula A P) :
    (φ.and ψ).IsBoxFree ↔ φ.IsBoxFree ∧ ψ.IsBoxFree :=
  ⟨fun h ↦ by cases h; exact ⟨‹_›, ‹_›⟩, fun ⟨h₁, h₂⟩ ↦ .and h₁ h₂⟩

@[simp]
lemma isBoxFree_know_iff (a : A) (φ : Formula A P) :
    (Formula.know a φ).IsBoxFree ↔ φ.IsBoxFree :=
  ⟨fun h ↦ by cases h; assumption, .know a⟩

lemma isBoxFree_ann_iff (φ ψ : Formula A P) :
    (Formula.ann φ ψ).IsBoxFree ↔ φ.IsBoxFree ∧ ψ.IsBoxFree :=
  ⟨fun h ↦ by cases h; exact ⟨‹_›, ‹_›⟩, fun ⟨h₁, h₂⟩ ↦ .ann h₁ h₂⟩

@[simp]
lemma not_isBoxFree_box (φ : Formula A P) :
    ¬ (Formula.box φ).IsBoxFree := fun h ↦ by cases h

end Fragments

end Formula

/-- Every embedded `BoolFormula` is propositional. -/
lemma BoolFormula.isPropositional_toFormula {A : Type u} {P : Type v} (φ : BoolFormula P) :
    (φ.toFormula : Formula A P).IsPropositional := by
  induction φ with
  | atom p => exact .atom p
  | neg _ ih => exact .neg ih
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂

/-- Embed an `EpistemicFormula` into `Formula A P`. -/
@[expose, simp]
def embedEpistemic {A : Type u} {P : Type v} : EpistemicFormula A P → Formula A P
  | .atom p => .atom p
  | .neg φ => (embedEpistemic φ).neg
  | .and φ ψ => (embedEpistemic φ).and (embedEpistemic ψ)
  | .know a φ => .know a (embedEpistemic φ)

@[simp]
lemma embedEpistemic_imp {A : Type u} {P : Type v} (φ ψ : EpistemicFormula A P) :
    embedEpistemic (φ.imp ψ) = (embedEpistemic φ).imp (embedEpistemic ψ) := by rfl

@[simp]
lemma embedEpistemic_or {A : Type u} {P : Type v} (φ ψ : EpistemicFormula A P) :
    embedEpistemic (φ.or ψ) = (embedEpistemic φ).or (embedEpistemic ψ) := by rfl

@[simp]
lemma embedEpistemic_hatK {A : Type u} {P : Type v} (a : A) (φ : EpistemicFormula A P) :
    embedEpistemic (φ.hatK a) = Formula.hatK a (embedEpistemic φ) := by rfl

/-- Every embedded `EpistemicFormula` satisfies `Formula.IsEpistemic`. -/
lemma isEpistemic_embedEpistemic {A : Type u} {P : Type v} (φ : EpistemicFormula A P) :
    (embedEpistemic φ).IsEpistemic := by
  induction φ with
  | atom p => exact .atom p
  | neg _ ih => exact .neg ih
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | know a _ ih => exact .know a ih

namespace Formula

section FragmentBridges

variable {A : Type u} {P : Type v}

/-- Every propositional `Formula` comes from a `BoolFormula`. -/
lemma IsPropositional.exists_boolFormula {φ : Formula A P} (h : φ.IsPropositional) :
    ∃ ψ : BoolFormula P, ψ.toFormula = φ := by
  induction h with
  | atom p => exact ⟨.atom p, rfl⟩
  | neg _ ih =>
    rcases ih with ⟨ψ, rfl⟩
    exact ⟨ψ.neg, rfl⟩
  | and _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨ψ₁, rfl⟩
    rcases ih₂ with ⟨ψ₂, rfl⟩
    exact ⟨ψ₁.and ψ₂, rfl⟩

/-- Characterization of `IsPropositional` as the range of `BoolFormula.toFormula`. -/
lemma isPropositional_iff_exists_boolFormula (φ : Formula A P) :
    φ.IsPropositional ↔ ∃ ψ : BoolFormula P, ψ.toFormula = φ :=
  ⟨IsPropositional.exists_boolFormula, fun ⟨ψ, hψ⟩ ↦ hψ ▸ ψ.isPropositional_toFormula⟩

/-- Every epistemic `Formula` comes from an `EpistemicFormula`. -/
lemma IsEpistemic.exists_epistemicFormula {φ : Formula A P} (h : φ.IsEpistemic) :
    ∃ ψ : EpistemicFormula A P, embedEpistemic ψ = φ := by
  induction h with
  | atom p => exact ⟨.atom p, rfl⟩
  | neg _ ih =>
    rcases ih with ⟨ψ, rfl⟩
    exact ⟨ψ.neg, rfl⟩
  | and _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨ψ₁, rfl⟩
    rcases ih₂ with ⟨ψ₂, rfl⟩
    exact ⟨ψ₁.and ψ₂, rfl⟩
  | know a _ ih =>
    rcases ih with ⟨ψ, rfl⟩
    exact ⟨.know a ψ, rfl⟩

end FragmentBridges

section Measures

variable {A : Type u} {P : Type v} {Q : Type w}

/-- Set of propositional variables `var(φ)` occurring in a BAPAL formula `φ`. -/
@[expose, simp]
def varSet : Formula A P → Set P
  | .atom p => {p}
  | .neg φ => φ.varSet
  | .and φ ψ => φ.varSet ∪ ψ.varSet
  | .know _ φ => φ.varSet
  | .ann φ ψ => φ.varSet ∪ ψ.varSet
  | .box φ => φ.varSet

/-- Finite set of propositional variables `var(φ)` occurring in a BAPAL formula `φ`. -/
@[expose, simp]
def vars [DecidableEq P] : Formula A P → Finset P
  | .atom p => {p}
  | .neg φ => φ.vars
  | .and φ ψ => φ.vars ∪ ψ.vars
  | .know _ φ => φ.vars
  | .ann φ ψ => φ.vars ∪ ψ.vars
  | .box φ => φ.vars

/-- Modal depth `d(φ)` (`3bapal.tex:375`): maximum nesting depth of knowledge modalities `K_a`. -/
@[expose, simp]
def modalDepth : Formula A P → ℕ
  | .atom _ => 0
  | .neg φ => φ.modalDepth
  | .and φ ψ => max φ.modalDepth ψ.modalDepth
  | .know _ φ => φ.modalDepth + 1
  | .ann φ ψ => max φ.modalDepth ψ.modalDepth
  | .box φ => φ.modalDepth

/-- Quantifier depth `D(φ)` (`3bapal.tex:375`): maximum nesting depth of `□` modalities. -/
@[expose, simp]
def quantDepth : Formula A P → ℕ
  | .atom _ => 0
  | .neg φ => φ.quantDepth
  | .and φ ψ => max φ.quantDepth ψ.quantDepth
  | .know _ φ => φ.quantDepth
  | .ann φ ψ => max φ.quantDepth ψ.quantDepth
  | .box φ => φ.quantDepth + 1

/-- Syntactic size `|φ|` of a BAPAL formula. -/
@[expose, simp]
def size : Formula A P → ℕ
  | .atom _ => 1
  | .neg φ => φ.size + 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .know _ φ => φ.size + 1
  | .ann φ ψ => φ.size + ψ.size + 1
  | .box φ => φ.size + 1

/-- Rename propositional atoms in a BAPAL formula along `f : P → Q`. -/
@[expose, simp]
def mapAtom (f : P → Q) : Formula A P → Formula A Q
  | .atom p => .atom (f p)
  | .neg φ => (φ.mapAtom f).neg
  | .and φ ψ => (φ.mapAtom f).and (ψ.mapAtom f)
  | .know a φ => .know a (φ.mapAtom f)
  | .ann φ ψ => .ann (φ.mapAtom f) (ψ.mapAtom f)
  | .box φ => .box (φ.mapAtom f)

/-- Substitute formulas for atoms along `f : P → Formula A Q`. -/
@[expose, simp]
def bindAtom (f : P → Formula A Q) : Formula A P → Formula A Q
  | .atom p => f p
  | .neg φ => (φ.bindAtom f).neg
  | .and φ ψ => (φ.bindAtom f).and (ψ.bindAtom f)
  | .know a φ => .know a (φ.bindAtom f)
  | .ann φ ψ => .ann (φ.bindAtom f) (ψ.bindAtom f)
  | .box φ => .box (φ.bindAtom f)

/-- Replace every occurrence of atom `p` with atom `q` in a formula (`φ[q/p]`). -/
def substAtom [DecidableEq P] (p q : P) (φ : Formula A P) : Formula A P :=
  φ.mapAtom (fun r ↦ if r = p then q else r)

@[simp]
lemma varSet_imp (φ ψ : Formula A P) : (φ.imp ψ).varSet = φ.varSet ∪ ψ.varSet := by rfl

@[simp]
lemma varSet_or (φ ψ : Formula A P) : (φ.or ψ).varSet = φ.varSet ∪ ψ.varSet := by rfl

@[simp]
lemma varSet_iff (φ ψ : Formula A P) : (φ.iff ψ).varSet = φ.varSet ∪ ψ.varSet := by
  simp [iff, Set.union_comm]

@[simp]
lemma varSet_hatK (a : A) (φ : Formula A P) : (hatK a φ).varSet = φ.varSet := by rfl

@[simp]
lemma varSet_diaAnn (φ ψ : Formula A P) :
    (diaAnn φ ψ).varSet = φ.varSet ∪ ψ.varSet := by rfl

@[simp]
lemma varSet_dia (φ : Formula A P) : (dia φ).varSet = φ.varSet := by rfl

@[simp]
lemma varSet_topOf (p : P) : (topOf p : Formula A P).varSet = {p} := by simp [topOf]

@[simp]
lemma varSet_botOf (p : P) : (botOf p : Formula A P).varSet = {p} := by simp [botOf]

@[simp]
lemma varSet_toFormula (φ : BoolFormula P) :
    (φ.toFormula : Formula A P).varSet = φ.varSet := by
  induction φ <;> simp_all

@[simp]
lemma varSet_embedEpistemic (φ : EpistemicFormula A P) :
    (embedEpistemic φ).varSet = φ.varSet := by
  induction φ <;> simp_all

@[simp]
lemma vars_imp [DecidableEq P] (φ ψ : Formula A P) :
    (φ.imp ψ).vars = φ.vars ∪ ψ.vars := by rfl

@[simp]
lemma vars_or [DecidableEq P] (φ ψ : Formula A P) : (φ.or ψ).vars = φ.vars ∪ ψ.vars := by rfl

@[simp]
lemma vars_iff [DecidableEq P] (φ ψ : Formula A P) :
    (φ.iff ψ).vars = φ.vars ∪ ψ.vars := by
  ext p
  simp [iff]

@[simp]
lemma vars_hatK [DecidableEq P] (a : A) (φ : Formula A P) : (hatK a φ).vars = φ.vars := by rfl

@[simp]
lemma vars_diaAnn [DecidableEq P] (φ ψ : Formula A P) :
    (diaAnn φ ψ).vars = φ.vars ∪ ψ.vars := by rfl

@[simp]
lemma vars_dia [DecidableEq P] (φ : Formula A P) : (dia φ).vars = φ.vars := by rfl

@[simp]
lemma vars_topOf [DecidableEq P] (p : P) : (topOf p : Formula A P).vars = {p} := by
  simp [topOf]

@[simp]
lemma vars_botOf [DecidableEq P] (p : P) : (botOf p : Formula A P).vars = {p} := by
  simp [botOf]

@[simp]
lemma vars_toFormula [DecidableEq P] (φ : BoolFormula P) :
    (φ.toFormula : Formula A P).vars = φ.vars := by
  induction φ <;> simp_all

/-- Membership in `Formula.vars` agrees with `Formula.varSet`. -/
lemma mem_vars_iff_mem_varSet [DecidableEq P] (φ : Formula A P) (p : P) :
    p ∈ φ.vars ↔ p ∈ φ.varSet := by
  induction φ <;> simp_all

@[simp]
lemma vars_embedEpistemic [DecidableEq P] (φ : EpistemicFormula A P) :
    (embedEpistemic φ).vars = φ.vars := by
  ext p
  rw [mem_vars_iff_mem_varSet, EpistemicFormula.mem_vars_iff_mem_varSet, varSet_embedEpistemic]

/-- Every `Formula` contains at least one propositional atom. -/
lemma vars_nonempty [DecidableEq P] (φ : Formula A P) : φ.vars.Nonempty := by
  induction φ with
  | atom p => exact ⟨p, by simp⟩
  | and _ _ ih _ | ann _ _ ih _ =>
    rcases ih with ⟨p, hp⟩
    exact ⟨p, Finset.mem_union_left _ hp⟩
  | neg _ ih | know _ _ ih | box _ ih => exact ih

/-- `Formula.varSet` is nonempty for every formula. -/
lemma varSet_nonempty (φ : Formula A P) : φ.varSet.Nonempty := by
  induction φ with
  | atom p => exact ⟨p, Set.mem_singleton p⟩
  | and _ _ ih _ | ann _ _ ih _ =>
    rcases ih with ⟨p, hp⟩
    exact ⟨p, Or.inl hp⟩
  | neg _ ih | know _ _ ih | box _ ih => exact ih

@[simp]
lemma modalDepth_imp (φ ψ : Formula A P) :
    (φ.imp ψ).modalDepth = max φ.modalDepth ψ.modalDepth := by rfl

@[simp]
lemma modalDepth_or (φ ψ : Formula A P) :
    (φ.or ψ).modalDepth = max φ.modalDepth ψ.modalDepth := by rfl

@[simp]
lemma modalDepth_hatK (a : A) (φ : Formula A P) :
    (hatK a φ).modalDepth = φ.modalDepth + 1 := by rfl

@[simp]
lemma modalDepth_diaAnn (φ ψ : Formula A P) :
    (diaAnn φ ψ).modalDepth = max φ.modalDepth ψ.modalDepth := by rfl

@[simp]
lemma modalDepth_dia (φ : Formula A P) : (dia φ).modalDepth = φ.modalDepth := by rfl

@[simp]
lemma modalDepth_toFormula (φ : BoolFormula P) :
    (φ.toFormula : Formula A P).modalDepth = 0 := by
  induction φ <;> simp_all

@[simp]
lemma modalDepth_embedEpistemic (φ : EpistemicFormula A P) :
    (embedEpistemic φ).modalDepth = φ.modalDepth := by
  induction φ <;> simp_all

/-- Propositional formulas have modal depth `0`. -/
lemma IsPropositional.modalDepth_eq_zero {φ : Formula A P} (h : φ.IsPropositional) :
    φ.modalDepth = 0 := by
  rcases h.exists_boolFormula with ⟨ψ, rfl⟩
  exact modalDepth_toFormula ψ

@[simp]
lemma quantDepth_imp (φ ψ : Formula A P) :
    (φ.imp ψ).quantDepth = max φ.quantDepth ψ.quantDepth := by rfl

@[simp]
lemma quantDepth_or (φ ψ : Formula A P) :
    (φ.or ψ).quantDepth = max φ.quantDepth ψ.quantDepth := by rfl

@[simp]
lemma quantDepth_hatK (a : A) (φ : Formula A P) :
    (hatK a φ).quantDepth = φ.quantDepth := by rfl

@[simp]
lemma quantDepth_diaAnn (φ ψ : Formula A P) :
    (diaAnn φ ψ).quantDepth = max φ.quantDepth ψ.quantDepth := by rfl

@[simp]
lemma quantDepth_dia (φ : Formula A P) : (dia φ).quantDepth = φ.quantDepth + 1 := by rfl

@[simp]
lemma quantDepth_toFormula (φ : BoolFormula P) :
    (φ.toFormula : Formula A P).quantDepth = 0 := by
  induction φ <;> simp_all

/-- `□`-free formulas have quantifier depth `0`. -/
lemma IsBoxFree.quantDepth_eq_zero {φ : Formula A P} (h : φ.IsBoxFree) : φ.quantDepth = 0 := by
  induction h <;> simp_all

/-- A formula is `□`-free iff its quantifier depth is `0`. -/
lemma isBoxFree_iff_quantDepth_eq_zero (φ : Formula A P) : φ.IsBoxFree ↔ φ.quantDepth = 0 := by
  refine ⟨IsBoxFree.quantDepth_eq_zero, ?_⟩
  induction φ with
  | atom p => exact fun _ ↦ .atom p
  | neg _ ih => exact fun h ↦ .neg (ih h)
  | and _ _ ih₁ ih₂ =>
    intro h
    simp only [quantDepth, Nat.max_eq_zero_iff] at h
    exact .and (ih₁ h.1) (ih₂ h.2)
  | know a _ ih => exact fun h ↦ .know a (ih h)
  | ann _ _ ih₁ ih₂ =>
    intro h
    simp only [quantDepth, Nat.max_eq_zero_iff] at h
    exact .ann (ih₁ h.1) (ih₂ h.2)
  | box _ _ =>
    intro h
    simp at h

/-- Every formula has positive syntactic size. -/
lemma size_pos (φ : Formula A P) : 0 < φ.size := by
  cases φ <;> simp

@[simp]
lemma mapAtom_imp (f : P → Q) (φ ψ : Formula A P) :
    (φ.imp ψ).mapAtom f = (φ.mapAtom f).imp (ψ.mapAtom f) := by rfl

@[simp]
lemma mapAtom_or (f : P → Q) (φ ψ : Formula A P) :
    (φ.or ψ).mapAtom f = (φ.mapAtom f).or (ψ.mapAtom f) := by rfl

@[simp]
lemma mapAtom_iff (f : P → Q) (φ ψ : Formula A P) :
    (φ.iff ψ).mapAtom f = (φ.mapAtom f).iff (ψ.mapAtom f) := by rfl

@[simp]
lemma mapAtom_hatK (f : P → Q) (a : A) (φ : Formula A P) :
    (hatK a φ).mapAtom f = hatK a (φ.mapAtom f) := by rfl

@[simp]
lemma mapAtom_diaAnn (f : P → Q) (φ ψ : Formula A P) :
    (diaAnn φ ψ).mapAtom f = diaAnn (φ.mapAtom f) (ψ.mapAtom f) := by rfl

@[simp]
lemma mapAtom_dia (f : P → Q) (φ : Formula A P) :
    (dia φ).mapAtom f = dia (φ.mapAtom f) := by rfl

@[simp]
lemma mapAtom_toFormula (f : P → Q) (φ : BoolFormula P) :
    (φ.toFormula : Formula A P).mapAtom f = (φ.mapAtom f).toFormula := by
  induction φ <;> simp_all

@[simp]
lemma mapAtom_id (φ : Formula A P) : φ.mapAtom id = φ := by
  induction φ <;> simp_all

/-- Composition law for `Formula.mapAtom`. -/
lemma mapAtom_comp {R : Type*} (g : Q → R) (f : P → Q) (φ : Formula A P) :
    (φ.mapAtom f).mapAtom g = φ.mapAtom (g ∘ f) := by
  induction φ <;> simp_all

/-- `Formula.mapAtom` depends only on the action of `f` on `φ.varSet`. -/
lemma mapAtom_congr {f g : P → Q} (φ : Formula A P) (h : ∀ p ∈ φ.varSet, f p = g p) :
    φ.mapAtom f = φ.mapAtom g := by
  induction φ with
  | atom p => exact congrArg Formula.atom (h p (Set.mem_singleton p))
  | neg _ ih => exact congrArg Formula.neg (ih h)
  | and _ _ ih₁ ih₂ =>
    exact congrArg₂ Formula.and
      (ih₁ fun p hp ↦ h p (Or.inl hp)) (ih₂ fun p hp ↦ h p (Or.inr hp))
  | know a _ ih => exact congrArg (Formula.know a) (ih h)
  | ann _ _ ih₁ ih₂ =>
    exact congrArg₂ Formula.ann
      (ih₁ fun p hp ↦ h p (Or.inl hp)) (ih₂ fun p hp ↦ h p (Or.inr hp))
  | box _ ih => exact congrArg Formula.box (ih h)

@[simp]
lemma varSet_mapAtom (f : P → Q) (φ : Formula A P) :
    (φ.mapAtom f).varSet = f '' φ.varSet := by
  induction φ with
  | atom _ => simp
  | and _ _ ih₁ ih₂ | ann _ _ ih₁ ih₂ => simp [ih₁, ih₂, Set.image_union]
  | neg _ ih | know _ _ ih | box _ ih => exact ih

@[simp]
lemma modalDepth_mapAtom (f : P → Q) (φ : Formula A P) :
    (φ.mapAtom f).modalDepth = φ.modalDepth := by
  induction φ <;> simp_all

@[simp]
lemma quantDepth_mapAtom (f : P → Q) (φ : Formula A P) :
    (φ.mapAtom f).quantDepth = φ.quantDepth := by
  induction φ <;> simp_all

@[simp]
lemma size_mapAtom (f : P → Q) (φ : Formula A P) : (φ.mapAtom f).size = φ.size := by
  induction φ <;> simp_all

@[simp]
lemma bindAtom_imp (f : P → Formula A Q) (φ ψ : Formula A P) :
    (φ.imp ψ).bindAtom f = (φ.bindAtom f).imp (ψ.bindAtom f) := by rfl

@[simp]
lemma bindAtom_or (f : P → Formula A Q) (φ ψ : Formula A P) :
    (φ.or ψ).bindAtom f = (φ.bindAtom f).or (ψ.bindAtom f) := by rfl

@[simp]
lemma bindAtom_iff (f : P → Formula A Q) (φ ψ : Formula A P) :
    (φ.iff ψ).bindAtom f = (φ.bindAtom f).iff (ψ.bindAtom f) := by rfl

@[simp]
lemma bindAtom_hatK (f : P → Formula A Q) (a : A) (φ : Formula A P) :
    (hatK a φ).bindAtom f = hatK a (φ.bindAtom f) := by rfl

@[simp]
lemma bindAtom_diaAnn (f : P → Formula A Q) (φ ψ : Formula A P) :
    (diaAnn φ ψ).bindAtom f = diaAnn (φ.bindAtom f) (ψ.bindAtom f) := by rfl

@[simp]
lemma bindAtom_dia (f : P → Formula A Q) (φ : Formula A P) :
    (dia φ).bindAtom f = dia (φ.bindAtom f) := by rfl

/-- `Formula.bindAtom` depends only on the action of `f` on `φ.varSet`. -/
lemma bindAtom_congr {f g : P → Formula A Q} (φ : Formula A P)
    (h : ∀ p ∈ φ.varSet, f p = g p) : φ.bindAtom f = φ.bindAtom g := by
  induction φ with
  | atom p => exact h p (Set.mem_singleton p)
  | neg _ ih => exact congrArg Formula.neg (ih h)
  | and _ _ ih₁ ih₂ =>
    exact congrArg₂ Formula.and
      (ih₁ fun p hp ↦ h p (Or.inl hp)) (ih₂ fun p hp ↦ h p (Or.inr hp))
  | know a _ ih => exact congrArg (Formula.know a) (ih h)
  | ann _ _ ih₁ ih₂ =>
    exact congrArg₂ Formula.ann
      (ih₁ fun p hp ↦ h p (Or.inl hp)) (ih₂ fun p hp ↦ h p (Or.inr hp))
  | box _ ih => exact congrArg Formula.box (ih h)

/-- Compatibility of `bindAtom` with `BoolFormula.toFormula`. -/
lemma bindAtom_toFormula (f : P → BoolFormula Q) (φ : BoolFormula P) :
    (φ.toFormula : Formula A P).bindAtom (fun p ↦ (f p).toFormula) = (φ.bindAtom f).toFormula := by
  induction φ <;> simp_all

/-- `Formula.mapAtom` equals `Formula.bindAtom` with atomic substitutions. -/
lemma mapAtom_eq_bindAtom (f : P → Q) (φ : Formula A P) :
    φ.mapAtom f = φ.bindAtom (fun p ↦ .atom (f p)) := by
  induction φ <;> simp_all

/-- Explicit mapAtom expansion of `substAtom`. -/
lemma substAtom_eq_mapAtom [DecidableEq P] (p q : P) (φ : Formula A P) :
    φ.substAtom p q = φ.mapAtom (fun r ↦ if r = p then q else r) := by rfl

@[simp]
lemma substAtom_self [DecidableEq P] (p : P) (φ : Formula A P) :
    φ.substAtom p p = φ := by
  rw [substAtom_eq_mapAtom]
  have h : (fun r : P ↦ if r = p then p else r) = id := by
    funext r
    split_ifs with hr <;> simp [hr]
  simp [h]

/-- Substituting for an atom not occurring in `φ` leaves `φ` unchanged. -/
lemma substAtom_of_not_mem [DecidableEq P] {p : P} (q : P) {φ : Formula A P}
    (hp : p ∉ φ.varSet) : φ.substAtom p q = φ := by
  rw [substAtom_eq_mapAtom]
  refine (mapAtom_congr φ fun r hr ↦ ?_).trans (mapAtom_id φ)
  split_ifs with h
  · exact (hp (h ▸ hr)).elim
  · rfl

end Measures

end Formula

end Papers.arxiv_1712_05310
