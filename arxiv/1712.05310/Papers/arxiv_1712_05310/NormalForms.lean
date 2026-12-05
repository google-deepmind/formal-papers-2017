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

public import Papers.arxiv_1712_05310.Syntax

/-!
# Arbitrary Announcement Normal Form and Necessity/Possibility Forms

This module formalizes the syntactic normal forms and context grammars of Section 2 of Hans van
Ditmarsch and Tim French, *Quantifying over boolean announcements* (`arXiv:1712.05310`,
`3bapal.tex` lines 385–391 and Definition `def:aanf` at lines 541–545):

## Main definitions

* `Papers.arxiv_1712_05310.AanfFormula`: formulas in arbitrary announcement normal form
  (`\langaanf`, Definition `def:aanf`), together with `toFormula`, `modalDepth`, `quantDepth`,
  `size`, `varSet`, `vars`, and `subformulas`.
* `Papers.arxiv_1712_05310.NecForm`: necessity forms `ψ(♯)` (`3bapal.tex:385-387`) with hole
  instantiation `fill`, atom operations, and duality `dual`.
* `Papers.arxiv_1712_05310.PosForm`: possibility forms `ψ{♯}` (`3bapal.tex:387-391`) dual to
  necessity forms.
-/

public section

namespace Papers.arxiv_1712_05310

open PaperLib

universe u v w

/-- Formulas in arbitrary announcement normal form (`\langaanf`, Definition `def:aanf`). -/
inductive AanfFormula (A : Type u) (P : Type v) : Type (max u v)
  | atom (p : P)
  | neg (φ : AanfFormula A P)
  | and (φ ψ : AanfFormula A P)
  | know (a : A) (φ : AanfFormula A P)
  | annBox (α φ : AanfFormula A P)
  deriving DecidableEq

namespace AanfFormula

section Basic

variable {A : Type u} {P : Type v}

instance instInhabited [Inhabited P] : Inhabited (AanfFormula A P) :=
  ⟨.atom default⟩

/-- Embed an AANF formula into `Formula A P`. -/
@[expose, simp]
def toFormula : AanfFormula A P → Formula A P
  | .atom p => .atom p
  | .neg φ => φ.toFormula.neg
  | .and φ ψ => φ.toFormula.and ψ.toFormula
  | .know a φ => .know a φ.toFormula
  | .annBox α φ => .ann α.toFormula (.box φ.toFormula)

/-- Material implication on AANF formulas. -/
@[expose]
def imp (φ ψ : AanfFormula A P) : AanfFormula A P := (φ.and ψ.neg).neg

/-- Disjunction on AANF formulas. -/
@[expose]
def or (φ ψ : AanfFormula A P) : AanfFormula A P := (φ.neg.and ψ.neg).neg

/-- Canonical tautology `⊤` in AANF built from `p : P`. -/
@[expose]
def topOf (p : P) : AanfFormula A P := (atom p).imp (atom p)

/-- Canonical tautology `⊤` in AANF using `[Inhabited P]`. -/
@[expose]
def top [Inhabited P] : AanfFormula A P := topOf default

/-- Modal depth `d(φ)` of an AANF formula. -/
@[expose, simp]
def modalDepth : AanfFormula A P → ℕ
  | .atom _ => 0
  | .neg φ => φ.modalDepth
  | .and φ ψ => max φ.modalDepth ψ.modalDepth
  | .know _ φ => φ.modalDepth + 1
  | .annBox α φ => max α.modalDepth φ.modalDepth

/-- Quantifier depth `D(φ)` of an AANF formula. -/
@[expose, simp]
def quantDepth : AanfFormula A P → ℕ
  | .atom _ => 0
  | .neg φ => φ.quantDepth
  | .and φ ψ => max φ.quantDepth ψ.quantDepth
  | .know _ φ => φ.quantDepth
  | .annBox α φ => max α.quantDepth (φ.quantDepth + 1)

/-- Syntactic size `|φ|` of an AANF formula. -/
@[expose, simp]
def size : AanfFormula A P → ℕ
  | .atom _ => 1
  | .neg φ => φ.size + 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .know _ φ => φ.size + 1
  | .annBox α φ => α.size + φ.size + 1

/-- Set of propositional variables occurring in an AANF formula. -/
@[expose, simp]
def varSet : AanfFormula A P → Set P
  | .atom p => {p}
  | .neg φ => φ.varSet
  | .and φ ψ => φ.varSet ∪ ψ.varSet
  | .know _ φ => φ.varSet
  | .annBox α φ => α.varSet ∪ φ.varSet

/-- Finite set of propositional variables occurring in an AANF formula. -/
@[expose, simp]
def vars [DecidableEq P] : AanfFormula A P → Finset P
  | .atom p => {p}
  | .neg φ => φ.vars
  | .and φ ψ => φ.vars ∪ ψ.vars
  | .know _ φ => φ.vars
  | .annBox α φ => α.vars ∪ φ.vars

/-- Finite set of subformulas of an AANF formula in `\langaanf` syntax (`ψ ⊆ φ`). -/
@[expose, simp]
def subformulas [DecidableEq A] [DecidableEq P] :
    AanfFormula A P → Finset (AanfFormula A P)
  | .atom p => {.atom p}
  | .neg φ => insert (.neg φ) φ.subformulas
  | .and φ ψ => insert (.and φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .know a φ => insert (.know a φ) φ.subformulas
  | .annBox α φ => insert (.annBox α φ) (α.subformulas ∪ φ.subformulas)

@[simp]
lemma toFormula_imp (φ ψ : AanfFormula A P) :
    (φ.imp ψ).toFormula = φ.toFormula.imp ψ.toFormula := by rfl

@[simp]
lemma toFormula_or (φ ψ : AanfFormula A P) :
    (φ.or ψ).toFormula = φ.toFormula.or ψ.toFormula := by rfl

@[simp]
lemma toFormula_topOf (p : P) :
    (AanfFormula.topOf p : AanfFormula A P).toFormula = .topOf p := by rfl

@[simp]
lemma toFormula_top [Inhabited P] :
    (AanfFormula.top : AanfFormula A P).toFormula = .top := by rfl

@[simp]
lemma modalDepth_imp (φ ψ : AanfFormula A P) :
    (φ.imp ψ).modalDepth = max φ.modalDepth ψ.modalDepth := by rfl

@[simp]
lemma modalDepth_topOf (p : P) :
    (AanfFormula.topOf p : AanfFormula A P).modalDepth = 0 := by rfl

@[simp]
lemma modalDepth_top [Inhabited P] :
    (AanfFormula.top : AanfFormula A P).modalDepth = 0 := by rfl

@[simp]
lemma quantDepth_imp (φ ψ : AanfFormula A P) :
    (φ.imp ψ).quantDepth = max φ.quantDepth ψ.quantDepth := by rfl

@[simp]
lemma quantDepth_topOf (p : P) :
    (AanfFormula.topOf p : AanfFormula A P).quantDepth = 0 := by rfl

@[simp]
lemma quantDepth_top [Inhabited P] :
    (AanfFormula.top : AanfFormula A P).quantDepth = 0 := by rfl

@[simp]
lemma varSet_imp (φ ψ : AanfFormula A P) :
    (φ.imp ψ).varSet = φ.varSet ∪ ψ.varSet := by rfl

@[simp]
lemma varSet_topOf (p : P) :
    (AanfFormula.topOf p : AanfFormula A P).varSet = {p} := by simp [topOf, imp]

@[simp]
lemma vars_imp [DecidableEq P] (φ ψ : AanfFormula A P) :
    (φ.imp ψ).vars = φ.vars ∪ ψ.vars := by rfl

@[simp]
lemma vars_topOf [DecidableEq P] (p : P) :
    (AanfFormula.topOf p : AanfFormula A P).vars = {p} := by simp [topOf, imp]

/-- `AanfFormula.toFormula` is injective. -/
lemma toFormula_injective : Function.Injective (toFormula (A := A) (P := P)) := by
  intro φ ψ h
  induction φ generalizing ψ with
  | atom p => cases ψ <;> simp_all
  | neg _ ih =>
    cases ψ with
    | neg ψ =>
      simp only [toFormula, Formula.neg.injEq] at h
      exact congrArg AanfFormula.neg (ih h)
    | _ => cases h
  | and _ _ ih₁ ih₂ =>
    cases ψ with
    | and ψ₁ ψ₂ =>
      simp only [toFormula, Formula.and.injEq] at h
      exact congrArg₂ AanfFormula.and (ih₁ h.1) (ih₂ h.2)
    | _ => cases h
  | know a _ ih =>
    cases ψ with
    | know b ψ =>
      simp only [toFormula, Formula.know.injEq] at h
      rcases h with ⟨rfl, h⟩
      exact congrArg (AanfFormula.know a) (ih h)
    | _ => cases h
  | annBox _ _ ih₁ ih₂ =>
    cases ψ with
    | annBox β ψ =>
      simp only [toFormula, Formula.ann.injEq, Formula.box.injEq] at h
      exact congrArg₂ AanfFormula.annBox (ih₁ h.1) (ih₂ h.2)
    | _ => cases h

@[simp]
lemma modalDepth_toFormula (φ : AanfFormula A P) :
    φ.toFormula.modalDepth = φ.modalDepth := by
  induction φ <;> simp_all

@[simp]
lemma quantDepth_toFormula (φ : AanfFormula A P) :
    φ.toFormula.quantDepth = φ.quantDepth := by
  induction φ <;> simp_all

@[simp]
lemma varSet_toFormula (φ : AanfFormula A P) :
    φ.toFormula.varSet = φ.varSet := by
  induction φ <;> simp_all

/-- Membership in `AanfFormula.vars` agrees with `AanfFormula.varSet`. -/
lemma mem_vars_iff_mem_varSet [DecidableEq P] (φ : AanfFormula A P) (p : P) :
    p ∈ φ.vars ↔ p ∈ φ.varSet := by
  induction φ <;> simp_all

@[simp]
lemma vars_toFormula [DecidableEq P] (φ : AanfFormula A P) :
    φ.toFormula.vars = φ.vars := by
  ext p
  rw [Formula.mem_vars_iff_mem_varSet, mem_vars_iff_mem_varSet, varSet_toFormula]

/-- Every AANF formula has positive size. -/
lemma size_pos (φ : AanfFormula A P) : 0 < φ.size := by
  cases φ <;> simp

/-- Every AANF formula is a subformula of itself. -/
lemma self_mem_subformulas [DecidableEq A] [DecidableEq P] (φ : AanfFormula A P) :
    φ ∈ φ.subformulas := by
  cases φ <;> simp

/-- Transitivity of AANF subformula membership. -/
lemma subformulas_subset_of_mem [DecidableEq A] [DecidableEq P] {φ ψ : AanfFormula A P}
    (h : ψ ∈ φ.subformulas) : ψ.subformulas ⊆ φ.subformulas := by
  induction φ with
  | atom _ =>
    simp only [subformulas, Finset.mem_singleton] at h
    subst h
    exact Finset.Subset.rfl
  | neg _ ih | know _ _ ih =>
    simp only [subformulas, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.rfl
    · exact (ih h).trans (Finset.subset_insert _ _)
  | and _ _ ih₁ ih₂ | annBox _ _ ih₁ ih₂ =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.rfl
    · exact (ih₁ h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ih₂ h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

/-- The number of AANF subformulas of `φ` is at most `φ.size`. -/
lemma card_subformulas_le_size [DecidableEq A] [DecidableEq P] (φ : AanfFormula A P) :
    φ.subformulas.card ≤ φ.size := by
  induction φ with
  | atom _ => simp
  | neg _ ih | know _ _ ih =>
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih 1)
  | and _ _ ih₁ ih₂ | annBox _ _ ih₁ ih₂ =>
    exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add ih₁ ih₂)) 1)

private lemma le_of_mem_subformulas [DecidableEq A] [DecidableEq P] (f : AanfFormula A P → ℕ)
    (hneg : ∀ θ, f θ ≤ f (.neg θ))
    (hknow : ∀ a θ, f θ ≤ f (.know a θ))
    (hand : ∀ θ₁ θ₂, f θ₁ ≤ f (.and θ₁ θ₂) ∧ f θ₂ ≤ f (.and θ₁ θ₂))
    (hann : ∀ θ₁ θ₂, f θ₁ ≤ f (.annBox θ₁ θ₂) ∧ f θ₂ ≤ f (.annBox θ₁ θ₂))
    {φ ψ : AanfFormula A P} (h : ψ ∈ φ.subformulas) : f ψ ≤ f φ := by
  induction φ with
  | atom _ =>
    simp only [subformulas, Finset.mem_singleton] at h
    exact h ▸ le_rfl
  | neg _ ih =>
    simp only [subformulas, Finset.mem_insert] at h
    exact h.elim (fun hEq ↦ hEq ▸ le_rfl) fun hm ↦ (ih hm).trans (hneg _)
  | know a _ ih =>
    simp only [subformulas, Finset.mem_insert] at h
    exact h.elim (fun hEq ↦ hEq ▸ le_rfl) fun hm ↦ (ih hm).trans (hknow a _)
  | and θ₁ θ₂ ih₁ ih₂ =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | hm | hm
    · exact le_rfl
    · exact (ih₁ hm).trans (hand θ₁ θ₂).1
    · exact (ih₂ hm).trans (hand θ₁ θ₂).2
  | annBox θ₁ θ₂ ih₁ ih₂ =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | hm | hm
    · exact le_rfl
    · exact (ih₁ hm).trans (hann θ₁ θ₂).1
    · exact (ih₂ hm).trans (hann θ₁ θ₂).2

/-- Subformulas have size at most the size of the ambient AANF formula. -/
lemma size_le_of_mem_subformulas [DecidableEq A] [DecidableEq P] {φ ψ : AanfFormula A P}
    (h : ψ ∈ φ.subformulas) : ψ.size ≤ φ.size :=
  le_of_mem_subformulas size (fun _ ↦ Nat.le_succ _) (fun _ _ ↦ Nat.le_succ _)
    (fun _ _ ↦ ⟨by simp; omega, by simp; omega⟩)
    (fun _ _ ↦ ⟨by simp; omega, by simp; omega⟩) h

/-- Subformulas have modal depth at most that of the ambient AANF formula. -/
lemma modalDepth_le_of_mem_subformulas [DecidableEq A] [DecidableEq P] {φ ψ : AanfFormula A P}
    (h : ψ ∈ φ.subformulas) : ψ.modalDepth ≤ φ.modalDepth :=
  le_of_mem_subformulas modalDepth (fun _ ↦ le_rfl) (fun _ _ ↦ Nat.le_succ _)
    (fun _ _ ↦ ⟨le_max_left _ _, le_max_right _ _⟩)
    (fun _ _ ↦ ⟨le_max_left _ _, le_max_right _ _⟩) h

/-- Subformulas have quantifier depth at most that of the ambient AANF formula. -/
lemma quantDepth_le_of_mem_subformulas [DecidableEq A] [DecidableEq P] {φ ψ : AanfFormula A P}
    (h : ψ ∈ φ.subformulas) : ψ.quantDepth ≤ φ.quantDepth :=
  le_of_mem_subformulas quantDepth (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ ⟨le_max_left _ _, le_max_right _ _⟩)
    (fun _ _ ↦ ⟨le_max_left _ _, (Nat.le_succ _).trans (le_max_right _ _)⟩) h

/-- Atoms of a subformula are contained in the atoms of the ambient AANF formula. -/
lemma varSet_subset_of_mem_subformulas [DecidableEq A] [DecidableEq P] {φ ψ : AanfFormula A P}
    (h : ψ ∈ φ.subformulas) : ψ.varSet ⊆ φ.varSet := by
  induction φ with
  | atom _ =>
    simp only [subformulas, Finset.mem_singleton] at h
    subst h
    exact Set.Subset.rfl
  | neg _ ih | know _ _ ih =>
    simp only [subformulas, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Set.Subset.rfl
    · exact ih h
  | and _ _ ih₁ ih₂ | annBox _ _ ih₁ ih₂ =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Set.Subset.rfl
    · exact (ih₁ h).trans Set.subset_union_left
    · exact (ih₂ h).trans Set.subset_union_right

end Basic

end AanfFormula

/-- Necessity forms `ψ(♯)` (`3bapal.tex:385-387`) with a unique hole `♯`. -/
inductive NecForm (A : Type u) (P : Type v) : Type (max u v)
  | hole
  | imp (φ : Formula A P) (ψ : NecForm A P)
  | know (a : A) (ψ : NecForm A P)
  | ann (φ : Formula A P) (ψ : NecForm A P)
  deriving DecidableEq

/-- Possibility forms `ψ{♯}` (`3bapal.tex:387-388`) with a unique hole `♯`, dual to necessity
forms. -/
inductive PosForm (A : Type u) (P : Type v) : Type (max u v)
  | hole
  | and (φ : Formula A P) (ψ : PosForm A P)
  | hatK (a : A) (ψ : PosForm A P)
  | diaAnn (φ : Formula A P) (ψ : PosForm A P)
  deriving DecidableEq

namespace NecForm

section Basic

variable {A : Type u} {P : Type v} {Q : Type w}

instance instInhabited : Inhabited (NecForm A P) :=
  ⟨.hole⟩

/-- Instantiate the hole `♯` of a necessity form with `χ` (`ψ(χ)`). -/
@[expose, simp]
def fill : NecForm A P → Formula A P → Formula A P
  | .hole, χ => χ
  | .imp φ ψ, χ => φ.imp (ψ.fill χ)
  | .know a ψ, χ => .know a (ψ.fill χ)
  | .ann φ ψ, χ => .ann φ (ψ.fill χ)

/-- Set of propositional variables occurring in the context of a necessity form. -/
@[expose, simp]
def varSet : NecForm A P → Set P
  | .hole => ∅
  | .imp φ ψ => φ.varSet ∪ ψ.varSet
  | .know _ ψ => ψ.varSet
  | .ann φ ψ => φ.varSet ∪ ψ.varSet

/-- Finite set of propositional variables occurring in the context of a necessity form. -/
@[expose, simp]
def vars [DecidableEq P] : NecForm A P → Finset P
  | .hole => ∅
  | .imp φ ψ => φ.vars ∪ ψ.vars
  | .know _ ψ => ψ.vars
  | .ann φ ψ => φ.vars ∪ ψ.vars

/-- Rename atoms throughout a necessity form along `f : P → Q`. -/
@[expose, simp]
def mapAtom (f : P → Q) : NecForm A P → NecForm A Q
  | .hole => .hole
  | .imp φ ψ => .imp (φ.mapAtom f) (ψ.mapAtom f)
  | .know a ψ => .know a (ψ.mapAtom f)
  | .ann φ ψ => .ann (φ.mapAtom f) (ψ.mapAtom f)

/-- Substitute formulas for atoms throughout a necessity form along `f : P → Formula A Q`. -/
@[expose, simp]
def bindAtom (f : P → Formula A Q) : NecForm A P → NecForm A Q
  | .hole => .hole
  | .imp φ ψ => .imp (φ.bindAtom f) (ψ.bindAtom f)
  | .know a ψ => .know a (ψ.bindAtom f)
  | .ann φ ψ => .ann (φ.bindAtom f) (ψ.bindAtom f)

/-- Dual possibility form `ψ̄{♯}` (`3bapal.tex:390`) obtained by replacing `→`, `K_a`, `[φ]` with
`∧`, `K̂_a`, `⟨φ⟩`. -/
@[expose, simp]
def dual : NecForm A P → PosForm A P
  | .hole => .hole
  | .imp φ ψ => .and φ ψ.dual
  | .know a ψ => .hatK a ψ.dual
  | .ann φ ψ => .diaAnn φ ψ.dual

@[simp]
lemma varSet_fill (ψ : NecForm A P) (χ : Formula A P) :
    (ψ.fill χ).varSet = ψ.varSet ∪ χ.varSet := by
  induction ψ <;> simp_all [Set.union_assoc]

/-- Membership in `NecForm.vars` agrees with `NecForm.varSet`. -/
lemma mem_vars_iff_mem_varSet [DecidableEq P] (ψ : NecForm A P) (p : P) :
    p ∈ ψ.vars ↔ p ∈ ψ.varSet := by
  induction ψ <;> simp_all [Formula.mem_vars_iff_mem_varSet]

@[simp]
lemma vars_fill [DecidableEq P] (ψ : NecForm A P) (χ : Formula A P) :
    (ψ.fill χ).vars = ψ.vars ∪ χ.vars := by
  ext p
  simp [Formula.mem_vars_iff_mem_varSet, mem_vars_iff_mem_varSet]

@[simp]
lemma fill_mapAtom (f : P → Q) (ψ : NecForm A P) (χ : Formula A P) :
    (ψ.mapAtom f).fill (χ.mapAtom f) = (ψ.fill χ).mapAtom f := by
  induction ψ <;> simp_all

@[simp]
lemma fill_bindAtom (f : P → Formula A Q) (ψ : NecForm A P) (χ : Formula A P) :
    (ψ.bindAtom f).fill (χ.bindAtom f) = (ψ.fill χ).bindAtom f := by
  induction ψ <;> simp_all

end Basic

end NecForm

namespace PosForm

section Basic

variable {A : Type u} {P : Type v} {Q : Type w}

instance instInhabited : Inhabited (PosForm A P) :=
  ⟨.hole⟩

/-- Instantiate the hole `♯` of a possibility form with `χ` (`ψ{χ}`). -/
@[expose, simp]
def fill : PosForm A P → Formula A P → Formula A P
  | .hole, χ => χ
  | .and φ ψ, χ => φ.and (ψ.fill χ)
  | .hatK a ψ, χ => Formula.hatK a (ψ.fill χ)
  | .diaAnn φ ψ, χ => Formula.diaAnn φ (ψ.fill χ)

/-- Set of propositional variables occurring in the context of a possibility form. -/
@[expose, simp]
def varSet : PosForm A P → Set P
  | .hole => ∅
  | .and φ ψ => φ.varSet ∪ ψ.varSet
  | .hatK _ ψ => ψ.varSet
  | .diaAnn φ ψ => φ.varSet ∪ ψ.varSet

/-- Finite set of propositional variables occurring in the context of a possibility form. -/
@[expose, simp]
def vars [DecidableEq P] : PosForm A P → Finset P
  | .hole => ∅
  | .and φ ψ => φ.vars ∪ ψ.vars
  | .hatK _ ψ => ψ.vars
  | .diaAnn φ ψ => φ.vars ∪ ψ.vars

/-- Rename atoms throughout a possibility form along `f : P → Q`. -/
@[expose, simp]
def mapAtom (f : P → Q) : PosForm A P → PosForm A Q
  | .hole => .hole
  | .and φ ψ => .and (φ.mapAtom f) (ψ.mapAtom f)
  | .hatK a ψ => .hatK a (ψ.mapAtom f)
  | .diaAnn φ ψ => .diaAnn (φ.mapAtom f) (ψ.mapAtom f)

/-- Substitute formulas for atoms throughout a possibility form along `f : P → Formula A Q`. -/
@[expose, simp]
def bindAtom (f : P → Formula A Q) : PosForm A P → PosForm A Q
  | .hole => .hole
  | .and φ ψ => .and (φ.bindAtom f) (ψ.bindAtom f)
  | .hatK a ψ => .hatK a (ψ.bindAtom f)
  | .diaAnn φ ψ => .diaAnn (φ.bindAtom f) (ψ.bindAtom f)

@[simp]
lemma varSet_fill (ψ : PosForm A P) (χ : Formula A P) :
    (ψ.fill χ).varSet = ψ.varSet ∪ χ.varSet := by
  induction ψ <;> simp_all [Set.union_assoc]

/-- Membership in `PosForm.vars` agrees with `PosForm.varSet`. -/
lemma mem_vars_iff_mem_varSet [DecidableEq P] (ψ : PosForm A P) (p : P) :
    p ∈ ψ.vars ↔ p ∈ ψ.varSet := by
  induction ψ <;> simp_all [Formula.mem_vars_iff_mem_varSet]

@[simp]
lemma vars_fill [DecidableEq P] (ψ : PosForm A P) (χ : Formula A P) :
    (ψ.fill χ).vars = ψ.vars ∪ χ.vars := by
  ext p
  simp [Formula.mem_vars_iff_mem_varSet, mem_vars_iff_mem_varSet]

@[simp]
lemma fill_mapAtom (f : P → Q) (ψ : PosForm A P) (χ : Formula A P) :
    (ψ.mapAtom f).fill (χ.mapAtom f) = (ψ.fill χ).mapAtom f := by
  induction ψ <;> simp_all

@[simp]
lemma fill_bindAtom (f : P → Formula A Q) (ψ : PosForm A P) (χ : Formula A P) :
    (ψ.bindAtom f).fill (χ.bindAtom f) = (ψ.fill χ).bindAtom f := by
  induction ψ <;> simp_all

@[simp]
lemma varSet_dual (ψ : NecForm A P) : ψ.dual.varSet = ψ.varSet := by
  induction ψ <;> simp_all

@[simp]
lemma vars_dual [DecidableEq P] (ψ : NecForm A P) : ψ.dual.vars = ψ.vars := by
  ext p
  simp [mem_vars_iff_mem_varSet, NecForm.mem_vars_iff_mem_varSet]

@[simp]
lemma mapAtom_dual (f : P → Q) (ψ : NecForm A P) :
    (ψ.mapAtom f).dual = ψ.dual.mapAtom f := by
  induction ψ <;> simp_all

@[simp]
lemma bindAtom_dual (f : P → Formula A Q) (ψ : NecForm A P) :
    (ψ.bindAtom f).dual = ψ.dual.bindAtom f := by
  induction ψ <;> simp_all

end Basic

end PosForm

end Papers.arxiv_1712_05310
