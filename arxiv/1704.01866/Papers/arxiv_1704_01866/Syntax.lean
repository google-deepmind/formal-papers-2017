module

public import PaperLib.Logic.Intuitionistic.Kripke
public import Mathlib.Order.UpperLower.Basic

import Mathlib.Data.List.Basic

/-!
# Syntax, Resolutions, and Intuitionistic Kripke Team Semantics for $\mathsf{InqI}$

Core syntax, standard-formula embedding, resolutions, and intuitionistic Kripke team semantics for
the intuitionistic inquisitive logic $\mathsf{InqI}$ of Ciardelli, Iemhoff, and Yang
(*Questions and dependency in intuitionistic logic*, `arXiv:1704.01866v1`).

## Main declarations

- `Papers.arxiv_1704_01866.Formula`, `Papers.arxiv_1704_01866.Formula.neg`,
  `Papers.arxiv_1704_01866.Formula.top`, `Papers.arxiv_1704_01866.Formula.biimp`,
  `Papers.arxiv_1704_01866.Formula.polar`, `Papers.arxiv_1704_01866.Formula.depFormula`,
  `Papers.arxiv_1704_01866.Formula.depAtom`, `Papers.arxiv_1704_01866.Formula.IsStandard`,
  `Papers.arxiv_1704_01866.Formula.IsLorFree`, `Papers.arxiv_1704_01866.Formula.NoLoriInImp`,
  `Papers.arxiv_1704_01866.Formula.ofIntFormula`, `Papers.arxiv_1704_01866.Formula.toIntFormula`,
  `Papers.arxiv_1704_01866.Formula.stdVariant`: syntax of $\mathcal{L}$, standard fragment
  $\mathcal{L}_!$, and the $\lor$-free fragment $\mathsf{InqI}^-$.
- `Papers.arxiv_1704_01866.Formula.bigAnd`, `Papers.arxiv_1704_01866.Formula.bigLor`,
  `Papers.arxiv_1704_01866.Formula.bigLori`, `Papers.arxiv_1704_01866.Formula.resolutions`,
  `Papers.arxiv_1704_01866.Formula.resolutions_nodup`,
  `Papers.arxiv_1704_01866.Formula.resolutions_ne_nil`,
  `Papers.arxiv_1704_01866.Formula.isStandard_of_mem_resolutions`,
  `Papers.arxiv_1704_01866.Formula.resolutions_of_isStandard`,
  `Papers.arxiv_1704_01866.Formula.negTrans`: deduplicated finite resolution sets
  $\mathcal{R}(\varphi)$ of standard formulas and negative resolution translation $\varphi^n$.
- `Papers.arxiv_1704_01866.KripkeModel`, `Papers.arxiv_1704_01866.upwardClosure`,
  `Papers.arxiv_1704_01866.Supports`, `Papers.arxiv_1704_01866.Truth`,
  `Papers.arxiv_1704_01866.truthValue`, `Papers.arxiv_1704_01866.IsTruthConditional`,
  `Papers.arxiv_1704_01866.Entails`, `Papers.arxiv_1704_01866.Valid`,
  `Papers.arxiv_1704_01866.Equiv`: intuitionistic Kripke models $(W, \le, V)$, team extensions
  $t' \subseteq R[t]$, support semantics $M, t \models \varphi$, world truth $M, w \models \varphi$,
  partial truth values $T(w, \varphi)$, truth-conditionality, semantic entailment, validity, and
  equivalence.

## Source correspondence

Corresponds to `QDilL_arXiv.tex` (`arXiv:1704.01866v1`):
- Section 2.2 (Definition 2.7, lines 502–520): `Formula`, `Formula.neg`, `Formula.polar`,
  `Formula.depAtom`.
- Section 2.3 (Definitions 2.10 and 2.13, lines 773–799): `Formula.stdVariant`,
  `Formula.resolutions`, `Formula.resolutions_nodup`.
- Section 3.1 (Definitions 3.1–3.4, 3.6–3.7, and 3.9, lines 924–1062): `KripkeModel`,
  `upwardClosure`, `IsTeamExtension`, `Supports`, `Truth`, `truthValue`, `IsTruthConditional`.
- Section 3.2 (Definition 3.12, lines 1132–1136): `.lori` clause of `Supports`.
- Section 4.1 (Definition 4.1, lines 1605–1607): `Entails`, `Valid`, `Equiv`.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_1704_01866

/-! ### Language $\mathcal{L}$ and Syntactic Fragments -/

/-- Formulas of the propositional inquisitive language $\mathcal{L}$ over atoms `P : Type u`,
generated from atoms `var p` and falsum `bot` by conjunction `and` ($\land$), standard
disjunction `lor` ($\lor$), implication `imp` ($\to$), and inquisitive disjunction `lori`
($\mathbin{\!\rotatebox[origin=c]{-90}{$\geqslant$}\!}$). -/
inductive Formula (P : Type u) : Type u where
  /-- Atomic proposition `p : P`. -/
  | var (p : P) : Formula P
  /-- Falsum constant `⊥`. -/
  | bot : Formula P
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : Formula P) : Formula P
  /-- Standard (tensor) disjunction `φ ∨ ψ`. -/
  | lor (φ ψ : Formula P) : Formula P
  /-- Intuitionistic implication `φ → ψ`. -/
  | imp (φ ψ : Formula P) : Formula P
  /-- Inquisitive disjunction `φ ⩖ ψ`. -/
  | lori (φ ψ : Formula P) : Formula P
  deriving DecidableEq

namespace Formula
section Syntax
variable {P : Type u} {Q : Type v}

/-- `Formula P` is inhabited by `bot`. -/
instance instInhabited : Inhabited (Formula P) := ⟨bot⟩

/-- Syntactic negation `¬ φ := φ → ⊥`. -/
def neg (φ : Formula P) : Formula P := imp φ bot
/-- Definitional unfolding of `Formula.neg`. -/
lemma neg_def (φ : Formula P) : φ.neg = imp φ bot := rfl

/-- Syntactic verum `⊤ := ⊥ → ⊥`. -/
def top : Formula P := imp bot bot
/-- Definitional unfolding of `Formula.top`. -/
lemma top_def : (top : Formula P) = imp bot bot := rfl

/-- Syntactic bi-implication `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def biimp (φ ψ : Formula P) : Formula P := and (imp φ ψ) (imp ψ φ)
/-- Definitional unfolding of `Formula.biimp`. -/
lemma biimp_def (φ ψ : Formula P) : φ.biimp ψ = and (imp φ ψ) (imp ψ φ) := rfl

/-- Polar question abbreviation `?φ := φ ⩖ ¬φ`. -/
def polar (φ : Formula P) : Formula P := lori φ φ.neg
/-- Definitional unfolding of `Formula.polar`. -/
lemma polar_def (φ : Formula P) : φ.polar = lori φ φ.neg := rfl

/-- Finite conjunction `⋀ l` of a list of formulas (folding to `⊤` on `[]`). -/
def bigAnd : List (Formula P) → Formula P
  | [] => top
  | [φ] => φ
  | φ :: ψ :: l => and φ (bigAnd (ψ :: l))

/-- Definitional lemmas for `Formula.bigAnd`. -/
@[simp, grind =] lemma bigAnd_nil : (bigAnd ([] : List (Formula P))) = top := rfl
@[simp, grind =] lemma bigAnd_singleton (φ : Formula P) : bigAnd [φ] = φ := rfl
@[simp, grind =] lemma bigAnd_cons_cons (φ ψ : Formula P) (l : List (Formula P)) :
    bigAnd (φ :: ψ :: l) = and φ (bigAnd (ψ :: l)) := rfl

/-- Finite standard disjunction `⋁ l` of a list of formulas (folding to `⊥` on `[]`). -/
def bigLor : List (Formula P) → Formula P
  | [] => bot
  | [φ] => φ
  | φ :: ψ :: l => lor φ (bigLor (ψ :: l))

@[simp, grind =] lemma bigLor_nil : (bigLor ([] : List (Formula P))) = bot := rfl
@[simp, grind =] lemma bigLor_singleton (φ : Formula P) : bigLor [φ] = φ := rfl
@[simp, grind =] lemma bigLor_cons_cons (φ ψ : Formula P) (l : List (Formula P)) :
    bigLor (φ :: ψ :: l) = lor φ (bigLor (ψ :: l)) := rfl

/-- Finite inquisitive disjunction `⩖ l` of a list of formulas (folding to `⊥` on `[]`). -/
def bigLori : List (Formula P) → Formula P
  | [] => bot
  | [φ] => φ
  | φ :: ψ :: l => lori φ (bigLori (ψ :: l))

@[simp, grind =] lemma bigLori_nil : (bigLori ([] : List (Formula P))) = bot := rfl
@[simp, grind =] lemma bigLori_singleton (φ : Formula P) : bigLori [φ] = φ := rfl
@[simp, grind =] lemma bigLori_cons_cons (φ ψ : Formula P) (l : List (Formula P)) :
    bigLori (φ :: ψ :: l) = lori φ (bigLori (ψ :: l)) := rfl

/-- Generalized dependence formula `=(α₁, ..., αₙ, β) := (?α₁ ∧ ... ∧ ?αₙ) → ?β`. -/
def depFormula (αs : List (Formula P)) (β : Formula P) : Formula P :=
  imp (bigAnd (αs.map polar)) (polar β)

/-- Definitional unfolding of `Formula.depFormula`. -/
lemma depFormula_def (αs : List (Formula P)) (β : Formula P) :
    depFormula αs β = imp (bigAnd (αs.map polar)) (polar β) := rfl

/-- Propositional dependence atom `=(p₁, ..., pₙ, q) := (?p₁ ∧ ... ∧ ?pₙ) → ?q`. -/
def depAtom (ps : List P) (q : P) : Formula P :=
  depFormula (ps.map var) (var q)

/-- Definitional unfolding of `Formula.depAtom`. -/
lemma depAtom_def (ps : List P) (q : P) :
    depAtom ps q = depFormula (ps.map var) (var q) := rfl

/-- Standard formulas $\mathcal{L}_!$: formulas containing no inquisitive disjunction `.lori`. -/
def IsStandard : Formula P → Prop
  | var _ | bot => True
  | and φ ψ | lor φ ψ | imp φ ψ => φ.IsStandard ∧ ψ.IsStandard
  | lori _ _ => False

/-- Definitional unfolding of `Formula.IsStandard`. -/
lemma isStandard_def (φ : Formula P) :
    φ.IsStandard = match φ with
      | var _ | bot => True
      | and ψ χ | lor ψ χ | imp ψ χ => ψ.IsStandard ∧ χ.IsStandard
      | lori _ _ => False := by cases φ <;> rfl

@[simp] lemma isStandard_var (p : P) : (var p).IsStandard := trivial
@[simp] lemma isStandard_bot : (bot : Formula P).IsStandard := trivial
@[simp, grind =] lemma isStandard_and (φ ψ : Formula P) :
    (and φ ψ).IsStandard ↔ φ.IsStandard ∧ ψ.IsStandard := Iff.rfl
@[simp, grind =] lemma isStandard_lor (φ ψ : Formula P) :
    (lor φ ψ).IsStandard ↔ φ.IsStandard ∧ ψ.IsStandard := Iff.rfl
@[simp, grind =] lemma isStandard_imp (φ ψ : Formula P) :
    (imp φ ψ).IsStandard ↔ φ.IsStandard ∧ ψ.IsStandard := Iff.rfl
@[simp, grind =] lemma isStandard_lori (φ ψ : Formula P) :
    (lori φ ψ).IsStandard ↔ False := Iff.rfl
@[simp] lemma isStandard_top : (top : Formula P).IsStandard := ⟨trivial, trivial⟩
@[simp, grind =] lemma isStandard_neg (φ : Formula P) : φ.neg.IsStandard ↔ φ.IsStandard := by
  simp [neg_def]
@[simp, grind =] lemma isStandard_biimp (φ ψ : Formula P) :
    (φ.biimp ψ).IsStandard ↔ φ.IsStandard ∧ ψ.IsStandard := by
  simp only [biimp_def, isStandard_and, isStandard_imp]; tauto

/-- Standardness of finite conjunctions `bigAnd l`. -/
theorem isStandard_bigAnd {l : List (Formula P)} (hl : ∀ φ ∈ l, φ.IsStandard) :
    (bigAnd l).IsStandard := by
  induction l with
  | nil => exact isStandard_top
  | cons a t ih =>
    cases t with
    | nil => exact hl a (List.mem_cons_self ..)
    | cons b t' =>
      exact ⟨hl a (List.mem_cons_self ..), ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)⟩

/-- Standardness of finite standard disjunctions `bigLor l`. -/
theorem isStandard_bigLor {l : List (Formula P)} (hl : ∀ φ ∈ l, φ.IsStandard) :
    (bigLor l).IsStandard := by
  induction l with
  | nil => exact isStandard_bot
  | cons a t ih =>
    cases t with
    | nil => exact hl a (List.mem_cons_self ..)
    | cons b t' =>
      exact ⟨hl a (List.mem_cons_self ..), ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)⟩

/-- The $\lor$-free fragment $\mathsf{InqI}^-$: formulas containing no standard disjunction
`.lor`. -/
def IsLorFree : Formula P → Prop
  | var _ | bot => True
  | and φ ψ | imp φ ψ | lori φ ψ => φ.IsLorFree ∧ ψ.IsLorFree
  | lor _ _ => False

/-- Definitional unfolding of `Formula.IsLorFree`. -/
lemma isLorFree_def (φ : Formula P) :
    φ.IsLorFree = match φ with
      | var _ | bot => True
      | and ψ χ | imp ψ χ | lori ψ χ => ψ.IsLorFree ∧ χ.IsLorFree
      | lor _ _ => False := by cases φ <;> rfl

@[simp] lemma isLorFree_var (p : P) : (var p).IsLorFree := trivial
@[simp] lemma isLorFree_bot : (bot : Formula P).IsLorFree := trivial
@[simp, grind =] lemma isLorFree_and (φ ψ : Formula P) :
    (and φ ψ).IsLorFree ↔ φ.IsLorFree ∧ ψ.IsLorFree := Iff.rfl
@[simp, grind =] lemma isLorFree_lor (φ ψ : Formula P) :
    (lor φ ψ).IsLorFree ↔ False := Iff.rfl
@[simp, grind =] lemma isLorFree_imp (φ ψ : Formula P) :
    (imp φ ψ).IsLorFree ↔ φ.IsLorFree ∧ ψ.IsLorFree := Iff.rfl
@[simp, grind =] lemma isLorFree_lori (φ ψ : Formula P) :
    (lori φ ψ).IsLorFree ↔ φ.IsLorFree ∧ ψ.IsLorFree := Iff.rfl
@[simp] lemma isLorFree_top : (top : Formula P).IsLorFree := ⟨trivial, trivial⟩
@[simp, grind =] lemma isLorFree_neg (φ : Formula P) : φ.neg.IsLorFree ↔ φ.IsLorFree := by
  simp [neg_def]

/-- `IsLorFree` is preserved by `bigAnd`. -/
theorem isLorFree_bigAnd {l : List (Formula P)} (hl : ∀ φ ∈ l, φ.IsLorFree) :
    (bigAnd l).IsLorFree := by
  induction l with
  | nil => exact isLorFree_top
  | cons a t ih =>
    cases t with
    | nil => exact hl a (List.mem_cons_self ..)
    | cons b t' =>
      exact ⟨hl a (List.mem_cons_self ..), ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)⟩

/-- `IsLorFree` is preserved by `bigLori`. -/
theorem isLorFree_bigLori {l : List (Formula P)} (hl : ∀ φ ∈ l, φ.IsLorFree) :
    (bigLori l).IsLorFree := by
  induction l with
  | nil => exact isLorFree_bot
  | cons a t ih =>
    cases t with
    | nil => exact hl a (List.mem_cons_self ..)
    | cons b t' =>
      exact ⟨hl a (List.mem_cons_self ..), ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)⟩

/-- No occurrence of inquisitive disjunction `.lori` lies within the scope of an implication
`.imp`. -/
def NoLoriInImp : Formula P → Prop
  | var _ | bot => True
  | and φ ψ | lor φ ψ | lori φ ψ => φ.NoLoriInImp ∧ ψ.NoLoriInImp
  | imp φ ψ => φ.IsStandard ∧ ψ.IsStandard

/-- Definitional unfolding of `Formula.NoLoriInImp`. -/
lemma noLoriInImp_def (φ : Formula P) :
    φ.NoLoriInImp = match φ with
      | var _ | bot => True
      | and ψ χ | lor ψ χ | lori ψ χ => ψ.NoLoriInImp ∧ χ.NoLoriInImp
      | imp ψ χ => ψ.IsStandard ∧ χ.IsStandard := by cases φ <;> rfl

@[simp] lemma noLoriInImp_var (p : P) : (var p).NoLoriInImp := trivial
@[simp] lemma noLoriInImp_bot : (bot : Formula P).NoLoriInImp := trivial
@[simp, grind =] lemma noLoriInImp_and (φ ψ : Formula P) :
    (and φ ψ).NoLoriInImp ↔ φ.NoLoriInImp ∧ ψ.NoLoriInImp := Iff.rfl
@[simp, grind =] lemma noLoriInImp_lor (φ ψ : Formula P) :
    (lor φ ψ).NoLoriInImp ↔ φ.NoLoriInImp ∧ ψ.NoLoriInImp := Iff.rfl
@[simp, grind =] lemma noLoriInImp_lori (φ ψ : Formula P) :
    (lori φ ψ).NoLoriInImp ↔ φ.NoLoriInImp ∧ ψ.NoLoriInImp := Iff.rfl
@[simp, grind =] lemma noLoriInImp_imp (φ ψ : Formula P) :
    (imp φ ψ).NoLoriInImp ↔ φ.IsStandard ∧ ψ.IsStandard := Iff.rfl

/-- Every standard formula has no `.lori` inside an implication. -/
theorem IsStandard.noLoriInImp {φ : Formula P} (h : φ.IsStandard) : φ.NoLoriInImp := by
  induction φ with
  | var _ | bot => trivial
  | and _ _ ih₁ ih₂ | lor _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | imp _ _ _ _ => exact h
  | lori _ _ => exact h.elim

/-- Any `bigLori` of standard formulas satisfies `NoLoriInImp`. -/
theorem noLoriInImp_bigLori_of_isStandard {l : List (Formula P)}
    (hl : ∀ φ ∈ l, φ.IsStandard) : (bigLori l).NoLoriInImp := by
  induction l with
  | nil => exact noLoriInImp_bot
  | cons a t ih =>
    cases t with
    | nil => exact (hl a (List.mem_cons_self ..)).noLoriInImp
    | cons b t' =>
      exact ⟨(hl a (List.mem_cons_self ..)).noLoriInImp,
        ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)⟩

/-- Embedding of intuitionistic propositional formulas `IntFormula P` as standard formulas of
`Formula P`. -/
def ofIntFormula : IntFormula P → Formula P
  | .var p => var p
  | .bot => bot
  | .and φ ψ => and (ofIntFormula φ) (ofIntFormula ψ)
  | .or φ ψ => lor (ofIntFormula φ) (ofIntFormula ψ)
  | .imp φ ψ => imp (ofIntFormula φ) (ofIntFormula ψ)

@[simp, grind =] lemma ofIntFormula_var (p : P) : ofIntFormula (.var p) = var p := rfl
@[simp, grind =] lemma ofIntFormula_bot : ofIntFormula (.bot : IntFormula P) = bot := rfl
@[simp, grind =] lemma ofIntFormula_and (φ ψ : IntFormula P) :
    ofIntFormula (φ.and ψ) = and (ofIntFormula φ) (ofIntFormula ψ) := rfl
@[simp, grind =] lemma ofIntFormula_or (φ ψ : IntFormula P) :
    ofIntFormula (φ.or ψ) = lor (ofIntFormula φ) (ofIntFormula ψ) := rfl
@[simp, grind =] lemma ofIntFormula_imp (φ ψ : IntFormula P) :
    ofIntFormula (φ.imp ψ) = imp (ofIntFormula φ) (ofIntFormula ψ) := rfl
@[simp, grind =] lemma ofIntFormula_neg (φ : IntFormula P) :
    ofIntFormula φ.neg = (ofIntFormula φ).neg := rfl
@[simp, grind =] lemma ofIntFormula_top :
    ofIntFormula (.top : IntFormula P) = top := rfl

/-- Every embedded `IntFormula P` is standard. -/
@[simp] theorem isStandard_ofIntFormula (φ : IntFormula P) : (ofIntFormula φ).IsStandard := by
  induction φ <;> simp [*]

/-- Retraction `Formula P → IntFormula P` replacing `.lori` with `.or`. -/
def toIntFormula : Formula P → IntFormula P
  | var p => .var p
  | bot => .bot
  | and φ ψ => .and φ.toIntFormula ψ.toIntFormula
  | lor φ ψ => .or φ.toIntFormula ψ.toIntFormula
  | imp φ ψ => .imp φ.toIntFormula ψ.toIntFormula
  | lori φ ψ => .or φ.toIntFormula ψ.toIntFormula

@[simp, grind =] lemma toIntFormula_var (p : P) : (var p).toIntFormula = .var p := rfl
@[simp, grind =] lemma toIntFormula_bot : (bot : Formula P).toIntFormula = .bot := rfl
@[simp, grind =] lemma toIntFormula_and (φ ψ : Formula P) :
    (and φ ψ).toIntFormula = .and φ.toIntFormula ψ.toIntFormula := rfl
@[simp, grind =] lemma toIntFormula_lor (φ ψ : Formula P) :
    (lor φ ψ).toIntFormula = .or φ.toIntFormula ψ.toIntFormula := rfl
@[simp, grind =] lemma toIntFormula_imp (φ ψ : Formula P) :
    (imp φ ψ).toIntFormula = .imp φ.toIntFormula ψ.toIntFormula := rfl
@[simp, grind =] lemma toIntFormula_lori (φ ψ : Formula P) :
    (lori φ ψ).toIntFormula = .or φ.toIntFormula ψ.toIntFormula := rfl
@[simp, grind =] lemma toIntFormula_neg (φ : Formula P) :
    φ.neg.toIntFormula = φ.toIntFormula.neg := rfl
@[simp, grind =] lemma toIntFormula_top :
    (top : Formula P).toIntFormula = .top := rfl

/-- `toIntFormula` is a left inverse to `ofIntFormula`. -/
@[simp] theorem toIntFormula_ofIntFormula (φ : IntFormula P) :
    (ofIntFormula φ).toIntFormula = φ := by
  induction φ <;> simp [*]

/-- `ofIntFormula` is injective. -/
theorem ofIntFormula_injective : Function.Injective (ofIntFormula (P := P)) :=
  Function.LeftInverse.injective toIntFormula_ofIntFormula

/-- On standard formulas, `ofIntFormula ∘ toIntFormula` is the identity. -/
theorem ofIntFormula_toIntFormula {φ : Formula P} (h : φ.IsStandard) :
    ofIntFormula φ.toIntFormula = φ := by
  induction φ with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ | lor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp [ih₁ h.1, ih₂ h.2]
  | lori _ _ => exact h.elim

/-- Standard formulas are precisely the range of `ofIntFormula`. -/
theorem isStandard_iff_exists_ofIntFormula {φ : Formula P} :
    φ.IsStandard ↔ ∃ α : IntFormula P, ofIntFormula α = φ :=
  ⟨fun h ↦ ⟨φ.toIntFormula, ofIntFormula_toIntFormula h⟩,
    fun ⟨α, hα⟩ ↦ hα ▸ isStandard_ofIntFormula α⟩

/-- Standard variant $\varphi^s \in \mathcal{L}_!$ obtained by replacing every $\mathbin{\lori}$
by $\lor$. -/
def stdVariant (φ : Formula P) : Formula P := ofIntFormula φ.toIntFormula

/-- Definitional unfolding of `Formula.stdVariant`. -/
lemma stdVariant_def (φ : Formula P) : φ.stdVariant = ofIntFormula φ.toIntFormula := rfl

@[simp, grind =] lemma stdVariant_var (p : P) : (var p).stdVariant = var p := rfl
@[simp, grind =] lemma stdVariant_bot : (bot : Formula P).stdVariant = bot := rfl
@[simp, grind =] lemma stdVariant_and (φ ψ : Formula P) :
    (and φ ψ).stdVariant = and φ.stdVariant ψ.stdVariant := rfl
@[simp, grind =] lemma stdVariant_lor (φ ψ : Formula P) :
    (lor φ ψ).stdVariant = lor φ.stdVariant ψ.stdVariant := rfl
@[simp, grind =] lemma stdVariant_imp (φ ψ : Formula P) :
    (imp φ ψ).stdVariant = imp φ.stdVariant ψ.stdVariant := rfl
@[simp, grind =] lemma stdVariant_lori (φ ψ : Formula P) :
    (lori φ ψ).stdVariant = lor φ.stdVariant ψ.stdVariant := rfl

/-- The standard variant $\varphi^s$ is always a standard formula. -/
@[simp] theorem isStandard_stdVariant (φ : Formula P) : φ.stdVariant.IsStandard :=
  isStandard_ofIntFormula φ.toIntFormula

/-- On standard formulas, $\varphi^s = \varphi$. -/
theorem stdVariant_eq_self {φ : Formula P} (h : φ.IsStandard) : φ.stdVariant = φ :=
  ofIntFormula_toIntFormula h

/-- Set of propositional variables occurring in `φ : Formula P`. -/
def varSet : Formula P → Set P
  | var p => {p}
  | bot => ∅
  | and φ ψ | lor φ ψ | imp φ ψ | lori φ ψ => φ.varSet ∪ ψ.varSet

@[simp, grind =] lemma varSet_var (p : P) : (var p).varSet = {p} := rfl
@[simp, grind =] lemma varSet_bot : (bot : Formula P).varSet = ∅ := rfl
@[simp, grind =] lemma varSet_and (φ ψ : Formula P) :
    (and φ ψ).varSet = φ.varSet ∪ ψ.varSet := rfl
@[simp, grind =] lemma varSet_lor (φ ψ : Formula P) :
    (lor φ ψ).varSet = φ.varSet ∪ ψ.varSet := rfl
@[simp, grind =] lemma varSet_imp (φ ψ : Formula P) :
    (imp φ ψ).varSet = φ.varSet ∪ ψ.varSet := rfl
@[simp, grind =] lemma varSet_lori (φ ψ : Formula P) :
    (lori φ ψ).varSet = φ.varSet ∪ ψ.varSet := rfl

/-! ### Resolutions $\mathcal{R}(\varphi)$ -/

/-- All choice lists mapping each element of `xs` to an element of `ys`, producing conjunctions
`⋀ (x → f(x))`. -/
def impResLists : List (Formula P) → List (Formula P) → List (Formula P)
  | [], _ => [top]
  | [α], ys => ys.map (imp α)
  | α :: α' :: xs, ys =>
    ys.flatMap fun β ↦ (impResLists (α' :: xs) ys).map (and (imp α β))

@[simp, grind =] lemma impResLists_nil (ys : List (Formula P)) : impResLists [] ys = [top] := rfl
@[simp, grind =] lemma impResLists_singleton (α : Formula P) (ys : List (Formula P)) :
    impResLists [α] ys = ys.map (imp α) := rfl
@[simp, grind =] lemma impResLists_cons_cons (α α' : Formula P) (xs ys : List (Formula P)) :
    impResLists (α :: α' :: xs) ys =
      ys.flatMap fun β ↦ (impResLists (α' :: xs) ys).map (and (imp α β)) := rfl

/-- Nonemptiness of `impResLists xs ys` whenever `ys` is nonempty. -/
theorem impResLists_ne_nil (xs : List (Formula P)) {ys : List (Formula P)} (hys : ys ≠ []) :
    impResLists xs ys ≠ [] := by
  induction xs with
  | nil => simp [impResLists]
  | cons α t ih =>
    cases t with
    | nil => simp [impResLists, hys]
    | cons α' t' =>
      obtain ⟨β, hβ⟩ := List.exists_mem_of_ne_nil ys hys
      obtain ⟨γ, hγ⟩ := List.exists_mem_of_ne_nil _ ih
      exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨β, hβ, List.mem_map.mpr ⟨γ, hγ, rfl⟩⟩)

/-- Every formula in `impResLists xs ys` is standard when all formulas in `xs` and `ys` are. -/
theorem isStandard_of_mem_impResLists {xs ys : List (Formula P)}
    (hxs : ∀ α ∈ xs, α.IsStandard) (hys : ∀ β ∈ ys, β.IsStandard)
    {γ : Formula P} (hγ : γ ∈ impResLists xs ys) : γ.IsStandard := by
  induction xs generalizing γ with
  | nil =>
    simp only [impResLists, List.mem_singleton] at hγ
    exact hγ ▸ isStandard_top
  | cons α t ih =>
    cases t with
    | nil =>
      simp only [impResLists, List.mem_map] at hγ
      rcases hγ with ⟨β, hβ, rfl⟩
      exact ⟨hxs α (List.mem_cons_self ..), hys β hβ⟩
    | cons α' t' =>
      simp only [impResLists, List.mem_flatMap, List.mem_map] at hγ
      rcases hγ with ⟨β, hβ, δ, hδ, rfl⟩
      exact ⟨⟨hxs α (List.mem_cons_self ..), hys β hβ⟩,
        ih (fun x hx ↦ hxs x (List.mem_cons_of_mem _ hx)) hδ⟩

/-- Every formula in `impResLists xs ys` is `.lor`-free when all formulas in `xs` and `ys` are. -/
theorem isLorFree_of_mem_impResLists {xs ys : List (Formula P)}
    (hxs : ∀ α ∈ xs, α.IsLorFree) (hys : ∀ β ∈ ys, β.IsLorFree)
    {γ : Formula P} (hγ : γ ∈ impResLists xs ys) : γ.IsLorFree := by
  induction xs generalizing γ with
  | nil =>
    simp only [impResLists, List.mem_singleton] at hγ
    exact hγ ▸ isLorFree_top
  | cons α t ih =>
    cases t with
    | nil =>
      simp only [impResLists, List.mem_map] at hγ
      rcases hγ with ⟨β, hβ, rfl⟩
      exact ⟨hxs α (List.mem_cons_self ..), hys β hβ⟩
    | cons α' t' =>
      simp only [impResLists, List.mem_flatMap, List.mem_map] at hγ
      rcases hγ with ⟨β, hβ, δ, hδ, rfl⟩
      exact ⟨⟨hxs α (List.mem_cons_self ..), hys β hβ⟩,
        ih (fun x hx ↦ hxs x (List.mem_cons_of_mem _ hx)) hδ⟩

/-- Duplicate-free list union `listUnion l₁ l₂` appending those elements of `l₂` not already in
`l₁` (using classical membership decidability so no `[DecidableEq P]` binder is required). -/
noncomputable def listUnion (l₁ l₂ : List (Formula P)) : List (Formula P) := by
  classical
  exact l₁ ++ l₂.filter fun x ↦ !decide (x ∈ l₁)

@[simp, grind =] lemma mem_listUnion_iff {l₁ l₂ : List (Formula P)} {x : Formula P} :
    x ∈ listUnion l₁ l₂ ↔ x ∈ l₁ ∨ x ∈ l₂ := by
  classical
  unfold listUnion
  simp only [List.mem_append, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  exact ⟨fun h ↦ h.elim Or.inl fun h' ↦ Or.inr h'.1,
    fun h ↦ h.elim Or.inl fun hx₂ ↦ if hx₁ : x ∈ l₁ then Or.inl hx₁ else Or.inr ⟨hx₂, hx₁⟩⟩

/-- `listUnion l₁ l₂` is nonempty whenever `l₁` is nonempty. -/
theorem listUnion_ne_nil {l₁ : List (Formula P)} (l₂ : List (Formula P)) (hl₁ : l₁ ≠ []) :
    listUnion l₁ l₂ ≠ [] := by
  obtain ⟨α, hα⟩ := List.exists_mem_of_ne_nil l₁ hl₁
  exact List.ne_nil_of_mem (mem_listUnion_iff.mpr (Or.inl hα))

/-- `listUnion` preserves `List.Nodup` when both inputs satisfy `List.Nodup`. -/
theorem listUnion_nodup {l₁ l₂ : List (Formula P)} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) :
    (listUnion l₁ l₂).Nodup := by
  classical
  unfold listUnion
  refine List.Nodup.append h₁ (h₂.filter _) fun x hx₁ hx₂ ↦ ?_
  simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hx₂
  exact hx₂.2 hx₁

/-- Any injective function `f : Formula P → α` commutes with `listUnion` and filtered union. -/
theorem map_listUnion_eq {α : Type*} [DecidableEq α] {f : Formula P → α}
    (hf : Function.Injective f) (l₁ l₂ : List (Formula P)) :
    (listUnion l₁ l₂).map f =
      l₁.map f ++ (l₂.map f).filter (fun y ↦ !decide (y ∈ l₁.map f)) := by
  classical
  unfold listUnion
  rw [List.map_append, List.filter_map]
  congr 1
  congr 1
  refine List.filter_congr fun x _ ↦ ?_
  simp [Function.comp_apply, hf.eq_iff]

/-- `impResLists xs ys` preserves `List.Nodup` whenever `ys` has no duplicates. -/
theorem impResLists_nodup (xs : List (Formula P)) {ys : List (Formula P)} (hys : ys.Nodup) :
    (impResLists xs ys).Nodup := by
  induction xs with
  | nil => simp
  | cons α t ih =>
    cases t with
    | nil =>
      exact hys.map fun _ _ h ↦ by injection h
    | cons α' t' =>
      rw [impResLists_cons_cons, List.nodup_flatMap]
      refine ⟨fun β _ ↦ ih.map (fun _ _ h ↦ by injection h), ?_⟩
      refine hys.pairwise_of_forall_ne fun b₁ _ b₂ _ hbne ↦ List.disjoint_left.mpr ?_
      intro x hx₁ hx₂
      rcases List.mem_map.mp hx₁ with ⟨γ₁, _, rfl⟩
      rcases List.mem_map.mp hx₂ with ⟨_, _, heq⟩
      injection heq with h_imp _
      injection h_imp with _ hb
      exact hbne hb.symm

/-- Duplicate-free list of resolutions $\mathcal{R}(\varphi)$ of a formula $\varphi \in \mathcal{L}$
(matching the set definition of resolutions with $\mathcal{R}(\varphi \lori \psi) =
\mathcal{R}(\varphi) \cup \mathcal{R}(\psi)$ and $\mathcal{R}(\varphi \to \psi)$ indexed by genuine
functions $f : \mathcal{R}(\varphi) \to \mathcal{R}(\psi)$). -/
noncomputable def resolutions : Formula P → List (Formula P)
  | var p => [var p]
  | bot => [bot]
  | and φ ψ => φ.resolutions.flatMap fun α ↦ ψ.resolutions.map (and α)
  | lor φ ψ => φ.resolutions.flatMap fun α ↦ ψ.resolutions.map (lor α)
  | imp φ ψ => impResLists φ.resolutions ψ.resolutions
  | lori φ ψ => listUnion φ.resolutions ψ.resolutions

@[simp, grind =] lemma resolutions_var (p : P) : (var p).resolutions = [var p] := rfl
@[simp, grind =] lemma resolutions_bot : (bot : Formula P).resolutions = [bot] := rfl
@[simp, grind =] lemma resolutions_and (φ ψ : Formula P) :
    (and φ ψ).resolutions = φ.resolutions.flatMap fun α ↦ ψ.resolutions.map (and α) := rfl
@[simp, grind =] lemma resolutions_lor (φ ψ : Formula P) :
    (lor φ ψ).resolutions = φ.resolutions.flatMap fun α ↦ ψ.resolutions.map (lor α) := rfl
@[simp, grind =] lemma resolutions_imp (φ ψ : Formula P) :
    (imp φ ψ).resolutions = impResLists φ.resolutions ψ.resolutions := rfl
@[simp, grind =] lemma resolutions_lori (φ ψ : Formula P) :
    (lori φ ψ).resolutions = listUnion φ.resolutions ψ.resolutions := rfl

@[grind =] lemma mem_resolutions_lori {φ ψ α : Formula P} :
    α ∈ (lori φ ψ).resolutions ↔ α ∈ φ.resolutions ∨ α ∈ ψ.resolutions :=
  mem_listUnion_iff

/-- Every formula's resolution list `φ.resolutions` has no duplicate elements (`List.Nodup`), so it
faithfully represents the finite set $\mathcal{R}(\varphi)$. -/
theorem resolutions_nodup (φ : Formula P) : φ.resolutions.Nodup := by
  induction φ with
  | var _ | bot => simp
  | and ψ χ ih₁ ih₂ =>
    rw [resolutions_and, List.nodup_flatMap]
    refine ⟨fun α _ ↦ ih₂.map (fun _ _ h ↦ by injection h), ?_⟩
    refine ih₁.pairwise_of_forall_ne fun a₁ _ a₂ _ hane ↦ List.disjoint_left.mpr ?_
    intro x hx₁ hx₂
    rcases List.mem_map.mp hx₁ with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hx₂ with ⟨_, _, heq⟩
    injection heq with ha _
    exact hane ha.symm
  | lor ψ χ ih₁ ih₂ =>
    rw [resolutions_lor, List.nodup_flatMap]
    refine ⟨fun α _ ↦ ih₂.map (fun _ _ h ↦ by injection h), ?_⟩
    refine ih₁.pairwise_of_forall_ne fun a₁ _ a₂ _ hane ↦ List.disjoint_left.mpr ?_
    intro x hx₁ hx₂
    rcases List.mem_map.mp hx₁ with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hx₂ with ⟨_, _, heq⟩
    injection heq with ha _
    exact hane ha.symm
  | imp ψ χ _ ih₂ => exact impResLists_nodup ψ.resolutions ih₂
  | lori _ _ ih₁ ih₂ => exact listUnion_nodup ih₁ ih₂

/-- Every formula $\varphi \in \mathcal{L}$ has a nonempty list of resolutions. -/
theorem resolutions_ne_nil (φ : Formula P) : φ.resolutions ≠ [] := by
  induction φ with
  | var _ | bot => simp
  | and _ _ ih₁ ih₂ | lor _ _ ih₁ ih₂ =>
    obtain ⟨α, hα⟩ := List.exists_mem_of_ne_nil _ ih₁
    obtain ⟨β, hβ⟩ := List.exists_mem_of_ne_nil _ ih₂
    exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨α, hα, List.mem_map.mpr ⟨β, hβ, rfl⟩⟩)
  | imp _ _ _ ih₂ => exact impResLists_ne_nil _ ih₂
  | lori _ χ ih₁ _ => exact listUnion_ne_nil χ.resolutions ih₁

/-- Every resolution $\alpha \in \mathcal{R}(\varphi)$ is a standard formula. -/
theorem isStandard_of_mem_resolutions {φ : Formula P} {α : Formula P}
    (hα : α ∈ φ.resolutions) : α.IsStandard := by
  induction φ generalizing α with
  | var _ | bot =>
    simp only [resolutions, List.mem_singleton] at hα
    subst hα; trivial
  | and _ _ ih₁ ih₂ | lor _ _ ih₁ ih₂ =>
    simp only [resolutions, List.mem_flatMap, List.mem_map] at hα
    rcases hα with ⟨β, hβ, γ, hγ, rfl⟩
    exact ⟨ih₁ hβ, ih₂ hγ⟩
  | imp _ _ ih₁ ih₂ =>
    exact isStandard_of_mem_impResLists (fun _ h ↦ ih₁ h) (fun _ h ↦ ih₂ h) hα
  | lori _ _ ih₁ ih₂ =>
    rcases mem_listUnion_iff.mp hα with h | h
    · exact ih₁ h
    · exact ih₂ h

/-- Every resolution of a $\lor$-free formula is $\lor$-free. -/
theorem isLorFree_of_mem_resolutions {φ : Formula P} (hφ : φ.IsLorFree) {α : Formula P}
    (hα : α ∈ φ.resolutions) : α.IsLorFree := by
  induction φ generalizing α with
  | var _ | bot =>
    simp only [resolutions, List.mem_singleton] at hα
    subst hα; trivial
  | and _ _ ih₁ ih₂ =>
    simp only [resolutions, List.mem_flatMap, List.mem_map] at hα
    rcases hα with ⟨β, hβ, γ, hγ, rfl⟩
    exact ⟨ih₁ hφ.1 hβ, ih₂ hφ.2 hγ⟩
  | lor _ _ => exact hφ.elim
  | imp _ _ ih₁ ih₂ =>
    exact isLorFree_of_mem_impResLists (fun _ h ↦ ih₁ hφ.1 h) (fun _ h ↦ ih₂ hφ.2 h) hα
  | lori _ _ ih₁ ih₂ =>
    rcases mem_listUnion_iff.mp hα with h | h
    · exact ih₁ hφ.1 h
    · exact ih₂ hφ.2 h

/-- A standard formula $\alpha \in \mathcal{L}_!$ has singleton resolution list `[\alpha]`. -/
theorem resolutions_of_isStandard {α : Formula P} (hα : α.IsStandard) :
    α.resolutions = [α] := by
  induction α with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ => simp [ih₁ hα.1, ih₂ hα.2]
  | lor _ _ ih₁ ih₂ => simp [ih₁ hα.1, ih₂ hα.2]
  | imp _ _ ih₁ ih₂ => simp [ih₁ hα.1, ih₂ hα.2]
  | lori _ _ => exact hα.elim

/-- Negative (Glivenko-style) resolution translation
$\varphi^n := \neg\neg\alpha_1 \mathbin{\lori} \cdots \mathbin{\lori} \neg\neg\alpha_k$
where $\mathcal{R}(\varphi) = [\alpha_1, \dots, \alpha_k]$. -/
noncomputable def negTrans (φ : Formula P) : Formula P :=
  bigLori (φ.resolutions.map fun α ↦ α.neg.neg)

/-- Definitional unfolding of `Formula.negTrans`. -/
lemma negTrans_def (φ : Formula P) :
    φ.negTrans = bigLori (φ.resolutions.map fun α ↦ α.neg.neg) := rfl

/-- On a standard formula $\alpha$, $\alpha^n = \neg\neg\alpha$. -/
theorem negTrans_of_isStandard {α : Formula P} (hα : α.IsStandard) :
    α.negTrans = α.neg.neg := by
  rw [negTrans_def, resolutions_of_isStandard hα]
  rfl

end Syntax
end Formula

/-! ### Intuitionistic Kripke Models and Team Support Semantics -/

section Semantics
variable {P : Type u}

/-- An intuitionistic Kripke model $M = \langle W, R, V \rangle$ where $R$ is a partial order on
`W` and $V : P \to \mathrm{UpperSet}\, W$ is a persistent atomic valuation. -/
structure KripkeModel (P : Type u) : Type (max u (v + 1)) where
  /-- Carrier set of possible worlds $W$. -/
  World : Type v
  /-- Partial order $R$ on worlds (reflexive, antisymmetric, transitive). -/
  instPartialOrder : PartialOrder World
  /-- Persistent atomic valuation $V : P \to \mathrm{UpperSet}\, W$. -/
  val : P → UpperSet World

attribute [scoped instance] KripkeModel.instPartialOrder

/-- A team in an intuitionistic Kripke model `M` is a set of worlds `t : Set M.World`. -/
abbrev Team (M : KripkeModel.{u, v} P) : Type v := Set M.World

/-- Upward closure $R[t] = \{v \in W \mid \exists w \in t,\; w \le v\}$ of a team `t` in `M`. -/
def upwardClosure (M : KripkeModel.{u, v} P) (t : Team M) : Team M :=
  {v : M.World | ∃ w ∈ t, w ≤ v}

/-- Definitional unfolding of `upwardClosure`. -/
lemma upwardClosure_def (M : KripkeModel.{u, v} P) (t : Team M) :
    upwardClosure M t = {v : M.World | ∃ w ∈ t, w ≤ v} := rfl

@[simp, grind =] lemma mem_upwardClosure_iff {M : KripkeModel.{u, v} P} {t : Team M}
    {v : M.World} : v ∈ upwardClosure M t ↔ ∃ w ∈ t, w ≤ v := Iff.rfl

/-- Every team `t` is contained in its upward closure $R[t]$. -/
theorem subset_upwardClosure (M : KripkeModel.{u, v} P) (t : Team M) :
    t ⊆ upwardClosure M t := fun w hw ↦ ⟨w, hw, le_rfl⟩

/-- `upwardClosure` is monotone with respect to set inclusion. -/
theorem upwardClosure_mono {M : KripkeModel.{u, v} P} {s t : Team M} (hst : s ⊆ t) :
    upwardClosure M s ⊆ upwardClosure M t := fun _ ⟨w, hw, hle⟩ ↦ ⟨w, hst hw, hle⟩

/-- `upwardClosure` is idempotent: $R[R[t]] = R[t]$. -/
@[simp] theorem upwardClosure_idem (M : KripkeModel.{u, v} P) (t : Team M) :
    upwardClosure M (upwardClosure M t) = upwardClosure M t :=
  Set.Subset.antisymm
    (fun _ ⟨_, ⟨w, hw, hwu⟩, huv⟩ ↦ ⟨w, hw, hwu.trans huv⟩)
    (subset_upwardClosure M _)

/-- `upwardClosure M ∅ = ∅`. -/
@[simp] theorem upwardClosure_empty (M : KripkeModel.{u, v} P) :
    upwardClosure M ∅ = ∅ := by
  ext v; simp

/-- `upwardClosure M {w} = Set.Ici w`. -/
@[simp] theorem upwardClosure_singleton (M : KripkeModel.{u, v} P) (w : M.World) :
    upwardClosure M {w} = Set.Ici w := by
  ext v; simp

/-- `upwardClosure` distributes over binary unions. -/
@[simp] theorem upwardClosure_union (M : KripkeModel.{u, v} P) (s t : Team M) :
    upwardClosure M (s ∪ t) = upwardClosure M s ∪ upwardClosure M t := by
  ext v
  simp only [mem_upwardClosure_iff, Set.mem_union]
  exact ⟨fun ⟨w, hw, hle⟩ ↦ hw.elim (fun h ↦ Or.inl ⟨w, h, hle⟩) (fun h ↦ Or.inr ⟨w, h, hle⟩),
    fun h ↦ h.elim (fun ⟨w, hw, hle⟩ ↦ ⟨w, Or.inl hw, hle⟩)
      (fun ⟨w, hw, hle⟩ ↦ ⟨w, Or.inr hw, hle⟩)⟩

/-- `upwardClosure M t` is an upper set. -/
theorem isUpperSet_upwardClosure (M : KripkeModel.{u, v} P) (t : Team M) :
    IsUpperSet (upwardClosure M t) :=
  fun _ _ huv ⟨w, hw, hwu⟩ ↦ ⟨w, hw, hwu.trans huv⟩

/-- If `u` is upward-closed, then $R[u] = u$. -/
theorem upwardClosure_eq_of_isUpperSet {M : KripkeModel.{u, v} P} {u : Team M}
    (hu : IsUpperSet u) : upwardClosure M u = u :=
  Set.Subset.antisymm (fun _ ⟨_, hw, hle⟩ ↦ hu hle hw) (subset_upwardClosure M u)

/-- Team extension relation: $t'$ is an extension of $t$ in $M$ iff $t' \subseteq R[t]$. -/
def IsTeamExtension (M : KripkeModel.{u, v} P) (t t' : Team M) : Prop :=
  t' ⊆ upwardClosure M t

/-- Definitional unfolding of `IsTeamExtension`. -/
lemma isTeamExtension_def (M : KripkeModel.{u, v} P) (t t' : Team M) :
    IsTeamExtension M t t' = (t' ⊆ upwardClosure M t) := rfl

@[simp, grind =] lemma isTeamExtension_iff {M : KripkeModel.{u, v} P} {t t' : Team M} :
    IsTeamExtension M t t' ↔ t' ⊆ upwardClosure M t := Iff.rfl

/-- Team extension is transitive: if $s \subseteq R[t]$ and $r \subseteq R[s]$, then
$r \subseteq R[t]$. -/
theorem upwardClosure_subset_of_subset {M : KripkeModel.{u, v} P} {s t : Team M}
    (hs : s ⊆ upwardClosure M t) : upwardClosure M s ⊆ upwardClosure M t :=
  (upwardClosure_mono hs).trans (upwardClosure_idem M t).subset

/-- Intuitionistic inquisitive support relation $M, t \models \varphi$. -/
def Supports (M : KripkeModel.{u, v} P) (t : Team M) : Formula P → Prop
  | .var p => ∀ w ∈ t, w ∈ M.val p
  | .bot => t = ∅
  | .and φ ψ => Supports M t φ ∧ Supports M t ψ
  | .lor φ ψ => ∃ t₁ t₂ : Team M, t = t₁ ∪ t₂ ∧ Supports M t₁ φ ∧ Supports M t₂ ψ
  | .imp φ ψ => ∀ t' : Team M, t' ⊆ upwardClosure M t → Supports M t' φ → Supports M t' ψ
  | .lori φ ψ => Supports M t φ ∨ Supports M t ψ

@[simp, grind =] lemma supports_var (M : KripkeModel.{u, v} P) (t : Team M) (p : P) :
    Supports M t (.var p) ↔ ∀ w ∈ t, w ∈ M.val p := Iff.rfl
@[simp, grind =] lemma supports_bot (M : KripkeModel.{u, v} P) (t : Team M) :
    Supports M t .bot ↔ t = ∅ := Iff.rfl
@[simp, grind =] lemma supports_and (M : KripkeModel.{u, v} P) (t : Team M) (φ ψ : Formula P) :
    Supports M t (.and φ ψ) ↔ Supports M t φ ∧ Supports M t ψ := Iff.rfl
@[simp, grind =] lemma supports_lor (M : KripkeModel.{u, v} P) (t : Team M) (φ ψ : Formula P) :
    Supports M t (.lor φ ψ) ↔
      ∃ t₁ t₂ : Team M, t = t₁ ∪ t₂ ∧ Supports M t₁ φ ∧ Supports M t₂ ψ := Iff.rfl
@[simp, grind =] lemma supports_imp (M : KripkeModel.{u, v} P) (t : Team M) (φ ψ : Formula P) :
    Supports M t (.imp φ ψ) ↔
      ∀ t' : Team M, t' ⊆ upwardClosure M t → Supports M t' φ → Supports M t' ψ := Iff.rfl
@[simp, grind =] lemma supports_lori (M : KripkeModel.{u, v} P) (t : Team M) (φ ψ : Formula P) :
    Supports M t (.lori φ ψ) ↔ Supports M t φ ∨ Supports M t ψ := Iff.rfl
@[simp, grind =] lemma supports_neg (M : KripkeModel.{u, v} P) (t : Team M) (φ : Formula P) :
    Supports M t φ.neg ↔ ∀ t' : Team M, t' ⊆ upwardClosure M t → Supports M t' φ → t' = ∅ :=
  Iff.rfl
@[simp] lemma supports_top (M : KripkeModel.{u, v} P) (t : Team M) :
    Supports M t .top := fun _ _ h ↦ h
@[simp, grind =] lemma supports_polar (M : KripkeModel.{u, v} P) (t : Team M) (φ : Formula P) :
    Supports M t φ.polar ↔ Supports M t φ ∨ Supports M t φ.neg := Iff.rfl

/-- World-level truth $M, w \models \varphi$, defined as singleton team support
$M, \{w\} \models \varphi$. -/
def Truth (M : KripkeModel.{u, v} P) (w : M.World) (φ : Formula P) : Prop :=
  Supports M {w} φ

/-- Definitional unfolding of `Truth`. -/
lemma truth_def (M : KripkeModel.{u, v} P) (w : M.World) (φ : Formula P) :
    Truth M w φ = Supports M {w} φ := rfl

@[grind =] lemma truth_iff (M : KripkeModel.{u, v} P) (w : M.World) (φ : Formula P) :
    Truth M w φ ↔ Supports M {w} φ := Iff.rfl

/-- Partial truth-value function $T(w, \varphi) \in \mathrm{Option}\,\mathrm{Bool}$ at a world
`w` of `M`: `some true` if $M, w \models \varphi$, `some false` if $M, w \models \neg\varphi$,
and `none` otherwise. -/
noncomputable def truthValue (M : KripkeModel.{u, v} P) (w : M.World) (φ : Formula P) :
    Option Bool := by
  classical
  exact if Truth M w φ then some true else if Truth M w φ.neg then some false else none

/-- Definitional unfolding of `truthValue`. -/
theorem truthValue_def (M : KripkeModel.{u, v} P) (w : M.World) (φ : Formula P) :
    truthValue M w φ = by
      classical
      exact if Truth M w φ then some true else if Truth M w φ.neg then some false else none :=
  rfl

/-- Truth-conditionality: a formula $\varphi \in \mathcal{L}$ is
truth-conditional if for every intuitionistic Kripke model `M` (at universe `v`) and team `t`,
$M, t \models \varphi \iff \forall w \in t,\; M, w \models \varphi$. -/
def IsTruthConditional (φ : Formula P) : Prop :=
  ∀ (M : KripkeModel.{u, v} P) (t : Team M), Supports M t φ ↔ ∀ w ∈ t, Truth M w φ

/-- Definitional unfolding of `IsTruthConditional`. -/
lemma isTruthConditional_def (φ : Formula P) :
    IsTruthConditional.{u, v} φ =
      ∀ (M : KripkeModel.{u, v} P) (t : Team M), Supports M t φ ↔ ∀ w ∈ t, Truth M w φ := rfl

@[grind =] lemma isTruthConditional_iff {φ : Formula P} :
    IsTruthConditional.{u, v} φ ↔
      ∀ (M : KripkeModel.{u, v} P) (t : Team M), Supports M t φ ↔ ∀ w ∈ t, Truth M w φ := Iff.rfl

/-- Semantic entailment $\Phi \models_{\mathsf{InqI}} \psi$ across intuitionistic Kripke models
at universe `v`. -/
def Entails (Φ : Set (Formula P)) (ψ : Formula P) : Prop :=
  ∀ (M : KripkeModel.{u, v} P) (t : Team M), (∀ φ ∈ Φ, Supports M t φ) → Supports M t ψ

/-- Definitional unfolding of `Entails`. -/
lemma entails_def (Φ : Set (Formula P)) (ψ : Formula P) :
    Entails.{u, v} Φ ψ =
      ∀ (M : KripkeModel.{u, v} P) (t : Team M), (∀ φ ∈ Φ, Supports M t φ) → Supports M t ψ := rfl

@[grind =] lemma entails_iff {Φ : Set (Formula P)} {ψ : Formula P} :
    Entails.{u, v} Φ ψ ↔
      ∀ (M : KripkeModel.{u, v} P) (t : Team M), (∀ φ ∈ Φ, Supports M t φ) → Supports M t ψ :=
  Iff.rfl

/-- Logical validity $\models_{\mathsf{InqI}} \varphi$ (entailment from `∅`). -/
def Valid (φ : Formula P) : Prop := Entails.{u, v} ∅ φ

/-- Definitional unfolding of `Valid`. -/
lemma valid_def (φ : Formula P) : Valid.{u, v} φ = Entails.{u, v} ∅ φ := rfl

@[grind =] lemma valid_iff {φ : Formula P} :
    Valid.{u, v} φ ↔ ∀ (M : KripkeModel.{u, v} P) (t : Team M), Supports M t φ :=
  ⟨fun h M t ↦ h M t fun _ hφ ↦ hφ.elim, fun h M t _ ↦ h M t⟩

/-- Semantic equivalence $\varphi \equiv_{\mathsf{InqI}} \psi$ across intuitionistic Kripke models
at universe `v`. -/
def Equiv (φ ψ : Formula P) : Prop :=
  ∀ (M : KripkeModel.{u, v} P) (t : Team M), Supports M t φ ↔ Supports M t ψ

/-- Definitional unfolding of `Equiv`. -/
lemma equiv_def (φ ψ : Formula P) :
    Equiv.{u, v} φ ψ =
      ∀ (M : KripkeModel.{u, v} P) (t : Team M), Supports M t φ ↔ Supports M t ψ := rfl

@[grind =] lemma equiv_iff {φ ψ : Formula P} :
    Equiv.{u, v} φ ψ ↔
      ∀ (M : KripkeModel.{u, v} P) (t : Team M), Supports M t φ ↔ Supports M t ψ := Iff.rfl

/-- Semantic equivalence is equivalent to mutual entailment. -/
theorem equiv_iff_entails {φ ψ : Formula P} :
    Equiv.{u, v} φ ψ ↔ Entails.{u, v} {φ} ψ ∧ Entails.{u, v} {ψ} φ := by
  refine ⟨fun h ↦ ⟨fun M t hφ ↦ (h M t).mp (hφ φ rfl), fun M t hψ ↦ (h M t).mpr (hψ ψ rfl)⟩,
    fun ⟨h₁, h₂⟩ M t ↦ ⟨fun hφ ↦ h₁ M t fun _ hx ↦ hx ▸ hφ,
      fun hψ ↦ h₂ M t fun _ hx ↦ hx ▸ hψ⟩⟩

/-- Semantic equivalence is reflexive. -/
theorem Equiv.refl (φ : Formula P) : Equiv.{u, v} φ φ := fun _ _ ↦ Iff.rfl
/-- Semantic equivalence is symmetric. -/
theorem Equiv.symm {φ ψ : Formula P} (h : Equiv.{u, v} φ ψ) : Equiv.{u, v} ψ φ :=
  fun M t ↦ (h M t).symm
/-- Semantic equivalence is transitive. -/
theorem Equiv.trans {φ ψ χ : Formula P} (h₁ : Equiv.{u, v} φ ψ) (h₂ : Equiv.{u, v} ψ χ) :
    Equiv.{u, v} φ χ := fun M t ↦ (h₁ M t).trans (h₂ M t)

/-- `Supports M t (bigAnd l)` holds iff every formula in `l` is supported by `t`. -/
@[simp, grind =] theorem supports_bigAnd_iff (M : KripkeModel.{u, v} P) (t : Team M)
    (l : List (Formula P)) :
    Supports M t (Formula.bigAnd l) ↔ ∀ φ ∈ l, Supports M t φ := by
  induction l with
  | nil => simp
  | cons a r ih =>
    cases r with
    | nil => simp
    | cons b r' =>
      simp only [Formula.bigAnd_cons_cons, supports_and, ih, List.mem_cons, forall_eq_or_imp]

/-- `Supports M t (bigLori l)` holds iff some formula in `l` is supported by `t` (for nonempty
`l`). -/
theorem supports_bigLori_iff (M : KripkeModel.{u, v} P) (t : Team M)
    {l : List (Formula P)} (hl : l ≠ []) :
    Supports M t (Formula.bigLori l) ↔ ∃ φ ∈ l, Supports M t φ := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a r ih =>
    cases r with
    | nil => simp
    | cons b r' =>
      simp only [Formula.bigLori_cons_cons, supports_lori, ih (List.cons_ne_nil b r'),
        List.mem_cons, exists_eq_or_imp]

end Semantics
end Papers.arxiv_1704_01866
