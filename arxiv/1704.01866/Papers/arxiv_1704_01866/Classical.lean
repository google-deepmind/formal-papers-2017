module

public import Papers.arxiv_1704_01866.Syntax
public import PaperLib.Logic.Intuitionistic.Kripke
public import PaperLib.Logic.Intuitionistic.Intermediate

import Mathlib.Data.Set.Basic

/-!
# Classical Propositional Inquisitive Logic $\mathsf{InqB}^\lor$ (Section 2)

Classical possible world models, classical team support semantics for $\mathsf{InqB}^\lor$,
embedding of classical models as discrete intuitionistic Kripke models ($R = \mathrm{id}$),
truth-conditionality of standard formulas, standard variant $\varphi^s$, inquisitive normal form,
conservativity over classical propositional logic, double-negation characterization of
truth-conditionality, and the split and internal split properties.

## Main declarations

- `Papers.arxiv_1704_01866.ClassicalModel`,
  `Papers.arxiv_1704_01866.ClassicalModel.toKripkeModel`,
  `Papers.arxiv_1704_01866.ClassicalSupports`, `Papers.arxiv_1704_01866.ClassicalTruth`,
  `Papers.arxiv_1704_01866.ClassicalIsTruthConditional`,
  `Papers.arxiv_1704_01866.ClassicalEntails`, `Papers.arxiv_1704_01866.ClassicalValid`,
  `Papers.arxiv_1704_01866.ClassicalEquiv`: classical possible world models and support
  semantics for $\mathsf{InqB}^\lor$.
- `Papers.arxiv_1704_01866.classicalSupports_iff_supports_toKripkeModel`: exact agreement between
  classical support semantics and intuitionistic support semantics on discrete Kripke models
  ($R = \mathrm{id}$).
- `Papers.arxiv_1704_01866.classicalTruth_var`, `Papers.arxiv_1704_01866.classicalTruth_bot`,
  `Papers.arxiv_1704_01866.classicalTruth_and`, `Papers.arxiv_1704_01866.classicalTruth_lor`,
  `Papers.arxiv_1704_01866.classicalTruth_imp`, `Papers.arxiv_1704_01866.classicalTruth_neg`,
  `Papers.arxiv_1704_01866.classicalTruth_iff_eval_toIntFormula`,
  `Papers.arxiv_1704_01866.Formula.IsStandard.classicalIsTruthConditional`,
  `Papers.arxiv_1704_01866.ClassicalSupports.anti`,
  `Papers.arxiv_1704_01866.classicalSupports_empty`: Section 2.1–2.2 propositions.
- `Papers.arxiv_1704_01866.classicalTruth_stdVariant_iff`,
  `Papers.arxiv_1704_01866.classicalIsTruthConditional_iff_equiv_stdVariant`,
  `Papers.arxiv_1704_01866.classicalEquiv_bigLori_resolutions`: Section 2.3 resolutions and
  inquisitive normal form.
- `Papers.arxiv_1704_01866.classicalEntails_ofIntFormula_iff_cpl`,
  `Papers.arxiv_1704_01866.classicalEquiv_neg_neg_iff_isTruthConditional`,
  `Papers.arxiv_1704_01866.classical_split_property`,
  `Papers.arxiv_1704_01866.classical_internal_split_property`: Section 2.4 conservativity over
  $\mathsf{CPL}$, double negation, and split properties.

## Source correspondence

Corresponds to `QDilL_arXiv.tex` (`arXiv:1704.01866v1`), Section 2 (lines 278–903):
- Section 2.1 (lines 315–485): `ClassicalModel` (Definition 2.1), `ClassicalSupports`
  (Definition 2.2), `ClassicalTruth` (Definition 2.3), `classicalTruth_var`, `classicalTruth_bot`,
  `classicalTruth_and`, `classicalTruth_lor`, `classicalTruth_imp`,
  `classicalTruth_iff_eval_toIntFormula` (Proposition 2.4), `ClassicalIsTruthConditional`
  (Definition 2.5), `Formula.IsStandard.classicalIsTruthConditional` (Proposition 2.6).
- Section 2.2 (lines 509–756): `ClassicalSupports.anti`, `classicalSupports_empty`
  (Proposition 2.9), `classicalSupports_depAtom_singleton_iff`,
  `classicalSupports_depAtom_singleton_iff_exists_fun`.
- Section 2.3 (lines 773–806): `classicalTruth_stdVariant_iff` (Proposition 2.11),
  `classicalIsTruthConditional_iff_equiv_stdVariant` (Proposition 2.12),
  `classicalEquiv_bigLori_resolutions` (Theorem 2.14).
- Section 2.4 (lines 821–860): `ClassicalEntails`, `ClassicalValid`, `ClassicalEquiv`
  (Definition 2.15), `classicalEntails_ofIntFormula_iff_cpl` (Proposition 2.16),
  `classicalEquiv_neg_neg_iff_isTruthConditional` (Proposition 2.17), `classical_split_property`
  (Proposition 2.18), `classical_internal_split_property` (Proposition 2.19).
-/

@[expose] public section

universe u v

namespace Papers.arxiv_1704_01866
section ClassicalSemantics
variable {P : Type u}

/-- A classical possible world model $M = \langle W, V \rangle$ for atoms `P`. -/
structure ClassicalModel (P : Type u) : Type (max u (v + 1)) where
  /-- Set of possible worlds $W$. -/
  World : Type v
  /-- Classical atomic valuation $V : W \to P \to \mathrm{Bool}$. -/
  val : World → P → Bool

/-- A team in a classical possible world model `M` is a set of worlds `t : Set M.World`. -/
abbrev ClassicalTeam (M : ClassicalModel.{u, v} P) : Type v := Set M.World

/-- Classical team support semantics $M, t \models_{\mathsf{InqB}^\lor} \varphi$. -/
def ClassicalSupports (M : ClassicalModel.{u, v} P) (t : ClassicalTeam M) : Formula P → Prop
  | .var p => ∀ w ∈ t, M.val w p = true
  | .bot => t = ∅
  | .and φ ψ => ClassicalSupports M t φ ∧ ClassicalSupports M t ψ
  | .lor φ ψ => ∃ t₁ t₂ : ClassicalTeam M, t = t₁ ∪ t₂ ∧
      ClassicalSupports M t₁ φ ∧ ClassicalSupports M t₂ ψ
  | .imp φ ψ => ∀ t' : ClassicalTeam M, t' ⊆ t →
      ClassicalSupports M t' φ → ClassicalSupports M t' ψ
  | .lori φ ψ => ClassicalSupports M t φ ∨ ClassicalSupports M t ψ

@[simp, grind =] lemma classicalSupports_var (M : ClassicalModel.{u, v} P) (t : ClassicalTeam M)
    (p : P) : ClassicalSupports M t (.var p) ↔ ∀ w ∈ t, M.val w p = true := Iff.rfl
@[simp, grind =] lemma classicalSupports_bot (M : ClassicalModel.{u, v} P) (t : ClassicalTeam M) :
    ClassicalSupports M t .bot ↔ t = ∅ := Iff.rfl
@[simp, grind =] lemma classicalSupports_and (M : ClassicalModel.{u, v} P) (t : ClassicalTeam M)
    (φ ψ : Formula P) :
    ClassicalSupports M t (.and φ ψ) ↔
      ClassicalSupports M t φ ∧ ClassicalSupports M t ψ := Iff.rfl
@[simp, grind =] lemma classicalSupports_lor (M : ClassicalModel.{u, v} P) (t : ClassicalTeam M)
    (φ ψ : Formula P) :
    ClassicalSupports M t (.lor φ ψ) ↔
      ∃ t₁ t₂ : ClassicalTeam M, t = t₁ ∪ t₂ ∧
        ClassicalSupports M t₁ φ ∧ ClassicalSupports M t₂ ψ := Iff.rfl
@[simp, grind =] lemma classicalSupports_imp (M : ClassicalModel.{u, v} P) (t : ClassicalTeam M)
    (φ ψ : Formula P) :
    ClassicalSupports M t (.imp φ ψ) ↔
      ∀ t' : ClassicalTeam M, t' ⊆ t →
        ClassicalSupports M t' φ → ClassicalSupports M t' ψ := Iff.rfl
@[simp, grind =] lemma classicalSupports_lori (M : ClassicalModel.{u, v} P) (t : ClassicalTeam M)
    (φ ψ : Formula P) :
    ClassicalSupports M t (.lori φ ψ) ↔
      ClassicalSupports M t φ ∨ ClassicalSupports M t ψ := Iff.rfl
@[simp, grind =] lemma classicalSupports_neg (M : ClassicalModel.{u, v} P) (t : ClassicalTeam M)
    (φ : Formula P) :
    ClassicalSupports M t φ.neg ↔
      ∀ t' : ClassicalTeam M, t' ⊆ t → ClassicalSupports M t' φ → t' = ∅ := Iff.rfl
@[simp] lemma classicalSupports_top (M : ClassicalModel.{u, v} P) (t : ClassicalTeam M) :
    ClassicalSupports M t .top := fun _ _ h ↦ h

/-- View a classical model $M = \langle W, V \rangle$ as a discrete intuitionistic Kripke model
with partial order $R = \mathrm{id}$. -/
def ClassicalModel.toKripkeModel (M : ClassicalModel.{u, v} P) : KripkeModel.{u, v} P :=
  let po : PartialOrder M.World := {
    le := Eq
    le_refl := fun _ ↦ rfl
    le_trans := fun _ _ _ ↦ Eq.trans
    le_antisymm := fun _ _ h _ ↦ h
  }
  { World := M.World
    instPartialOrder := po
    val := fun p ↦ @UpperSet.mk M.World po.toLE {w | M.val w p = true}
      fun _ _ h hmem ↦ (show _ = _ from h) ▸ hmem }

/-- Upward closure in a discrete Kripke model `M.toKripkeModel` is the identity on teams. -/
@[simp] theorem upwardClosure_toKripkeModel (M : ClassicalModel.{u, v} P)
    (t : Team M.toKripkeModel) :
    upwardClosure M.toKripkeModel t = t := by
  ext v
  simp only [mem_upwardClosure_iff]
  exact ⟨fun ⟨w, hw, hle⟩ ↦ (show w = v from hle) ▸ hw, fun hv ↦ ⟨v, hv, le_rfl⟩⟩

/-- Classical support in `M` coincides identically with intuitionistic support in the discrete
Kripke model `M.toKripkeModel`. -/
theorem classicalSupports_iff_supports_toKripkeModel (M : ClassicalModel.{u, v} P)
    (t : ClassicalTeam M) (φ : Formula P) :
    ClassicalSupports M t φ ↔ Supports M.toKripkeModel (t : Team M.toKripkeModel) φ := by
  induction φ generalizing t with
  | var p => rfl
  | bot => rfl
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ t) (ih₂ t)
  | lor _ _ ih₁ ih₂ =>
    refine exists_congr fun t₁ ↦ exists_congr fun t₂ ↦ and_congr_right fun _ ↦
      and_congr (ih₁ t₁) (ih₂ t₂)
  | imp ψ χ ih₁ ih₂ =>
    let t' : Team M.toKripkeModel := t
    have hup : upwardClosure M.toKripkeModel t' = t' := upwardClosure_toKripkeModel M t'
    change (∀ s : ClassicalTeam M, s ⊆ t → ClassicalSupports M s ψ → ClassicalSupports M s χ) ↔
      (∀ s : Team M.toKripkeModel, s ⊆ upwardClosure M.toKripkeModel t' →
        Supports M.toKripkeModel s ψ → Supports M.toKripkeModel s χ)
    rw [hup]
    exact forall_congr' fun s ↦ imp_congr_right fun _ ↦ imp_congr (ih₁ s) (ih₂ s)
  | lori _ _ ih₁ ih₂ => exact or_congr (ih₁ t) (ih₂ t)

/-- World truth $M, w \models_{\mathsf{InqB}^\lor} \varphi$ defined as singleton support
$M, \{w\} \models \varphi$. -/
def ClassicalTruth (M : ClassicalModel.{u, v} P) (w : M.World) (φ : Formula P) : Prop :=
  ClassicalSupports M {w} φ

lemma classicalTruth_def (M : ClassicalModel.{u, v} P) (w : M.World) (φ : Formula P) :
    ClassicalTruth M w φ = ClassicalSupports M {w} φ := rfl

@[grind =] lemma classicalTruth_iff (M : ClassicalModel.{u, v} P) (w : M.World)
    (φ : Formula P) : ClassicalTruth M w φ ↔ ClassicalSupports M {w} φ := Iff.rfl

/-- Persistency (downward closure) for classical team semantics. -/
theorem ClassicalSupports.anti {M : ClassicalModel.{u, v} P} {φ : Formula P}
    {s t : ClassicalTeam M} (h : ClassicalSupports M t φ) (hst : s ⊆ t) :
    ClassicalSupports M s φ := by
  induction φ generalizing s t with
  | var _ => exact fun w hw ↦ h w (hst hw)
  | bot => exact Set.subset_empty_iff.mp (h ▸ hst)
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 hst, ih₂ h.2 hst⟩
  | lor _ _ ih₁ ih₂ =>
    rcases h with ⟨t₁, t₂, rfl, h₁, h₂⟩
    refine ⟨s ∩ t₁, s ∩ t₂, ?_, ih₁ h₁ Set.inter_subset_right, ih₂ h₂ Set.inter_subset_right⟩
    rw [← Set.inter_union_distrib_left, Set.inter_eq_left.mpr hst]
  | imp _ _ _ _ => exact fun r hrs hr ↦ h r (hrs.trans hst) hr
  | lori _ _ ih₁ ih₂ => exact h.elim (fun h₁ ↦ Or.inl (ih₁ h₁ hst)) (fun h₂ ↦ Or.inr (ih₂ h₂ hst))

/-- Empty team property for classical team semantics. -/
@[simp] theorem classicalSupports_empty (M : ClassicalModel.{u, v} P) (φ : Formula P) :
    ClassicalSupports M ∅ φ := by
  induction φ with
  | var _ => simp
  | bot => rfl
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | lor _ _ ih₁ ih₂ => exact ⟨∅, ∅, (Set.union_empty ∅).symm, ih₁, ih₂⟩
  | imp _ _ _ ih₂ => exact fun _ hs _ ↦ (Set.subset_empty_iff.mp hs).symm ▸ ih₂
  | lori _ _ ih₁ _ => exact Or.inl ih₁

/-- Negation characterization in classical team semantics: $M, t \models \neg\varphi$ iff
$\forall w \in t,\; M, w \not\models \varphi$. -/
theorem classicalSupports_neg_iff (M : ClassicalModel.{u, v} P) (t : ClassicalTeam M)
    (φ : Formula P) :
    ClassicalSupports M t φ.neg ↔ ∀ w ∈ t, ¬ ClassicalTruth M w φ := by
  rw [classicalSupports_neg]
  refine ⟨fun h w hw htruth ↦ Set.singleton_ne_empty w
      (h {w} (Set.singleton_subset_iff.mpr hw) htruth),
    fun h s hst hs ↦ Set.eq_empty_iff_forall_notMem.mpr fun w hws ↦
      h w (hst hws) (hs.anti (Set.singleton_subset_iff.mpr hws))⟩

/-- Classical world-level truth of an atomic formula `var p` coincides with `M.val w p = true`. -/
@[simp] theorem classicalTruth_var (M : ClassicalModel.{u, v} P) (w : M.World) (p : P) :
    ClassicalTruth M w (.var p) ↔ M.val w p = true := by
  simp [classicalTruth_iff]

/-- Classical world-level truth of falsum `⊥` never holds at any world `w`. -/
@[simp] theorem classicalTruth_bot (M : ClassicalModel.{u, v} P) (w : M.World) :
    ¬ ClassicalTruth M w .bot := by
  simp [classicalTruth_iff, Set.singleton_ne_empty]

/-- Classical world-level truth of conjunction `φ ∧ ψ` distributes over `∧`. -/
@[simp] theorem classicalTruth_and (M : ClassicalModel.{u, v} P) (w : M.World)
    (φ ψ : Formula P) :
    ClassicalTruth M w (.and φ ψ) ↔ ClassicalTruth M w φ ∧ ClassicalTruth M w ψ := Iff.rfl

/-- Classical world-level truth of standard disjunction `φ ∨ ψ` distributes over `∨`. -/
@[simp] theorem classicalTruth_lor (M : ClassicalModel.{u, v} P) (w : M.World)
    (φ ψ : Formula P) :
    ClassicalTruth M w (.lor φ ψ) ↔ ClassicalTruth M w φ ∨ ClassicalTruth M w ψ := by
  rw [classicalTruth_iff, classicalSupports_lor]
  refine ⟨fun ⟨t₁, t₂, heq, h₁, h₂⟩ ↦ ?_, fun h ↦ h.elim
    (fun h₁ ↦ ⟨{w}, ∅, (Set.union_empty {w}).symm, h₁, classicalSupports_empty M ψ⟩)
    (fun h₂ ↦ ⟨∅, {w}, (Set.empty_union {w}).symm, classicalSupports_empty M φ, h₂⟩)⟩
  have hw : w ∈ t₁ ∪ t₂ := heq ▸ Set.mem_singleton w
  exact hw.elim (fun h1 ↦ Or.inl (h₁.anti (Set.singleton_subset_iff.mpr h1)))
    (fun h2 ↦ Or.inr (h₂.anti (Set.singleton_subset_iff.mpr h2)))

/-- Classical world-level truth of inquisitive disjunction `φ ⩖ ψ` distributes over `∨`. -/
@[simp] theorem classicalTruth_lori (M : ClassicalModel.{u, v} P) (w : M.World)
    (φ ψ : Formula P) :
    ClassicalTruth M w (.lori φ ψ) ↔ ClassicalTruth M w φ ∨ ClassicalTruth M w ψ := Iff.rfl

/-- Classical world-level truth of implication `φ → ψ` coincides with material implication. -/
@[simp] theorem classicalTruth_imp (M : ClassicalModel.{u, v} P) (w : M.World)
    (φ ψ : Formula P) :
    ClassicalTruth M w (.imp φ ψ) ↔ (ClassicalTruth M w φ → ClassicalTruth M w ψ) := by
  rw [classicalTruth_iff, classicalSupports_imp]
  refine ⟨fun h hφ ↦ h {w} Set.Subset.rfl hφ, fun h s hs hφ ↦ ?_⟩
  rcases Set.subset_singleton_iff_eq.mp hs with rfl | rfl
  · exact classicalSupports_empty M ψ
  · exact h hφ

/-- Classical world-level truth of negation `¬φ` coincides with classical negation. -/
@[simp] theorem classicalTruth_neg (M : ClassicalModel.{u, v} P) (w : M.World) (φ : Formula P) :
    ClassicalTruth M w φ.neg ↔ ¬ ClassicalTruth M w φ := by
  rw [Formula.neg_def, classicalTruth_imp]
  exact ⟨fun h hφ ↦ classicalTruth_bot M w (h hφ), fun h hφ ↦ (h hφ).elim⟩

/-- World-level truth of any formula coincides with classical Boolean evaluation of
`φ.toIntFormula` at `M.val w`. -/
theorem classicalTruth_iff_eval_toIntFormula (M : ClassicalModel.{u, v} P) (w : M.World)
    (φ : Formula P) :
    ClassicalTruth M w φ ↔ φ.toIntFormula.eval (M.val w) = true := by
  induction φ with
  | var p => simp
  | bot => simp
  | and ψ χ ih₁ ih₂ =>
    rw [classicalTruth_and, ih₁, ih₂, Formula.toIntFormula_and, IntFormula.eval_and]
    simp
  | lor ψ χ ih₁ ih₂ =>
    rw [classicalTruth_lor, ih₁, ih₂, Formula.toIntFormula_lor, IntFormula.eval_or]
    simp
  | lori ψ χ ih₁ ih₂ =>
    rw [classicalTruth_lori, ih₁, ih₂, Formula.toIntFormula_lori, IntFormula.eval_or]
    simp
  | imp ψ χ ih₁ ih₂ =>
    rw [classicalTruth_imp, ih₁, ih₂, Formula.toIntFormula_imp, IntFormula.eval_imp]
    cases ψ.toIntFormula.eval (M.val w) <;> cases χ.toIntFormula.eval (M.val w) <;> decide

/-- Classical truth-conditionality. -/
def ClassicalIsTruthConditional (φ : Formula P) : Prop :=
  ∀ (M : ClassicalModel.{u, v} P) (t : ClassicalTeam M),
    ClassicalSupports M t φ ↔ ∀ w ∈ t, ClassicalTruth M w φ

lemma classicalIsTruthConditional_def (φ : Formula P) :
    ClassicalIsTruthConditional.{u, v} φ =
      ∀ (M : ClassicalModel.{u, v} P) (t : ClassicalTeam M),
        ClassicalSupports M t φ ↔ ∀ w ∈ t, ClassicalTruth M w φ := rfl

@[grind =] lemma classicalIsTruthConditional_iff {φ : Formula P} :
    ClassicalIsTruthConditional.{u, v} φ ↔
      ∀ (M : ClassicalModel.{u, v} P) (t : ClassicalTeam M),
        ClassicalSupports M t φ ↔ ∀ w ∈ t, ClassicalTruth M w φ := Iff.rfl

/-- All standard formulas are classically truth-conditional. -/
theorem Formula.IsStandard.classicalIsTruthConditional {φ : Formula P} (hφ : φ.IsStandard) :
    ClassicalIsTruthConditional.{u, v} φ := by
  intro M t
  induction φ generalizing t with
  | var _ => simp
  | bot => simp [Set.eq_empty_iff_forall_notMem]
  | and _ _ ih₁ ih₂ =>
    rw [classicalSupports_and, ih₁ hφ.1, ih₂ hφ.2]
    exact ⟨fun ⟨h₁, h₂⟩ w hw ↦ ⟨h₁ w hw, h₂ w hw⟩,
      fun h ↦ ⟨fun w hw ↦ (h w hw).1, fun w hw ↦ (h w hw).2⟩⟩
  | lor ψ χ ih₁ ih₂ =>
    refine ⟨fun h w hw ↦ h.anti (Set.singleton_subset_iff.mpr hw), fun h ↦ ?_⟩
    refine ⟨{w ∈ t | ClassicalTruth M w ψ}, {w ∈ t | ClassicalTruth M w χ}, ?_,
      (ih₁ hφ.1 _).mpr fun _ hw ↦ hw.2, (ih₂ hφ.2 _).mpr fun _ hw ↦ hw.2⟩
    refine Set.Subset.antisymm (fun w hwt ↦ ?_)
      (Set.union_subset (fun _ hw ↦ hw.1) (fun _ hw ↦ hw.1))
    exact ((classicalTruth_lor M w ψ χ).mp (h w hwt)).elim
      (fun h1 ↦ Or.inl ⟨hwt, h1⟩) (fun h2 ↦ Or.inr ⟨hwt, h2⟩)
  | imp ψ χ _ ih₂ =>
    refine ⟨fun h w hw ↦ h.anti (Set.singleton_subset_iff.mpr hw), fun h s hst hs ↦ ?_⟩
    rw [ih₂ hφ.2]
    exact fun w hws ↦ (classicalTruth_imp M w ψ χ).mp (h w (hst hws))
      (hs.anti (Set.singleton_subset_iff.mpr hws))
  | lori _ _ => exact hφ.elim

/-- Semantic entailment in $\mathsf{InqB}^\lor$. -/
def ClassicalEntails (Φ : Set (Formula P)) (ψ : Formula P) : Prop :=
  ∀ (M : ClassicalModel.{u, v} P) (t : ClassicalTeam M),
    (∀ φ ∈ Φ, ClassicalSupports M t φ) → ClassicalSupports M t ψ

lemma classicalEntails_def (Φ : Set (Formula P)) (ψ : Formula P) :
    ClassicalEntails.{u, v} Φ ψ =
      ∀ (M : ClassicalModel.{u, v} P) (t : ClassicalTeam M),
        (∀ φ ∈ Φ, ClassicalSupports M t φ) → ClassicalSupports M t ψ := rfl

@[grind =] lemma classicalEntails_iff {Φ : Set (Formula P)} {ψ : Formula P} :
    ClassicalEntails.{u, v} Φ ψ ↔
      ∀ (M : ClassicalModel.{u, v} P) (t : ClassicalTeam M),
        (∀ φ ∈ Φ, ClassicalSupports M t φ) → ClassicalSupports M t ψ := Iff.rfl

/-- Logical validity in $\mathsf{InqB}^\lor$. -/
def ClassicalValid (φ : Formula P) : Prop := ClassicalEntails.{u, v} ∅ φ

lemma classicalValid_def (φ : Formula P) : ClassicalValid.{u, v} φ = ClassicalEntails.{u, v} ∅ φ :=
  rfl

@[grind =] lemma classicalValid_iff {φ : Formula P} :
    ClassicalValid.{u, v} φ ↔
      ∀ (M : ClassicalModel.{u, v} P) (t : ClassicalTeam M), ClassicalSupports M t φ :=
  ⟨fun h M t ↦ h M t fun _ hx ↦ hx.elim, fun h M t _ ↦ h M t⟩

/-- Semantic equivalence in $\mathsf{InqB}^\lor$. -/
def ClassicalEquiv (φ ψ : Formula P) : Prop :=
  ∀ (M : ClassicalModel.{u, v} P) (t : ClassicalTeam M),
    ClassicalSupports M t φ ↔ ClassicalSupports M t ψ

lemma classicalEquiv_def (φ ψ : Formula P) :
    ClassicalEquiv.{u, v} φ ψ =
      ∀ (M : ClassicalModel.{u, v} P) (t : ClassicalTeam M),
        ClassicalSupports M t φ ↔ ClassicalSupports M t ψ := rfl

@[grind =] lemma classicalEquiv_iff {φ ψ : Formula P} :
    ClassicalEquiv.{u, v} φ ψ ↔
      ∀ (M : ClassicalModel.{u, v} P) (t : ClassicalTeam M),
        ClassicalSupports M t φ ↔ ClassicalSupports M t ψ := Iff.rfl

/-- For every formula $\varphi \in \mathcal{L}$,
$\varphi$ and $\varphi^s$ have the same classical truth-conditions. -/
theorem classicalTruth_stdVariant_iff (M : ClassicalModel.{u, v} P) (w : M.World)
    (φ : Formula P) :
    ClassicalTruth M w φ ↔ ClassicalTruth M w φ.stdVariant := by
  rw [classicalTruth_iff_eval_toIntFormula, classicalTruth_iff_eval_toIntFormula,
    Formula.stdVariant_def, Formula.toIntFormula_ofIntFormula]

/-- $\varphi$ is classically truth-conditional iff
$\varphi \equiv_{\mathsf{InqB}^\lor} \varphi^s$. -/
theorem classicalIsTruthConditional_iff_equiv_stdVariant (φ : Formula P) :
    ClassicalIsTruthConditional.{u, v} φ ↔ ClassicalEquiv.{u, v} φ φ.stdVariant := by
  refine ⟨fun h M t ↦ ?_, fun h M t ↦ ?_⟩
  · rw [h M t, (Formula.isStandard_stdVariant φ).classicalIsTruthConditional M t]
    exact forall₂_congr fun w _ ↦ classicalTruth_stdVariant_iff M w φ
  · rw [h M t, (Formula.isStandard_stdVariant φ).classicalIsTruthConditional M t]
    exact forall₂_congr fun w _ ↦ (classicalTruth_stdVariant_iff M w φ).symm

/-- $\varphi \equiv_{\mathsf{InqB}^\lor}
\neg\neg\varphi$ iff $\varphi$ is classically truth-conditional. -/
theorem classicalEquiv_neg_neg_iff_isTruthConditional (φ : Formula P) :
    ClassicalEquiv.{u, v} φ φ.neg.neg ↔ ClassicalIsTruthConditional.{u, v} φ := by
  have hnn : ∀ (M : ClassicalModel.{u, v} P) (t : ClassicalTeam M),
      ClassicalSupports M t φ.neg.neg ↔ ∀ w ∈ t, ClassicalTruth M w φ := fun M t ↦ by
    rw [classicalSupports_neg_iff]
    exact forall₂_congr fun w _ ↦ by rw [classicalTruth_neg, not_not]
  exact ⟨fun h M t ↦ (h M t).trans (hnn M t), fun h M t ↦ (h M t).trans (hnn M t).symm⟩

/-- Characterization of the propositional dependence atom $\dep(p, q) := {?p} \to {?q}$ in
classical team semantics. -/
theorem classicalSupports_depAtom_singleton_iff (M : ClassicalModel.{u, v} P)
    (t : ClassicalTeam M) (p q : P) :
    ClassicalSupports M t (Formula.imp (Formula.polar (.var p)) (Formula.polar (.var q))) ↔
      ∀ w ∈ t, ∀ w' ∈ t, M.val w p = M.val w' p → M.val w q = M.val w' q := by
  have hpolar : ∀ (s : ClassicalTeam M) (r : P),
      ClassicalSupports M s (Formula.polar (.var r)) ↔
        ∀ w ∈ s, ∀ w' ∈ s, M.val w r = M.val w' r := fun s r ↦ by
    rw [Formula.polar_def, classicalSupports_lori, classicalSupports_var, classicalSupports_neg_iff]
    refine ⟨fun h w hw w' hw' ↦ h.elim (fun ht ↦ (ht w hw).trans (ht w' hw').symm) fun hf ↦ ?_,
      fun h ↦ ?_⟩
    · have h1 : M.val w r = false := Bool.eq_false_iff.mpr fun h1 ↦ hf w hw (by simp [h1])
      have h2 : M.val w' r = false := Bool.eq_false_iff.mpr fun h2 ↦ hf w' hw' (by simp [h2])
      exact h1.trans h2.symm
    · rcases Set.eq_empty_or_nonempty s with rfl | ⟨w₀, hw₀⟩
      · exact Or.inl fun _ hw ↦ hw.elim
      · cases hw₀r : M.val w₀ r
        · exact Or.inr fun w hw htr ↦
            Bool.false_ne_true (hw₀r.symm.trans ((h w₀ hw₀ w hw).trans (by simpa using htr)))
        · exact Or.inl fun w hw ↦ (h w hw w₀ hw₀).trans hw₀r
  rw [classicalSupports_imp]
  refine ⟨fun h w hw w' hw' hp ↦ ?_, fun h s hst hs ↦ ?_⟩
  · have hpair : ClassicalSupports M {w, w'} (Formula.polar (.var p)) := by
      rw [hpolar]
      intro u hu v hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · rfl
      · exact hp
      · exact hp.symm
      · rfl
    exact (hpolar {w, w'} q).mp (h {w, w'} (Set.pair_subset hw hw') hpair) w (Or.inl rfl) w'
      (Or.inr rfl)
  · rw [hpolar] at hs ⊢
    exact fun w hw w' hw' ↦ h w (hst hw) w' (hst hw') (hs w hw w' hw')

/-- Functional-dependence characterization of ${?p} \to {?q}$ in classical team semantics:
existence of $f : \mathrm{Bool} \to \mathrm{Bool}$ with $V(w, q) = f(V(w, p))$ for all $w \in t$. -/
theorem classicalSupports_depAtom_singleton_iff_exists_fun (M : ClassicalModel.{u, v} P)
    (t : ClassicalTeam M) (p q : P) :
    ClassicalSupports M t (Formula.imp (Formula.polar (.var p)) (Formula.polar (.var q))) ↔
      ∃ f : Bool → Bool, ∀ w ∈ t, M.val w q = f (M.val w p) := by
  classical
  rw [classicalSupports_depAtom_singleton_iff]
  refine ⟨fun h ↦ ?_, fun ⟨f, hf⟩ w hw w' hw' hp ↦ by rw [hf w hw, hf w' hw', hp]⟩
  refine ⟨fun b ↦ if hb : ∃ w ∈ t, M.val w p = b then M.val hb.choose q else false, fun w hw ↦ ?_⟩
  have hex : ∃ u ∈ t, M.val u p = M.val w p := ⟨w, hw, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact h w hw hex.choose hex.choose_spec.1 hex.choose_spec.2.symm

/-- Classical support of `bigLori l` for nonempty lists. -/
theorem classicalSupports_bigLori_iff (M : ClassicalModel.{u, v} P) (t : ClassicalTeam M)
    {l : List (Formula P)} (hl : l ≠ []) :
    ClassicalSupports M t (Formula.bigLori l) ↔ ∃ φ ∈ l, ClassicalSupports M t φ := by
  rw [classicalSupports_iff_supports_toKripkeModel,
    supports_bigLori_iff M.toKripkeModel (t : Team M.toKripkeModel) hl]
  exact exists_congr fun φ ↦ and_congr_right fun _ ↦
    (classicalSupports_iff_supports_toKripkeModel M t φ).symm

/-- Classical support of `bigAnd l`. -/
@[simp, grind =] theorem classicalSupports_bigAnd_iff (M : ClassicalModel.{u, v} P)
    (t : ClassicalTeam M) (l : List (Formula P)) :
    ClassicalSupports M t (Formula.bigAnd l) ↔ ∀ φ ∈ l, ClassicalSupports M t φ := by
  rw [classicalSupports_iff_supports_toKripkeModel,
    supports_bigAnd_iff M.toKripkeModel (t : Team M.toKripkeModel) l]
  exact forall₂_congr fun φ _ ↦ (classicalSupports_iff_supports_toKripkeModel M t φ).symm

/-- Classical internal split property:
if $\alpha$ is classically truth-conditional, then
$\alpha \to (\varphi \lori \psi) \models_{\mathsf{InqB}^\lor} (\alpha \to \varphi) \lori
(\alpha \to \psi)$. -/
theorem classical_internal_split_property {α φ ψ : Formula P}
    (hα : ClassicalIsTruthConditional.{u, v} α) :
    ClassicalEntails.{u, v} {Formula.imp α (.lori φ ψ)}
      (.lori (.imp α φ) (.imp α ψ)) := by
  intro M t h
  have himp : ClassicalSupports M t (.imp α (.lori φ ψ)) := h _ rfl
  by_contra hnot
  rw [classicalSupports_lori, not_or] at hnot
  rcases hnot with ⟨h1, h2⟩
  rw [classicalSupports_imp] at h1 h2
  push Not at h1 h2
  rcases h1 with ⟨s₁, hs₁t, hs₁α, hs₁nφ⟩
  rcases h2 with ⟨s₂, hs₂t, hs₂α, hs₂nψ⟩
  have hα_union : ClassicalSupports M (s₁ ∪ s₂) α := by
    rw [hα M (s₁ ∪ s₂)]
    intro w hw
    exact hw.elim (fun h1 ↦ hs₁α.anti (Set.singleton_subset_iff.mpr h1))
      (fun h2 ↦ hs₂α.anti (Set.singleton_subset_iff.mpr h2))
  rcases himp (s₁ ∪ s₂) (Set.union_subset hs₁t hs₂t) hα_union with hφ | hψ
  · exact hs₁nφ (hφ.anti Set.subset_union_left)
  · exact hs₂nψ (hψ.anti Set.subset_union_right)

/-- Classical split property:
if $\Gamma$ consists of classically truth-conditional formulas and
$\Gamma \models_{\mathsf{InqB}^\lor} \varphi \lori \psi$, then
$\Gamma \models_{\mathsf{InqB}^\lor} \varphi$ or $\Gamma \models_{\mathsf{InqB}^\lor} \psi$. -/
theorem classical_split_property {Γ : Set (Formula P)} {φ ψ : Formula P}
    (hΓ : ∀ γ ∈ Γ, ClassicalIsTruthConditional.{u, v} γ)
    (hent : ClassicalEntails.{u, v} Γ (.lori φ ψ)) :
    ClassicalEntails.{u, v} Γ φ ∨ ClassicalEntails.{u, v} Γ ψ := by
  by_contra hnot
  rw [not_or] at hnot
  rcases hnot with ⟨h1, h2⟩
  rw [classicalEntails_iff] at h1 h2
  push Not at h1 h2
  rcases h1 with ⟨M₁, t₁, ht₁Γ, ht₁nφ⟩
  rcases h2 with ⟨M₂, t₂, ht₂Γ, ht₂nψ⟩
  let M : ClassicalModel.{u, v} P := {
    World := M₁.World ⊕ M₂.World
    val := Sum.elim M₁.val M₂.val
  }
  have hloc₁ : ∀ (χ : Formula P) (s : ClassicalTeam M₁),
      ClassicalSupports M₁ s χ ↔ ClassicalSupports M (Sum.inl '' s) χ := by
    intro χ
    induction χ with
    | var p =>
      intro s; simp only [classicalSupports_var, Set.mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]; rfl
    | bot => intro s; simp [Set.image_eq_empty]
    | and _ _ ih₁ ih₂ => intro s; exact and_congr (ih₁ s) (ih₂ s)
    | lori _ _ ih₁ ih₂ => intro s; exact or_congr (ih₁ s) (ih₂ s)
    | lor _ _ ih₁ ih₂ =>
      intro s
      refine ⟨fun ⟨s₁, s₂, heq, h₁, h₂⟩ ↦
          ⟨Sum.inl '' s₁, Sum.inl '' s₂, by rw [← Set.image_union, heq], (ih₁ s₁).mp h₁,
            (ih₂ s₂).mp h₂⟩,
        fun ⟨r₁, r₂, heq, h₁, h₂⟩ ↦ ?_⟩
      refine ⟨Sum.inl ⁻¹' r₁, Sum.inl ⁻¹' r₂, ?_, ?_, ?_⟩
      · ext x
        have : (Sum.inl x : M.World) ∈ (Sum.inl : M₁.World → M.World) '' s ↔
            (Sum.inl x : M.World) ∈ r₁ ∪ r₂ := by rw [heq]
        simpa [Sum.inl_injective.mem_set_image] using this
      · have hr₁ : Sum.inl '' (Sum.inl ⁻¹' r₁) = r₁ := by
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hy
            have hy' : y ∈ Sum.inl '' s := heq ▸ Or.inl hy
            rcases hy' with ⟨x, _, rfl⟩
            exact ⟨x, hy, rfl⟩
        exact (ih₁ _).mpr (hr₁.symm ▸ h₁)
      · have hr₂ : Sum.inl '' (Sum.inl ⁻¹' r₂) = r₂ := by
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hy
            have hy' : y ∈ Sum.inl '' s := heq ▸ Or.inr hy
            rcases hy' with ⟨x, _, rfl⟩
            exact ⟨x, hy, rfl⟩
        exact (ih₂ _).mpr (hr₂.symm ▸ h₂)
    | imp _ _ ih₁ ih₂ =>
      intro s
      refine ⟨fun h r hr hψ ↦ ?_, fun h s' hs' hψ ↦
          (ih₂ s').mpr (h (Sum.inl '' s') (Set.image_mono hs') ((ih₁ s').mp hψ))⟩
      have hreq : Sum.inl '' (Sum.inl ⁻¹' r) = r := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hy
          rcases hr hy with ⟨x, _, rfl⟩
          exact ⟨x, hy, rfl⟩
      have hsub : Sum.inl ⁻¹' r ⊆ s := fun x hx ↦ by
        rcases hr hx with ⟨x', hx', hxx'⟩
        exact Sum.inl.inj hxx' ▸ hx'
      exact hreq ▸ (ih₂ _).mp (h _ hsub ((ih₁ _).mpr (hreq.symm ▸ hψ)))
  have hloc₂ : ∀ (χ : Formula P) (s : ClassicalTeam M₂),
      ClassicalSupports M₂ s χ ↔ ClassicalSupports M (Sum.inr '' s) χ := by
    intro χ
    induction χ with
    | var p =>
      intro s; simp only [classicalSupports_var, Set.mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]; rfl
    | bot => intro s; simp [Set.image_eq_empty]
    | and _ _ ih₁ ih₂ => intro s; exact and_congr (ih₁ s) (ih₂ s)
    | lori _ _ ih₁ ih₂ => intro s; exact or_congr (ih₁ s) (ih₂ s)
    | lor _ _ ih₁ ih₂ =>
      intro s
      refine ⟨fun ⟨s₁, s₂, heq, h₁, h₂⟩ ↦
          ⟨Sum.inr '' s₁, Sum.inr '' s₂, by rw [← Set.image_union, heq], (ih₁ s₁).mp h₁,
            (ih₂ s₂).mp h₂⟩,
        fun ⟨r₁, r₂, heq, h₁, h₂⟩ ↦ ?_⟩
      refine ⟨Sum.inr ⁻¹' r₁, Sum.inr ⁻¹' r₂, ?_, ?_, ?_⟩
      · ext x
        have : (Sum.inr x : M.World) ∈ (Sum.inr : M₂.World → M.World) '' s ↔
            (Sum.inr x : M.World) ∈ r₁ ∪ r₂ := by rw [heq]
        simpa [Sum.inr_injective.mem_set_image] using this
      · have hr₁ : Sum.inr '' (Sum.inr ⁻¹' r₁) = r₁ := by
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hy
            have hy' : y ∈ Sum.inr '' s := heq ▸ Or.inl hy
            rcases hy' with ⟨x, _, rfl⟩
            exact ⟨x, hy, rfl⟩
        exact (ih₁ _).mpr (hr₁.symm ▸ h₁)
      · have hr₂ : Sum.inr '' (Sum.inr ⁻¹' r₂) = r₂ := by
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hy
            have hy' : y ∈ Sum.inr '' s := heq ▸ Or.inr hy
            rcases hy' with ⟨x, _, rfl⟩
            exact ⟨x, hy, rfl⟩
        exact (ih₂ _).mpr (hr₂.symm ▸ h₂)
    | imp _ _ ih₁ ih₂ =>
      intro s
      refine ⟨fun h r hr hψ ↦ ?_, fun h s' hs' hψ ↦
          (ih₂ s').mpr (h (Sum.inr '' s') (Set.image_mono hs') ((ih₁ s').mp hψ))⟩
      have hreq : Sum.inr '' (Sum.inr ⁻¹' r) = r := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hy
          rcases hr hy with ⟨x, _, rfl⟩
          exact ⟨x, hy, rfl⟩
      have hsub : Sum.inr ⁻¹' r ⊆ s := fun x hx ↦ by
        rcases hr hx with ⟨x', hx', hxx'⟩
        exact Sum.inr.inj hxx' ▸ hx'
      exact hreq ▸ (ih₂ _).mp (h _ hsub ((ih₁ _).mpr (hreq.symm ▸ hψ)))
  let t : ClassicalTeam M := (Sum.inl '' t₁) ∪ (Sum.inr '' t₂)
  have htΓ : ∀ γ ∈ Γ, ClassicalSupports M t γ := fun γ hγ ↦ by
    rw [hΓ γ hγ M t]
    rintro w (⟨w₁, hw₁, rfl⟩ | ⟨w₂, hw₂, rfl⟩)
    · exact ((hloc₁ γ t₁).mp (ht₁Γ γ hγ)).anti (Set.singleton_subset_iff.mpr ⟨w₁, hw₁, rfl⟩)
    · exact ((hloc₂ γ t₂).mp (ht₂Γ γ hγ)).anti (Set.singleton_subset_iff.mpr ⟨w₂, hw₂, rfl⟩)
  rcases hent M t htΓ with hφ | hψ
  · exact ht₁nφ ((hloc₁ φ t₁).mpr (hφ.anti Set.subset_union_left))
  · exact ht₂nψ ((hloc₂ ψ t₂).mpr (hψ.anti Set.subset_union_right))

/-- Classical inquisitive normal form:
every formula $\varphi \in \mathcal{L}$ is classically equivalent to the inquisitive disjunction
of its resolutions $\mathcal{R}(\varphi)$. -/
theorem classicalEquiv_bigLori_resolutions (φ : Formula P) :
    ClassicalEquiv.{u, v} φ (Formula.bigLori φ.resolutions) := by
  have himpList : ∀ (xs ys : List (Formula P)), xs ≠ [] → ys ≠ [] →
      (∀ α ∈ xs, α.IsStandard) →
      ∀ (M : ClassicalModel.{u, v} P) (t : ClassicalTeam M),
        ClassicalSupports M t (.imp (Formula.bigLori xs) (Formula.bigLori ys)) ↔
          ClassicalSupports M t (Formula.bigLori (Formula.impResLists xs ys)) := by
    intro xs
    induction xs with
    | nil => intro _ hxs; exact absurd rfl hxs
    | cons α r ih =>
      intro ys _ hys hstd M t
      cases r with
      | nil =>
        simp only [Formula.bigLori_singleton, Formula.impResLists_singleton]
        rw [classicalSupports_bigLori_iff M t (by simp [hys])]
        constructor
        · intro h
          have hα : ClassicalIsTruthConditional.{u, v} α :=
            (hstd α (List.mem_cons_self ..)).classicalIsTruthConditional
          have hsplit : ∀ (zs : List (Formula P)), zs ≠ [] →
              ClassicalSupports M t (.imp α (Formula.bigLori zs)) →
              ∃ β ∈ zs, ClassicalSupports M t (.imp α β) := by
            intro zs
            induction zs with
            | nil => intro hzs; exact absurd rfl hzs
            | cons b r' ihz =>
              intro _ hαz
              cases r' with
              | nil => exact ⟨b, List.mem_cons_self .., hαz⟩
              | cons c r'' =>
                rw [Formula.bigLori_cons_cons] at hαz
                rcases classical_internal_split_property hα M t (fun _ hx ↦ hx ▸ hαz) with
                  hb | hr'
                · exact ⟨b, List.mem_cons_self .., hb⟩
                · obtain ⟨β, hβ, hαβ⟩ := ihz (List.cons_ne_nil c r'') hr'
                  exact ⟨β, List.mem_cons_of_mem _ hβ, hαβ⟩
          obtain ⟨β, hβ, hαβ⟩ := hsplit ys hys h
          exact ⟨.imp α β, List.mem_map.mpr ⟨β, hβ, rfl⟩, hαβ⟩
        · rintro ⟨_, hmem, hαβ⟩
          rcases List.mem_map.mp hmem with ⟨β, hβ, rfl⟩
          intro s hst hsα
          exact (classicalSupports_bigLori_iff M s hys).mpr ⟨β, hβ, hαβ s hst hsα⟩
      | cons α' r' =>
        have hrne : α' :: r' ≠ [] := List.cons_ne_nil α' r'
        have hstep : ClassicalSupports M t (.imp (.lori α (Formula.bigLori (α' :: r')))
            (Formula.bigLori ys)) ↔
            ClassicalSupports M t (.imp α (Formula.bigLori ys)) ∧
            ClassicalSupports M t (.imp (Formula.bigLori (α' :: r')) (Formula.bigLori ys)) := by
          refine ⟨fun h ↦ ⟨fun s hst hs ↦ h s hst (Or.inl hs),
              fun s hst hs ↦ h s hst (Or.inr hs)⟩,
            fun ⟨h₁, h₂⟩ s hst hs ↦ hs.elim (h₁ s hst) (h₂ s hst)⟩
        rw [Formula.bigLori_cons_cons, hstep]
        have h1 : ClassicalSupports M t (.imp α (Formula.bigLori ys)) ↔
            ∃ β ∈ ys, ClassicalSupports M t (.imp α β) := by
          have hα : ClassicalIsTruthConditional.{u, v} α :=
            (hstd α (List.mem_cons_self ..)).classicalIsTruthConditional
          constructor
          · intro h
            have hsplit : ∀ (zs : List (Formula P)), zs ≠ [] →
                ClassicalSupports M t (.imp α (Formula.bigLori zs)) →
                ∃ β ∈ zs, ClassicalSupports M t (.imp α β) := by
              intro zs
              induction zs with
              | nil => intro hzs; exact absurd rfl hzs
              | cons b r'' ihz =>
                intro _ hαz
                cases r'' with
                | nil => exact ⟨b, List.mem_cons_self .., hαz⟩
                | cons c r''' =>
                  rw [Formula.bigLori_cons_cons] at hαz
                  rcases classical_internal_split_property hα M t (fun _ hx ↦ hx ▸ hαz) with
                    hb | hr''
                  · exact ⟨b, List.mem_cons_self .., hb⟩
                  · obtain ⟨β, hβ, hαβ⟩ := ihz (List.cons_ne_nil c r''') hr''
                    exact ⟨β, List.mem_cons_of_mem _ hβ, hαβ⟩
            exact hsplit ys hys h
          · rintro ⟨β, hβ, hαβ⟩ s hst hsα
            exact (classicalSupports_bigLori_iff M s hys).mpr ⟨β, hβ, hαβ s hst hsα⟩
        rw [h1, ih ys hrne hys (fun x hx ↦ hstd x (List.mem_cons_of_mem _ hx)) M t,
          classicalSupports_bigLori_iff M t (Formula.impResLists_ne_nil (α' :: r') hys),
          classicalSupports_bigLori_iff M t (Formula.impResLists_ne_nil (α :: α' :: r') hys)]
        simp only [Formula.impResLists_cons_cons, List.mem_flatMap, List.mem_map]
        constructor
        · rintro ⟨⟨β, hβ, hαβ⟩, ⟨δ, hδ, hδt⟩⟩
          exact ⟨.and (.imp α β) δ, ⟨β, hβ, δ, hδ, rfl⟩, hαβ, hδt⟩
        · rintro ⟨_, ⟨β, hβ, δ, hδ, rfl⟩, hαβ, hδt⟩
          exact ⟨⟨β, hβ, hαβ⟩, ⟨δ, hδ, hδt⟩⟩
  induction φ with
  | var _ | bot => intro _ _; rfl
  | and ψ χ ih₁ ih₂ =>
    intro M t
    rw [classicalSupports_and, ih₁ M t, ih₂ M t,
      classicalSupports_bigLori_iff M t ψ.resolutions_ne_nil,
      classicalSupports_bigLori_iff M t χ.resolutions_ne_nil,
      classicalSupports_bigLori_iff M t (Formula.and ψ χ).resolutions_ne_nil]
    simp only [Formula.resolutions_and, List.mem_flatMap, List.mem_map]
    exact ⟨fun ⟨⟨α, hα, htα⟩, ⟨β, hβ, htβ⟩⟩ ↦ ⟨.and α β, ⟨α, hα, β, hβ, rfl⟩, htα, htβ⟩,
      fun ⟨_, ⟨α, hα, β, hβ, rfl⟩, htα, htβ⟩ ↦ ⟨⟨α, hα, htα⟩, ⟨β, hβ, htβ⟩⟩⟩
  | lor ψ χ ih₁ ih₂ =>
    intro M t
    rw [classicalSupports_lor,
      classicalSupports_bigLori_iff M t (Formula.lor ψ χ).resolutions_ne_nil]
    simp only [Formula.resolutions_lor, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨t₁, t₂, heq, h₁, h₂⟩
      obtain ⟨α, hα, ht₁α⟩ := (classicalSupports_bigLori_iff M t₁ ψ.resolutions_ne_nil).mp
        ((ih₁ M t₁).mp h₁)
      obtain ⟨β, hβ, ht₂β⟩ := (classicalSupports_bigLori_iff M t₂ χ.resolutions_ne_nil).mp
        ((ih₂ M t₂).mp h₂)
      exact ⟨.lor α β, ⟨α, hα, β, hβ, rfl⟩, t₁, t₂, heq, ht₁α, ht₂β⟩
    · rintro ⟨_, ⟨α, hα, β, hβ, rfl⟩, t₁, t₂, heq, ht₁α, ht₂β⟩
      exact ⟨t₁, t₂, heq,
        (ih₁ M t₁).mpr ((classicalSupports_bigLori_iff M t₁ ψ.resolutions_ne_nil).mpr
          ⟨α, hα, ht₁α⟩),
        (ih₂ M t₂).mpr ((classicalSupports_bigLori_iff M t₂ χ.resolutions_ne_nil).mpr
          ⟨β, hβ, ht₂β⟩)⟩
  | imp ψ χ ih₁ ih₂ =>
    intro M t
    have hrew : ClassicalSupports M t (.imp ψ χ) ↔
        ClassicalSupports M t
          (.imp (Formula.bigLori ψ.resolutions) (Formula.bigLori χ.resolutions)) :=
      forall_congr' fun s ↦ imp_congr_right fun _ ↦ imp_congr (ih₁ M s) (ih₂ M s)
    rw [hrew, Formula.resolutions_imp]
    exact himpList ψ.resolutions χ.resolutions ψ.resolutions_ne_nil χ.resolutions_ne_nil
      (fun _ h ↦ Formula.isStandard_of_mem_resolutions h) M t
  | lori ψ χ ih₁ ih₂ =>
    intro M t
    rw [classicalSupports_lori, ih₁ M t, ih₂ M t,
      classicalSupports_bigLori_iff M t ψ.resolutions_ne_nil,
      classicalSupports_bigLori_iff M t χ.resolutions_ne_nil,
      classicalSupports_bigLori_iff M t (Formula.lori ψ χ).resolutions_ne_nil]
    simp only [Formula.resolutions_lori, Formula.mem_listUnion_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨α, hα, htα⟩ ↦ ⟨α, Or.inl hα, htα⟩)
        (fun ⟨β, hβ, htβ⟩ ↦ ⟨β, Or.inr hβ, htβ⟩),
      fun ⟨γ, hγ, htγ⟩ ↦ hγ.elim (fun h1 ↦ Or.inl ⟨γ, h1, htγ⟩) (fun h2 ↦ Or.inr ⟨γ, h2, htγ⟩)⟩

/-- Classical propositional semantic entailment `Γ ⊨_CPL ψ` over valuations `P → Bool`. -/
def CplEntails (Γ : Set (IntFormula P)) (ψ : IntFormula P) : Prop :=
  ∀ w : P → Bool, (∀ γ ∈ Γ, γ.eval w = true) → ψ.eval w = true

lemma cplEntails_def (Γ : Set (IntFormula P)) (ψ : IntFormula P) :
    CplEntails Γ ψ = ∀ w : P → Bool, (∀ γ ∈ Γ, γ.eval w = true) → ψ.eval w = true := rfl

@[grind =] lemma cplEntails_iff {Γ : Set (IntFormula P)} {ψ : IntFormula P} :
    CplEntails Γ ψ ↔ ∀ w : P → Bool, (∀ γ ∈ Γ, γ.eval w = true) → ψ.eval w = true := Iff.rfl

/-- Conservativity of $\mathsf{InqB}^\lor$ over classical propositional logic $\mathsf{CPL}$:
for standard formulas $\Phi \cup \{\psi\} \subseteq \mathcal{L}_!$,
$\Phi \models_{\mathsf{InqB}^\lor} \psi \iff \Phi \models_{\mathsf{CPL}} \psi$.
Stated on embedded `IntFormula P` formulas. -/
theorem classicalEntails_ofIntFormula_iff_cpl (Γ : Set (IntFormula P)) (ψ : IntFormula P) :
    ClassicalEntails.{u, v} (Formula.ofIntFormula '' Γ) (Formula.ofIntFormula ψ) ↔
      CplEntails Γ ψ := by
  refine ⟨fun h w hw ↦ ?_, fun h M t ht ↦ ?_⟩
  · let M : ClassicalModel.{u, v} P := { World := PUnit.{v + 1}, val := fun _ ↦ w }
    have hsup : ClassicalSupports M {PUnit.unit} (Formula.ofIntFormula ψ) :=
      h M {PUnit.unit} fun φ hφ ↦ by
        rcases hφ with ⟨γ, hγ, rfl⟩
        rw [(Formula.isStandard_ofIntFormula γ).classicalIsTruthConditional M {PUnit.unit}]
        intro _ hx; subst hx
        rw [classicalTruth_iff_eval_toIntFormula, Formula.toIntFormula_ofIntFormula]
        exact hw γ hγ
    have htr : ClassicalTruth M PUnit.unit (Formula.ofIntFormula ψ) := hsup
    rwa [classicalTruth_iff_eval_toIntFormula, Formula.toIntFormula_ofIntFormula] at htr
  · rw [(Formula.isStandard_ofIntFormula ψ).classicalIsTruthConditional M t]
    intro w hwt
    rw [classicalTruth_iff_eval_toIntFormula, Formula.toIntFormula_ofIntFormula]
    refine h (M.val w) fun γ hγ ↦ ?_
    have htr : ClassicalTruth M w (Formula.ofIntFormula γ) :=
      (ht (Formula.ofIntFormula γ) ⟨γ, hγ, rfl⟩).anti (Set.singleton_subset_iff.mpr hwt)
    rwa [classicalTruth_iff_eval_toIntFormula, Formula.toIntFormula_ofIntFormula] at htr

/-- Equivalence of `CplEntails Γ ψ` with `ClassicIntProvable Γ ψ` (from `PaperLib`). -/
theorem cplEntails_iff_classicIntProvable (Γ : Set (IntFormula P)) (ψ : IntFormula P) :
    CplEntails Γ ψ ↔ ClassicIntProvable Γ ψ := by
  refine ⟨fun h ↦ ?_, fun h w hw ↦ h.eval_eq_top hw⟩
  rw [ClassicIntProvable.iff_forall_eval_eq_top]
  intro B _ v hmod
  by_contra hne
  obtain ⟨f, hf⟩ := BooleanAlgebra.exists_hom_bool_eq_false hne
  have htrue : ψ.eval (f ∘ v) = true := h (f ∘ v) fun γ hγ ↦ by
    have hmap := HeytingHomClass.map_intFormula_eval f v γ
    rw [← hmap, hmod γ hγ, map_top]; rfl
  have hfalse : ψ.eval (f ∘ v) = false := by
    rw [← HeytingHomClass.map_intFormula_eval f v ψ, hf]
  exact Bool.false_ne_true (hfalse.symm.trans htrue)

end ClassicalSemantics
end Papers.arxiv_1704_01866
