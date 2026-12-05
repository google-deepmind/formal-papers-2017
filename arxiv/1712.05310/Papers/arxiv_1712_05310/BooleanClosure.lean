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

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Logic.Embedding.Basic
public import Papers.arxiv_1712_05310.Semantics
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Boolean Closure of Epistemic Models

This module formalizes the boolean closure construction of epistemic models for BAPAL and its
semantic lemmas from the second half of Section 2.4 of Hans van Ditmarsch and Tim French,
*Quantifying over boolean announcements* (`arXiv:1712.05310`, `3bapal.tex` lines 600–739):

* `BooleanClosureAtom`: disjoint union `P ⊕ BoolFormula P` modeling `P̈` (`3bapal.tex:600-602`).
* `EpistemicKripke.booleanClosure`: the boolean closure `M̈` of an epistemic model `M`.
* `BoolFormula.tr`, `Formula.tr`: translation `tr` replacing each boolean-closure atom
  `Sum.inr φ₀` by `φ₀` while fixing `Sum.inl p` (`3bapal.tex:606`).
* `satisfies_box_booleanClosure_iff`: on `M̈`, `□ψ` reduces to quantifying over single atoms
  `q : BooleanClosureAtom P` (`3bapal.tex:605`).
* `satisfies_booleanClosure_iff_tr`: `M̈_s ⊨ ψ ↔ M_s ⊨ tr(ψ)` (Lemma `lemma.ii`).
* `satisfies_booleanClosure_mapAtom_iff`: `M̈_s ⊨ ψ ↔ M_s ⊨ ψ` for `ψ` over `P`
  (Corollary `cor.one`).
* `satisfies_posForm_dia_iff_booleanClosure`, `satisfies_posForm_dia_imp_booleanClosure_fresh`:
  witnessing `ψ{◇φ}` in `M` by `ψ{⟨p_q⟩φ}` in `M̈` for a fresh atom `Sum.inr q`
  (Lemma `anotherlemma`).
* `valid_mapAtom_of_valid`, `valid_mapAtom_inl_booleanClosure`, `valid_substAtom_fresh`,
  `satisfies_booleanClosure_subst_of_valid`, `satisfies_booleanClosure_necForm_of_valid`:
  atom-extension monotonicity of validity, fresh-atom substitution in valid formulas, and
  satisfaction of `φ[p_q / p]` in `M̈` for any infinite `P` (Lemma `yetanotherlemma`).
-/

public section

namespace Papers.arxiv_1712_05310

open PaperLib

universe u v v' w

/-- Atoms of the boolean closure `P̈ = P ⊔ {p_{φ₀} | φ₀ ∈ L_pl(P)}` (`3bapal.tex:600-602`). -/
abbrev BooleanClosureAtom (P : Type v) : Type v := P ⊕ BoolFormula P

section BooleanClosureModel

variable {A : Type u} {P : Type v} {S : Type w}

/-- The boolean closure `M̈` of an epistemic model `M` (`3bapal.tex:600-602`), extending the
valuation to `BooleanClosureAtom P` by keeping `M.val p` on `Sum.inl p` and assigning
`M.truthSet φ₀.toFormula` to `Sum.inr φ₀`. -/
@[expose]
def EpistemicKripke.booleanClosure (M : EpistemicModel A P S) :
    EpistemicModel A (BooleanClosureAtom P) S where
  setoid := M.setoid
  val
    | .inl p => M.val p
    | .inr φ₀ => (EpistemicKripke.truthSet M) φ₀.toFormula

@[simp]
lemma EpistemicKripke.booleanClosure_rel (M : EpistemicModel A P S) (a : A) (s t : S) :
    (EpistemicKripke.booleanClosure M).Rel a s t ↔ M.Rel a s t := by rfl

@[simp]
lemma EpistemicKripke.booleanClosure_val_inl (M : EpistemicModel A P S) (p : P) :
    (EpistemicKripke.booleanClosure M).val (.inl p) = M.val p := by rfl

@[simp]
lemma EpistemicKripke.booleanClosure_val_inr (M : EpistemicModel A P S) (φ₀ : BoolFormula P) :
    (EpistemicKripke.booleanClosure M).val (.inr φ₀) =
      (EpistemicKripke.truthSet M) φ₀.toFormula := by rfl

/-- Restricting a model to a subset commutes strictly with taking the boolean closure. -/
lemma EpistemicKripke.booleanClosure_restrict (M : EpistemicModel A P S) (T : Set S) :
    (EpistemicKripke.booleanClosure (M.restrict T)) =
      (EpistemicKripke.booleanClosure M).restrict T := by
  ext a x y
  · rfl
  · cases a with
    | inl p => rfl
    | inr φ₀ =>
      simp only [EpistemicKripke.booleanClosure_val_inr, EpistemicKripke.restrict_val,
        EpistemicKripke.mem_truthSet_iff, EpistemicKripke.satisfies_boolFormula]

end BooleanClosureModel

section Translation

variable {A : Type u} {P : Type v} {S : Type w}

/-- Translate a boolean formula over `BooleanClosureAtom P` into a boolean formula over `P` by
replacing each `Sum.inr φ₀` with `φ₀`. -/
@[expose]
def BoolFormula.tr (φ₀ : BoolFormula (BooleanClosureAtom P)) : BoolFormula P :=
  φ₀.bindAtom (fun q ↦ Sum.casesOn q BoolFormula.atom id)

/-- Translate a BAPAL formula over `BooleanClosureAtom P` into a BAPAL formula over `P` by
replacing each `Sum.inr φ₀` with `φ₀.toFormula` (`tr` in `3bapal.tex:606`). -/
@[expose]
def Formula.tr (ψ : Formula A (BooleanClosureAtom P)) : Formula A P :=
  ψ.bindAtom (fun q ↦ Sum.casesOn q Formula.atom BoolFormula.toFormula)

@[simp]
lemma BoolFormula.tr_atom_inl (p : P) :
    (BoolFormula.atom (.inl p)).tr = .atom p := by rfl

@[simp]
lemma BoolFormula.tr_atom_inr (φ₀ : BoolFormula P) :
    (BoolFormula.atom (.inr φ₀)).tr = φ₀ := by rfl

@[simp]
lemma BoolFormula.tr_neg (φ₀ : BoolFormula (BooleanClosureAtom P)) :
    φ₀.neg.tr = φ₀.tr.neg := by rfl

@[simp]
lemma BoolFormula.tr_and (φ₀ ψ₀ : BoolFormula (BooleanClosureAtom P)) :
    (φ₀.and ψ₀).tr = φ₀.tr.and ψ₀.tr := by rfl

@[simp]
lemma BoolFormula.tr_mapAtom_inl (φ₀ : BoolFormula P) :
    (φ₀.mapAtom Sum.inl).tr = φ₀ := by
  induction φ₀ <;> simp_all

@[simp]
lemma Formula.tr_atom_inl (p : P) :
    (Formula.atom (.inl p) : Formula A (BooleanClosureAtom P)).tr = .atom p := by rfl

@[simp]
lemma Formula.tr_atom_inr (φ₀ : BoolFormula P) :
    (Formula.atom (.inr φ₀) : Formula A (BooleanClosureAtom P)).tr = φ₀.toFormula := by rfl

@[simp]
lemma Formula.tr_neg (ψ : Formula A (BooleanClosureAtom P)) :
    ψ.neg.tr = ψ.tr.neg := by rfl

@[simp]
lemma Formula.tr_and (φ ψ : Formula A (BooleanClosureAtom P)) :
    (φ.and ψ).tr = φ.tr.and ψ.tr := by rfl

@[simp]
lemma Formula.tr_know (a : A) (ψ : Formula A (BooleanClosureAtom P)) :
    (Formula.know a ψ).tr = .know a ψ.tr := by rfl

@[simp]
lemma Formula.tr_ann (φ ψ : Formula A (BooleanClosureAtom P)) :
    (Formula.ann φ ψ).tr = .ann φ.tr ψ.tr := by rfl

@[simp]
lemma Formula.tr_box (ψ : Formula A (BooleanClosureAtom P)) :
    (Formula.box ψ).tr = .box ψ.tr := by rfl

@[simp]
lemma Formula.tr_imp (φ ψ : Formula A (BooleanClosureAtom P)) :
    (φ.imp ψ).tr = φ.tr.imp ψ.tr := by rfl

@[simp]
lemma Formula.tr_or (φ ψ : Formula A (BooleanClosureAtom P)) :
    (φ.or ψ).tr = φ.tr.or ψ.tr := by rfl

@[simp]
lemma Formula.tr_iff (φ ψ : Formula A (BooleanClosureAtom P)) :
    (φ.iff ψ).tr = φ.tr.iff ψ.tr := by rfl

@[simp]
lemma Formula.tr_hatK (a : A) (ψ : Formula A (BooleanClosureAtom P)) :
    (Formula.hatK a ψ).tr = .hatK a ψ.tr := by rfl

@[simp]
lemma Formula.tr_diaAnn (φ ψ : Formula A (BooleanClosureAtom P)) :
    (Formula.diaAnn φ ψ).tr = .diaAnn φ.tr ψ.tr := by rfl

@[simp]
lemma Formula.tr_dia (ψ : Formula A (BooleanClosureAtom P)) :
    (Formula.dia ψ).tr = .dia ψ.tr := by rfl

@[simp]
lemma Formula.tr_toFormula (φ₀ : BoolFormula (BooleanClosureAtom P)) :
    (φ₀.toFormula : Formula A (BooleanClosureAtom P)).tr = φ₀.tr.toFormula := by
  induction φ₀ with
  | atom q => cases q <;> rfl
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]

@[simp]
lemma Formula.tr_mapAtom_inl (ψ : Formula A P) :
    (ψ.mapAtom Sum.inl).tr = ψ := by
  induction ψ <;> simp_all

/-- Evaluation of a boolean formula in `(EpistemicKripke.booleanClosure M)` agrees with evaluation
  of its
translation `φ₀.tr` in `M`. -/
lemma satisfies_booleanClosure_boolFormula_iff (M : EpistemicModel A P S) (s : S)
    (φ₀ : BoolFormula (BooleanClosureAtom P)) :
    (EpistemicKripke.Satisfies (EpistemicKripke.booleanClosure M)) s φ₀.toFormula ↔
      (EpistemicKripke.Satisfies M) s φ₀.tr.toFormula := by
  induction φ₀ with
  | atom q =>
    cases q with
    | inl p => rfl
    | inr χ₀ => simp
  | neg _ ih => exact not_congr ih
  | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂

/-- The truth set of any boolean formula `φ₀` in `(EpistemicKripke.booleanClosure M)` equals the
  valuation of the
single atom `Sum.inr φ₀.tr` in `(EpistemicKripke.booleanClosure M)`. -/
lemma truthSet_booleanClosure_boolFormula (M : EpistemicModel A P S)
    (φ₀ : BoolFormula (BooleanClosureAtom P)) :
    (EpistemicKripke.truthSet (EpistemicKripke.booleanClosure M)) φ₀.toFormula =
      (EpistemicKripke.truthSet (EpistemicKripke.booleanClosure M)) (.atom (.inr φ₀.tr)) := by
  ext t
  simp only [EpistemicKripke.mem_truthSet_iff, EpistemicKripke.satisfies_atom,
    EpistemicKripke.booleanClosure_val_inr]
  exact satisfies_booleanClosure_boolFormula_iff (A := A) M t φ₀

/-- A boolean formula `φ₀` over `P` lifted via `Sum.inl` has the same satisfaction in
`(EpistemicKripke.booleanClosure M)` as `φ₀` has in `M`. -/
lemma satisfies_booleanClosure_mapAtom_bool_iff (M : EpistemicModel A P S) (s : S)
    (φ₀ : BoolFormula P) :
    (EpistemicKripke.Satisfies (EpistemicKripke.booleanClosure M)) s (φ₀.toFormula.mapAtom Sum.inl)
      ↔
      (EpistemicKripke.Satisfies M) s φ₀.toFormula := by
  rw [Formula.mapAtom_toFormula]
  simpa using satisfies_booleanClosure_boolFormula_iff (A := A) M s (φ₀.mapAtom Sum.inl)

/-- Announcing a boolean formula `φ₀` in `M` commutes with taking the boolean closure. -/
lemma booleanClosure_announce_bool (M : EpistemicModel A P S) (φ₀ : BoolFormula P) :
    (EpistemicKripke.booleanClosure ((EpistemicKripke.announce M) φ₀.toFormula)) =
      (EpistemicKripke.booleanClosure M).restrict ((EpistemicKripke.truthSet M) φ₀.toFormula) :=
  (EpistemicKripke.booleanClosure_restrict M) ((EpistemicKripke.truthSet M) φ₀.toFormula)

private lemma satisfies_restrict_congr_iff {Q : Type*} (M : EpistemicModel A Q S)
    {T₁ T₂ : Set S} (hT : ∀ x, x ∈ T₁ ↔ x ∈ T₂) (s : S) (ψ : Formula A Q) :
    (∀ h : s ∈ T₁, (EpistemicKripke.Satisfies (M.restrict T₁)) ⟨s, h⟩ ψ) ↔
      (∀ h : s ∈ T₂, (EpistemicKripke.Satisfies (M.restrict T₂)) ⟨s, h⟩ ψ) :=
  ⟨fun h hs₂ ↦ ((EpistemicKripke.Bisimilar.satisfies_iff (bisimilar_restrict_congr M hT s ((hT
    s).mpr hs₂))) ψ).mp
      (h ((hT s).mpr hs₂)),
    fun h hs₁ ↦ ((EpistemicKripke.Bisimilar.satisfies_iff (bisimilar_restrict_congr M hT s hs₁))
      ψ).mpr (h ((hT s).mp hs₁))⟩

private lemma satisfies_booleanClosure_ann_congr {M : EpistemicModel A P S}
    {φ₁ φ₂ : Formula A (BooleanClosureAtom P)}
    (h : ∀ x, (EpistemicKripke.Satisfies (EpistemicKripke.booleanClosure M)) x φ₁ ↔
      (EpistemicKripke.Satisfies (EpistemicKripke.booleanClosure M)) x φ₂)
    (s : S) (ψ : Formula A (BooleanClosureAtom P)) :
    (EpistemicKripke.Satisfies (EpistemicKripke.booleanClosure M)) s (.ann φ₁ ψ) ↔
      (EpistemicKripke.Satisfies (EpistemicKripke.booleanClosure M)) s (.ann φ₂ ψ) := by
  simp only [EpistemicKripke.satisfies_ann, EpistemicKripke.announce_eq_restrict]
  exact satisfies_restrict_congr_iff (EpistemicKripke.booleanClosure M)
    (T₁ := (EpistemicKripke.truthSet (EpistemicKripke.booleanClosure M)) φ₁) (T₂ :=
      (EpistemicKripke.truthSet (EpistemicKripke.booleanClosure M)) φ₂) h s ψ

/-- On a boolean-closed model `(EpistemicKripke.booleanClosure M)`, `□ψ` holds at `s` iff `[q]ψ`
  holds at `s` for
every single atom `q : BooleanClosureAtom P` (`3bapal.tex:605`). -/
theorem satisfies_box_booleanClosure_iff (M : EpistemicModel A P S) (s : S)
    (ψ : Formula A (BooleanClosureAtom P)) :
    (EpistemicKripke.Satisfies (EpistemicKripke.booleanClosure M)) s (.box ψ) ↔
      ∀ q : BooleanClosureAtom P,
        (EpistemicKripke.Satisfies (EpistemicKripke.booleanClosure M)) s (.ann (.atom q) ψ) := by
  rw [EpistemicKripke.satisfies_box]
  refine ⟨fun h q ↦ h (.atom q), fun h φ₀ ↦ ?_⟩
  refine (satisfies_booleanClosure_ann_congr (fun x ↦ ?_) s ψ).mpr (h (.inr φ₀.tr))
  simpa using satisfies_booleanClosure_boolFormula_iff (A := A) M x φ₀

/-- On `(EpistemicKripke.booleanClosure M)`, `□ψ` also holds at `s` iff `[p_{φ₀}]ψ` holds for every
  boolean formula
`φ₀ : BoolFormula P`. -/
theorem satisfies_box_booleanClosure_iff_inr (M : EpistemicModel A P S) (s : S)
    (ψ : Formula A (BooleanClosureAtom P)) :
    (EpistemicKripke.Satisfies (EpistemicKripke.booleanClosure M)) s (.box ψ) ↔
      ∀ φ₀ : BoolFormula P,
        (EpistemicKripke.Satisfies (EpistemicKripke.booleanClosure M)) s (.ann (.atom (.inr φ₀)) ψ)
          := by
  rw [satisfies_box_booleanClosure_iff]
  refine ⟨fun h φ₀ ↦ h (.inr φ₀), fun h q ↦ ?_⟩
  cases q with
  | inl p =>
    refine (satisfies_booleanClosure_ann_congr (fun x ↦ ?_) s ψ).mpr (h (.atom p))
    simp
  | inr φ₀ => exact h φ₀

/-- Truth preservation under the boolean-closure translation (Lemma `lemma.ii`, `3bapal.tex:607`):
`M̈_s ⊨ ψ ↔ M_s ⊨ tr(ψ)`. -/
theorem satisfies_booleanClosure_iff_tr (ψ : Formula A (BooleanClosureAtom P))
    (M : EpistemicModel A P S) (s : S) :
    (EpistemicKripke.Satisfies (EpistemicKripke.booleanClosure M)) s ψ ↔
      (EpistemicKripke.Satisfies M) s ψ.tr := by
  induction ψ generalizing S with
  | atom q =>
    cases q with
    | inl p => rfl
    | inr φ₀ => simp
  | neg _ ih => exact not_congr (ih M s)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ M s) (ih₂ M s)
  | know a _ ih => exact forall₂_congr fun t _ ↦ ih M t
  | ann φ ψ ih₁ ih₂ =>
    simp only [Formula.tr_ann, EpistemicKripke.satisfies_ann, EpistemicKripke.announce_eq_restrict]
    have hstep := satisfies_restrict_congr_iff (EpistemicKripke.booleanClosure M)
      (T₁ := (EpistemicKripke.truthSet (EpistemicKripke.booleanClosure M)) φ) (T₂ :=
        (EpistemicKripke.truthSet M) φ.tr) (fun x ↦ ih₁ M x) s ψ
    change (∀ h : (EpistemicKripke.Satisfies (EpistemicKripke.booleanClosure M)) s φ,
        (EpistemicKripke.Satisfies ((EpistemicKripke.booleanClosure M).restrict
          ((EpistemicKripke.truthSet
          (EpistemicKripke.booleanClosure M)) φ))) ⟨s, h⟩ ψ) ↔ _
    rw [show (∀ h : (EpistemicKripke.Satisfies (EpistemicKripke.booleanClosure M)) s φ,
        (EpistemicKripke.Satisfies ((EpistemicKripke.booleanClosure M).restrict
          ((EpistemicKripke.truthSet
          (EpistemicKripke.booleanClosure M)) φ))) ⟨s, h⟩ ψ) ↔
      (∀ h : s ∈ (EpistemicKripke.truthSet M) φ.tr,
        (EpistemicKripke.Satisfies ((EpistemicKripke.booleanClosure M).restrict
          ((EpistemicKripke.truthSet M) φ.tr)))
          ⟨s, h⟩ ψ) from hstep]
    refine forall_congr' fun hs ↦ ?_
    rw [← (EpistemicKripke.booleanClosure_restrict M) ((EpistemicKripke.truthSet M) φ.tr)]
    exact ih₂ (M.restrict ((EpistemicKripke.truthSet M) φ.tr)) ⟨s, hs⟩
  | box ψ ih =>
    rw [satisfies_box_booleanClosure_iff_inr, Formula.tr_box, EpistemicKripke.satisfies_box]
    refine forall_congr' fun φ₀ ↦ ?_
    simp only [EpistemicKripke.satisfies_ann, EpistemicKripke.announce_eq_restrict]
    have hstep := satisfies_restrict_congr_iff (EpistemicKripke.booleanClosure M)
      (T₁ := (EpistemicKripke.truthSet (EpistemicKripke.booleanClosure M)) (.atom (.inr φ₀))) (T₂ :=
        (EpistemicKripke.truthSet M) φ₀.toFormula)
      (fun x ↦ by simp) s ψ
    rw [show (∀ h : (EpistemicKripke.Satisfies (EpistemicKripke.booleanClosure M)) s (.atom (.inr
      φ₀)),
        (EpistemicKripke.Satisfies ((EpistemicKripke.booleanClosure M).restrict
          ((EpistemicKripke.truthSet
          (EpistemicKripke.booleanClosure M)) (.atom (.inr φ₀)))))
          ⟨s, h⟩ ψ) ↔
      (∀ h : s ∈ (EpistemicKripke.truthSet M) φ₀.toFormula,
        (EpistemicKripke.Satisfies ((EpistemicKripke.booleanClosure M).restrict
          ((EpistemicKripke.truthSet M)
          φ₀.toFormula))) ⟨s, h⟩ ψ) from hstep]
    refine forall_congr' fun hs ↦ ?_
    rw [← (EpistemicKripke.booleanClosure_restrict M) ((EpistemicKripke.truthSet M) φ₀.toFormula)]
    exact ih (M.restrict ((EpistemicKripke.truthSet M) φ₀.toFormula)) ⟨s, hs⟩

/-- Formulas over the base atoms `P` have the same truth value in `(EpistemicKripke.booleanClosure
  M)` and in `M`
(Corollary `cor.one`, `3bapal.tex:652-653`). -/
theorem satisfies_booleanClosure_mapAtom_iff (ψ : Formula A P)
    (M : EpistemicModel A P S) (s : S) :
    (EpistemicKripke.Satisfies (EpistemicKripke.booleanClosure M)) s (ψ.mapAtom Sum.inl) ↔
      (EpistemicKripke.Satisfies M) s ψ := by
  simpa using satisfies_booleanClosure_iff_tr (ψ.mapAtom Sum.inl) M s

end Translation

section PossibilityFormWitness

variable {A : Type u} {P : Type v} {S : Type w}

/-- Every `Sum.inr q` atom is fresh with respect to any formula lifted from `P` via `Sum.inl`. -/
lemma inr_not_mem_varSet_mapAtom_inl (φ : Formula A P) (q : BoolFormula P) :
    Sum.inr q ∉ (φ.mapAtom Sum.inl).varSet := by
  simp

private lemma posForm_varSet_mapAtom {R : Type*} (f : P → R) (ψ : PosForm A P) :
    (ψ.mapAtom f).varSet = f '' ψ.varSet := by
  induction ψ <;> simp_all [Set.image_union]

/-- Every `Sum.inr q` atom is fresh with respect to any possibility form lifted from `P` via
`Sum.inl`. -/
lemma inr_not_mem_posForm_varSet_mapAtom_inl (ψ : PosForm A P) (q : BoolFormula P) :
    Sum.inr q ∉ (ψ.mapAtom Sum.inl).varSet := by
  simp [posForm_varSet_mapAtom]

/-- Equivalence form of Lemma `anotherlemma` (`3bapal.tex:658-660`): a possibility form `ψ{◇φ}`
holds at `M_s` iff there is a boolean formula `q : BoolFormula P` such that `ψ{⟨p_q⟩φ}` holds at
`M̈_s`. -/
theorem satisfies_posForm_dia_iff_booleanClosure (ψ : PosForm A P) (φ : Formula A P)
    (M : EpistemicModel A P S) (s : S) :
    (EpistemicKripke.Satisfies M) s (ψ.fill (.dia φ)) ↔
      ∃ q : BoolFormula P,
        (EpistemicKripke.Satisfies (EpistemicKripke.booleanClosure M)) s
          ((ψ.mapAtom Sum.inl).fill (.diaAnn (.atom (.inr q)) (φ.mapAtom Sum.inl))) := by
  induction ψ generalizing S with
  | hole =>
    have hL : PosForm.hole.fill (Formula.dia φ) = .dia φ := by simp
    have hR : ∀ q : BoolFormula P,
        ((PosForm.hole : PosForm A P).mapAtom Sum.inl).fill
          (.diaAnn (.atom (.inr q)) (φ.mapAtom Sum.inl)) =
        .diaAnn (.atom (.inr q)) (φ.mapAtom Sum.inl) := fun _ ↦ by simp
    simp only [hL, hR, EpistemicKripke.satisfies_dia, EpistemicKripke.satisfies_diaAnn,
      EpistemicKripke.announce_eq_restrict]
    refine exists_congr fun q ↦ ?_
    have hiff : ∀ x : S,
      x ∈ (EpistemicKripke.truthSet (EpistemicKripke.booleanClosure M)) (.atom (.inr q)) ↔
        x ∈ (EpistemicKripke.truthSet M) q.toFormula := fun x ↦ by simp
    refine ⟨fun ⟨hs, hφ⟩ ↦ ?_, fun ⟨hs, hφ⟩ ↦ ?_⟩
    · have hs' : s ∈ (EpistemicKripke.truthSet (EpistemicKripke.booleanClosure M)) (.atom (.inr q))
      := (hiff s).mpr hs
      refine ⟨hs', ?_⟩
      have h1 := (satisfies_booleanClosure_mapAtom_iff φ
        (M.restrict ((EpistemicKripke.truthSet M) q.toFormula)) ⟨s, hs⟩).mpr hφ
      rw [(EpistemicKripke.booleanClosure_restrict M)] at h1
      exact ((EpistemicKripke.Bisimilar.satisfies_iff (bisimilar_restrict_congr
        (EpistemicKripke.booleanClosure M) hiff s hs')) _).mpr h1
    · have hs' : s ∈ (EpistemicKripke.truthSet M) q.toFormula := (hiff s).mp hs
      refine ⟨hs', ?_⟩
      have h1 := ((EpistemicKripke.Bisimilar.satisfies_iff (bisimilar_restrict_congr
        (EpistemicKripke.booleanClosure M) hiff s hs)) _).mp hφ
      rw [← (EpistemicKripke.booleanClosure_restrict M)] at h1
      exact (satisfies_booleanClosure_mapAtom_iff φ
        (M.restrict ((EpistemicKripke.truthSet M) q.toFormula)) ⟨s, hs'⟩).mp h1
  | and χ ψ ih =>
    have hL : (PosForm.and χ ψ).fill (.dia φ) = χ.and (ψ.fill (.dia φ)) := by simp
    have hR : ∀ q : BoolFormula P,
        ((PosForm.and χ ψ).mapAtom Sum.inl).fill
          (.diaAnn (.atom (.inr q)) (φ.mapAtom Sum.inl)) =
        (χ.mapAtom Sum.inl).and
          ((ψ.mapAtom Sum.inl).fill (.diaAnn (.atom (.inr q)) (φ.mapAtom Sum.inl))) :=
      fun _ ↦ by simp
    simp only [hL, hR, EpistemicKripke.satisfies_and]
    rw [ih M s, ← satisfies_booleanClosure_mapAtom_iff χ M s, ← exists_and_left]
  | hatK a ψ ih =>
    have hL : (PosForm.hatK a ψ).fill (.dia φ) = .hatK a (ψ.fill (.dia φ)) := by simp
    have hR : ∀ q : BoolFormula P,
        ((PosForm.hatK a ψ).mapAtom Sum.inl).fill
          (.diaAnn (.atom (.inr q)) (φ.mapAtom Sum.inl)) =
        .hatK a ((ψ.mapAtom Sum.inl).fill (.diaAnn (.atom (.inr q)) (φ.mapAtom Sum.inl))) :=
      fun _ ↦ by simp
    simp only [hL, hR, EpistemicKripke.satisfies_hatK, EpistemicKripke.booleanClosure_rel]
    constructor
    · rintro ⟨t, hst, ht⟩
      rcases (ih M t).mp ht with ⟨q, hq⟩
      exact ⟨q, t, hst, hq⟩
    · rintro ⟨q, t, hst, hq⟩
      exact ⟨t, hst, (ih M t).mpr ⟨q, hq⟩⟩
  | diaAnn χ ψ ih =>
    have hL : (PosForm.diaAnn χ ψ).fill (.dia φ) = .diaAnn χ (ψ.fill (.dia φ)) := by simp
    have hR : ∀ q : BoolFormula P,
        ((PosForm.diaAnn χ ψ).mapAtom Sum.inl).fill
          (.diaAnn (.atom (.inr q)) (φ.mapAtom Sum.inl)) =
        .diaAnn (χ.mapAtom Sum.inl)
          ((ψ.mapAtom Sum.inl).fill (.diaAnn (.atom (.inr q)) (φ.mapAtom Sum.inl))) :=
      fun _ ↦ by simp
    simp only [hL, hR, EpistemicKripke.satisfies_diaAnn, EpistemicKripke.announce_eq_restrict]
    have hiff : ∀ x : S,
      x ∈ (EpistemicKripke.truthSet (EpistemicKripke.booleanClosure M)) (χ.mapAtom Sum.inl) ↔
        x ∈ (EpistemicKripke.truthSet M) χ := fun x ↦ satisfies_booleanClosure_mapAtom_iff χ M x
    constructor
    · rintro ⟨hs, hψ⟩
      rcases (ih (M.restrict ((EpistemicKripke.truthSet M) χ)) ⟨s, hs⟩).mp hψ with ⟨q, hq⟩
      rw [(EpistemicKripke.booleanClosure_restrict M)] at hq
      have hs' : s ∈ (EpistemicKripke.truthSet (EpistemicKripke.booleanClosure M))
        (χ.mapAtom Sum.inl) :=
        (hiff s).mpr hs
      exact ⟨q, hs',
        ((EpistemicKripke.Bisimilar.satisfies_iff (bisimilar_restrict_congr
          (EpistemicKripke.booleanClosure M) hiff s hs')) _).mpr hq⟩
    · rintro ⟨q, hs, hψ⟩
      have hs' : s ∈ (EpistemicKripke.truthSet M) χ := (hiff s).mp hs
      refine ⟨hs', (ih (M.restrict ((EpistemicKripke.truthSet M) χ)) ⟨s, hs'⟩).mpr ⟨q, ?_⟩⟩
      rw [(EpistemicKripke.booleanClosure_restrict M)]
      exact ((EpistemicKripke.Bisimilar.satisfies_iff (bisimilar_restrict_congr
        (EpistemicKripke.booleanClosure M) hiff s hs)) _).mp hψ

/-- Forward implication with explicit freshness of the witnessing atom (Lemma `anotherlemma`,
`3bapal.tex:658-660`): if `M_s ⊨ ψ{◇φ}`, then there exists `q : BoolFormula P` such that
`M̈_s ⊨ ψ{⟨p_q⟩φ}` and `Sum.inr q` does not occur in `ψ` or `φ`. -/
theorem satisfies_posForm_dia_imp_booleanClosure_fresh (ψ : PosForm A P) (φ : Formula A P)
    (M : EpistemicModel A P S) (s : S) (h : (EpistemicKripke.Satisfies M) s (ψ.fill (.dia φ))) :
    ∃ q : BoolFormula P,
      Sum.inr q ∉ (ψ.mapAtom Sum.inl).varSet ∧
      Sum.inr q ∉ (φ.mapAtom Sum.inl).varSet ∧
      (EpistemicKripke.Satisfies (EpistemicKripke.booleanClosure M)) s
        ((ψ.mapAtom Sum.inl).fill (.diaAnn (.atom (.inr q)) (φ.mapAtom Sum.inl))) := by
  rcases (satisfies_posForm_dia_iff_booleanClosure ψ φ M s).mp h with ⟨q, hq⟩
  exact ⟨q, inr_not_mem_posForm_varSet_mapAtom_inl ψ q, inr_not_mem_varSet_mapAtom_inl φ q, hq⟩

end PossibilityFormWitness

section ValidityExtension

variable {A : Type u} {P : Type v} {Q : Type v'}

/-- Prefix token encoding of `BoolFormula P` into `List (Bool ⊕ P)` for cardinality and
countability bounds. -/
private def BoolFormula.toTokens : BoolFormula P → List (Bool ⊕ P)
  | .atom p => [Sum.inr p]
  | .neg φ => Sum.inl false :: φ.toTokens
  | .and φ ψ => Sum.inl true :: (φ.toTokens ++ ψ.toTokens)

private lemma BoolFormula.toTokens_parse_aux :
    ∀ (φ ψ : BoolFormula P) (rest₁ rest₂ : List (Bool ⊕ P)),
      φ.toTokens ++ rest₁ = ψ.toTokens ++ rest₂ → φ = ψ ∧ rest₁ = rest₂
  | .atom p, .atom q, r₁, r₂, h => by
    simp only [toTokens, List.singleton_append, List.cons.injEq, Sum.inr.injEq] at h
    exact ⟨congrArg BoolFormula.atom h.1, h.2⟩
  | .atom _, .neg _, _, _, h => by simp [toTokens] at h
  | .atom _, .and _ _, _, _, h => by simp [toTokens] at h
  | .neg _, .atom _, _, _, h => by simp [toTokens] at h
  | .neg φ, .neg ψ, r₁, r₂, h => by
    simp only [toTokens, List.cons_append, List.cons.injEq, true_and] at h
    rcases toTokens_parse_aux φ ψ r₁ r₂ h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | .neg _, .and _ _, _, _, h => by simp [toTokens] at h
  | .and _ _, .atom _, _, _, h => by simp [toTokens] at h
  | .and _ _, .neg _, _, _, h => by simp [toTokens] at h
  | .and φ₁ φ₂, .and ψ₁ ψ₂, r₁, r₂, h => by
    simp only [toTokens, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
    rcases toTokens_parse_aux φ₁ ψ₁ (φ₂.toTokens ++ r₁) (ψ₂.toTokens ++ r₂) h with ⟨rfl, h'⟩
    rcases toTokens_parse_aux φ₂ ψ₂ r₁ r₂ h' with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

private lemma BoolFormula.toTokens_injective :
    Function.Injective (BoolFormula.toTokens (P := P)) := by
  intro φ ψ h
  exact (BoolFormula.toTokens_parse_aux φ ψ [] [] (by simpa using h)).1

/-- `BoolFormula P` is countable whenever `P` is countable. -/
instance BoolFormula.instCountable [Countable P] : Countable (BoolFormula P) :=
  Function.Injective.countable BoolFormula.toTokens_injective

/-- Validity is invariant under any bijection `e : P ≃ Q` between atom types. -/
theorem valid_mapAtom_equiv (e : P ≃ Q) {φ : Formula A P}
    (h : Formula.Valid.{u, v, w} φ) :
    Formula.Valid.{u, v', w} (φ.mapAtom e) := by
  intro S M s
  exact (satisfies_mapAtom_iff e M s φ).mpr (h (M.comapVal e) s)

/-- Substituting a fresh atom `q ∉ φ.varSet` for `p` in a valid formula `φ` preserves validity. -/
theorem valid_substAtom_fresh [DecidableEq P] {φ : Formula A P}
    (h : Formula.Valid.{u, v, w} φ) (p q : P) (hq : q ∉ φ.varSet) :
    Formula.Valid.{u, v, w} (φ.substAtom p q) := by
  by_cases hpq : p = q
  · subst hpq
    simpa using h
  · have hswap : φ.substAtom p q = φ.mapAtom (Equiv.swap p q) := by
      rw [Formula.substAtom_eq_mapAtom]
      refine Formula.mapAtom_congr φ fun r hr ↦ ?_
      by_cases hrp : r = p
      · subst hrp
        simp
      · have hrq : r ≠ q := fun h' ↦ hq (h' ▸ hr)
        simp [hrp, Equiv.swap_apply_of_ne_of_ne hrp hrq]
    rw [hswap]
    exact valid_mapAtom_equiv (Equiv.swap p q) h

/-- Given a bijection `e₀ : P ≃ Q` with `P` infinite, any embedding `e : P ↪ Q` agrees on any
finite subset `F : Finset P` with some bijection `σ : P ≃ Q`. -/
private lemma exists_equiv_agree_on_finset_of_equiv [Infinite P]
    (e₀ : P ≃ Q) (e : P ↪ Q) (F : Finset P) :
    ∃ σ : P ≃ Q, ∀ p ∈ F, σ p = e p := by
  classical
  have : Infinite Q := Infinite.of_injective e₀ e₀.injective
  have hcardP : Cardinal.mk ((F : Set P)ᶜ : Set P) = Cardinal.mk P :=
    Cardinal.mk_compl_of_infinite (F : Set P)
      ((Cardinal.lt_aleph0_iff_set_finite.mpr F.finite_toSet).trans_le (Cardinal.aleph0_le_mk P))
  have hcardQ : Cardinal.mk (((F.image e : Finset Q) : Set Q)ᶜ : Set Q) = Cardinal.mk Q :=
    Cardinal.mk_compl_of_infinite ((F.image e : Finset Q) : Set Q)
      ((Cardinal.lt_aleph0_iff_set_finite.mpr (F.image e).finite_toSet).trans_le
        (Cardinal.aleph0_le_mk Q))
  let eP : {p : P // p ∉ F} ≃ P := Classical.choice (Cardinal.eq.mp hcardP)
  let eQ : {q : Q // q ∉ F.image e} ≃ Q := Classical.choice (Cardinal.eq.mp hcardQ)
  let eC : {p : P // p ∉ F} ≃ {q : Q // q ∉ F.image e} := (eP.trans e₀).trans eQ.symm
  let eF : {p : P // p ∈ F} ≃ {q : Q // q ∈ F.image e} :=
    { toFun := fun x ↦ ⟨e x.1, Finset.mem_image_of_mem e x.2⟩
      invFun := fun y ↦
        ⟨(Finset.mem_image.mp y.2).choose, (Finset.mem_image.mp y.2).choose_spec.1⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        exact e.injective (Finset.mem_image.mp (Finset.mem_image_of_mem e x.2)).choose_spec.2
      right_inv := fun y ↦ by
        apply Subtype.ext
        exact (Finset.mem_image.mp y.2).choose_spec.2 }
  let σ : P ≃ Q :=
    (Equiv.sumCompl (· ∈ F)).symm.trans ((eF.sumCongr eC).trans (Equiv.sumCompl (· ∈ F.image e)))
  refine ⟨σ, fun p hp ↦ ?_⟩
  simp [σ, eF, hp]

/-- Validity monotonicity along an embedding `e : P ↪ Q` between countable atom types with `P`
infinite: if `φ : Formula A P` is valid over `P`, then `φ.mapAtom e` is valid over `Q`. -/
theorem valid_mapAtom_of_valid [Infinite P] [Countable P] [Countable Q] (e : P ↪ Q)
    {φ : Formula A P} (h : Formula.Valid.{u, v, w} φ) :
    Formula.Valid.{u, v', w} (φ.mapAtom e) := by
  classical
  have : Infinite Q := Infinite.of_injective e e.injective
  rcases Countable.exists_injective_nat P with ⟨fP, hfP⟩
  rcases Countable.exists_injective_nat Q with ⟨fQ, hfQ⟩
  let ePNat : P ≃ ℕ :=
    Classical.choice (Function.Embedding.antisymm ⟨fP, hfP⟩ (Infinite.natEmbedding P))
  let eQNat : Q ≃ ℕ :=
    Classical.choice (Function.Embedding.antisymm ⟨fQ, hfQ⟩ (Infinite.natEmbedding Q))
  rcases exists_equiv_agree_on_finset_of_equiv (ePNat.trans eQNat.symm) e φ.vars with ⟨σ, hσ⟩
  have heq : φ.mapAtom e = φ.mapAtom σ := by
    refine Formula.mapAtom_congr φ fun p hp ↦ ?_
    exact (hσ p ((Formula.mem_vars_iff_mem_varSet φ p).mpr hp)).symm
  rw [heq]
  intro S M s
  exact valid_mapAtom_equiv σ h M s

/-- Every infinite atom type `P` has the same cardinality as its boolean closure
`BooleanClosureAtom P = P ⊕ BoolFormula P`. -/
private noncomputable def equivBooleanClosureAtom [Infinite P] :
    P ≃ BooleanClosureAtom P := by
  have htok : Cardinal.mk (BoolFormula P) ≤ Cardinal.mk (List (Bool ⊕ P)) :=
    Cardinal.mk_le_of_injective BoolFormula.toTokens_injective
  have hbp : Cardinal.mk (Bool ⊕ P) ≤ Cardinal.mk (P ⊕ P) := by
    let ι := Infinite.natEmbedding P
    refine Cardinal.mk_le_of_injective (f := fun x : Bool ⊕ P ↦
      match x with
      | .inl false => Sum.inl (ι 0)
      | .inl true => Sum.inl (ι 1)
      | .inr p => Sum.inr p) ?_
    intro x y hxy
    cases x with
    | inl b₁ =>
      cases y with
      | inl b₂ => cases b₁ <;> cases b₂ <;> simp at hxy ⊢
      | inr _ => cases b₁ <;> simp at hxy
    | inr p₁ =>
      cases y with
      | inl b₂ => cases b₂ <;> simp at hxy
      | inr p₂ => simpa using hxy
  have hpp : Cardinal.mk (P ⊕ P) = Cardinal.mk P := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.add_eq_self (Cardinal.aleph0_le_mk P)]
  have hbp_eq : Cardinal.mk (Bool ⊕ P) = Cardinal.mk P :=
    le_antisymm (hbp.trans_eq hpp) (Cardinal.mk_le_of_injective Sum.inr_injective)
  have hlist : Cardinal.mk (List (Bool ⊕ P)) = Cardinal.mk P := by
    have : Infinite (Bool ⊕ P) := Infinite.of_injective Sum.inr Sum.inr_injective
    rw [Cardinal.mk_list_eq_mk (Bool ⊕ P), hbp_eq]
  have hle : Cardinal.mk (BooleanClosureAtom P) ≤ Cardinal.mk P := by
    simp only [BooleanClosureAtom, Cardinal.mk_sum, Cardinal.lift_id]
    exact Cardinal.add_le_of_le (Cardinal.aleph0_le_mk P) le_rfl (htok.trans_eq hlist)
  have hge : Cardinal.mk P ≤ Cardinal.mk (BooleanClosureAtom P) :=
    Cardinal.mk_le_of_injective Sum.inl_injective
  exact Classical.choice (Cardinal.eq.mp (le_antisymm hge hle))

/-- Any formula valid over an infinite atom supply `P` remains valid over `BooleanClosureAtom P`. -/
theorem valid_mapAtom_inl_booleanClosure [Infinite P] {φ : Formula A P}
    (h : Formula.Valid.{u, v, w} φ) :
    Formula.Valid.{u, v, w} (φ.mapAtom (Sum.inl : P → BooleanClosureAtom P)) := by
  classical
  rcases exists_equiv_agree_on_finset_of_equiv equivBooleanClosureAtom
      ⟨(Sum.inl : P → BooleanClosureAtom P), Sum.inl_injective⟩ φ.vars with ⟨σ, hσ⟩
  have heq : φ.mapAtom (Sum.inl : P → BooleanClosureAtom P) = φ.mapAtom σ := by
    refine Formula.mapAtom_congr φ fun p hp ↦ ?_
    exact (hσ p ((Formula.mem_vars_iff_mem_varSet φ p).mpr hp)).symm
  rw [heq]
  intro S M s
  exact valid_mapAtom_equiv σ h M s

/-- Lemma `yetanotherlemma` (`3bapal.tex:720-722`): if `φ : Formula A P` is valid over an infinite
atom supply `P`, then for any `p : P`, any boolean formula `q : BoolFormula P`, and any pointed
epistemic model `M_s`, `M̈_s ⊨ φ[p_q / p]`. -/
theorem satisfies_booleanClosure_subst_of_valid [Infinite P] [DecidableEq P]
    {φ : Formula A P} (h : Formula.Valid.{u, v, w} φ)
    (p : P) (q : BoolFormula P) {S : Type w} (M : EpistemicModel A P S) (s : S) :
    (EpistemicKripke.Satisfies (EpistemicKripke.booleanClosure M)) s
      ((φ.mapAtom (Sum.inl : P → BooleanClosureAtom P)).substAtom (.inl p) (.inr q)) := by
  have hvalid : Formula.Valid.{u, v, w} (φ.mapAtom (Sum.inl : P → BooleanClosureAtom P)) :=
    valid_mapAtom_inl_booleanClosure h
  have hsubst : Formula.Valid.{u, v, w}
      ((φ.mapAtom (Sum.inl : P → BooleanClosureAtom P)).substAtom (.inl p) (.inr q)) :=
    valid_substAtom_fresh hvalid (.inl p) (.inr q) (inr_not_mem_varSet_mapAtom_inl φ q)
  exact hsubst (EpistemicKripke.booleanClosure M) s

private lemma necForm_varSet_mapAtom {R : Type*} (f : P → R) (ψ : NecForm A P) :
    (ψ.mapAtom f).varSet = f '' ψ.varSet := by
  induction ψ <;> simp_all [Set.image_union]

/-- Every `Sum.inr q` atom is fresh with respect to any necessity form lifted from `P` via
`Sum.inl`. -/
lemma inr_not_mem_necForm_varSet_mapAtom_inl (ψ : NecForm A P) (q : BoolFormula P) :
    Sum.inr q ∉ (ψ.mapAtom Sum.inl).varSet := by
  simp [necForm_varSet_mapAtom]

private lemma necForm_mapAtom_comp_congr {R : Type*} {f g : P → R} (ψ : NecForm A P)
    (h : ∀ r ∈ ψ.varSet, f r = g r) : ψ.mapAtom f = ψ.mapAtom g := by
  induction ψ with
  | hole => rfl
  | imp χ ψ' ih =>
    exact congrArg₂ NecForm.imp (Formula.mapAtom_congr χ fun r hr ↦ h r (Or.inl hr))
      (ih fun r hr ↦ h r (Or.inr hr))
  | know a ψ' ih => exact congrArg (NecForm.know a) (ih h)
  | ann χ ψ' ih =>
    exact congrArg₂ NecForm.ann (Formula.mapAtom_congr χ fun r hr ↦ h r (Or.inl hr))
      (ih fun r hr ↦ h r (Or.inr hr))

private lemma necForm_mapAtom_comp {R₁ R₂ : Type*} (g : R₁ → R₂) (f : P → R₁)
    (ψ : NecForm A P) : (ψ.mapAtom f).mapAtom g = ψ.mapAtom (g ∘ f) := by
  induction ψ <;> simp_all [Formula.mapAtom_comp]

/-- Specialization of Lemma `yetanotherlemma` to necessity forms `ψ([p]φ)` where `p` is fresh with
respect to `ψ` and `φ` (directly invoked in the soundness proof of rule `R□^1`). -/
theorem satisfies_booleanClosure_necForm_of_valid [Infinite P]
    {ψ : NecForm A P} {φ : Formula A P} {p : P}
    (hpψ : p ∉ ψ.varSet) (hpφ : p ∉ φ.varSet)
    (h : Formula.Valid.{u, v, w} (ψ.fill (.ann (.atom p) φ)))
    (q : BoolFormula P) {S : Type w} (M : EpistemicModel A P S) (s : S) :
    (EpistemicKripke.Satisfies (EpistemicKripke.booleanClosure M)) s
      ((ψ.mapAtom Sum.inl).fill (.ann (.atom (.inr q)) (φ.mapAtom Sum.inl))) := by
  classical
  have hsat := satisfies_booleanClosure_subst_of_valid h p q M s
  have hsub_ψ : (ψ.mapAtom Sum.inl).mapAtom
      (fun r : BooleanClosureAtom P ↦ if r = .inl p then .inr q else r) = ψ.mapAtom Sum.inl := by
    rw [necForm_mapAtom_comp]
    refine necForm_mapAtom_comp_congr ψ fun r hr ↦ ?_
    have hrp : r ≠ p := fun heq ↦ hpψ (heq ▸ hr)
    simp [hrp]
  have hsub_φ : (φ.mapAtom Sum.inl).mapAtom
      (fun r : BooleanClosureAtom P ↦ if r = .inl p then .inr q else r) = φ.mapAtom Sum.inl := by
    rw [Formula.mapAtom_comp]
    refine Formula.mapAtom_congr φ fun r hr ↦ ?_
    have hrp : r ≠ p := fun heq ↦ hpφ (heq ▸ hr)
    simp [hrp]
  have heq :
      (((ψ.fill (.ann (.atom p) φ)).mapAtom
        (Sum.inl : P → BooleanClosureAtom P)).substAtom (.inl p) (.inr q)) =
      (ψ.mapAtom Sum.inl).fill (.ann (.atom (.inr q)) (φ.mapAtom Sum.inl)) := by
    rw [← NecForm.fill_mapAtom, Formula.substAtom_eq_mapAtom, ← NecForm.fill_mapAtom, hsub_ψ]
    simp [hsub_φ]
  rwa [heq] at hsat

end ValidityExtension

end Papers.arxiv_1712_05310
