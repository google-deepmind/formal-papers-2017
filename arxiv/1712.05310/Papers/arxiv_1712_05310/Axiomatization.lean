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

public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_1712_05310.BooleanClosure

/-!
# Axiomatization, Soundness, and Proof Transformations of BAPAL

This module formalizes the axiom systems, soundness theorems, and proof transformations of Section 4
of Hans van Ditmarsch and Tim French, *Quantifying over boolean announcements*
(`arXiv:1712.05310`, `3bapal.tex` lines 870–970), proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems:

* **Axiom schemas and proof systems**: `Formula.IsPropTautology`, `IsBaseAxiom` (**P**, **K**,
  **T**, **4**, **5**, **AP**, **AN**, **AC**, **AK**, **AA**, **A□**), the infinitary system
  `ProvableOmega` (`\axiombapal^\omega`, with rule `R□^\omega`), the finitary necessity-form system
  `Provable1` (`\axiombapal^1`, with rule `R□^1`), the literal table `ProvableLiteral`
  (`3bapal.tex:875-899`), and the repaired finitary system `Provable` (`\axiombapal` augmented with
  the `[⊤]□φ → □φ` boundary axiom invoked in the proof of Lemma `lemma.trans` at `3bapal.tex:957`).
* **Soundness** (`3bapal.tex:920-939`):
  - `sound_rule_rBoxOmega`: soundness of infinitary rule `R□^\omega`;
  - `sound_rule_rBox1` (Proposition at `3bapal.tex:922-924`): soundness of finitary rule `R□^1`
    over infinite atom supplies via the boolean closure `M̈`;
  - `sound_rule_rBox` (Corollary at `3bapal.tex:933-935`): soundness of rule `R□`;
  - `ProvableOmega.sound`, `Provable1.sound`, `ProvableLiteral.sound`, `Provable.sound` (Theorem at
    `3bapal.tex:937-939`).
* **Boundary counterexample for literal `ProvableLiteral`**: `not_provableLiteral_box_topOf` shows
  that without `[⊤]□φ → □φ`, `□(p₀ → p₀)` is valid and provable in `\axiombapal^1` yet unprovable
  in the literal table `ProvableLiteral`.
* **System equivalences** (`3bapal.tex:949-970`):
  - `provable1_iff_provable` (repaired Lemma `lemma.trans`, `3bapal.tex:949-966`): finitary
    derivability equivalence `\axiombapal^1 = \axiombapal` via S5 + PAL necessity-form reduction;
  - `ProvableOmega.to_provable1` (`3bapal.tex:969`): `\axiombapal^\omega ⊆ \axiombapal^1` over
    infinite `P`.

Canonical-model completeness (`ProvableOmega.complete`, `Provable1.complete`, `Provable.complete`)
is proved in `Papers.arxiv_1712_05310.Completeness`.
-/

public section

namespace Papers.arxiv_1712_05310

open PaperLib

universe u v w

/-! ### Propositional Tautologies and Base Axiom Schemas -/

section AxiomsAndRules

variable {A : Type u} {P : Type v}

/-- Propositional truth-table evaluation of a BAPAL formula treating non-boolean-connective heads
(`atom`, `know`, `ann`, `box`) as atomic propositions under `v : Formula A P → Prop`. -/
@[expose, simp]
def Formula.evalProp (v : Formula A P → Prop) : Formula A P → Prop
  | .neg φ => ¬ φ.evalProp v
  | .and φ ψ => φ.evalProp v ∧ ψ.evalProp v
  | θ => v θ

@[simp]
lemma Formula.evalProp_imp (v : Formula A P → Prop) (φ ψ : Formula A P) :
    (φ.imp ψ).evalProp v ↔ (φ.evalProp v → ψ.evalProp v) := by
  change ¬ (φ.evalProp v ∧ ¬ ψ.evalProp v) ↔ _
  simp only [not_and, Classical.not_not]

@[simp]
lemma Formula.evalProp_or (v : Formula A P → Prop) (φ ψ : Formula A P) :
    (φ.or ψ).evalProp v ↔ φ.evalProp v ∨ ψ.evalProp v := by
  change ¬ (¬ φ.evalProp v ∧ ¬ ψ.evalProp v) ↔ _
  tauto

@[simp]
lemma Formula.evalProp_iff (v : Formula A P → Prop) (φ ψ : Formula A P) :
    (φ.iff ψ).evalProp v ↔ (φ.evalProp v ↔ ψ.evalProp v) := by
  change ((φ.imp ψ).and (ψ.imp φ)).evalProp v ↔ _
  simp only [evalProp, evalProp_imp, iff_iff_implies_and_implies]

@[simp]
lemma Formula.evalProp_topOf (v : Formula A P → Prop) (p : P) :
    (Formula.topOf p : Formula A P).evalProp v := by
  change ((Formula.atom p).imp (.atom p)).evalProp v
  simp

@[simp]
lemma Formula.evalProp_botOf (v : Formula A P → Prop) (p : P) :
    ¬ (Formula.botOf p : Formula A P).evalProp v :=
  not_not.mpr (Formula.evalProp_topOf v p)

/-- Evaluating `evalProp` against `M.Satisfies s` reproduces `M.Satisfies s φ`. -/
lemma Formula.evalProp_satisfies {S : Type w} (M : EpistemicModel A P S) (s : S)
    (φ : Formula A P) : φ.evalProp ((EpistemicKripke.Satisfies M) s) ↔
      (EpistemicKripke.Satisfies M) s φ := by
  induction φ with
  | neg _ ih => exact not_congr ih
  | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | atom _ | know _ _ | ann _ _ | box _ => rfl

/-- Propositional tautology predicate (`\mathbf{P}` in `3bapal.tex:879`). -/
@[expose]
def Formula.IsPropTautology (φ : Formula A P) : Prop :=
  ∀ v : Formula A P → Prop, φ.evalProp v

/-- Base axiom schemas of BAPAL (`3bapal.tex:879-890`): propositional tautologies (`P`), S5
knowledge axioms (`K`, `T`, `4`, `5`), PAL reduction axioms (`AP`, `AN`, `AC`, `AK`, `AA`), and
boolean announcement instantiation (`A□`). -/
inductive IsBaseAxiom : Formula A P → Prop
  | propTaut {φ : Formula A P} : φ.IsPropTautology → IsBaseAxiom φ
  | axiomK (a : A) (φ ψ : Formula A P) :
      IsBaseAxiom ((Formula.know a (φ.imp ψ)).imp ((Formula.know a φ).imp (.know a ψ)))
  | axiomT (a : A) (φ : Formula A P) :
      IsBaseAxiom ((Formula.know a φ).imp φ)
  | axiom4 (a : A) (φ : Formula A P) :
      IsBaseAxiom ((Formula.know a φ).imp (.know a (.know a φ)))
  | axiom5 (a : A) (φ : Formula A P) :
      IsBaseAxiom ((Formula.know a φ).neg.imp (.know a (Formula.know a φ).neg))
  | axiomAP (φ : Formula A P) (p : P) :
      IsBaseAxiom ((Formula.ann φ (.atom p)).iff (φ.imp (.atom p)))
  | axiomAN (φ ψ : Formula A P) :
      IsBaseAxiom ((Formula.ann φ ψ.neg).iff (φ.imp (Formula.ann φ ψ).neg))
  | axiomAC (φ ψ ψ' : Formula A P) :
      IsBaseAxiom ((Formula.ann φ (ψ.and ψ')).iff ((Formula.ann φ ψ).and (.ann φ ψ')))
  | axiomAK (a : A) (φ ψ : Formula A P) :
      IsBaseAxiom ((Formula.ann φ (.know a ψ)).iff (φ.imp (.know a (.ann φ ψ))))
  | axiomAA (φ ψ ψ' : Formula A P) :
      IsBaseAxiom ((Formula.ann φ (.ann ψ ψ')).iff (.ann (φ.and (.ann φ ψ)) ψ'))
  | axiomABox (φ : Formula A P) (ψ₀ : BoolFormula P) :
      IsBaseAxiom ((Formula.box φ).imp (.ann ψ₀.toFormula φ))

/-- Infinitary Hilbert system `\axiombapal^\omega` (`3bapal.tex:908, 914`), with rule
`R□^\omega`. -/
inductive ProvableOmega : Formula A P → Prop
  | ax {φ : Formula A P} : IsBaseAxiom φ → ProvableOmega φ
  | mp {φ ψ : Formula A P} : ProvableOmega φ → ProvableOmega (φ.imp ψ) → ProvableOmega ψ
  | necK (a : A) {φ : Formula A P} : ProvableOmega φ → ProvableOmega (.know a φ)
  | necA (ψ : Formula A P) {φ : Formula A P} : ProvableOmega φ → ProvableOmega (.ann ψ φ)
  | rBoxOmega {ψ : NecForm A P} {φ : Formula A P} :
      (∀ φ₀ : BoolFormula P, ProvableOmega (ψ.fill (.ann φ₀.toFormula φ))) →
        ProvableOmega (ψ.fill (.box φ))

/-- Finitary necessity-form Hilbert system `\axiombapal^1` (`3bapal.tex:909, 915`), with rule
`R□^1`. -/
inductive Provable1 : Formula A P → Prop
  | ax {φ : Formula A P} : IsBaseAxiom φ → Provable1 φ
  | mp {φ ψ : Formula A P} : Provable1 φ → Provable1 (φ.imp ψ) → Provable1 ψ
  | necK (a : A) {φ : Formula A P} : Provable1 φ → Provable1 (.know a φ)
  | necA (ψ : Formula A P) {φ : Formula A P} : Provable1 φ → Provable1 (.ann ψ φ)
  | rBox1 {ψ : NecForm A P} {φ : Formula A P} {p : P}
      (hpψ : p ∉ ψ.varSet) (hpφ : p ∉ φ.varSet) :
      Provable1 (ψ.fill (.ann (.atom p) φ)) → Provable1 (ψ.fill (.box φ))

/-- Literal printed Hilbert system of Definition 11 (`3bapal.tex:875-899`), without the `[⊤]□φ → □φ`
boundary axiom used in `3bapal.tex:957`. -/
inductive ProvableLiteral : Formula A P → Prop
  | ax {φ : Formula A P} : IsBaseAxiom φ → ProvableLiteral φ
  | mp {φ ψ : Formula A P} : ProvableLiteral φ → ProvableLiteral (φ.imp ψ) → ProvableLiteral ψ
  | necK (a : A) {φ : Formula A P} : ProvableLiteral φ → ProvableLiteral (.know a φ)
  | necA (ψ : Formula A P) {φ : Formula A P} : ProvableLiteral φ → ProvableLiteral (.ann ψ φ)
  | rBox {ψ φ' φ : Formula A P} {p : P}
      (hpψ : p ∉ ψ.varSet) (hpφ' : p ∉ φ'.varSet) (hpφ : p ∉ φ.varSet) :
      ProvableLiteral (ψ.imp (.ann φ' (.ann (.atom p) φ))) →
        ProvableLiteral (ψ.imp (.ann φ' (.box φ)))

/-- Finitary Hilbert system `\axiombapal` (`3bapal.tex:875-899` together with the `[⊤]□φ → □φ`
boundary axiom invoked in the proof of Lemma `lemma.trans` at `3bapal.tex:957`). -/
inductive Provable : Formula A P → Prop
  | ax {φ : Formula A P} : IsBaseAxiom φ → Provable φ
  | topAnnBox (p₀ : P) (φ : Formula A P) :
      Provable ((Formula.ann (.topOf p₀) (.box φ)).imp (.box φ))
  | mp {φ ψ : Formula A P} : Provable φ → Provable (φ.imp ψ) → Provable ψ
  | necK (a : A) {φ : Formula A P} : Provable φ → Provable (.know a φ)
  | necA (ψ : Formula A P) {φ : Formula A P} : Provable φ → Provable (.ann ψ φ)
  | rBox {ψ φ' φ : Formula A P} {p : P}
      (hpψ : p ∉ ψ.varSet) (hpφ' : p ∉ φ'.varSet) (hpφ : p ∉ φ.varSet) :
      Provable (ψ.imp (.ann φ' (.ann (.atom p) φ))) →
        Provable (ψ.imp (.ann φ' (.box φ)))

end AxiomsAndRules

/-! ### Soundness Theorems and Literal Boundary Counterexample -/

section Soundness

variable {A : Type u} {P : Type v}

/-- Every base axiom of BAPAL is valid across all epistemic models. -/
theorem IsBaseAxiom.valid {φ : Formula A P} (h : IsBaseAxiom φ) : Formula.Valid.{u, v, w} φ := by
  intro S M s
  cases h with
  | propTaut htaut => exact (Formula.evalProp_satisfies M s _).mp (htaut
    ((EpistemicKripke.Satisfies M) s))
  | axiomK a χ ψ =>
    simp only [EpistemicKripke.satisfies_imp, EpistemicKripke.satisfies_know]
    exact fun h₁ h₂ t hst ↦ h₁ t hst (h₂ t hst)
  | axiomT a χ =>
    simp only [EpistemicKripke.satisfies_imp, EpistemicKripke.satisfies_know]
    exact fun h ↦ h s (M.rel_refl a s)
  | axiom4 a χ =>
    simp only [EpistemicKripke.satisfies_imp, EpistemicKripke.satisfies_know]
    exact fun h t hst r htr ↦ h r (M.rel_trans hst htr)
  | axiom5 a χ =>
    simp only [EpistemicKripke.satisfies_imp, EpistemicKripke.satisfies_neg,
      EpistemicKripke.satisfies_know]
    exact fun hnot t hst hKt ↦ hnot fun r hsr ↦ hKt r (M.rel_trans (M.rel_symm hst) hsr)
  | axiomAP χ p =>
    simp [EpistemicKripke.announce_eq_restrict]
  | axiomAN χ ψ =>
    simp only [EpistemicKripke.satisfies_iff, EpistemicKripke.satisfies_ann,
      EpistemicKripke.satisfies_neg, EpistemicKripke.satisfies_imp]
    tauto
  | axiomAC χ ψ ψ' =>
    simp only [EpistemicKripke.satisfies_iff, EpistemicKripke.satisfies_ann,
      EpistemicKripke.satisfies_and]
    exact ⟨fun h ↦ ⟨fun hχ ↦ (h hχ).1, fun hχ ↦ (h hχ).2⟩,
      fun ⟨h₁, h₂⟩ hχ ↦ ⟨h₁ hχ, h₂ hχ⟩⟩
  | axiomAK a χ ψ =>
    simp only [EpistemicKripke.satisfies_iff, EpistemicKripke.satisfies_ann,
      EpistemicKripke.satisfies_know, EpistemicKripke.satisfies_imp,
      EpistemicKripke.announce_eq_restrict, EpistemicKripke.restrict_rel]
    exact ⟨fun h hχ t hst htχ ↦ h hχ ⟨t, htχ⟩ hst, fun h hχ t hst ↦ h hχ t.1 hst t.2⟩
  | axiomAA χ ψ ψ' =>
    rw [EpistemicKripke.satisfies_iff]
    exact satisfies_ann_ann_iff M s χ ψ ψ'
  | axiomABox χ ψ₀ =>
    simp only [EpistemicKripke.satisfies_imp, EpistemicKripke.satisfies_box]
    exact fun h ↦ h ψ₀

/-- Pointwise semantic characterization of `ψ(□φ)` for any necessity form `ψ`. -/
lemma satisfies_necForm_box_iff {S : Type w} (M : EpistemicModel A P S) (s : S)
    (ψ : NecForm A P) (φ : Formula A P) :
    (EpistemicKripke.Satisfies M) s (ψ.fill (.box φ)) ↔
      ∀ φ₀ : BoolFormula P, (EpistemicKripke.Satisfies M) s (ψ.fill (.ann φ₀.toFormula φ)) := by
  induction ψ generalizing S with
  | hole => exact (EpistemicKripke.satisfies_box M) s φ
  | imp χ ψ ih =>
    change (EpistemicKripke.Satisfies M) s (χ.imp (ψ.fill (.box φ))) ↔
      ∀ φ₀ : BoolFormula P,
        (EpistemicKripke.Satisfies M) s (χ.imp (ψ.fill (.ann φ₀.toFormula φ)))
    simp only [EpistemicKripke.satisfies_imp, ih]
    exact imp_forall_iff
  | know a ψ ih =>
    change (EpistemicKripke.Satisfies M) s (.know a (ψ.fill (.box φ))) ↔
      ∀ φ₀ : BoolFormula P,
        (EpistemicKripke.Satisfies M) s (.know a (ψ.fill (.ann φ₀.toFormula φ)))
    simp only [EpistemicKripke.satisfies_know]
    exact ⟨fun h φ₀ t hst ↦ (ih M t).mp (h t hst) φ₀,
      fun h t hst ↦ (ih M t).mpr fun φ₀ ↦ h φ₀ t hst⟩
  | ann χ ψ ih =>
    change (EpistemicKripke.Satisfies M) s (.ann χ (ψ.fill (.box φ))) ↔
      ∀ φ₀ : BoolFormula P,
        (EpistemicKripke.Satisfies M) s (.ann χ (ψ.fill (.ann φ₀.toFormula φ)))
    simp only [EpistemicKripke.satisfies_ann]
    exact ⟨fun h φ₀ hχ ↦ (ih ((EpistemicKripke.announce M) χ) ⟨s, hχ⟩).mp (h hχ) φ₀,
      fun h hχ ↦ (ih ((EpistemicKripke.announce M) χ) ⟨s, hχ⟩).mpr fun φ₀ ↦ h φ₀ hχ⟩

/-- Soundness of infinitary rule `R□^\omega` (`3bapal.tex:920`). -/
theorem sound_rule_rBoxOmega {ψ : NecForm A P} {φ : Formula A P}
    (h : ∀ φ₀ : BoolFormula P, Formula.Valid.{u, v, w} (ψ.fill (.ann φ₀.toFormula φ))) :
    Formula.Valid.{u, v, w} (ψ.fill (.box φ)) :=
  fun M s ↦ (satisfies_necForm_box_iff M s ψ φ).mpr fun φ₀ ↦ h φ₀ M s

/-- Soundness of `\axiombapal^\omega` (`3bapal.tex:946`). -/
theorem ProvableOmega.sound {φ : Formula A P} (h : ProvableOmega φ) :
    Formula.Valid.{u, v, w} φ := by
  induction h with
  | ax hax => exact hax.valid
  | mp _ _ ih₁ ih₂ =>
    intro S M s
    exact ((EpistemicKripke.satisfies_imp M) s _ _).mp (ih₂ M s) (ih₁ M s)
  | necK a _ ih =>
    intro S M s
    exact ((EpistemicKripke.satisfies_know M) s a _).mpr fun t _ ↦ ih M t
  | necA ψ _ ih =>
    intro S M s
    exact ((EpistemicKripke.satisfies_ann M) s ψ _).mpr fun hs ↦ ih ((EpistemicKripke.announce M)
      ψ) ⟨s, hs⟩
  | rBoxOmega _ ih => exact sound_rule_rBoxOmega ih

private lemma PosForm.satisfies_congr {Q : Type*} {ψ : PosForm A Q} {χ₁ χ₂ : Formula A Q}
    (h : ∀ {T : Type w} (N : EpistemicModel A Q T) (t : T),
      (EpistemicKripke.Satisfies N) t χ₁ ↔ (EpistemicKripke.Satisfies N) t χ₂)
    {S : Type w} (M : EpistemicModel A Q S) (s : S) :
    (EpistemicKripke.Satisfies M) s (ψ.fill χ₁) ↔ (EpistemicKripke.Satisfies M) s (ψ.fill χ₂) := by
  induction ψ generalizing S with
  | hole => exact h M s
  | and α ψ ih =>
    change (EpistemicKripke.Satisfies M) s (α.and (ψ.fill χ₁)) ↔
      (EpistemicKripke.Satisfies M) s (α.and (ψ.fill χ₂))
    simp only [EpistemicKripke.satisfies_and]
    exact and_congr_right fun _ ↦ ih M s
  | hatK a ψ ih =>
    change (EpistemicKripke.Satisfies M) s (.hatK a (ψ.fill χ₁)) ↔
      (EpistemicKripke.Satisfies M) s (.hatK a (ψ.fill χ₂))
    simp only [EpistemicKripke.satisfies_hatK]
    exact exists_congr fun t ↦ and_congr_right fun _ ↦ ih M t
  | diaAnn α ψ ih =>
    change (EpistemicKripke.Satisfies M) s (.diaAnn α (ψ.fill χ₁)) ↔
      (EpistemicKripke.Satisfies M) s (.diaAnn α (ψ.fill χ₂))
    simp only [EpistemicKripke.satisfies_diaAnn]
    exact exists_congr fun hα ↦ ih ((EpistemicKripke.announce M) α) ⟨s, hα⟩

/-- Soundness of finitary derivation rule `R□^1` (Proposition at `3bapal.tex:922-924`). -/
theorem sound_rule_rBox1 [Infinite P] {ψ : NecForm A P} {φ : Formula A P} {p : P}
    (hpψ : p ∉ ψ.varSet) (hpφ : p ∉ φ.varSet)
    (h : Formula.Valid.{u, v, w} (ψ.fill (.ann (.atom p) φ))) :
    Formula.Valid.{u, v, w} (ψ.fill (.box φ)) := by
  intro S M s
  by_contra hnot
  have hneg : (EpistemicKripke.Satisfies M) s (ψ.fill (.box φ)).neg := hnot
  rw [satisfies_neg_necForm_iff_posForm_dual] at hneg
  have hdia : (EpistemicKripke.Satisfies M) s (ψ.dual.fill (.dia φ.neg)) := by
    refine (PosForm.satisfies_congr (fun N t ↦ ?_) M s).mp hneg
    simp only [EpistemicKripke.satisfies_neg, EpistemicKripke.satisfies_box,
      EpistemicKripke.satisfies_dia, EpistemicKripke.satisfies_ann,
      EpistemicKripke.satisfies_diaAnn, not_forall]
  rcases (satisfies_posForm_dia_iff_booleanClosure ψ.dual φ.neg M s).mp hdia with ⟨q, hq⟩
  have hvalid_bc := satisfies_booleanClosure_necForm_of_valid hpψ hpφ h q M s
  have hnot_bc : (EpistemicKripke.Satisfies (EpistemicKripke.booleanClosure M)) s
      (((ψ.mapAtom Sum.inl).fill (.ann (.atom (.inr q)) (φ.mapAtom Sum.inl))).neg) := by
    rw [satisfies_neg_necForm_iff_posForm_dual, PosForm.mapAtom_dual]
    refine (PosForm.satisfies_congr (fun N t ↦ ?_) (EpistemicKripke.booleanClosure M) s).mp hq
    change (EpistemicKripke.Satisfies N) t (.diaAnn (.atom (.inr q)) (φ.mapAtom Sum.inl).neg) ↔
      (EpistemicKripke.Satisfies N) t ((Formula.ann (.atom (.inr q)) (φ.mapAtom Sum.inl)).neg)
    simp only [EpistemicKripke.satisfies_diaAnn, EpistemicKripke.satisfies_neg,
      EpistemicKripke.satisfies_ann, not_forall]
  exact hnot_bc hvalid_bc

/-- Soundness of finitary derivation rule `R□` (Corollary at `3bapal.tex:933-935`). -/
theorem sound_rule_rBox [Infinite P] {ψ φ' φ : Formula A P} {p : P}
    (hpψ : p ∉ ψ.varSet) (hpφ' : p ∉ φ'.varSet) (hpφ : p ∉ φ.varSet)
    (h : Formula.Valid.{u, v, w} (ψ.imp (.ann φ' (.ann (.atom p) φ)))) :
    Formula.Valid.{u, v, w} (ψ.imp (.ann φ' (.box φ))) := by
  intro S M s
  have hpnec : p ∉ (NecForm.imp ψ (.ann φ' .hole)).varSet := by
    simp [hpψ, hpφ']
  exact sound_rule_rBox1 (ψ := NecForm.imp ψ (.ann φ' .hole)) hpnec hpφ h M s

/-- Soundness of `\axiombapal^1`. -/
theorem Provable1.sound [Infinite P] {φ : Formula A P} (h : Provable1 φ) :
    Formula.Valid.{u, v, w} φ := by
  induction h with
  | ax hax => exact hax.valid
  | mp _ _ ih₁ ih₂ =>
    intro S M s
    exact ((EpistemicKripke.satisfies_imp M) s _ _).mp (ih₂ M s) (ih₁ M s)
  | necK a _ ih =>
    intro S M s
    exact ((EpistemicKripke.satisfies_know M) s a _).mpr fun t _ ↦ ih M t
  | necA ψ _ ih =>
    intro S M s
    exact ((EpistemicKripke.satisfies_ann M) s ψ _).mpr fun hs ↦ ih ((EpistemicKripke.announce M)
      ψ) ⟨s, hs⟩
  | rBox1 hpψ hpφ _ ih => exact sound_rule_rBox1 hpψ hpφ ih

/-- Soundness of the literal table `ProvableLiteral` (Theorem at `3bapal.tex:937-939`). -/
theorem ProvableLiteral.sound [Infinite P] {φ : Formula A P} (h : ProvableLiteral φ) :
    Formula.Valid.{u, v, w} φ := by
  induction h with
  | ax hax => exact hax.valid
  | mp _ _ ih₁ ih₂ =>
    intro S M s
    exact ((EpistemicKripke.satisfies_imp M) s _ _).mp (ih₂ M s) (ih₁ M s)
  | necK a _ ih =>
    intro S M s
    exact ((EpistemicKripke.satisfies_know M) s a _).mpr fun t _ ↦ ih M t
  | necA ψ _ ih =>
    intro S M s
    exact ((EpistemicKripke.satisfies_ann M) s ψ _).mpr fun hs ↦ ih ((EpistemicKripke.announce M)
      ψ) ⟨s, hs⟩
  | rBox hpψ hpφ' hpφ _ ih => exact sound_rule_rBox hpψ hpφ' hpφ ih

/-- Validity of `[⊤]□φ → □φ` (`3bapal.tex:957`). -/
lemma valid_topAnnBox (p₀ : P) (φ : Formula A P) :
    Formula.Valid.{u, v, w} ((Formula.ann (.topOf p₀) (.box φ)).imp (.box φ)) := by
  intro S M s
  rw [EpistemicKripke.satisfies_imp, EpistemicKripke.satisfies_ann,
    EpistemicKripke.announce_eq_restrict]
  intro h
  have htop := (EpistemicKripke.satisfies_topOf M) s p₀
  have hbis : EpistemicKripke.Bisimilar (M.restrict ((EpistemicKripke.truthSet M) (.topOf p₀))) ⟨s,
    htop⟩ M s :=
    ⟨fun x y ↦ x.1 = y, ⟨⟨⟨s, htop⟩, s, rfl⟩, fun _ _ hxy _ _ ↦ by simp [hxy],
      fun _ _ hxy _ t ht ↦ ⟨t.1, hxy ▸ ht, rfl⟩,
      fun _ _ hxy _ t ht ↦ ⟨⟨t, (EpistemicKripke.satisfies_topOf M) t p₀⟩, by simpa [hxy] using ht,
        rfl⟩⟩, rfl⟩
  exact ((EpistemicKripke.Bisimilar.satisfies_iff hbis) (.box φ)).mp (h htop)

/-- Soundness of `\axiombapal` (Theorem at `3bapal.tex:937-939`). -/
theorem Provable.sound [Infinite P] {φ : Formula A P} (h : Provable φ) :
    Formula.Valid.{u, v, w} φ := by
  induction h with
  | ax hax => exact hax.valid
  | topAnnBox p₀ φ => exact valid_topAnnBox p₀ φ
  | mp _ _ ih₁ ih₂ =>
    intro S M s
    exact ((EpistemicKripke.satisfies_imp M) s _ _).mp (ih₂ M s) (ih₁ M s)
  | necK a _ ih =>
    intro S M s
    exact ((EpistemicKripke.satisfies_know M) s a _).mpr fun t _ ↦ ih M t
  | necA ψ _ ih =>
    intro S M s
    exact ((EpistemicKripke.satisfies_ann M) s ψ _).mpr fun hs ↦ ih ((EpistemicKripke.announce M)
      ψ) ⟨s, hs⟩
  | rBox hpψ hpφ' hpφ _ ih => exact sound_rule_rBox hpψ hpφ' hpφ ih

/-! #### 2-Valued Invariant Separating `ProvableLiteral` from `Provable1` -/

private def evalInner (v : P → Bool) : Formula A P → Bool
  | .atom p => v p
  | .neg φ => !evalInner v φ
  | .and φ ψ => evalInner v φ && evalInner v ψ
  | .know _ φ => evalInner v φ
  | .ann α β => !evalInner v α || evalInner v β
  | .box φ => evalInner v φ

private def evalOuter (v : P → Bool) : Formula A P → Bool
  | .atom p => v p
  | .neg φ => !evalOuter v φ
  | .and φ ψ => evalOuter v φ && evalOuter v ψ
  | .know _ φ => evalOuter v φ
  | .ann α β => !evalOuter v α || evalInner v β
  | .box _ => false

private lemma evalInner_congr {v₁ v₂ : P → Bool} (φ : Formula A P)
    (h : ∀ r ∈ φ.varSet, v₁ r = v₂ r) : evalInner v₁ φ = evalInner v₂ φ := by
  induction φ with
  | atom p => exact h p (Set.mem_singleton p)
  | neg _ ih | know _ _ ih | box _ ih => simp [evalInner, ih h]
  | and _ _ ih₁ ih₂ | ann _ _ ih₁ ih₂ =>
    simp [evalInner, ih₁ fun r hr ↦ h r (Or.inl hr), ih₂ fun r hr ↦ h r (Or.inr hr)]

private lemma evalOuter_congr {v₁ v₂ : P → Bool} (φ : Formula A P)
    (h : ∀ r ∈ φ.varSet, v₁ r = v₂ r) : evalOuter v₁ φ = evalOuter v₂ φ := by
  induction φ with
  | atom p => exact h p (Set.mem_singleton p)
  | neg _ ih | know _ _ ih => simp [evalOuter, ih h]
  | and _ _ ih₁ ih₂ =>
    simp [evalOuter, ih₁ fun r hr ↦ h r (Or.inl hr), ih₂ fun r hr ↦ h r (Or.inr hr)]
  | ann _ _ ih₁ _ =>
    simp [evalOuter, ih₁ fun r hr ↦ h r (Or.inl hr),
      evalInner_congr _ fun r hr ↦ h r (Or.inr hr)]
  | box _ => rfl

private lemma evalInner_evalProp (v : P → Bool) (φ : Formula A P) :
    φ.evalProp (fun θ ↦ evalInner v θ = true) ↔ evalInner v φ = true := by
  induction φ with
  | neg _ ih => simp [Formula.evalProp, evalInner, ih]
  | and _ _ ih₁ ih₂ => simp [Formula.evalProp, evalInner, ih₁, ih₂]
  | atom _ | know _ _ | ann _ _ | box _ => rfl

private lemma evalOuter_evalProp (v : P → Bool) (φ : Formula A P) :
    φ.evalProp (fun θ ↦ evalOuter v θ = true) ↔ evalOuter v φ = true := by
  induction φ with
  | neg _ ih => simp [Formula.evalProp, evalOuter, ih]
  | and _ _ ih₁ ih₂ => simp [Formula.evalProp, evalOuter, ih₁, ih₂]
  | atom _ | know _ _ | ann _ _ | box _ => rfl

@[simp]
private lemma evalInner_imp (v : P → Bool) (φ ψ : Formula A P) :
    evalInner v (φ.imp ψ) = (!evalInner v φ || evalInner v ψ) := by
  change (!(evalInner v φ && !evalInner v ψ)) = (!evalInner v φ || evalInner v ψ)
  cases evalInner v φ <;> cases evalInner v ψ <;> rfl

@[simp]
private lemma evalOuter_imp (v : P → Bool) (φ ψ : Formula A P) :
    evalOuter v (φ.imp ψ) = (!evalOuter v φ || evalOuter v ψ) := by
  change (!(evalOuter v φ && !evalOuter v ψ)) = (!evalOuter v φ || evalOuter v ψ)
  cases evalOuter v φ <;> cases evalOuter v ψ <;> rfl

@[simp]
private lemma evalInner_iff (v : P → Bool) (φ ψ : Formula A P) :
    evalInner v (φ.iff ψ) = (evalInner v φ == evalInner v ψ) := by
  change (evalInner v (φ.imp ψ) && evalInner v (ψ.imp φ)) = (evalInner v φ == evalInner v ψ)
  rw [evalInner_imp, evalInner_imp]
  cases evalInner v φ <;> cases evalInner v ψ <;> rfl

@[simp]
private lemma evalOuter_iff (v : P → Bool) (φ ψ : Formula A P) :
    evalOuter v (φ.iff ψ) = (evalOuter v φ == evalOuter v ψ) := by
  change (evalOuter v (φ.imp ψ) && evalOuter v (ψ.imp φ)) = (evalOuter v φ == evalOuter v ψ)
  rw [evalOuter_imp, evalOuter_imp]
  cases evalOuter v φ <;> cases evalOuter v ψ <;> rfl

private lemma provableLiteral_evalInner_evalOuter {φ : Formula A P} (h : ProvableLiteral φ) :
    (∀ v : P → Bool, evalInner v φ = true) ∧ (∀ v : P → Bool, evalOuter v φ = true) := by
  induction h with
  | ax hax =>
    cases hax with
    | propTaut ht =>
      exact ⟨fun v ↦ (evalInner_evalProp v _).mp (ht _),
        fun v ↦ (evalOuter_evalProp v _).mp (ht _)⟩
    | axiomK a χ ψ =>
      exact ⟨fun v ↦ by simp only [evalInner_imp, evalInner]; cases evalInner v χ <;> simp,
        fun v ↦ by simp only [evalOuter_imp, evalOuter]; cases evalOuter v χ <;> simp⟩
    | axiomT a χ =>
      exact ⟨fun v ↦ by simp [evalInner], fun v ↦ by simp [evalOuter]⟩
    | axiom4 a χ =>
      exact ⟨fun v ↦ by simp [evalInner], fun v ↦ by simp [evalOuter]⟩
    | axiom5 a χ =>
      exact ⟨fun v ↦ by simp [evalInner], fun v ↦ by simp [evalOuter]⟩
    | axiomAP χ p =>
      refine ⟨fun v ↦ by
          simp only [evalInner_iff, evalInner_imp, evalInner]
          cases evalInner v χ <;> simp,
        fun v ↦ ?_⟩
      simp only [evalOuter_iff, evalOuter_imp, evalOuter, evalInner]
      cases evalOuter v χ <;> simp
    | axiomAN χ ψ =>
      refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
      · simp only [evalInner_iff, evalInner_imp, evalInner]
        cases evalInner v χ <;> cases evalInner v ψ <;> simp
      · simp only [evalOuter_iff, evalOuter_imp, evalOuter, evalInner]
        cases evalOuter v χ <;> cases evalInner v ψ <;> simp
    | axiomAC χ ψ ψ' =>
      refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
      · simp only [evalInner_iff, evalInner]
        cases evalInner v χ <;> cases evalInner v ψ <;> cases evalInner v ψ' <;> simp
      · simp only [evalOuter_iff, evalOuter, evalInner]
        cases evalOuter v χ <;> cases evalInner v ψ <;> cases evalInner v ψ' <;> simp
    | axiomAK a χ ψ =>
      refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
      · simp only [evalInner_iff, evalInner_imp, evalInner]
        cases evalInner v χ <;> cases evalInner v ψ <;> simp
      · simp only [evalOuter_iff, evalOuter_imp, evalOuter, evalInner]
        cases evalOuter v χ <;> cases evalInner v ψ <;> simp
    | axiomAA χ ψ ψ' =>
      refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
      · simp only [evalInner_iff, evalInner]
        cases evalInner v χ <;> cases evalInner v ψ <;> cases evalInner v ψ' <;> simp
      · simp only [evalOuter_iff, evalOuter, evalInner]
        cases evalOuter v χ <;> cases evalInner v ψ <;> cases evalInner v ψ' <;> simp
    | axiomABox χ ψ₀ =>
      exact ⟨fun v ↦ by simp only [evalInner_imp, evalInner]; cases evalInner v χ <;> simp,
        fun v ↦ by simp [evalOuter]⟩
  | mp _ _ ih₁ ih₂ =>
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
    · have h1 := ih₁.1 v
      simpa [evalInner, h1] using ih₂.1 v
    · have h1 := ih₁.2 v
      simpa [evalOuter, h1] using ih₂.2 v
  | necK _ _ ih => exact ⟨fun v ↦ ih.1 v, fun v ↦ ih.2 v⟩
  | necA ψ _ ih =>
    exact ⟨fun v ↦ by simp [evalInner, ih.1 v], fun v ↦ by simp [evalOuter, ih.1 v]⟩
  | @rBox ψ φ' φ p hpψ hpφ' hpφ _ ih =>
    classical
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
    · let v' : P → Bool := fun r ↦ decide (r = p) || v r
      have h1 := ih.1 v'
      have hv'p : v' p = true := by simp [v']
      have eqψ : evalInner v' ψ = evalInner v ψ :=
        evalInner_congr ψ fun r hr ↦ by simp [v', show r ≠ p from fun h ↦ hpψ (h ▸ hr)]
      have eqφ' : evalInner v' φ' = evalInner v φ' :=
        evalInner_congr φ' fun r hr ↦ by simp [v', show r ≠ p from fun h ↦ hpφ' (h ▸ hr)]
      have eqφ : evalInner v' φ = evalInner v φ :=
        evalInner_congr φ fun r hr ↦ by simp [v', show r ≠ p from fun h ↦ hpφ (h ▸ hr)]
      simpa [evalInner, eqψ, eqφ', eqφ, hv'p] using h1
    · let v' : P → Bool := fun r ↦ decide (r = p) || v r
      have h2 := ih.2 v'
      have hv'p : v' p = true := by simp [v']
      have eqψ : evalOuter v' ψ = evalOuter v ψ :=
        evalOuter_congr ψ fun r hr ↦ by simp [v', show r ≠ p from fun h ↦ hpψ (h ▸ hr)]
      have eqφ' : evalOuter v' φ' = evalOuter v φ' :=
        evalOuter_congr φ' fun r hr ↦ by simp [v', show r ≠ p from fun h ↦ hpφ' (h ▸ hr)]
      have eqφ : evalInner v' φ = evalInner v φ :=
        evalInner_congr φ fun r hr ↦ by simp [v', show r ≠ p from fun h ↦ hpφ (h ▸ hr)]
      simpa [evalOuter, evalInner, eqψ, eqφ', eqφ, hv'p] using h2

/-- Without the `[⊤]□φ → □φ` boundary axiom (`3bapal.tex:957`), the valid formula `□(p₀ → p₀)` is
provable in `\axiombapal^1` (over `[Nontrivial P]`) yet unprovable in the literal table
`ProvableLiteral`. -/
theorem not_provableLiteral_box_topOf [Nontrivial P] :
    ∃ φ : Formula A P,
      Formula.Valid.{u, v, w} φ ∧ Provable1 φ ∧ ¬ ProvableLiteral φ := by
  rcases exists_pair_ne P with ⟨p₀, p, hp⟩
  refine ⟨.box (.topOf p₀), ?_, ?_, ?_⟩
  · intro S M s
    rw [EpistemicKripke.satisfies_box]
    intro φ₀
    rw [EpistemicKripke.satisfies_ann]
    exact fun hφ₀ ↦ (EpistemicKripke.satisfies_topOf ((EpistemicKripke.announce M) φ₀.toFormula))
      ⟨s, hφ₀⟩ p₀
  · have htop : Provable1 (Formula.topOf p₀ : Formula A P) :=
      .ax (.propTaut fun v ↦ Formula.evalProp_topOf v p₀)
    have hann : Provable1 (NecForm.hole.fill (.ann (.atom p) (.topOf p₀)) : Formula A P) :=
      .necA (.atom p) htop
    exact .rBox1 (ψ := .hole) (by simp) (by simp [hp.symm]) hann
  · intro hlit
    have hout := (provableLiteral_evalInner_evalOuter hlit).2 (fun _ ↦ true)
    simp [evalOuter] at hout

end Soundness

/-! ### Deductive Combinators and Equivalence of `\axiombapal^1` and `\axiombapal` -/

section Transformation

variable {A : Type u} {P : Type v}

private lemma Provable.taut {φ : Formula A P} (h : φ.IsPropTautology) : Provable φ :=
  .ax (.propTaut h)

private lemma Provable.imp_refl (φ : Formula A P) : Provable (φ.imp φ) :=
  .taut fun _ ↦ by simp

private lemma Provable.imp_trans {φ ψ χ : Formula A P}
    (h₁ : Provable (φ.imp ψ)) (h₂ : Provable (ψ.imp χ)) : Provable (φ.imp χ) :=
  .mp h₂ (.mp h₁ (.taut fun _ ↦ by simp; tauto))

private lemma Provable.iff_mp_left {φ ψ : Formula A P} (h : Provable (φ.iff ψ)) :
    Provable (φ.imp ψ) :=
  .mp h (.taut fun _ ↦ by simp; tauto)

private lemma Provable.iff_mp_right {φ ψ : Formula A P} (h : Provable (φ.iff ψ)) :
    Provable (ψ.imp φ) :=
  .mp h (.taut fun _ ↦ by simp; tauto)

private lemma Provable.iff_intro {φ ψ : Formula A P}
    (h₁ : Provable (φ.imp ψ)) (h₂ : Provable (ψ.imp φ)) : Provable (φ.iff ψ) :=
  .mp h₂ (.mp h₁ (.taut fun _ ↦ by simp; tauto))

private lemma Provable.iff_refl (φ : Formula A P) : Provable (φ.iff φ) :=
  .taut fun _ ↦ by simp

private lemma Provable.iff_symm {φ ψ : Formula A P} (h : Provable (φ.iff ψ)) :
    Provable (ψ.iff φ) :=
  .iff_intro (.iff_mp_right h) (.iff_mp_left h)

private lemma Provable.iff_trans {φ ψ χ : Formula A P}
    (h₁ : Provable (φ.iff ψ)) (h₂ : Provable (ψ.iff χ)) : Provable (φ.iff χ) :=
  .iff_intro (.imp_trans (.iff_mp_left h₁) (.iff_mp_left h₂))
    (.imp_trans (.iff_mp_right h₂) (.iff_mp_right h₁))

private lemma Provable.know_imp (a : A) {φ ψ : Formula A P} (h : Provable (φ.imp ψ)) :
    Provable ((Formula.know a φ).imp (.know a ψ)) :=
  .mp (.necK a h) (.ax (.axiomK a φ ψ))

/-! ### Reusable Propositional Tautology Combinators -/

lemma Formula.taut_neg_imp_of_iff {X α Y : Formula A P} :
    Formula.IsPropTautology ((X.iff (α.imp Y)).imp (α.neg.imp X)) := fun v ↦ by
  repeat rw [Formula.evalProp_imp]
  repeat rw [Formula.evalProp_iff]
  repeat rw [Formula.evalProp_imp]
  simp only [Formula.evalProp]
  tauto

lemma Formula.taut_neg_imp_and {α X Y Z : Formula A P} :
    Formula.IsPropTautology
      ((Z.iff (X.and Y)).imp ((α.neg.imp X).imp ((α.neg.imp Y).imp (α.neg.imp Z)))) := fun v ↦ by
  repeat rw [Formula.evalProp_imp]
  repeat rw [Formula.evalProp_iff]
  simp only [Formula.evalProp]
  tauto

lemma Formula.taut_neg_imp_aa {α β X Y : Formula A P} :
    Formula.IsPropTautology ((((α.and β).neg).imp Y).imp ((X.iff Y).imp (α.neg.imp X))) :=
  fun v ↦ by
    repeat rw [Formula.evalProp_imp]
    repeat rw [Formula.evalProp_iff]
    simp only [Formula.evalProp]
    tauto

lemma Formula.taut_ann_imp {α N C X₁ Y₁ Z : Formula A P} :
    Formula.IsPropTautology
      ((N.iff (α.imp C.neg)).imp
        ((C.iff (X₁.and Z)).imp
          ((Z.iff (α.imp Y₁.neg)).imp
            ((α.neg.imp Y₁).imp (N.iff (X₁.imp Y₁)))))) := fun v ↦ by
  repeat rw [Formula.evalProp_imp]
  repeat rw [Formula.evalProp_iff]
  repeat rw [Formula.evalProp_imp]
  simp only [Formula.evalProp]
  tauto

lemma Formula.taut_congr_imp_same {α₁ α₂ X₁ X₂ Q : Formula A P} :
    Formula.IsPropTautology
      ((α₁.iff α₂).imp ((X₁.iff (α₁.imp Q)).imp ((X₂.iff (α₂.imp Q)).imp (X₁.iff X₂)))) :=
  fun v ↦ by
    repeat rw [Formula.evalProp_imp]
    repeat rw [Formula.evalProp_iff]
    repeat rw [Formula.evalProp_imp]
    tauto

lemma Formula.taut_congr_an {α₁ α₂ X₁ X₂ Y₁ Y₂ : Formula A P} :
    Formula.IsPropTautology
      ((α₁.iff α₂).imp ((X₁.iff (α₁.imp Y₁.neg)).imp
        ((X₂.iff (α₂.imp Y₂.neg)).imp ((Y₁.iff Y₂).imp (X₁.iff X₂))))) := fun v ↦ by
  repeat rw [Formula.evalProp_imp]
  repeat rw [Formula.evalProp_iff]
  repeat rw [Formula.evalProp_imp]
  simp only [Formula.evalProp]
  tauto

lemma Formula.taut_congr_ac {X₁ X₂ A₁ B₁ A₂ B₂ : Formula A P} :
    Formula.IsPropTautology
      ((X₁.iff (A₁.and B₁)).imp ((X₂.iff (A₂.and B₂)).imp
        ((A₁.iff A₂).imp ((B₁.iff B₂).imp (X₁.iff X₂))))) := fun v ↦ by
  repeat rw [Formula.evalProp_imp]
  repeat rw [Formula.evalProp_iff]
  simp only [Formula.evalProp]
  tauto

lemma Formula.taut_congr_ak {α₁ α₂ X₁ X₂ K₁ K₂ : Formula A P} :
    Formula.IsPropTautology
      ((α₁.iff α₂).imp ((X₁.iff (α₁.imp K₁)).imp
        ((X₂.iff (α₂.imp K₂)).imp ((K₁.iff K₂).imp (X₁.iff X₂))))) := fun v ↦ by
  repeat rw [Formula.evalProp_imp]
  repeat rw [Formula.evalProp_iff]
  repeat rw [Formula.evalProp_imp]
  tauto

lemma Formula.taut_congr_guard {α₁ α₂ B₁ B₂ : Formula A P} :
    Formula.IsPropTautology
      ((α₁.iff α₂).imp ((B₁.iff B₂).imp ((α₁.and B₁).iff (α₂.and B₂)))) := fun v ↦ by
  repeat rw [Formula.evalProp_imp]
  repeat rw [Formula.evalProp_iff]
  simp only [Formula.evalProp]
  tauto

lemma Formula.taut_congr_ap_guard {γ₁ γ₂ X₁ X₂ Q : Formula A P} :
    Formula.IsPropTautology
      ((γ₁.iff γ₂).imp ((X₁.iff (γ₁.imp Q)).imp
        ((X₂.iff (γ₂.imp Q)).imp (((γ₁.and X₁).iff (γ₂.and X₂)))))) := fun v ↦ by
  repeat rw [Formula.evalProp_imp]
  repeat rw [Formula.evalProp_iff]
  repeat rw [Formula.evalProp_imp]
  simp only [Formula.evalProp]
  tauto

lemma Formula.taut_top_imp (p₀ : P) {X Y : Formula A P} :
    Formula.IsPropTautology ((X.iff ((Formula.topOf p₀).imp Y)).imp (X.iff Y)) := fun v ↦ by
  have ht := Formula.evalProp_topOf v p₀
  repeat rw [Formula.evalProp_imp]
  repeat rw [Formula.evalProp_iff]
  repeat rw [Formula.evalProp_imp]
  tauto

lemma Formula.taut_top_an (p₀ : P) {X X₁ Y₁ : Formula A P} :
    Formula.IsPropTautology
      ((X.iff ((Formula.topOf p₀).imp X₁.neg)).imp ((X₁.iff Y₁).imp (X.iff Y₁.neg))) := fun v ↦ by
  have ht := Formula.evalProp_topOf v p₀
  repeat rw [Formula.evalProp_imp]
  repeat rw [Formula.evalProp_iff]
  repeat rw [Formula.evalProp_imp]
  simp only [Formula.evalProp]
  tauto

lemma Formula.taut_top_ac {X A₁ B₁ A₂ B₂ : Formula A P} :
    Formula.IsPropTautology
      ((X.iff (A₁.and B₁)).imp ((A₁.iff A₂).imp ((B₁.iff B₂).imp (X.iff (A₂.and B₂))))) :=
  fun v ↦ by
    repeat rw [Formula.evalProp_imp]
    repeat rw [Formula.evalProp_iff]
    simp only [Formula.evalProp]
    tauto

lemma Formula.taut_top_ak (p₀ : P) {X K₁ K₂ : Formula A P} :
    Formula.IsPropTautology
      ((X.iff ((Formula.topOf p₀).imp K₁)).imp ((K₁.iff K₂).imp (X.iff K₂))) := fun v ↦ by
  have ht := Formula.evalProp_topOf v p₀
  repeat rw [Formula.evalProp_imp]
  repeat rw [Formula.evalProp_iff]
  repeat rw [Formula.evalProp_imp]
  tauto

lemma Formula.taut_top_and_iff (p₀ : P) {X Y : Formula A P} :
    Formula.IsPropTautology ((X.iff Y).imp (((Formula.topOf p₀).and X).iff Y)) := fun v ↦ by
  have ht := Formula.evalProp_topOf v p₀
  repeat rw [Formula.evalProp_imp]
  repeat rw [Formula.evalProp_iff]
  simp only [Formula.evalProp]
  tauto

lemma Formula.taut_top_guard_fwd (p₀ : P) {X Q : Formula A P} :
    Formula.IsPropTautology
      ((X.iff ((Formula.topOf p₀).imp Q)).imp (((Formula.topOf p₀).and X).iff Q)) := fun v ↦ by
  have h1 := Formula.taut_top_imp p₀ (X := X) (Y := Q) v
  have h2 := Formula.taut_top_and_iff p₀ (X := X) (Y := Q) v
  simp only [Formula.evalProp_imp, Formula.evalProp_iff] at h1 h2 ⊢
  tauto

lemma Formula.taut_top_guard_symm (p₀ : P) {X Q : Formula A P} :
    Formula.IsPropTautology
      ((X.iff ((Formula.topOf p₀).imp Q)).imp (Q.iff ((Formula.topOf p₀).and X))) := fun v ↦ by
  have h1 := Formula.taut_top_guard_fwd p₀ (X := X) (Q := Q) v
  simp only [Formula.evalProp_imp, Formula.evalProp_iff] at h1 ⊢
  exact fun h ↦ (h1 h).symm

lemma Formula.taut_top_neg_step (p₀ : P) {X Y : Formula A P} :
    Formula.IsPropTautology ((((Formula.topOf p₀).and X).iff Y).imp (X.iff Y)) := fun v ↦ by
  have ht := Formula.evalProp_topOf v p₀
  simp only [Formula.evalProp_imp, Formula.evalProp_iff, Formula.evalProp]
  tauto

private lemma exists_fresh_atom [Infinite P] (s : Finset P) :
    ∃ q : P, q ∉ s := by
  by_contra hall
  push Not at hall
  exact Set.infinite_univ (s.finite_toSet.subset fun q _ ↦ hall q)

private lemma Provable.neg_imp_ann [Infinite P] (α ψ : Formula A P) :
    Provable (α.neg.imp (.ann α ψ)) := by
  classical
  induction ψ generalizing α with
  | atom p => exact .mp (.ax (.axiomAP α p)) (.taut Formula.taut_neg_imp_of_iff)
  | neg χ _ => exact .mp (.ax (.axiomAN α χ)) (.taut Formula.taut_neg_imp_of_iff)
  | and χ₁ χ₂ ih₁ ih₂ =>
    exact .mp (ih₂ α) (.mp (ih₁ α) (.mp (.ax (.axiomAC α χ₁ χ₂)) (.taut Formula.taut_neg_imp_and)))
  | know a χ _ => exact .mp (.ax (.axiomAK a α χ)) (.taut Formula.taut_neg_imp_of_iff)
  | ann β χ _ ihχ =>
    exact .mp (.ax (.axiomAA α β χ)) (.mp (ihχ (α.and (.ann α β))) (.taut Formula.taut_neg_imp_aa))
  | box χ ih =>
    rcases exists_fresh_atom (α.vars ∪ χ.vars) with ⟨q, hq⟩
    simp only [Finset.mem_union, not_or, Formula.mem_vars_iff_mem_varSet] at hq
    have h1 : Provable (α.neg.imp (.ann α (.ann (.atom q) χ))) :=
      .mp (.ax (.axiomAA α (.atom q) χ)) (.mp (ih (α.and (.ann α (.atom q))))
        (.taut Formula.taut_neg_imp_aa))
    exact .rBox (by simp [hq.1]) hq.1 hq.2 h1

private lemma Provable.ann_imp_iff [Infinite P] (α φ ψ : Formula A P) :
    Provable ((Formula.ann α (φ.imp ψ)).iff ((Formula.ann α φ).imp (.ann α ψ))) :=
  .mp (.neg_imp_ann α ψ) (.mp (.ax (.axiomAN α ψ))
    (.mp (.ax (.axiomAC α φ ψ.neg)) (.mp (.ax (.axiomAN α (φ.and ψ.neg)))
      (.taut Formula.taut_ann_imp))))

private lemma Provable.ann_mono [Infinite P] (α : Formula A P) {φ ψ : Formula A P}
    (h : Provable (φ.imp ψ)) : Provable ((Formula.ann α φ).imp (.ann α ψ)) :=
  .mp (.necA α h) (.iff_mp_left (.ann_imp_iff α φ ψ))

private lemma Provable.ann_congr_right [Infinite P] (α : Formula A P) {φ ψ : Formula A P}
    (h : Provable (φ.iff ψ)) : Provable ((Formula.ann α φ).iff (.ann α ψ)) :=
  .iff_intro (.ann_mono α (.iff_mp_left h)) (.ann_mono α (.iff_mp_right h))

/-- S5 Galois adjunction `⊢ δ → K_a β ↔ ⊢ K̂_a δ → β` (`3bapal.tex:964`). -/
private lemma Provable.imp_know_iff_hatK_imp (a : A) (δ β : Formula A P) :
    Provable (δ.imp (.know a β)) ↔ Provable ((Formula.hatK a δ).imp β) := by
  constructor
  · intro h
    have hc : Provable ((Formula.know a β).neg.imp δ.neg) :=
      .mp h (.taut fun _ ↦ by
        simp only [Formula.evalProp_imp, Formula.evalProp]
        tauto)
    have hk : Provable ((Formula.know a (Formula.know a β).neg).imp (.know a δ.neg)) :=
      .know_imp a hc
    have h5 : Provable ((Formula.know a β).neg.imp (.know a δ.neg)) :=
      .imp_trans (.ax (.axiom5 a β)) hk
    have hhat : Provable ((Formula.hatK a δ).imp (.know a β)) :=
      .mp h5 (.taut fun v ↦ by
        rw [Formula.evalProp_imp, Formula.evalProp_imp, Formula.evalProp_imp]
        change (¬ v (.know a β) → v (.know a δ.neg)) → ¬ v (.know a δ.neg) → v (.know a β)
        tauto)
    exact .imp_trans hhat (.ax (.axiomT a β))
  · intro h
    have ht : Provable ((Formula.know a δ.neg).imp δ.neg) := .ax (.axiomT a δ.neg)
    have h1 : Provable (δ.imp (.hatK a δ)) :=
      .mp ht (.taut fun v ↦ by
        rw [Formula.evalProp_imp, Formula.evalProp_imp, Formula.evalProp_imp]
        change (v (.know a δ.neg) → ¬ δ.evalProp v) → δ.evalProp v → ¬ v (.know a δ.neg)
        tauto)
    have h5 : Provable ((Formula.hatK a δ).imp (.know a (.hatK a δ))) :=
      .ax (.axiom5 a δ.neg)
    have hB : Provable (δ.imp (.know a (.hatK a δ))) := .imp_trans h1 h5
    exact .imp_trans hB (.know_imp a h)

/-- Replacement of provably equivalent announcements `[α₁]φ ↔ [α₂]φ` in `Provable` over
infinite `P`. -/
private lemma Provable.ann_congr_left [Infinite P] {α₁ α₂ : Formula A P}
    (hα : Provable (α₁.iff α₂)) (φ : Formula A P) :
    Provable ((Formula.ann α₁ φ).iff (.ann α₂ φ)) := by
  classical
  induction φ generalizing α₁ α₂ with
  | atom p =>
    exact .mp (.ax (.axiomAP α₂ p)) (.mp (.ax (.axiomAP α₁ p))
      (.mp hα (.taut Formula.taut_congr_imp_same)))
  | neg φ ih =>
    exact .mp (ih hα) (.mp (.ax (.axiomAN α₂ φ))
      (.mp (.ax (.axiomAN α₁ φ)) (.mp hα (.taut Formula.taut_congr_an))))
  | and φ₁ φ₂ ih₁ ih₂ =>
    exact .mp (ih₂ hα) (.mp (ih₁ hα) (.mp (.ax (.axiomAC α₂ φ₁ φ₂))
      (.mp (.ax (.axiomAC α₁ φ₁ φ₂)) (.taut Formula.taut_congr_ac))))
  | know a φ ih =>
    have hk : Provable ((Formula.know a (.ann α₁ φ)).iff (.know a (.ann α₂ φ))) :=
      .iff_intro (.know_imp a (.iff_mp_left (ih hα))) (.know_imp a (.iff_mp_right (ih hα)))
    exact .mp hk (.mp (.ax (.axiomAK a α₂ φ))
      (.mp (.ax (.axiomAK a α₁ φ)) (.mp hα (.taut Formula.taut_congr_ak))))
  | ann β φ ihβ ihφ =>
    have hcomb : Provable ((α₁.and (.ann α₁ β)).iff (α₂.and (.ann α₂ β))) :=
      .mp (ihβ hα) (.mp hα (.taut Formula.taut_congr_guard))
    exact .iff_trans (.ax (.axiomAA α₁ β φ))
      (.iff_trans (ihφ hcomb) (.iff_symm (.ax (.axiomAA α₂ β φ))))
  | box φ ih =>
    have step : ∀ {γ₁ γ₂ : Formula A P}, Provable (γ₁.iff γ₂) →
        Provable ((Formula.ann γ₁ (.box φ)).imp (.ann γ₂ (.box φ))) := by
      intro γ₁ γ₂ hγ
      rcases exists_fresh_atom (γ₁.vars ∪ γ₂.vars ∪ φ.vars) with ⟨q, hq⟩
      simp only [Finset.mem_union, not_or, Formula.mem_vars_iff_mem_varSet] at hq
      rcases hq with ⟨⟨hq₁, hq₂⟩, hqφ⟩
      have s1 : Provable ((Formula.ann γ₁ (.box φ)).imp (.ann γ₁ (.ann (.atom q) φ))) :=
        .ann_mono γ₁ (.ax (.axiomABox φ (.atom q)))
      have s2 := Provable.ax (.axiomAA γ₁ (.atom q) φ)
      have hguard : Provable ((γ₁.and (.ann γ₁ (.atom q))).iff (γ₂.and (.ann γ₂ (.atom q)))) :=
        .mp (.ax (.axiomAP γ₂ q)) (.mp (.ax (.axiomAP γ₁ q))
          (.mp hγ (.taut Formula.taut_congr_ap_guard)))
      have chain : Provable ((Formula.ann γ₁ (.box φ)).imp (.ann γ₂ (.ann (.atom q) φ))) :=
        .imp_trans s1 (.imp_trans (.iff_mp_left s2)
          (.imp_trans (.iff_mp_left (ih hguard))
            (.iff_mp_left (.iff_symm (.ax (.axiomAA γ₂ (.atom q) φ))))))
      exact .rBox (by simp [hq₁, hqφ]) hq₂ hqφ chain
    exact .iff_intro (step hα) (step (.iff_symm hα))

/-- Equivalence `[⊤]χ ↔ χ` in `Provable` over infinite `P`. -/
private lemma Provable.ann_topOf_iff [Infinite P] (p₀ : P) (χ : Formula A P) :
    Provable ((Formula.ann (.topOf p₀) χ).iff χ) := by
  classical
  induction χ with
  | atom p => exact .mp (.ax (.axiomAP (.topOf p₀) p)) (.taut (Formula.taut_top_imp p₀))
  | neg χ ih =>
    exact .mp ih (.mp (.ax (.axiomAN (.topOf p₀) χ)) (.taut (Formula.taut_top_an p₀)))
  | and χ₁ χ₂ ih₁ ih₂ =>
    exact .mp ih₂ (.mp ih₁ (.mp (.ax (.axiomAC (.topOf p₀) χ₁ χ₂)) (.taut Formula.taut_top_ac)))
  | know a χ ih =>
    have hk : Provable ((Formula.know a (.ann (.topOf p₀) χ)).iff (.know a χ)) :=
      .iff_intro (.know_imp a (.iff_mp_left ih)) (.know_imp a (.iff_mp_right ih))
    exact .mp hk (.mp (.ax (.axiomAK a (.topOf p₀) χ)) (.taut (Formula.taut_top_ak p₀)))
  | ann β χ ihβ _ =>
    have hcomb : Provable (((Formula.topOf p₀).and (.ann (.topOf p₀) β)).iff β) :=
      .mp ihβ (.taut (Formula.taut_top_and_iff p₀))
    exact .iff_trans (.ax (.axiomAA (.topOf p₀) β χ)) (.ann_congr_left hcomb χ)
  | box φ _ =>
    refine .iff_intro (.topAnnBox p₀ φ) ?_
    rcases exists_fresh_atom (insert p₀ φ.vars) with ⟨q, hq⟩
    simp only [Finset.mem_insert, Formula.mem_vars_iff_mem_varSet, not_or] at hq
    rcases hq with ⟨hqp₀, hqφ⟩
    have habox : Provable ((Formula.box φ).imp (.ann (.atom q) φ)) :=
      .ax (.axiomABox φ (.atom q))
    have hap : Provable (A := A) (((Formula.topOf p₀).ann (.atom q)).iff
        ((Formula.topOf p₀).imp (.atom q))) := .ax (.axiomAP (.topOf p₀) q)
    have hguard : Provable (A := A) ((Formula.atom q).iff
        ((Formula.topOf p₀).and (.ann (.topOf p₀) (.atom q)))) :=
      .mp hap (.taut (Formula.taut_top_guard_symm p₀))
    have hrep : Provable ((Formula.ann (.atom q) φ).imp
        (.ann (.topOf p₀) (.ann (.atom q) φ))) :=
      .imp_trans (.iff_mp_left (.ann_congr_left hguard φ))
        (.iff_mp_right (.ax (.axiomAA (.topOf p₀) (.atom q) φ)))
    exact .rBox hqφ (by simp [hqp₀]) hqφ (.imp_trans habox hrep)

@[simp]
private def reduceAnnNec : NecForm A P → Formula A P → Formula A P → Formula A P × Formula A P
  | .hole, δ, α => (δ, α)
  | .imp β ψ, δ, α => reduceAnnNec ψ (δ.and (.ann α β)) α
  | .know a ψ, δ, α => reduceAnnNec ψ (.hatK a (δ.and α)) α
  | .ann β ψ, δ, α => reduceAnnNec ψ δ (α.and (.ann α β))

@[simp]
private def reduceNec (p₀ : P) : NecForm A P → Formula A P → Formula A P × Formula A P
  | .hole, δ => (δ, .topOf p₀)
  | .imp β ψ, δ => reduceNec p₀ ψ (δ.and β)
  | .know a ψ, δ => reduceNec p₀ ψ (.hatK a δ)
  | .ann β ψ, δ => reduceAnnNec ψ δ β

private lemma reduceAnnNec_varSet_subset (ψ : NecForm A P) (δ α : Formula A P) :
    (reduceAnnNec ψ δ α).1.varSet ∪ (reduceAnnNec ψ δ α).2.varSet ⊆
      δ.varSet ∪ α.varSet ∪ ψ.varSet := by
  induction ψ generalizing δ α with
  | hole => simp
  | imp β ψ ih =>
    simp only [reduceAnnNec]
    refine (ih (δ.and (.ann α β)) α).trans ?_
    intro r hr
    change r ∈ (δ.varSet ∪ (α.varSet ∪ β.varSet)) ∪ α.varSet ∪ ψ.varSet at hr
    change r ∈ δ.varSet ∪ α.varSet ∪ (β.varSet ∪ ψ.varSet)
    simp only [Set.mem_union] at hr ⊢
    tauto
  | know a ψ ih =>
    simp only [reduceAnnNec]
    refine (ih (.hatK a (δ.and α)) α).trans ?_
    intro r hr
    rw [Formula.varSet_hatK] at hr
    change r ∈ (δ.varSet ∪ α.varSet) ∪ α.varSet ∪ ψ.varSet at hr
    change r ∈ δ.varSet ∪ α.varSet ∪ ψ.varSet
    simp only [Set.mem_union] at hr ⊢
    tauto
  | ann β ψ ih =>
    simp only [reduceAnnNec]
    refine (ih δ (α.and (.ann α β))).trans ?_
    intro r hr
    change r ∈ δ.varSet ∪ (α.varSet ∪ (α.varSet ∪ β.varSet)) ∪ ψ.varSet at hr
    change r ∈ δ.varSet ∪ α.varSet ∪ (β.varSet ∪ ψ.varSet)
    simp only [Set.mem_union] at hr ⊢
    tauto

private lemma reduceNec_varSet_subset (p₀ : P) (ψ : NecForm A P) (δ : Formula A P) :
    (reduceNec p₀ ψ δ).1.varSet ∪ (reduceNec p₀ ψ δ).2.varSet ⊆
      {p₀} ∪ δ.varSet ∪ ψ.varSet := by
  induction ψ generalizing δ with
  | hole =>
    intro r hr
    change r ∈ δ.varSet ∪ (Formula.topOf p₀ : Formula A P).varSet at hr
    change r ∈ ({p₀} ∪ δ.varSet) ∪ (∅ : Set P)
    simp only [Formula.varSet_topOf, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_empty_iff_false] at hr ⊢
    tauto
  | imp β ψ ih =>
    simp only [reduceNec]
    refine (ih (δ.and β)).trans ?_
    intro r hr
    change r ∈ ({p₀} ∪ (δ.varSet ∪ β.varSet)) ∪ ψ.varSet at hr
    change r ∈ ({p₀} ∪ δ.varSet) ∪ (β.varSet ∪ ψ.varSet)
    simp only [Set.mem_union, Set.mem_singleton_iff] at hr ⊢
    tauto
  | know a ψ ih =>
    simp only [reduceNec]
    refine (ih (.hatK a δ)).trans ?_
    intro r hr
    rw [Formula.varSet_hatK] at hr
    exact hr
  | ann β ψ =>
    simp only [reduceNec]
    refine (reduceAnnNec_varSet_subset ψ δ β).trans ?_
    intro r hr
    change r ∈ ({p₀} ∪ δ.varSet) ∪ (β.varSet ∪ ψ.varSet)
    simp only [Set.mem_union, Set.mem_singleton_iff] at hr ⊢
    tauto

private lemma provable_reduceAnnNec_iff [Infinite P] (ψ : NecForm A P) (δ α χ : Formula A P) :
    Provable (δ.imp (.ann α (ψ.fill χ))) ↔
      Provable ((reduceAnnNec ψ δ α).1.imp (.ann (reduceAnnNec ψ δ α).2 χ)) := by
  induction ψ generalizing δ α with
  | hole => rfl
  | imp β ψ ih =>
    change Provable (δ.imp (.ann α (β.imp (ψ.fill χ)))) ↔
      Provable ((reduceAnnNec ψ (δ.and (.ann α β)) α).1.imp
        (.ann (reduceAnnNec ψ (δ.and (.ann α β)) α).2 χ))
    rw [← ih (δ.and (.ann α β)) α]
    have h1 := Provable.ann_imp_iff α β (ψ.fill χ)
    have t1 : ∀ {D E F G : Formula A P},
        Formula.IsPropTautology ((D.imp E).imp ((E.iff (F.imp G)).imp ((D.and F).imp G))) :=
      fun v ↦ by
        repeat rw [Formula.evalProp_imp]
        repeat rw [Formula.evalProp_iff]
        repeat rw [Formula.evalProp_imp]
        simp only [Formula.evalProp]; tauto
    have t2 : ∀ {D E F G : Formula A P},
        Formula.IsPropTautology (((D.and F).imp G).imp ((E.iff (F.imp G)).imp (D.imp E))) :=
      fun v ↦ by
        repeat rw [Formula.evalProp_imp]
        repeat rw [Formula.evalProp_iff]
        repeat rw [Formula.evalProp_imp]
        simp only [Formula.evalProp]; tauto
    exact ⟨fun h ↦ .mp h1 (.mp h (.taut t1)), fun h ↦ .mp h1 (.mp h (.taut t2))⟩
  | know a ψ ih =>
    change Provable (δ.imp (.ann α (.know a (ψ.fill χ)))) ↔
      Provable ((reduceAnnNec ψ (.hatK a (δ.and α)) α).1.imp
        (.ann (reduceAnnNec ψ (.hatK a (δ.and α)) α).2 χ))
    rw [← ih (.hatK a (δ.and α)) α, ← Provable.imp_know_iff_hatK_imp]
    have h1 := Provable.ax (.axiomAK a α (ψ.fill χ))
    have t1 : ∀ {D E A₀ K₀ : Formula A P},
        Formula.IsPropTautology ((D.imp E).imp ((E.iff (A₀.imp K₀)).imp ((D.and A₀).imp K₀))) :=
      fun v ↦ by
        repeat rw [Formula.evalProp_imp]
        repeat rw [Formula.evalProp_iff]
        repeat rw [Formula.evalProp_imp]
        simp only [Formula.evalProp]; tauto
    have t2 : ∀ {D E A₀ K₀ : Formula A P},
        Formula.IsPropTautology (((D.and A₀).imp K₀).imp ((E.iff (A₀.imp K₀)).imp (D.imp E))) :=
      fun v ↦ by
        repeat rw [Formula.evalProp_imp]
        repeat rw [Formula.evalProp_iff]
        repeat rw [Formula.evalProp_imp]
        simp only [Formula.evalProp]; tauto
    exact ⟨fun h ↦ .mp h1 (.mp h (.taut t1)), fun h ↦ .mp h1 (.mp h (.taut t2))⟩
  | ann β ψ ih =>
    change Provable (δ.imp (.ann α (.ann β (ψ.fill χ)))) ↔
      Provable ((reduceAnnNec ψ δ (α.and (.ann α β))).1.imp
        (.ann (reduceAnnNec ψ δ (α.and (.ann α β))).2 χ))
    rw [← ih δ (α.and (.ann α β))]
    have h1 := Provable.ax (.axiomAA α β (ψ.fill χ))
    have t1 : ∀ {D E F : Formula A P},
        Formula.IsPropTautology ((D.imp E).imp ((E.iff F).imp (D.imp F))) := fun v ↦ by
      repeat rw [Formula.evalProp_imp]
      repeat rw [Formula.evalProp_iff]
      tauto
    have t2 : ∀ {D E F : Formula A P},
        Formula.IsPropTautology ((D.imp F).imp ((E.iff F).imp (D.imp E))) := fun v ↦ by
      repeat rw [Formula.evalProp_imp]
      repeat rw [Formula.evalProp_iff]
      tauto
    exact ⟨fun h ↦ .mp h1 (.mp h (.taut t1)), fun h ↦ .mp h1 (.mp h (.taut t2))⟩

private lemma provable_reduceNec_iff [Infinite P] (p₀ : P) (ψ : NecForm A P) (δ χ : Formula A P) :
    Provable (δ.imp (ψ.fill χ)) ↔
      Provable ((reduceNec p₀ ψ δ).1.imp (.ann (reduceNec p₀ ψ δ).2 χ)) := by
  induction ψ generalizing δ with
  | hole =>
    change Provable (δ.imp χ) ↔ Provable (δ.imp (.ann (.topOf p₀) χ))
    have htop := Provable.ann_topOf_iff p₀ χ
    have t1 : ∀ {D E F : Formula A P},
        Formula.IsPropTautology ((D.imp F).imp ((E.iff F).imp (D.imp E))) := fun v ↦ by
      repeat rw [Formula.evalProp_imp]
      repeat rw [Formula.evalProp_iff]
      tauto
    have t2 : ∀ {D E F : Formula A P},
        Formula.IsPropTautology ((D.imp E).imp ((E.iff F).imp (D.imp F))) := fun v ↦ by
      repeat rw [Formula.evalProp_imp]
      repeat rw [Formula.evalProp_iff]
      tauto
    exact ⟨fun h ↦ .mp htop (.mp h (.taut t1)), fun h ↦ .mp htop (.mp h (.taut t2))⟩
  | imp β ψ ih =>
    change Provable (δ.imp (β.imp (ψ.fill χ))) ↔
      Provable ((reduceNec p₀ ψ (δ.and β)).1.imp (.ann (reduceNec p₀ ψ (δ.and β)).2 χ))
    rw [← ih (δ.and β)]
    have t1 : ∀ {D B G : Formula A P},
        Formula.IsPropTautology ((D.imp (B.imp G)).imp ((D.and B).imp G)) := fun v ↦ by
      repeat rw [Formula.evalProp_imp]
      simp only [Formula.evalProp]; tauto
    have t2 : ∀ {D B G : Formula A P},
        Formula.IsPropTautology (((D.and B).imp G).imp (D.imp (B.imp G))) := fun v ↦ by
      repeat rw [Formula.evalProp_imp]
      simp only [Formula.evalProp]; tauto
    exact ⟨fun h ↦ .mp h (.taut t1), fun h ↦ .mp h (.taut t2)⟩
  | know a ψ ih =>
    change Provable (δ.imp (.know a (ψ.fill χ))) ↔
      Provable ((reduceNec p₀ ψ (.hatK a δ)).1.imp (.ann (reduceNec p₀ ψ (.hatK a δ)).2 χ))
    rw [← ih (.hatK a δ), ← Provable.imp_know_iff_hatK_imp]
  | ann β ψ => exact provable_reduceAnnNec_iff ψ δ β χ

/-- Lemma `lemma.trans` (`3bapal.tex:949-951`): every derivation in `\axiombapal^1` transforms into
a derivation in `\axiombapal` over an infinite atom supply `P`. -/
theorem Provable1.to_provable [Infinite P] {χ : Formula A P} (h : Provable1 χ) : Provable χ := by
  induction h with
  | ax hax => exact .ax hax
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | necK a _ ih => exact .necK a ih
  | necA ψ _ ih => exact .necA ψ ih
  | @rBox1 ψ φ p hpψ hpφ _ ih =>
    rcases φ.varSet_nonempty with ⟨p₀, hp₀⟩
    have hpp₀ : p ≠ p₀ := fun heq ↦ hpφ (heq ▸ hp₀)
    have h1 : Provable ((Formula.topOf p₀).imp (ψ.fill (.ann (.atom p) φ))) :=
      .mp ih (.taut fun v ↦ by
        have ht := Formula.evalProp_topOf v p₀
        simp only [Formula.evalProp_imp] at ht ⊢; tauto)
    have h2 := (provable_reduceNec_iff p₀ ψ (.topOf p₀) (.ann (.atom p) φ)).mp h1
    have hsub := reduceNec_varSet_subset p₀ ψ (.topOf p₀)
    have hp1 : p ∉ (reduceNec p₀ ψ (.topOf p₀)).1.varSet := fun hm ↦ by
      have hu := hsub (Or.inl hm)
      simp only [Formula.varSet_topOf, Set.mem_union, Set.mem_singleton_iff] at hu
      rcases hu with (rfl | rfl) | hψ
      · exact hpp₀ rfl
      · exact hpp₀ rfl
      · exact hpψ hψ
    have hp2 : p ∉ (reduceNec p₀ ψ (.topOf p₀)).2.varSet := fun hm ↦ by
      have hu := hsub (Or.inr hm)
      simp only [Formula.varSet_topOf, Set.mem_union, Set.mem_singleton_iff] at hu
      rcases hu with (rfl | rfl) | hψ
      · exact hpp₀ rfl
      · exact hpp₀ rfl
      · exact hpψ hψ
    have h3 : Provable ((reduceNec p₀ ψ (.topOf p₀)).1.imp
        (.ann (reduceNec p₀ ψ (.topOf p₀)).2 (.box φ))) :=
      .rBox hp1 hp2 hpφ h2
    have h4 := (provable_reduceNec_iff p₀ ψ (.topOf p₀) (.box φ)).mpr h3
    exact .mp (.ax (.propTaut fun v ↦ Formula.evalProp_topOf v p₀)) h4

private lemma Provable1.taut {φ : Formula A P} (h : φ.IsPropTautology) : Provable1 φ :=
  .ax (.propTaut h)

private lemma Provable1.imp_trans {φ ψ χ : Formula A P}
    (h₁ : Provable1 (φ.imp ψ)) (h₂ : Provable1 (ψ.imp χ)) : Provable1 (φ.imp χ) :=
  .mp h₂ (.mp h₁ (.taut fun _ ↦ by simp; tauto))

private lemma Provable1.iff_mp_left {φ ψ : Formula A P} (h : Provable1 (φ.iff ψ)) :
    Provable1 (φ.imp ψ) :=
  .mp h (.taut fun _ ↦ by simp; tauto)

private lemma Provable1.iff_mp_right {φ ψ : Formula A P} (h : Provable1 (φ.iff ψ)) :
    Provable1 (ψ.imp φ) :=
  .mp h (.taut fun _ ↦ by simp; tauto)

private lemma Provable1.iff_intro {φ ψ : Formula A P}
    (h₁ : Provable1 (φ.imp ψ)) (h₂ : Provable1 (ψ.imp φ)) : Provable1 (φ.iff ψ) :=
  .mp h₂ (.mp h₁ (.taut fun _ ↦ by simp; tauto))

private lemma Provable1.iff_symm {φ ψ : Formula A P} (h : Provable1 (φ.iff ψ)) :
    Provable1 (ψ.iff φ) :=
  .iff_intro (.iff_mp_right h) (.iff_mp_left h)

private lemma Provable1.iff_trans {φ ψ χ : Formula A P}
    (h₁ : Provable1 (φ.iff ψ)) (h₂ : Provable1 (ψ.iff χ)) : Provable1 (φ.iff χ) :=
  .iff_intro (.imp_trans (.iff_mp_left h₁) (.iff_mp_left h₂))
    (.imp_trans (.iff_mp_right h₂) (.iff_mp_right h₁))

private lemma Provable1.know_imp (a : A) {φ ψ : Formula A P} (h : Provable1 (φ.imp ψ)) :
    Provable1 ((Formula.know a φ).imp (.know a ψ)) :=
  .mp (.necK a h) (.ax (.axiomK a φ ψ))

private lemma Provable1.neg_imp_ann [Infinite P] (α ψ : Formula A P) :
    Provable1 (α.neg.imp (.ann α ψ)) := by
  classical
  induction ψ generalizing α with
  | atom p => exact .mp (.ax (.axiomAP α p)) (.taut Formula.taut_neg_imp_of_iff)
  | neg χ _ => exact .mp (.ax (.axiomAN α χ)) (.taut Formula.taut_neg_imp_of_iff)
  | and χ₁ χ₂ ih₁ ih₂ =>
    exact .mp (ih₂ α) (.mp (ih₁ α) (.mp (.ax (.axiomAC α χ₁ χ₂)) (.taut Formula.taut_neg_imp_and)))
  | know a χ _ => exact .mp (.ax (.axiomAK a α χ)) (.taut Formula.taut_neg_imp_of_iff)
  | ann β χ _ ihχ =>
    exact .mp (.ax (.axiomAA α β χ)) (.mp (ihχ (α.and (.ann α β))) (.taut Formula.taut_neg_imp_aa))
  | box χ ih =>
    rcases exists_fresh_atom (α.vars ∪ χ.vars) with ⟨q, hq⟩
    simp only [Finset.mem_union, not_or, Formula.mem_vars_iff_mem_varSet] at hq
    have h1 : Provable1 (α.neg.imp (.ann α (.ann (.atom q) χ))) :=
      .mp (.ax (.axiomAA α (.atom q) χ)) (.mp (ih (α.and (.ann α (.atom q))))
        (.taut Formula.taut_neg_imp_aa))
    exact .rBox1 (ψ := NecForm.imp α.neg (.ann α .hole)) (by simp [hq.1]) hq.2 h1

private lemma Provable1.ann_imp_iff [Infinite P] (α φ ψ : Formula A P) :
    Provable1 ((Formula.ann α (φ.imp ψ)).iff ((Formula.ann α φ).imp (.ann α ψ))) :=
  .mp (.neg_imp_ann α ψ) (.mp (.ax (.axiomAN α ψ))
    (.mp (.ax (.axiomAC α φ ψ.neg)) (.mp (.ax (.axiomAN α (φ.and ψ.neg)))
      (.taut Formula.taut_ann_imp))))

private lemma Provable1.ann_mono [Infinite P] (α : Formula A P) {φ ψ : Formula A P}
    (h : Provable1 (φ.imp ψ)) : Provable1 ((Formula.ann α φ).imp (.ann α ψ)) :=
  .mp (.necA α h) (.iff_mp_left (.ann_imp_iff α φ ψ))

private lemma Provable1.ann_congr_left [Infinite P] {α₁ α₂ : Formula A P}
    (hα : Provable1 (α₁.iff α₂)) (φ : Formula A P) :
    Provable1 ((Formula.ann α₁ φ).iff (.ann α₂ φ)) := by
  classical
  induction φ generalizing α₁ α₂ with
  | atom p =>
    exact .mp (.ax (.axiomAP α₂ p)) (.mp (.ax (.axiomAP α₁ p))
      (.mp hα (.taut Formula.taut_congr_imp_same)))
  | neg φ ih =>
    exact .mp (ih hα) (.mp (.ax (.axiomAN α₂ φ))
      (.mp (.ax (.axiomAN α₁ φ)) (.mp hα (.taut Formula.taut_congr_an))))
  | and φ₁ φ₂ ih₁ ih₂ =>
    exact .mp (ih₂ hα) (.mp (ih₁ hα) (.mp (.ax (.axiomAC α₂ φ₁ φ₂))
      (.mp (.ax (.axiomAC α₁ φ₁ φ₂)) (.taut Formula.taut_congr_ac))))
  | know a φ ih =>
    have hk : Provable1 ((Formula.know a (.ann α₁ φ)).iff (.know a (.ann α₂ φ))) :=
      .iff_intro (.know_imp a (.iff_mp_left (ih hα))) (.know_imp a (.iff_mp_right (ih hα)))
    exact .mp hk (.mp (.ax (.axiomAK a α₂ φ))
      (.mp (.ax (.axiomAK a α₁ φ)) (.mp hα (.taut Formula.taut_congr_ak))))
  | ann β φ ihβ ihφ =>
    have hcomb : Provable1 ((α₁.and (.ann α₁ β)).iff (α₂.and (.ann α₂ β))) :=
      .mp (ihβ hα) (.mp hα (.taut Formula.taut_congr_guard))
    exact .iff_trans (.ax (.axiomAA α₁ β φ))
      (.iff_trans (ihφ hcomb) (.iff_symm (.ax (.axiomAA α₂ β φ))))
  | box φ ih =>
    have step : ∀ {γ₁ γ₂ : Formula A P}, Provable1 (γ₁.iff γ₂) →
        Provable1 ((Formula.ann γ₁ (.box φ)).imp (.ann γ₂ (.box φ))) := by
      intro γ₁ γ₂ hγ
      rcases exists_fresh_atom (γ₁.vars ∪ γ₂.vars ∪ φ.vars) with ⟨q, hq⟩
      simp only [Finset.mem_union, not_or, Formula.mem_vars_iff_mem_varSet] at hq
      rcases hq with ⟨⟨hq₁, hq₂⟩, hqφ⟩
      have s1 : Provable1 ((Formula.ann γ₁ (.box φ)).imp (.ann γ₁ (.ann (.atom q) φ))) :=
        .ann_mono γ₁ (.ax (.axiomABox φ (.atom q)))
      have s2 := Provable1.ax (.axiomAA γ₁ (.atom q) φ)
      have hguard : Provable1 ((γ₁.and (.ann γ₁ (.atom q))).iff (γ₂.and (.ann γ₂ (.atom q)))) :=
        .mp (.ax (.axiomAP γ₂ q)) (.mp (.ax (.axiomAP γ₁ q))
          (.mp hγ (.taut Formula.taut_congr_ap_guard)))
      have chain : Provable1 ((Formula.ann γ₁ (.box φ)).imp (.ann γ₂ (.ann (.atom q) φ))) :=
        .imp_trans s1 (.imp_trans (.iff_mp_left s2)
          (.imp_trans (.iff_mp_left (ih hguard))
            (.iff_mp_left (.iff_symm (.ax (.axiomAA γ₂ (.atom q) φ))))))
      exact .rBox1 (ψ := NecForm.imp (.ann γ₁ (.box φ)) (.ann γ₂ .hole))
        (by simp [hq₁, hq₂, hqφ]) hqφ chain
    exact .iff_intro (step hα) (step (.iff_symm hα))

/-- Every derivation in `\axiombapal` embeds into `\axiombapal^1`. -/
theorem Provable.to_provable1 [Infinite P] {χ : Formula A P} (h : Provable χ) : Provable1 χ := by
  classical
  induction h with
  | ax hax => exact .ax hax
  | topAnnBox p₀ φ =>
    rcases exists_fresh_atom (insert p₀ φ.vars) with ⟨q, hq⟩
    simp only [Finset.mem_insert, Formula.mem_vars_iff_mem_varSet, not_or] at hq
    rcases hq with ⟨hqp₀, hqφ⟩
    have s1 : Provable1 ((Formula.ann (.topOf p₀) (.box φ)).imp
        (.ann (.topOf p₀) (.ann (.atom q) φ))) :=
      .ann_mono (.topOf p₀) (.ax (.axiomABox φ (.atom q)))
    have s2 := Provable1.ax (.axiomAA (.topOf p₀) (.atom q) φ)
    have hguard : Provable1 (A := A) (((Formula.topOf p₀).and (.ann (.topOf p₀) (.atom q))).iff
        (.atom q)) :=
      .mp (.ax (.axiomAP (.topOf p₀) q)) (.taut (Formula.taut_top_guard_fwd p₀))
    have chain : Provable1 ((Formula.ann (.topOf p₀) (.box φ)).imp (.ann (.atom q) φ)) :=
      .imp_trans s1 (.imp_trans (.iff_mp_left s2) (.iff_mp_left (.ann_congr_left hguard φ)))
    exact .rBox1 (ψ := NecForm.imp (.ann (.topOf p₀) (.box φ)) .hole)
      (by simp [hqp₀, hqφ]) hqφ chain
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | necK a _ ih => exact .necK a ih
  | necA ψ _ ih => exact .necA ψ ih
  | rBox hpψ hpφ' hpφ _ ih =>
    exact .rBox1 (ψ := NecForm.imp _ (.ann _ .hole)) (by simp [hpψ, hpφ']) hpφ ih

/-- Equivalence of derivability in `\axiombapal^1` and `\axiombapal` (`3bapal.tex:970`). -/
theorem provable1_iff_provable [Infinite P] (χ : Formula A P) :
    Provable1 χ ↔ Provable χ :=
  ⟨Provable1.to_provable, Provable.to_provable1⟩

/-- Every derivation in `\axiombapal^\omega` transforms into a derivation in `\axiombapal^1` by
instantiating each `R□^\omega` premise at a fresh atom (`3bapal.tex:969`). -/
theorem ProvableOmega.to_provable1 [Infinite P] {χ : Formula A P} (h : ProvableOmega χ) :
    Provable1 χ := by
  classical
  induction h with
  | ax hax => exact .ax hax
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | necK a _ ih => exact .necK a ih
  | necA ψ _ ih => exact .necA ψ ih
  | @rBoxOmega ψ φ _ ih =>
    rcases exists_fresh_atom (ψ.vars ∪ φ.vars) with ⟨p, hp⟩
    simp only [Finset.mem_union, not_or, NecForm.mem_vars_iff_mem_varSet,
      Formula.mem_vars_iff_mem_varSet] at hp
    exact .rBox1 hp.1 hp.2 (ih (.atom p))

end Transformation

end Papers.arxiv_1712_05310
