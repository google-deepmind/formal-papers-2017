module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Morrison, David Penneys, "Monoidal
   categories enriched in braided monoidal categories", arXiv:1701.00567,
   https://arxiv.org/abs/1701.00567. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Papers.arxiv_1701_00567.EnrichingFromOplaxEquiv
public import Papers.arxiv_1701_00567.NoProducts
public import Papers.arxiv_1701_00567.SelfEnriched

import Mathlib.Tactic.NormNum

/-!
# Non-Vacuity Witnesses and Unitality Counterexample

Provides unconditional, non-degenerate intended-domain witnesses inhabiting all standing and
local hypotheses of Morrison and Penneys (`arXiv:1701.00567v1`) under standard Lean axioms,
together with a formal counterexample demonstrating the necessity of the unitality hypothesis
`[IsIso (Functor.OplaxMonoidal.η FZ)]` omitted in Proposition 6.12 (`enriched.tex:3241-3351`)
and Theorem 1.1 (`enriched.tex:116-127`).

## Main declarations

- `Papers.arxiv_1701_00567.nonSymSelfEnriched_vMonoidal_witness`: unconditional witness that
  `SelfEnriched ProdCospan.{0, 0}` is a non-degenerate `ProdCospan.{0, 0}`-monoidal category over
  a genuinely non-symmetric braided rigid strict monoidal category (`prodCospan_not_symmetric`).
- `Papers.arxiv_1701_00567.strictFGModQ_main_theorem_witness`: unconditional witness on
  `V = T = Strictify (FGModuleCat.{0} ℚ)` with `FZ` induced by the identity braided functor,
  simultaneously inhabiting `VMonoidalCategory`, `RigidVMonoidal`, `StrictVDualPairings`,
  `IsStrictMonoidal (ForgetEnrichment V C)`, `Functor.OplaxBraided FZ`,
  `IsIso (Functor.OplaxMonoidal.η FZ)`, the composite trace adjunction
  `quotLeftAdjoint adj ⊣ traceFunctor V C`, the equivalence `ForgetEnrichment V C ≌ T`,
  non-subsingleton objects, and non-trivial morphisms.
- `Papers.arxiv_1701_00567.erratum_unitality_counterexample` and
  `Papers.arxiv_1701_00567.erratum_unitality_counterexample_fgModuleCat`: unitality
  counterexamples showing that taking the constant-zero braided oplax monoidal functor
  `FZ_zero : V ⥤ RevCenter T` (`η = 0`, `δ = 0`) with constant-zero right adjoint `R_zero`
  yields a valid rigid `V`-monoidal category `QuotCat adj_zero` whose underlying category
  `ForgetEnrichment V (QuotCat adj_zero)` has subsingleton hom-sets and therefore cannot be
  equivalent to `T` (`0 ≠ 𝟙 _`).

## Source correspondence

- `enriched.tex`, Section 1 (Theorem 1.1, `lines 116–127`),
  Sections 2.3–2.7, and Section 6.5 (Proposition 6.12, `lines 3241–3351`,
  `arXiv:1701.00567v1`).

## Formalization notes

- In Proposition 6.12 (`enriched.tex:3241-3351`) and Theorem 1.1 (`enriched.tex:116-127`), the
  paper omits the assumption that $\eta : \mathcal{F}^Z(1_{\mathcal{V}}) \to 1_{Z(\mathcal{T})}$
  is an isomorphism (`[IsIso (Functor.OplaxMonoidal.η FZ)]`). `erratum_unitality_counterexample`
  shows this hypothesis is indispensable.
-/

public section

namespace Papers.arxiv_1701_00567

open CategoryTheory MonoidalCategory BraidedCategory Limits

/-! ### 1. Non-Symmetric Braided Rigid `V`-Monoidal Witness -/

section NonSymmetricWitness

/-- Concrete non-symmetric braided rigid strict monoidal base category `ProdCospan.{0, 0}`. -/
abbrev NonSymBase : Type := ProdCospan.{0, 0}

/-- Self-enriched `NonSymBase`-monoidal category `SelfEnriched ProdCospan.{0, 0}`. -/
abbrev NonSymSelfEnriched : Type := SelfEnriched NonSymBase

/-- Unconditional non-degenerate witness of a `V`-monoidal category over a genuinely non-symmetric
braided rigid strict monoidal category (`ProdCospan.{0, 0}`). -/
theorem nonSymSelfEnriched_vMonoidal_witness :
    Nonempty (VMonoidalCategory NonSymBase NonSymSelfEnriched) ∧
      Nonempty (IsStrictMonoidal (ForgetEnrichment NonSymBase NonSymSelfEnriched)) ∧
      (¬ ∀ X Y : NonSymBase, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)) ∧
      (∃ a b : NonSymSelfEnriched, a ≠ b) ∧
      (∃ (a b : NonSymSelfEnriched) (f g : (a ⟶[NonSymBase] b) ⟶ (a ⟶[NonSymBase] b)),
        f ≠ g) := by
  refine ⟨⟨inferInstance⟩, ⟨inferInstance⟩, prodCospan_not_symmetric, ?_, ?_⟩
  · refine ⟨SelfEnriched.of (ProdCospan.of 0), SelfEnriched.of (ProdCospan.of 1), ?_⟩
    intro h
    have hd : (0 : ℕ) = 1 := congrArg (fun u : NonSymSelfEnriched ↦ u.to.down) h
    omega
  · refine ⟨SelfEnriched.of (ProdCospan.of 1), SelfEnriched.of (ProdCospan.of 1),
      𝟙 (ProdCospan.of 2), braidEnd (TauCeti.BraidGroup.sigma (n := 2) 0), ?_⟩
    intro h
    have hb : (1 : TauCeti.BraidGroup 2) = TauCeti.BraidGroup.sigma (n := 2) 0 :=
      braidEnd_injective 2 ((braidEnd_one 2).trans h)
    have hpow := TauCeti.BraidGroup.sigma_pow_eq_one_iff (n := 2) (i := 0) (k := 1)
    rw [pow_one] at hpow
    exact Nat.succ_ne_zero 0 (hpow.mp hb.symm)

end NonSymmetricWitness

/-! ### 2. `Strictify (FGModuleCat.{0} ℚ)` and `StrictVDualPairings` on `QuotCat` -/

section StrictFGModuleCat

/-- Finite-dimensional `ℚ`-vector spaces (`FGModuleCat.{0} ℚ`). -/
abbrev FGModQ : Type 1 := FGModuleCat.{0} ℚ

/-- Mac Lane strictification of `FGModuleCat.{0} ℚ`. -/
abbrev StrictFGModQ : Type 1 := Strictify FGModQ

/-- Rigid category structure on `FGModQ`. -/
noncomputable scoped instance instRigidFGModQ : RigidCategory FGModQ :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

/-- Symmetric monoidal structure on `StrictFGModQ`. -/
scoped instance instSymmetricStrictFGModQ : SymmetricCategory StrictFGModQ where
  symmetry X Y := by
    simp [Strictify.braiding_hom_eq]

private def StrictExactPairingAgree {C : Type*} [Category C] [MonoidalCategory C]
    {X X' Y Y' : C} (p : ExactPairing X Y) (q : ExactPairing X' Y')
    (hx : X = X') (hy : Y = Y') : Prop :=
  p.coevaluation' ≫ eqToHom (congrArg₂ (· ⊗ ·) hx hy) = q.coevaluation' ∧
  eqToHom (congrArg₂ (· ⊗ ·) hy hx) ≫ q.evaluation' = p.evaluation'

private lemma StrictExactPairingAgree.refl {C : Type*} [Category C] [MonoidalCategory C]
    {X Y : C} (p : ExactPairing X Y) : StrictExactPairingAgree p p rfl rfl :=
  ⟨by simp, by simp⟩

private lemma StrictExactPairingAgree.symm {C : Type*} [Category C] [MonoidalCategory C]
    {X X' Y Y' : C} {p : ExactPairing X Y} {q : ExactPairing X' Y'}
    {hx : X = X'} {hy : Y = Y'} (h : StrictExactPairingAgree p q hx hy) :
    StrictExactPairingAgree q p hx.symm hy.symm := by
  subst hx hy; exact ⟨by simpa using h.1.symm, by simpa using h.2.symm⟩

private lemma StrictExactPairingAgree.trans {C : Type*} [Category C] [MonoidalCategory C]
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} {p : ExactPairing X₁ Y₁} {q : ExactPairing X₂ Y₂}
    {r : ExactPairing X₃ Y₃} {hx₁ : X₁ = X₂} {hx₂ : X₂ = X₃} {hy₁ : Y₁ = Y₂} {hy₂ : Y₂ = Y₃}
    (hpq : StrictExactPairingAgree p q hx₁ hy₁) (hqr : StrictExactPairingAgree q r hx₂ hy₂) :
    StrictExactPairingAgree p r (hx₁.trans hx₂) (hy₁.trans hy₂) := by
  subst hx₁ hx₂ hy₁ hy₂; exact ⟨by simp [← hqr.1, ← hpq.1], by simp [← hpq.2, ← hqr.2]⟩

private lemma StrictExactPairingAgree.tensor {C : Type*} [Category C] [MonoidalCategory C]
    {X₁ X₁' X₂ X₂' Y₁ Y₁' Y₂ Y₂' : C}
    {p₁ : ExactPairing X₁ Y₁} {q₁ : ExactPairing X₁' Y₁'}
    {p₂ : ExactPairing X₂ Y₂} {q₂ : ExactPairing X₂' Y₂'}
    {hx₁ : X₁ = X₁'} {hx₂ : X₂ = X₂'} {hy₁ : Y₁ = Y₁'} {hy₂ : Y₂ = Y₂'}
    (h₁ : StrictExactPairingAgree p₁ q₁ hx₁ hy₁) (h₂ : StrictExactPairingAgree p₂ q₂ hx₂ hy₂) :
    StrictExactPairingAgree (@ExactPairing.tensor C _ _ X₁ X₂ Y₁ Y₂ p₁ p₂)
      (@ExactPairing.tensor C _ _ X₁' X₂' Y₁' Y₂' q₁ q₂)
      (congrArg₂ (· ⊗ ·) hx₁ hx₂) (congrArg₂ (· ⊗ ·) hy₂ hy₁) := by
  subst hx₁ hx₂ hy₁ hy₂
  rcases h₁ with ⟨hc₁, he₁⟩; rcases h₂ with ⟨hc₂, he₂⟩
  rw [eqToHom_refl, Category.comp_id] at hc₁ hc₂
  rw [eqToHom_refl, Category.id_comp] at he₁ he₂
  refine ⟨?_, ?_⟩
  · rw [eqToHom_refl, Category.comp_id]
    change @ExactPairing.coevaluation C _ _ _ _ (@ExactPairing.tensor C _ _ X₁ X₂ Y₁ Y₂ p₁ p₂) =
      @ExactPairing.coevaluation C _ _ _ _ (@ExactPairing.tensor C _ _ X₁ X₂ Y₁ Y₂ q₁ q₂)
    rw [@ExactPairing.tensor_coevaluation C _ _ X₁ X₂ Y₁ Y₂ p₁ p₂,
      @ExactPairing.tensor_coevaluation C _ _ X₁ X₂ Y₁ Y₂ q₁ q₂]
    change (p₁.coevaluation' ⊗≫ (X₁ ◁ p₂.coevaluation') ▷ Y₁ ⊗≫ 𝟙 _) =
      (q₁.coevaluation' ⊗≫ (X₁ ◁ q₂.coevaluation') ▷ Y₁ ⊗≫ 𝟙 _); rw [hc₁, hc₂]
  · rw [eqToHom_refl, Category.id_comp]
    change @ExactPairing.evaluation C _ _ _ _ (@ExactPairing.tensor C _ _ X₁ X₂ Y₁ Y₂ q₁ q₂) =
      @ExactPairing.evaluation C _ _ _ _ (@ExactPairing.tensor C _ _ X₁ X₂ Y₁ Y₂ p₁ p₂)
    rw [@ExactPairing.tensor_evaluation C _ _ X₁ X₂ Y₁ Y₂ q₁ q₂,
      @ExactPairing.tensor_evaluation C _ _ X₁ X₂ Y₁ Y₂ p₁ p₂]
    change (𝟙 _ ⊗≫ Y₂ ◁ (q₁.evaluation' ▷ X₂) ⊗≫ q₂.evaluation') =
      (𝟙 _ ⊗≫ Y₂ ◁ (p₁.evaluation' ▷ X₂) ⊗≫ p₂.evaluation'); rw [he₁, he₂]

private lemma strict_eqToHom_tensorHom {C : Type*} [Category C] [MonoidalCategory C]
    {X X' Y Y' : C} (hx : X = X') (hy : Y = Y') :
    eqToHom hx ⊗ₘ eqToHom hy = eqToHom (congrArg₂ (· ⊗ ·) hx hy) := by cases hx; cases hy; simp

private lemma strict_whiskerLeft_eqToHom {C : Type*} [Category C] [MonoidalCategory C]
    (X : C) {Y Y' : C} (h : Y = Y') :
    X ◁ eqToHom h = eqToHom (congrArg (X ⊗ ·) h) := by cases h; simp

private lemma strict_whiskerRight_eqToHom {C : Type*} [Category C] [MonoidalCategory C]
    {X X' : C} (h : X = X') (Y : C) :
    eqToHom h ▷ Y = eqToHom (congrArg (· ⊗ Y) h) := by cases h; simp

private lemma strict_exactPairing_unit_left {C : Type*} [Category C]
    [MonoidalCategory C] [IsStrictMonoidal C] {X Y : C} (p : ExactPairing X Y) :
    StrictExactPairingAgree (@ExactPairing.tensor C _ _ (𝟙_ C) X (𝟙_ C) Y exactPairingUnit p) p
      (IsStrictMonoidal.tensorUnit_tensorObj X) (IsStrictMonoidal.tensorObj_tensorUnit Y) := by
  let _ := p; refine ⟨?_, ?_⟩
  · rw [← strict_eqToHom_tensorHom (IsStrictMonoidal.tensorUnit_tensorObj X)
        (IsStrictMonoidal.tensorObj_tensorUnit Y),
      ← IsStrictMonoidal.leftUnitor_hom_eq, ← IsStrictMonoidal.rightUnitor_hom_eq]
    change η_ (𝟙_ C ⊗ X) (Y ⊗ 𝟙_ C) ≫ ((λ_ X).hom ⊗ₘ (ρ_ Y).hom) = p.coevaluation'
    rw [@ExactPairing.tensor_coevaluation C _ _ (𝟙_ C) X (𝟙_ C) Y exactPairingUnit p]
    have heta : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
    rw [heta, tensorHom_def]; monoidal
  · rw [← strict_eqToHom_tensorHom (IsStrictMonoidal.tensorObj_tensorUnit Y)
        (IsStrictMonoidal.tensorUnit_tensorObj X),
      ← IsStrictMonoidal.rightUnitor_hom_eq, ← IsStrictMonoidal.leftUnitor_hom_eq]
    change ((ρ_ Y).hom ⊗ₘ (λ_ X).hom) ≫ p.evaluation' = ε_ (𝟙_ C ⊗ X) (Y ⊗ 𝟙_ C)
    rw [@ExactPairing.tensor_evaluation C _ _ (𝟙_ C) X (𝟙_ C) Y exactPairingUnit p]
    have heps : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
    rw [heps, tensorHom_def]; monoidal

private lemma strict_exactPairing_unit_right {C : Type*} [Category C]
    [MonoidalCategory C] [IsStrictMonoidal C] {X Y : C} (p : ExactPairing X Y) :
    StrictExactPairingAgree (@ExactPairing.tensor C _ _ X (𝟙_ C) Y (𝟙_ C) p exactPairingUnit) p
      (IsStrictMonoidal.tensorObj_tensorUnit X) (IsStrictMonoidal.tensorUnit_tensorObj Y) := by
  let _ := p; refine ⟨?_, ?_⟩
  · rw [← strict_eqToHom_tensorHom (IsStrictMonoidal.tensorObj_tensorUnit X)
        (IsStrictMonoidal.tensorUnit_tensorObj Y),
      ← IsStrictMonoidal.rightUnitor_hom_eq, ← IsStrictMonoidal.leftUnitor_hom_eq]
    change η_ (X ⊗ 𝟙_ C) (𝟙_ C ⊗ Y) ≫ ((ρ_ X).hom ⊗ₘ (λ_ Y).hom) = p.coevaluation'
    rw [@ExactPairing.tensor_coevaluation C _ _ X (𝟙_ C) Y (𝟙_ C) p exactPairingUnit]
    have heta : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
    rw [heta, tensorHom_def]; monoidal
  · rw [← strict_eqToHom_tensorHom (IsStrictMonoidal.tensorUnit_tensorObj Y)
        (IsStrictMonoidal.tensorObj_tensorUnit X),
      ← IsStrictMonoidal.leftUnitor_hom_eq, ← IsStrictMonoidal.rightUnitor_hom_eq]
    change ((λ_ Y).hom ⊗ₘ (ρ_ X).hom) ≫ p.evaluation' = ε_ (X ⊗ 𝟙_ C) (𝟙_ C ⊗ Y)
    rw [@ExactPairing.tensor_evaluation C _ _ X (𝟙_ C) Y (𝟙_ C) p exactPairingUnit]
    have heps : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
    rw [heps, tensorHom_def]; monoidal

private lemma strict_exactPairing_assoc {C : Type*} [Category C]
    [MonoidalCategory C] [IsStrictMonoidal C] {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
    (p₁ : ExactPairing X₁ Y₁) (p₂ : ExactPairing X₂ Y₂) (p₃ : ExactPairing X₃ Y₃) :
    StrictExactPairingAgree
      (@ExactPairing.tensor C _ _ (X₁ ⊗ X₂) X₃ (Y₂ ⊗ Y₁) Y₃
        (@ExactPairing.tensor C _ _ X₁ X₂ Y₁ Y₂ p₁ p₂) p₃)
      (@ExactPairing.tensor C _ _ X₁ (X₂ ⊗ X₃) Y₁ (Y₃ ⊗ Y₂)
        p₁ (@ExactPairing.tensor C _ _ X₂ X₃ Y₂ Y₃ p₂ p₃))
      (IsStrictMonoidal.tensorObj_assoc X₁ X₂ X₃)
      (IsStrictMonoidal.tensorObj_assoc Y₃ Y₂ Y₁).symm := by
  let _ := p₁; let _ := p₂; let _ := p₃; refine ⟨?_, ?_⟩
  · rw [← strict_eqToHom_tensorHom (IsStrictMonoidal.tensorObj_assoc X₁ X₂ X₃)
        (IsStrictMonoidal.tensorObj_assoc Y₃ Y₂ Y₁).symm,
      ← IsStrictMonoidal.associator_hom_eq, ← IsStrictMonoidal.associator_inv_eq]
    change η_ ((X₁ ⊗ X₂) ⊗ X₃) (Y₃ ⊗ (Y₂ ⊗ Y₁)) ≫ ((α_ X₁ X₂ X₃).hom ⊗ₘ (α_ Y₃ Y₂ Y₁).inv) =
      η_ (X₁ ⊗ (X₂ ⊗ X₃)) ((Y₃ ⊗ Y₂) ⊗ Y₁)
    rw [@ExactPairing.tensor_coevaluation C _ _ (X₁ ⊗ X₂) X₃ (Y₂ ⊗ Y₁) Y₃ _ p₃,
      @ExactPairing.tensor_coevaluation C _ _ X₁ X₂ Y₁ Y₂ p₁ p₂,
      @ExactPairing.tensor_coevaluation C _ _ X₁ (X₂ ⊗ X₃) Y₁ (Y₃ ⊗ Y₂) p₁ _,
      @ExactPairing.tensor_coevaluation C _ _ X₂ X₃ Y₂ Y₃ p₂ p₃]
    dsimp only [ExactPairing.coevaluation', monoidalComp]; monoidal
  · rw [← strict_eqToHom_tensorHom (IsStrictMonoidal.tensorObj_assoc Y₃ Y₂ Y₁).symm
        (IsStrictMonoidal.tensorObj_assoc X₁ X₂ X₃),
      ← IsStrictMonoidal.associator_inv_eq, ← IsStrictMonoidal.associator_hom_eq]
    change ((α_ Y₃ Y₂ Y₁).inv ⊗ₘ (α_ X₁ X₂ X₃).hom) ≫ ε_ (X₁ ⊗ (X₂ ⊗ X₃)) ((Y₃ ⊗ Y₂) ⊗ Y₁) =
      ε_ ((X₁ ⊗ X₂) ⊗ X₃) (Y₃ ⊗ (Y₂ ⊗ Y₁))
    rw [@ExactPairing.tensor_evaluation C _ _ (X₁ ⊗ X₂) X₃ (Y₂ ⊗ Y₁) Y₃ _ p₃,
      @ExactPairing.tensor_evaluation C _ _ X₁ X₂ Y₁ Y₂ p₁ p₂,
      @ExactPairing.tensor_evaluation C _ _ X₁ (X₂ ⊗ X₃) Y₁ (Y₃ ⊗ Y₂) p₁ _,
      @ExactPairing.tensor_evaluation C _ _ X₂ X₃ Y₂ Y₃ p₂ p₃]
    dsimp only [ExactPairing.evaluation', monoidalComp]; monoidal

private lemma strict_exactPairingCongr {C : Type*} [Category C] [MonoidalCategory C]
    {X X' Y Y' : C} (p : ExactPairing X' Y') (hx : X = X') (hy : Y = Y') :
    StrictExactPairingAgree
      (@exactPairingCongr C _ _ X X' Y Y' p (eqToIso hx) (eqToIso hy)) p
      hx hy := by
  let _ := p
  subst hx hy
  refine ⟨?_, ?_⟩
  · change ((p.coevaluation' ≫ X ◁ (eqToIso rfl).inv) ≫ (eqToIso rfl).inv ▷ Y) ≫
      eqToHom (congrArg₂ (· ⊗ ·) rfl rfl) = p.coevaluation'
    simp
  · change eqToHom (congrArg₂ (· ⊗ ·) rfl rfl) ≫ p.evaluation' =
      Y ◁ (eqToIso rfl).hom ≫ (eqToIso rfl).hom ▷ X ≫ p.evaluation'
    simp

private lemma strictify_leftDualList_append {C : Type*} [Category C] [MonoidalCategory C]
    [LeftRigidCategory C] (l₁ l₂ : List C) :
    Strictify.of (Strictify.leftDualList (l₁ ++ l₂)) =
      Strictify.of (Strictify.leftDualList l₂) ⊗ Strictify.of (Strictify.leftDualList l₁) := by
  apply Strictify.ext
  simp only [Strictify.as_of, Strictify.leftDualList_def, Strictify.tensorObj_as,
    List.reverse_append, List.map_append]

private lemma strictify_rightDualList_append {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] (l₁ l₂ : List C) :
    Strictify.of (Strictify.rightDualList (l₁ ++ l₂)) =
      Strictify.of (Strictify.rightDualList l₂) ⊗ Strictify.of (Strictify.rightDualList l₁) := by
  apply Strictify.ext
  simp only [Strictify.as_of, Strictify.rightDualList_def, Strictify.tensorObj_as,
    List.reverse_append, List.map_append]

private lemma strictify_exactPairingLeftDualList_append {C : Type*} [Category C]
    [MonoidalCategory C] [LeftRigidCategory C] (l₁ l₂ : List C) :
    StrictExactPairingAgree (Strictify.exactPairingLeftDualList (l₁ ++ l₂))
      (@ExactPairing.tensor (Strictify C) _ _
        (Strictify.of (Strictify.leftDualList l₂)) (Strictify.of (Strictify.leftDualList l₁))
        (Strictify.of l₂) (Strictify.of l₁)
        (Strictify.exactPairingLeftDualList l₂) (Strictify.exactPairingLeftDualList l₁))
      (strictify_leftDualList_append l₁ l₂) rfl := by
  induction l₁ with
  | nil => exact (strict_exactPairing_unit_right (Strictify.exactPairingLeftDualList l₂)).symm
  | cons x xs ih =>
    have hstep := strict_exactPairingCongr (C := Strictify C)
      (@ExactPairing.tensor (Strictify C) _ _
        (Strictify.of (Strictify.leftDualList (xs ++ l₂)))
        (Strictify.of (Strictify.leftDualList [x]))
        (Strictify.of (xs ++ l₂)) (Strictify.singleton x)
        (Strictify.exactPairingLeftDualList (xs ++ l₂))
        (Strictify.exactPairingSingleton _ x))
      (strictify_leftDualList_append [x] (xs ++ l₂))
      (rfl : Strictify.of (x :: (xs ++ l₂)) = Strictify.singleton x ⊗ Strictify.of (xs ++ l₂))
    have hcons := strict_exactPairingCongr (C := Strictify C)
      (@ExactPairing.tensor (Strictify C) _ _
        (Strictify.of (Strictify.leftDualList xs))
        (Strictify.of (Strictify.leftDualList [x]))
        (Strictify.of xs) (Strictify.singleton x)
        (Strictify.exactPairingLeftDualList xs)
        (Strictify.exactPairingSingleton _ x))
      (strictify_leftDualList_append [x] xs)
      (rfl : Strictify.of (x :: xs) = Strictify.singleton x ⊗ Strictify.of xs)
    exact hstep.trans ((ih.tensor (StrictExactPairingAgree.refl _)).trans
      ((strict_exactPairing_assoc _ _ _).trans
        ((StrictExactPairingAgree.refl _).tensor hcons.symm)))

private lemma strictify_exactPairingRightDualList_append {C : Type*} [Category C]
    [MonoidalCategory C] [RightRigidCategory C] (l₁ l₂ : List C) :
    StrictExactPairingAgree (Strictify.exactPairingRightDualList (l₁ ++ l₂))
      (@ExactPairing.tensor (Strictify C) _ _
        (Strictify.of l₁) (Strictify.of l₂)
        (Strictify.of (Strictify.rightDualList l₁)) (Strictify.of (Strictify.rightDualList l₂))
        (Strictify.exactPairingRightDualList l₁) (Strictify.exactPairingRightDualList l₂))
      rfl (strictify_rightDualList_append l₁ l₂) := by
  induction l₁ with
  | nil => exact (strict_exactPairing_unit_left (Strictify.exactPairingRightDualList l₂)).symm
  | cons x xs ih =>
    have hstep := strict_exactPairingCongr (C := Strictify C)
      (@ExactPairing.tensor (Strictify C) _ _
        (Strictify.singleton x) (Strictify.of (xs ++ l₂))
        (Strictify.of (Strictify.rightDualList [x]))
        (Strictify.of (Strictify.rightDualList (xs ++ l₂)))
        (Strictify.exactPairingSingleton x _)
        (Strictify.exactPairingRightDualList (xs ++ l₂)))
      (rfl : Strictify.of (x :: (xs ++ l₂)) = Strictify.singleton x ⊗ Strictify.of (xs ++ l₂))
      (strictify_rightDualList_append [x] (xs ++ l₂))
    have hcons := strict_exactPairingCongr (C := Strictify C)
      (@ExactPairing.tensor (Strictify C) _ _
        (Strictify.singleton x) (Strictify.of xs)
        (Strictify.of (Strictify.rightDualList [x]))
        (Strictify.of (Strictify.rightDualList xs))
        (Strictify.exactPairingSingleton x _)
        (Strictify.exactPairingRightDualList xs))
      (rfl : Strictify.of (x :: xs) = Strictify.singleton x ⊗ Strictify.of xs)
      (strictify_rightDualList_append [x] xs)
    exact hstep.trans (((StrictExactPairingAgree.refl _).tensor ih).trans
      ((strict_exactPairing_assoc _ _ _).symm.trans
        (hcons.symm.tensor (StrictExactPairingAgree.refl _))))

private lemma coevaluation'_eq_coevaluation {C : Type*} [Category C] [MonoidalCategory C]
    {X Y : C} (p : ExactPairing X Y) :
    p.coevaluation' = @ExactPairing.coevaluation C _ _ X Y p := rfl

private lemma evaluation'_eq_evaluation {C : Type*} [Category C] [MonoidalCategory C]
    {X Y : C} (p : ExactPairing X Y) :
    p.evaluation' = @ExactPairing.evaluation C _ _ X Y p := rfl

private lemma strict_exactPairing_tensor_coev {C : Type*} [Category C] [MonoidalCategory C]
    [IsStrictMonoidal C] {X₁ X₂ Y₁ Y₂ : C} (p₁ : ExactPairing X₁ Y₁) (p₂ : ExactPairing X₂ Y₂)
    (h1 : X₁ ⊗ Y₁ = (X₁ ⊗ 𝟙_ C) ⊗ Y₁)
    (h2 : (X₁ ⊗ (X₂ ⊗ Y₂)) ⊗ Y₁ = (X₁ ⊗ X₂) ⊗ (Y₂ ⊗ Y₁)) :
    p₁.coevaluation' ≫ eqToHom h1 ≫ ((𝟙 X₁ ⊗ₘ p₂.coevaluation') ⊗ₘ 𝟙 Y₁) ≫ eqToHom h2 =
      (@ExactPairing.tensor C _ _ X₁ X₂ Y₁ Y₂ p₁ p₂).coevaluation' := by
  rw [coevaluation'_eq_coevaluation, coevaluation'_eq_coevaluation, coevaluation'_eq_coevaluation,
    @ExactPairing.tensor_coevaluation C _ _ X₁ X₂ Y₁ Y₂ p₁ p₂]
  dsimp only [monoidalComp]
  have hc1 : (⊗𝟙 : X₁ ⊗ Y₁ ≅ (X₁ ⊗ 𝟙_ C) ⊗ Y₁).hom = (ρ_ X₁).inv ▷ Y₁ := by monoidal_coherence
  have hc2 : (⊗𝟙 : (X₁ ⊗ (X₂ ⊗ Y₂)) ⊗ Y₁ ≅ (X₁ ⊗ X₂) ⊗ (Y₂ ⊗ Y₁)).hom =
      (α_ X₁ (X₂ ⊗ Y₂) Y₁).hom ≫ X₁ ◁ (α_ X₂ Y₂ Y₁).hom ≫ (α_ X₁ X₂ (Y₂ ⊗ Y₁)).inv := by
    monoidal_coherence
  rw [id_tensorHom, tensorHom_id, hc1, hc2]
  simp only [IsStrictMonoidal.rightUnitor_inv_eq, IsStrictMonoidal.associator_hom_eq,
    IsStrictMonoidal.associator_inv_eq, strict_whiskerLeft_eqToHom, strict_whiskerRight_eqToHom,
    Category.comp_id, eqToHom_trans]

private lemma strict_exactPairing_tensor_ev {C : Type*} [Category C] [MonoidalCategory C]
    [IsStrictMonoidal C] {X₁ X₂ Y₁ Y₂ : C} (p₁ : ExactPairing X₁ Y₁) (p₂ : ExactPairing X₂ Y₂)
    (h1 : (Y₂ ⊗ Y₁) ⊗ (X₁ ⊗ X₂) = Y₂ ⊗ ((Y₁ ⊗ X₁) ⊗ X₂))
    (h2 : Y₂ ⊗ (𝟙_ C ⊗ X₂) = Y₂ ⊗ X₂) :
    (eqToHom h1 ≫ (𝟙 Y₂ ⊗ₘ (p₁.evaluation' ⊗ₘ 𝟙 X₂)) ≫ eqToHom h2) ≫ p₂.evaluation' =
      (@ExactPairing.tensor C _ _ X₁ X₂ Y₁ Y₂ p₁ p₂).evaluation' := by
  rw [evaluation'_eq_evaluation, evaluation'_eq_evaluation, evaluation'_eq_evaluation,
    @ExactPairing.tensor_evaluation C _ _ X₁ X₂ Y₁ Y₂ p₁ p₂]
  dsimp only [monoidalComp]
  have he1 : (⊗𝟙 : (Y₂ ⊗ Y₁) ⊗ (X₁ ⊗ X₂) ≅ Y₂ ⊗ ((Y₁ ⊗ X₁) ⊗ X₂)).hom =
      (α_ Y₂ Y₁ (X₁ ⊗ X₂)).hom ≫ Y₂ ◁ (α_ Y₁ X₁ X₂).inv := by monoidal_coherence
  have he2 : (⊗𝟙 : Y₂ ⊗ (𝟙_ C ⊗ X₂) ≅ Y₂ ⊗ X₂).hom = Y₂ ◁ (λ_ X₂).hom := by monoidal_coherence
  rw [id_tensorHom, tensorHom_id, he1, he2]
  simp only [IsStrictMonoidal.leftUnitor_hom_eq, IsStrictMonoidal.associator_hom_eq,
    IsStrictMonoidal.associator_inv_eq, strict_whiskerLeft_eqToHom, Category.id_comp, eqToHom_trans,
    Category.assoc]

private lemma quot_leftDual_vTensor_eq' {V : Type*} [Category V] [MonoidalCategory V]
    [BraidedCategory V] {C : Type*} [Category C] [MonoidalCategory C] [RigidCategory C]
    {R : Strictify C ⥤ V} {FZ : V ⥤ RevCenter (Strictify C)} [FZ.OplaxMonoidal] [FZ.OplaxBraided]
    (adj : forgetF FZ ⊣ R) (a b : QuotCat adj) :
    (QuotCat.of (Strictify.of (Strictify.leftDualList (a.to.as ++ b.to.as))) : QuotCat adj) =
      vTensor V (QuotCat.of (Strictify.of (Strictify.leftDualList b.to.as)) : QuotCat adj)
        (QuotCat.of (Strictify.of (Strictify.leftDualList a.to.as)) : QuotCat adj) := by
  apply QuotCat.ext; exact strictify_leftDualList_append a.to.as b.to.as

private lemma quot_rightDual_vTensor_eq' {V : Type*} [Category V] [MonoidalCategory V]
    [BraidedCategory V] {C : Type*} [Category C] [MonoidalCategory C] [RigidCategory C]
    {R : Strictify C ⥤ V} {FZ : V ⥤ RevCenter (Strictify C)} [FZ.OplaxMonoidal] [FZ.OplaxBraided]
    (adj : forgetF FZ ⊣ R) (a b : QuotCat adj) :
    (QuotCat.of (Strictify.of (Strictify.rightDualList (a.to.as ++ b.to.as))) : QuotCat adj) =
      vTensor V (QuotCat.of (Strictify.of (Strictify.rightDualList b.to.as)) : QuotCat adj)
        (QuotCat.of (Strictify.of (Strictify.rightDualList a.to.as)) : QuotCat adj) := by
  apply QuotCat.ext; exact strictify_rightDualList_append a.to.as b.to.as

private lemma quot_vTensor_eq' {V : Type*} [Category V] [MonoidalCategory V]
    [BraidedCategory V] {C : Type*} [Category C] [MonoidalCategory C] [RigidCategory C]
    {R : Strictify C ⥤ V} {FZ : V ⥤ RevCenter (Strictify C)} [FZ.OplaxMonoidal] [FZ.OplaxBraided]
    (adj : forgetF FZ ⊣ R) (a b : QuotCat adj) :
    (QuotCat.of (Strictify.of (a.to.as ++ b.to.as)) : QuotCat adj) =
      vTensor V a b := by
  apply QuotCat.ext; apply Strictify.ext; rfl

private lemma unitComp_congr_right {V : Type*} [Category V] [MonoidalCategory V]
    {C : Type*} [EnrichedCategory V C] {a b c : C}
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) {g₁ g₂ : 𝟙_ V ⟶ (b ⟶[V] c)} (h : g₁ = g₂) :
    unitComp V f g₁ = unitComp V f g₂ :=
  congrArg (unitComp V f) h

private lemma unitComp_congr_left {V : Type*} [Category V] [MonoidalCategory V]
    {C : Type*} [EnrichedCategory V C] {a b c : C}
    {f₁ f₂ : 𝟙_ V ⟶ (a ⟶[V] b)} (g : 𝟙_ V ⟶ (b ⟶[V] c)) (h : f₁ = f₂) :
    unitComp V f₁ g = unitComp V f₂ g :=
  congrArg (unitComp V · g) h

private lemma unitTensor_congr_left {V : Type*} [Category V] [MonoidalCategory V]
    [BraidedCategory V] {C : Type*} [VMonoidalCategory V C] {a b c d : C}
    {f₁ f₂ : 𝟙_ V ⟶ (a ⟶[V] c)} (g : 𝟙_ V ⟶ (b ⟶[V] d)) (h : f₁ = f₂) :
    unitTensor V f₁ g = unitTensor V f₂ g :=
  congrArg (unitTensor V · g) h

private lemma unitTensor_congr_right {V : Type*} [Category V] [MonoidalCategory V]
    [BraidedCategory V] {C : Type*} [VMonoidalCategory V C] {a b c d : C}
    (f : 𝟙_ V ⟶ (a ⟶[V] c)) {g₁ g₂ : 𝟙_ V ⟶ (b ⟶[V] d)} (h : g₁ = g₂) :
    unitTensor V f g₁ = unitTensor V f g₂ :=
  congrArg (unitTensor V f) h

private lemma eHomCast_comp_congr_left {V : Type*} [Category V] [MonoidalCategory V]
    [BraidedCategory V] {C : Type*} [VMonoidalCategory V C] {a a' b b' : C}
    (ha : a = a') (hb : b = b') {f₁ f₂ : 𝟙_ V ⟶ (a ⟶[V] b)} (h : f₁ = f₂) :
    f₁ ≫ eHomCast V ha hb = f₂ ≫ eHomCast V ha hb :=
  congrArg (· ≫ eHomCast V ha hb) h

private lemma quotLeft_coev_eq_cast {V T : Type*} [Category V] [MonoidalCategory V]
    [BraidedCategory V] [Category T] [MonoidalCategory T] [IsStrictMonoidal T] [RigidCategory T]
    {R : T ⥤ V} {FZ : V ⥤ RevCenter T} [FZ.OplaxMonoidal] [FZ.OplaxBraided] (adj : forgetF FZ ⊣ R)
    {c c₀ qR : QuotCat adj} (h : c = c₀) (hqR : qR = QuotCat.of ((ᘁc₀.to : T) ⊗ c₀.to))
    {g : (QuotCat.of (𝟙_ T)).to ⟶ qR.to}
    (hg : (η_ (ᘁc₀.to : T) c₀.to) ≫ eqToHom (congrArg QuotCat.to hqR.symm) = g)
    (h1 : QuotCat.of (𝟙_ T) = vUnit V (QuotCat adj))
    (h2 : qR = vTensor V (QuotCat.of (ᘁc.to : T)) c) :
    (quotLeftExactPairing adj c).coev =
      ofTHom adj (a := QuotCat.of (𝟙_ T)) (b := qR) g ≫ eHomCast V h1 h2 := by
  subst h hqR; simp only [eqToHom_refl, Category.comp_id] at hg
  rw [quotLeftExactPairing_coev, hg]
  exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (eHomCast_rfl V _ _).symm)

private lemma quotLeft_ev_eq_cast {V T : Type*} [Category V] [MonoidalCategory V]
    [BraidedCategory V] [Category T] [MonoidalCategory T] [IsStrictMonoidal T] [RigidCategory T]
    {R : T ⥤ V} {FZ : V ⥤ RevCenter T} [FZ.OplaxMonoidal] [FZ.OplaxBraided] (adj : forgetF FZ ⊣ R)
    {c c₀ qR : QuotCat adj} (h : c = c₀) (hqR : qR = QuotCat.of (c₀.to ⊗ (ᘁc₀.to : T)))
    {g : qR.to ⟶ (QuotCat.of (𝟙_ T)).to}
    (hg : (ε_ (ᘁc₀.to : T) c₀.to) = eqToHom (congrArg QuotCat.to hqR.symm) ≫ g)
    (h1 : qR = vTensor V c (QuotCat.of (ᘁc.to : T)))
    (h2 : QuotCat.of (𝟙_ T) = vUnit V (QuotCat adj)) :
    (quotLeftExactPairing adj c).ev =
      ofTHom adj (a := qR) (b := QuotCat.of (𝟙_ T)) g ≫ eHomCast V h1 h2 := by
  subst h hqR; simp only [eqToHom_refl, Category.id_comp] at hg
  rw [quotLeftExactPairing_ev, hg]
  exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (eHomCast_rfl V _ _).symm)

private lemma quotRight_coev_eq_cast {V T : Type*} [Category V] [MonoidalCategory V]
    [BraidedCategory V] [Category T] [MonoidalCategory T] [IsStrictMonoidal T] [RigidCategory T]
    {R : T ⥤ V} {FZ : V ⥤ RevCenter T} [FZ.OplaxMonoidal] [FZ.OplaxBraided] (adj : forgetF FZ ⊣ R)
    {c c₀ qR : QuotCat adj} (h : c = c₀) (hqR : qR = QuotCat.of (c₀.to ⊗ (c₀.to)ᘁ))
    {g : (QuotCat.of (𝟙_ T)).to ⟶ qR.to}
    (hg : (η_ c₀.to ((c₀.to)ᘁ : T)) ≫ eqToHom (congrArg QuotCat.to hqR.symm) = g)
    (h1 : QuotCat.of (𝟙_ T) = vUnit V (QuotCat adj))
    (h2 : qR = vTensor V c (QuotCat.of ((c.to)ᘁ : T))) :
    (quotRightExactPairing adj c).coev =
      ofTHom adj (a := QuotCat.of (𝟙_ T)) (b := qR) g ≫ eHomCast V h1 h2 := by
  subst h hqR; simp only [eqToHom_refl, Category.comp_id] at hg
  rw [quotRightExactPairing_coev, hg]
  exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (eHomCast_rfl V _ _).symm)

private lemma quotRight_ev_eq_cast {V T : Type*} [Category V] [MonoidalCategory V]
    [BraidedCategory V] [Category T] [MonoidalCategory T] [IsStrictMonoidal T] [RigidCategory T]
    {R : T ⥤ V} {FZ : V ⥤ RevCenter T} [FZ.OplaxMonoidal] [FZ.OplaxBraided] (adj : forgetF FZ ⊣ R)
    {c c₀ qR : QuotCat adj} (h : c = c₀) (hqR : qR = QuotCat.of ((c₀.to)ᘁ ⊗ c₀.to))
    {g : qR.to ⟶ (QuotCat.of (𝟙_ T)).to}
    (hg : (ε_ c₀.to ((c₀.to)ᘁ : T)) = eqToHom (congrArg QuotCat.to hqR.symm) ≫ g)
    (h1 : qR = vTensor V (QuotCat.of ((c.to)ᘁ : T)) c)
    (h2 : QuotCat.of (𝟙_ T) = vUnit V (QuotCat adj)) :
    (quotRightExactPairing adj c).ev =
      ofTHom adj (a := qR) (b := QuotCat.of (𝟙_ T)) g ≫ eHomCast V h1 h2 := by
  subst h hqR; simp only [eqToHom_refl, Category.id_comp] at hg
  rw [quotRightExactPairing_ev, hg]
  exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (eHomCast_rfl V _ _).symm)

private lemma quotStrictVDualPairings {V : Type*} [Category V] [MonoidalCategory V]
    [BraidedCategory V] {C : Type*} [Category C] [MonoidalCategory C] [RigidCategory C]
    {R : Strictify C ⥤ V} {FZ : V ⥤ RevCenter (Strictify C)} [FZ.OplaxMonoidal] [FZ.OplaxBraided]
    (adj : forgetF FZ ⊣ R) : StrictVDualPairings V (QuotCat adj) := {
  leftDual_vUnit := rfl
  leftDual_vTensor a b := quot_leftDual_vTensor adj a b
  rightDual_vUnit := rfl
  rightDual_vTensor a b := quot_rightDual_vTensor adj a b
  left_coev_vUnit := by
    change (quotLeftExactPairing adj (vUnit V (QuotCat adj))).coev =
      (VExactPairing.unit V).coev ≫ eHomCast V rfl rfl
    rw [eHomCast_rfl, Category.comp_id, quotLeftExactPairing_coev]
    rw [show (VExactPairing.unit V : VExactPairing V (vUnit V (QuotCat adj))
        (vUnit V (QuotCat adj))).coev =
      eId V (vUnit V (QuotCat adj)) ≫ eHomCast V rfl (vUnit_tensor V (vUnit V (QuotCat adj))).symm
        from rfl, ← ofTHom_id, ofTHom_comp_eHomCast]
    congr 1
    change η_ (ᘁ(𝟙_ (Strictify C))) (𝟙_ (Strictify C)) =
      eqToHom rfl ≫ 𝟙 (𝟙_ (Strictify C)) ≫ eqToHom _
    simp only [eqToHom_refl, Category.id_comp]
    rfl
  left_ev_vUnit := by
    change (quotLeftExactPairing adj (vUnit V (QuotCat adj))).ev =
      (VExactPairing.unit V).ev ≫ eHomCast V rfl rfl
    rw [eHomCast_rfl, Category.comp_id, quotLeftExactPairing_ev]
    rw [show (VExactPairing.unit V : VExactPairing V (vUnit V (QuotCat adj))
        (vUnit V (QuotCat adj))).ev =
      eId V (vUnit V (QuotCat adj)) ≫ eHomCast V (vUnit_tensor V (vUnit V (QuotCat adj))).symm rfl
        from rfl, ← ofTHom_id, ofTHom_comp_eHomCast]
    congr 1
    change ε_ (ᘁ(𝟙_ (Strictify C))) (𝟙_ (Strictify C)) =
      eqToHom _ ≫ 𝟙 (𝟙_ (Strictify C)) ≫ eqToHom rfl
    simp only [eqToHom_refl, Category.comp_id]
    rfl
  left_coev_vTensor a b := by
    have hc := (strictify_exactPairingLeftDualList_append a.to.as b.to.as).1
    have hten1 : unitTensor V
          (eId V (QuotCat.of (Strictify.of (Strictify.leftDualList b.to.as)) : QuotCat adj))
          (ofTHom adj (a := QuotCat.of (𝟙_ (Strictify C)))
            (b := QuotCat.of (Strictify.of (Strictify.leftDualList a.to.as) ⊗
              Strictify.of a.to.as))
            (Strictify.exactPairingLeftDualList a.to.as).coevaluation') =
        ofTHom adj (a := QuotCat.of (Strictify.of (Strictify.leftDualList b.to.as) ⊗
            𝟙_ (Strictify C)))
          (b := QuotCat.of (Strictify.of (Strictify.leftDualList b.to.as) ⊗
            (Strictify.of (Strictify.leftDualList a.to.as) ⊗ Strictify.of a.to.as)))
          (𝟙 (Strictify.of (Strictify.leftDualList b.to.as)) ⊗ₘ
            (Strictify.exactPairingLeftDualList a.to.as).coevaluation') := by
      rw [← ofTHom_id adj (QuotCat.of (Strictify.of (Strictify.leftDualList b.to.as)))]
      exact (ofTHom_tensor adj (𝟙 (Strictify.of (Strictify.leftDualList b.to.as)))
        (Strictify.exactPairingLeftDualList a.to.as).coevaluation').symm
    have hten2 : unitTensor V
          (ofTHom adj (a := QuotCat.of (Strictify.of (Strictify.leftDualList b.to.as) ⊗
              𝟙_ (Strictify C)))
            (b := QuotCat.of (Strictify.of (Strictify.leftDualList b.to.as) ⊗
              (Strictify.of (Strictify.leftDualList a.to.as) ⊗ Strictify.of a.to.as)))
            (𝟙 (Strictify.of (Strictify.leftDualList b.to.as)) ⊗ₘ
              (Strictify.exactPairingLeftDualList a.to.as).coevaluation'))
          (eId V (QuotCat.of (Strictify.of b.to.as) : QuotCat adj)) =
        ofTHom adj (a := QuotCat.of ((Strictify.of (Strictify.leftDualList b.to.as) ⊗
            𝟙_ (Strictify C)) ⊗ Strictify.of b.to.as))
          (b := QuotCat.of ((Strictify.of (Strictify.leftDualList b.to.as) ⊗
            (Strictify.of (Strictify.leftDualList a.to.as) ⊗ Strictify.of a.to.as)) ⊗
            Strictify.of b.to.as))
          ((𝟙 (Strictify.of (Strictify.leftDualList b.to.as)) ⊗ₘ
            (Strictify.exactPairingLeftDualList a.to.as).coevaluation') ⊗ₘ
            𝟙 (Strictify.of b.to.as)) := by
      rw [← ofTHom_id adj (QuotCat.of (Strictify.of b.to.as))]
      exact (ofTHom_tensor adj
        (𝟙 (Strictify.of (Strictify.leftDualList b.to.as)) ⊗ₘ
          (Strictify.exactPairingLeftDualList a.to.as).coevaluation')
        (𝟙 (Strictify.of b.to.as))).symm
    have hq1 : (QuotCat.of ((Strictify.of (Strictify.leftDualList b.to.as) ⊗
            𝟙_ (Strictify C)) ⊗ Strictify.of b.to.as) : QuotCat adj) =
          QuotCat.of (Strictify.of (Strictify.leftDualList b.to.as) ⊗ Strictify.of b.to.as) :=
      QuotCat.ext (Strictify.ext (by simp [IsStrictMonoidal.tensorObj_tensorUnit]))
    have hq2 : (QuotCat.of ((Strictify.of (Strictify.leftDualList b.to.as) ⊗
            (Strictify.of (Strictify.leftDualList a.to.as) ⊗ Strictify.of a.to.as)) ⊗
            Strictify.of b.to.as) : QuotCat adj) =
          QuotCat.of ((Strictify.of (Strictify.leftDualList b.to.as) ⊗
            Strictify.of (Strictify.leftDualList a.to.as)) ⊗
            (Strictify.of a.to.as ⊗ Strictify.of b.to.as)) :=
      QuotCat.ext (Strictify.ext (by simp [IsStrictMonoidal.tensorObj_assoc]))
    have ht : unitComp V (ofTHom adj (a := QuotCat.of (𝟙_ (Strictify C)))
          (b := QuotCat.of (Strictify.of (Strictify.leftDualList b.to.as) ⊗
            Strictify.of b.to.as))
          (Strictify.exactPairingLeftDualList b.to.as).coevaluation')
        (unitTensor V (unitTensor V
          (eId V (QuotCat.of (Strictify.of (Strictify.leftDualList b.to.as)) : QuotCat adj))
          (ofTHom adj (a := QuotCat.of (𝟙_ (Strictify C)))
            (b := QuotCat.of (Strictify.of (Strictify.leftDualList a.to.as) ⊗
              Strictify.of a.to.as))
            (Strictify.exactPairingLeftDualList a.to.as).coevaluation'))
          (eId V (QuotCat.of (Strictify.of b.to.as) : QuotCat adj)) ≫
          eHomCast V hq1 hq2) =
      ofTHom adj (a := QuotCat.of (𝟙_ (Strictify C)))
        (b := QuotCat.of ((Strictify.of (Strictify.leftDualList b.to.as) ⊗
          Strictify.of (Strictify.leftDualList a.to.as)) ⊗
          (Strictify.of a.to.as ⊗ Strictify.of b.to.as)))
        (@ExactPairing.tensor (Strictify C) _ _
          (Strictify.of (Strictify.leftDualList b.to.as))
          (Strictify.of (Strictify.leftDualList a.to.as))
          (Strictify.of b.to.as) (Strictify.of a.to.as)
          (Strictify.exactPairingLeftDualList b.to.as)
          (Strictify.exactPairingLeftDualList a.to.as)).coevaluation' := by
      have hten12 := (unitTensor_congr_left
        (eId V (QuotCat.of (Strictify.of b.to.as) : QuotCat adj)) hten1).trans hten2
      have hright := (eHomCast_comp_congr_left hq1 hq2 hten12).trans
        (ofTHom_comp_eHomCast adj hq1 hq2
          ((𝟙 (Strictify.of (Strictify.leftDualList b.to.as)) ⊗ₘ
            (Strictify.exactPairingLeftDualList a.to.as).coevaluation') ⊗ₘ
            𝟙 (Strictify.of b.to.as)))
      refine (unitComp_congr_right (ofTHom adj (a := QuotCat.of (𝟙_ (Strictify C)))
        (b := QuotCat.of (Strictify.of (Strictify.leftDualList b.to.as) ⊗ Strictify.of b.to.as))
        (Strictify.exactPairingLeftDualList b.to.as).coevaluation') hright).trans
        ((ofTHom_comp adj _ _).symm.trans ?_)
      congr 1
      exact strict_exactPairing_tensor_coev _ _ _ _
    let c₀ : QuotCat adj := QuotCat.of (Strictify.of (a.to.as ++ b.to.as))
    let qR : QuotCat adj := QuotCat.of ((Strictify.of (Strictify.leftDualList b.to.as) ⊗
      Strictify.of (Strictify.leftDualList a.to.as)) ⊗
      (Strictify.of a.to.as ⊗ Strictify.of b.to.as))
    have hqR : qR = QuotCat.of ((ᘁc₀.to : Strictify C) ⊗ c₀.to) :=
      QuotCat.ext (congrArg₂ (· ⊗ ·) (strictify_leftDualList_append a.to.as b.to.as).symm rfl)
    have hLHS := quotLeft_coev_eq_cast adj (quot_vTensor_eq' adj a b).symm hqR hc rfl
      (congrArg₂ (vTensor V) (quot_leftDual_vTensor_eq' adj a b).symm (quot_vTensor_eq' adj a b))
    have hRHS : unitComp V (quotLeftExactPairing adj b).coev
          (unitTensor V (unitTensor V
              (eId V (QuotCat.of (Strictify.of (Strictify.leftDualList b.to.as)) : QuotCat adj))
              (quotLeftExactPairing adj a).coev)
            (eId V (QuotCat.of (Strictify.of b.to.as) : QuotCat adj)) ≫
            eHomCast V hq1 hq2) =
        ofTHom adj (a := QuotCat.of (𝟙_ (Strictify C))) (b := qR)
          (@ExactPairing.tensor (Strictify C) _ _
            (Strictify.of (Strictify.leftDualList b.to.as))
            (Strictify.of (Strictify.leftDualList a.to.as))
            (Strictify.of b.to.as) (Strictify.of a.to.as)
            (Strictify.exactPairingLeftDualList b.to.as)
            (Strictify.exactPairingLeftDualList a.to.as)).coevaluation' := by
      rw [quotLeftExactPairing_coev, quotLeftExactPairing_coev]
      exact ht
    change (quotLeftExactPairing adj (vTensor V a b)).coev =
      unitComp V (quotLeftExactPairing adj b).coev
        (unitTensor V (unitTensor V
            (eId V (QuotCat.of (Strictify.of (Strictify.leftDualList b.to.as)) : QuotCat adj))
            (quotLeftExactPairing adj a).coev)
          (eId V (QuotCat.of (Strictify.of b.to.as) : QuotCat adj)) ≫
          eHomCast V hq1 hq2) ≫
      eHomCast V rfl (congrArg₂ (vTensor V)
        (quot_leftDual_vTensor_eq' adj a b).symm (quot_vTensor_eq' adj a b))
    exact hLHS.trans (congrArg (· ≫ eHomCast V rfl _) hRHS.symm)
  left_ev_vTensor a b := by
    have he := (strictify_exactPairingLeftDualList_append a.to.as b.to.as).2
    have hten1 : unitTensor V
          (ofTHom adj (a := QuotCat.of (Strictify.of b.to.as ⊗
              Strictify.of (Strictify.leftDualList b.to.as)))
            (b := QuotCat.of (𝟙_ (Strictify C)))
            (Strictify.exactPairingLeftDualList b.to.as).evaluation')
          (eId V (QuotCat.of (Strictify.of (Strictify.leftDualList a.to.as)) : QuotCat adj)) =
        ofTHom adj (a := QuotCat.of ((Strictify.of b.to.as ⊗
            Strictify.of (Strictify.leftDualList b.to.as)) ⊗
            Strictify.of (Strictify.leftDualList a.to.as)))
          (b := QuotCat.of (𝟙_ (Strictify C) ⊗
            Strictify.of (Strictify.leftDualList a.to.as)))
          ((Strictify.exactPairingLeftDualList b.to.as).evaluation' ⊗ₘ
            𝟙 (Strictify.of (Strictify.leftDualList a.to.as))) := by
      rw [← ofTHom_id adj (QuotCat.of (Strictify.of (Strictify.leftDualList a.to.as)))]
      exact (ofTHom_tensor adj (Strictify.exactPairingLeftDualList b.to.as).evaluation'
        (𝟙 (Strictify.of (Strictify.leftDualList a.to.as)))).symm
    have hten2 : unitTensor V
          (eId V (QuotCat.of (Strictify.of a.to.as) : QuotCat adj))
          (ofTHom adj (a := QuotCat.of ((Strictify.of b.to.as ⊗
              Strictify.of (Strictify.leftDualList b.to.as)) ⊗
              Strictify.of (Strictify.leftDualList a.to.as)))
            (b := QuotCat.of (𝟙_ (Strictify C) ⊗
              Strictify.of (Strictify.leftDualList a.to.as)))
            ((Strictify.exactPairingLeftDualList b.to.as).evaluation' ⊗ₘ
              𝟙 (Strictify.of (Strictify.leftDualList a.to.as)))) =
        ofTHom adj (a := QuotCat.of (Strictify.of a.to.as ⊗ ((Strictify.of b.to.as ⊗
            Strictify.of (Strictify.leftDualList b.to.as)) ⊗
            Strictify.of (Strictify.leftDualList a.to.as))))
          (b := QuotCat.of (Strictify.of a.to.as ⊗ (𝟙_ (Strictify C) ⊗
            Strictify.of (Strictify.leftDualList a.to.as))))
          (𝟙 (Strictify.of a.to.as) ⊗ₘ
            ((Strictify.exactPairingLeftDualList b.to.as).evaluation' ⊗ₘ
              𝟙 (Strictify.of (Strictify.leftDualList a.to.as)))) := by
      rw [← ofTHom_id adj (QuotCat.of (Strictify.of a.to.as))]
      exact (ofTHom_tensor adj (𝟙 (Strictify.of a.to.as))
        ((Strictify.exactPairingLeftDualList b.to.as).evaluation' ⊗ₘ
          𝟙 (Strictify.of (Strictify.leftDualList a.to.as)))).symm
    have hq1 : (QuotCat.of (Strictify.of a.to.as ⊗ ((Strictify.of b.to.as ⊗
            Strictify.of (Strictify.leftDualList b.to.as)) ⊗
            Strictify.of (Strictify.leftDualList a.to.as))) : QuotCat adj) =
          QuotCat.of ((Strictify.of a.to.as ⊗ Strictify.of b.to.as) ⊗
            (Strictify.of (Strictify.leftDualList b.to.as) ⊗
              Strictify.of (Strictify.leftDualList a.to.as))) :=
      QuotCat.ext (Strictify.ext (by simp [IsStrictMonoidal.tensorObj_assoc]))
    have hq2 : (QuotCat.of (Strictify.of a.to.as ⊗ (𝟙_ (Strictify C) ⊗
            Strictify.of (Strictify.leftDualList a.to.as))) : QuotCat adj) =
          QuotCat.of (Strictify.of a.to.as ⊗ Strictify.of (Strictify.leftDualList a.to.as)) :=
      QuotCat.ext (Strictify.ext (by simp [IsStrictMonoidal.tensorUnit_tensorObj]))
    have ht : unitComp V (unitTensor V
          (eId V (QuotCat.of (Strictify.of a.to.as) : QuotCat adj))
          (unitTensor V
            (ofTHom adj (a := QuotCat.of (Strictify.of b.to.as ⊗
                Strictify.of (Strictify.leftDualList b.to.as)))
              (b := QuotCat.of (𝟙_ (Strictify C)))
              (Strictify.exactPairingLeftDualList b.to.as).evaluation')
            (eId V (QuotCat.of (Strictify.of (Strictify.leftDualList a.to.as)) : QuotCat adj))) ≫
            eHomCast V hq1 hq2)
        (ofTHom adj (a := QuotCat.of (Strictify.of a.to.as ⊗
            Strictify.of (Strictify.leftDualList a.to.as)))
          (b := QuotCat.of (𝟙_ (Strictify C)))
          (Strictify.exactPairingLeftDualList a.to.as).evaluation') =
      ofTHom adj (a := QuotCat.of ((Strictify.of a.to.as ⊗ Strictify.of b.to.as) ⊗
          (Strictify.of (Strictify.leftDualList b.to.as) ⊗
            Strictify.of (Strictify.leftDualList a.to.as))))
        (b := QuotCat.of (𝟙_ (Strictify C)))
        (@ExactPairing.tensor (Strictify C) _ _
          (Strictify.of (Strictify.leftDualList b.to.as))
          (Strictify.of (Strictify.leftDualList a.to.as))
          (Strictify.of b.to.as) (Strictify.of a.to.as)
          (Strictify.exactPairingLeftDualList b.to.as)
          (Strictify.exactPairingLeftDualList a.to.as)).evaluation' := by
      have hten12 := (unitTensor_congr_right
        (eId V (QuotCat.of (Strictify.of a.to.as) : QuotCat adj)) hten1).trans hten2
      have hleft := (eHomCast_comp_congr_left hq1 hq2 hten12).trans
        (ofTHom_comp_eHomCast adj hq1 hq2
          (𝟙 (Strictify.of a.to.as) ⊗ₘ
            ((Strictify.exactPairingLeftDualList b.to.as).evaluation' ⊗ₘ
              𝟙 (Strictify.of (Strictify.leftDualList a.to.as)))))
      refine (unitComp_congr_left (ofTHom adj
        (a := QuotCat.of (Strictify.of a.to.as ⊗ Strictify.of (Strictify.leftDualList a.to.as)))
        (b := QuotCat.of (𝟙_ (Strictify C)))
        (Strictify.exactPairingLeftDualList a.to.as).evaluation') hleft).trans
        ((ofTHom_comp adj _ _).symm.trans ?_)
      congr 1
      exact strict_exactPairing_tensor_ev _ _ _ _
    let c₀ : QuotCat adj := QuotCat.of (Strictify.of (a.to.as ++ b.to.as))
    let qR : QuotCat adj := QuotCat.of ((Strictify.of a.to.as ⊗ Strictify.of b.to.as) ⊗
      (Strictify.of (Strictify.leftDualList b.to.as) ⊗
        Strictify.of (Strictify.leftDualList a.to.as)))
    have hqR : qR = QuotCat.of (c₀.to ⊗ (ᘁc₀.to : Strictify C)) :=
      QuotCat.ext (congrArg₂ (· ⊗ ·) rfl (strictify_leftDualList_append a.to.as b.to.as).symm)
    have hLHS := quotLeft_ev_eq_cast adj (quot_vTensor_eq' adj a b).symm hqR he.symm
      (congrArg₂ (vTensor V) (quot_vTensor_eq' adj a b) (quot_leftDual_vTensor_eq' adj a b).symm)
      rfl
    have hRHS : unitComp V (unitTensor V (eId V (QuotCat.of (Strictify.of a.to.as) : QuotCat adj))
          (unitTensor V (quotLeftExactPairing adj b).ev
            (eId V (QuotCat.of (Strictify.of (Strictify.leftDualList a.to.as)) : QuotCat adj))) ≫
          eHomCast V hq1 hq2) (quotLeftExactPairing adj a).ev =
        ofTHom adj (a := qR) (b := QuotCat.of (𝟙_ (Strictify C)))
          (@ExactPairing.tensor (Strictify C) _ _
            (Strictify.of (Strictify.leftDualList b.to.as))
            (Strictify.of (Strictify.leftDualList a.to.as))
            (Strictify.of b.to.as) (Strictify.of a.to.as)
            (Strictify.exactPairingLeftDualList b.to.as)
            (Strictify.exactPairingLeftDualList a.to.as)).evaluation' := by
      rw [quotLeftExactPairing_ev, quotLeftExactPairing_ev]
      exact ht
    change (quotLeftExactPairing adj (vTensor V a b)).ev =
      unitComp V (unitTensor V (eId V (QuotCat.of (Strictify.of a.to.as) : QuotCat adj))
        (unitTensor V (quotLeftExactPairing adj b).ev
          (eId V (QuotCat.of (Strictify.of (Strictify.leftDualList a.to.as)) : QuotCat adj))) ≫
        eHomCast V hq1 hq2) (quotLeftExactPairing adj a).ev ≫
      eHomCast V (congrArg₂ (vTensor V)
        (quot_vTensor_eq' adj a b) (quot_leftDual_vTensor_eq' adj a b).symm) rfl
    exact hLHS.trans (congrArg (· ≫ eHomCast V _ rfl) hRHS.symm)
  right_coev_vUnit := by
    change (quotRightExactPairing adj (vUnit V (QuotCat adj))).coev =
      (VExactPairing.unit V).coev ≫ eHomCast V rfl rfl
    rw [eHomCast_rfl, Category.comp_id, quotRightExactPairing_coev]
    rw [show (VExactPairing.unit V : VExactPairing V (vUnit V (QuotCat adj))
        (vUnit V (QuotCat adj))).coev =
      eId V (vUnit V (QuotCat adj)) ≫ eHomCast V rfl (vUnit_tensor V (vUnit V (QuotCat adj))).symm
        from rfl, ← ofTHom_id, ofTHom_comp_eHomCast]
    congr 1
    change η_ (𝟙_ (Strictify C)) ((𝟙_ (Strictify C))ᘁ) =
      eqToHom rfl ≫ 𝟙 (𝟙_ (Strictify C)) ≫ eqToHom _
    simp only [eqToHom_refl, Category.id_comp]
    rfl
  right_ev_vUnit := by
    change (quotRightExactPairing adj (vUnit V (QuotCat adj))).ev =
      (VExactPairing.unit V).ev ≫ eHomCast V rfl rfl
    rw [eHomCast_rfl, Category.comp_id, quotRightExactPairing_ev]
    rw [show (VExactPairing.unit V : VExactPairing V (vUnit V (QuotCat adj))
        (vUnit V (QuotCat adj))).ev =
      eId V (vUnit V (QuotCat adj)) ≫ eHomCast V (vUnit_tensor V (vUnit V (QuotCat adj))).symm rfl
        from rfl, ← ofTHom_id, ofTHom_comp_eHomCast]
    congr 1
    change ε_ (𝟙_ (Strictify C)) ((𝟙_ (Strictify C))ᘁ) =
      eqToHom _ ≫ 𝟙 (𝟙_ (Strictify C)) ≫ eqToHom rfl
    simp only [eqToHom_refl, Category.comp_id]
    rfl
  right_coev_vTensor a b := by
    have hc := (strictify_exactPairingRightDualList_append a.to.as b.to.as).1
    have hten1 : unitTensor V
          (eId V (QuotCat.of (Strictify.of a.to.as) : QuotCat adj))
          (ofTHom adj (a := QuotCat.of (𝟙_ (Strictify C)))
            (b := QuotCat.of (Strictify.of b.to.as ⊗
              Strictify.of (Strictify.rightDualList b.to.as)))
            (Strictify.exactPairingRightDualList b.to.as).coevaluation') =
        ofTHom adj (a := QuotCat.of (Strictify.of a.to.as ⊗ 𝟙_ (Strictify C)))
          (b := QuotCat.of (Strictify.of a.to.as ⊗ (Strictify.of b.to.as ⊗
            Strictify.of (Strictify.rightDualList b.to.as))))
          (𝟙 (Strictify.of a.to.as) ⊗ₘ
            (Strictify.exactPairingRightDualList b.to.as).coevaluation') := by
      rw [← ofTHom_id adj (QuotCat.of (Strictify.of a.to.as))]
      exact (ofTHom_tensor adj (𝟙 (Strictify.of a.to.as))
        (Strictify.exactPairingRightDualList b.to.as).coevaluation').symm
    have hten2 : unitTensor V
          (ofTHom adj (a := QuotCat.of (Strictify.of a.to.as ⊗ 𝟙_ (Strictify C)))
            (b := QuotCat.of (Strictify.of a.to.as ⊗ (Strictify.of b.to.as ⊗
              Strictify.of (Strictify.rightDualList b.to.as))))
            (𝟙 (Strictify.of a.to.as) ⊗ₘ
              (Strictify.exactPairingRightDualList b.to.as).coevaluation'))
          (eId V (QuotCat.of (Strictify.of (Strictify.rightDualList a.to.as)) : QuotCat adj)) =
        ofTHom adj (a := QuotCat.of ((Strictify.of a.to.as ⊗ 𝟙_ (Strictify C)) ⊗
            Strictify.of (Strictify.rightDualList a.to.as)))
          (b := QuotCat.of ((Strictify.of a.to.as ⊗ (Strictify.of b.to.as ⊗
            Strictify.of (Strictify.rightDualList b.to.as))) ⊗
            Strictify.of (Strictify.rightDualList a.to.as)))
          ((𝟙 (Strictify.of a.to.as) ⊗ₘ
            (Strictify.exactPairingRightDualList b.to.as).coevaluation') ⊗ₘ
            𝟙 (Strictify.of (Strictify.rightDualList a.to.as))) := by
      rw [← ofTHom_id adj (QuotCat.of (Strictify.of (Strictify.rightDualList a.to.as)))]
      exact (ofTHom_tensor adj
        (𝟙 (Strictify.of a.to.as) ⊗ₘ
          (Strictify.exactPairingRightDualList b.to.as).coevaluation')
        (𝟙 (Strictify.of (Strictify.rightDualList a.to.as)))).symm
    have hq1 : (QuotCat.of ((Strictify.of a.to.as ⊗ 𝟙_ (Strictify C)) ⊗
            Strictify.of (Strictify.rightDualList a.to.as)) : QuotCat adj) =
          QuotCat.of (Strictify.of a.to.as ⊗ Strictify.of (Strictify.rightDualList a.to.as)) :=
        QuotCat.ext (Strictify.ext (by simp [IsStrictMonoidal.tensorObj_tensorUnit]))
    have hq2 : (QuotCat.of ((Strictify.of a.to.as ⊗ (Strictify.of b.to.as ⊗
            Strictify.of (Strictify.rightDualList b.to.as))) ⊗
            Strictify.of (Strictify.rightDualList a.to.as)) : QuotCat adj) =
          QuotCat.of ((Strictify.of a.to.as ⊗ Strictify.of b.to.as) ⊗
            (Strictify.of (Strictify.rightDualList b.to.as) ⊗
              Strictify.of (Strictify.rightDualList a.to.as))) :=
        QuotCat.ext (Strictify.ext (by simp [IsStrictMonoidal.tensorObj_assoc]))
    have ht : unitComp V (ofTHom adj (a := QuotCat.of (𝟙_ (Strictify C)))
          (b := QuotCat.of (Strictify.of a.to.as ⊗
            Strictify.of (Strictify.rightDualList a.to.as)))
          (Strictify.exactPairingRightDualList a.to.as).coevaluation')
        (unitTensor V (unitTensor V
          (eId V (QuotCat.of (Strictify.of a.to.as) : QuotCat adj))
          (ofTHom adj (a := QuotCat.of (𝟙_ (Strictify C)))
            (b := QuotCat.of (Strictify.of b.to.as ⊗
              Strictify.of (Strictify.rightDualList b.to.as)))
            (Strictify.exactPairingRightDualList b.to.as).coevaluation'))
          (eId V (QuotCat.of (Strictify.of (Strictify.rightDualList a.to.as)) : QuotCat adj)) ≫
          eHomCast V hq1 hq2) =
      ofTHom adj (a := QuotCat.of (𝟙_ (Strictify C)))
        (b := QuotCat.of ((Strictify.of a.to.as ⊗ Strictify.of b.to.as) ⊗
          (Strictify.of (Strictify.rightDualList b.to.as) ⊗
            Strictify.of (Strictify.rightDualList a.to.as))))
        (@ExactPairing.tensor (Strictify C) _ _
          (Strictify.of a.to.as) (Strictify.of b.to.as)
          (Strictify.of (Strictify.rightDualList a.to.as))
          (Strictify.of (Strictify.rightDualList b.to.as))
          (Strictify.exactPairingRightDualList a.to.as)
          (Strictify.exactPairingRightDualList b.to.as)).coevaluation' := by
      have hten12 := (unitTensor_congr_left (eId V
        (QuotCat.of (Strictify.of (Strictify.rightDualList a.to.as)) : QuotCat adj))
        hten1).trans hten2
      have hright := (eHomCast_comp_congr_left hq1 hq2 hten12).trans
        (ofTHom_comp_eHomCast adj hq1 hq2
          ((𝟙 (Strictify.of a.to.as) ⊗ₘ
            (Strictify.exactPairingRightDualList b.to.as).coevaluation') ⊗ₘ
            𝟙 (Strictify.of (Strictify.rightDualList a.to.as))))
      refine (unitComp_congr_right (ofTHom adj (a := QuotCat.of (𝟙_ (Strictify C)))
        (b := QuotCat.of (Strictify.of a.to.as ⊗ Strictify.of (Strictify.rightDualList a.to.as)))
        (Strictify.exactPairingRightDualList a.to.as).coevaluation') hright).trans
        ((ofTHom_comp adj _ _).symm.trans ?_)
      congr 1
      exact strict_exactPairing_tensor_coev _ _ _ _
    let c₀ : QuotCat adj := QuotCat.of (Strictify.of (a.to.as ++ b.to.as))
    let qR : QuotCat adj := QuotCat.of ((Strictify.of a.to.as ⊗ Strictify.of b.to.as) ⊗
      (Strictify.of (Strictify.rightDualList b.to.as) ⊗
        Strictify.of (Strictify.rightDualList a.to.as)))
    have hqR : qR = QuotCat.of (c₀.to ⊗ (c₀.to)ᘁ) :=
      QuotCat.ext (congrArg₂ (· ⊗ ·) rfl (strictify_rightDualList_append a.to.as b.to.as).symm)
    have hLHS := quotRight_coev_eq_cast adj (quot_vTensor_eq' adj a b).symm hqR hc rfl
      (congrArg₂ (vTensor V) (quot_vTensor_eq' adj a b) (quot_rightDual_vTensor_eq' adj a b).symm)
    have hRHS : unitComp V (quotRightExactPairing adj a).coev
          (unitTensor V (unitTensor V (eId V (QuotCat.of (Strictify.of a.to.as) : QuotCat adj))
              (quotRightExactPairing adj b).coev)
            (eId V (QuotCat.of (Strictify.of (Strictify.rightDualList a.to.as)) : QuotCat adj)) ≫
            eHomCast V hq1 hq2) =
        ofTHom adj (a := QuotCat.of (𝟙_ (Strictify C))) (b := qR)
          (@ExactPairing.tensor (Strictify C) _ _
            (Strictify.of a.to.as) (Strictify.of b.to.as)
            (Strictify.of (Strictify.rightDualList a.to.as))
            (Strictify.of (Strictify.rightDualList b.to.as))
            (Strictify.exactPairingRightDualList a.to.as)
            (Strictify.exactPairingRightDualList b.to.as)).coevaluation' := by
      rw [quotRightExactPairing_coev, quotRightExactPairing_coev]
      exact ht
    change (quotRightExactPairing adj (vTensor V a b)).coev =
      unitComp V (quotRightExactPairing adj a).coev
        (unitTensor V (unitTensor V (eId V (QuotCat.of (Strictify.of a.to.as) : QuotCat adj))
            (quotRightExactPairing adj b).coev)
          (eId V (QuotCat.of (Strictify.of (Strictify.rightDualList a.to.as)) : QuotCat adj)) ≫
          eHomCast V hq1 hq2) ≫
      eHomCast V rfl (congrArg₂ (vTensor V)
        (quot_vTensor_eq' adj a b) (quot_rightDual_vTensor_eq' adj a b).symm)
    exact hLHS.trans (congrArg (· ≫ eHomCast V rfl _) hRHS.symm)
  right_ev_vTensor a b := by
    have he := (strictify_exactPairingRightDualList_append a.to.as b.to.as).2
    have hten1 : unitTensor V
          (ofTHom adj (a := QuotCat.of (Strictify.of (Strictify.rightDualList a.to.as) ⊗
              Strictify.of a.to.as))
            (b := QuotCat.of (𝟙_ (Strictify C)))
            (Strictify.exactPairingRightDualList a.to.as).evaluation')
          (eId V (QuotCat.of (Strictify.of b.to.as) : QuotCat adj)) =
        ofTHom adj (a := QuotCat.of ((Strictify.of (Strictify.rightDualList a.to.as) ⊗
            Strictify.of a.to.as) ⊗ Strictify.of b.to.as))
          (b := QuotCat.of (𝟙_ (Strictify C) ⊗ Strictify.of b.to.as))
          ((Strictify.exactPairingRightDualList a.to.as).evaluation' ⊗ₘ
            𝟙 (Strictify.of b.to.as)) := by
      rw [← ofTHom_id adj (QuotCat.of (Strictify.of b.to.as))]
      exact (ofTHom_tensor adj (Strictify.exactPairingRightDualList a.to.as).evaluation'
        (𝟙 (Strictify.of b.to.as))).symm
    have hten2 : unitTensor V
          (eId V (QuotCat.of (Strictify.of (Strictify.rightDualList b.to.as)) : QuotCat adj))
          (ofTHom adj (a := QuotCat.of ((Strictify.of (Strictify.rightDualList a.to.as) ⊗
              Strictify.of a.to.as) ⊗ Strictify.of b.to.as))
            (b := QuotCat.of (𝟙_ (Strictify C) ⊗ Strictify.of b.to.as))
            ((Strictify.exactPairingRightDualList a.to.as).evaluation' ⊗ₘ
              𝟙 (Strictify.of b.to.as))) =
        ofTHom adj (a := QuotCat.of (Strictify.of (Strictify.rightDualList b.to.as) ⊗
            ((Strictify.of (Strictify.rightDualList a.to.as) ⊗ Strictify.of a.to.as) ⊗
              Strictify.of b.to.as)))
          (b := QuotCat.of (Strictify.of (Strictify.rightDualList b.to.as) ⊗
            (𝟙_ (Strictify C) ⊗ Strictify.of b.to.as)))
          (𝟙 (Strictify.of (Strictify.rightDualList b.to.as)) ⊗ₘ
            ((Strictify.exactPairingRightDualList a.to.as).evaluation' ⊗ₘ
              𝟙 (Strictify.of b.to.as))) := by
      rw [← ofTHom_id adj (QuotCat.of (Strictify.of (Strictify.rightDualList b.to.as)))]
      exact (ofTHom_tensor adj (𝟙 (Strictify.of (Strictify.rightDualList b.to.as)))
        ((Strictify.exactPairingRightDualList a.to.as).evaluation' ⊗ₘ
          𝟙 (Strictify.of b.to.as))).symm
    have hq1 : (QuotCat.of (Strictify.of (Strictify.rightDualList b.to.as) ⊗
            ((Strictify.of (Strictify.rightDualList a.to.as) ⊗ Strictify.of a.to.as) ⊗
              Strictify.of b.to.as)) : QuotCat adj) =
          QuotCat.of ((Strictify.of (Strictify.rightDualList b.to.as) ⊗
            Strictify.of (Strictify.rightDualList a.to.as)) ⊗
            (Strictify.of a.to.as ⊗ Strictify.of b.to.as)) :=
        QuotCat.ext (Strictify.ext (by simp [IsStrictMonoidal.tensorObj_assoc]))
    have hq2 : (QuotCat.of (Strictify.of (Strictify.rightDualList b.to.as) ⊗
            (𝟙_ (Strictify C) ⊗ Strictify.of b.to.as)) : QuotCat adj) =
          QuotCat.of (Strictify.of (Strictify.rightDualList b.to.as) ⊗ Strictify.of b.to.as) :=
        QuotCat.ext (Strictify.ext (by simp [IsStrictMonoidal.tensorUnit_tensorObj]))
    have ht : unitComp V (unitTensor V
          (eId V (QuotCat.of (Strictify.of (Strictify.rightDualList b.to.as)) : QuotCat adj))
          (unitTensor V
            (ofTHom adj (a := QuotCat.of (Strictify.of (Strictify.rightDualList a.to.as) ⊗
                Strictify.of a.to.as))
              (b := QuotCat.of (𝟙_ (Strictify C)))
              (Strictify.exactPairingRightDualList a.to.as).evaluation')
            (eId V (QuotCat.of (Strictify.of b.to.as) : QuotCat adj))) ≫
            eHomCast V hq1 hq2)
        (ofTHom adj (a := QuotCat.of (Strictify.of (Strictify.rightDualList b.to.as) ⊗
            Strictify.of b.to.as))
          (b := QuotCat.of (𝟙_ (Strictify C)))
          (Strictify.exactPairingRightDualList b.to.as).evaluation') =
      ofTHom adj (a := QuotCat.of ((Strictify.of (Strictify.rightDualList b.to.as) ⊗
          Strictify.of (Strictify.rightDualList a.to.as)) ⊗
          (Strictify.of a.to.as ⊗ Strictify.of b.to.as)))
        (b := QuotCat.of (𝟙_ (Strictify C)))
        (@ExactPairing.tensor (Strictify C) _ _
          (Strictify.of a.to.as) (Strictify.of b.to.as)
          (Strictify.of (Strictify.rightDualList a.to.as))
          (Strictify.of (Strictify.rightDualList b.to.as))
          (Strictify.exactPairingRightDualList a.to.as)
          (Strictify.exactPairingRightDualList b.to.as)).evaluation' := by
      have hten12 := (unitTensor_congr_right (eId V
        (QuotCat.of (Strictify.of (Strictify.rightDualList b.to.as)) : QuotCat adj)) hten1).trans
        hten2
      have hleft := (eHomCast_comp_congr_left hq1 hq2 hten12).trans
        (ofTHom_comp_eHomCast adj hq1 hq2
          (𝟙 (Strictify.of (Strictify.rightDualList b.to.as)) ⊗ₘ
            ((Strictify.exactPairingRightDualList a.to.as).evaluation' ⊗ₘ
              𝟙 (Strictify.of b.to.as))))
      refine (unitComp_congr_left (ofTHom adj
        (a := QuotCat.of (Strictify.of (Strictify.rightDualList b.to.as) ⊗ Strictify.of b.to.as))
        (b := QuotCat.of (𝟙_ (Strictify C)))
        (Strictify.exactPairingRightDualList b.to.as).evaluation') hleft).trans
        ((ofTHom_comp adj _ _).symm.trans ?_)
      congr 1
      exact strict_exactPairing_tensor_ev _ _ _ _
    let c₀ : QuotCat adj := QuotCat.of (Strictify.of (a.to.as ++ b.to.as))
    let qR : QuotCat adj := QuotCat.of ((Strictify.of (Strictify.rightDualList b.to.as) ⊗
      Strictify.of (Strictify.rightDualList a.to.as)) ⊗
      (Strictify.of a.to.as ⊗ Strictify.of b.to.as))
    have hqR : qR = QuotCat.of ((c₀.to)ᘁ ⊗ c₀.to) :=
      QuotCat.ext (congrArg₂ (· ⊗ ·) (strictify_rightDualList_append a.to.as b.to.as).symm rfl)
    have hLHS := quotRight_ev_eq_cast adj (quot_vTensor_eq' adj a b).symm hqR he.symm
      (congrArg₂ (vTensor V) (quot_rightDual_vTensor_eq' adj a b).symm (quot_vTensor_eq' adj a b))
      rfl
    have hRHS : unitComp V (unitTensor V
          (eId V (QuotCat.of (Strictify.of (Strictify.rightDualList b.to.as)) : QuotCat adj))
          (unitTensor V (quotRightExactPairing adj a).ev
            (eId V (QuotCat.of (Strictify.of b.to.as) : QuotCat adj))) ≫
          eHomCast V hq1 hq2) (quotRightExactPairing adj b).ev =
        ofTHom adj (a := qR) (b := QuotCat.of (𝟙_ (Strictify C)))
          (@ExactPairing.tensor (Strictify C) _ _
            (Strictify.of a.to.as) (Strictify.of b.to.as)
            (Strictify.of (Strictify.rightDualList a.to.as))
            (Strictify.of (Strictify.rightDualList b.to.as))
            (Strictify.exactPairingRightDualList a.to.as)
            (Strictify.exactPairingRightDualList b.to.as)).evaluation' := by
      rw [quotRightExactPairing_ev, quotRightExactPairing_ev]
      exact ht
    change (quotRightExactPairing adj (vTensor V a b)).ev =
      unitComp V (unitTensor V
        (eId V (QuotCat.of (Strictify.of (Strictify.rightDualList b.to.as)) : QuotCat adj))
        (unitTensor V (quotRightExactPairing adj a).ev
          (eId V (QuotCat.of (Strictify.of b.to.as) : QuotCat adj))) ≫
        eHomCast V hq1 hq2) (quotRightExactPairing adj b).ev ≫
      eHomCast V (congrArg₂ (vTensor V)
        (quot_rightDual_vTensor_eq' adj a b).symm (quot_vTensor_eq' adj a b)) rfl
    exact hLHS.trans (congrArg (· ≫ eHomCast V _ rfl) hRHS.symm) }

end StrictFGModuleCat

/-! ### 3. Full Theorem 1.1 / Proposition 6.12 Non-Vacuity Witness -/

section MainTheoremWitness

/-- For any symmetric monoidal category `T`, the canonical braided strong monoidal functor
`T ⥤ RevCenter T` lifting `𝟭 T`. -/
noncomputable def identityCenterFunctor (T : Type*) [Category T] [MonoidalCategory T]
    [SymmetricCategory T] : T ⥤ RevCenter T :=
  Center.ofBraided T ⋙ RevCenter.ofCenterFunctor T

/-- Strong monoidal structure on `RevCenter.ofCenterFunctor T`. -/
noncomputable scoped instance instMonoidalRevCenterOfCenter (T : Type*) [Category T]
    [MonoidalCategory T] : (RevCenter.ofCenterFunctor T).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ (RevCenter T))
      μIso := fun X Y ↦ Iso.refl (RevCenter.of X ⊗ RevCenter.of Y)
      μIso_hom_natural_left := fun _ _ ↦ by
        apply RevCenter.ext; simp
      μIso_hom_natural_right := fun _ _ ↦ by
        apply RevCenter.ext; simp
      associativity := fun _ _ _ ↦ by
        apply RevCenter.ext; simp
      left_unitality := fun _ ↦ by
        apply RevCenter.ext; simp
      right_unitality := fun _ ↦ by
        apply RevCenter.ext; simp }

/-- Oplax monoidal structure on `identityCenterFunctor T`. -/
noncomputable scoped instance instOplaxMonoidalIdentityCenterFunctor (T : Type*) [Category T]
    [MonoidalCategory T] [SymmetricCategory T] : (identityCenterFunctor T).OplaxMonoidal :=
  @Functor.Monoidal.toOplaxMonoidal _ _ _ _ _ _ (identityCenterFunctor T)
    (inferInstanceAs ((Center.ofBraided T ⋙ RevCenter.ofCenterFunctor T).Monoidal))

private lemma identityCenterFunctor_δ_f (T : Type*) [Category T] [MonoidalCategory T]
    [SymmetricCategory T] (A B : T) :
    (Functor.OplaxMonoidal.δ (identityCenterFunctor T) A B).toHom.f = 𝟙 (A ⊗ B) := by
  change ((Functor.OplaxMonoidal.comp (Center.ofBraided T)
    (RevCenter.ofCenterFunctor T)).δ A B).toHom.f = 𝟙 (A ⊗ B)
  rw [Functor.OplaxMonoidal.comp_δ, RevCenter.comp_toHom, Center.comp_f,
    RevCenter.ofCenterFunctor_map]
  exact Category.id_comp _

private lemma identityCenterFunctor_η_f (T : Type*) [Category T] [MonoidalCategory T]
    [SymmetricCategory T] :
    (Functor.OplaxMonoidal.η (identityCenterFunctor T)).toHom.f = 𝟙 (𝟙_ T) := by
  change ((Functor.OplaxMonoidal.comp (Center.ofBraided T)
    (RevCenter.ofCenterFunctor T)).η).toHom.f = 𝟙 (𝟙_ T)
  rw [Functor.OplaxMonoidal.comp_η, RevCenter.comp_toHom, Center.comp_f,
    RevCenter.ofCenterFunctor_map]
  exact Category.id_comp _

/-- Braided oplax monoidal instance for `identityCenterFunctor T`. -/
noncomputable scoped instance instOplaxBraidedIdentityCenterFunctor (T : Type*) [Category T]
    [MonoidalCategory T] [SymmetricCategory T] : (identityCenterFunctor T).OplaxBraided where
  braided X Y := by
    apply RevCenter.ext; apply Center.ext _ _
    have hL : ((identityCenterFunctor T).map (β_ X Y).hom ≫
        Functor.OplaxMonoidal.δ (identityCenterFunctor T) Y X).toHom.f = (β_ X Y).hom := by
      rw [RevCenter.comp_toHom, Center.comp_f]
      change (β_ X Y).hom ≫ (Functor.OplaxMonoidal.δ (identityCenterFunctor T) Y X).toHom.f =
        (β_ X Y).hom
      rw [identityCenterFunctor_δ_f]
      exact Category.comp_id _
    have hR : (Functor.OplaxMonoidal.δ (identityCenterFunctor T) X Y ≫
        (β_ ((identityCenterFunctor T).obj X) ((identityCenterFunctor T).obj Y)).hom).toHom.f =
        (β_ Y X).inv := by
      rw [RevCenter.comp_toHom, Center.comp_f, identityCenterFunctor_δ_f]
      refine (Category.id_comp _).trans ?_
      change ((β_ ((Center.ofBraided T).obj Y) ((Center.ofBraided T).obj X)).inv).f = (β_ Y X).inv
      exact Center.braiding_inv_f ((Center.ofBraided T).obj Y) ((Center.ofBraided T).obj X)
    exact hL.trans ((SymmetricCategory.braiding_swap_eq_inv_braiding Y X).trans hR.symm)

private lemma isIso_identityCenterFunctor_η (T : Type*) [Category T] [MonoidalCategory T]
    [SymmetricCategory T] :
    IsIso (Functor.OplaxMonoidal.η (identityCenterFunctor T)) := by
  refine ⟨⟨⟨𝟙 (𝟙_ T), fun U ↦ by
      change (𝟙 (𝟙_ T) ▷ U) ≫ (β_ (𝟙_ T) U).hom = ((λ_ U).hom ≫ (ρ_ U).inv) ≫ (U ◁ 𝟙 (𝟙_ T))
      simp [braiding_tensorUnit_left]⟩, ?_, ?_⟩⟩
  · apply RevCenter.ext; apply Center.ext _ _
    rw [RevCenter.comp_toHom, Center.comp_f, identityCenterFunctor_η_f, RevCenter.id_toHom,
      Center.id_f]
    exact Category.id_comp _
  · apply RevCenter.ext; apply Center.ext _ _
    rw [RevCenter.comp_toHom, Center.comp_f, identityCenterFunctor_η_f, RevCenter.id_toHom,
      Center.id_f]
    exact Category.comp_id _

/-- Identity adjunction `forgetF (identityCenterFunctor T) ⊣ 𝟭 T`. -/
noncomputable def identityCenterAdj (T : Type*) [Category T] [MonoidalCategory T]
    [SymmetricCategory T] :
    forgetF (identityCenterFunctor T) ⊣ 𝟭 T :=
  Adjunction.mkOfUnitCounit
    { unit := 𝟙 (𝟭 T)
      counit := 𝟙 (𝟭 T)
      left_triangle := by
        ext x
        change 𝟙 x ≫ 𝟙 x ≫ 𝟙 x = 𝟙 x
        rw [Category.id_comp, Category.id_comp]
      right_triangle := by
        ext x
        exact (Category.id_comp _).trans (Category.comp_id _) }

private abbrev fgModQOne : FGModQ :=
  FGModuleCat.of ℚ ℚ

private def strictFGModQOne : StrictFGModQ :=
  Strictify.singleton fgModQOne

private lemma fgModQOne_zero_ne_id :
    (FGModuleCat.ofHom (0 : ℚ →ₗ[ℚ] ℚ) : fgModQOne ⟶ fgModQOne) ≠ 𝟙 fgModQOne := by
  intro h
  have h1 : ConcreteCategory.hom (FGModuleCat.ofHom (0 : ℚ →ₗ[ℚ] ℚ) : fgModQOne ⟶ fgModQOne)
      (1 : ℚ) = ConcreteCategory.hom (𝟙 fgModQOne : fgModQOne ⟶ fgModQOne) (1 : ℚ) :=
    DFunLike.congr_fun (congrArg ConcreteCategory.hom h) 1
  change (0 : ℚ) = (1 : ℚ) at h1
  norm_num at h1

private def strictFGModQOneZero : strictFGModQOne ⟶ strictFGModQOne :=
  show Strictify.eval [fgModQOne] ⟶ Strictify.eval [fgModQOne] from
    (ρ_ fgModQOne).hom ≫ FGModuleCat.ofHom (0 : ℚ →ₗ[ℚ] ℚ) ≫ (ρ_ fgModQOne).inv

private lemma strictFGModQOne_zero_ne_id :
    strictFGModQOneZero ≠ 𝟙 strictFGModQOne := by
  intro h
  have hconj := congrArg (fun φ : Strictify.eval [fgModQOne] ⟶ Strictify.eval [fgModQOne] ↦
    (ρ_ fgModQOne).inv ≫ φ ≫ (ρ_ fgModQOne).hom) h
  dsimp only [strictFGModQOneZero] at hconj
  have hid : (𝟙 strictFGModQOne : Strictify.eval [fgModQOne] ⟶ Strictify.eval [fgModQOne]) =
      𝟙 (Strictify.eval [fgModQOne]) := rfl
  have hL : (ρ_ fgModQOne).inv ≫ ((ρ_ fgModQOne).hom ≫ FGModuleCat.ofHom (0 : ℚ →ₗ[ℚ] ℚ) ≫
      (ρ_ fgModQOne).inv) ≫ (ρ_ fgModQOne).hom = FGModuleCat.ofHom (0 : ℚ →ₗ[ℚ] ℚ) := by
    rw [← Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hR : (ρ_ fgModQOne).inv ≫ 𝟙 (Strictify.eval [fgModQOne]) ≫ (ρ_ fgModQOne).hom =
      𝟙 fgModQOne := by
    change (ρ_ fgModQOne).inv ≫ 𝟙 (fgModQOne ⊗ 𝟙_ FGModQ) ≫ (ρ_ fgModQOne).hom = 𝟙 fgModQOne
    rw [Category.id_comp, Iso.inv_hom_id]
  rw [hid] at hconj
  exact fgModQOne_zero_ne_id (hL.symm.trans (hconj.trans hR))

/-- Unconditional intended-domain non-vacuity witness on `V = T = Strictify (FGModuleCat.{0} ℚ)`,
simultaneously inhabiting `VMonoidalCategory`, `RigidVMonoidal`, `StrictVDualPairings`,
`IsStrictMonoidal (ForgetEnrichment V C)`, `Functor.OplaxBraided FZ`,
`IsIso (Functor.OplaxMonoidal.η FZ)`, the composite trace adjunction
`quotLeftAdjoint adj ⊣ traceFunctor V C`, the equivalence `ForgetEnrichment V C ≌ T`,
non-subsingleton objects, and non-trivial morphisms. -/
theorem strictFGModQ_main_theorem_witness :
    let adj := identityCenterAdj StrictFGModQ
    let C := QuotCat adj
    Nonempty (VMonoidalCategory StrictFGModQ C) ∧
      Nonempty (RigidVMonoidal StrictFGModQ C) ∧
      Nonempty (StrictVDualPairings StrictFGModQ C) ∧
      (∀ X : ForgetEnrichment StrictFGModQ C, 𝟙_ (ForgetEnrichment StrictFGModQ C) ⊗ X = X) ∧
      IsIso (Functor.OplaxMonoidal.η (identityCenterFunctor StrictFGModQ)) ∧
      Nonempty (quotLeftAdjoint adj ⊣ traceFunctor StrictFGModQ C) ∧
      Nonempty (ForgetEnrichment StrictFGModQ C ≌ StrictFGModQ) ∧
      (∃ a b : C, a ≠ b) ∧
      (∃ (x y : ForgetEnrichment StrictFGModQ C) (f g : x ⟶ y), f ≠ g) := by
  dsimp only
  let adj := identityCenterAdj StrictFGModQ
  have hiso : IsIso (Functor.OplaxMonoidal.η (identityCenterFunctor StrictFGModQ)) :=
    isIso_identityCenterFunctor_η StrictFGModQ
  refine ⟨⟨inferInstance⟩, ⟨inferInstance⟩, ⟨quotStrictVDualPairings adj⟩,
    fun X ↦ IsStrictMonoidal.tensorUnit_tensorObj X,
    hiso, ⟨quotTraceAdjunction adj⟩, ⟨quotForgetEquiv adj⟩, ?_, ?_⟩
  · refine ⟨QuotCat.of (𝟙_ StrictFGModQ), QuotCat.of strictFGModQOne, ?_⟩
    intro h
    have hlen : (0 : ℕ) = 1 := congrArg (fun a : QuotCat adj ↦ a.to.as.length) h
    omega
  · let x : ForgetEnrichment StrictFGModQ (QuotCat adj) :=
      ForgetEnrichment.of StrictFGModQ (QuotCat.of strictFGModQOne)
    let f0 : x ⟶ x := (quotFromT adj).map strictFGModQOneZero
    refine ⟨x, x, f0, 𝟙 x, ?_⟩
    intro h
    have h0 := congrArg (quotToT adj).map h
    have hleft : (quotToT adj).map f0 = strictFGModQOneZero := by
      dsimp only [f0]
      rw [quotFromT_map, quotToT_map_homOf_ofTHom]
    rw [hleft, CategoryTheory.Functor.map_id] at h0
    exact strictFGModQOne_zero_ne_id h0

end MainTheoremWitness

/-! ### 4. Formal Unitality Counterexample (`erratum_unitality_counterexample`) -/

section UnitalityErratum

/-- Zero half-braiding on a zero object `z` whose left and right tensor products are zero. -/
noncomputable def zeroHalfBraiding {T : Type*} [Category T] [MonoidalCategory T]
    (z : T) (hzL : ∀ U : T, IsZero (z ⊗ U)) (hzR : ∀ U : T, IsZero (U ⊗ z)) :
    HalfBraiding z where
  β U :=
    { hom := (hzL U).to_ (U ⊗ z)
      inv := (hzL U).from_ (U ⊗ z)
      hom_inv_id := (hzL U).eq_of_src _ _
      inv_hom_id := (hzR U).eq_of_src _ _ }
  monoidal U U' := (hzL (U ⊗ U')).eq_of_src _ _
  naturality _ := (hzL _).eq_of_src _ _

/-- Zero object in `RevCenter T`. -/
noncomputable def zeroRevCenter {T : Type*} [Category T] [MonoidalCategory T]
    (z : T) (hzL : ∀ U : T, IsZero (z ⊗ U)) (hzR : ∀ U : T, IsZero (U ⊗ z)) :
    RevCenter T :=
  RevCenter.of ⟨z, zeroHalfBraiding z hzL hzR⟩

/-- Unique morphism out of `zeroRevCenter` in `RevCenter T`. -/
noncomputable def zeroRevCenterFrom {T : Type*} [Category T] [MonoidalCategory T]
    {z : T} (hz : IsZero z) {hzL : ∀ U : T, IsZero (z ⊗ U)} {hzR : ∀ U : T, IsZero (U ⊗ z)}
    (Y : RevCenter T) : zeroRevCenter z hzL hzR ⟶ Y :=
  ⟨⟨hz.to_ Y.toCenter.1, fun U ↦ (hzL U).eq_of_src _ _⟩⟩

/-- Uniqueness of morphisms out of `zeroRevCenter` in `RevCenter T`. -/
lemma zeroRevCenter_from_eq {T : Type*} [Category T] [MonoidalCategory T]
    {z : T} (hz : IsZero z) {hzL : ∀ U : T, IsZero (z ⊗ U)} {hzR : ∀ U : T, IsZero (U ⊗ z)}
    {Y : RevCenter T} (f g : zeroRevCenter z hzL hzR ⟶ Y) : f = g := by
  apply RevCenter.ext; apply Center.ext
  exact hz.eq_of_src _ _

/-- Constant-zero functor `V ⥤ RevCenter T` sending every object to `zeroRevCenter`. -/
noncomputable def zeroCenterFunctor (V : Type*) [Category V] {T : Type*} [Category T]
    [MonoidalCategory T] (z : T) (hz : IsZero z) (hzL : ∀ U : T, IsZero (z ⊗ U))
    (hzR : ∀ U : T, IsZero (U ⊗ z)) :
    V ⥤ RevCenter T where
  obj _ := zeroRevCenter z hzL hzR
  map _ := zeroRevCenterFrom hz _
  map_id _ := zeroRevCenter_from_eq hz _ _
  map_comp _ _ := zeroRevCenter_from_eq hz _ _

/-- Object formula for `zeroCenterFunctor`. -/
lemma zeroCenterFunctor_obj_eq {V : Type*} [Category V] {T : Type*} [Category T]
    [MonoidalCategory T] (z : T) (hz : IsZero z) (hzL : ∀ U : T, IsZero (z ⊗ U))
    (hzR : ∀ U : T, IsZero (U ⊗ z)) (X : V) :
    (zeroCenterFunctor V z hz hzL hzR).obj X = zeroRevCenter z hzL hzR := by rfl

/-- Uniqueness of morphisms out of `(zeroCenterFunctor ...).obj X`. -/
lemma zeroCenterFunctor_from_eq {V : Type*} [Category V] {T : Type*} [Category T]
    [MonoidalCategory T] {z : T} (hz : IsZero z) {hzL : ∀ U : T, IsZero (z ⊗ U)}
    {hzR : ∀ U : T, IsZero (U ⊗ z)} {X : V} {Y : RevCenter T}
    (f g : (zeroCenterFunctor V z hz hzL hzR).obj X ⟶ Y) :
    f = g :=
  zeroRevCenter_from_eq hz f g

/-- Oplax monoidal structure (`η = 0`, `δ = 0`) on `zeroCenterFunctor`. -/
noncomputable scoped instance instOplaxMonoidalZeroCenterFunctor (V : Type*) [Category V]
    [MonoidalCategory V] {T : Type*} [Category T] [MonoidalCategory T]
    (z : T) (hz : IsZero z) (hzL : ∀ U : T, IsZero (z ⊗ U)) (hzR : ∀ U : T, IsZero (U ⊗ z)) :
    (zeroCenterFunctor V z hz hzL hzR).OplaxMonoidal :=
  let η₀ : (zeroCenterFunctor V z hz hzL hzR).obj (𝟙_ V) ⟶ 𝟙_ (RevCenter T) :=
    eqToHom (zeroCenterFunctor_obj_eq z hz hzL hzR (𝟙_ V)) ≫
      zeroRevCenterFrom hz (𝟙_ (RevCenter T))
  let δ₀ : ∀ X Y : V, (zeroCenterFunctor V z hz hzL hzR).obj (X ⊗ Y) ⟶
      (zeroCenterFunctor V z hz hzL hzR).obj X ⊗ (zeroCenterFunctor V z hz hzL hzR).obj Y :=
    fun X Y ↦ eqToHom (zeroCenterFunctor_obj_eq z hz hzL hzR (X ⊗ Y)) ≫
      zeroRevCenterFrom hz _
  { η := η₀
    δ := δ₀
    δ_natural_left := fun _ _ ↦ zeroCenterFunctor_from_eq hz _ _
    δ_natural_right := fun _ _ ↦ zeroCenterFunctor_from_eq hz _ _
    oplax_associativity := fun _ _ _ ↦ zeroCenterFunctor_from_eq hz _ _
    oplax_left_unitality := fun _ ↦ zeroCenterFunctor_from_eq hz _ _
    oplax_right_unitality := fun _ ↦ zeroCenterFunctor_from_eq hz _ _ }

/-- Braided oplax monoidal structure (`η = 0`, `δ = 0`) on `zeroCenterFunctor`. -/
noncomputable scoped instance instOplaxBraidedZeroCenterFunctor (V : Type*) [Category V]
    [MonoidalCategory V] [BraidedCategory V] {T : Type*} [Category T] [MonoidalCategory T]
    (z : T) (hz : IsZero z) (hzL : ∀ U : T, IsZero (z ⊗ U)) (hzR : ∀ U : T, IsZero (U ⊗ z)) :
    (zeroCenterFunctor V z hz hzL hzR).OplaxBraided where
  braided _ _ := by
    dsimp only [zeroCenterFunctor]; exact zeroRevCenter_from_eq hz _ _

/-- Constant-zero right adjoint `T ⥤ V` sending every object of `T` to a zero object `zV : V`. -/
noncomputable def zeroRightFunctor {V : Type*} [Category V] (zV : V) (hzV : IsZero zV)
    (T : Type*) [Category T] : T ⥤ V where
  obj _ := zV
  map _ := hzV.to_ zV
  map_id _ := hzV.eq_of_src _ _
  map_comp _ _ := hzV.eq_of_src _ _

/-- Adjunction `forgetF (zeroCenterFunctor ...) ⊣ zeroRightFunctor zV hzV T` between the
constant-zero functors. -/
noncomputable def zeroCenterAdj (V : Type*) [Category V]
    (zV : V) (hzV : IsZero zV) {T : Type*} [Category T] [MonoidalCategory T]
    (zT : T) (hzT : IsZero zT) (hzL : ∀ U : T, IsZero (zT ⊗ U)) (hzR : ∀ U : T, IsZero (U ⊗ zT)) :
    forgetF (zeroCenterFunctor V zT hzT hzL hzR) ⊣ zeroRightFunctor zV hzV T :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun _ ↦ hzV.from_ _
          naturality := fun _ _ _ ↦ hzV.eq_of_tgt _ _ }
      counit :=
        { app := fun _ ↦ hzT.to_ _
          naturality := fun _ _ _ ↦ hzT.eq_of_src _ _ }
      left_triangle := by ext; exact hzT.eq_of_src _ _
      right_triangle := by ext; exact hzV.eq_of_src _ _ }

private lemma forgetEnrichment_quotCat_zero_hom_subsingleton
    {V : Type*} [Category V] [MonoidalCategory V]
    {zV : V} (hzV : IsZero zV) {T : Type*} [Category T] [MonoidalCategory T] [RigidCategory T]
    {zT : T} (hzT : IsZero zT) {hzL : ∀ U : T, IsZero (zT ⊗ U)}
    {hzR : ∀ U : T, IsZero (U ⊗ zT)}
    (X Y : ForgetEnrichment V (QuotCat (zeroCenterAdj V zV hzV zT hzT hzL hzR))) :
    Subsingleton (X ⟶ Y) := by
  refine ⟨fun f g ↦ ?_⟩
  rw [← ForgetEnrichment.homOf_homTo V f, ← ForgetEnrichment.homOf_homTo V g]
  exact congrArg (ForgetEnrichment.homOf V) (hzV.eq_of_tgt _ _)

private theorem not_nonempty_forgetEnrichment_quotCat_zero_equiv
    {V : Type*} [Category V] [MonoidalCategory V]
    {zV : V} (hzV : IsZero zV) {T : Type*} [Category T] [MonoidalCategory T] [RigidCategory T]
    {zT : T} (hzT : IsZero zT) {hzL : ∀ U : T, IsZero (zT ⊗ U)}
    {hzR : ∀ U : T, IsZero (U ⊗ zT)}
    (x₁ : T) {f g : x₁ ⟶ x₁} (hfg : f ≠ g) :
    ¬ Nonempty (ForgetEnrichment V (QuotCat (zeroCenterAdj V zV hzV zT hzT hzL hzR)) ≌ T) := by
  rintro ⟨e⟩
  let u : ForgetEnrichment V (QuotCat (zeroCenterAdj V zV hzV zT hzT hzL hzR)) := e.inverse.obj x₁
  have hsub := forgetEnrichment_quotCat_zero_hom_subsingleton hzV hzT (hzL := hzL) (hzR := hzR) u u
  have hff : e.functor.Full := e.fullyFaithfulFunctor.full
  obtain ⟨f', hf'⟩ := hff.map_surjective (e.counitIso.hom.app x₁ ≫ f ≫ e.counitIso.inv.app x₁)
  obtain ⟨g', hg'⟩ := hff.map_surjective (e.counitIso.hom.app x₁ ≫ g ≫ e.counitIso.inv.app x₁)
  have heq : f' = g' := hsub.elim f' g'
  have hmap := (congrArg e.functor.map heq).trans hg'
  rw [hf'] at hmap
  have hconj := congrArg (fun m ↦ e.counitIso.inv.app x₁ ≫ m ≫ e.counitIso.hom.app x₁) hmap
  simp only [Functor.id_obj, Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app,
    Category.comp_id] at hconj
  exact hfg hconj

/-- Zero object `FGModuleCat.of ℚ PUnit` in `FGModQ`. -/
abbrev fgModQZero : FGModQ :=
  FGModuleCat.of ℚ PUnit

/-- `fgModQZero` is a zero object of `FGModQ`. -/
lemma fgModQZero_isZero : IsZero fgModQZero where
  unique_to Y :=
    ⟨⟨FGModuleCat.ofHom (0 : PUnit →ₗ[ℚ] Y)⟩,
      fun f ↦ FGModuleCat.hom_ext (LinearMap.ext fun x ↦ by
        cases x
        change ConcreteCategory.hom f.hom PUnit.unit = (0 : PUnit →ₗ[ℚ] Y) PUnit.unit
        exact map_zero (ConcreteCategory.hom f.hom))⟩
  unique_from X :=
    ⟨⟨FGModuleCat.ofHom (0 : X →ₗ[ℚ] PUnit)⟩,
      fun f ↦ FGModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)⟩

/-- Left tensoring with `fgModQZero` is a zero object in `FGModQ`. -/
lemma fgModQZero_tensorLeft_isZero (U : FGModQ) : IsZero (fgModQZero ⊗ U) where
  unique_to Y :=
    ⟨⟨FGModuleCat.ofHom (0 : (fgModQZero ⊗ U : FGModQ) →ₗ[ℚ] Y)⟩,
      fun f ↦ FGModuleCat.hom_ext (LinearMap.ext fun t ↦ by
        change ConcreteCategory.hom f.hom t = (0 : TensorProduct ℚ PUnit U →ₗ[ℚ] Y) t
        induction t using TensorProduct.inductionOn with
        | tmul x y =>
          cases x
          change ConcreteCategory.hom f.hom ((0 : PUnit) ⊗ₜ[ℚ] y) = 0
          rw [TensorProduct.zero_tmul]
          exact map_zero (ConcreteCategory.hom f.hom)
        | add a b ha hb =>
          exact (map_add (ConcreteCategory.hom f.hom) a b).trans
            ((congrArg₂ (· + ·) ha hb).trans (zero_add 0)))⟩
  unique_from X :=
    ⟨⟨FGModuleCat.ofHom (0 : X →ₗ[ℚ] (fgModQZero ⊗ U : FGModQ))⟩,
      fun f ↦ FGModuleCat.hom_ext (LinearMap.ext fun x ↦ by
        have hz : ∀ t : TensorProduct ℚ PUnit U, t = 0 := fun t ↦ by
          induction t using TensorProduct.inductionOn with
          | tmul p u =>
            cases p
            exact TensorProduct.zero_tmul (R := ℚ) (M := PUnit) (N := U) u
          | add a b ha hb =>
            rw [ha, hb, add_zero]
        exact (hz (ConcreteCategory.hom f.hom x)).trans (hz _).symm)⟩

/-- Right tensoring with `fgModQZero` is a zero object in `FGModQ`. -/
lemma fgModQZero_tensorRight_isZero (U : FGModQ) : IsZero (U ⊗ fgModQZero) :=
  (fgModQZero_tensorLeft_isZero U).of_iso (β_ U fgModQZero)

private lemma isZero_of_fullyFaithful {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) [F.Full] [F.Faithful] {X : C} (hX : IsZero (F.obj X)) : IsZero X where
  unique_to Y :=
    let ⟨_⟩ := hX.unique_to (F.obj Y)
    ⟨(Functor.FullyFaithful.ofFullyFaithful F).homEquiv.unique⟩
  unique_from Z :=
    let ⟨_⟩ := hX.unique_from (F.obj Z)
    ⟨(Functor.FullyFaithful.ofFullyFaithful F).homEquiv.unique⟩

/-- Zero object `Strictify.singleton fgModQZero` in `StrictFGModQ`. -/
def strictFGModQZero : StrictFGModQ :=
  Strictify.singleton fgModQZero

/-- `strictFGModQZero` is a zero object of `StrictFGModQ`. -/
lemma strictFGModQZero_isZero : IsZero strictFGModQZero :=
  isZero_of_fullyFaithful Strictify.toC (fgModQZero_tensorLeft_isZero (𝟙_ FGModQ))

/-- Left tensoring with `strictFGModQZero` is a zero object in `StrictFGModQ`. -/
lemma strictFGModQZero_tensorLeft_isZero (U : StrictFGModQ) :
    IsZero (strictFGModQZero ⊗ U) :=
  isZero_of_fullyFaithful Strictify.toC
    ((fgModQZero_tensorLeft_isZero (Strictify.eval U.as)).of_iso
      ((Strictify.tensorIso strictFGModQZero.as U.as) ≪≫
        whiskerRightIso (ρ_ fgModQZero) (Strictify.eval U.as)))

/-- Right tensoring with `strictFGModQZero` is a zero object in `StrictFGModQ`. -/
lemma strictFGModQZero_tensorRight_isZero (U : StrictFGModQ) :
    IsZero (U ⊗ strictFGModQZero) :=
  (strictFGModQZero_tensorLeft_isZero U).of_iso (β_ U strictFGModQZero)

/-- Formal unitality counterexample on `V = T = Strictify (FGModuleCat.{0} ℚ)`:
the constant-zero functor `FZ_zero : V ⥤ RevCenter T` (`η = 0`, `δ = 0`) is a braided oplax
monoidal functor whose underlying functor `forgetF FZ_zero` admits the constant-zero right
adjoint `R_zero`, so `QuotCat adj_zero` is a valid rigid `V`-monoidal category with
non-subsingleton objects; yet `ForgetEnrichment V (QuotCat adj_zero)` cannot be equivalent to `T`
because its hom-sets are subsingleton (`0` in `T`), whereas `T` has `0 ≠ 𝟙 _`. -/
theorem erratum_unitality_counterexample :
    let adj := zeroCenterAdj StrictFGModQ strictFGModQZero strictFGModQZero_isZero
      strictFGModQZero strictFGModQZero_isZero
      strictFGModQZero_tensorLeft_isZero strictFGModQZero_tensorRight_isZero
    Nonempty (VMonoidalCategory StrictFGModQ (QuotCat adj)) ∧
      Nonempty (RigidVMonoidal StrictFGModQ (QuotCat adj)) ∧
      (∃ a b : QuotCat adj, a ≠ b) ∧
      ¬ Nonempty (ForgetEnrichment StrictFGModQ (QuotCat adj) ≌ StrictFGModQ) := by
  dsimp only
  let adj := zeroCenterAdj StrictFGModQ strictFGModQZero strictFGModQZero_isZero
    strictFGModQZero strictFGModQZero_isZero
    strictFGModQZero_tensorLeft_isZero strictFGModQZero_tensorRight_isZero
  refine ⟨⟨inferInstance⟩, ⟨inferInstance⟩, ?_, ?_⟩
  · refine ⟨QuotCat.of (𝟙_ StrictFGModQ), QuotCat.of strictFGModQOne, ?_⟩
    intro h
    have hlen : (0 : ℕ) = 1 := congrArg (fun a : QuotCat adj ↦ a.to.as.length) h
    omega
  · exact not_nonempty_forgetEnrichment_quotCat_zero_equiv strictFGModQZero_isZero
      strictFGModQZero_isZero strictFGModQOne strictFGModQOne_zero_ne_id

/-- Direct counterexample on `V = T = FGModuleCat.{0} ℚ` showing that `quotForgetEquiv`
(Proposition 6.12) fails without `[IsIso (Functor.OplaxMonoidal.η FZ)]`. -/
theorem erratum_unitality_counterexample_fgModuleCat :
    let adj := zeroCenterAdj FGModQ fgModQZero fgModQZero_isZero
      fgModQZero fgModQZero_isZero
      fgModQZero_tensorLeft_isZero fgModQZero_tensorRight_isZero
    ¬ Nonempty (ForgetEnrichment FGModQ (QuotCat adj) ≌ FGModQ) :=
  not_nonempty_forgetEnrichment_quotCat_zero_equiv fgModQZero_isZero
    fgModQZero_isZero fgModQOne fgModQOne_zero_ne_id

end UnitalityErratum

end Papers.arxiv_1701_00567
