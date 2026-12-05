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


public import Papers.arxiv_1701_00567.StrictMonoidal
public import Papers.arxiv_1701_00567.BasicNotions
public import Papers.arxiv_1701_00567.ProdCospan
public import Papers.arxiv_1701_00567.ProdCospanBraid

/-!
# Self-Enriched Categories and Strict Left-Dual Pairings

Formalizes the first part of Section 2.3 of Morrison and Penneys (`arXiv:1701.00567v1`):

- `Papers.arxiv_1701_00567.StrictLeftDualPairings`: strict compatibility of left-dual
  coevaluations and evaluations with `exactPairingUnit` and `ExactPairing.tensor`, instantiated
  for `ProdCospan.{v, w}`.
- `Papers.arxiv_1701_00567.SelfEnriched`: the self-enriched `V`-monoidal category $\widehat{V}$
  of a strict braided rigid category `V` with strict left-dual pairings, together with `ULift`
  universe-lifting instances for `EnrichedCategory` and `VMonoidalCategory`.

## Source correspondence

- `enriched.tex`, Section 2.3 (Self-enriched categories,
  lines 723–814, `arXiv:1701.00567v1`).
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory

namespace Papers.arxiv_1701_00567

universe v w u u₁

/-! ### 1. Strict Left-Dual Pairings and `ProdCospan` Instances -/

section StrictLeftDuals

/-- Compatibility of left-dual pairings in a strict rigid monoidal category with
`exactPairingUnit` and `ExactPairing.tensor`. -/
class StrictLeftDualPairings (V : Type v) [Category.{w} V] [MonoidalCategory V]
    [RigidCategory V] [IsStrictMonoidal V] : Prop extends StrictDuals V where
  /-- Left dual of `𝟙_ V` chosen by `LeftRigidCategory` equals `𝟙_ V`. -/
  leftDual_unit :
    (@HasLeftDual.leftDual V _ _ (𝟙_ V) (LeftRigidCategory.leftDual (𝟙_ V))) = 𝟙_ V
  /-- Coevaluation of `𝟙_ V` agrees with `exactPairingUnit.coevaluation'` up to `eqToHom`. -/
  left_coev_one :
    @ExactPairing.coevaluation V _ _ _ (𝟙_ V) (LeftRigidCategory.leftDual (𝟙_ V)).exact =
      (exactPairingUnit (C := V)).coevaluation' ≫
        eqToHom (congrArg (· ⊗ 𝟙_ V) leftDual_unit.symm)
  /-- Evaluation of `𝟙_ V` agrees with `exactPairingUnit.evaluation'` up to `eqToHom`. -/
  left_ev_one :
    @ExactPairing.evaluation V _ _ _ (𝟙_ V) (LeftRigidCategory.leftDual (𝟙_ V)).exact =
      eqToHom (congrArg (𝟙_ V ⊗ ·) leftDual_unit) ≫
        (exactPairingUnit (C := V)).evaluation'
  /-- Coevaluation of `a ⊗ b` agrees with `(ExactPairing.tensor ...).coevaluation'` up to
  `eqToHom`. -/
  left_coev_tensor : ∀ a b : V,
    η_ (ᘁ(a ⊗ b) : V) (a ⊗ b) =
      (@ExactPairing.tensor V _ _ (ᘁb : V) (ᘁa : V) b a
        (LeftRigidCategory.leftDual b).exact (LeftRigidCategory.leftDual a).exact).coevaluation' ≫
        eqToHom (congrArg (· ⊗ (a ⊗ b)) (StrictDuals.leftDual_tensor a b).symm)
  /-- Evaluation of `a ⊗ b` agrees with `(ExactPairing.tensor ...).evaluation'` up to
  `eqToHom`. -/
  left_ev_tensor : ∀ a b : V,
    ε_ (ᘁ(a ⊗ b) : V) (a ⊗ b) =
      eqToHom (congrArg ((a ⊗ b) ⊗ ·) (StrictDuals.leftDual_tensor a b)) ≫
        (@ExactPairing.tensor V _ _ (ᘁb : V) (ᘁa : V) b a
          (LeftRigidCategory.leftDual b).exact (LeftRigidCategory.leftDual a).exact).evaluation'

section ExactPairingHelpers

private lemma eqToHom_tensorHom_eqToHom {C : Type u₁} [Category.{u} C] [MonoidalCategory C]
    {X X' Y Y' : C} (hx : X = X') (hy : Y = Y') :
    eqToHom hx ⊗ₘ eqToHom hy = eqToHom (congrArg₂ (· ⊗ ·) hx hy) := by cases hx; cases hy; simp

private def ExactPairingAgree {C : Type u₁} [Category.{u} C] [MonoidalCategory C]
    {X X' Y Y' : C} (p : ExactPairing X Y) (q : ExactPairing X' Y')
    (hx : X = X') (hy : Y = Y') : Prop :=
  p.coevaluation' ≫ eqToHom (congrArg₂ (· ⊗ ·) hx hy) = q.coevaluation' ∧
  eqToHom (congrArg₂ (· ⊗ ·) hy hx) ≫ q.evaluation' = p.evaluation'

private lemma ExactPairingAgree.refl {C : Type u₁} [Category.{u} C] [MonoidalCategory C]
    {X Y : C} (p : ExactPairing X Y) : ExactPairingAgree p p rfl rfl := ⟨by simp, by simp⟩

private lemma ExactPairingAgree.symm {C : Type u₁} [Category.{u} C] [MonoidalCategory C]
    {X X' Y Y' : C} {p : ExactPairing X Y} {q : ExactPairing X' Y'} {hx : X = X'} {hy : Y = Y'}
    (h : ExactPairingAgree p q hx hy) : ExactPairingAgree q p hx.symm hy.symm := by
  subst hx hy; exact ⟨by simpa using h.1.symm, by simpa using h.2.symm⟩

private lemma ExactPairingAgree.trans {C : Type u₁} [Category.{u} C] [MonoidalCategory C]
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} {p : ExactPairing X₁ Y₁} {q : ExactPairing X₂ Y₂}
    {r : ExactPairing X₃ Y₃} {hx₁ : X₁ = X₂} {hx₂ : X₂ = X₃} {hy₁ : Y₁ = Y₂} {hy₂ : Y₂ = Y₃}
    (hpq : ExactPairingAgree p q hx₁ hy₁) (hqr : ExactPairingAgree q r hx₂ hy₂) :
    ExactPairingAgree p r (hx₁.trans hx₂) (hy₁.trans hy₂) := by
  subst hx₁ hx₂ hy₁ hy₂; exact ⟨by simp [← hqr.1, ← hpq.1], by simp [← hpq.2, ← hqr.2]⟩

private lemma ExactPairingAgree.tensor {C : Type u₁} [Category.{u} C] [MonoidalCategory C]
    {X₁ X₁' X₂ X₂' Y₁ Y₁' Y₂ Y₂' : C}
    {p₁ : ExactPairing X₁ Y₁} {q₁ : ExactPairing X₁' Y₁'}
    {p₂ : ExactPairing X₂ Y₂} {q₂ : ExactPairing X₂' Y₂'}
    {hx₁ : X₁ = X₁'} {hx₂ : X₂ = X₂'} {hy₁ : Y₁ = Y₁'} {hy₂ : Y₂ = Y₂'}
    (h₁ : ExactPairingAgree p₁ q₁ hx₁ hy₁) (h₂ : ExactPairingAgree p₂ q₂ hx₂ hy₂) :
    ExactPairingAgree (@ExactPairing.tensor C _ _ X₁ X₂ Y₁ Y₂ p₁ p₂)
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

private lemma ExactPairingAgree.congrRight {C : Type u₁} [Category.{u} C] [MonoidalCategory C]
    {X Y Y' : C} (p : ExactPairing X Y') (hy : Y = Y') :
    ExactPairingAgree (@exactPairingCongrRight C _ _ X Y Y' p (eqToIso hy)) p rfl hy := by
  subst hy; refine ⟨?_, ?_⟩
  · change (p.coevaluation' ≫ X ◁ 𝟙 Y) ≫ 𝟙 (X ⊗ Y) = p.coevaluation'; simp
  · change 𝟙 (Y ⊗ X) ≫ p.evaluation' = 𝟙 Y ▷ X ≫ p.evaluation'; simp

private lemma exactPairing_tensor_unit_left {C : Type u₁} [Category.{u} C]
    [MonoidalCategory C] [IsStrictMonoidal C] {X Y : C} (p : ExactPairing X Y) :
    ExactPairingAgree (@ExactPairing.tensor C _ _ (𝟙_ C) X (𝟙_ C) Y exactPairingUnit p) p
      (IsStrictMonoidal.tensorUnit_tensorObj X) (IsStrictMonoidal.tensorObj_tensorUnit Y) := by
  let _ := p; refine ⟨?_, ?_⟩
  · rw [← eqToHom_tensorHom_eqToHom (IsStrictMonoidal.tensorUnit_tensorObj X)
        (IsStrictMonoidal.tensorObj_tensorUnit Y),
      ← IsStrictMonoidal.leftUnitor_hom_eq, ← IsStrictMonoidal.rightUnitor_hom_eq]
    change η_ (𝟙_ C ⊗ X) (Y ⊗ 𝟙_ C) ≫ ((λ_ X).hom ⊗ₘ (ρ_ Y).hom) = p.coevaluation'
    rw [@ExactPairing.tensor_coevaluation C _ _ (𝟙_ C) X (𝟙_ C) Y exactPairingUnit p]
    have heta : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
    rw [heta, tensorHom_def]; monoidal
  · rw [← eqToHom_tensorHom_eqToHom (IsStrictMonoidal.tensorObj_tensorUnit Y)
        (IsStrictMonoidal.tensorUnit_tensorObj X),
      ← IsStrictMonoidal.rightUnitor_hom_eq, ← IsStrictMonoidal.leftUnitor_hom_eq]
    change ((ρ_ Y).hom ⊗ₘ (λ_ X).hom) ≫ p.evaluation' = ε_ (𝟙_ C ⊗ X) (Y ⊗ 𝟙_ C)
    rw [@ExactPairing.tensor_evaluation C _ _ (𝟙_ C) X (𝟙_ C) Y exactPairingUnit p]
    have heps : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
    rw [heps, tensorHom_def]; monoidal

private lemma exactPairing_tensor_unit_right {C : Type u₁} [Category.{u} C]
    [MonoidalCategory C] [IsStrictMonoidal C] {X Y : C} (p : ExactPairing X Y) :
    ExactPairingAgree (@ExactPairing.tensor C _ _ X (𝟙_ C) Y (𝟙_ C) p exactPairingUnit) p
      (IsStrictMonoidal.tensorObj_tensorUnit X) (IsStrictMonoidal.tensorUnit_tensorObj Y) := by
  let _ := p; refine ⟨?_, ?_⟩
  · rw [← eqToHom_tensorHom_eqToHom (IsStrictMonoidal.tensorObj_tensorUnit X)
        (IsStrictMonoidal.tensorUnit_tensorObj Y),
      ← IsStrictMonoidal.rightUnitor_hom_eq, ← IsStrictMonoidal.leftUnitor_hom_eq]
    change η_ (X ⊗ 𝟙_ C) (𝟙_ C ⊗ Y) ≫ ((ρ_ X).hom ⊗ₘ (λ_ Y).hom) = p.coevaluation'
    rw [@ExactPairing.tensor_coevaluation C _ _ X (𝟙_ C) Y (𝟙_ C) p exactPairingUnit]
    have heta : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
    rw [heta, tensorHom_def]; monoidal
  · rw [← eqToHom_tensorHom_eqToHom (IsStrictMonoidal.tensorUnit_tensorObj Y)
        (IsStrictMonoidal.tensorObj_tensorUnit X),
      ← IsStrictMonoidal.leftUnitor_hom_eq, ← IsStrictMonoidal.rightUnitor_hom_eq]
    change ((λ_ Y).hom ⊗ₘ (ρ_ X).hom) ≫ p.evaluation' = ε_ (X ⊗ 𝟙_ C) (𝟙_ C ⊗ Y)
    rw [@ExactPairing.tensor_evaluation C _ _ X (𝟙_ C) Y (𝟙_ C) p exactPairingUnit]
    have heps : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
    rw [heps, tensorHom_def]; monoidal

private lemma exactPairing_tensor_assoc {C : Type u₁} [Category.{u} C]
    [MonoidalCategory C] [IsStrictMonoidal C] {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
    (p₁ : ExactPairing X₁ Y₁) (p₂ : ExactPairing X₂ Y₂) (p₃ : ExactPairing X₃ Y₃) :
    ExactPairingAgree
      (@ExactPairing.tensor C _ _ (X₁ ⊗ X₂) X₃ (Y₂ ⊗ Y₁) Y₃
        (@ExactPairing.tensor C _ _ X₁ X₂ Y₁ Y₂ p₁ p₂) p₃)
      (@ExactPairing.tensor C _ _ X₁ (X₂ ⊗ X₃) Y₁ (Y₃ ⊗ Y₂)
        p₁ (@ExactPairing.tensor C _ _ X₂ X₃ Y₂ Y₃ p₂ p₃))
      (IsStrictMonoidal.tensorObj_assoc X₁ X₂ X₃)
      (IsStrictMonoidal.tensorObj_assoc Y₃ Y₂ Y₁).symm := by
  let _ := p₁; let _ := p₂; let _ := p₃; refine ⟨?_, ?_⟩
  · rw [← eqToHom_tensorHom_eqToHom (IsStrictMonoidal.tensorObj_assoc X₁ X₂ X₃)
        (IsStrictMonoidal.tensorObj_assoc Y₃ Y₂ Y₁).symm,
      ← IsStrictMonoidal.associator_hom_eq, ← IsStrictMonoidal.associator_inv_eq]
    change η_ ((X₁ ⊗ X₂) ⊗ X₃) (Y₃ ⊗ (Y₂ ⊗ Y₁)) ≫ ((α_ X₁ X₂ X₃).hom ⊗ₘ (α_ Y₃ Y₂ Y₁).inv) =
      η_ (X₁ ⊗ (X₂ ⊗ X₃)) ((Y₃ ⊗ Y₂) ⊗ Y₁)
    rw [@ExactPairing.tensor_coevaluation C _ _ (X₁ ⊗ X₂) X₃ (Y₂ ⊗ Y₁) Y₃ _ p₃,
      @ExactPairing.tensor_coevaluation C _ _ X₁ X₂ Y₁ Y₂ p₁ p₂,
      @ExactPairing.tensor_coevaluation C _ _ X₁ (X₂ ⊗ X₃) Y₁ (Y₃ ⊗ Y₂) p₁ _,
      @ExactPairing.tensor_coevaluation C _ _ X₂ X₃ Y₂ Y₃ p₂ p₃, tensorHom_def]
    simp only [monoidalComp, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    monoidal
  · rw [← eqToHom_tensorHom_eqToHom (IsStrictMonoidal.tensorObj_assoc Y₃ Y₂ Y₁).symm
        (IsStrictMonoidal.tensorObj_assoc X₁ X₂ X₃),
      ← IsStrictMonoidal.associator_inv_eq, ← IsStrictMonoidal.associator_hom_eq]
    change ((α_ Y₃ Y₂ Y₁).inv ⊗ₘ (α_ X₁ X₂ X₃).hom) ≫
        ε_ (X₁ ⊗ (X₂ ⊗ X₃)) ((Y₃ ⊗ Y₂) ⊗ Y₁) = ε_ ((X₁ ⊗ X₂) ⊗ X₃) (Y₃ ⊗ (Y₂ ⊗ Y₁))
    rw [@ExactPairing.tensor_evaluation C _ _ X₁ (X₂ ⊗ X₃) Y₁ (Y₃ ⊗ Y₂) p₁ _,
      @ExactPairing.tensor_evaluation C _ _ X₂ X₃ Y₂ Y₃ p₂ p₃,
      @ExactPairing.tensor_evaluation C _ _ (X₁ ⊗ X₂) X₃ (Y₂ ⊗ Y₁) Y₃ _ p₃,
      @ExactPairing.tensor_evaluation C _ _ X₁ X₂ Y₁ Y₂ p₁ p₂, tensorHom_def]
    simp only [monoidalComp, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    monoidal

end ExactPairingHelpers

section ProdCospanInstances

/-- `ProdCospan.{v, w}` is a strict monoidal category. -/
instance instIsStrictMonoidalProdCospan : IsStrictMonoidal ProdCospan.{v, w} where
  tensorObj_assoc X Y Z := ProdCospan.ext (Nat.add_assoc X.down Y.down Z.down)
  tensorUnit_tensorObj X := ProdCospan.ext (Nat.zero_add X.down)
  tensorObj_tensorUnit X := ProdCospan.ext (Nat.add_zero X.down)
  associator_eq_eqToIso X Y Z := Iso.ext (ProdCospan.associator_hom_eq X Y Z)
  leftUnitor_eq_eqToIso X := Iso.ext (ProdCospan.leftUnitor_hom_eq X)
  rightUnitor_eq_eqToIso X := Iso.ext (ProdCospan.rightUnitor_hom_eq X)

/-- `ProdCospan.{v, w}` has strict duals (`Xᘁ = X = ᘁX`). -/
instance instStrictDualsProdCospan : StrictDuals ProdCospan.{v, w} where
  leftDual_one := rfl
  leftDual_tensor X Y := ProdCospan.ext (Nat.add_comm X.down Y.down)
  rightDual_one := rfl
  rightDual_tensor X Y := ProdCospan.ext (Nat.add_comm X.down Y.down)

private lemma exactPairingSelf_congr {a b : ℕ} (h : a = b) :
    ExactPairingAgree (exactPairingSelf.{v, w} a) (exactPairingSelf.{v, w} b)
      (congrArg ProdCospan.of h) (congrArg ProdCospan.of h) := by
  subst h; exact ExactPairingAgree.refl _

private lemma exactPairingSelf_succ_right (n : ℕ) :
    ExactPairingAgree (exactPairingSelf.{v, w} (n + 1))
      (@ExactPairing.tensor ProdCospan.{v, w} _ _ (ProdCospan.of.{v, w} n) (ProdCospan.of 1)
        (ProdCospan.of.{v, w} n) (ProdCospan.of 1) (exactPairingSelf n) exactPairingOne)
      (ProdCospan.ext (by simp)) (ProdCospan.ext (Nat.add_comm n 1)) := by
  cases n with
  | zero => exact (exactPairing_tensor_unit_left exactPairingOne.{v, w}).symm
  | succ k =>
    exact ExactPairingAgree.congrRight (@ExactPairing.tensor ProdCospan.{v, w} _ _ _ _ _ _
      (exactPairingSelf (k + 1)) exactPairingOne) (ProdCospan.ext (Nat.add_comm 1 (k + 1)).symm)

private lemma exactPairingSelf_succ_left (n : ℕ) :
    ExactPairingAgree (exactPairingSelf.{v, w} (n + 1))
      (@ExactPairing.tensor ProdCospan.{v, w} _ _ (ProdCospan.of.{v, w} 1) (ProdCospan.of n)
        (ProdCospan.of.{v, w} 1) (ProdCospan.of n) exactPairingOne (exactPairingSelf n))
      (ProdCospan.ext (Nat.add_comm n 1)) (ProdCospan.ext (by simp)) := by
  induction n with
  | zero => exact (exactPairing_tensor_unit_right exactPairingOne.{v, w}).symm
  | succ k ih =>
    exact (exactPairingSelf_succ_right.{v, w} (k + 1)).trans
      ((ih.tensor (ExactPairingAgree.refl exactPairingOne.{v, w})).trans
        ((exactPairing_tensor_assoc exactPairingOne.{v, w} (exactPairingSelf.{v, w} k)
          exactPairingOne.{v, w}).trans ((ExactPairingAgree.refl exactPairingOne.{v, w}).tensor
            (exactPairingSelf_succ_right.{v, w} k).symm)))

private lemma exactPairingSelf_add (m n : ℕ) :
    ExactPairingAgree (exactPairingSelf.{v, w} (m + n))
      (@ExactPairing.tensor ProdCospan.{v, w} _ _ (ProdCospan.of.{v, w} n) (ProdCospan.of m)
        (ProdCospan.of.{v, w} n) (ProdCospan.of m) (exactPairingSelf n) (exactPairingSelf m))
      (ProdCospan.ext (Nat.add_comm m n)) rfl := by
  induction n with
  | zero => exact (exactPairing_tensor_unit_left (exactPairingSelf.{v, w} m)).symm
  | succ k ih =>
    exact (exactPairingSelf_congr.{v, w} (Nat.add_assoc m k 1).symm).trans
      ((exactPairingSelf_succ_left.{v, w} (m + k)).trans
        (((ExactPairingAgree.refl exactPairingOne.{v, w}).tensor ih).trans
          ((exactPairing_tensor_assoc exactPairingOne.{v, w} (exactPairingSelf.{v, w} k)
            (exactPairingSelf.{v, w} m)).symm.trans
              ((exactPairingSelf_succ_left.{v, w} k).symm.tensor
                (ExactPairingAgree.refl (exactPairingSelf.{v, w} m))))))

/-- `ProdCospan.{v, w}` satisfies `StrictLeftDualPairings`. -/
instance instStrictLeftDualPairingsProdCospan : StrictLeftDualPairings ProdCospan.{v, w} where
  leftDual_unit := rfl
  left_coev_one := (Category.comp_id _).symm
  left_ev_one := (Category.id_comp _).symm
  left_coev_tensor a b := (exactPairingSelf_add.{v, w} a.down b.down).symm.1.symm
  left_ev_tensor a b := (exactPairingSelf_add.{v, w} a.down b.down).2.symm

end ProdCospanInstances

end StrictLeftDuals

/-! ### 2. Self-Enriched Category `SelfEnriched V` and `ULift` Bridge -/

section SelfEnrichedSection

/-- Objects of the self-enriched `V`-monoidal category $\widehat{V}$ associated to a rigid
braided strict monoidal category `V`. -/
@[ext]
structure SelfEnriched (V : Type v) : Type v where
  of ::
  /-- Underlying object of `V`. -/
  «to» : V

namespace SelfEnriched

@[simp] theorem of_to {V : Type v} (u : SelfEnriched V) : SelfEnriched.of u.to = u := rfl
@[simp] theorem to_of {V : Type v} (x : V) : (SelfEnriched.of x).to = x := rfl

end SelfEnriched

section EnrichedStruct

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [LeftRigidCategory V]

private noncomputable def selfId (u : SelfEnriched V) : 𝟙_ V ⟶ (ᘁu.to : V) ⊗ u.to :=
  η_ (ᘁu.to : V) u.to

private noncomputable def selfComp (u v w : SelfEnriched V) :
    ((ᘁu.to : V) ⊗ v.to) ⊗ ((ᘁv.to : V) ⊗ w.to) ⟶ (ᘁu.to : V) ⊗ w.to :=
  (α_ (ᘁu.to : V) v.to ((ᘁv.to : V) ⊗ w.to)).hom ≫
    ((ᘁu.to : V) ◁ ((α_ v.to (ᘁv.to : V) w.to).inv ≫
      (ε_ (ᘁv.to : V) v.to ▷ w.to) ≫ (λ_ w.to).hom))

private lemma self_id_comp (u v : SelfEnriched V) :
    (λ_ ((ᘁu.to : V) ⊗ v.to)).inv ≫ (selfId u ▷ ((ᘁu.to : V) ⊗ v.to)) ≫ selfComp u u v =
      𝟙 ((ᘁu.to : V) ⊗ v.to) := by
  dsimp only [selfId, selfComp]
  have h1 : (λ_ ((ᘁu.to : V) ⊗ v.to)).inv ≫ (η_ (ᘁu.to : V) u.to ▷ ((ᘁu.to : V) ⊗ v.to)) ≫
      (α_ (ᘁu.to : V) u.to ((ᘁu.to : V) ⊗ v.to)).hom ≫ ((ᘁu.to : V) ◁
        ((α_ u.to (ᘁu.to : V) v.to).inv ≫ (ε_ (ᘁu.to : V) u.to ▷ v.to) ≫ (λ_ v.to).hom)) =
      𝟙 _ ⊗≫ ((η_ (ᘁu.to : V) u.to ▷ (ᘁu.to : V) ⊗≫ (ᘁu.to : V) ◁ ε_ (ᘁu.to : V) u.to) ▷
        v.to) ⊗≫ 𝟙 _ := by monoidal
  rw [h1, ExactPairing.evaluation_coevaluation'' (ᘁu.to : V) u.to]; monoidal

private lemma self_comp_id (u v : SelfEnriched V) :
    (ρ_ ((ᘁu.to : V) ⊗ v.to)).inv ≫ (((ᘁu.to : V) ⊗ v.to) ◁ selfId v) ≫ selfComp u v v =
      𝟙 ((ᘁu.to : V) ⊗ v.to) := by
  dsimp only [selfId, selfComp]
  have h1 : (ρ_ ((ᘁu.to : V) ⊗ v.to)).inv ≫ (((ᘁu.to : V) ⊗ v.to) ◁ η_ (ᘁv.to : V) v.to) ≫
      (α_ (ᘁu.to : V) v.to ((ᘁv.to : V) ⊗ v.to)).hom ≫ ((ᘁu.to : V) ◁
        ((α_ v.to (ᘁv.to : V) v.to).inv ≫ (ε_ (ᘁv.to : V) v.to ▷ v.to) ≫ (λ_ v.to).hom)) =
      𝟙 _ ⊗≫ ((ᘁu.to : V) ◁ (v.to ◁ η_ (ᘁv.to : V) v.to ⊗≫ ε_ (ᘁv.to : V) v.to ▷ v.to)) ⊗≫
        𝟙 _ := by monoidal
  rw [h1, ExactPairing.coevaluation_evaluation'' (ᘁv.to : V) v.to]; monoidal

private lemma self_assoc (t u v w : SelfEnriched V) :
    (α_ ((ᘁt.to : V) ⊗ u.to) ((ᘁu.to : V) ⊗ v.to) ((ᘁv.to : V) ⊗ w.to)).inv ≫
        selfComp t u v ▷ ((ᘁv.to : V) ⊗ w.to) ≫ selfComp t v w =
      ((ᘁt.to : V) ⊗ u.to) ◁ selfComp u v w ≫ selfComp t u w := by
  dsimp only [selfComp]
  calc
    _ = 𝟙 _ ⊗≫ (ᘁt.to : V) ◁ ((ε_ (ᘁu.to : V) u.to ⊗ₘ ε_ (ᘁv.to : V) v.to) ▷ w.to) ⊗≫ 𝟙 _ := by
      rw [tensorHom_def]; monoidal
    _ = _ := by rw [tensorHom_def']; monoidal

/-- The `V`-enriched category structure on `SelfEnriched V` with `Hom u v = (ᘁu.to) ⊗ v.to`. -/
noncomputable instance instEnrichedCategorySelfEnriched :
    EnrichedCategory V (SelfEnriched V) where
  Hom u v := (ᘁu.to : V) ⊗ v.to
  id u := η_ (ᘁu.to : V) u.to
  comp u v w :=
    (α_ (ᘁu.to : V) v.to ((ᘁv.to : V) ⊗ w.to)).hom ≫
      ((ᘁu.to : V) ◁ ((α_ v.to (ᘁv.to : V) w.to).inv ≫
        (ε_ (ᘁv.to : V) v.to ▷ w.to) ≫ (λ_ w.to).hom))
  id_comp u v := by exact self_id_comp u v
  comp_id u v := by exact self_comp_id u v
  assoc t u v w := by exact self_assoc t u v w

theorem SelfEnriched.hom_def (u v : SelfEnriched V) : (u ⟶[V] v) = (ᘁu.to : V) ⊗ v.to := rfl
theorem SelfEnriched.eId_def (u : SelfEnriched V) : eId V u = η_ (ᘁu.to : V) u.to := rfl

theorem SelfEnriched.eComp_def (u v w : SelfEnriched V) :
    eComp V u v w = (α_ (ᘁu.to : V) v.to ((ᘁv.to : V) ⊗ w.to)).hom ≫
      ((ᘁu.to : V) ◁ ((α_ v.to (ᘁv.to : V) w.to).inv ≫
        (ε_ (ᘁv.to : V) v.to ▷ w.to) ≫ (λ_ w.to).hom)) := rfl

end EnrichedStruct

section BraidedCapHelpers

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]

private lemma cap_slide_right {X Y Z : V} [ExactPairing X Y] :
    ((β_ Z Y).inv ▷ X ≫ (α_ Z Y X).hom ≫ Z ◁ ε_ X Y ≫ (ρ_ Z).hom) =
      (α_ Y Z X).hom ≫ Y ◁ (β_ Z X).hom ≫ (α_ Y X Z).inv ≫ ε_ X Y ▷ Z ≫ (λ_ Z).hom := by
  calc
    _ = (β_ Z Y).inv ▷ X ≫ (α_ Z Y X).hom ≫
          (Z ◁ ε_ X Y ≫ (β_ Z (𝟙_ V)).hom) ≫ (λ_ Z).hom := by
          rw [braiding_tensorUnit_right Z]
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = ((β_ Z Y).inv ▷ X ≫ (β_ Z Y).hom ▷ X) ≫
          (α_ Y Z X).hom ≫ Y ◁ (β_ Z X).hom ≫ (α_ Y X Z).inv ≫ ε_ X Y ▷ Z ≫ (λ_ Z).hom := by
          rw [braiding_naturality_right Z (ε_ X Y), braiding_tensor_right_hom Z Y X]
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := by rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

private lemma cap_slide_left {X Y W : V} [ExactPairing X Y] :
    (Y ◁ (β_ X W).inv ≫ (α_ Y X W).inv ≫ ε_ X Y ▷ W ≫ (λ_ W).hom) =
      (α_ Y W X).inv ≫ (β_ Y W).hom ▷ X ≫ (α_ W Y X).hom ≫ W ◁ ε_ X Y ≫ (ρ_ W).hom := by
  calc
    _ = Y ◁ (β_ X W).inv ≫ (α_ Y X W).inv ≫
          (ε_ X Y ▷ W ≫ (β_ (𝟙_ V) W).hom) ≫ (ρ_ W).hom := by
          rw [braiding_tensorUnit_left W]
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = (Y ◁ (β_ X W).inv ≫ Y ◁ (β_ X W).hom) ≫
          (α_ Y W X).inv ≫ (β_ Y W).hom ▷ X ≫ (α_ W Y X).hom ≫ W ◁ ε_ X Y ≫ (ρ_ W).hom := by
          rw [braiding_naturality_left (ε_ X Y) W, braiding_tensor_left_hom Y X W]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = _ := by
          rw [← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
            MonoidalCategory.whiskerLeft_id, Category.id_comp]

private lemma braiding_unit_right_inv (X : V) : (β_ X (𝟙_ V)).inv = (λ_ X).hom ≫ (ρ_ X).inv := by
  rw [← Category.comp_id (β_ X (𝟙_ V)).inv, Iso.inv_comp_eq, braiding_tensorUnit_right]; simp

private lemma braiding_unit_left_inv (X : V) : (β_ (𝟙_ V) X).inv = (ρ_ X).hom ≫ (λ_ X).inv := by
  rw [← Category.comp_id (β_ (𝟙_ V) X).inv, Iso.inv_comp_eq, braiding_tensorUnit_left]; simp

private lemma braiding_inv_eqToHom_conj_left {X X' Y : V} (h : X = X') :
    (β_ Y X).inv = (eqToHom h ▷ Y) ≫ (β_ Y X').inv ≫ (Y ◁ eqToHom h.symm) := by subst h; simp

private lemma braiding_inv_eqToHom_conj_right {X Y Y' : V} (h : Y = Y') :
    (β_ Y X).inv = (X ◁ eqToHom h) ≫ (β_ Y' X).inv ≫ (eqToHom h.symm ▷ X) := by subst h; simp

end BraidedCapHelpers

section StrictBraidedHelpers

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]

private lemma eqToHom_whiskerLeft {X Y Y' : V} (h : Y = Y') :
    X ◁ eqToHom h = eqToHom (congrArg (X ⊗ ·) h) := by cases h; simp

private lemma eqToHom_whiskerRight {X X' : V} (h : X = X') (Y : V) :
    eqToHom h ▷ Y = eqToHom (congrArg (· ⊗ Y) h) := by cases h; simp

end StrictBraidedHelpers

section StrictBraidedUnitHelpers

private lemma eqToHom_leftDual_unit {V : Type v} [Category.{w} V] [MonoidalCategory V]
    [RigidCategory V] [IsStrictMonoidal V] [StrictLeftDualPairings V] :
    (@ExactPairing.coevaluation V _ _ _ (𝟙_ V) (LeftRigidCategory.leftDual (𝟙_ V)).exact) =
      eqToHom (show 𝟙_ V = (@HasLeftDual.leftDual V _ _ (𝟙_ V)
        (LeftRigidCategory.leftDual (𝟙_ V))) ⊗ 𝟙_ V from
        ((congrArg (· ⊗ 𝟙_ V) (StrictLeftDualPairings.leftDual_unit (V := V))).trans
          (IsStrictMonoidal.tensorObj_tensorUnit (𝟙_ V))).symm) := by
  rw [StrictLeftDualPairings.left_coev_one]
  change (ρ_ (𝟙_ V)).inv ≫ eqToHom _ = _
  rw [IsStrictMonoidal.rightUnitor_inv_eq, eqToHom_trans]

private lemma strict_braiding_unit_left_inv {V : Type v} [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] [IsStrictMonoidal V] (X : V) :
    (β_ X (𝟙_ V)).inv =
      eqToHom ((IsStrictMonoidal.tensorUnit_tensorObj X).trans
        (IsStrictMonoidal.tensorObj_tensorUnit X).symm) := by
  rw [braiding_unit_right_inv, IsStrictMonoidal.leftUnitor_hom_eq,
    IsStrictMonoidal.rightUnitor_inv_eq, eqToHom_trans]

private lemma strict_braiding_unit_right_inv {V : Type v} [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] [IsStrictMonoidal V] (X : V) :
    (β_ (𝟙_ V) X).inv =
      eqToHom ((IsStrictMonoidal.tensorObj_tensorUnit X).trans
        (IsStrictMonoidal.tensorUnit_tensorObj X).symm) := by
  rw [braiding_unit_left_inv, IsStrictMonoidal.rightUnitor_hom_eq,
    IsStrictMonoidal.leftUnitor_inv_eq, eqToHom_trans]

end StrictBraidedUnitHelpers

section BraidedPureHelpers

private lemma eComp_tensor_cancel {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {Z Z' B E W W' C F : V} (p : ExactPairing W (B ⊗ E)) (hZ : Z = Z') (hW : W = W') :
    ((eqToHom hZ ▷ (B ⊗ E)) ⊗ₘ (eqToHom hW ▷ (C ⊗ F))) ≫
        (α_ Z' (B ⊗ E) (W' ⊗ (C ⊗ F))).hom ≫ Z' ◁ ((α_ (B ⊗ E) W' (C ⊗ F)).inv ≫
          ((eqToHom (congrArg ((B ⊗ E) ⊗ ·) hW.symm) ≫ p.evaluation') ▷ (C ⊗ F)) ≫
          (λ_ (C ⊗ F)).hom) =
      (α_ Z (B ⊗ E) (W ⊗ (C ⊗ F))).hom ≫
        Z ◁ ((α_ (B ⊗ E) W (C ⊗ F)).inv ≫ (p.evaluation' ▷ (C ⊗ F)) ≫ (λ_ (C ⊗ F)).hom) ≫
        (eqToHom hZ ▷ (C ⊗ F)) := by
  subst hZ hW; simp

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]

private noncomputable def selfTensorPure (A D B E : V) :
    (A ⊗ D) ⊗ (B ⊗ E) ⟶ (B ⊗ A) ⊗ (D ⊗ E) :=
  (α_ (A ⊗ D) B E).inv ≫ (β_ B (A ⊗ D)).inv ▷ E ≫ (α_ B A D).inv ▷ E ≫ (α_ (B ⊗ A) D E).hom

private lemma selfTensorPure_eq {A D B E Z : V} (e : (B ⊗ A) ⊗ (D ⊗ E) ⟶ Z) :
    (α_ (A ⊗ D) B E).inv ≫ (β_ B (A ⊗ D)).inv ▷ E ≫ (α_ B A D).inv ▷ E ≫
        (α_ (B ⊗ A) D E).hom ≫ e = selfTensorPure A D B E ≫ e := by
  simp only [selfTensorPure, Category.assoc]

private lemma selfTensorPure_eqToHom_left {A A' D B E : V} (h : A = A') :
    ((eqToHom h ▷ D) ▷ (B ⊗ E)) ≫ selfTensorPure A' D B E =
      selfTensorPure A D B E ≫ ((B ◁ eqToHom h) ▷ (D ⊗ E)) := by subst h; simp

private lemma selfTensorPure_eqToHom_right {A D B B' E : V} (h : B = B') :
    ((A ⊗ D) ◁ (eqToHom h ▷ E)) ≫ selfTensorPure A D B' E =
      selfTensorPure A D B E ≫ ((eqToHom h ▷ A) ▷ (D ⊗ E)) := by subst h; simp

private lemma tensor_assoc_pure (A B C D E F : V) :
    (selfTensorPure A D B E ▷ (C ⊗ F)) ≫ selfTensorPure (B ⊗ A) (D ⊗ E) C F ≫
        ((α_ C B A).inv ▷ ((D ⊗ E) ⊗ F)) ≫ (((C ⊗ B) ⊗ A) ◁ (α_ D E F).hom) =
      (α_ (A ⊗ D) (B ⊗ E) (C ⊗ F)).hom ≫
        ((A ⊗ D) ◁ selfTensorPure B E C F) ≫ selfTensorPure A D (C ⊗ B) (E ⊗ F) := by
  calc
    _ = 𝟙 _ ⊗≫ ((β_ B (A ⊗ D)).inv ▷ (E ⊗ C)) ▷ F ⊗≫ ((((α_ B A D).inv ▷ E ≫
          (α_ (B ⊗ A) D E).hom) ▷ C ≫ (β_ C ((B ⊗ A) ⊗ (D ⊗ E))).inv) ▷ F) ⊗≫ 𝟙 _ := by
          dsimp only [selfTensorPure]; monoidal
    _ = 𝟙 _ ⊗≫ (((β_ B (A ⊗ D)).inv ▷ (E ⊗ C)) ≫ ((B ⊗ (A ⊗ D)) ◁ (β_ C E).inv)) ▷ F ⊗≫
          ((β_ C (B ⊗ (A ⊗ D))).inv ▷ E) ▷ F ⊗≫ 𝟙 _ := by
          rw [braiding_inv_naturality_left _ C, braiding_tensor_right_inv C (B ⊗ (A ⊗ D)) E]
          monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ D) ◁ (B ◁ (β_ C E).inv ▷ F) ⊗≫
          (((β_ B (A ⊗ D)).inv ▷ C ≫ (β_ C (B ⊗ (A ⊗ D))).inv) ▷ E) ▷ F ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ D) ◁ (B ◁ (β_ C E).inv ▷ F) ⊗≫ (A ⊗ D) ◁ ((β_ C B).inv ▷ (E ⊗ F)) ⊗≫
          ((β_ C (A ⊗ D)).inv ▷ B) ▷ (E ⊗ F) ⊗≫ (C ◁ (β_ B (A ⊗ D)).inv) ▷ (E ⊗ F) ⊗≫
          𝟙 (((C ⊗ B) ⊗ A) ⊗ (D ⊗ (E ⊗ F))) := by
          rw [braiding_inv_naturality_left _ C, braiding_tensor_right_inv C (A ⊗ D) B]; monoidal
    _ = _ := by
          dsimp only [selfTensorPure]
          rw [braiding_tensor_right_inv C B E, braiding_tensor_left_inv C B (A ⊗ D)]; monoidal

private lemma interchange_pure (A B B' C D E E' F : V)
    [ExactPairing B' B] [ExactPairing E' E] :
    (selfTensorPure A B D E ⊗ₘ selfTensorPure B' C E' F) ≫
        (α_ (D ⊗ A) (B ⊗ E) ((E' ⊗ B') ⊗ (C ⊗ F))).hom ≫
        (D ⊗ A) ◁ ((α_ (B ⊗ E) (E' ⊗ B') (C ⊗ F)).inv ≫
          ((@ExactPairing.tensor V _ _ E' B' E B _ _).evaluation' ▷ (C ⊗ F)) ≫
          (λ_ (C ⊗ F)).hom) =
      tensorμ (A ⊗ B) (D ⊗ E) (B' ⊗ C) (E' ⊗ F) ≫
        (((α_ A B (B' ⊗ C)).hom ≫ A ◁ ((α_ B B' C).inv ≫ ε_ B' B ▷ C ≫ (λ_ C).hom)) ⊗ₘ
          ((α_ D E (E' ⊗ F)).hom ≫ D ◁ ((α_ E E' F).inv ≫ ε_ E' E ▷ F ≫ (λ_ F).hom))) ≫
        selfTensorPure A C D F := by
  let fL : (A ⊗ B) ⊗ (D ⊗ (B' ⊗ C)) ⟶ (A ⊗ C) ⊗ D :=
    𝟙 _ ⊗≫ (A ⊗ B) ◁ (β_ D (B' ⊗ C)).hom ⊗≫ (A ◁ (ε_ B' B ▷ C)) ▷ D ⊗≫ 𝟙 _
  let gR : E ⊗ ((B' ⊗ C) ⊗ E') ⟶ (B' ⊗ C) :=
    E ◁ (β_ E' (B' ⊗ C)).inv ≫ (α_ E E' (B' ⊗ C)).inv ≫ ε_ E' E ▷ (B' ⊗ C) ≫ (λ_ (B' ⊗ C)).hom
  have hcapE : (β_ E (B' ⊗ C)).hom ▷ E' ≫ (α_ (B' ⊗ C) E E').hom ≫
      (B' ⊗ C) ◁ ε_ E' E ≫ (ρ_ (B' ⊗ C)).hom = (α_ E (B' ⊗ C) E').hom ≫ gR := by
    have h := (cap_slide_left (X := E') (Y := E) (W := B' ⊗ C)).symm
    rw [← Category.assoc] at h
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using congrArg ((α_ E (B' ⊗ C) E').hom ≫ ·) h
  have hcapB : B ◁ (β_ D B').hom ≫ (α_ B B' D).inv ≫ ε_ B' B ▷ D ≫ (λ_ D).hom =
      (α_ B D B').inv ≫ ((β_ D B).inv ▷ B' ≫ (α_ D B B').hom ≫ D ◁ ε_ B' B ≫ (ρ_ D).hom) := by
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
      congrArg ((α_ B D B').inv ≫ ·) (cap_slide_right (X := B') (Y := B) (Z := D)).symm
  have hfL : (fL ▷ F) ≫ (α_ (A ⊗ C) D F).hom ≫ selfTensorPure A C D F =
      𝟙 _ ⊗≫ ((β_ D (A ⊗ B)).inv ▷ (B' ⊗ C)) ▷ F ⊗≫ ((D ⊗ A) ◁ (ε_ B' B ▷ C)) ▷ F ⊗≫ 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ (A ◁ ((B ◁ (β_ D B').hom) ▷ C)) ▷ F ⊗≫
            (A ◁ (((B ⊗ B') ◁ (β_ D C).hom) ≫ (ε_ B' B ▷ (C ⊗ D)))) ▷ F ⊗≫
            (A ◁ (β_ D C).inv) ▷ F ⊗≫ ((β_ D A).inv ▷ C) ▷ F ⊗≫ 𝟙 _ := by
            dsimp only [fL, selfTensorPure]
            rw [braiding_tensor_right_hom D B' C, braiding_tensor_right_inv D A C]; monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ ((B ◁ (β_ D B').hom ≫ (α_ B B' D).inv ≫ ε_ B' B ▷ D ≫ (λ_ D).hom) ▷ C)) ▷
            F ⊗≫ (A ◁ ((β_ D C).hom ≫ (β_ D C).inv)) ▷ F ⊗≫ ((β_ D A).inv ▷ C) ▷ F ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ ((β_ D B).inv ▷ (B' ⊗ C))) ▷ F ⊗≫
            (((A ⊗ D) ◁ ((ε_ B' B ▷ C) ≫ (λ_ C).hom)) ≫ ((β_ D A).inv ▷ C)) ▷ F ⊗≫ 𝟙 _ := by
            rw [hcapB, Iso.hom_inv_id]; monoidal
      _ = _ := by rw [whisker_exchange, braiding_tensor_right_inv D A B]; monoidal
  have hlhs :
      (selfTensorPure A B D E ⊗ₘ selfTensorPure B' C E' F) ≫
          (α_ (D ⊗ A) (B ⊗ E) ((E' ⊗ B') ⊗ (C ⊗ F))).hom ≫ (D ⊗ A) ◁
            ((α_ (B ⊗ E) (E' ⊗ B') (C ⊗ F)).inv ≫ ((@ExactPairing.tensor V _ _ E' B' E B _ _
              ).evaluation' ▷ (C ⊗ F)) ≫ (λ_ (C ⊗ F)).hom) =
        𝟙 _ ⊗≫ ((β_ D (A ⊗ B)).inv ▷ E) ▷ ((B' ⊗ C) ⊗ (E' ⊗ F)) ⊗≫
          ((D ⊗ (A ⊗ B)) ⊗ E) ◁ ((β_ E' (B' ⊗ C)).inv ▷ F) ⊗≫
          (D ⊗ A) ◁ (B ◁ (ε_ E' E ▷ (B' ⊗ C)) ▷ F) ⊗≫
          (D ⊗ A) ◁ (ε_ B' B ▷ (C ⊗ F)) ⊗≫ 𝟙 ((D ⊗ A) ⊗ (C ⊗ F)) := by
    have hte := @ExactPairing.tensor_evaluation V _ _ E' B' E B _ _
    change (selfTensorPure A B D E ⊗ₘ selfTensorPure B' C E' F) ≫ _ ≫ (D ⊗ A) ◁ (_ ≫
      ((@ExactPairing.evaluation V _ _ (E' ⊗ B') (B ⊗ E) ExactPairing.tensor) ▷ (C ⊗ F)) ≫ _) = _
    dsimp only [selfTensorPure]; rw [tensorHom_def, hte]; monoidal
  rw [hlhs]; symm
  calc
    _ = 𝟙 _ ⊗≫ (((A ⊗ B) ⊗ D) ◁ ((β_ E (B' ⊗ C)).hom ▷ E' ≫ (α_ (B' ⊗ C) E E').hom)) ▷ F ⊗≫
          ((fL ▷ (E ⊗ E')) ≫ (((A ⊗ C) ⊗ D) ◁ ε_ E' E)) ▷ F ⊗≫
          (α_ (A ⊗ C) D F).hom ≫ selfTensorPure A C D F := by
          dsimp only [tensorμ, fL]
          rw [tensorHom_def, braiding_tensor_left_hom D E (B' ⊗ C)]; monoidal
    _ = 𝟙 _ ⊗≫ (((A ⊗ B) ⊗ D) ◁ ((β_ E (B' ⊗ C)).hom ▷ E' ≫ (α_ (B' ⊗ C) E E').hom ≫
            (B' ⊗ C) ◁ ε_ E' E ≫ (ρ_ (B' ⊗ C)).hom)) ▷ F ⊗≫
          (fL ▷ F) ⊗≫ (α_ (A ⊗ C) D F).hom ≫ selfTensorPure A C D F := by
          rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (((A ⊗ B) ⊗ D) ◁ ((α_ E (B' ⊗ C) E').hom ≫ gR)) ▷ F ⊗≫
          ((fL ▷ F) ≫ (α_ (A ⊗ C) D F).hom ≫ selfTensorPure A C D F) ⊗≫ 𝟙 _ := by
          rw [hcapE]; monoidal
    _ = 𝟙 _ ⊗≫ ((((A ⊗ B) ⊗ D) ◁ ((α_ E (B' ⊗ C) E').hom ≫ gR)) ≫
            ((β_ D (A ⊗ B)).inv ▷ (B' ⊗ C))) ▷ F ⊗≫
          ((D ⊗ A) ◁ (ε_ B' B ▷ C)) ▷ F ⊗≫ 𝟙 ((D ⊗ A) ⊗ (C ⊗ F)) := by rw [hfL]; monoidal
    _ = _ := by rw [whisker_exchange]; dsimp only [gR]; monoidal

end BraidedPureHelpers

section VMonoidalStruct

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
  [RigidCategory V] [IsStrictMonoidal V] [StrictLeftDualPairings V]

private noncomputable def selfTensorHom (a b c d : SelfEnriched V) :
    ((ᘁa.to : V) ⊗ c.to) ⊗ ((ᘁb.to : V) ⊗ d.to) ⟶ (ᘁ(a.to ⊗ b.to) : V) ⊗ (c.to ⊗ d.to) :=
  (α_ ((ᘁa.to : V) ⊗ c.to) (ᘁb.to : V) d.to).inv ≫
    ((β_ (ᘁb.to : V) ((ᘁa.to : V) ⊗ c.to)).inv ▷ d.to) ≫
    ((α_ (ᘁb.to : V) (ᘁa.to : V) c.to).inv ▷ d.to) ≫
    (α_ ((ᘁb.to : V) ⊗ (ᘁa.to : V)) c.to d.to).hom ≫
    eqToHom (congrArg (· ⊗ (c.to ⊗ d.to))
      (StrictDuals.leftDual_tensor a.to b.to).symm)

private lemma self_left_unitality (a b : SelfEnriched V) :
    (λ_ ((ᘁa.to : V) ⊗ b.to)).inv ≫ (selfId (SelfEnriched.of (𝟙_ V)) ▷ ((ᘁa.to : V) ⊗ b.to)) ≫
        selfTensorHom (SelfEnriched.of (𝟙_ V)) a (SelfEnriched.of (𝟙_ V)) b =
      eqToHom (by rw [IsStrictMonoidal.tensorUnit_tensorObj,
        IsStrictMonoidal.tensorUnit_tensorObj]) := by
  dsimp only [selfId, selfTensorHom]
  have hu1 : @HasLeftDual.leftDual V _ _ (𝟙_ V) (LeftRigidCategory.leftDual (𝟙_ V)) ⊗ 𝟙_ V =
      𝟙_ V :=
    (congrArg (· ⊗ 𝟙_ V) (StrictLeftDualPairings.leftDual_unit (V := V))).trans
      (IsStrictMonoidal.tensorObj_tensorUnit (𝟙_ V))
  rw [eqToHom_leftDual_unit, eqToHom_whiskerRight,
    braiding_inv_eqToHom_conj_left (Y := (ᘁa.to : V)) hu1, strict_braiding_unit_left_inv]
  simp only [IsStrictMonoidal.leftUnitor_inv_eq, IsStrictMonoidal.associator_inv_eq,
    IsStrictMonoidal.associator_hom_eq, eqToHom_whiskerRight, eqToHom_whiskerLeft, eqToHom_trans]

private lemma self_right_unitality (a b : SelfEnriched V) :
    (ρ_ ((ᘁa.to : V) ⊗ b.to)).inv ≫ (((ᘁa.to : V) ⊗ b.to) ◁ selfId (SelfEnriched.of (𝟙_ V))) ≫
        selfTensorHom a (SelfEnriched.of (𝟙_ V)) b (SelfEnriched.of (𝟙_ V)) =
      eqToHom (by rw [IsStrictMonoidal.tensorObj_tensorUnit,
        IsStrictMonoidal.tensorObj_tensorUnit]) := by
  dsimp only [selfId, selfTensorHom]
  rw [eqToHom_leftDual_unit, eqToHom_whiskerLeft,
    braiding_inv_eqToHom_conj_right (X := ((ᘁa.to : V) ⊗ b.to))
      (StrictLeftDualPairings.leftDual_unit (V := V)), strict_braiding_unit_right_inv]
  simp only [IsStrictMonoidal.rightUnitor_inv_eq, IsStrictMonoidal.associator_inv_eq,
    IsStrictMonoidal.associator_hom_eq, eqToHom_whiskerRight, eqToHom_whiskerLeft, eqToHom_trans]

private lemma self_tensor_id (a b : SelfEnriched V) :
    (λ_ (𝟙_ V)).inv ≫ (selfId a ⊗ₘ selfId b) ≫ selfTensorHom a b a b =
      selfId (SelfEnriched.of (a.to ⊗ b.to)) := by
  dsimp only [selfId, selfTensorHom]
  rw [StrictLeftDualPairings.left_coev_tensor a.to b.to]
  let _ := (LeftRigidCategory.leftDual b.to).exact
  let _ := (LeftRigidCategory.leftDual a.to).exact
  have ht := @ExactPairing.tensor_coevaluation V _ _ (ᘁb.to : V) (ᘁa.to : V) b.to a.to _ _
  change _ ≫ _ ≫ (_ ≫ _ ≫ _ ≫ _ ≫ eqToHom _) =
    @ExactPairing.coevaluation V _ _ ((ᘁb.to : V) ⊗ (ᘁa.to : V)) (a.to ⊗ b.to)
      ExactPairing.tensor ≫ eqToHom _
  rw [ht]; simp only [← Category.assoc]; congr 1
  simp only [Category.assoc]
  rw [tensorHom_def']; simp only [Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    braiding_inv_naturality_left (η_ (ᘁa.to : V) a.to) (ᘁb.to : V), braiding_unit_right_inv]
  monoidal

private lemma self_tensor_assoc_hom (a b c d e f : SelfEnriched V) :
    (selfTensorHom a b d e ▷ ((ᘁc.to : V) ⊗ f.to)) ≫
        selfTensorHom (SelfEnriched.of (a.to ⊗ b.to)) c (SelfEnriched.of (d.to ⊗ e.to)) f ≫
        eqToHom (congrArg₂ (· ⊗ ·)
          (congrArg (fun x : V ↦ (ᘁx : V)) (IsStrictMonoidal.tensorObj_assoc a.to b.to c.to))
          (IsStrictMonoidal.tensorObj_assoc d.to e.to f.to)) =
      (α_ ((ᘁa.to : V) ⊗ d.to) ((ᘁb.to : V) ⊗ e.to) ((ᘁc.to : V) ⊗ f.to)).hom ≫
        (((ᘁa.to : V) ⊗ d.to) ◁ selfTensorHom b c e f) ≫
        selfTensorHom a (SelfEnriched.of (b.to ⊗ c.to)) d (SelfEnriched.of (e.to ⊗ f.to)) := by
  have hab := (StrictDuals.leftDual_tensor a.to b.to).symm
  have hbc := (StrictDuals.leftDual_tensor b.to c.to).symm
  have habcL := (StrictDuals.leftDual_tensor (a.to ⊗ b.to) c.to).symm
  have habcR := (StrictDuals.leftDual_tensor a.to (b.to ⊗ c.to)).symm
  let hassoc : (ᘁ((a.to ⊗ b.to) ⊗ c.to) : V) ⊗ ((d.to ⊗ e.to) ⊗ f.to) =
      (ᘁ(a.to ⊗ (b.to ⊗ c.to)) : V) ⊗ (d.to ⊗ (e.to ⊗ f.to)) :=
    congrArg₂ (· ⊗ ·) (congrArg (fun x : V ↦ (ᘁx : V))
      (IsStrictMonoidal.tensorObj_assoc a.to b.to c.to))
      (IsStrictMonoidal.tensorObj_assoc d.to e.to f.to)
  dsimp only [selfTensorHom]; simp only [selfTensorPure_eq]
  rw [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, ← eqToHom_whiskerRight hab,
    ← eqToHom_whiskerRight hbc]
  simp only [Category.assoc]
  rw [← Category.assoc ((eqToHom hab ▷ (d.to ⊗ e.to)) ▷ ((ᘁc.to : V) ⊗ f.to)),
    selfTensorPure_eqToHom_left hab,
    ← Category.assoc (((ᘁa.to : V) ⊗ d.to) ◁ (eqToHom hbc ▷ (e.to ⊗ f.to))),
    selfTensorPure_eqToHom_right hbc]
  have htail :
      ((ᘁc.to : V) ◁ eqToHom hab) ▷ ((d.to ⊗ e.to) ⊗ f.to) ≫
          eqToHom (congrArg (· ⊗ ((d.to ⊗ e.to) ⊗ f.to)) habcL) ≫ eqToHom hassoc =
        ((α_ (ᘁc.to : V) (ᘁb.to : V) (ᘁa.to : V)).inv ▷ ((d.to ⊗ e.to) ⊗ f.to)) ≫
          ((((ᘁc.to : V) ⊗ (ᘁb.to : V)) ⊗ (ᘁa.to : V)) ◁ (α_ d.to e.to f.to).hom) ≫
          ((eqToHom hbc ▷ (ᘁa.to : V)) ▷ (d.to ⊗ (e.to ⊗ f.to))) ≫
          eqToHom (congrArg (· ⊗ (d.to ⊗ (e.to ⊗ f.to))) habcR) := by
    simp only [IsStrictMonoidal.associator_inv_eq, IsStrictMonoidal.associator_hom_eq,
      eqToHom_whiskerLeft, eqToHom_whiskerRight, eqToHom_trans]
  have hAssoc := tensor_assoc_pure (ᘁa.to : V) (ᘁb.to : V) (ᘁc.to : V) d.to e.to f.to
  simp only [Category.assoc]; rw [htail]; simp only [← Category.assoc]
  congr 2; simpa only [Category.assoc] using hAssoc

private lemma self_braided_interchange (a b c d e f : SelfEnriched V) :
    (selfTensorHom a d b e ⊗ₘ selfTensorHom b e c f) ≫
        selfComp (SelfEnriched.of (a.to ⊗ d.to)) (SelfEnriched.of (b.to ⊗ e.to))
          (SelfEnriched.of (c.to ⊗ f.to)) =
      tensorμ ((ᘁa.to : V) ⊗ b.to) ((ᘁd.to : V) ⊗ e.to) ((ᘁb.to : V) ⊗ c.to)
          ((ᘁe.to : V) ⊗ f.to) ≫ (selfComp a b c ⊗ₘ selfComp d e f) ≫
        selfTensorHom a d c f := by
  have had := (StrictDuals.leftDual_tensor a.to d.to).symm
  have hbe := (StrictDuals.leftDual_tensor b.to e.to).symm
  dsimp only [selfTensorHom, selfComp]; simp only [selfTensorPure_eq]
  rw [StrictLeftDualPairings.left_ev_tensor b.to e.to, ← tensorHom_comp_tensorHom_assoc,
    ← eqToHom_whiskerRight had, ← eqToHom_whiskerRight hbe,
    eComp_tensor_cancel _ had hbe, eqToHom_whiskerRight had]
  simp only [← Category.assoc]
  refine congrArg (· ≫ eqToHom (congrArg (· ⊗ (c.to ⊗ f.to)) had)) ?_
  simp only [Category.assoc]
  exact interchange_pure (ᘁa.to : V) b.to (ᘁb.to : V) c.to (ᘁd.to : V) e.to (ᘁe.to : V) f.to

/-- The `V`-monoidal category structure on `SelfEnriched V` when `V` is braided, rigid,
strict monoidal, and satisfies `StrictLeftDualPairings V`. -/
noncomputable instance instVMonoidalCategorySelfEnriched :
    VMonoidalCategory V (SelfEnriched V) where
  tensorUnit := SelfEnriched.of (𝟙_ V)
  tensorObj u v := SelfEnriched.of (u.to ⊗ v.to)
  tensorHom a b c d :=
    (α_ ((ᘁa.to : V) ⊗ c.to) (ᘁb.to : V) d.to).inv ≫
      ((β_ (ᘁb.to : V) ((ᘁa.to : V) ⊗ c.to)).inv ▷ d.to) ≫
      ((α_ (ᘁb.to : V) (ᘁa.to : V) c.to).inv ▷ d.to) ≫
      (α_ ((ᘁb.to : V) ⊗ (ᘁa.to : V)) c.to d.to).hom ≫
      eqToHom (congrArg (· ⊗ (c.to ⊗ d.to))
        (StrictDuals.leftDual_tensor a.to b.to).symm)
  one_tensor a := by ext; exact IsStrictMonoidal.tensorUnit_tensorObj a.to
  tensor_one a := by ext; exact IsStrictMonoidal.tensorObj_tensorUnit a.to
  tensor_assoc a b c := by ext; exact IsStrictMonoidal.tensorObj_assoc a.to b.to c.to
  left_unitality a b := by exact self_left_unitality a b
  right_unitality a b := by exact self_right_unitality a b
  tensor_id a b := by exact self_tensor_id a b
  tensor_assoc_hom a b c d e f := by exact self_tensor_assoc_hom a b c d e f
  braided_interchange a b c d e f := by exact self_braided_interchange a b c d e f

theorem SelfEnriched.vUnit_eq : vUnit V (SelfEnriched V) = SelfEnriched.of (𝟙_ V) := rfl
theorem SelfEnriched.vTensor_eq (u w : SelfEnriched V) :
    vTensor V u w = SelfEnriched.of (u.to ⊗ w.to) := rfl

theorem SelfEnriched.eTensorHom_def (a b c d : SelfEnriched V) :
    eTensorHom V a b c d =
      (α_ ((ᘁa.to : V) ⊗ c.to) (ᘁb.to : V) d.to).inv ≫
        ((β_ (ᘁb.to : V) ((ᘁa.to : V) ⊗ c.to)).inv ▷ d.to) ≫
        ((α_ (ᘁb.to : V) (ᘁa.to : V) c.to).inv ▷ d.to) ≫
        (α_ ((ᘁb.to : V) ⊗ (ᘁa.to : V)) c.to d.to).hom ≫
        eqToHom (congrArg (· ⊗ (c.to ⊗ d.to))
          (StrictDuals.leftDual_tensor a.to b.to).symm) := rfl

end VMonoidalStruct

section ULiftBridge

/-- Lift an `EnrichedCategory V C` structure to `ULift.{u} C`. -/
scoped instance instEnrichedCategoryULift (V : Type v) [Category.{w} V] [MonoidalCategory V]
    (C : Type u₁) [EnrichedCategory V C] : EnrichedCategory V (ULift.{u} C) where
  Hom a b := a.down ⟶[V] b.down
  id a := eId V a.down
  comp a b c := eComp V a.down b.down c.down
  id_comp a b := EnrichedCategory.id_comp a.down b.down
  comp_id a b := EnrichedCategory.comp_id a.down b.down
  assoc a b c d := EnrichedCategory.assoc a.down b.down c.down d.down

/-- Lift a `VMonoidalCategory V C` structure to `ULift.{u} C`. -/
scoped instance instVMonoidalCategoryULift (V : Type v) [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] (C : Type u₁) [VMonoidalCategory V C] :
    VMonoidalCategory V (ULift.{u} C) where
  tensorUnit := ULift.up (vUnit V C)
  tensorObj a b := ULift.up (vTensor V a.down b.down)
  tensorHom a b c d := eTensorHom V a.down b.down c.down d.down
  one_tensor a := ULift.ext (vUnit_tensor V a.down)
  tensor_one a := ULift.ext (tensor_vUnit V a.down)
  tensor_assoc a b c := ULift.ext (vTensor_assoc V a.down b.down c.down)
  left_unitality a b := e_left_unitality V a.down b.down
  right_unitality a b := e_right_unitality V a.down b.down
  tensor_id a b := e_tensor_id V a.down b.down
  tensor_assoc_hom a b c d e f := e_tensor_assoc_hom V a.down b.down c.down d.down e.down f.down
  braided_interchange a b c d e f :=
    e_braided_interchange V a.down b.down c.down d.down e.down f.down

@[simp] theorem ulift_hom_eq (V : Type v) [Category.{w} V] [MonoidalCategory V]
    {C : Type u₁} [EnrichedCategory V C] (a b : ULift.{u} C) :
    (a ⟶[V] b) = (a.down ⟶[V] b.down) := rfl
@[simp] theorem ulift_eId_eq (V : Type v) [Category.{w} V] [MonoidalCategory V]
    {C : Type u₁} [EnrichedCategory V C] (a : ULift.{u} C) : eId V a = eId V a.down := rfl
@[simp] theorem ulift_eComp_eq (V : Type v) [Category.{w} V] [MonoidalCategory V]
    {C : Type u₁} [EnrichedCategory V C] (a b c : ULift.{u} C) :
    eComp V a b c = eComp V a.down b.down c.down := rfl
@[simp] theorem ulift_vUnit_eq (V : Type v) [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] (C : Type u₁) [VMonoidalCategory V C] :
    vUnit V (ULift.{u} C) = ULift.up (vUnit V C) := rfl
@[simp] theorem ulift_vTensor_eq (V : Type v) [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] {C : Type u₁} [VMonoidalCategory V C] (a b : ULift.{u} C) :
    vTensor V a b = ULift.up (vTensor V a.down b.down) := rfl
@[simp] theorem ulift_eTensorHom_eq (V : Type v) [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] {C : Type u₁} [VMonoidalCategory V C] (a b c d : ULift.{u} C) :
    eTensorHom V a b c d = eTensorHom V a.down b.down c.down d.down := rfl

end ULiftBridge

end SelfEnrichedSection

end Papers.arxiv_1701_00567
