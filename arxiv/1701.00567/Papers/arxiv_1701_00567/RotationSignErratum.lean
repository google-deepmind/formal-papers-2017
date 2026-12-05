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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_1701_00567.SelfEnriched
public import Papers.arxiv_1701_00567.RotationLeftDualEquiv

import Mathlib.Tactic.FinCases

/-!
# Section 2.7: Rotation-Duality Braiding-Sign Counterexample

Constructs the concrete non-symmetric pointed braided rigid strict monoidal category
`PointedZ3` ($\mathrm{Vec}_{\mathbb{Z}/3\mathbb{Z}}^{\chi}$ over $\mathbb{F}_7$ with braiding
scalar $2^{g h} \in \mathbb{F}_7^\times$), equips `SelfEnriched PointedZ3` with
`RigidVMonoidal` and `StrictVDualPairings`, and proves the unconditional braiding-sign
counterexample `erratum_leftDual_not_cRot_functor`: for `V = PointedZ3` and
`C = SelfEnriched PointedZ3`, the left-dual star assignment `leftDualStarMap` fails the
`EnrichedFunctor.map_comp` equation into `CRot V C = Rotate V 1 1 C` (`enriched.tex:1545-1565`),
whereas `leftDualFunctor` maps into `Rotate V (-1) (-1) C` (`leftDualEquiv`) and
`rightDualFunctor` maps into `CRot V C` (`rightDualEquiv`).

## Main declarations

- `Papers.arxiv_1701_00567.PointedZ3`, `Papers.arxiv_1701_00567.PointedZ3Hom`: concrete pointed
  braided rigid strict monoidal category over $\mathbb{Z}/3\mathbb{Z}$ with $\mathbb{F}_7$
  scalars and bicharacter braiding $2^{gh}$.
- `Papers.arxiv_1701_00567.pointedZ3_not_symmetric`: proof that `PointedZ3` is genuinely
  non-symmetric braided.
- `Papers.arxiv_1701_00567.instRigidVMonoidalSelfEnrichedPointedZ3`,
  `Papers.arxiv_1701_00567.instStrictVDualPairingsSelfEnrichedPointedZ3`,
  `Papers.arxiv_1701_00567.strictVDualPairings_witness`: rigid `V`-monoidal and strict dual
  pairing instances on `SelfEnriched PointedZ3`, plus non-degenerate joint witness.
- `Papers.arxiv_1701_00567.erratum_leftDual_not_cRot_functor`: unconditional braiding-sign
  counterexample separating `leftDualStarMap` into `CRot V C` from `Rotate V (-1) (-1) C`.

## Source correspondence

- `enriched.tex`, Section 2.7 (Rigidity, lines 1538–1614,
  `arXiv:1701.00567v1`).

## Formalization notes

- In `enriched.tex:1545-1565`, Morrison and Penneys state that the left-dual star map
  $c \mapsto c^*$ defines an equivalence $\mathcal{C} \simeq \mathcal{C}^{\mathrm{rot}}$
  (`CRot V C = Rotate V 1 1 C`). `erratum_leftDual_not_cRot_functor` proves that for
  `V = PointedZ3` and `C = SelfEnriched PointedZ3`, `leftDualStarMap` violates enriched
  composition into `CRot V C`, whereas `leftDualFunctor` lands in `Rotate V (-1) (-1) C` and
  `rightDualFunctor` lands in `CRot V C`.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory

namespace Papers.arxiv_1701_00567

/-! ### 1. Pointed Braided Strict Monoidal Category `PointedZ3` -/

section PointedZ3Category

/-- Objects of the pointed braided category `Vec_{ℤ/3ℤ}^χ` over `𝔽₇`. -/
@[ext]
structure PointedZ3 : Type where
  /-- Underlying element of `ℤ/3ℤ`. -/
  val : ZMod 3
  deriving DecidableEq

/-- Morphisms in `PointedZ3`: scalar multiples of the identity when objects agree, empty
otherwise. -/
@[ext]
structure PointedZ3Hom (g h : PointedZ3) : Type where
  /-- Proof that source and target objects agree. -/
  eq : g = h
  /-- Scalar coefficient in `𝔽₇`. -/
  coeff : ZMod 7

theorem pointedZ3Hom_ext_iff {g h : PointedZ3} {f k : PointedZ3Hom g h} :
    f = k ↔ f.coeff = k.coeff :=
  ⟨congrArg PointedZ3Hom.coeff, fun hc ↦ PointedZ3Hom.ext hc⟩

/-- Braiding scalar `2^(g.val * h.val) ∈ 𝔽₇` on `PointedZ3`. -/
@[expose] def braidCoeff (g h : PointedZ3) : ZMod 7 :=
  (2 : ZMod 7) ^ (g.val.val * h.val.val)

/-- Inverse braiding scalar `4^(g.val * h.val) ∈ 𝔽₇` on `PointedZ3`. -/
@[expose] def invBraidCoeff (g h : PointedZ3) : ZMod 7 :=
  (4 : ZMod 7) ^ (g.val.val * h.val.val)

private lemma braidCoeff_mul_inv (g h : PointedZ3) :
    braidCoeff g h * invBraidCoeff g h = 1 := by
  rcases g with ⟨g⟩; rcases h with ⟨h⟩
  fin_cases g <;> fin_cases h <;> decide

private lemma inv_mul_braidCoeff (g h : PointedZ3) :
    invBraidCoeff g h * braidCoeff g h = 1 := by
  rw [mul_comm]; exact braidCoeff_mul_inv g h

private lemma braidCoeff_add_left (g₁ g₂ h : PointedZ3) :
    braidCoeff ⟨g₁.val + g₂.val⟩ h = braidCoeff g₁ h * braidCoeff g₂ h := by
  rcases g₁ with ⟨g₁⟩; rcases g₂ with ⟨g₂⟩; rcases h with ⟨h⟩
  fin_cases g₁ <;> fin_cases g₂ <;> fin_cases h <;> decide

private lemma braidCoeff_add_right (g h₁ h₂ : PointedZ3) :
    braidCoeff g ⟨h₁.val + h₂.val⟩ = braidCoeff g h₁ * braidCoeff g h₂ := by
  rcases g with ⟨g⟩; rcases h₁ with ⟨h₁⟩; rcases h₂ with ⟨h₂⟩
  fin_cases g <;> fin_cases h₁ <;> fin_cases h₂ <;> decide

/-- Category instance on `PointedZ3`. -/
instance instCategoryPointedZ3 : Category.{0} PointedZ3 where
  Hom g h := PointedZ3Hom g h
  id _ := ⟨rfl, 1⟩
  comp f k := ⟨f.eq.trans k.eq, f.coeff * k.coeff⟩
  id_comp f := pointedZ3Hom_ext_iff.mpr (one_mul f.coeff)
  comp_id f := pointedZ3Hom_ext_iff.mpr (mul_one f.coeff)
  assoc f k m := pointedZ3Hom_ext_iff.mpr (mul_assoc f.coeff k.coeff m.coeff)

@[simp] theorem pointedZ3_id_coeff (g : PointedZ3) : (𝟙 g : PointedZ3Hom g g).coeff = 1 := rfl
@[simp] theorem pointedZ3_comp_coeff {g h k : PointedZ3} (f : g ⟶ h) (m : h ⟶ k) :
    (f ≫ m).coeff = f.coeff * m.coeff := rfl
@[simp] theorem pointedZ3_eqToHom_coeff {g h : PointedZ3} (heq : g = h) :
    (eqToHom heq : g ⟶ h).coeff = 1 := by subst heq; rfl

/-- Monoidal category instance on `PointedZ3`. -/
instance instMonoidalCategoryPointedZ3 : MonoidalCategory PointedZ3 where
  tensorObj g h := ⟨g.val + h.val⟩
  whiskerLeft g _ _ f :=
    { eq := congrArg (fun x : PointedZ3 ↦ PointedZ3.mk (g.val + x.val)) f.eq
      coeff := f.coeff }
  whiskerRight f h :=
    { eq := congrArg (fun x : PointedZ3 ↦ PointedZ3.mk (x.val + h.val)) f.eq
      coeff := f.coeff }
  tensorHom f k :=
    { eq := congrArg₂ (fun x y : PointedZ3 ↦ PointedZ3.mk (x.val + y.val)) f.eq k.eq
      coeff := f.coeff * k.coeff }
  tensorUnit := ⟨0⟩
  associator g h k :=
    { hom := ⟨congrArg PointedZ3.mk (add_assoc g.val h.val k.val), 1⟩
      inv := ⟨congrArg PointedZ3.mk (add_assoc g.val h.val k.val).symm, 1⟩
      hom_inv_id := pointedZ3Hom_ext_iff.mpr (mul_one 1)
      inv_hom_id := pointedZ3Hom_ext_iff.mpr (mul_one 1) }
  leftUnitor g :=
    { hom := ⟨congrArg PointedZ3.mk (zero_add g.val), 1⟩
      inv := ⟨congrArg PointedZ3.mk (zero_add g.val).symm, 1⟩
      hom_inv_id := pointedZ3Hom_ext_iff.mpr (mul_one 1)
      inv_hom_id := pointedZ3Hom_ext_iff.mpr (mul_one 1) }
  rightUnitor g :=
    { hom := ⟨congrArg PointedZ3.mk (add_zero g.val), 1⟩
      inv := ⟨congrArg PointedZ3.mk (add_zero g.val).symm, 1⟩
      hom_inv_id := pointedZ3Hom_ext_iff.mpr (mul_one 1)
      inv_hom_id := pointedZ3Hom_ext_iff.mpr (mul_one 1) }
  tensorHom_def _ _ := pointedZ3Hom_ext_iff.mpr rfl
  id_tensorHom_id _ _ := pointedZ3Hom_ext_iff.mpr (mul_one 1)
  tensorHom_comp_tensorHom f₁ f₂ k₁ k₂ :=
    pointedZ3Hom_ext_iff.mpr (mul_mul_mul_comm f₁.coeff f₂.coeff k₁.coeff k₂.coeff)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := by
    apply pointedZ3Hom_ext_iff.mpr
    change (f₁.coeff * f₂.coeff) * f₃.coeff * 1 = 1 * (f₁.coeff * (f₂.coeff * f₃.coeff))
    simp [mul_assoc]
  leftUnitor_naturality _ := by apply pointedZ3Hom_ext_iff.mpr; simp
  rightUnitor_naturality _ := by apply pointedZ3Hom_ext_iff.mpr; simp
  pentagon _ _ _ _ := pointedZ3Hom_ext_iff.mpr rfl
  triangle _ _ := pointedZ3Hom_ext_iff.mpr rfl

@[simp] theorem pointedZ3_tensorUnit_val : (𝟙_ PointedZ3).val = 0 := rfl
@[simp] theorem pointedZ3_tensorObj_val (g h : PointedZ3) : (g ⊗ h).val = g.val + h.val := rfl
@[simp] theorem pointedZ3_whiskerLeft_coeff (g : PointedZ3) {h k : PointedZ3} (f : h ⟶ k) :
    (g ◁ f).coeff = f.coeff := rfl
@[simp] theorem pointedZ3_whiskerRight_coeff {g h : PointedZ3} (f : g ⟶ h) (k : PointedZ3) :
    (f ▷ k).coeff = f.coeff := rfl
@[simp] theorem pointedZ3_tensorHom_coeff {g₁ h₁ g₂ h₂ : PointedZ3} (f : g₁ ⟶ h₁) (k : g₂ ⟶ h₂) :
    (f ⊗ₘ k).coeff = f.coeff * k.coeff := rfl
@[simp] theorem pointedZ3_associator_hom_coeff (g h k : PointedZ3) :
    (α_ g h k).hom.coeff = 1 := rfl
@[simp] theorem pointedZ3_associator_inv_coeff (g h k : PointedZ3) :
    (α_ g h k).inv.coeff = 1 := rfl
@[simp] theorem pointedZ3_leftUnitor_hom_coeff (g : PointedZ3) :
    (λ_ g).hom.coeff = 1 := rfl
@[simp] theorem pointedZ3_leftUnitor_inv_coeff (g : PointedZ3) :
    (λ_ g).inv.coeff = 1 := rfl
@[simp] theorem pointedZ3_rightUnitor_hom_coeff (g : PointedZ3) :
    (ρ_ g).hom.coeff = 1 := rfl
@[simp] theorem pointedZ3_rightUnitor_inv_coeff (g : PointedZ3) :
    (ρ_ g).inv.coeff = 1 := rfl

/-- `PointedZ3` is a strict monoidal category. -/
instance instIsStrictMonoidalPointedZ3 : IsStrictMonoidal PointedZ3 where
  tensorObj_assoc g h k := PointedZ3.ext (add_assoc g.val h.val k.val)
  tensorUnit_tensorObj g := PointedZ3.ext (zero_add g.val)
  tensorObj_tensorUnit g := PointedZ3.ext (add_zero g.val)
  associator_eq_eqToIso _ _ _ := Iso.ext (by apply pointedZ3Hom_ext_iff.mpr; simp)
  leftUnitor_eq_eqToIso _ := Iso.ext (by apply pointedZ3Hom_ext_iff.mpr; simp)
  rightUnitor_eq_eqToIso _ := Iso.ext (by apply pointedZ3Hom_ext_iff.mpr; simp)

/-- Braided monoidal category instance on `PointedZ3` with braiding scalar `2^(g.val * h.val)`. -/
instance instBraidedCategoryPointedZ3 : BraidedCategory PointedZ3 where
  braiding g h :=
    { hom := ⟨PointedZ3.ext (add_comm g.val h.val), braidCoeff g h⟩
      inv := ⟨PointedZ3.ext (add_comm h.val g.val), invBraidCoeff g h⟩
      hom_inv_id := by exact pointedZ3Hom_ext_iff.mpr (braidCoeff_mul_inv g h)
      inv_hom_id := by exact pointedZ3Hom_ext_iff.mpr (inv_mul_braidCoeff g h) }
  braiding_naturality_left {g₁ g₂} f h := by
    rcases f with ⟨rfl, c⟩
    exact pointedZ3Hom_ext_iff.mpr (mul_comm c _)
  braiding_naturality_right g {h₁ h₂} f := by
    rcases f with ⟨rfl, c⟩
    exact pointedZ3Hom_ext_iff.mpr (mul_comm c _)
  hexagon_forward g h k := by
    apply pointedZ3Hom_ext_iff.mpr
    simp only [pointedZ3_comp_coeff, pointedZ3_associator_hom_coeff,
      pointedZ3_whiskerRight_coeff, pointedZ3_whiskerLeft_coeff, one_mul, mul_one]
    exact braidCoeff_add_right g h k
  hexagon_reverse g h k := by
    apply pointedZ3Hom_ext_iff.mpr
    simp only [pointedZ3_comp_coeff, pointedZ3_associator_inv_coeff,
      pointedZ3_whiskerRight_coeff, pointedZ3_whiskerLeft_coeff, one_mul, mul_one]
    exact (braidCoeff_add_left g h k).trans (mul_comm _ _)

@[simp] theorem pointedZ3_braiding_hom_coeff (g h : PointedZ3) :
    (β_ g h).hom.coeff = braidCoeff g h := rfl
@[simp] theorem pointedZ3_braiding_inv_coeff (g h : PointedZ3) :
    (β_ g h).inv.coeff = invBraidCoeff g h := rfl

/-- `PointedZ3` is not symmetric braided: at `g = h = ⟨1⟩`, `β_{1,1} ≫ β_{1,1}` has scalar
`2 * 2 = 4 ≠ 1` in `𝔽₇`. -/
theorem pointedZ3_not_symmetric :
    ¬ ∀ X Y : PointedZ3, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  intro h
  have h11 := congrArg PointedZ3Hom.coeff (h ⟨1⟩ ⟨1⟩)
  simp only [pointedZ3_comp_coeff, pointedZ3_braiding_hom_coeff, pointedZ3_id_coeff] at h11
  revert h11
  decide

end PointedZ3Category

/-! ### 2. Strict Rigid Structure on `PointedZ3` -/

section PointedZ3Rigid

/-- Left rigid instance on `PointedZ3` with `ᘁ⟨g⟩ = ⟨-g⟩`. -/
instance instLeftRigidCategoryPointedZ3 : LeftRigidCategory PointedZ3 where
  leftDual g :=
    { leftDual := ⟨-g.val⟩
      exact :=
        { coevaluation' :=
            { eq := PointedZ3.ext (neg_add_cancel g.val).symm
              coeff := 1 }
          evaluation' :=
            { eq := PointedZ3.ext (add_neg_cancel g.val)
              coeff := 1 }
          coevaluation_evaluation' := by apply pointedZ3Hom_ext_iff.mpr; simp
          evaluation_coevaluation' := by apply pointedZ3Hom_ext_iff.mpr; simp } }

/-- Right rigid instance on `PointedZ3` with `⟨g⟩ᘁ = ⟨-g⟩`. -/
instance instRightRigidCategoryPointedZ3 : RightRigidCategory PointedZ3 where
  rightDual g :=
    { rightDual := ⟨-g.val⟩
      exact :=
        { coevaluation' :=
            { eq := PointedZ3.ext (add_neg_cancel g.val).symm
              coeff := 1 }
          evaluation' :=
            { eq := PointedZ3.ext (neg_add_cancel g.val)
              coeff := 1 }
          coevaluation_evaluation' := by apply pointedZ3Hom_ext_iff.mpr; simp
          evaluation_coevaluation' := by apply pointedZ3Hom_ext_iff.mpr; simp } }

/-- Rigid category instance on `PointedZ3`. -/
instance instRigidCategoryPointedZ3 : RigidCategory PointedZ3 where

@[simp] theorem pointedZ3_leftDual_val (g : PointedZ3) : (ᘁg : PointedZ3).val = -g.val := rfl
@[simp] theorem pointedZ3_rightDual_val (g : PointedZ3) : (gᘁ : PointedZ3).val = -g.val := rfl
@[simp] theorem pointedZ3_left_coev_coeff (g : PointedZ3) : (η_ (ᘁg) g).coeff = 1 := rfl
@[simp] theorem pointedZ3_left_ev_coeff (g : PointedZ3) : (ε_ (ᘁg) g).coeff = 1 := rfl
@[simp] theorem pointedZ3_right_coev_coeff (g : PointedZ3) : (η_ g (gᘁ)).coeff = 1 := rfl
@[simp] theorem pointedZ3_right_ev_coeff (g : PointedZ3) : (ε_ g (gᘁ)).coeff = 1 := rfl

private lemma pointedZ3_exactTensor_coev_coeff {X₁ X₂ Y₁ Y₂ : PointedZ3}
    (p₁ : ExactPairing X₁ Y₁) (p₂ : ExactPairing X₂ Y₂)
    (h₁ : p₁.coevaluation'.coeff = 1) (h₂ : p₂.coevaluation'.coeff = 1) :
    (@ExactPairing.tensor PointedZ3 _ _ X₁ X₂ Y₁ Y₂ p₁ p₂).coevaluation'.coeff = 1 := by
  let _ := p₁; let _ := p₂
  have hc1 : (⊗𝟙 : X₁ ⊗ Y₁ ≅ (X₁ ⊗ 𝟙_ PointedZ3) ⊗ Y₁).hom = (ρ_ X₁).inv ▷ Y₁ := by
    monoidal_coherence
  have hc2 : (⊗𝟙 : (X₁ ⊗ X₂ ⊗ Y₂) ⊗ Y₁ ≅ (X₁ ⊗ X₂) ⊗ Y₂ ⊗ Y₁).hom =
      (α_ X₁ (X₂ ⊗ Y₂) Y₁).hom ≫ X₁ ◁ (α_ X₂ Y₂ Y₁).hom ≫ (α_ X₁ X₂ (Y₂ ⊗ Y₁)).inv := by
    monoidal_coherence
  change (@ExactPairing.coevaluation PointedZ3 _ _ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)
    (@ExactPairing.tensor PointedZ3 _ _ X₁ X₂ Y₁ Y₂ p₁ p₂)).coeff = 1
  rw [@ExactPairing.tensor_coevaluation PointedZ3 _ _ X₁ X₂ Y₁ Y₂ p₁ p₂]
  change (η_ X₁ Y₁ ≫ (⊗𝟙 : X₁ ⊗ Y₁ ≅ (X₁ ⊗ 𝟙_ PointedZ3) ⊗ Y₁).hom ≫
    (X₁ ◁ η_ X₂ Y₂) ▷ Y₁ ≫ (⊗𝟙 : (X₁ ⊗ X₂ ⊗ Y₂) ⊗ Y₁ ≅ (X₁ ⊗ X₂) ⊗ Y₂ ⊗ Y₁).hom ≫
    𝟙 ((X₁ ⊗ X₂) ⊗ Y₂ ⊗ Y₁)).coeff = 1
  rw [hc1, hc2]
  simp only [pointedZ3_comp_coeff, pointedZ3_whiskerLeft_coeff, pointedZ3_whiskerRight_coeff,
    pointedZ3_rightUnitor_inv_coeff, pointedZ3_associator_hom_coeff,
    pointedZ3_associator_inv_coeff, pointedZ3_id_coeff]
  change (p₁.coevaluation'.coeff * (1 * (p₂.coevaluation'.coeff * (1 * 1 * 1 * 1)))) = 1
  rw [h₁, h₂]; decide

private lemma pointedZ3_exactTensor_ev_coeff {X₁ X₂ Y₁ Y₂ : PointedZ3}
    (p₁ : ExactPairing X₁ Y₁) (p₂ : ExactPairing X₂ Y₂)
    (h₁ : p₁.evaluation'.coeff = 1) (h₂ : p₂.evaluation'.coeff = 1) :
    (@ExactPairing.tensor PointedZ3 _ _ X₁ X₂ Y₁ Y₂ p₁ p₂).evaluation'.coeff = 1 := by
  let _ := p₁; let _ := p₂
  have he1 : (⊗𝟙 : (Y₂ ⊗ Y₁) ⊗ X₁ ⊗ X₂ ≅ Y₂ ⊗ (Y₁ ⊗ X₁) ⊗ X₂).hom =
      (α_ Y₂ Y₁ (X₁ ⊗ X₂)).hom ≫ Y₂ ◁ (α_ Y₁ X₁ X₂).inv := by monoidal_coherence
  have he2 : (⊗𝟙 : Y₂ ⊗ 𝟙_ PointedZ3 ⊗ X₂ ≅ Y₂ ⊗ X₂).hom = Y₂ ◁ (λ_ X₂).hom := by
    monoidal_coherence
  change (@ExactPairing.evaluation PointedZ3 _ _ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)
    (@ExactPairing.tensor PointedZ3 _ _ X₁ X₂ Y₁ Y₂ p₁ p₂)).coeff = 1
  rw [@ExactPairing.tensor_evaluation PointedZ3 _ _ X₁ X₂ Y₁ Y₂ p₁ p₂]
  change (𝟙 ((Y₂ ⊗ Y₁) ⊗ X₁ ⊗ X₂) ≫
    (⊗𝟙 : (Y₂ ⊗ Y₁) ⊗ X₁ ⊗ X₂ ≅ Y₂ ⊗ (Y₁ ⊗ X₁) ⊗ X₂).hom ≫
    Y₂ ◁ (ε_ X₁ Y₁ ▷ X₂) ≫ (⊗𝟙 : Y₂ ⊗ 𝟙_ PointedZ3 ⊗ X₂ ≅ Y₂ ⊗ X₂).hom ≫
    ε_ X₂ Y₂).coeff = 1
  rw [he1, he2]
  simp only [pointedZ3_comp_coeff, pointedZ3_whiskerLeft_coeff, pointedZ3_whiskerRight_coeff,
    pointedZ3_leftUnitor_hom_coeff, pointedZ3_associator_hom_coeff,
    pointedZ3_associator_inv_coeff, pointedZ3_id_coeff]
  change (1 * (1 * 1 * (p₁.evaluation'.coeff * (1 * p₂.evaluation'.coeff)))) = 1
  rw [h₁, h₂]; decide

/-- `PointedZ3` has strict duals (`-(g + h) = -h + -g`). -/
instance instStrictDualsPointedZ3 : StrictDuals PointedZ3 where
  leftDual_one := PointedZ3.ext neg_zero
  leftDual_tensor g h := PointedZ3.ext ((neg_add g.val h.val).trans (add_comm (-g.val) (-h.val)))
  rightDual_one := PointedZ3.ext neg_zero
  rightDual_tensor g h := PointedZ3.ext ((neg_add g.val h.val).trans (add_comm (-g.val) (-h.val)))

/-- `PointedZ3` satisfies `StrictLeftDualPairings`. -/
instance instStrictLeftDualPairingsPointedZ3 : StrictLeftDualPairings PointedZ3 where
  leftDual_unit := PointedZ3.ext neg_zero
  left_coev_one := pointedZ3Hom_ext_iff.mpr rfl
  left_ev_one := pointedZ3Hom_ext_iff.mpr rfl
  left_coev_tensor g h := by
    apply pointedZ3Hom_ext_iff.mpr
    rw [pointedZ3_comp_coeff, pointedZ3_eqToHom_coeff, mul_one,
      pointedZ3_exactTensor_coev_coeff _ _ rfl rfl]
    rfl
  left_ev_tensor g h := by
    apply pointedZ3Hom_ext_iff.mpr
    rw [pointedZ3_comp_coeff, pointedZ3_eqToHom_coeff, one_mul,
      pointedZ3_exactTensor_ev_coeff _ _ rfl rfl]
    rfl

end PointedZ3Rigid

/-! ### 3. Rigid `V`-Monoidal Structure and `StrictVDualPairings` on `SelfEnriched PointedZ3` -/

section SelfEnrichedPointedZ3

private lemma selfEnrichedPointedZ3_eId_coeff (a : SelfEnriched PointedZ3) :
    (eId PointedZ3 a).coeff = 1 := by
  have h := congrArg PointedZ3Hom.coeff (SelfEnriched.eId_def a)
  exact h.trans (pointedZ3_left_coev_coeff a.to)

private lemma selfEnrichedPointedZ3_eComp_coeff (a b c : SelfEnriched PointedZ3) :
    (eComp PointedZ3 a b c).coeff = 1 := by
  have h := congrArg PointedZ3Hom.coeff (SelfEnriched.eComp_def a b c)
  refine h.trans ?_
  change ((α_ (ᘁa.to : PointedZ3) b.to ((ᘁb.to : PointedZ3) ⊗ c.to)).hom ≫
    ((ᘁa.to : PointedZ3) ◁ ((α_ b.to (ᘁb.to : PointedZ3) c.to).inv ≫
      (ε_ (ᘁb.to : PointedZ3) b.to ▷ c.to) ≫ (λ_ c.to).hom))).coeff = 1
  simp only [pointedZ3_comp_coeff, pointedZ3_associator_hom_coeff, pointedZ3_whiskerLeft_coeff,
    pointedZ3_associator_inv_coeff, pointedZ3_whiskerRight_coeff, pointedZ3_left_ev_coeff,
    pointedZ3_leftUnitor_hom_coeff]
  decide

private lemma selfEnrichedPointedZ3_eTensorHom_coeff (a b c d : SelfEnriched PointedZ3) :
    (eTensorHom PointedZ3 a b c d).coeff =
      invBraidCoeff (ᘁb.to : PointedZ3) ((ᘁa.to : PointedZ3) ⊗ c.to) := by
  have h := congrArg PointedZ3Hom.coeff (SelfEnriched.eTensorHom_def a b c d)
  refine h.trans ?_
  change ((α_ ((ᘁa.to : PointedZ3) ⊗ c.to) (ᘁb.to : PointedZ3) d.to).inv ≫
    ((β_ (ᘁb.to : PointedZ3) ((ᘁa.to : PointedZ3) ⊗ c.to)).inv ▷ d.to) ≫
    ((α_ (ᘁb.to : PointedZ3) (ᘁa.to : PointedZ3) c.to).inv ▷ d.to) ≫
    (α_ ((ᘁb.to : PointedZ3) ⊗ (ᘁa.to : PointedZ3)) c.to d.to).hom ≫
    eqToHom (congrArg (· ⊗ (c.to ⊗ d.to))
      (StrictDuals.leftDual_tensor a.to b.to).symm)).coeff =
    invBraidCoeff (ᘁb.to : PointedZ3) ((ᘁa.to : PointedZ3) ⊗ c.to)
  simp only [pointedZ3_comp_coeff, pointedZ3_associator_inv_coeff, pointedZ3_whiskerRight_coeff,
    pointedZ3_braiding_inv_coeff, pointedZ3_associator_hom_coeff, pointedZ3_eqToHom_coeff,
    one_mul, mul_one]

private lemma selfEnrichedPointedZ3_unitComp_coeff {a b c : SelfEnriched PointedZ3}
    (f : 𝟙_ PointedZ3 ⟶ (a ⟶[PointedZ3] b))
    (g : 𝟙_ PointedZ3 ⟶ (b ⟶[PointedZ3] c)) :
    (unitComp PointedZ3 f g).coeff = f.coeff * g.coeff := by
  rw [unitComp_def]
  simp only [pointedZ3_comp_coeff, pointedZ3_leftUnitor_inv_coeff, pointedZ3_tensorHom_coeff,
    selfEnrichedPointedZ3_eComp_coeff, one_mul, mul_one]

private lemma selfEnrichedPointedZ3_unitTensor_coeff {a b c d : SelfEnriched PointedZ3}
    (f : 𝟙_ PointedZ3 ⟶ (a ⟶[PointedZ3] c))
    (g : 𝟙_ PointedZ3 ⟶ (b ⟶[PointedZ3] d)) :
    (unitTensor PointedZ3 f g).coeff =
      (f.coeff * g.coeff) * invBraidCoeff (ᘁb.to : PointedZ3) ((ᘁa.to : PointedZ3) ⊗ c.to) := by
  rw [unitTensor_def]
  simp only [pointedZ3_comp_coeff, pointedZ3_leftUnitor_inv_coeff, pointedZ3_tensorHom_coeff,
    selfEnrichedPointedZ3_eTensorHom_coeff, one_mul]

private lemma selfEnrichedPointedZ3_eHomCast_coeff {a a' b b' : SelfEnriched PointedZ3}
    (ha : a = a') (hb : b = b') :
    (eHomCast PointedZ3 ha hb).coeff = 1 := by
  subst ha hb; rfl

private lemma invBraidCoeff_unit_right (x : PointedZ3) :
    invBraidCoeff x (𝟙_ PointedZ3) = 1 := by
  rcases x with ⟨x⟩; fin_cases x <;> decide

private lemma invBraidCoeff_unit_left (y : PointedZ3) :
    invBraidCoeff (𝟙_ PointedZ3) y = 1 := by
  rcases y with ⟨y⟩; fin_cases y <;> decide

private lemma invBraidCoeff_zero_right (x : PointedZ3) : invBraidCoeff x ⟨0⟩ = 1 :=
  invBraidCoeff_unit_right x

private lemma invBraidCoeff_eq_one_of_val_right {x y : PointedZ3} (hy : y.val = 0) :
    invBraidCoeff x y = 1 := by
  have : y = ⟨0⟩ := PointedZ3.ext hy
  rw [this]
  exact invBraidCoeff_zero_right x

/-- Left-rigid `PointedZ3`-monoidal instance on `SelfEnriched PointedZ3`. -/
instance instLeftRigidVMonoidalSelfEnrichedPointedZ3 :
    LeftRigidVMonoidal PointedZ3 (SelfEnriched PointedZ3) where
  leftDual a := SelfEnriched.of ⟨-a.to.val⟩
  leftExact a :=
    { coev :=
        { eq := by
            rw [SelfEnriched.hom_def, SelfEnriched.vUnit_eq, SelfEnriched.vTensor_eq]
            exact PointedZ3.ext (by simp [neg_add_cancel])
          coeff := 1 }
      ev :=
        { eq := by
            rw [SelfEnriched.hom_def, SelfEnriched.vUnit_eq, SelfEnriched.vTensor_eq]
            exact PointedZ3.ext (by simp [add_neg_cancel])
          coeff := 1 }
      coev_ev := by
        apply pointedZ3Hom_ext_iff.mpr
        rw [selfEnrichedPointedZ3_unitComp_coeff, pointedZ3_comp_coeff, pointedZ3_comp_coeff,
          selfEnrichedPointedZ3_unitTensor_coeff, selfEnrichedPointedZ3_unitTensor_coeff,
          selfEnrichedPointedZ3_eId_coeff, selfEnrichedPointedZ3_eHomCast_coeff,
          selfEnrichedPointedZ3_eHomCast_coeff]
        dsimp only
        rw [SelfEnriched.vTensor_eq, SelfEnriched.vUnit_eq]
        have hz : (a.to ⊗ ⟨-a.to.val⟩) = ⟨0⟩ := PointedZ3.ext (add_neg_cancel a.to.val)
        have h0 : (ᘁ(⟨0⟩ : PointedZ3) : PointedZ3) = ⟨0⟩ := PointedZ3.ext neg_zero
        change ((1 * 1 * invBraidCoeff (ᘁ(𝟙_ PointedZ3) : PointedZ3)
            ((ᘁa.to : PointedZ3) ⊗ a.to)) * 1) *
          ((1 * 1 * invBraidCoeff (ᘁa.to : PointedZ3)
            ((ᘁ(a.to ⊗ ⟨-a.to.val⟩) : PointedZ3) ⊗ 𝟙_ PointedZ3)) * 1) = 1
        rw [hz, StrictDuals.leftDual_one, IsStrictMonoidal.tensorObj_tensorUnit, h0,
          invBraidCoeff_unit_left, invBraidCoeff_zero_right]
        decide
      ev_coev := by
        apply pointedZ3Hom_ext_iff.mpr
        rw [selfEnrichedPointedZ3_unitComp_coeff, pointedZ3_comp_coeff, pointedZ3_comp_coeff,
          selfEnrichedPointedZ3_unitTensor_coeff, selfEnrichedPointedZ3_unitTensor_coeff,
          selfEnrichedPointedZ3_eId_coeff, selfEnrichedPointedZ3_eHomCast_coeff,
          selfEnrichedPointedZ3_eHomCast_coeff]
        dsimp only
        rw [SelfEnriched.vTensor_eq, SelfEnriched.vUnit_eq]
        have hz : (⟨-a.to.val⟩ ⊗ a.to) = ⟨0⟩ := PointedZ3.ext (neg_add_cancel a.to.val)
        have haa : ((ᘁ(⟨-a.to.val⟩ : PointedZ3) : PointedZ3) ⊗ ⟨-a.to.val⟩) = ⟨0⟩ :=
          PointedZ3.ext (neg_add_cancel (-a.to.val))
        change ((1 * 1 * invBraidCoeff (ᘁ(⟨-a.to.val⟩ : PointedZ3) : PointedZ3)
            ((ᘁ(𝟙_ PointedZ3) : PointedZ3) ⊗ (⟨-a.to.val⟩ ⊗ a.to))) * 1) *
          ((1 * 1 * invBraidCoeff (ᘁ(a.to ⊗ ⟨-a.to.val⟩) : PointedZ3)
            ((ᘁ(⟨-a.to.val⟩ : PointedZ3) : PointedZ3) ⊗ ⟨-a.to.val⟩)) * 1) = 1
        rw [hz, StrictDuals.leftDual_one, IsStrictMonoidal.tensorUnit_tensorObj, haa,
          invBraidCoeff_zero_right, invBraidCoeff_zero_right]
        decide }

/-- Right-rigid `PointedZ3`-monoidal instance on `SelfEnriched PointedZ3`. -/
instance instRightRigidVMonoidalSelfEnrichedPointedZ3 :
    RightRigidVMonoidal PointedZ3 (SelfEnriched PointedZ3) where
  rightDual a := SelfEnriched.of ⟨-a.to.val⟩
  rightExact a :=
    { coev :=
        { eq := by
            rw [SelfEnriched.hom_def, SelfEnriched.vUnit_eq, SelfEnriched.vTensor_eq]
            exact PointedZ3.ext (by simp [add_neg_cancel])
          coeff := 1 }
      ev :=
        { eq := by
            rw [SelfEnriched.hom_def, SelfEnriched.vUnit_eq, SelfEnriched.vTensor_eq]
            exact PointedZ3.ext (by simp [neg_add_cancel])
          coeff := 1 }
      coev_ev := by
        apply pointedZ3Hom_ext_iff.mpr
        rw [selfEnrichedPointedZ3_unitComp_coeff, pointedZ3_comp_coeff, pointedZ3_comp_coeff,
          selfEnrichedPointedZ3_unitTensor_coeff, selfEnrichedPointedZ3_unitTensor_coeff,
          selfEnrichedPointedZ3_eId_coeff, selfEnrichedPointedZ3_eHomCast_coeff,
          selfEnrichedPointedZ3_eHomCast_coeff]
        dsimp only
        rw [SelfEnriched.vTensor_eq, SelfEnriched.vUnit_eq]
        have hz : (⟨-a.to.val⟩ ⊗ a.to) = ⟨0⟩ := PointedZ3.ext (neg_add_cancel a.to.val)
        have h0 : (ᘁ(⟨0⟩ : PointedZ3) : PointedZ3) = ⟨0⟩ := PointedZ3.ext neg_zero
        change ((1 * 1 * invBraidCoeff (ᘁ(𝟙_ PointedZ3) : PointedZ3)
            ((ᘁ(⟨-a.to.val⟩ : PointedZ3) : PointedZ3) ⊗ ⟨-a.to.val⟩)) * 1) *
          ((1 * 1 * invBraidCoeff (ᘁ(⟨-a.to.val⟩ : PointedZ3) : PointedZ3)
            ((ᘁ(⟨-a.to.val⟩ ⊗ a.to) : PointedZ3) ⊗ 𝟙_ PointedZ3)) * 1) = 1
        rw [hz, StrictDuals.leftDual_one, IsStrictMonoidal.tensorObj_tensorUnit, h0,
          invBraidCoeff_unit_left, invBraidCoeff_zero_right]
        decide
      ev_coev := by
        apply pointedZ3Hom_ext_iff.mpr
        rw [selfEnrichedPointedZ3_unitComp_coeff, pointedZ3_comp_coeff, pointedZ3_comp_coeff,
          selfEnrichedPointedZ3_unitTensor_coeff, selfEnrichedPointedZ3_unitTensor_coeff,
          selfEnrichedPointedZ3_eId_coeff, selfEnrichedPointedZ3_eHomCast_coeff,
          selfEnrichedPointedZ3_eHomCast_coeff]
        dsimp only
        rw [SelfEnriched.vTensor_eq, SelfEnriched.vUnit_eq]
        have hz : (a.to ⊗ ⟨-a.to.val⟩) = ⟨0⟩ := PointedZ3.ext (add_neg_cancel a.to.val)
        have haa : ((ᘁa.to : PointedZ3) ⊗ a.to) = ⟨0⟩ := PointedZ3.ext (neg_add_cancel a.to.val)
        change ((1 * 1 * invBraidCoeff (ᘁa.to : PointedZ3)
            ((ᘁ(𝟙_ PointedZ3) : PointedZ3) ⊗ (a.to ⊗ ⟨-a.to.val⟩))) * 1) *
          ((1 * 1 * invBraidCoeff (ᘁ(⟨-a.to.val⟩ ⊗ a.to) : PointedZ3)
            ((ᘁa.to : PointedZ3) ⊗ a.to)) * 1) = 1
        rw [hz, StrictDuals.leftDual_one, IsStrictMonoidal.tensorUnit_tensorObj, haa,
          invBraidCoeff_zero_right, invBraidCoeff_zero_right]
        decide }

/-- Rigid `PointedZ3`-monoidal instance on `SelfEnriched PointedZ3`. -/
instance instRigidVMonoidalSelfEnrichedPointedZ3 :
    RigidVMonoidal PointedZ3 (SelfEnriched PointedZ3) where

@[simp] theorem selfEnrichedPointedZ3_leftDual_to (a : SelfEnriched PointedZ3) :
    (leftDual PointedZ3 a).to = ⟨-a.to.val⟩ := rfl
@[simp] theorem selfEnrichedPointedZ3_rightDual_to (a : SelfEnriched PointedZ3) :
    (rightDual PointedZ3 a).to = ⟨-a.to.val⟩ := rfl
@[simp] theorem selfEnrichedPointedZ3_left_vCoev_coeff (a : SelfEnriched PointedZ3) :
    (vCoev PointedZ3 (leftDual PointedZ3 a) a).coeff = 1 := rfl
@[simp] theorem selfEnrichedPointedZ3_left_vEv_coeff (a : SelfEnriched PointedZ3) :
    (vEv PointedZ3 (leftDual PointedZ3 a) a).coeff = 1 := rfl
@[simp] theorem selfEnrichedPointedZ3_right_vCoev_coeff (a : SelfEnriched PointedZ3) :
    (vCoev PointedZ3 a (rightDual PointedZ3 a)).coeff = 1 := rfl
@[simp] theorem selfEnrichedPointedZ3_right_vEv_coeff (a : SelfEnriched PointedZ3) :
    (vEv PointedZ3 a (rightDual PointedZ3 a)).coeff = 1 := rfl

private lemma selfEnrichedPointedZ3_vExactTensor_coev_coeff {a₁ b₁ a₂ b₂ : SelfEnriched PointedZ3}
    (p₁ : VExactPairing PointedZ3 a₁ b₁) (p₂ : VExactPairing PointedZ3 a₂ b₂)
    (h₁ : p₁.coev.coeff = 1) (h₂ : p₂.coev.coeff = 1)
    (hz₁ : ((ᘁa₁.to : PointedZ3) ⊗ a₁.to) = ⟨0⟩) (hz₂ : (a₂.to ⊗ b₂.to) = ⟨0⟩) :
    (VExactPairing.tensor PointedZ3 p₁ p₂).coev.coeff = 1 := by
  change (unitComp PointedZ3 p₁.coev
    (unitTensor PointedZ3 (unitTensor PointedZ3 (eId PointedZ3 a₁) p₂.coev) (eId PointedZ3 b₁) ≫
      eHomCast PointedZ3 _ _)).coeff = 1
  rw [selfEnrichedPointedZ3_unitComp_coeff, pointedZ3_comp_coeff,
    selfEnrichedPointedZ3_unitTensor_coeff, selfEnrichedPointedZ3_unitTensor_coeff,
    selfEnrichedPointedZ3_eId_coeff, selfEnrichedPointedZ3_eId_coeff,
    selfEnrichedPointedZ3_eHomCast_coeff, h₁, h₂, mul_one, one_mul, mul_one]
  rw [invBraidCoeff_eq_one_of_val_right, invBraidCoeff_eq_one_of_val_right]
  · decide
  · simp only [pointedZ3_tensorObj_val, pointedZ3_leftDual_val]
    simp only [SelfEnriched.vUnit_eq, SelfEnriched.vTensor_eq, SelfEnriched.to_of,
      pointedZ3_tensorObj_val, pointedZ3_tensorUnit_val, add_zero]
    rw [show a₂.to.val + b₂.to.val = 0 from congrArg PointedZ3.val hz₂, add_zero, neg_add_cancel]
  · exact congrArg PointedZ3.val hz₁

private lemma selfEnrichedPointedZ3_vExactTensor_ev_coeff {a₁ b₁ a₂ b₂ : SelfEnriched PointedZ3}
    (p₁ : VExactPairing PointedZ3 a₁ b₁) (p₂ : VExactPairing PointedZ3 a₂ b₂)
    (h₁ : p₁.ev.coeff = 1) (h₂ : p₂.ev.coeff = 1)
    (hz₁ : (b₁.to ⊗ a₁.to) = ⟨0⟩) (hz₂ : ((ᘁb₂.to : PointedZ3) ⊗ b₂.to) = ⟨0⟩) :
    (VExactPairing.tensor PointedZ3 p₁ p₂).ev.coeff = 1 := by
  change (unitComp PointedZ3
    (unitTensor PointedZ3 (eId PointedZ3 b₂) (unitTensor PointedZ3 p₁.ev (eId PointedZ3 a₂)) ≫
      eHomCast PointedZ3 _ _) p₂.ev).coeff = 1
  rw [selfEnrichedPointedZ3_unitComp_coeff, pointedZ3_comp_coeff,
    selfEnrichedPointedZ3_unitTensor_coeff, selfEnrichedPointedZ3_unitTensor_coeff,
    selfEnrichedPointedZ3_eId_coeff, selfEnrichedPointedZ3_eId_coeff,
    selfEnrichedPointedZ3_eHomCast_coeff, h₁, h₂, mul_one, mul_one, one_mul]
  rw [invBraidCoeff_eq_one_of_val_right, invBraidCoeff_eq_one_of_val_right]
  · decide
  · exact congrArg PointedZ3.val hz₂
  · simp only [pointedZ3_tensorObj_val, pointedZ3_leftDual_val]
    simp only [SelfEnriched.vUnit_eq, SelfEnriched.vTensor_eq, SelfEnriched.to_of,
      pointedZ3_tensorObj_val, pointedZ3_tensorUnit_val, add_zero]
    rw [show b₁.to.val + a₁.to.val = 0 from congrArg PointedZ3.val hz₁, neg_zero]

/-- `SelfEnriched PointedZ3` satisfies `StrictVDualPairings PointedZ3`. -/
instance instStrictVDualPairingsSelfEnrichedPointedZ3 :
    StrictVDualPairings PointedZ3 (SelfEnriched PointedZ3) where
  leftDual_vUnit := by
    rw [SelfEnriched.vUnit_eq]
    exact SelfEnriched.ext (PointedZ3.ext (by simp))
  leftDual_vTensor a b := by
    rw [SelfEnriched.vTensor_eq, SelfEnriched.vTensor_eq]
    exact SelfEnriched.ext (PointedZ3.ext ((neg_add a.to.val b.to.val).trans
      (add_comm (-a.to.val) (-b.to.val))))
  rightDual_vUnit := by
    rw [SelfEnriched.vUnit_eq]
    exact SelfEnriched.ext (PointedZ3.ext (by simp))
  rightDual_vTensor a b := by
    rw [SelfEnriched.vTensor_eq, SelfEnriched.vTensor_eq]
    exact SelfEnriched.ext (PointedZ3.ext ((neg_add a.to.val b.to.val).trans
      (add_comm (-a.to.val) (-b.to.val))))
  left_coev_vUnit := pointedZ3Hom_ext_iff.mpr rfl
  left_ev_vUnit := pointedZ3Hom_ext_iff.mpr rfl
  left_coev_vTensor a b := by
    apply pointedZ3Hom_ext_iff.mpr
    rw [pointedZ3_comp_coeff, selfEnrichedPointedZ3_eHomCast_coeff, mul_one,
      selfEnrichedPointedZ3_left_vCoev_coeff]
    symm
    refine selfEnrichedPointedZ3_vExactTensor_coev_coeff _ _ rfl rfl ?_ ?_
    · exact PointedZ3.ext (neg_add_cancel _)
    · exact PointedZ3.ext (neg_add_cancel _)
  left_ev_vTensor a b := by
    apply pointedZ3Hom_ext_iff.mpr
    rw [pointedZ3_comp_coeff, selfEnrichedPointedZ3_eHomCast_coeff, mul_one,
      selfEnrichedPointedZ3_left_vEv_coeff]
    symm
    refine selfEnrichedPointedZ3_vExactTensor_ev_coeff _ _ rfl rfl ?_ ?_
    · exact PointedZ3.ext (add_neg_cancel _)
    · exact PointedZ3.ext (neg_add_cancel _)
  right_coev_vUnit := pointedZ3Hom_ext_iff.mpr rfl
  right_ev_vUnit := pointedZ3Hom_ext_iff.mpr rfl
  right_coev_vTensor a b := by
    apply pointedZ3Hom_ext_iff.mpr
    rw [pointedZ3_comp_coeff, selfEnrichedPointedZ3_eHomCast_coeff, mul_one,
      selfEnrichedPointedZ3_right_vCoev_coeff]
    symm
    refine selfEnrichedPointedZ3_vExactTensor_coev_coeff _ _ rfl rfl ?_ ?_
    · exact PointedZ3.ext (neg_add_cancel _)
    · exact PointedZ3.ext (add_neg_cancel _)
  right_ev_vTensor a b := by
    apply pointedZ3Hom_ext_iff.mpr
    rw [pointedZ3_comp_coeff, selfEnrichedPointedZ3_eHomCast_coeff, mul_one,
      selfEnrichedPointedZ3_right_vEv_coeff]
    symm
    refine selfEnrichedPointedZ3_vExactTensor_ev_coeff _ _ rfl rfl ?_ ?_
    · exact PointedZ3.ext (neg_add_cancel _)
    · exact PointedZ3.ext (neg_add_cancel _)

/-- Unconditional non-degenerate joint witness inhabiting `VMonoidalCategory`, `RigidVMonoidal`,
and `StrictVDualPairings` over a genuinely non-symmetric braided rigid strict monoidal base
category `PointedZ3`. -/
theorem strictVDualPairings_witness :
    Nonempty (VMonoidalCategory PointedZ3 (SelfEnriched PointedZ3)) ∧
      Nonempty (RigidVMonoidal PointedZ3 (SelfEnriched PointedZ3)) ∧
      Nonempty (StrictVDualPairings PointedZ3 (SelfEnriched PointedZ3)) ∧
      (¬ ∀ X Y : PointedZ3, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)) ∧
      (∃ a b : SelfEnriched PointedZ3, a ≠ b) := by
  refine ⟨⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, pointedZ3_not_symmetric,
    ⟨SelfEnriched.of ⟨0⟩, SelfEnriched.of ⟨1⟩, ?_⟩⟩
  intro h
  have hv : (0 : ZMod 3) = 1 := congrArg (fun x : SelfEnriched PointedZ3 ↦ x.to.val) h
  revert hv
  decide

end SelfEnrichedPointedZ3

/-! ### 4. Braiding-Sign Counterexample for `enriched.tex:1545-1565` -/

section RotationSignErratum

private lemma leftDualStarMap_isUnit_coeff (a b : SelfEnriched PointedZ3) :
    IsUnit (leftDualStarMap PointedZ3 a b).coeff := by
  refine ⟨⟨(leftDualStarMap PointedZ3 a b).coeff, (leftDualStarInv PointedZ3 a b).coeff, ?_, ?_⟩,
    rfl⟩
  · rw [← pointedZ3_comp_coeff, leftDualStarMap_comp_inv]; rfl
  · rw [← pointedZ3_comp_coeff, leftDualStarInv_comp_map]; rfl

/-- Unconditional braiding-sign counterexample (`enriched.tex:1545-1565`):
for `V = PointedZ3` ($\mathrm{Vec}_{\mathbb{Z}/3\mathbb{Z}}^{\chi}$) and
`C = SelfEnriched PointedZ3`, the left-dual star map `leftDualStarMap` fails the
`EnrichedFunctor.map_comp` equation into `CRot V C = Rotate V 1 1 C`.
By `eComp_comp_leftDualStarMap` (`RotationDualFunctors.lean`), `leftDualStarMap` instead
satisfies the rotated composition identity with `β⁻¹`, landing in `Rotate V (-1) (-1) C`
(`leftDualFunctor`), while `rightDualFunctor` lands in `CRot V C`. -/
theorem erratum_leftDual_not_cRot_functor :
    let V := PointedZ3
    let C := SelfEnriched PointedZ3
    ∃ a b c : C,
      eComp V a b c ≫ leftDualStarMap V a c ≫
          eqToHom (rotHom_odd_of V odd_one (leftDual V a) (leftDual V c)).symm ≠
        ((leftDualStarMap V a b ≫
            eqToHom (rotHom_odd_of V odd_one (leftDual V a) (leftDual V b)).symm) ⊗ₘ
          (leftDualStarMap V b c ≫
            eqToHom (rotHom_odd_of V odd_one (leftDual V b) (leftDual V c)).symm)) ≫
          eComp V (C := CRot V C) (Rotate.of V 1 1 (leftDual V a))
            (Rotate.of V 1 1 (leftDual V b)) (Rotate.of V 1 1 (leftDual V c)) := by
  dsimp only
  refine ⟨SelfEnriched.of ⟨0⟩, SelfEnriched.of ⟨1⟩, SelfEnriched.of ⟨2⟩, ?_⟩
  set a : SelfEnriched PointedZ3 := SelfEnriched.of ⟨0⟩
  set b : SelfEnriched PointedZ3 := SelfEnriched.of ⟨1⟩
  set c : SelfEnriched PointedZ3 := SelfEnriched.of ⟨2⟩
  intro h
  have h1 := eComp_comp_leftDualStarMap PointedZ3 a b c
  have h1' :
      eComp PointedZ3 a b c ≫ leftDualStarMap PointedZ3 a c ≫
          eqToHom (rotHom_odd_of PointedZ3 odd_one (leftDual PointedZ3 a)
            (leftDual PointedZ3 c)).symm =
        (leftDualStarMap PointedZ3 a b ⊗ₘ leftDualStarMap PointedZ3 b c) ≫
          (β_ (leftDual PointedZ3 c ⟶[PointedZ3] leftDual PointedZ3 b)
            (leftDual PointedZ3 b ⟶[PointedZ3] leftDual PointedZ3 a)).inv ≫
          eComp PointedZ3 (leftDual PointedZ3 c) (leftDual PointedZ3 b) (leftDual PointedZ3 a) ≫
          eqToHom (rotHom_odd_of PointedZ3 odd_one (leftDual PointedZ3 a)
            (leftDual PointedZ3 c)).symm := by
    simpa only [Category.assoc] using
      congrArg (· ≫ eqToHom (rotHom_odd_of PointedZ3 odd_one (leftDual PointedZ3 a)
        (leftDual PointedZ3 c)).symm) h1
  have h2 := h1'.symm.trans h
  rw [eComp_rotate_odd_one_of] at h2
  have hc := congrArg PointedZ3Hom.coeff h2
  simp only [pointedZ3_comp_coeff, pointedZ3_tensorHom_coeff, pointedZ3_braiding_inv_coeff,
    pointedZ3_braiding_hom_coeff, pointedZ3_eqToHom_coeff, selfEnrichedPointedZ3_eComp_coeff,
    one_mul, mul_one] at hc
  have hu : IsUnit ((leftDualStarMap PointedZ3 a b).coeff *
      (leftDualStarMap PointedZ3 b c).coeff) :=
    (leftDualStarMap_isUnit_coeff a b).mul (leftDualStarMap_isUnit_coeff b c)
  have hbraid :
      invBraidCoeff (leftDual PointedZ3 c ⟶[PointedZ3] leftDual PointedZ3 b)
        (leftDual PointedZ3 b ⟶[PointedZ3] leftDual PointedZ3 a) =
      braidCoeff (leftDual PointedZ3 b ⟶[PointedZ3] leftDual PointedZ3 a)
        (leftDual PointedZ3 c ⟶[PointedZ3] leftDual PointedZ3 b) :=
    hu.mul_left_cancel hc
  have hl1 : (leftDual PointedZ3 c ⟶[PointedZ3] leftDual PointedZ3 b) = ⟨1⟩ := by
    rw [SelfEnriched.hom_def, selfEnrichedPointedZ3_leftDual_to,
      selfEnrichedPointedZ3_leftDual_to]
    exact PointedZ3.ext (by decide)
  have hl2 : (leftDual PointedZ3 b ⟶[PointedZ3] leftDual PointedZ3 a) = ⟨1⟩ := by
    rw [SelfEnriched.hom_def, selfEnrichedPointedZ3_leftDual_to,
      selfEnrichedPointedZ3_leftDual_to]
    exact PointedZ3.ext (by decide)
  rw [hl1, hl2] at hbraid
  revert hbraid
  decide

end RotationSignErratum

end Papers.arxiv_1701_00567
