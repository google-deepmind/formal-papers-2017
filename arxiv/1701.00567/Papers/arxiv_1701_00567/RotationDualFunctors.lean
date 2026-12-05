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

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Papers.arxiv_1701_00567.RotationDuality

/-!
# Rotation Dual Star Maps: Composition and Tensor Compatibility

Formalizes the composition and left/right tensor product compatibility identities for the
exact-pairing dual star maps (`exactRightStarMap`, `exactLeftStarMap`, `rightDualStarMap`,
`leftDualStarMap`) from Section 2.7 of Morrison and Penneys
(`arXiv:1701.00567v1`) under standard Lean axioms. The induced $\mathcal{V}$-monoidal duality
functors and equivalences follow in `RotationDualEquiv.lean`.

## Main declarations

- `Papers.arxiv_1701_00567.eComp_comp_rightDualStarMap`,
  `Papers.arxiv_1701_00567.eComp_comp_leftDualStarMap`: enriched composition compatibility of
  right-predual and left-dual star maps (`CRot V C` uses `β.hom`, `Rotate V (-1) (-1) C` uses
  `β.inv`).
- `Papers.arxiv_1701_00567.exactRightStarMap_comp_exactLeftStarMap`,
  `Papers.arxiv_1701_00567.exactLeftStarMap_comp_exactRightStarMap`: mutual inverse identities
  for `exactRightStarMap` and `exactLeftStarMap`.
- `Papers.arxiv_1701_00567.exactRightStarMap_tensorRight`,
  `Papers.arxiv_1701_00567.exactRightStarMap_tensorLeft`,
  `Papers.arxiv_1701_00567.exactLeftStarMap_tensorLeft`,
  `Papers.arxiv_1701_00567.exactLeftStarMap_tensorRight`: left and right whiskering
  compatibilities with `VExactPairing.tensor`.

## Source correspondence

- `enriched.tex`, Section 2.7 (Rigidity, lines 1517–1614,
  `arXiv:1701.00567v1`).

## Formalization notes

- In `enriched.tex:1545-1565`, the left-dual star map `c ↦ leftDual V c` matches
  `Rotate V (-1) (-1) C` (using `β⁻¹`) rather than `CRot V C = Rotate V 1 1 C` (using `β`), unless
  `V` is symmetric or right preduals `c ↦ rightDual V c` are used.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory

namespace Papers.arxiv_1701_00567

universe w v u₁

section DualFunctors

variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} [VMonoidalCategory V C]

section UnitCatBridge
private structure UnitCat (_V : Type v) (C : Type u₁) : Type u₁ where val : C
private abbrev UnitCat.of (_V : Type v) {C : Type u₁} (x : C) : UnitCat _V C := ⟨x⟩
private instance instCategoryUnitCat : Category.{w} (UnitCat V C) where
  Hom x y := 𝟙_ V ⟶ (x.val ⟶[V] y.val); id x := eId V x.val; comp f g := unitComp V f g
  id_comp := unitComp_eId_left V; comp_id := unitComp_eId_right V; assoc := unitComp_assoc V
private def UnitCat.homOf {a b : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    UnitCat.of V a ⟶ UnitCat.of V b := f
private def UnitCat.homTo {a b : UnitCat V C} (f : a ⟶ b) : 𝟙_ V ⟶ (a.val ⟶[V] b.val) := f
private lemma UnitCat.homTo_inj {a b : UnitCat V C} {f g : a ⟶ b}
    (h : UnitCat.homTo V f = UnitCat.homTo V g) : f = g := h
private lemma UnitCat.homTo_id (x : UnitCat V C) : UnitCat.homTo V (𝟙 x) = eId V x.val := rfl
private lemma UnitCat.homTo_homOf {a b : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    UnitCat.homTo V (UnitCat.homOf V f) = f := rfl
private lemma UnitCat.homTo_comp {a b c : UnitCat V C} (f : a ⟶ b) (g : b ⟶ c) :
    UnitCat.homTo V (f ≫ g) = unitComp V (UnitCat.homTo V f) (UnitCat.homTo V g) := rfl
private lemma unitComp_eId_cast_right {a b b₀ b' : C} (f : 𝟙_ V ⟶ (a ⟶[V] b))
    (h0 : b₀ = b) (hb : b₀ = b') : unitComp V f (eId V b₀ ≫ eHomCast V h0 hb) =
      f ≫ eHomCast V rfl (h0.symm.trans hb) := by cases h0; cases hb; simp
private lemma unitComp_eId_cast_left {a' a₀ a b : C} (h0 : a₀ = a') (ha : a₀ = a)
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) : unitComp V (eId V a₀ ≫ eHomCast V h0 ha) f =
      f ≫ eHomCast V (ha.symm.trans h0) rfl := by cases h0; cases ha; simp
private lemma unitComp_cast_id' {a₀ a a' b₀ c : C} (h1 : a₀ = a) (h2 : a₀ = a') (h3 : b₀ = a')
    (h4 : b₀ = c) : unitComp V (eId V a₀ ≫ eHomCast V h1 h2) (eId V b₀ ≫ eHomCast V h3 h4) =
      eId V a ≫ eHomCast V rfl ((h1.symm.trans h2).trans (h3.symm.trans h4)) := by
  cases h1; cases h2; cases h3; cases h4; simp
private def UnitCat.castIso {a b : C} (h : a = b) : UnitCat.of V a ≅ UnitCat.of V b where
  hom := UnitCat.homOf V (eId V a ≫ eHomCast V rfl h)
  inv := UnitCat.homOf V (eId V b ≫ eHomCast V rfl h.symm)
  hom_inv_id := UnitCat.homTo_inj V <| by
    rw [UnitCat.homTo_comp, UnitCat.homTo_id, UnitCat.homTo_homOf, UnitCat.homTo_homOf,
      unitComp_cast_id', eHomCast_rfl, Category.comp_id]
  inv_hom_id := UnitCat.homTo_inj V <| by
    rw [UnitCat.homTo_comp, UnitCat.homTo_id, UnitCat.homTo_homOf, UnitCat.homTo_homOf,
      unitComp_cast_id', eHomCast_rfl, Category.comp_id]

private instance instMonoidalUnitCat : MonoidalCategory (UnitCat V C) where
  tensorObj x y := UnitCat.of V (vTensor V x.val y.val)
  whiskerLeft x _ _ g := unitTensor V (eId V x.val) (UnitCat.homTo V g)
  whiskerRight f y := unitTensor V (UnitCat.homTo V f) (eId V y.val)
  tensorHom f g := unitTensor V (UnitCat.homTo V f) (UnitCat.homTo V g)
  tensorUnit := UnitCat.of V (vUnit V C)
  associator x y z := UnitCat.castIso V (vTensor_assoc V x.val y.val z.val)
  leftUnitor x := UnitCat.castIso V (vUnit_tensor V x.val)
  rightUnitor x := UnitCat.castIso V (tensor_vUnit V x.val)
  tensorHom_def f g := UnitCat.homTo_inj V <| by
    change unitTensor V _ _ = unitComp V (unitTensor V _ (eId V _)) (unitTensor V (eId V _) _)
    rw [unitTensor_unitComp_interchange, unitComp_eId_right, unitComp_eId_left]
  id_tensorHom_id a b := UnitCat.homTo_inj V <| unitTensor_eId V a.val b.val
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := UnitCat.homTo_inj V <|
    unitTensor_unitComp_interchange V (UnitCat.homTo V f₁) (UnitCat.homTo V g₁)
      (UnitCat.homTo V f₂) (UnitCat.homTo V g₂)
  whiskerLeft_id x y := UnitCat.homTo_inj V <| unitTensor_eId V x.val y.val
  id_whiskerRight x y := UnitCat.homTo_inj V <| unitTensor_eId V x.val y.val
  associator_naturality f₁ f₂ f₃ := UnitCat.homTo_inj V <| by
    change unitComp V (unitTensor V (unitTensor V _ _) _) (eId V _ ≫ eHomCast V _ _) =
      unitComp V (eId V _ ≫ eHomCast V _ _) (unitTensor V _ (unitTensor V _ _))
    rw [unitComp_eId_cast_right, unitComp_eId_cast_left, ← unitTensor_assoc,
      Category.assoc, eHomCast_trans]
  leftUnitor_naturality f := UnitCat.homTo_inj V <| by
    change unitComp V (unitTensor V (eId V _) (UnitCat.homTo V f)) (eId V _ ≫ eHomCast V _ _) =
      unitComp V (eId V _ ≫ eHomCast V _ _) (UnitCat.homTo V f)
    rw [unitComp_eId_cast_right, unitComp_eId_cast_left]
    simpa using congrArg (· ≫ eHomCast V (vUnit_tensor V _).symm rfl)
      (unitTensor_eId_vUnit_left V (UnitCat.homTo V f))
  rightUnitor_naturality f := UnitCat.homTo_inj V <| by
    change unitComp V (unitTensor V (UnitCat.homTo V f) (eId V _)) (eId V _ ≫ eHomCast V _ _) =
      unitComp V (eId V _ ≫ eHomCast V _ _) (UnitCat.homTo V f)
    rw [unitComp_eId_cast_right, unitComp_eId_cast_left]
    simpa using congrArg (· ≫ eHomCast V (tensor_vUnit V _).symm rfl)
      (unitTensor_eId_vUnit_right V (UnitCat.homTo V f))
  pentagon w x y z := UnitCat.homTo_inj V <| by
    change unitComp V (unitTensor V (eId V _ ≫ eHomCast V _ _) (eId V _))
        (unitComp V (eId V _ ≫ eHomCast V _ _)
          (unitTensor V (eId V _) (eId V _ ≫ eHomCast V _ _))) =
      unitComp V (eId V _ ≫ eHomCast V _ _) (eId V _ ≫ eHomCast V _ _)
    simp only [unitTensor_eHomCast_left', unitTensor_eHomCast_right', unitTensor_eId,
      unitComp_cast_id']
  triangle x y := UnitCat.homTo_inj V <| by
    change unitComp V (eId V _ ≫ eHomCast V _ _)
        (unitTensor V (eId V _) (eId V _ ≫ eHomCast V _ _)) =
      unitTensor V (eId V _ ≫ eHomCast V _ _) (eId V _)
    simp only [unitTensor_eHomCast_left', unitTensor_eHomCast_right', unitTensor_eId,
      unitComp_eId_cast_left, Category.assoc, eHomCast_trans]
    rw [← eId_comp_eHomCast V (vTensor_assoc V x.val (vUnit V C) y.val), Category.assoc,
      eHomCast_trans]

private lemma UnitCat.homTo_whiskerLeft (x : UnitCat V C) {y z : UnitCat V C} (f : y ⟶ z) :
    UnitCat.homTo V (x ◁ f) = unitTensor V (eId V x.val) (UnitCat.homTo V f) := rfl
private lemma UnitCat.homTo_whiskerRight {x y : UnitCat V C} (f : x ⟶ y) (z : UnitCat V C) :
    UnitCat.homTo V (f ▷ z) = unitTensor V (UnitCat.homTo V f) (eId V z.val) := rfl
private lemma UnitCat.homOf_eHomCast {a a' b b' : C} (ha : a = a') (hb : b = b')
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) : UnitCat.homOf V (f ≫ eHomCast V ha hb) =
      (UnitCat.castIso V ha).inv ≫ UnitCat.homOf V f ≫ (UnitCat.castIso V hb).hom := by
  apply UnitCat.homTo_inj V; subst ha hb; dsimp only [UnitCat.castIso]
  simp only [UnitCat.homTo_comp, UnitCat.homTo_homOf, eHomCast_rfl, Category.comp_id,
    unitComp_eId_left, unitComp_eId_right]
private lemma UnitCat.homOf_unitComp {a b c : C} (f : 𝟙_ V ⟶ (a ⟶[V] b))
    (g : 𝟙_ V ⟶ (b ⟶[V] c)) :
    UnitCat.homOf V (unitComp V f g) = UnitCat.homOf V f ≫ UnitCat.homOf V g := rfl
private lemma UnitCat.homOf_unitTensor {a b c d : C} (f : 𝟙_ V ⟶ (a ⟶[V] c))
    (g : 𝟙_ V ⟶ (b ⟶[V] d)) :
    UnitCat.homOf V (unitTensor V f g) = UnitCat.homOf V f ⊗ₘ UnitCat.homOf V g := rfl
private lemma UnitCat.homOf_eId (a : C) :
    UnitCat.homOf V (eId V a) = 𝟙 (UnitCat.of V a) := rfl
private lemma UnitCat.castIso_hom_trans {a b c : C} (h₁ : a = b) (h₂ : b = c) :
    (UnitCat.castIso V (h₁.trans h₂)).hom =
      (UnitCat.castIso V h₁).hom ≫ (UnitCat.castIso V h₂).hom := by
  apply UnitCat.homTo_inj V; exact (unitComp_cast_id' V rfl h₁ rfl h₂).symm
private lemma UnitCat.castIso_inv_trans {a b c : C} (h₁ : a = b) (h₂ : b = c) :
    (UnitCat.castIso V (h₁.trans h₂)).inv =
      (UnitCat.castIso V h₂).inv ≫ (UnitCat.castIso V h₁).inv := by
  apply UnitCat.homTo_inj V; exact (unitComp_cast_id' V rfl h₂.symm rfl h₁.symm).symm
private lemma UnitCat.castIso_inv_trans_symm {a b c : C} (h₁ : a = b) (h₂ : b = c) :
    (UnitCat.castIso V (h₁.trans h₂).symm).inv =
      (UnitCat.castIso V h₁).hom ≫ (UnitCat.castIso V h₂).hom := by
  apply UnitCat.homTo_inj V; exact (unitComp_cast_id' V rfl h₁ rfl h₂).symm
private lemma UnitCat.castIso_rfl_hom (a : C) :
    (UnitCat.castIso V (rfl : a = a)).hom = 𝟙 (UnitCat.of V a) := by
  apply UnitCat.homTo_inj V; dsimp only [UnitCat.castIso]; rw [UnitCat.homTo_homOf,
    UnitCat.homTo_id, eHomCast_rfl, Category.comp_id]
private lemma UnitCat.castIso_rfl_inv (a : C) :
    (UnitCat.castIso V (rfl : a = a)).inv = 𝟙 (UnitCat.of V a) := UnitCat.castIso_rfl_hom V a
private lemma UnitCat.castIso_whiskerLeft (x : C) {b c : C} (h : b = c) :
    (UnitCat.castIso V (congrArg (vTensor V x) h)).hom =
      UnitCat.of V x ◁ (UnitCat.castIso V h).hom := by
  apply UnitCat.homTo_inj V; subst h; dsimp only [UnitCat.castIso]
  rw [UnitCat.homTo_whiskerLeft, UnitCat.homTo_homOf, UnitCat.homTo_homOf]
  simp only [eHomCast_rfl, Category.comp_id, unitTensor_eId]
private lemma UnitCat.castIso_inv_whiskerLeft (x : C) {b c : C} (h : b = c) :
    (UnitCat.castIso V (congrArg (vTensor V x) h)).inv =
      UnitCat.of V x ◁ (UnitCat.castIso V h).inv := by
  apply UnitCat.homTo_inj V; subst h; dsimp only [UnitCat.castIso]
  rw [UnitCat.homTo_whiskerLeft, UnitCat.homTo_homOf, UnitCat.homTo_homOf]
  simp only [eHomCast_rfl, Category.comp_id, unitTensor_eId]
private lemma UnitCat.castIso_whiskerRight {a b : C} (h : a = b) (y : C) :
    (UnitCat.castIso V (congrArg (vTensor V · y) h)).hom =
      (UnitCat.castIso V h).hom ▷ UnitCat.of V y := by
  apply UnitCat.homTo_inj V; subst h; dsimp only [UnitCat.castIso]
  rw [UnitCat.homTo_whiskerRight, UnitCat.homTo_homOf, UnitCat.homTo_homOf]
  simp only [eHomCast_rfl, Category.comp_id, unitTensor_eId]
private lemma UnitCat.castIso_inv_whiskerRight {a b : C} (h : a = b) (y : C) :
    (UnitCat.castIso V (congrArg (vTensor V · y) h)).inv =
      (UnitCat.castIso V h).inv ▷ UnitCat.of V y := by
  apply UnitCat.homTo_inj V; subst h; dsimp only [UnitCat.castIso]
  rw [UnitCat.homTo_whiskerRight, UnitCat.homTo_homOf, UnitCat.homTo_homOf]
  simp only [eHomCast_rfl, Category.comp_id, unitTensor_eId]
private lemma UnitCat.castIso_tensor_vUnit (a : C) :
    (UnitCat.castIso V (tensor_vUnit V a)).hom = (ρ_ (UnitCat.of V a)).hom := rfl
private lemma UnitCat.castIso_inv_tensor_vUnit (a : C) :
    (UnitCat.castIso V (tensor_vUnit V a)).inv = (ρ_ (UnitCat.of V a)).inv := rfl
private lemma UnitCat.castIso_tensor_vUnit_symm (a : C) :
    (UnitCat.castIso V (tensor_vUnit V a).symm).hom = (ρ_ (UnitCat.of V a)).inv := rfl
private lemma UnitCat.castIso_inv_tensor_vUnit_symm (a : C) :
    (UnitCat.castIso V (tensor_vUnit V a).symm).inv = (ρ_ (UnitCat.of V a)).hom := rfl
private lemma UnitCat.castIso_vUnit_tensor (a : C) :
    (UnitCat.castIso V (vUnit_tensor V a)).hom = (λ_ (UnitCat.of V a)).hom := rfl
private lemma UnitCat.castIso_inv_vUnit_tensor (a : C) :
    (UnitCat.castIso V (vUnit_tensor V a)).inv = (λ_ (UnitCat.of V a)).inv := rfl
private lemma UnitCat.castIso_vUnit_tensor_symm (a : C) :
    (UnitCat.castIso V (vUnit_tensor V a).symm).hom = (λ_ (UnitCat.of V a)).inv := rfl
private lemma UnitCat.castIso_inv_vUnit_tensor_symm (a : C) :
    (UnitCat.castIso V (vUnit_tensor V a).symm).inv = (λ_ (UnitCat.of V a)).hom := rfl
private lemma UnitCat.castIso_vTensor_assoc (a b c : C) :
    (UnitCat.castIso V (vTensor_assoc V a b c)).hom =
      (α_ (UnitCat.of V a) (UnitCat.of V b) (UnitCat.of V c)).hom := rfl
private lemma UnitCat.castIso_inv_vTensor_assoc (a b c : C) :
    (UnitCat.castIso V (vTensor_assoc V a b c)).inv =
      (α_ (UnitCat.of V a) (UnitCat.of V b) (UnitCat.of V c)).inv := rfl
private lemma UnitCat.castIso_vTensor_assoc_symm (a b c : C) :
    (UnitCat.castIso V (vTensor_assoc V a b c).symm).hom =
      (α_ (UnitCat.of V a) (UnitCat.of V b) (UnitCat.of V c)).inv := rfl
private lemma UnitCat.castIso_inv_vTensor_assoc_symm (a b c : C) :
    (UnitCat.castIso V (vTensor_assoc V a b c).symm).inv =
      (α_ (UnitCat.of V a) (UnitCat.of V b) (UnitCat.of V c)).hom := rfl
private lemma unitComp_eHomCast_cancel_id {a a' b b' c : C} (ha : a = a') (hb : b = b')
    (hc : c = a') (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (b' ⟶[V] c))
    (h : unitComp V (f ≫ eHomCast V ha hb) (g ≫ eHomCast V rfl hc) = eId V a') :
    unitComp V f (g ≫ eHomCast V hb.symm rfl) = eId V a ≫ eHomCast V rfl (ha.trans hc.symm) := by
  subst ha hb hc; simpa using h
private lemma unitCat_coev_ev {a b : C} (p : VExactPairing V a b) :
    UnitCat.of V b ◁ UnitCat.homOf V p.coev ≫
        (α_ (UnitCat.of V b) (UnitCat.of V a) (UnitCat.of V b)).inv ≫
        UnitCat.homOf V p.ev ▷ UnitCat.of V b =
      (ρ_ (UnitCat.of V b)).hom ≫ (λ_ (UnitCat.of V b)).inv := by
  apply UnitCat.homTo_inj V
  change unitComp V (unitTensor V (eId V b) p.coev)
      (unitComp V (eId V _ ≫ eHomCast V rfl _) (unitTensor V p.ev (eId V b))) =
    unitComp V (eId V _ ≫ eHomCast V rfl _) (eId V b ≫ eHomCast V rfl _)
  rw [unitComp_eId_cast_left, unitComp_cast_id']
  exact unitComp_eHomCast_cancel_id V (tensor_vUnit V b) (vTensor_assoc V b a b).symm
    (vUnit_tensor V b) _ _ p.coev_ev
private lemma unitCat_ev_coev {a b : C} (p : VExactPairing V a b) :
    UnitCat.homOf V p.coev ▷ UnitCat.of V a ≫
        (α_ (UnitCat.of V a) (UnitCat.of V b) (UnitCat.of V a)).hom ≫
        UnitCat.of V a ◁ UnitCat.homOf V p.ev =
      (λ_ (UnitCat.of V a)).hom ≫ (ρ_ (UnitCat.of V a)).inv := by
  apply UnitCat.homTo_inj V
  change unitComp V (unitTensor V p.coev (eId V a))
      (unitComp V (eId V _ ≫ eHomCast V rfl _) (unitTensor V (eId V a) p.ev)) =
    unitComp V (eId V _ ≫ eHomCast V rfl _) (eId V a ≫ eHomCast V rfl _)
  rw [unitComp_eId_cast_left, unitComp_cast_id']
  exact unitComp_eHomCast_cancel_id V (vUnit_tensor V a) (vTensor_assoc V a b a)
    (tensor_vUnit V a) _ _ p.ev_coev
end UnitCatBridge

private lemma unitComp_eEv_rightDual_assoc [RightRigidVMonoidal V C] (a b c : C) :
    let a' := rightDual V a; let b' := rightDual V b; let c' := rightDual V c
    let E_b : 𝟙_ V ⟶ (vTensor V (vTensor V b' b) a' ⟶[V] a') :=
      unitTensor V (vEv V b b') (eId V a') ≫ eHomCast V rfl (vUnit_tensor V a')
    let E_b' : 𝟙_ V ⟶ (vTensor V b' (vTensor V b a') ⟶[V] a') :=
      E_b ≫ eHomCast V (vTensor_assoc V b' b a') rfl
    let E_c : 𝟙_ V ⟶ (vTensor V (vTensor V c' c) b' ⟶[V] b') :=
      unitTensor V (vEv V c c') (eId V b') ≫ eHomCast V rfl (vUnit_tensor V b')
    let E_ca : 𝟙_ V ⟶ (vTensor V (vTensor V c' c) a' ⟶[V] a') :=
      unitTensor V (vEv V c c') (eId V a') ≫ eHomCast V rfl (vUnit_tensor V a')
    unitComp V (unitTensor V E_c (eId V (vTensor V b a')) ≫
        eHomCast V rfl (vTensor_assoc V b' b a').symm) E_b =
      unitComp V (unitTensor V (eId V (vTensor V c' c)) E_b' ≫
        eHomCast V (vTensor_assoc V (vTensor V c' c) b' (vTensor V b a')).symm rfl) E_ca := by
  intro a' b' c' E_b E_b' E_c E_ca
  have heq : E_b ≫ eHomCast V (((vTensor_assoc V (vUnit V C) b' (vTensor V b a')).symm.trans
        (congrArg (vTensor V · (vTensor V b a')) (vUnit_tensor V b'))).trans
        (vTensor_assoc V b' b a').symm).symm rfl =
      unitTensor V (eId V (vUnit V C)) E_b' ≫ eHomCast V rfl (vUnit_tensor V a') := by
    have h := congrArg (· ≫ eHomCast V (vUnit_tensor V (vTensor V b' (vTensor V b a'))).symm rfl)
      (unitTensor_eId_vUnit_left V E_b')
    dsimp only [E_b'] at h; simp only [Category.assoc, eHomCast_trans] at h; exact h.symm
  dsimp only [E_c, E_ca]
  rw [unitTensor_eHomCast_left', unitTensor_assoc', unitTensor_eId]
  simp only [Category.assoc, eHomCast_trans]
  rw [unitComp_eHomCast_left', heq, unitComp_eHomCast_right']
  symm
  rw [unitComp_eHomCast_left', Category.assoc, eHomCast_trans, unitComp_eHomCast_right']
  simp only [unitTensor_unitComp_interchange, unitComp_eId_left, unitComp_eId_right,
    Category.assoc, eHomCast_trans]

private lemma vCoev_eq' {a b : C} (p : VExactPairing V a b) :
    @vCoev V _ _ _ C _ a b p = p.coev := rfl
private lemma vEv_eq' {a b : C} (p : VExactPairing V a b) :
    @vEv V _ _ _ C _ a b p = p.ev := rfl

private lemma unitComp_vEv_vCoev_right_aux [RightRigidVMonoidal V C] (a b : C) :
    let a' := rightDual V a; let b' := rightDual V b
    let E_b' : 𝟙_ V ⟶ (vTensor V b' (vTensor V b a') ⟶[V] a') :=
      unitTensor V (vEv V b b') (eId V a') ≫ eHomCast V (vTensor_assoc V b' b a')
        (vUnit_tensor V a')
    unitComp V (unitTensor V (vCoev V b b') (eId V (vTensor V b a')) ≫
        eHomCast V (vUnit_tensor V (vTensor V b a')) (vTensor_assoc V b b' (vTensor V b a')))
      (unitTensor V (eId V b) E_b') = eId V (vTensor V b a') := by
  intro a' b' E_b'; apply UnitCat.homTo_inj V; change UnitCat.homOf V _ = UnitCat.homOf V _
  simp only [E_b', UnitCat.homOf_unitComp, UnitCat.homOf_unitTensor, UnitCat.homOf_eId,
    UnitCat.homOf_eHomCast, UnitCat.castIso_inv_vUnit_tensor, UnitCat.castIso_vUnit_tensor,
    UnitCat.castIso_vTensor_assoc, UnitCat.castIso_inv_vTensor_assoc, id_tensorHom,
    tensorHom_id, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [vCoev_eq', vEv_eq']
  let pb := instVExactPairingRightDual V b
  let B := UnitCat.of V b; let B' := UnitCat.of V b'; let A' := UnitCat.of V a'
  have h1 : (λ_ (B ⊗ A')).inv ≫ (UnitCat.homOf V pb.coev ▷ (B ⊗ A')) ≫
      (α_ B B' (B ⊗ A')).hom ≫ B ◁ (α_ B' B A').inv ≫
      B ◁ (UnitCat.homOf V pb.ev ▷ A') ≫ B ◁ (λ_ A').hom =
      (λ_ B).inv ▷ A' ≫
        ((UnitCat.homOf V pb.coev ▷ B) ≫ (α_ B B' B).hom ≫
          (B ◁ UnitCat.homOf V pb.ev)) ▷ A' ≫ (ρ_ B).hom ▷ A' := by
    monoidal
  change (λ_ (B ⊗ A')).inv ≫ (UnitCat.homOf V pb.coev ▷ (B ⊗ A')) ≫
      (α_ B B' (B ⊗ A')).hom ≫ B ◁ (α_ B' B A').inv ≫
      B ◁ (UnitCat.homOf V pb.ev ▷ A') ≫ B ◁ (λ_ A').hom = 𝟙 (B ⊗ A')
  rw [h1, unitCat_ev_coev V pb]; monoidal

private lemma rightDualStarMap_comp_tensorRightHom_postComp [RightRigidVMonoidal V C]
    (a b c : C) :
    rightDualStarMap V b c ≫ tensorRightHom V (rightDual V c) (rightDual V b)
        (eId V (vTensor V b (rightDual V a))) ≫
      eHomCast V rfl (vTensor_assoc V (rightDual V b) b (rightDual V a)).symm ≫
      postCompHom V (vTensor V (rightDual V c) (vTensor V b (rightDual V a)))
        (unitTensor V (vEv V b (rightDual V b)) (eId V (rightDual V a)) ≫
          eHomCast V rfl (vUnit_tensor V (rightDual V a))) =
    tensorRightHom V b c (eId V (rightDual V a)) ≫
      tensorLeftHom V (vTensor V b (rightDual V a)) (vTensor V c (rightDual V a))
        (eId V (rightDual V c)) ≫
      eHomCast V rfl (vTensor_assoc V (rightDual V c) c (rightDual V a)).symm ≫
      postCompHom V (vTensor V (rightDual V c) (vTensor V b (rightDual V a)))
        (unitTensor V (vEv V c (rightDual V c)) (eId V (rightDual V a)) ≫
          eHomCast V rfl (vUnit_tensor V (rightDual V a))) := by
  let a' := rightDual V a; let b' := rightDual V b; let c' := rightDual V c
  let E_b : 𝟙_ V ⟶ (vTensor V (vTensor V b' b) a' ⟶[V] a') :=
    unitTensor V (vEv V b b') (eId V a') ≫ eHomCast V rfl (vUnit_tensor V a')
  let E_b' : 𝟙_ V ⟶ (vTensor V b' (vTensor V b a') ⟶[V] a') :=
    E_b ≫ eHomCast V (vTensor_assoc V b' b a') rfl
  rw [rightDualStarMap_eq_formula]; simp only [Category.assoc]
  rw [postCompHom_tensorRightHom_assoc, ← postCompHom_eHomCast_cod'_assoc, postCompHom_comp,
    unitComp_eEv_rightDual_assoc, ← postCompHom_comp, postCompHom_eHomCast_dom'_assoc,
    eHomCast_tensorRightHom'_assoc, eHomCast_trans_assoc,
    tensorLeftHom_eId_comp_tensorRightHom_eId'_assoc, eHomCast_trans_assoc,
    eHomCast_postCompHom'_assoc]
  have hu : unitTensor V (eId V (vTensor V c' c)) E_b' =
      unitTensor V (eId V c') (unitTensor V (eId V c) E_b') ≫
        eHomCast V (vTensor_assoc V c' c (vTensor V b' (vTensor V b a'))).symm
          (vTensor_assoc V c' c a').symm := by
    rw [← unitTensor_eId V c' c, unitTensor_assoc']
  have h2 : unitTensor V (eId V (vTensor V c' c)) E_b' ≫
      eHomCast V ((vTensor_assoc V c' c (vTensor V b' (vTensor V b a'))).trans
        (congrArg (vTensor V c') (vTensor_assoc V c b' (vTensor V b a')).symm)) rfl =
      unitTensor V (eId V c') (unitTensor V (eId V c) E_b' ≫
        eHomCast V (vTensor_assoc V c b' (vTensor V b a')).symm rfl) ≫
      eHomCast V rfl (vTensor_assoc V c' c a').symm := by
    rw [hu]; conv_rhs => rw [unitTensor_eHomCast_right']
    simp only [Category.assoc, eHomCast_trans]
  have hcast : ∀ {z₁ z₂ : C}
      (hx : vTensor V c' (vTensor V (vUnit V C) (vTensor V b a')) = vTensor V c' (vTensor V b a'))
      (hy : z₁ = z₂), eHomCast V hx hy =
        eHomCast V (congrArg (vTensor V c') (vUnit_tensor V (vTensor V b a'))) rfl ≫
          eHomCast V rfl hy := fun hx hy ↦ by rw [eHomCast_trans]
  have hsplit : ∀ {x₁ x₂ y₁ y₂ : C} (hx : x₁ = x₂) (hy : y₁ = y₂),
      eHomCast V hx hy = eHomCast V hx rfl ≫ eHomCast V rfl hy := fun hx hy ↦ by rw [eHomCast_trans]
  have hsplit' : ∀ {x₁ x₂ y₁ y₂ : C} (hx : x₁ = x₂) (xm : C) (h1 : x₁ = xm) (h2 : xm = x₂)
      (hy : y₁ = y₂), eHomCast V hx hy = eHomCast V h1 hy ≫ eHomCast V h2 rfl :=
    fun _ _ _ _ _ ↦ by rw [eHomCast_trans]
  rw [h2, postCompHom_eHomCast_cod'_assoc, ← postCompHom_tensorLeftHom_assoc,
    postCompHom_eHomCast_dom'_assoc, eHomCast_trans_assoc, hcast,
    ← Category.assoc (tensorLeftHom _ _ _ (eId V c')),
    ← eHomCast_tensorLeftHom'_assoc V (ha := vUnit_tensor V (vTensor V b a')) (hd := rfl)]
  simp only [Category.assoc]; rw [← eHomCast_dom_postCompHom'_assoc, eHomCast_trans_assoc]
  slice_lhs 2 4 => rw [preCompHom_tensorRightHom_assoc]
  slice_lhs 3 5 =>
    rw [hsplit, Category.assoc, ← preCompHom_eHomCast_dom'_assoc,
      ← eHomCast_cod_preCompHom'_assoc, preCompHom_postCompHom]
  slice_lhs 3 4 =>
    rw [hsplit' _ (vTensor V b (vTensor V b' (vTensor V b a')))
      (vTensor_assoc V b b' (vTensor V b a')) (vTensor_assoc V b b' (vTensor V b a')).symm]
  slice_lhs 1 4 => rw [tensorRightHom_eId_comp'_assoc]
  slice_lhs 2 3 => rw [eHomCast_dom_postCompHom']
  slice_lhs 1 2 => rw [← tensorRightHom_eq_postComp']
  rw [tensorRightHom_eq_preComp' V b c E_b', Category.assoc, Category.assoc]
  slice_lhs 2 4 =>
    rw [eHomCast_preCompHom', Category.assoc, eHomCast_rfl, Category.comp_id,
      ← Category.assoc, preCompHom_comp, Category.assoc, eHomCast_trans]
  have hzz : unitComp V (unitTensor V (vCoev V b b') (eId V (vTensor V b a')) ≫
      eHomCast V (vUnit_tensor V (vTensor V b a')) (vTensor_assoc V b b' (vTensor V b a')))
      (unitTensor V (eId V b) E_b') = eId V (vTensor V b a') := by
    have h0 := unitComp_vEv_vCoev_right_aux V a b
    dsimp only at h0; simpa only [E_b', E_b, Category.assoc, eHomCast_trans] using h0
  rw [hzz, preCompHom_eId, Category.id_comp, Category.assoc]

private lemma tensorRightHom_tensor_tensorLeftHom_eComp (a b c d : C) :
    (tensorRightHom V a c (eId V b) ⊗ₘ tensorLeftHom V b d (eId V c)) ≫
        eComp V (vTensor V a b) (vTensor V c b) (vTensor V c d) =
      (β_ (b ⟶[V] d) (a ⟶[V] c)).inv ≫
        (tensorLeftHom V b d (eId V a) ⊗ₘ tensorRightHom V a c (eId V d)) ≫
        eComp V (vTensor V a b) (vTensor V a d) (vTensor V c d) := by
  rw [eTensorHom_eq_right_comp_left, eTensorHom_eq_braid_comp_left_comp_right]

private lemma tensorLeftHom_tensor_tensorRightHom_eComp (a b c d : C) :
    (tensorLeftHom V b d (eId V a) ⊗ₘ tensorRightHom V a c (eId V d)) ≫
        eComp V (vTensor V a b) (vTensor V a d) (vTensor V c d) =
      (β_ (b ⟶[V] d) (a ⟶[V] c)).hom ≫
        (tensorRightHom V a c (eId V b) ⊗ₘ tensorLeftHom V b d (eId V c)) ≫
        eComp V (vTensor V a b) (vTensor V c b) (vTensor V c d) := by
  rw [tensorRightHom_tensor_tensorLeftHom_eComp, Iso.hom_inv_id_assoc]

/-- Enriched composition compatibility of `rightDualStarMap` (`CRot V C` reverses composition
using `β.hom`). -/
@[reassoc] theorem eComp_comp_rightDualStarMap [RightRigidVMonoidal V C] (a b c : C) :
    eComp V a b c ≫ rightDualStarMap V a c =
      (rightDualStarMap V a b ⊗ₘ rightDualStarMap V b c) ≫
        (β_ (rightDual V b ⟶[V] rightDual V a) (rightDual V c ⟶[V] rightDual V b)).hom ≫
        eComp V (rightDual V c) (rightDual V b) (rightDual V a) := by
  let a' := rightDual V a; let b' := rightDual V b; let c' := rightDual V c
  let E_b : 𝟙_ V ⟶ (vTensor V (vTensor V b' b) a' ⟶[V] a') :=
    unitTensor V (vEv V b b') (eId V a') ≫ eHomCast V rfl (vUnit_tensor V a')
  have hsplit1 : ∀ {X Y₁ Y₂ Z₁ Z₂ Z₃ W : V} (f : X ⟶ Y₁) (g : Y₁ ⟶ Y₂) (h1 : Z₁ ⟶ Z₂)
      (h2 : Z₂ ⟶ Z₃) (k : Y₂ ⊗ Z₃ ⟶ W),
      ((f ≫ g) ⊗ₘ (h1 ≫ h2)) ≫ k = (f ⊗ₘ h1) ≫ (g ⊗ₘ h2) ≫ k :=
    fun f g h1 h2 k ↦ by rw [← tensorHom_comp_tensorHom_assoc]
  rw [rightDualStarMap_eq_formula V a c, eComp_comp_tensorRightHom_eId_assoc,
    eComp_comp_preCompHom_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    eComp_comp_tensorLeftHom_eId_assoc, tensorHom_comp_tensorHom_assoc,
    eComp_comp_eHomCast_ends'_assoc, tensorHom_comp_tensorHom_assoc, eComp_comp_postCompHom,
    ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  have hrhs := (rightDualStarMap_comp_tensorRightHom_postComp V a b c).symm
  simp only [Category.assoc] at hrhs ⊢; rw [hrhs]
  rw [← Category.assoc (rightDualStarMap V b c), ← Category.assoc (tensorRightHom V a b (eId V a')),
    ← Category.assoc _ (tensorLeftHom _ _ _ (eId V c')),
    hsplit1 _ (eHomCast V (tensor_vUnit V c') rfl) _
      (eHomCast V rfl (vTensor_assoc V b' b a').symm ≫ postCompHom V (vTensor V c' _) E_b)]
  slice_lhs 2 4 =>
    rw [← Category.comp_id (eHomCast V (tensor_vUnit V c') rfl), ← tensorHom_comp_tensorHom_assoc,
      id_tensorHom, ← eComp_comp_postCompHom, ← eComp_comp_eHomCast_ends'_assoc]
  rw [← Category.assoc (tensorRightHom V a b (eId V a')),
    hsplit1 _ (tensorLeftHom _ _ _ (eId V c')) (rightDualStarMap V b c) _]
  slice_lhs 2 3 =>
    rw [tensorLeftHom_tensor_tensorRightHom_eComp V c' (vUnit V C) b' (vTensor V b a')]
  conv_lhs => simp only [Category.assoc]; rw [braiding_naturality_assoc, tensorRightHom_eId_vUnit']
  have hten : (eHomCast V (tensor_vUnit V c').symm (tensor_vUnit V b').symm ⊗ₘ
        tensorLeftHom V (vUnit V C) (vTensor V b a') (eId V b')) =
      (𝟙 (c' ⟶[V] b') ⊗ₘ tensorLeftHom V (vUnit V C) (vTensor V b a') (eId V b')) ≫
      (eHomCast V rfl (tensor_vUnit V b').symm ⊗ₘ 𝟙 _) ≫
      (eHomCast V (tensor_vUnit V c').symm rfl ⊗ₘ 𝟙 _) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id, Category.comp_id, eHomCast_trans]
  conv_lhs => rw [hten]
  slice_lhs 5 6 => rw [← eHomCast_rfl V (vTensor V b' (vUnit V C)) _, ← eComp_comp_eHomCast_ends']
  slice_lhs 6 7 => rw [eHomCast_trans]
  slice_lhs 4 5 => rw [tensorHom_id, eComp_mid_eHomCast, ← id_tensorHom]
  slice_lhs 2 4 =>
    rw [tensorHom_comp_tensorHom_assoc, Category.comp_id, tensorHom_comp_tensorHom,
      Category.comp_id]
  slice_lhs 3 5 => rw [eComp_comp_eHomCast_ends'_assoc, eHomCast_rfl, eComp_comp_postCompHom]
  conv_lhs =>
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, Category.comp_id]
    simp only [Category.assoc, eHomCast_trans]
    rw [← rightDualStarMap_eq_formula V a b, ← braiding_naturality_assoc]

private lemma unitComp_eEv_leftDual_assoc [LeftRigidVMonoidal V C] (a b c : C) :
    let a' := leftDual V a; let b' := leftDual V b; let c' := leftDual V c
    let E_b : 𝟙_ V ⟶ (vTensor V a' (vTensor V b b') ⟶[V] a') :=
      unitTensor V (eId V a') (vEv V b' b) ≫ eHomCast V rfl (tensor_vUnit V a')
    let E_b' : 𝟙_ V ⟶ (vTensor V (vTensor V a' b) b' ⟶[V] a') :=
      E_b ≫ eHomCast V (vTensor_assoc V a' b b').symm rfl
    let E_c : 𝟙_ V ⟶ (vTensor V b' (vTensor V c c') ⟶[V] b') :=
      unitTensor V (eId V b') (vEv V c' c) ≫ eHomCast V rfl (tensor_vUnit V b')
    let E_ca : 𝟙_ V ⟶ (vTensor V a' (vTensor V c c') ⟶[V] a') :=
      unitTensor V (eId V a') (vEv V c' c) ≫ eHomCast V rfl (tensor_vUnit V a')
    unitComp V (unitTensor V (eId V (vTensor V a' b)) E_c ≫
        eHomCast V rfl (vTensor_assoc V a' b b')) E_b =
      unitComp V (unitTensor V E_b' (eId V (vTensor V c c')) ≫
        eHomCast V (vTensor_assoc V (vTensor V a' b) b' (vTensor V c c')) rfl) E_ca := by
  intro a' b' c' E_b E_b' E_c E_ca
  have heq : ∀ hx : vTensor V a' (vTensor V b b') =
      vTensor V (vTensor V (vTensor V a' b) b') (vUnit V C),
      E_b ≫ eHomCast V hx rfl =
        unitTensor V E_b' (eId V (vUnit V C)) ≫ eHomCast V rfl (tensor_vUnit V a') := by
    intro hx
    have h := congrArg (· ≫ eHomCast V (tensor_vUnit V (vTensor V (vTensor V a' b) b')).symm rfl)
      (unitTensor_eId_vUnit_right V E_b')
    dsimp only [E_b'] at h
    simpa only [Category.assoc, eHomCast_trans] using h.symm
  dsimp only [E_c, E_ca]
  rw [unitTensor_eHomCast_right', ← unitTensor_assoc, unitTensor_eId]
  simp only [Category.assoc, eHomCast_trans]
  rw [unitComp_eHomCast_left', heq, unitComp_eHomCast_right']
  symm
  rw [unitComp_eHomCast_left', Category.assoc, eHomCast_trans, unitComp_eHomCast_right']
  simp only [unitTensor_unitComp_interchange, unitComp_eId_left, unitComp_eId_right,
    Category.assoc, eHomCast_trans]

private lemma unitComp_vEv_vCoev_left_aux [LeftRigidVMonoidal V C] (a b : C) :
    let a' := leftDual V a; let b' := leftDual V b
    let E_b' : 𝟙_ V ⟶ (vTensor V (vTensor V a' b) b' ⟶[V] a') :=
      unitTensor V (eId V a') (vEv V b' b) ≫ eHomCast V (vTensor_assoc V a' b b').symm
        (tensor_vUnit V a')
    unitComp V (unitTensor V (eId V (vTensor V a' b)) (vCoev V b' b) ≫
        eHomCast V (tensor_vUnit V (vTensor V a' b)) (vTensor_assoc V (vTensor V a' b) b' b).symm)
      (unitTensor V E_b' (eId V b)) = eId V (vTensor V a' b) := by
  intro a' b' E_b'
  have h := congrArg (unitTensor V (eId V a')) (vCoev_vEv V b' b)
  rw [unitTensor_eId, ← unitComp_eId_left V (eId V a'), ← unitTensor_unitComp_interchange,
    unitTensor_eHomCast_right', unitTensor_eHomCast_right', ← unitTensor_assoc, ← unitTensor_assoc,
    unitTensor_eId, Category.assoc, Category.assoc, eHomCast_trans, eHomCast_trans,
    unitComp_eHomCast_mid', unitComp_eHomCast_right', unitComp_eHomCast_left', Category.assoc,
    eHomCast_trans] at h
  dsimp only [E_b']
  rw [unitTensor_eHomCast_left', unitComp_eHomCast_mid', unitComp_eHomCast_right',
    unitComp_eHomCast_left', Category.assoc, eHomCast_trans]; exact h

private lemma leftDualStarMap_comp_tensorLeftHom_postComp [LeftRigidVMonoidal V C]
    (a b c : C) :
    leftDualStarMap V b c ≫ tensorLeftHom V (leftDual V c) (leftDual V b)
        (eId V (vTensor V (leftDual V a) b)) ≫
      eHomCast V rfl (vTensor_assoc V (leftDual V a) b (leftDual V b)) ≫
      postCompHom V (vTensor V (vTensor V (leftDual V a) b) (leftDual V c))
        (unitTensor V (eId V (leftDual V a)) (vEv V (leftDual V b) b) ≫
          eHomCast V rfl (tensor_vUnit V (leftDual V a))) =
    tensorLeftHom V b c (eId V (leftDual V a)) ≫
      tensorRightHom V (vTensor V (leftDual V a) b) (vTensor V (leftDual V a) c)
        (eId V (leftDual V c)) ≫
      eHomCast V rfl (vTensor_assoc V (leftDual V a) c (leftDual V c)) ≫
      postCompHom V (vTensor V (vTensor V (leftDual V a) b) (leftDual V c))
        (unitTensor V (eId V (leftDual V a)) (vEv V (leftDual V c) c) ≫
          eHomCast V rfl (tensor_vUnit V (leftDual V a))) := by
  let a' := leftDual V a; let b' := leftDual V b; let c' := leftDual V c
  let E_b : 𝟙_ V ⟶ (vTensor V a' (vTensor V b b') ⟶[V] a') :=
    unitTensor V (eId V a') (vEv V b' b) ≫ eHomCast V rfl (tensor_vUnit V a')
  let E_b' : 𝟙_ V ⟶ (vTensor V (vTensor V a' b) b' ⟶[V] a') :=
    E_b ≫ eHomCast V (vTensor_assoc V a' b b').symm rfl
  rw [leftDualStarMap_eq_formula]; simp only [Category.assoc]
  rw [postCompHom_tensorLeftHom_assoc, ← postCompHom_eHomCast_cod'_assoc, postCompHom_comp,
    unitComp_eEv_leftDual_assoc, ← postCompHom_comp, postCompHom_eHomCast_dom'_assoc,
    eHomCast_tensorLeftHom'_assoc, eHomCast_trans_assoc,
    ← tensorLeftHom_eId_comp_tensorRightHom_eId_assoc, eHomCast_trans_assoc,
    eHomCast_postCompHom'_assoc]
  have hu : unitTensor V E_b' (eId V (vTensor V c c')) =
      unitTensor V (unitTensor V E_b' (eId V c)) (eId V c') ≫
        eHomCast V (vTensor_assoc V (vTensor V (vTensor V a' b) b') c c')
          (vTensor_assoc V a' c c') := by
    rw [← unitTensor_eId V c c', ← unitTensor_assoc]
  have h2 : ∀ hx : vTensor V (vTensor V (vTensor V a' b) b') (vTensor V c c') =
      vTensor V (vTensor V (vTensor V a' b) (vTensor V b' c)) c',
      unitTensor V E_b' (eId V (vTensor V c c')) ≫ eHomCast V hx rfl =
        unitTensor V (unitTensor V E_b' (eId V c) ≫
          eHomCast V (vTensor_assoc V (vTensor V a' b) b' c) rfl) (eId V c') ≫
        eHomCast V rfl (vTensor_assoc V a' c c') := by
    intro hx; rw [hu]; conv_rhs => rw [unitTensor_eHomCast_left']
    simp only [Category.assoc, eHomCast_trans]
  have hcast : ∀ {z₁ z₂ : C}
      (hx : vTensor V (vTensor V (vTensor V a' b) (vUnit V C)) c' =
        vTensor V (vTensor V a' b) c')
      (hy : z₁ = z₂), eHomCast V hx hy =
        eHomCast V (congrArg (vTensor V · c') (tensor_vUnit V (vTensor V a' b))) rfl ≫
          eHomCast V rfl hy := fun hx hy ↦ by rw [eHomCast_trans]
  have hsplit : ∀ {x₁ x₂ y₁ y₂ : C} (hx : x₁ = x₂) (hy : y₁ = y₂),
      eHomCast V hx hy = eHomCast V hx rfl ≫ eHomCast V rfl hy := fun hx hy ↦ by rw [eHomCast_trans]
  have hsplit' : ∀ {x₁ x₂ y₁ y₂ : C} (hx : x₁ = x₂) (xm : C) (h1 : x₁ = xm) (h2 : xm = x₂)
      (hy : y₁ = y₂), eHomCast V hx hy = eHomCast V h1 hy ≫ eHomCast V h2 rfl :=
    fun _ _ _ _ _ ↦ by rw [eHomCast_trans]
  rw [h2, postCompHom_eHomCast_cod'_assoc, ← postCompHom_tensorRightHom_assoc,
    postCompHom_eHomCast_dom'_assoc, eHomCast_trans_assoc, hcast,
    ← Category.assoc (tensorRightHom _ _ _ (eId V c')),
    ← eHomCast_tensorRightHom'_assoc V (ha := tensor_vUnit V (vTensor V a' b)) (hd := rfl)]
  simp only [Category.assoc]; rw [← eHomCast_dom_postCompHom'_assoc, eHomCast_trans_assoc]
  slice_lhs 2 4 => rw [preCompHom_tensorLeftHom_assoc]
  slice_lhs 3 5 =>
    rw [hsplit, Category.assoc, ← preCompHom_eHomCast_dom'_assoc,
      ← eHomCast_cod_preCompHom'_assoc, preCompHom_postCompHom]
  slice_lhs 3 4 =>
    rw [hsplit' _ (vTensor V (vTensor V (vTensor V a' b) b') b)
      (vTensor_assoc V (vTensor V a' b) b' b).symm (vTensor_assoc V (vTensor V a' b) b' b)]
  slice_lhs 1 4 => rw [tensorLeftHom_eId_comp'_assoc]
  slice_lhs 2 3 => rw [eHomCast_dom_postCompHom']
  slice_lhs 1 2 => rw [← tensorLeftHom_eq_postComp']
  rw [tensorLeftHom_eq_preComp' V b c E_b', Category.assoc, Category.assoc]
  slice_lhs 2 4 =>
    rw [eHomCast_preCompHom', Category.assoc, eHomCast_rfl, Category.comp_id,
      ← Category.assoc, preCompHom_comp, Category.assoc, eHomCast_trans]
  have hzz : unitComp V (unitTensor V (eId V (vTensor V a' b)) (vCoev V b' b) ≫
      eHomCast V (tensor_vUnit V (vTensor V a' b)) (vTensor_assoc V (vTensor V a' b) b' b).symm)
      (unitTensor V E_b' (eId V b)) = eId V (vTensor V a' b) := by
    have h0 := unitComp_vEv_vCoev_left_aux V a b
    dsimp only at h0; simpa only [E_b', E_b, Category.assoc, eHomCast_trans] using h0
  rw [hzz, preCompHom_eId, Category.id_comp, Category.assoc]

/-- Enriched composition compatibility of `leftDualStarMap` (`Rotate V (-1) (-1) C` reverses
composition using `β.inv`). -/
@[reassoc] theorem eComp_comp_leftDualStarMap [LeftRigidVMonoidal V C] (a b c : C) :
    eComp V a b c ≫ leftDualStarMap V a c =
      (leftDualStarMap V a b ⊗ₘ leftDualStarMap V b c) ≫
        (β_ (leftDual V c ⟶[V] leftDual V b) (leftDual V b ⟶[V] leftDual V a)).inv ≫
        eComp V (leftDual V c) (leftDual V b) (leftDual V a) := by
  let a' := leftDual V a; let b' := leftDual V b; let c' := leftDual V c
  let E_b : 𝟙_ V ⟶ (vTensor V a' (vTensor V b b') ⟶[V] a') :=
    unitTensor V (eId V a') (vEv V b' b) ≫ eHomCast V rfl (tensor_vUnit V a')
  have hsplit1 : ∀ {X Y₁ Y₂ Z₁ Z₂ Z₃ W : V} (f : X ⟶ Y₁) (g : Y₁ ⟶ Y₂) (h1 : Z₁ ⟶ Z₂)
      (h2 : Z₂ ⟶ Z₃) (k : Y₂ ⊗ Z₃ ⟶ W),
      ((f ≫ g) ⊗ₘ (h1 ≫ h2)) ≫ k = (f ⊗ₘ h1) ≫ (g ⊗ₘ h2) ≫ k :=
    fun f g h1 h2 k ↦ by rw [← tensorHom_comp_tensorHom_assoc]
  rw [leftDualStarMap_eq_formula V a c, eComp_comp_tensorLeftHom_eId_assoc,
    eComp_comp_preCompHom_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    eComp_comp_tensorRightHom_eId_assoc, tensorHom_comp_tensorHom_assoc,
    eComp_comp_eHomCast_ends'_assoc, tensorHom_comp_tensorHom_assoc, eComp_comp_postCompHom,
    ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  have hrhs := (leftDualStarMap_comp_tensorLeftHom_postComp V a b c).symm
  simp only [Category.assoc] at hrhs ⊢; rw [hrhs]
  rw [← Category.assoc (leftDualStarMap V b c), ← Category.assoc (tensorLeftHom V a b (eId V a')),
    ← Category.assoc _ (tensorRightHom _ _ _ (eId V c')),
    hsplit1 _ (eHomCast V (vUnit_tensor V c') rfl) _
      (eHomCast V rfl (vTensor_assoc V a' b b') ≫ postCompHom V (vTensor V _ c') E_b)]
  slice_lhs 2 4 =>
    rw [← Category.comp_id (eHomCast V (vUnit_tensor V c') rfl), ← tensorHom_comp_tensorHom_assoc,
      id_tensorHom, ← eComp_comp_postCompHom, ← eComp_comp_eHomCast_ends'_assoc]
  rw [← Category.assoc (tensorLeftHom V a b (eId V a')),
    hsplit1 _ (tensorRightHom _ _ _ (eId V c')) (leftDualStarMap V b c) _]
  slice_lhs 2 3 =>
    rw [tensorRightHom_tensor_tensorLeftHom_eComp V (vUnit V C) c' (vTensor V a' b) b']
  conv_lhs =>
    simp only [Category.assoc]; rw [braiding_inv_naturality_assoc, tensorLeftHom_eId_vUnit']
  have hten : (eHomCast V (vUnit_tensor V c').symm (vUnit_tensor V b').symm ⊗ₘ
        tensorRightHom V (vUnit V C) (vTensor V a' b) (eId V b')) =
      (𝟙 (c' ⟶[V] b') ⊗ₘ tensorRightHom V (vUnit V C) (vTensor V a' b) (eId V b')) ≫
      (eHomCast V rfl (vUnit_tensor V b').symm ⊗ₘ 𝟙 _) ≫
      (eHomCast V (vUnit_tensor V c').symm rfl ⊗ₘ 𝟙 _) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id, Category.comp_id, eHomCast_trans]
  conv_lhs => rw [hten]
  slice_lhs 5 6 => rw [← eHomCast_rfl V (vTensor V (vUnit V C) b') _, ← eComp_comp_eHomCast_ends']
  slice_lhs 6 7 => rw [eHomCast_trans]
  slice_lhs 4 5 => rw [tensorHom_id, eComp_mid_eHomCast, ← id_tensorHom]
  slice_lhs 2 4 =>
    rw [tensorHom_comp_tensorHom_assoc, Category.comp_id, tensorHom_comp_tensorHom,
      Category.comp_id]
  slice_lhs 3 5 => rw [eComp_comp_eHomCast_ends'_assoc, eHomCast_rfl, eComp_comp_postCompHom]
  conv_lhs =>
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, Category.comp_id]
    simp only [Category.assoc, eHomCast_trans]
    rw [← leftDualStarMap_eq_formula V a b, ← braiding_inv_naturality_assoc]

@[reassoc] private lemma preCompHom_eHomCast_split {a a' b b' y y' : C} (ha : a = a')
    (hb : b = b') (hy : y = y') (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    preCompHom V y f ≫ eHomCast V ha hy = eHomCast V hb hy ≫
      preCompHom V y' (f ≫ eHomCast V rfl hb) ≫ eHomCast V ha rfl := by subst ha hb hy; simp

private lemma unitComp_eHomCast_dom' {a a' b c : C} (ha : a = a')
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (b ⟶[V] c)) :
    unitComp V f g ≫ eHomCast V ha rfl = unitComp V (f ≫ eHomCast V ha rfl) g := by subst ha; simp

private lemma preCompHom_eHomCast_cod_split {a b b' y y' : C} (hb : b = b') (hy : y = y')
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) : preCompHom V y (f ≫ eHomCast V rfl hb) =
      eHomCast V hb.symm hy ≫ preCompHom V y' f ≫ eHomCast V rfl hy.symm := by
  subst hb hy; simp

@[reassoc] private lemma postCompHom_eHomCast_split {x x' a b b' : C} (hx : x = x')
    (hb : b = b') (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    postCompHom V x f ≫ eHomCast V hx hb =
      eHomCast V hx rfl ≫ postCompHom V x' (f ≫ eHomCast V rfl hb) := by subst hx hb; simp

@[reassoc] private lemma tensorRightHom_eId_comp_unsplit (a b c d : C) :
    tensorRightHom V c d (eId V a) ≫ tensorRightHom V (vTensor V c a) (vTensor V d a) (eId V b) =
      tensorRightHom V c d (eId V (vTensor V a b)) ≫
        eHomCast V (vTensor_assoc V c a b).symm (vTensor_assoc V d a b).symm := by
  rw [← tensorRightHom_eId_comp' V a b c d, Category.assoc, Category.assoc, eHomCast_trans,
    eHomCast_rfl, Category.comp_id]

/-- Right-tensor compatibility of `exactRightStarMap` with `VExactPairing.tensor`. -/
theorem exactRightStarMap_tensorRight {a a' b b' c c' : C}
    (pa : VExactPairing V a a') (pb : VExactPairing V b b') (pc : VExactPairing V c c') :
    tensorRightHom V a c (eId V b) ≫
        exactRightStarMap V (VExactPairing.tensor V pa pb) (VExactPairing.tensor V pc pb) =
      exactRightStarMap V pa pc ≫ tensorLeftHom V c' a' (eId V b') := by
  let pab := VExactPairing.tensor V pa pb; let pcb := VExactPairing.tensor V pc pb
  let d1 : vTensor V (vTensor V a (vUnit V C)) a' = vTensor V a a' :=
    congrArg (vTensor V · a') (tensor_vUnit V a)
  let c1 : vTensor V (vTensor V a (vTensor V b b')) a' =
      vTensor V (vTensor V a b) (vTensor V b' a') :=
    (congrArg (vTensor V · a') (vTensor_assoc V a b b').symm).trans
      (vTensor_assoc V (vTensor V a b) b' a')
  have hpab : pab.coev = unitComp V pa.coev
      (unitTensor V (unitTensor V (eId V a) pb.coev ≫ eHomCast V (tensor_vUnit V a) rfl)
          (eId V a') ≫ eHomCast V rfl c1) := by
    change unitComp V pa.coev
        (unitTensor V (unitTensor V (eId V a) pb.coev) (eId V a') ≫ eHomCast V d1 c1) = _
    rw [unitTensor_eHomCast_left', Category.assoc, eHomCast_trans]
  rw [exactRightStarMap_eq_formula, exactRightStarMap_eq_formula, hpab, ← preCompHom_comp_assoc]
  have h1 : tensorRightHom V a c (eId V b) ≫
      tensorRightHom V (vTensor V a b) (vTensor V c b) (eId V (vTensor V b' a')) ≫
      preCompHom V (vTensor V (vTensor V c b) (vTensor V b' a'))
        (unitTensor V (unitTensor V (eId V a) pb.coev ≫ eHomCast V (tensor_vUnit V a) rfl)
            (eId V a') ≫ eHomCast V rfl c1) =
      postCompHom V a (unitTensor V (eId V c) pb.coev ≫
          eHomCast V (tensor_vUnit V c) rfl) ≫
        tensorRightHom V a (vTensor V c (vTensor V b b')) (eId V a') ≫
        eHomCast V rfl ((congrArg (vTensor V · a') (vTensor_assoc V c b b').symm).trans
          (vTensor_assoc V (vTensor V c b) b' a')) := by
    rw [← tensorRightHom_eId_comp'_assoc V b' a' (vTensor V a b) (vTensor V c b)]
    slice_lhs 1 2 => rw [tensorRightHom_eId_comp_unsplit V b b' a c]
    slice_lhs 2 3 => rw [eHomCast_tensorRightHom']
    simp only [Category.assoc]
    rw [preCompHom_eHomCast_cod_split V (hb := c1) (hy := rfl), eHomCast_rfl, Category.comp_id]
    slice_lhs 3 5 => rw [eHomCast_trans, eHomCast_trans]
    rw [eHomCast_cod_preCompHom', ← preCompHom_tensorRightHom_assoc, preCompHom_eHomCast_dom']
    simp only [Category.assoc]
    rw [← preCompHom_tensorRightHom_assoc, preCompHom_eId, Category.id_comp]
    have htr : tensorRightHom V a c pb.coev ≫ eHomCast V (tensor_vUnit V a) rfl =
        postCompHom V a (unitTensor V (eId V c) pb.coev ≫
          eHomCast V (tensor_vUnit V c) rfl) := by
      rw [tensorRightHom_eq_postComp', tensorRightHom_eId_vUnit', Category.assoc,
        eHomCast_postCompHom'_assoc, eHomCast_trans, eHomCast_rfl, Category.comp_id]
    slice_lhs 1 2 => rw [htr]
    simp only [Category.assoc]
  slice_lhs 1 3 => rw [h1]
  simp only [Category.assoc]
  rw [postCompHom_tensorRightHom_assoc, ← postCompHom_eHomCast_cod'_assoc,
    ← preCompHom_postCompHom_assoc, postCompHom_tensorLeftHom_assoc,
    postCompHom_eHomCast_split_assoc, postCompHom_comp]
  have hcast_ev : pcb.ev = unitComp V (unitTensor V (eId V b') (unitTensor V pc.ev (eId V b)) ≫
      eHomCast V ((congrArg (vTensor V b') (vTensor_assoc V c' c b)).trans
          (vTensor_assoc V b' c' (vTensor V c b)).symm)
        (congrArg (vTensor V b') (vUnit_tensor V b))) pb.ev := rfl
  let t2 : vTensor V (vTensor V b' c') (vTensor V c a') =
      vTensor V b' (vTensor V (vTensor V c' c) a') :=
    (vTensor_assoc V b' c' (vTensor V c a')).trans
      (congrArg (vTensor V b') (vTensor_assoc V c' c a').symm)
  have hev : unitComp V (unitTensor V (eId V (vTensor V b' c'))
        (unitTensor V (unitTensor V (eId V c) pb.coev ≫ eHomCast V (tensor_vUnit V c) rfl)
            (eId V a') ≫
          eHomCast V rfl ((congrArg (vTensor V · a') (vTensor_assoc V c b b').symm).trans
            (vTensor_assoc V (vTensor V c b) b' a'))) ≫
          eHomCast V rfl (vTensor_assoc V (vTensor V b' c') (vTensor V c b) (vTensor V b' a')).symm)
        (unitTensor V pcb.ev (eId V (vTensor V b' a')) ≫
          eHomCast V rfl (vUnit_tensor V (vTensor V b' a'))) =
      unitTensor V (eId V b') (unitTensor V pc.ev (eId V a') ≫
          eHomCast V rfl (vUnit_tensor V a')) ≫
        eHomCast V t2.symm rfl := by
    apply UnitCat.homTo_inj V; rw [hcast_ev]; change UnitCat.homOf V _ = UnitCat.homOf V _
    simp only [UnitCat.homOf_unitComp, UnitCat.homOf_unitTensor, UnitCat.homOf_eId,
      UnitCat.homOf_eHomCast, UnitCat.castIso_rfl_hom, UnitCat.castIso_rfl_inv,
      UnitCat.castIso_inv_tensor_vUnit, UnitCat.castIso_vUnit_tensor,
      UnitCat.castIso_vTensor_assoc_symm, Category.id_comp, Category.comp_id, Category.assoc]
    rw [UnitCat.castIso_whiskerLeft V b' (vUnit_tensor V b), UnitCat.castIso_vUnit_tensor,
      UnitCat.castIso_hom_trans V (congrArg (vTensor V · a') (vTensor_assoc V c b b').symm)
        (vTensor_assoc V (vTensor V c b) b' a'),
      UnitCat.castIso_whiskerRight V (vTensor_assoc V c b b').symm a',
      UnitCat.castIso_vTensor_assoc_symm, UnitCat.castIso_vTensor_assoc,
      UnitCat.castIso_inv_trans V (congrArg (vTensor V b') (vTensor_assoc V c' c b))
        (vTensor_assoc V b' c' (vTensor V c b)).symm,
      UnitCat.castIso_inv_vTensor_assoc_symm,
      UnitCat.castIso_inv_whiskerLeft V b' (vTensor_assoc V c' c b),
      UnitCat.castIso_inv_vTensor_assoc,
      show (UnitCat.castIso V t2.symm).inv =
          (UnitCat.castIso V (vTensor_assoc V b' c' (vTensor V c a'))).hom ≫
            (UnitCat.castIso V (congrArg (vTensor V b') (vTensor_assoc V c' c a').symm)).hom
        from UnitCat.castIso_inv_trans_symm V _ _,
      UnitCat.castIso_vTensor_assoc,
      UnitCat.castIso_whiskerLeft V b' (vTensor_assoc V c' c a').symm,
      UnitCat.castIso_vTensor_assoc_symm]
    simp only [id_tensorHom, tensorHom_id, MonoidalCategory.whiskerLeft_comp,
      comp_whiskerRight, Category.assoc]
    let B := UnitCat.of V b; let B' := UnitCat.of V b'
    let Cc := UnitCat.of V c; let Cc' := UnitCat.of V c'; let A' := UnitCat.of V a'
    have step1 : (B' ⊗ Cc') ◁ (ρ_ Cc).inv ▷ A' ≫
        (B' ⊗ Cc') ◁ (Cc ◁ UnitCat.homOf V pb.coev) ▷ A' ≫
        (B' ⊗ Cc') ◁ (α_ Cc B B').inv ▷ A' ≫ (B' ⊗ Cc') ◁ (α_ (Cc ⊗ B) B' A').hom ≫
        (α_ (B' ⊗ Cc') (Cc ⊗ B) (B' ⊗ A')).inv ≫ (α_ B' Cc' (Cc ⊗ B)).hom ▷ (B' ⊗ A') ≫
        (B' ◁ (α_ Cc' Cc B).inv) ▷ (B' ⊗ A') =
      (α_ B' Cc' (Cc ⊗ A')).hom ≫ B' ◁ (α_ Cc' Cc A').inv ≫
        B' ◁ ((ρ_ (Cc' ⊗ Cc)).inv ▷ A') ≫
        B' ◁ (((Cc' ⊗ Cc) ◁ UnitCat.homOf V pb.coev) ▷ A') ≫
        B' ◁ ((α_ (Cc' ⊗ Cc) B B').inv ▷ A') ≫ B' ◁ (α_ ((Cc' ⊗ Cc) ⊗ B) B' A').hom ≫
        (α_ B' ((Cc' ⊗ Cc) ⊗ B) (B' ⊗ A')).inv := by monoidal
    have step2 : B' ◁ ((α_ (Cc' ⊗ Cc) B B').inv ▷ A') ≫
        B' ◁ (α_ ((Cc' ⊗ Cc) ⊗ B) B' A').hom ≫
        (α_ B' ((Cc' ⊗ Cc) ⊗ B) (B' ⊗ A')).inv ≫
        (B' ◁ (UnitCat.homOf V pc.ev ▷ B)) ▷ (B' ⊗ A') =
      B' ◁ ((UnitCat.homOf V pc.ev ▷ (B ⊗ B')) ▷ A') ≫
        B' ◁ ((α_ (𝟙_ (UnitCat V C)) B B').inv ▷ A') ≫
        B' ◁ (α_ (𝟙_ (UnitCat V C) ⊗ B) B' A').hom ≫
        (α_ B' (𝟙_ (UnitCat V C) ⊗ B) (B' ⊗ A')).inv := by monoidal
    have step_ex : B' ◁ (((Cc' ⊗ Cc) ◁ UnitCat.homOf V pb.coev) ▷ A') ≫
        B' ◁ ((UnitCat.homOf V pc.ev ▷ (B ⊗ B')) ▷ A') =
      B' ◁ ((UnitCat.homOf V pc.ev ▷ 𝟙_ (UnitCat V C)) ▷ A') ≫
        B' ◁ ((𝟙_ (UnitCat V C) ◁ UnitCat.homOf V pb.coev) ▷ A') := by
      rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
        ← comp_whiskerRight, ← comp_whiskerRight]
      congr 2
      let f_ev : Cc' ⊗ Cc ⟶ 𝟙_ (UnitCat V C) := UnitCat.homOf V pc.ev
      let g_coev : 𝟙_ (UnitCat V C) ⟶ B ⊗ B' := UnitCat.homOf V pb.coev
      simpa only [f_ev, g_coev] using whisker_exchange f_ev g_coev
    have step3 : B' ◁ ((ρ_ (Cc' ⊗ Cc)).inv ▷ A') ≫
        B' ◁ ((UnitCat.homOf V pc.ev ▷ 𝟙_ (UnitCat V C)) ▷ A') ≫
        B' ◁ ((𝟙_ (UnitCat V C) ◁ UnitCat.homOf V pb.coev) ▷ A') ≫
        B' ◁ ((α_ (𝟙_ (UnitCat V C)) B B').inv ▷ A') ≫
        B' ◁ (α_ (𝟙_ (UnitCat V C) ⊗ B) B' A').hom ≫
        (α_ B' (𝟙_ (UnitCat V C) ⊗ B) (B' ⊗ A')).inv ≫
        (B' ◁ (λ_ B).hom) ▷ (B' ⊗ A') ≫ UnitCat.homOf V pb.ev ▷ (B' ⊗ A') ≫
        (λ_ (B' ⊗ A')).hom =
      B' ◁ (UnitCat.homOf V pc.ev ▷ A') ≫ B' ◁ (λ_ A').hom ≫ (ρ_ B').inv ▷ A' ≫
        (B' ◁ UnitCat.homOf V pb.coev ≫ (α_ B' B B').inv ≫
          UnitCat.homOf V pb.ev ▷ B') ▷ A' ≫ (λ_ B').hom ▷ A' := by monoidal
    change (B' ⊗ Cc') ◁ (ρ_ Cc).inv ▷ A' ≫ (B' ⊗ Cc') ◁ (Cc ◁ UnitCat.homOf V pb.coev) ▷ A' ≫
        (B' ⊗ Cc') ◁ (α_ Cc B B').inv ▷ A' ≫ (B' ⊗ Cc') ◁ (α_ (Cc ⊗ B) B' A').hom ≫
        (α_ (B' ⊗ Cc') (Cc ⊗ B) (B' ⊗ A')).inv ≫ (α_ B' Cc' (Cc ⊗ B)).hom ▷ (B' ⊗ A') ≫
        (B' ◁ (α_ Cc' Cc B).inv) ▷ (B' ⊗ A') ≫ (B' ◁ (UnitCat.homOf V pc.ev ▷ B)) ▷ (B' ⊗ A') ≫
        (B' ◁ (λ_ B).hom) ▷ (B' ⊗ A') ≫ UnitCat.homOf V pb.ev ▷ (B' ⊗ A') ≫
        (λ_ (B' ⊗ A')).hom =
      (α_ B' Cc' (Cc ⊗ A')).hom ≫ B' ◁ (α_ Cc' Cc A').inv ≫
        B' ◁ (UnitCat.homOf V pc.ev ▷ A') ≫ B' ◁ (λ_ A').hom
    slice_lhs 1 7 => rw [step1]
    simp only [Category.assoc]
    slice_lhs 5 8 => rw [step2]
    slice_lhs 4 5 => rw [step_ex]
    simp only [Category.assoc]
    slice_lhs 3 11 => rw [step3]
    rw [unitCat_coev_ev V pb]; monoidal
  rw [hev, postCompHom_eHomCast_dom']
  slice_lhs 3 3 => rw [← tensorLeftHom_eId_comp' V b' c' (vUnit V C) (vTensor V c a')]
  simp only [Category.assoc, eHomCast_trans]
  symm; rw [postCompHom_tensorLeftHom, eHomCast_tensorLeftHom'_assoc]

private def exactRightStarIso {a a' b b' : C}
    (pa : VExactPairing V a a') (pb : VExactPairing V b b') :
    (a ⟶[V] b) ≅ (b' ⟶[V] a') :=
  @eHomCastIso V _ _ _ C _ _ _ _ _ (vUnit_tensor V a).symm rfl ≪≫
    @vTensorRightHomIso V _ _ _ C _ (vUnit V C) b a a' pa ≪≫
    (@vTensorLeftHomIso V _ _ _ C _ b b' (vUnit V C) a' pb).symm ≪≫
    @eHomCastIso V _ _ _ C _ _ _ _ _ (tensor_vUnit V b') rfl

private lemma exactRightStarIso_hom {a a' b b' : C}
    (pa : VExactPairing V a a') (pb : VExactPairing V b b') :
    (exactRightStarIso V pa pb).hom = exactRightStarMap V pa pb := by
  dsimp only [exactRightStarIso, Iso.trans_hom, Iso.symm_hom]
  rw [eHomCastIso_hom, eHomCastIso_hom, vTensorRightHomIso_hom, vTensorLeftHomIso_inv,
    vCoev_eq', vEv_eq']
  simp only [Category.assoc]
  rw [eHomCast_tensorRightHom'_assoc, eHomCast_trans_assoc, eHomCast_preCompHom'_assoc,
    eHomCast_rfl, Category.id_comp]
  have hcoev : (unitTensor V (eId V (vUnit V C)) pa.coev ≫
      eHomCast V (tensor_vUnit V (vUnit V C)) rfl) ≫
      eHomCast V rfl ((congrArg (vTensor V · a') (vUnit_tensor V a).symm).trans
        (vTensor_assoc V (vUnit V C) a a')).symm = pa.coev := by
    rw [Category.assoc, eHomCast_trans]; convert unitTensor_eId_vUnit_left V pa.coev
  rw [hcoev, ← eHomCast_dom_postCompHom', eHomCast_trans_assoc,
    ← exactRightStarMap_eq_formula]

private lemma exactRightStarIso_inv {a a' b b' : C}
    (pa : VExactPairing V a a') (pb : VExactPairing V b b') :
    (exactRightStarIso V pa pb).inv = exactLeftStarMap V pb pa := by
  dsimp only [exactRightStarIso, Iso.trans_inv, Iso.symm_inv]
  rw [eHomCastIso_inv, eHomCastIso_inv, vTensorLeftHomIso_hom, vTensorRightHomIso_inv,
    vCoev_eq', vEv_eq']
  simp only [Category.assoc]
  rw [eHomCast_tensorLeftHom'_assoc, eHomCast_trans_assoc, eHomCast_preCompHom'_assoc,
    eHomCast_rfl, Category.id_comp]
  have hcoev : (unitTensor V pb.coev (eId V (vUnit V C)) ≫
      eHomCast V (vUnit_tensor V (vUnit V C)) rfl) ≫
      eHomCast V rfl ((congrArg (vTensor V b) (tensor_vUnit V b').symm).trans
        (vTensor_assoc V b b' (vUnit V C)).symm).symm = pb.coev := by
    rw [Category.assoc, eHomCast_trans]; convert unitTensor_eId_vUnit_right V pb.coev
  rw [hcoev, ← eHomCast_dom_postCompHom', eHomCast_trans_assoc,
    ← exactLeftStarMap_eq_formula]

/-- `exactRightStarMap V pa pb` and `exactLeftStarMap V pb pa` are mutual left/right inverses. -/
@[reassoc (attr := simp)]
theorem exactRightStarMap_comp_exactLeftStarMap {a a' b b' : C}
    (pa : VExactPairing V a a') (pb : VExactPairing V b b') :
    exactRightStarMap V pa pb ≫ exactLeftStarMap V pb pa = 𝟙 (a ⟶[V] b) := by
  rw [← exactRightStarIso_hom, ← exactRightStarIso_inv, Iso.hom_inv_id]

/-- `exactLeftStarMap V pb pa` and `exactRightStarMap V pa pb` are mutual inverses. -/
@[reassoc (attr := simp)]
theorem exactLeftStarMap_comp_exactRightStarMap {a a' b b' : C}
    (pa : VExactPairing V a a') (pb : VExactPairing V b b') :
    exactLeftStarMap V pb pa ≫ exactRightStarMap V pa pb = 𝟙 (b' ⟶[V] a') := by
  rw [← exactRightStarIso_hom, ← exactRightStarIso_inv, Iso.inv_hom_id]

/-- Left-tensor compatibility of `exactLeftStarMap` with `VExactPairing.tensor`. -/
theorem exactLeftStarMap_tensorLeft {a a' b b' c c' : C}
    (pa : VExactPairing V a' a) (pb : VExactPairing V b' b) (pc : VExactPairing V c' c) :
    tensorLeftHom V a c (eId V b) ≫
        exactLeftStarMap V (VExactPairing.tensor V pa pb) (VExactPairing.tensor V pc pb) =
      exactLeftStarMap V pa pc ≫ tensorRightHom V c' a' (eId V b') := by
  have h := exactRightStarMap_tensorRight V pc pb pa
  have h' := congrArg (fun k ↦ exactLeftStarMap V pa pc ≫ k ≫
      exactLeftStarMap V (VExactPairing.tensor V pa pb) (VExactPairing.tensor V pc pb)) h
  simp only [Category.assoc, exactRightStarMap_comp_exactLeftStarMap, Category.comp_id,
    exactLeftStarMap_comp_exactRightStarMap_assoc] at h'
  exact h'.symm

private lemma vTensorLeftHom_pb_cancel {b b' : C} (pb : VExactPairing V b b') (W : C) :
    tensorLeftHom V b' W (eId V b) ≫ preCompHom V (vTensor V b W) pb.coev ≫
        tensorLeftHom V (vUnit V C) (vTensor V b W) (eId V b') ≫
        eHomCast V (tensor_vUnit V b') (vTensor_assoc V b' b W).symm ≫
        postCompHom V b' (unitTensor V pb.ev (eId V W) ≫ eHomCast V rfl (vUnit_tensor V W)) =
      𝟙 (b' ⟶[V] W) := by
  have hiso := congrArg (fun k ↦ eHomCast V (tensor_vUnit V b').symm rfl ≫ k ≫
      eHomCast V (tensor_vUnit V b') rfl)
    (@vTensorLeftHomIso V _ _ _ C _ b b' (vUnit V C) W pb).hom_inv_id
  rw [Category.id_comp, eHomCast_trans, eHomCast_rfl] at hiso
  refine Eq.trans ?_ hiso
  rw [vTensorLeftHomIso_hom, vTensorLeftHomIso_inv, vCoev_eq', vEv_eq']
  simp only [Category.assoc]
  rw [eHomCast_tensorLeftHom'_assoc, eHomCast_trans_assoc, eHomCast_preCompHom'_assoc,
    eHomCast_rfl, Category.id_comp]
  have hcoev : (unitTensor V pb.coev (eId V (vUnit V C)) ≫
      eHomCast V (vUnit_tensor V (vUnit V C)) rfl) ≫
      eHomCast V rfl ((congrArg (vTensor V b) (tensor_vUnit V b').symm).trans
        (vTensor_assoc V b b' (vUnit V C)).symm).symm = pb.coev := by
    rw [Category.assoc, eHomCast_trans]; convert unitTensor_eId_vUnit_right V pb.coev
  rw [hcoev, ← eHomCast_dom_postCompHom', eHomCast_trans_assoc]

/-- Left-tensor compatibility of `exactRightStarMap` with `VExactPairing.tensor`. -/
theorem exactRightStarMap_tensorLeft {a a' b b' c c' : C}
    (pa : VExactPairing V a a') (pb : VExactPairing V b b') (pc : VExactPairing V c c') :
    tensorLeftHom V a c (eId V b) ≫
        exactRightStarMap V (VExactPairing.tensor V pb pa) (VExactPairing.tensor V pb pc) =
      exactRightStarMap V pa pc ≫ tensorRightHom V c' a' (eId V b') := by
  let pba := VExactPairing.tensor V pb pa; let pbc := VExactPairing.tensor V pb pc
  have hpba : pba.coev = unitComp V pb.coev
      ((unitTensor V (unitTensor V (eId V b) pa.coev) (eId V b') ≫
        eHomCast V (congrArg (vTensor V · b') (tensor_vUnit V b)) rfl) ≫
        eHomCast V rfl ((congrArg (vTensor V · b') (vTensor_assoc V b a a').symm).trans
          (vTensor_assoc V (vTensor V b a) a' b'))) := by
    change unitComp V pb.coev (unitTensor V _ _ ≫ eHomCast V _ _) = _
    rw [Category.assoc, eHomCast_trans]
  have hpbc : pbc.ev = unitComp V
      (unitTensor V (eId V c') (unitTensor V pb.ev (eId V c)) ≫
        eHomCast V ((congrArg (vTensor V c') (vTensor_assoc V b' b c)).trans
            (vTensor_assoc V c' b' (vTensor V b c)).symm)
          (congrArg (vTensor V c') (vUnit_tensor V c)))
      pc.ev := rfl
  rw [exactRightStarMap_eq_formula, exactRightStarMap_eq_formula, hpba, ← preCompHom_comp_assoc]
  rw [tensorLeftHom_eId_comp_tensorRightHom_eId'_assoc V b (vTensor V a' b') a c]
  rw [← tensorRightHom_eId_comp'_assoc V a' b' a c]
  rw [eHomCast_tensorLeftHom'_assoc]
  rw [preCompHom_eHomCast_cod_split V (hb := ((congrArg (vTensor V · b')
      (vTensor_assoc V b a a').symm).trans (vTensor_assoc V (vTensor V b a) a' b')))
      (hy := rfl),
    eHomCast_rfl, Category.comp_id]
  simp only [Category.assoc]
  rw [eHomCast_trans_assoc, eHomCast_trans_assoc]
  rw [eHomCast_preCompHom'_assoc]
  have hinner : ∀ hb : vTensor V (vTensor V b (vTensor V a a')) b' =
        vTensor V b (vTensor V (vTensor V a a') b'),
      (unitTensor V (unitTensor V (eId V b) pa.coev) (eId V b') ≫
        eHomCast V (congrArg (vTensor V · b') (tensor_vUnit V b)) rfl) ≫
        eHomCast V rfl hb =
      unitTensor V (eId V b) (unitTensor V pa.coev (eId V b')) ≫
        eHomCast V (congrArg (vTensor V b) (vUnit_tensor V b')) rfl := by
    intro hb; rw [unitTensor_assoc', Category.assoc, Category.assoc, eHomCast_trans, eHomCast_trans]
  rw [hinner, preCompHom_eHomCast_dom']
  simp only [Category.assoc]
  rw [← preCompHom_tensorLeftHom_assoc]
  rw [← preCompHom_tensorRightHom_assoc]
  rw [eHomCast_trans_assoc]
  have h56 : ∀ hb : vTensor V b (vTensor V (vTensor V c a') b') =
        vTensor V (vTensor V b c) (vTensor V a' b'),
      eHomCast V (congrArg (vTensor V b) (vUnit_tensor V b')) hb =
        eHomCast V (congrArg (vTensor V b) (vUnit_tensor V b')) rfl ≫ eHomCast V rfl hb :=
    fun hb ↦ by rw [eHomCast_trans]
  rw [h56, ← Category.assoc (tensorLeftHom _ _ _ (eId V b)),
    ← eHomCast_tensorLeftHom'_assoc V (ha := vUnit_tensor V b') (hd := rfl)]
  simp only [Category.assoc]
  rw [eHomCast_cod_preCompHom'_assoc]
  rw [hpbc, ← unitComp_eId_right V (eId V (vTensor V a' b')), ← unitTensor_unitComp_interchange]
  have hecast : (unitTensor V
      (unitTensor V (eId V c') (unitTensor V pb.ev (eId V c)) ≫
        eHomCast V ((congrArg (vTensor V c') (vTensor_assoc V b' b c)).trans
            (vTensor_assoc V c' b' (vTensor V b c)).symm)
          (congrArg (vTensor V c') (vUnit_tensor V c)))
      (eId V (vTensor V a' b'))) =
      unitTensor V (eId V c') (unitTensor V pb.ev (eId V (vTensor V (vTensor V c a') b'))) ≫
        eHomCast V
          ((((congrArg (vTensor V c') (vTensor_assoc V b' b (vTensor V (vTensor V c a') b'))).trans
            (congrArg (vTensor V c') (congrArg (vTensor V b')
              (((vTensor_assoc V b (vTensor V c a') b').symm.trans
                (congrArg (vTensor V · b') (vTensor_assoc V b c a').symm)).trans
                (vTensor_assoc V (vTensor V b c) a' b'))))).trans
            (vTensor_assoc V c' b' (vTensor V (vTensor V b c) (vTensor V a' b'))).symm).trans
            (vTensor_assoc V (vTensor V c' b') (vTensor V b c) (vTensor V a' b')).symm)
          (((congrArg (vTensor V c') (vUnit_tensor V (vTensor V (vTensor V c a') b'))).trans
            (congrArg (vTensor V c') (vTensor_assoc V c a' b'))).trans
            (vTensor_assoc V c' c (vTensor V a' b')).symm) := by
    rw [unitTensor_eHomCast_left', unitTensor_assoc']
    have heid : eId V (vTensor V c (vTensor V a' b')) =
        eId V (vTensor V (vTensor V c a') b') ≫
          eHomCast V (vTensor_assoc V c a' b') (vTensor_assoc V c a' b') := by
      rw [eId_comp_eHomCast]
    have ha2 := unitTensor_assoc' V pb.ev (eId V c) (eId V (vTensor V a' b'))
    rw [unitTensor_eId, heid, unitTensor_eHomCast_right'] at ha2
    rw [ha2, unitTensor_eHomCast_right', unitTensor_eHomCast_right']
    simp only [Category.assoc, eHomCast_trans]
  rw [hecast, unitComp_eHomCast_left', postCompHom_eHomCast_cod', postCompHom_eHomCast_dom',
    ← postCompHom_comp]
  simp only [Category.assoc]
  rw [eHomCast_trans_assoc]
  have htl : ∀ {x y x' y' : C}
      (hx : vTensor V (vTensor V c' b') x = vTensor V c' x')
      (hy : vTensor V (vTensor V c' b') y = vTensor V c' y')
      (hx' : vTensor V b' x = x') (hy' : vTensor V b' y = y'),
      tensorLeftHom V x y (eId V (vTensor V c' b')) ≫ eHomCast V hx hy =
        tensorLeftHom V x y (eId V b') ≫ eHomCast V hx' hy' ≫
          tensorLeftHom V x' y' (eId V c') := by
    intro x y x' y' hx hy hx' hy'
    rw [← tensorLeftHom_eId_comp'_assoc V c' b' x y, eHomCast_trans]
    congr 1
    rw [← eHomCast_tensorLeftHom' (V := V) (ha := hx') (hd := hy')]
  slice_lhs 8 9 =>
    rw [htl _ _ (tensor_vUnit V b')
      ((congrArg (vTensor V b') (((vTensor_assoc V b (vTensor V c a') b').symm.trans
        (congrArg (vTensor V · b') (vTensor_assoc V b c a').symm)).trans
        (vTensor_assoc V (vTensor V b c) a' b')).symm).trans
        (vTensor_assoc V b' b (vTensor V (vTensor V c a') b')).symm)]
  simp only [Category.assoc]
  slice_lhs 10 11 => rw [← postCompHom_tensorLeftHom]
  simp only [Category.assoc]
  slice_lhs 7 8 => rw [eHomCast_tensorLeftHom']
  slice_lhs 8 9 => rw [eHomCast_trans]
  have hv := vTensorLeftHom_pb_cancel V pb (vTensor V (vTensor V c a') b')
  rw [postCompHom_eHomCast_cod'] at hv
  have hv' : tensorLeftHom V b' (vTensor V (vTensor V c a') b') (eId V b) ≫
      preCompHom V (vTensor V b (vTensor V (vTensor V c a') b')) pb.coev ≫
      tensorLeftHom V (vUnit V C) (vTensor V b (vTensor V (vTensor V c a') b')) (eId V b') ≫
      eHomCast V (tensor_vUnit V b') (vTensor_assoc V b' b (vTensor V (vTensor V c a') b')).symm ≫
      postCompHom V b' (unitTensor V pb.ev (eId V (vTensor V (vTensor V c a') b'))) =
      eHomCast V rfl (vUnit_tensor V (vTensor V (vTensor V c a') b')).symm := by
    have hv1 := congrArg
      (· ≫ eHomCast V rfl (vUnit_tensor V (vTensor V (vTensor V c a') b')).symm) hv
    simpa only [Category.assoc, eHomCast_trans, eHomCast_rfl, Category.comp_id,
      Category.id_comp] using hv1
  slice_lhs 5 9 => exact hv'
  simp only [Category.assoc]
  slice_lhs 4 6 => rw [eHomCast_trans_assoc, eHomCast_tensorLeftHom']
  simp only [Category.assoc]
  have htr : tensorRightHom V (vUnit V C) (vTensor V c a') (eId V b') ≫
      tensorLeftHom V (vTensor V (vUnit V C) b') (vTensor V (vTensor V c a') b') (eId V c') =
      tensorLeftHom V (vUnit V C) (vTensor V c a') (eId V c') ≫
        tensorRightHom V (vTensor V c' (vUnit V C)) (vTensor V c' (vTensor V c a')) (eId V b') ≫
        eHomCast V (vTensor_assoc V c' (vUnit V C) b')
          (vTensor_assoc V c' (vTensor V c a') b') :=
    (tensorLeftHom_eId_comp_tensorRightHom_eId V c' b' (vUnit V C) (vTensor V c a')).symm
  slice_lhs 3 4 => rw [htr]
  simp only [Category.assoc]
  slice_lhs 5 6 => rw [eHomCast_trans]
  have hsplit3 :
      tensorRightHom V (vTensor V c' (vUnit V C)) (vTensor V c' (vTensor V c a')) (eId V b') =
      eHomCast V (tensor_vUnit V c') (vTensor_assoc V c' c a').symm ≫
        tensorRightHom V c' (vTensor V (vTensor V c' c) a') (eId V b') ≫
        eHomCast V (congrArg (vTensor V · b') (tensor_vUnit V c').symm)
          (congrArg (vTensor V · b') (vTensor_assoc V c' c a')) := by
    rw [eHomCast_tensorRightHom'_assoc, eHomCast_trans, eHomCast_rfl, Category.comp_id]
  rw [hsplit3]
  simp only [Category.assoc]
  slice_lhs 6 8 => rw [eHomCast_trans_assoc, eHomCast_postCompHom']
  simp only [Category.assoc]
  have hu' : unitTensor V pc.ev (eId V (vTensor V a' b')) =
      unitTensor V (unitTensor V pc.ev (eId V a')) (eId V b') ≫
        eHomCast V (vTensor_assoc V (vTensor V c' c) a' b')
          (vTensor_assoc V (vUnit V C) a' b') := by
    rw [← unitTensor_eId V a' b', unitTensor_assoc']
    simp only [Category.assoc, eHomCast_trans, eHomCast_rfl, Category.comp_id]
  rw [hu']
  simp only [Category.assoc, eHomCast_trans]
  rw [postCompHom_eHomCast_cod']
  simp only [Category.assoc]
  slice_lhs 7 8 => rw [eHomCast_trans]
  rw [postCompHom_eHomCast_cod']
  simp only [Category.assoc]
  slice_rhs 6 7 => rw [eHomCast_tensorRightHom']
  slice_rhs 5 6 => rw [postCompHom_tensorRightHom]
  simp only [Category.assoc]

/-- Right-tensor compatibility of `exactLeftStarMap` with `VExactPairing.tensor`. -/
theorem exactLeftStarMap_tensorRight {a a' b b' c c' : C}
    (pa : VExactPairing V a' a) (pb : VExactPairing V b' b) (pc : VExactPairing V c' c) :
    tensorRightHom V a c (eId V b) ≫
        exactLeftStarMap V (VExactPairing.tensor V pb pa) (VExactPairing.tensor V pb pc) =
      exactLeftStarMap V pa pc ≫ tensorLeftHom V c' a' (eId V b') := by
  have h := exactRightStarMap_tensorLeft V pc pb pa
  have h' := congrArg (fun k ↦ exactLeftStarMap V pa pc ≫ k ≫
      exactLeftStarMap V (VExactPairing.tensor V pb pa) (VExactPairing.tensor V pb pc)) h
  simp only [Category.assoc, exactRightStarMap_comp_exactLeftStarMap, Category.comp_id,
    exactLeftStarMap_comp_exactRightStarMap_assoc] at h'
  exact h'.symm

end DualFunctors

end Papers.arxiv_1701_00567
