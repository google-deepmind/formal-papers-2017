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

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.CategoryTheory.Monoidal.Functor
public import Papers.arxiv_1701_00567.StrictMonoidal
public import Papers.arxiv_1701_00567.VMonoidalFunctor
public import Papers.arxiv_1701_00567.RigidVMonoidal

/-!
# Section 3: The Underlying Monoidal Category $\mathcal{C}^{\mathcal{V}}$ and Categorified Trace

Formalizes Section 3 (`enriched.tex:1620-1720`) of Morrison and Penneys (`arXiv:1701.00567v1`).

## Main declarations

- `Papers.arxiv_1701_00567.instMonoidalForgetEnrichment` and
  `Papers.arxiv_1701_00567.instIsStrictMonoidalForgetEnrichment`: the ordinary strict monoidal
  category structure on `ForgetEnrichment V C` ($\mathcal{C}^{\mathcal{V}}$).
- `Papers.arxiv_1701_00567.instLeftRigidForgetEnrichment`,
  `Papers.arxiv_1701_00567.instRightRigidForgetEnrichment`,
  `Papers.arxiv_1701_00567.instRigidForgetEnrichment`, and
  `Papers.arxiv_1701_00567.instStrictDualsForgetEnrichment`: Lemma 3.1
  (`enriched.tex:1643-1649`).
- `Papers.arxiv_1701_00567.instMonoidalUnderlyingFunctor` and
  `Papers.arxiv_1701_00567.instIsMonoidalToForgetEquivalence`: Definition 3.2
  (`enriched.tex:1653-1687`) equipping $\mathcal{G}^{\mathcal{V}}$ with a strong monoidal
  structure and transporting $\mathcal{V}$-monoidal equivalences to monoidal equivalences.
- `Papers.arxiv_1701_00567.homFromFunctor`, `Papers.arxiv_1701_00567.traceFunctor`, and
  `Papers.arxiv_1701_00567.instLaxMonoidalTraceFunctor`: the right-hom functors
  $\mathcal{R}_a : \mathcal{C}^{\mathcal{V}} \to \mathcal{V}$ and the lax monoidal categorified
  trace $\mathrm{Tr}_{\mathcal{V}} = \mathcal{R}_{1_{\mathcal{C}}}$ (`enriched.tex:1690-1710`).
- `Papers.arxiv_1701_00567.rigidTraciator` and `Papers.arxiv_1701_00567.pivotalTraciator`:
  Remark 3.4 (`enriched.tex:1711-1720`).

## Source correspondence

- `enriched.tex`, Section 3 (`lines 1620–1720`,
  `arXiv:1701.00567v1`).
-/

@[expose] public section

namespace Papers.arxiv_1701_00567

open CategoryTheory MonoidalCategory BraidedCategory ForgetEnrichment

universe w v u₁ u₂

section MonoidalForget

variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} [VMonoidalCategory V C]

private lemma homTo_inj' {X Y : ForgetEnrichment V C} {f g : X ⟶ Y}
    (h : homTo V f = homTo V g) : f = g := by
  rw [← homOf_homTo V f, h, homOf_homTo]

private lemma homTo_eqToHom {X Y : ForgetEnrichment V C} (h : X = Y) :
    homTo V (eqToHom h) =
      eId V (ForgetEnrichment.to V X) ≫ eHomCast V rfl (congrArg (ForgetEnrichment.to V) h) := by
  subst h
  simp

private lemma unitComp_eId_cast_right' {a b b₀ b' : C} (f : 𝟙_ V ⟶ (a ⟶[V] b))
    (h0 : b₀ = b) (hb : b₀ = b') : unitComp V f (eId V b₀ ≫ eHomCast V h0 hb) =
      f ≫ eHomCast V rfl (h0.symm.trans hb) := by
  cases h0; cases hb; simp

private lemma unitComp_eId_cast_left' {a' a₀ a b : C} (h0 : a₀ = a') (ha : a₀ = a)
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) : unitComp V (eId V a₀ ≫ eHomCast V h0 ha) f =
      f ≫ eHomCast V (ha.symm.trans h0) rfl := by
  cases h0; cases ha; simp

private lemma homTo_comp_eq_unitComp {X Y Z : ForgetEnrichment V C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    homTo V (f ≫ g) = unitComp V (homTo V f) (homTo V g) := by
  rw [ForgetEnrichment.homTo_comp, unitComp_def, Category.assoc]

private lemma homOf_unitTensor_eqToHom_left {u u' : C} (hu : u = u') (z : C) :
    homOf V (unitTensor V (homTo V (eqToHom (congrArg (of V) hu))) (eId V z)) =
      eqToHom (congrArg (fun t ↦ of V (vTensor V t z)) hu) := by
  subst hu; simp

private lemma homOf_unitTensor_eqToHom_right (w : C) {u u' : C} (hu : u = u') :
    homOf V (unitTensor V (eId V w) (homTo V (eqToHom (congrArg (of V) hu)))) =
      eqToHom (congrArg (fun t ↦ of V (vTensor V w t)) hu) := by
  subst hu; simp

/-- The underlying ordinary category `ForgetEnrichment V C` ($\mathcal{C}^{\mathcal{V}}$) of a
$\mathcal{V}$-monoidal category is a monoidal category (`enriched.tex:1625-1641`). -/
scoped instance instMonoidalForgetEnrichment : MonoidalCategory (ForgetEnrichment V C) where
  tensorObj x y := of V (vTensor V (ForgetEnrichment.to V x) (ForgetEnrichment.to V y))
  whiskerLeft x _ _ g := homOf V (unitTensor V (eId V (ForgetEnrichment.to V x)) (homTo V g))
  whiskerRight f y := homOf V (unitTensor V (homTo V f) (eId V (ForgetEnrichment.to V y)))
  tensorHom f g := homOf V (unitTensor V (homTo V f) (homTo V g))
  tensorUnit := of V (vUnit V C)
  associator x y z := eqToIso (congrArg (of V)
    (vTensor_assoc V (ForgetEnrichment.to V x) (ForgetEnrichment.to V y)
      (ForgetEnrichment.to V z)))
  leftUnitor x := eqToIso (congrArg (of V) (vUnit_tensor V (ForgetEnrichment.to V x)))
  rightUnitor x := eqToIso (congrArg (of V) (tensor_vUnit V (ForgetEnrichment.to V x)))
  tensorHom_def f g := by
    apply homTo_inj' V
    rw [homTo_homOf, homTo_comp_eq_unitComp, homTo_homOf, homTo_homOf,
      unitTensor_unitComp_interchange, unitComp_eId_right, unitComp_eId_left]
  id_tensorHom_id a b := by
    apply homTo_inj' V
    rw [homTo_homOf, ForgetEnrichment.homTo_id, ForgetEnrichment.homTo_id,
      ForgetEnrichment.homTo_id]
    exact unitTensor_eId V (ForgetEnrichment.to V a) (ForgetEnrichment.to V b)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    apply homTo_inj' V
    rw [homTo_homOf, homTo_comp_eq_unitComp, homTo_comp_eq_unitComp, homTo_comp_eq_unitComp,
      homTo_homOf, homTo_homOf]
    exact unitTensor_unitComp_interchange V (homTo V f₁) (homTo V g₁) (homTo V f₂) (homTo V g₂)
  whiskerLeft_id x y := by
    apply homTo_inj' V
    rw [homTo_homOf, ForgetEnrichment.homTo_id, ForgetEnrichment.homTo_id]
    exact unitTensor_eId V (ForgetEnrichment.to V x) (ForgetEnrichment.to V y)
  id_whiskerRight x y := by
    apply homTo_inj' V
    rw [homTo_homOf, ForgetEnrichment.homTo_id, ForgetEnrichment.homTo_id]
    exact unitTensor_eId V (ForgetEnrichment.to V x) (ForgetEnrichment.to V y)
  associator_naturality f₁ f₂ f₃ := by
    apply homTo_inj' V
    dsimp only [eqToIso.hom]
    rw [homTo_comp_eq_unitComp, homTo_comp_eq_unitComp, homTo_homOf, homTo_homOf, homTo_homOf,
      homTo_homOf, homTo_eqToHom V, homTo_eqToHom V,
      unitComp_eId_cast_right' V _ rfl _, unitComp_eId_cast_left' V rfl _ _]
    rw [← unitTensor_assoc, Category.assoc, eHomCast_trans]
  leftUnitor_naturality f := by
    apply homTo_inj' V
    dsimp only [eqToIso.hom]
    rw [homTo_comp_eq_unitComp, homTo_comp_eq_unitComp, homTo_homOf,
      homTo_eqToHom V, homTo_eqToHom V,
      unitComp_eId_cast_right' V _ rfl _, unitComp_eId_cast_left' V rfl _ _]
    simpa using congrArg (· ≫ eHomCast V (vUnit_tensor V _).symm rfl)
      (unitTensor_eId_vUnit_left V (homTo V f))
  rightUnitor_naturality f := by
    apply homTo_inj' V
    dsimp only [eqToIso.hom]
    rw [homTo_comp_eq_unitComp, homTo_comp_eq_unitComp, homTo_homOf,
      homTo_eqToHom V, homTo_eqToHom V,
      unitComp_eId_cast_right' V _ rfl _, unitComp_eId_cast_left' V rfl _ _]
    simpa using congrArg (· ≫ eHomCast V (tensor_vUnit V _).symm rfl)
      (unitTensor_eId_vUnit_right V (homTo V f))
  pentagon w x y z := by
    dsimp only [eqToIso.hom, to_of]
    rw [homOf_unitTensor_eqToHom_left V (vTensor_assoc V _ _ _) _,
      homOf_unitTensor_eqToHom_right V _ (vTensor_assoc V _ _ _)]
    simp
  triangle x y := by
    dsimp only [eqToIso.hom, to_of]
    rw [homOf_unitTensor_eqToHom_right V _ (vUnit_tensor V _),
      homOf_unitTensor_eqToHom_left V (tensor_vUnit V _) _]
    simp

/-- The underlying category `ForgetEnrichment V C` is strictly monoidal (`IsStrictMonoidal`). -/
scoped instance instIsStrictMonoidalForgetEnrichment :
    IsStrictMonoidal (ForgetEnrichment V C) where
  tensorUnit_tensorObj x := congrArg (of V) (vUnit_tensor V (ForgetEnrichment.to V x))
  tensorObj_tensorUnit x := congrArg (of V) (tensor_vUnit V (ForgetEnrichment.to V x))
  tensorObj_assoc x y z := congrArg (of V)
    (vTensor_assoc V (ForgetEnrichment.to V x) (ForgetEnrichment.to V y) (ForgetEnrichment.to V z))
  leftUnitor_eq_eqToIso _ := rfl
  rightUnitor_eq_eqToIso _ := rfl
  associator_eq_eqToIso _ _ _ := rfl

@[simp]
theorem forgetEnrichment_tensorUnit : 𝟙_ (ForgetEnrichment V C) = of V (vUnit V C) := rfl

@[simp]
theorem forgetEnrichment_tensorObj (a b : C) :
    of V a ⊗ of V b = of V (vTensor V a b) := rfl

@[simp]
theorem forgetEnrichment_to_tensorUnit :
    ForgetEnrichment.to V (𝟙_ (ForgetEnrichment V C)) = vUnit V C := rfl

@[simp]
theorem forgetEnrichment_to_tensorObj (X Y : ForgetEnrichment V C) :
    ForgetEnrichment.to V (X ⊗ Y) =
      vTensor V (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y) := rfl

@[simp]
theorem homTo_tensorHom {X₁ Y₁ X₂ Y₂ : ForgetEnrichment V C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    homTo V (f ⊗ₘ g) = unitTensor V (homTo V f) (homTo V g) := rfl

@[simp]
theorem homOf_unitTensor {a b c d : C} (f : 𝟙_ V ⟶ (a ⟶[V] c)) (g : 𝟙_ V ⟶ (b ⟶[V] d)) :
    homOf V (unitTensor V f g) = homOf V f ⊗ₘ homOf V g := rfl

@[simp]
theorem homTo_whiskerLeft (X : ForgetEnrichment V C) {Y Z : ForgetEnrichment V C} (f : Y ⟶ Z) :
    homTo V (X ◁ f) = unitTensor V (eId V (ForgetEnrichment.to V X)) (homTo V f) := rfl

@[simp]
theorem homTo_whiskerRight {X Y : ForgetEnrichment V C} (f : X ⟶ Y) (Z : ForgetEnrichment V C) :
    homTo V (f ▷ Z) = unitTensor V (homTo V f) (eId V (ForgetEnrichment.to V Z)) := rfl

theorem homOf_eId_whiskerLeft (a : C) {b c : C} (f : 𝟙_ V ⟶ (b ⟶[V] c)) :
    homOf V (unitTensor V (eId V a) f) = of V a ◁ homOf V f := rfl

theorem homOf_whiskerRight_eId {a b : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) (c : C) :
    homOf V (unitTensor V f (eId V c)) = homOf V f ▷ of V c := rfl

end MonoidalForget

section RigidityOfUnderlying

variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} [VMonoidalCategory V C]

/-- Any `VExactPairing V a b` induces `ExactPairing (of V a) (of V b)` in `ForgetEnrichment V C`. -/
@[instance_reducible]
def exactPairingForgetEnrichment (a b : C) [VExactPairing V a b] :
    ExactPairing (of V a) (of V b) :=
  VExactPairing.toExactPairing V rfl (fun _ _ ↦ rfl)
    (fun _ {_ _} _ ↦ by simp) (fun {_ _} _ _ ↦ by simp)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) a b

/-- Lemma 3.1 (left duals, `enriched.tex:1643-1649`): if `C` is left rigid, then
`ForgetEnrichment V C` is a `LeftRigidCategory`. -/
scoped instance instLeftRigidForgetEnrichment [LeftRigidVMonoidal V C] :
    LeftRigidCategory (ForgetEnrichment V C) where
  leftDual X :=
    { leftDual := of V (leftDual V (ForgetEnrichment.to V X))
      exact := exactPairingForgetEnrichment V
        (leftDual V (ForgetEnrichment.to V X)) (ForgetEnrichment.to V X) }

/-- Lemma 3.1 (right duals, `enriched.tex:1643-1649`): if `C` is right rigid, then
`ForgetEnrichment V C` is a `RightRigidCategory`. -/
scoped instance instRightRigidForgetEnrichment [RightRigidVMonoidal V C] :
    RightRigidCategory (ForgetEnrichment V C) where
  rightDual X :=
    { rightDual := of V (rightDual V (ForgetEnrichment.to V X))
      exact := exactPairingForgetEnrichment V
        (ForgetEnrichment.to V X) (rightDual V (ForgetEnrichment.to V X)) }

/-- Lemma 3.1 (`enriched.tex:1643-1649`): if `C` is a rigid $\mathcal{V}$-monoidal
category, then `ForgetEnrichment V C` is a `RigidCategory`. -/
scoped instance instRigidForgetEnrichment [RigidVMonoidal V C] :
    RigidCategory (ForgetEnrichment V C) where

theorem forgetEnrichment_leftDual [LeftRigidVMonoidal V C] (c : C) :
    (ᘁ(of V c) : ForgetEnrichment V C) = of V (leftDual V c) := rfl

theorem forgetEnrichment_rightDual [RightRigidVMonoidal V C] (c : C) :
    ((of V c)ᘁ : ForgetEnrichment V C) = of V (rightDual V c) := rfl

@[simp]
theorem forgetEnrichment_leftCoev [LeftRigidVMonoidal V C] (c : C) :
    η_ (ᘁ(of V c) : ForgetEnrichment V C) (of V c) =
      homOf V (vCoev V (leftDual V c) c) := by
  change eqToHom rfl ≫ homOf V (vCoev V (leftDual V c) c) ≫ eqToHom rfl = _
  simp

@[simp]
theorem forgetEnrichment_leftEv [LeftRigidVMonoidal V C] (c : C) :
    ε_ (ᘁ(of V c) : ForgetEnrichment V C) (of V c) =
      homOf V (vEv V (leftDual V c) c) := by
  change eqToHom rfl ≫ homOf V (vEv V (leftDual V c) c) ≫ eqToHom rfl = _
  simp

@[simp]
theorem forgetEnrichment_rightCoev [RightRigidVMonoidal V C] (c : C) :
    η_ (of V c) ((of V c)ᘁ : ForgetEnrichment V C) =
      homOf V (vCoev V c (rightDual V c)) := by
  change eqToHom rfl ≫ homOf V (vCoev V c (rightDual V c)) ≫ eqToHom rfl = _
  simp

@[simp]
theorem forgetEnrichment_rightEv [RightRigidVMonoidal V C] (c : C) :
    ε_ (of V c) ((of V c)ᘁ : ForgetEnrichment V C) =
      homOf V (vEv V c (rightDual V c)) := by
  change eqToHom rfl ≫ homOf V (vEv V c (rightDual V c)) ≫ eqToHom rfl = _
  simp

/-- Strict duals on `C` induce `StrictDuals` on `ForgetEnrichment V C`. -/
instance instStrictDualsForgetEnrichment [RigidVMonoidal V C] [StrictVDuals V C] :
    StrictDuals (ForgetEnrichment V C) where
  leftDual_one := congrArg (of V) (StrictVDuals.leftDual_vUnit (V := V) (C := C))
  leftDual_tensor X Y := congrArg (of V)
    (StrictVDuals.leftDual_vTensor (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y))
  rightDual_one := congrArg (of V) (StrictVDuals.rightDual_vUnit (V := V) (C := C))
  rightDual_tensor X Y := congrArg (of V)
    (StrictVDuals.rightDual_vTensor (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y))

end RigidityOfUnderlying

section UnderlyingMonoidalFunctor

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} {D : Type u₂} [VMonoidalCategory V C] [VMonoidalCategory V D]

private lemma gradedTensor_eq_unitTensor {E : Type*} [VMonoidalCategory V E] {a b c d : E}
    (f : 𝟙_ V ⟶ (a ⟶[V] c)) (g : 𝟙_ V ⟶ (b ⟶[V] d)) :
    (λ_ (𝟙_ V)).inv ≫ gradedTensor V f g = unitTensor V f g := rfl

private lemma whisker_eqToHom_left_fe {x x' : ForgetEnrichment V D} (h : x = x')
    (y : ForgetEnrichment V D) :
    eqToHom h ▷ y = eqToHom (congrArg (· ⊗ y) h) := by
  subst h; simp

private lemma whisker_eqToHom_right_fe (x : ForgetEnrichment V D) {y y' : ForgetEnrichment V D}
    (h : y = y') :
    x ◁ eqToHom h = eqToHom (congrArg (x ⊗ ·) h) := by
  subst h; simp

private lemma tensorator_congr {a a' b b' : C} (G : VMonoidalFunctor V C D)
    (ha : a = a') (hb : b = b') :
    homOf V (G.tensorator a b).hom =
      eqToHom (congrArg (of V ∘ G.obj) (congrArg₂ (vTensor V) ha hb)) ≫
        homOf V (G.tensorator a' b').hom ≫
        eqToHom (congrArg (of V) (congrArg₂ (vTensor V)
          (congrArg G.obj ha.symm) (congrArg G.obj hb.symm))) := by
  subst ha; subst hb; simp

private lemma tensorator_unit_homOf (G : VMonoidalFunctor V C D) :
    homOf V (G.tensorator (vUnit V C) (vUnit V C)).hom =
      eqToHom (congrArg (of V) ((congrArg G.obj (vUnit_tensor V (vUnit V C))).trans
        G.obj_tensorUnit)) ≫
      eqToHom (congrArg (of V) ((congrArg₂ (vTensor V) G.obj_tensorUnit G.obj_tensorUnit).trans
        (vUnit_tensor V (vUnit V D))).symm) := by
  have h := congrArg (homOf V) G.tensorator_unit
  rw [homOf_eHomCast, homOf_eId] at h
  simpa [Category.assoc] using congrArg (fun q ↦
    eqToHom (congrArg (of V) ((congrArg G.obj (vUnit_tensor V (vUnit V C))).trans
      G.obj_tensorUnit)) ≫ q ≫
    eqToHom (congrArg (of V) ((congrArg₂ (vTensor V) G.obj_tensorUnit G.obj_tensorUnit).trans
      (vUnit_tensor V (vUnit V D))).symm)) h

private lemma whisker_of_eq_left {u₁ u₂ y z : D} (hu : u₁ = u₂)
    (f : of V y ⟶ of V z) :
    of V u₁ ◁ f =
      eqToHom (congrArg (fun u ↦ of V (vTensor V u y)) hu) ≫ (of V u₂ ◁ f) ≫
        eqToHom (congrArg (fun u ↦ of V (vTensor V u z)) hu.symm) := by
  subst hu; simp

private lemma whisker_of_eq_right {y z u₁ u₂ : D}
    (f : of V y ⟶ of V z) (hu : u₁ = u₂) :
    f ▷ of V u₁ =
      eqToHom (congrArg (fun u ↦ of V (vTensor V y u)) hu) ≫ (f ▷ of V u₂) ≫
        eqToHom (congrArg (fun u ↦ of V (vTensor V z u)) hu.symm) := by
  subst hu; simp

/-- Kelly's left unitality for `VMonoidalFunctor`: `(G.tensorator (vUnit V C) a).hom` is
strictly compatible with `G.obj_tensorUnit` and `vUnit_tensor`. -/
theorem VMonoidalFunctor.homOf_tensorator_vUnit_left (G : VMonoidalFunctor V C D) (a : C) :
    homOf V (G.tensorator (vUnit V C) a).hom =
      eqToHom (congrArg (of V ∘ G.obj) (vUnit_tensor V a)) ≫
        eqToHom (congrArg (of V) ((congrArg (vTensor V · (G.obj a))
          G.obj_tensorUnit).trans (vUnit_tensor V (G.obj a))).symm) := by
  let hL : of V (G.obj (vTensor V (vUnit V C) a)) = of V (G.obj a) :=
    congrArg (of V ∘ G.obj) (vUnit_tensor V a)
  let hR : of V (vTensor V (G.obj (vUnit V C)) (G.obj a)) = of V (G.obj a) :=
    congrArg (of V) ((congrArg (vTensor V · (G.obj a))
      G.obj_tensorUnit).trans (vUnit_tensor V (G.obj a)))
  let e : of V (G.obj a) ≅ of V (G.obj a) :=
    eqToIso hL.symm ≪≫ (G.tensorator (vUnit V C) a).toForgetIso ≪≫ eqToIso hR
  have ha := congrArg (homOf V) (G.assoc (vUnit V C) (vUnit V C) a)
  rw [homOf_eHomCast, homOf_gradedComp, homOf_gradedComp, gradedTensor_eq_unitTensor,
    gradedTensor_eq_unitTensor, homOf_eId_whiskerLeft, homOf_whiskerRight_eId] at ha
  rw [tensorator_congr G (vUnit_tensor V (vUnit V C)) rfl,
    tensorator_congr G rfl (vUnit_tensor V a), tensorator_unit_homOf G] at ha
  have hw1 : (eqToHom (congrArg (of V) ((congrArg G.obj (vUnit_tensor V (vUnit V C))).trans
        G.obj_tensorUnit)) ≫
      eqToHom (congrArg (of V) ((congrArg₂ (vTensor V) G.obj_tensorUnit G.obj_tensorUnit).trans
        (vUnit_tensor V (vUnit V D))).symm)) ▷ of V (G.obj a) =
      eqToHom (by simp [G.obj_tensorUnit]) := by
    rw [comp_whiskerRight, whisker_eqToHom_left_fe, whisker_eqToHom_left_fe, eqToHom_trans]
  have hw2' := whisker_of_eq_left G.obj_tensorUnit (homOf V (G.tensorator (vUnit V C) a).hom)
  have hw2'' : of V (vUnit V D) ◁ homOf V (G.tensorator (vUnit V C) a).hom =
      eqToHom (IsStrictMonoidal.tensorUnit_tensorObj _) ≫
        homOf V (G.tensorator (vUnit V C) a).hom ≫
        eqToHom (IsStrictMonoidal.tensorUnit_tensorObj _).symm := by
    change 𝟙_ (ForgetEnrichment V D) ◁ homOf V (G.tensorator (vUnit V C) a).hom = _
    have hnat := leftUnitor_naturality (homOf V (G.tensorator (vUnit V C) a).hom)
    rw [IsStrictMonoidal.leftUnitor_hom_eq, IsStrictMonoidal.leftUnitor_hom_eq] at hnat
    simpa [Category.assoc] using
      congrArg (· ≫ eqToHom (IsStrictMonoidal.tensorUnit_tensorObj _).symm) hnat
  rw [hw1, hw2', hw2''] at ha
  have he : e.hom ≫ e.hom = e.hom := by
    dsimp only [e, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv]
    simp only [UnitGradedIso.toForgetIso_hom]
    have ha' := congrArg (fun q ↦
      eqToHom (by simp : of V (G.obj a) = _) ≫ q ≫
        eqToHom (by simp [G.obj_tensorUnit] : _ = of V (G.obj a))) ha.symm
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using ha'
  have he1 : e.hom = 𝟙 _ := by
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp] using
      congrArg (· ≫ e.inv) he
  dsimp only [e, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv] at he1
  simp only [UnitGradedIso.toForgetIso_hom] at he1
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id] using
      congrArg (fun q ↦ eqToHom hL ≫ q ≫ eqToHom hR.symm) he1

/-- Kelly's right unitality for `VMonoidalFunctor`: `(G.tensorator a (vUnit V C)).hom` is
strictly compatible with `G.obj_tensorUnit` and `tensor_vUnit`. -/
theorem VMonoidalFunctor.homOf_tensorator_vUnit_right (G : VMonoidalFunctor V C D) (a : C) :
    homOf V (G.tensorator a (vUnit V C)).hom =
      eqToHom (congrArg (of V ∘ G.obj) (tensor_vUnit V a)) ≫
        eqToHom (congrArg (of V) ((congrArg (vTensor V (G.obj a))
          G.obj_tensorUnit).trans (tensor_vUnit V (G.obj a))).symm) := by
  let hL : of V (G.obj (vTensor V a (vUnit V C))) = of V (G.obj a) :=
    congrArg (of V ∘ G.obj) (tensor_vUnit V a)
  let hR : of V (vTensor V (G.obj a) (G.obj (vUnit V C))) = of V (G.obj a) :=
    congrArg (of V) ((congrArg (vTensor V (G.obj a))
      G.obj_tensorUnit).trans (tensor_vUnit V (G.obj a)))
  let e : of V (G.obj a) ≅ of V (G.obj a) :=
    eqToIso hL.symm ≪≫ (G.tensorator a (vUnit V C)).toForgetIso ≪≫ eqToIso hR
  have ha := congrArg (homOf V) (G.assoc a (vUnit V C) (vUnit V C))
  rw [homOf_eHomCast, homOf_gradedComp, homOf_gradedComp, gradedTensor_eq_unitTensor,
    gradedTensor_eq_unitTensor, homOf_eId_whiskerLeft, homOf_whiskerRight_eId] at ha
  rw [tensorator_congr G (tensor_vUnit V a) rfl,
    tensorator_congr G rfl (vUnit_tensor V (vUnit V C)), tensorator_unit_homOf G] at ha
  have hw1 : of V (G.obj a) ◁ (eqToHom (congrArg (of V) ((congrArg G.obj
        (vUnit_tensor V (vUnit V C))).trans G.obj_tensorUnit)) ≫
      eqToHom (congrArg (of V) ((congrArg₂ (vTensor V) G.obj_tensorUnit G.obj_tensorUnit).trans
        (vUnit_tensor V (vUnit V D))).symm)) =
      eqToHom (by simp [G.obj_tensorUnit]) := by
    rw [MonoidalCategory.whiskerLeft_comp, whisker_eqToHom_right_fe, whisker_eqToHom_right_fe,
      eqToHom_trans]
  have hw2' := whisker_of_eq_right (homOf V (G.tensorator a (vUnit V C)).hom) G.obj_tensorUnit
  have hw2'' : homOf V (G.tensorator a (vUnit V C)).hom ▷ of V (vUnit V D) =
      eqToHom (IsStrictMonoidal.tensorObj_tensorUnit _) ≫
        homOf V (G.tensorator a (vUnit V C)).hom ≫
        eqToHom (IsStrictMonoidal.tensorObj_tensorUnit _).symm := by
    change homOf V (G.tensorator a (vUnit V C)).hom ▷ 𝟙_ (ForgetEnrichment V D) = _
    have hnat := rightUnitor_naturality (homOf V (G.tensorator a (vUnit V C)).hom)
    rw [IsStrictMonoidal.rightUnitor_hom_eq, IsStrictMonoidal.rightUnitor_hom_eq] at hnat
    simpa [Category.assoc] using
      congrArg (· ≫ eqToHom (IsStrictMonoidal.tensorObj_tensorUnit _).symm) hnat
  rw [hw1, hw2', hw2''] at ha
  have he : e.hom ≫ e.hom = e.hom := by
    dsimp only [e, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv]
    simp only [UnitGradedIso.toForgetIso_hom]
    have ha' := congrArg (fun q ↦
      eqToHom (by simp : of V (G.obj a) = _) ≫ q ≫
        eqToHom (by simp [G.obj_tensorUnit] : _ = of V (G.obj a))) ha
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using ha'
  have he1 : e.hom = 𝟙 _ := by
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp] using
      congrArg (· ≫ e.inv) he
  dsimp only [e, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv] at he1
  simp only [UnitGradedIso.toForgetIso_hom] at he1
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id] using
      congrArg (fun q ↦ eqToHom hL ≫ q ≫ eqToHom hR.symm) he1

/-- Core strong monoidal structure on `G.toEnrichedFunctor.forget` (Definition 3.2,
`enriched.tex:1653-1687`). -/
@[implicit_reducible]
def underlyingCoreMonoidal (G : VMonoidalFunctor V C D) :
    G.toEnrichedFunctor.forget.CoreMonoidal where
  εIso := eqToIso (congrArg (of V) G.obj_tensorUnit.symm)
  μIso X Y :=
    ((G.tensorator (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y)).toForgetIso).symm
  μIso_hom_natural_left {X Y} f X' := by
    dsimp only [Iso.symm_hom]
    rw [← cancel_mono ((G.tensorator (ForgetEnrichment.to V Y)
      (ForgetEnrichment.to V X')).toForgetIso.hom), Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    rw [← cancel_epi ((G.tensorator (ForgetEnrichment.to V X)
      (ForgetEnrichment.to V X')).toForgetIso.hom), Iso.hom_inv_id_assoc]
    have h := G.naturality_homOf (homTo V f) (eId V (ForgetEnrichment.to V X'))
    rw [gradedTensor_eq_unitTensor, G.map_id, gradedTensor_eq_unitTensor] at h
    exact h.symm
  μIso_hom_natural_right {Y Y'} X f := by
    dsimp only [Iso.symm_hom]
    rw [← cancel_mono ((G.tensorator (ForgetEnrichment.to V X)
      (ForgetEnrichment.to V Y')).toForgetIso.hom), Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    rw [← cancel_epi ((G.tensorator (ForgetEnrichment.to V X)
      (ForgetEnrichment.to V Y)).toForgetIso.hom), Iso.hom_inv_id_assoc]
    have h := G.naturality_homOf (eId V (ForgetEnrichment.to V X)) (homTo V f)
    rw [gradedTensor_eq_unitTensor, G.map_id, gradedTensor_eq_unitTensor] at h
    exact h.symm
  associativity X Y Z := by
    let a := ForgetEnrichment.to V X
    let b := ForgetEnrichment.to V Y
    let c := ForgetEnrichment.to V Z
    dsimp only [Iso.symm_hom, forgetEnrichment_to_tensorObj, EnrichedFunctor.forget_obj]
    rw [← cancel_mono ((G.tensorator a (vTensor V b c)).toForgetIso.hom)]
    simp only [Category.assoc]
    slice_rhs 3 4 => rw [(G.tensorator a (vTensor V b c)).toForgetIso.inv_hom_id]
    change _ = _ ≫ (_ ≫ 𝟙 (of V (G.obj a) ⊗ of V (G.obj (vTensor V b c))))
    rw [Category.comp_id]
    rw [← cancel_mono (of V (G.obj a) ◁ (G.tensorator b c).toForgetIso.hom)]
    simp only [Category.assoc]
    have hR : (of V (G.obj a) ◁ (G.tensorator b c).toForgetIso.inv) ≫
        (of V (G.obj a) ◁ (G.tensorator b c).toForgetIso.hom) = 𝟙 _ := by
      rw [← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
    slice_rhs 2 3 => rw [hR]
    change _ = _ ≫ 𝟙 (of V (G.obj a) ⊗ (of V (G.obj b) ⊗ of V (G.obj c)))
    rw [Category.comp_id]
    rw [← cancel_epi ((G.tensorator a b).toForgetIso.hom ▷ of V (G.obj c))]
    have hL2 : ((G.tensorator a b).toForgetIso.hom ▷ of V (G.obj c)) ≫
        ((G.tensorator a b).toForgetIso.inv ▷ of V (G.obj c)) = 𝟙 _ := by
      rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]
    slice_lhs 1 2 => rw [hL2]
    simp only [Category.assoc]
    change 𝟙 (of V (G.obj (vTensor V a b)) ⊗ of V (G.obj c)) ≫ _ = _
    rw [Category.id_comp]
    rw [← cancel_epi ((G.tensorator (vTensor V a b) c).toForgetIso.hom)]
    slice_lhs 1 2 => rw [(G.tensorator (vTensor V a b) c).toForgetIso.hom_inv_id]
    simp only [Category.assoc]
    change 𝟙 (of V (G.obj (vTensor V (vTensor V a b) c))) ≫ _ = _
    rw [Category.id_comp]
    have ha := congrArg (homOf V) (G.assoc a b c)
    rw [homOf_eHomCast, homOf_gradedComp, homOf_gradedComp, gradedTensor_eq_unitTensor,
      gradedTensor_eq_unitTensor, homOf_eId_whiskerLeft, homOf_whiskerRight_eId] at ha
    rw [IsStrictMonoidal.associator_hom_eq X Y Z, eqToHom_map,
      IsStrictMonoidal.associator_hom_eq (of V (G.obj a)) (of V (G.obj b)) (of V (G.obj c))]
    dsimp only [EnrichedFunctor.forget_obj, a, b, c] at ha ⊢
    simp only [UnitGradedIso.toForgetIso_hom] at ha ⊢
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using
        congrArg (fun q ↦ eqToHom (congrArg (of V ∘ G.obj) (vTensor_assoc V a b c)) ≫ q) ha.symm
  left_unitality X := by
    let a := ForgetEnrichment.to V X
    dsimp only [Iso.symm_hom, eqToIso.hom, EnrichedFunctor.forget_obj,
      forgetEnrichment_to_tensorUnit]
    have hhom := G.homOf_tensorator_vUnit_left a
    have hinv' : (G.tensorator (vUnit V C) a).toForgetIso.inv =
        eqToHom (congrArg (of V) ((congrArg (vTensor V · (G.obj a))
          G.obj_tensorUnit).trans (vUnit_tensor V (G.obj a)))) ≫
        eqToHom (congrArg (of V ∘ G.obj) (vUnit_tensor V a)).symm := by
      rw [← cancel_epi (G.tensorator (vUnit V C) a).toForgetIso.hom,
        (G.tensorator (vUnit V C) a).toForgetIso.hom_inv_id]
      change _ = homOf V (G.tensorator (vUnit V C) a).hom ≫ _
      rw [hhom]; simp
    rw [hinv', whisker_eqToHom_left_fe, IsStrictMonoidal.leftUnitor_hom_eq (of V (G.obj a)),
      IsStrictMonoidal.leftUnitor_hom_eq X, eqToHom_map]
    simp [a]
  right_unitality X := by
    let a := ForgetEnrichment.to V X
    dsimp only [Iso.symm_hom, eqToIso.hom, EnrichedFunctor.forget_obj,
      forgetEnrichment_to_tensorUnit]
    have hhom := G.homOf_tensorator_vUnit_right a
    have hinv' : (G.tensorator a (vUnit V C)).toForgetIso.inv =
        eqToHom (congrArg (of V) ((congrArg (vTensor V (G.obj a))
          G.obj_tensorUnit).trans (tensor_vUnit V (G.obj a)))) ≫
        eqToHom (congrArg (of V ∘ G.obj) (tensor_vUnit V a)).symm := by
      rw [← cancel_epi (G.tensorator a (vUnit V C)).toForgetIso.hom,
        (G.tensorator a (vUnit V C)).toForgetIso.hom_inv_id]
      change _ = homOf V (G.tensorator a (vUnit V C)).hom ≫ _
      rw [hhom]; simp
    rw [hinv', whisker_eqToHom_right_fe, IsStrictMonoidal.rightUnitor_hom_eq (of V (G.obj a)),
      IsStrictMonoidal.rightUnitor_hom_eq X, eqToHom_map]
    simp [a]

/-- Definition 3.2 (`enriched.tex:1653-1687`): the underlying ordinary functor
`G.toEnrichedFunctor.forget : ForgetEnrichment V C ⥤ ForgetEnrichment V D` of a
`VMonoidalFunctor` is strong monoidal. -/
scoped instance instMonoidalUnderlyingFunctor (G : VMonoidalFunctor V C D) :
    G.toEnrichedFunctor.forget.Monoidal :=
  (underlyingCoreMonoidal G).toMonoidal

/-- Underlying ordinary functor $\mathcal{G}^{\mathcal{V}}$ of a $\mathcal{V}$-monoidal functor. -/
abbrev underlyingFunctor (G : VMonoidalFunctor V C D) :
    ForgetEnrichment V C ⥤ ForgetEnrichment V D :=
  G.toEnrichedFunctor.forget

@[simp]
theorem underlyingFunctor_δ (G : VMonoidalFunctor V C D) (X Y : ForgetEnrichment V C) :
    Functor.OplaxMonoidal.δ G.toEnrichedFunctor.forget X Y =
      homOf V (G.tensorator (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y)).hom := rfl

@[simp]
theorem underlyingFunctor_μ (G : VMonoidalFunctor V C D) (X Y : ForgetEnrichment V C) :
    Functor.LaxMonoidal.μ G.toEnrichedFunctor.forget X Y =
      homOf V (G.tensorator (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y)).inv := rfl

@[simp]
theorem underlyingFunctor_ε (G : VMonoidalFunctor V C D) :
    Functor.LaxMonoidal.ε G.toEnrichedFunctor.forget =
      eqToHom (congrArg (of V) G.obj_tensorUnit.symm) := rfl

@[simp]
theorem underlyingFunctor_η (G : VMonoidalFunctor V C D) :
    Functor.OplaxMonoidal.η G.toEnrichedFunctor.forget =
      eqToHom (congrArg (of V) G.obj_tensorUnit) := rfl

private lemma toForgetNatIso_hom_app {F G : VMonoidalFunctor V C D} (σ : VMonoidalNatIso F G)
    (X : ForgetEnrichment V C) :
    (VMonoidalNatIso.toForgetNatIso σ).hom.app X =
      homOf V (σ.hom.app (ForgetEnrichment.to V X)) :=
  NatIso.ofComponents_hom_app _ _ X

/-- Any `VMonoidalNatIso` induces a monoidal natural transformation (`NatTrans.IsMonoidal`) on
underlying ordinary functors. -/
scoped instance instIsMonoidalToForgetNatIso {F G : VMonoidalFunctor V C D}
    (σ : VMonoidalNatIso F G) : NatTrans.IsMonoidal (VMonoidalNatIso.toForgetNatIso σ).hom where
  unit := by
    have hu : eqToHom (congrArg (of V) F.obj_tensorUnit.symm) ≫
        homOf V (σ.hom.app (vUnit V C)) ≫ eqToHom (congrArg (of V) G.obj_tensorUnit) =
        homOf V (eId V (vUnit V D)) :=
      (homOf_eHomCast (V := V) F.obj_tensorUnit G.obj_tensorUnit
        (σ.hom.app (vUnit V C))).symm.trans (congrArg (homOf V) σ.unit_app)
    rw [ForgetEnrichment.homOf_eId] at hu
    rw [toForgetNatIso_hom_app, underlyingFunctor_ε, underlyingFunctor_ε]
    dsimp only [forgetEnrichment_tensorUnit, to_of]
    simpa [Category.assoc] using congrArg (fun q ↦
      q ≫ eqToHom (congrArg (of V) G.obj_tensorUnit.symm)) hu
  tensor X Y := by
    let a := ForgetEnrichment.to V X
    let b := ForgetEnrichment.to V Y
    rw [toForgetNatIso_hom_app, toForgetNatIso_hom_app, toForgetNatIso_hom_app,
      underlyingFunctor_μ, underlyingFunctor_μ]
    dsimp only [forgetEnrichment_to_tensorObj]
    change (F.tensorator a b).toForgetIso.inv ≫
        homOf V (σ.componentIso (vTensor V a b)).hom =
      (homOf V (σ.componentIso a).hom ⊗ₘ homOf V (σ.componentIso b).hom) ≫
        (G.tensorator a b).toForgetIso.inv
    rw [← cancel_mono (G.tensorator a b).toForgetIso.hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    rw [← cancel_epi (F.tensorator a b).toForgetIso.hom, Iso.hom_inv_id_assoc]
    have ht := σ.homOf_tensorator_compat a b
    rw [gradedTensor_eq_unitTensor, homOf_unitTensor] at ht
    exact ht.symm

private lemma isMonoidal_comp' {C₁ : Type*} [Category* C₁] [MonoidalCategory C₁]
    {C₂ : Type*} [Category* C₂] [MonoidalCategory C₂]
    {F₁ F₂ F₃ : C₁ ⥤ C₂} [F₁.LaxMonoidal] [F₂.LaxMonoidal] [F₃.LaxMonoidal]
    {α : F₁ ⟶ F₂} {β : F₂ ⟶ F₃} (_ : NatTrans.IsMonoidal α) (_ : NatTrans.IsMonoidal β) :
    NatTrans.IsMonoidal (α ≫ β) := inferInstance

private lemma isMonoidal_adjointifyη {C₁ : Type*} [Category* C₁] [MonoidalCategory C₁]
    {C₂ : Type*} [Category* C₂] [MonoidalCategory C₂]
    {F : C₁ ⥤ C₂} {G : C₂ ⥤ C₁} [F.LaxMonoidal] [G.LaxMonoidal]
    (η : 𝟭 C₁ ≅ F ⋙ G) (ε : G ⋙ F ≅ 𝟭 C₂)
    [NatTrans.IsMonoidal η.hom] [NatTrans.IsMonoidal ε.hom] :
    NatTrans.IsMonoidal (Equivalence.adjointifyη η ε).hom := by
  dsimp only [Equivalence.adjointifyη, Trans.trans, Iso.trans_hom, Iso.symm_hom]
  have h1 : NatTrans.IsMonoidal (Functor.isoWhiskerLeft F (Functor.leftUnitor G).symm).hom := by
    rw [Functor.isoWhiskerLeft_hom, Iso.symm_hom]; infer_instance
  have h2 : NatTrans.IsMonoidal
      (Functor.isoWhiskerLeft F (Functor.isoWhiskerRight ε.symm G)).hom := by
    rw [Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom]; infer_instance
  have h3 : NatTrans.IsMonoidal (Functor.isoWhiskerLeft F (Functor.associator G F G)).hom := by
    rw [Functor.isoWhiskerLeft_hom]; infer_instance
  have h4 : NatTrans.IsMonoidal (Functor.isoWhiskerRight η.symm (F ⋙ G)).hom := by
    rw [Functor.isoWhiskerRight_hom, Iso.symm_hom]; infer_instance
  infer_instance

private lemma isMonoidal_forgetComp_hom {E₁ : Type*} {E₂ : Type*} {E₃ : Type*}
    [VMonoidalCategory V E₁] [VMonoidalCategory V E₂] [VMonoidalCategory V E₃]
    (F : VMonoidalFunctor V E₁ E₂) (G : VMonoidalFunctor V E₂ E₃) :
    let _ : F.toEnrichedFunctor.forget.Monoidal := instMonoidalUnderlyingFunctor F
    let _ : G.toEnrichedFunctor.forget.Monoidal := instMonoidalUnderlyingFunctor G
    let _ : (F.toEnrichedFunctor.comp V G.toEnrichedFunctor).forget.Monoidal :=
      instMonoidalUnderlyingFunctor (F.comp G)
    NatTrans.IsMonoidal
      (EnrichedFunctor.forgetComp F.toEnrichedFunctor G.toEnrichedFunctor).hom := by
  let _ : F.toEnrichedFunctor.forget.Monoidal := instMonoidalUnderlyingFunctor F
  let _ : G.toEnrichedFunctor.forget.Monoidal := instMonoidalUnderlyingFunctor G
  let _ : (F.toEnrichedFunctor.comp V G.toEnrichedFunctor).forget.Monoidal :=
    instMonoidalUnderlyingFunctor (F.comp G)
  refine ⟨?_, fun X Y ↦ ?_⟩
  · have hrhs : Functor.LaxMonoidal.ε
          (F.toEnrichedFunctor.forget ⋙ G.toEnrichedFunctor.forget) =
        eqToHom (congrArg (of V)
          ((congrArg G.obj F.obj_tensorUnit).trans G.obj_tensorUnit).symm) := by
      rw [Functor.LaxMonoidal.comp_ε, underlyingFunctor_ε G, underlyingFunctor_ε F, eqToHom_map]
      dsimp only [EnrichedFunctor.forget_obj, forgetEnrichment_to_tensorUnit]
      exact eqToHom_trans _ _
    rw [hrhs, show Functor.LaxMonoidal.ε (F.toEnrichedFunctor.comp V G.toEnrichedFunctor).forget =
      eqToHom (congrArg (of V) (F.comp G).obj_tensorUnit.symm) from
      underlyingFunctor_ε (F.comp G)]
    dsimp only [Functor.comp_obj, EnrichedFunctor.forget_obj, EnrichedFunctor.comp_obj,
      EnrichedFunctor.forgetComp_hom_app, forgetEnrichment_tensorUnit]
    exact Category.comp_id _
  · have hμ : homOf V ((F.comp G).tensorator (ForgetEnrichment.to V X)
          (ForgetEnrichment.to V Y)).inv =
        homOf V (G.tensorator (F.obj (ForgetEnrichment.to V X))
          (F.obj (ForgetEnrichment.to V Y))).inv ≫
        homOf V ((F.tensorator (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y)).inv ≫
          G.map _ _) := homOf_gradedComp _ _
    rw [show Functor.LaxMonoidal.μ (F.toEnrichedFunctor.comp V G.toEnrichedFunctor).forget X Y =
        homOf V ((F.comp G).tensorator (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y)).inv
        from underlyingFunctor_μ (F.comp G) X Y,
      hμ, Functor.LaxMonoidal.comp_μ, underlyingFunctor_μ G, underlyingFunctor_μ F]
    dsimp only [Functor.comp_obj, EnrichedFunctor.forget_obj, EnrichedFunctor.comp_obj,
      EnrichedFunctor.forget_map, EnrichedFunctor.forgetComp_hom_app, to_of, homTo_homOf,
      forgetEnrichment_to_tensorObj]
    change (homOf V (G.tensorator (F.obj (ForgetEnrichment.to V X))
          (F.obj (ForgetEnrichment.to V Y))).inv ≫
        homOf V ((F.tensorator (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y)).inv ≫
          G.map _ _)) ≫
        𝟙 (of V (G.obj (F.obj (vTensor V (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y))))) =
      (𝟙 (of V (G.obj (F.obj (ForgetEnrichment.to V X)))) ⊗ₘ
          𝟙 (of V (G.obj (F.obj (ForgetEnrichment.to V Y))))) ≫
        homOf V (G.tensorator (F.obj (ForgetEnrichment.to V X))
          (F.obj (ForgetEnrichment.to V Y))).inv ≫
        homOf V ((F.tensorator (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y)).inv ≫
          G.map _ _)
    rw [Category.comp_id, id_tensorHom_id, Category.id_comp]

private lemma isMonoidal_forgetId_hom (E : Type*) [VMonoidalCategory V E] :
    let _ : (EnrichedFunctor.id V E).forget.Monoidal :=
      instMonoidalUnderlyingFunctor (VMonoidalFunctor.id V E)
    NatTrans.IsMonoidal (EnrichedFunctor.forgetId V E).hom := by
  let _ : (EnrichedFunctor.id V E).forget.Monoidal :=
    instMonoidalUnderlyingFunctor (VMonoidalFunctor.id V E)
  refine ⟨?_, fun X Y ↦ ?_⟩
  · have hε : Functor.LaxMonoidal.ε (EnrichedFunctor.id V E).forget = 𝟙 (of V (vUnit V E)) := rfl
    rw [hε]
    dsimp only [Functor.id_obj, EnrichedFunctor.forget_obj, EnrichedFunctor.id_obj,
      EnrichedFunctor.forgetId_hom_app, forgetEnrichment_tensorUnit]
    exact Category.comp_id _
  · rw [show Functor.LaxMonoidal.μ (EnrichedFunctor.id V E).forget X Y =
        homOf V ((VMonoidalFunctor.id V E).tensorator
          (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y)).inv from
        underlyingFunctor_μ (VMonoidalFunctor.id V E) X Y]
    change homOf V (eId V (ForgetEnrichment.to V (X ⊗ Y))) ≫ 𝟙 (X ⊗ Y) =
      (𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 (X ⊗ Y)
    rw [ForgetEnrichment.homOf_eId]
    dsimp only [of_to]
    rw [id_tensorHom_id]

/-- Any `VMonoidalEquivalence` induces a monoidal equivalence (`Equivalence.IsMonoidal`) of
underlying ordinary categories `ForgetEnrichment V C ≌ ForgetEnrichment V D`. -/
scoped instance instIsMonoidalToForgetEquivalence (e : VMonoidalEquivalence V C D) :
    let _ : e.toForgetEquivalence.functor.Monoidal := instMonoidalUnderlyingFunctor e.functor
    let _ : e.toForgetEquivalence.inverse.Monoidal := instMonoidalUnderlyingFunctor e.inverse
    e.toForgetEquivalence.IsMonoidal := by
  let _ : e.toForgetEquivalence.functor.Monoidal := instMonoidalUnderlyingFunctor e.functor
  let _ : e.toForgetEquivalence.inverse.Monoidal := instMonoidalUnderlyingFunctor e.inverse
  let _ : e.functor.toEnrichedFunctor.forget.Monoidal := instMonoidalUnderlyingFunctor e.functor
  let _ : e.inverse.toEnrichedFunctor.forget.Monoidal := instMonoidalUnderlyingFunctor e.inverse
  let _ : (EnrichedFunctor.id V C).forget.Monoidal :=
    instMonoidalUnderlyingFunctor (VMonoidalFunctor.id V C)
  let _ : (EnrichedFunctor.id V D).forget.Monoidal :=
    instMonoidalUnderlyingFunctor (VMonoidalFunctor.id V D)
  let _ : (e.functor.toEnrichedFunctor.comp V e.inverse.toEnrichedFunctor).forget.Monoidal :=
    instMonoidalUnderlyingFunctor (e.functor.comp e.inverse)
  let _ : (e.inverse.toEnrichedFunctor.comp V e.functor.toEnrichedFunctor).forget.Monoidal :=
    instMonoidalUnderlyingFunctor (e.inverse.comp e.functor)
  have hcomp₁ : NatTrans.IsMonoidal
      (EnrichedFunctor.forgetComp e.functor.toEnrichedFunctor
        e.inverse.toEnrichedFunctor).hom := isMonoidal_forgetComp_hom e.functor e.inverse
  have hcomp₂ : NatTrans.IsMonoidal
      (EnrichedFunctor.forgetComp e.inverse.toEnrichedFunctor
        e.functor.toEnrichedFunctor).hom := isMonoidal_forgetComp_hom e.inverse e.functor
  have hid₁ : NatTrans.IsMonoidal (EnrichedFunctor.forgetId V C).hom :=
    isMonoidal_forgetId_hom (V := V) C
  have hid₂ : NatTrans.IsMonoidal (EnrichedFunctor.forgetId V D).hom :=
    isMonoidal_forgetId_hom (V := V) D
  have hid₁_inv : NatTrans.IsMonoidal (EnrichedFunctor.forgetId V C).inv := inferInstance
  have hcomp₂_inv : NatTrans.IsMonoidal
      (EnrichedFunctor.forgetComp e.inverse.toEnrichedFunctor
        e.functor.toEnrichedFunctor).inv := inferInstance
  have hu_iso : NatTrans.IsMonoidal
      ((VMonoidalNatIso.toForgetNatIso e.unitIso).hom :
        (EnrichedFunctor.id V C).forget ⟶
          (e.functor.toEnrichedFunctor.comp V e.inverse.toEnrichedFunctor).forget) :=
    instIsMonoidalToForgetNatIso e.unitIso
  have hc_iso : NatTrans.IsMonoidal
      ((VMonoidalNatIso.toForgetNatIso e.counitIso).hom :
        (e.inverse.toEnrichedFunctor.comp V e.functor.toEnrichedFunctor).forget ⟶
          (EnrichedFunctor.id V D).forget) :=
    instIsMonoidalToForgetNatIso e.counitIso
  let η₀ := (EnrichedFunctor.forgetId V C).symm ≪≫
    (VMonoidalNatIso.toForgetNatIso e.unitIso : (EnrichedFunctor.id V C).forget ≅
      (e.functor.toEnrichedFunctor.comp V e.inverse.toEnrichedFunctor).forget) ≪≫
    EnrichedFunctor.forgetComp e.functor.toEnrichedFunctor e.inverse.toEnrichedFunctor
  let ε₀ := (EnrichedFunctor.forgetComp e.inverse.toEnrichedFunctor
      e.functor.toEnrichedFunctor).symm ≪≫
    (VMonoidalNatIso.toForgetNatIso e.counitIso :
      (e.inverse.toEnrichedFunctor.comp V e.functor.toEnrichedFunctor).forget ≅
        (EnrichedFunctor.id V D).forget) ≪≫ EnrichedFunctor.forgetId V D
  have hη₀ : NatTrans.IsMonoidal η₀.hom :=
    isMonoidal_comp' hid₁_inv (isMonoidal_comp' hu_iso hcomp₁)
  have hε₀ : NatTrans.IsMonoidal ε₀.hom :=
    isMonoidal_comp' hcomp₂_inv (isMonoidal_comp' hc_iso hid₂)
  have hunit : NatTrans.IsMonoidal e.toForgetEquivalence.unit :=
    isMonoidal_adjointifyη η₀ ε₀
  exact Equivalence.isMonoidal_of_isMonoidal_unit e.toForgetEquivalence

end UnderlyingMonoidalFunctor

section TraceAndHomFunctors

variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]

/-- Definition (`enriched.tex:1692-1703`): the right-hom functor
$\mathcal{R}_a : \mathcal{C}^{\mathcal{V}} \to \mathcal{V}$ sending
$b \mapsto (a \longrightarrow[V] b)$ and $f \in \mathcal{C}^{\mathcal{V}}(b \to c)$ to
post-composition `postCompHom V a (homTo V f)`. -/
def homFromFunctor {C : Type u₁} [VMonoidalCategory V C] (a : C) :
    ForgetEnrichment V C ⥤ V where
  obj X := a ⟶[V] ForgetEnrichment.to V X
  map f := postCompHom V a (homTo V f)
  map_id X := by simp
  map_comp f g := by rw [homTo_comp_eq_unitComp, postCompHom_comp]

/-- The categorified trace functor $\mathrm{Tr}_{\mathcal{V}} = \mathcal{R}_{1_{\mathcal{C}}} :
\mathcal{C}^{\mathcal{V}} \to \mathcal{V}$ (`enriched.tex:1705-1710`). -/
def traceFunctor (C : Type u₁) [VMonoidalCategory V C] : ForgetEnrichment V C ⥤ V :=
  homFromFunctor V (vUnit V C)

variable {C : Type u₁} [VMonoidalCategory V C]

@[simp]
theorem homFromFunctor_obj (a : C) (X : ForgetEnrichment V C) :
    (homFromFunctor V a).obj X = (a ⟶[V] ForgetEnrichment.to V X) := rfl

@[simp]
theorem homFromFunctor_map (a : C) {X Y : ForgetEnrichment V C} (f : X ⟶ Y) :
    (homFromFunctor V a).map f = postCompHom V a (homTo V f) := rfl

theorem traceFunctor_eq_homFromFunctor :
    traceFunctor V C = homFromFunctor V (vUnit V C) := rfl

@[simp]
theorem traceFunctor_obj (X : ForgetEnrichment V C) :
    (traceFunctor V C).obj X = (vUnit V C ⟶[V] ForgetEnrichment.to V X) := rfl

@[simp]
theorem traceFunctor_map {X Y : ForgetEnrichment V C} (f : X ⟶ Y) :
    (traceFunctor V C).map f = postCompHom V (vUnit V C) (homTo V f) := rfl

private lemma postCompHom_eq (x : C) {a b : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    postCompHom V x f = (ρ_ (x ⟶[V] a)).inv ≫ ((x ⟶[V] a) ◁ f) ≫ eComp V x a b := rfl

private lemma eHomCast_dom_postCompHom' {x x' a b : C} (hx : x = x') (g : 𝟙_ V ⟶ (a ⟶[V] b)) :
    eHomCast V hx rfl ≫ postCompHom V x' g = postCompHom V x g ≫ eHomCast V hx rfl := by
  subst hx; simp

private lemma postCompHom_eId_eHomCast (u : C) {x y : C} (h : x = y) :
    postCompHom V u (eId V x ≫ eHomCast V rfl h) = eHomCast V rfl h := by
  subst h; simp

private lemma tensorδ_whiskerLeft_unit (X₁ X₂ Y₁ Y₂ : V) (h₁ : 𝟙_ V ⟶ X₂) (h₂ : 𝟙_ V ⟶ Y₂) :
    ((ρ_ X₁).inv ⊗ₘ (ρ_ Y₁).inv) ≫ ((X₁ ◁ h₁) ⊗ₘ (Y₁ ◁ h₂)) ≫ tensorδ X₁ Y₁ X₂ Y₂ =
      (ρ_ (X₁ ⊗ Y₁)).inv ≫ ((X₁ ⊗ Y₁) ◁ ((λ_ (𝟙_ V)).inv ≫ (h₁ ⊗ₘ h₂))) := by
  have ht : ((X₁ ◁ h₁) ⊗ₘ (Y₁ ◁ h₂)) ≫ tensorδ X₁ Y₁ X₂ Y₂ =
      tensorδ X₁ Y₁ (𝟙_ V) (𝟙_ V) ≫ ((X₁ ⊗ Y₁) ◁ (h₁ ⊗ₘ h₂)) := by
    have hm := congrArg (tensorδ X₁ Y₁ (𝟙_ V) (𝟙_ V) ≫ · ≫ tensorδ X₁ Y₁ X₂ Y₂)
      (tensorμ_natural (𝟙 X₁) (𝟙 Y₁) h₁ h₂)
    simp only [Category.assoc, tensorδ_tensorμ_assoc, tensorμ_tensorδ, Category.comp_id,
      id_tensorHom_id] at hm
    simpa only [MonoidalCategory.id_tensorHom] using hm.symm
  rw [ht, ← Category.assoc, MonoidalCategory.whiskerLeft_comp]
  simp only [← Category.assoc]
  congr 1
  dsimp [tensorδ]
  simp only [braiding_inv_tensorUnit_right]
  monoidal

@[reassoc]
private lemma postCompHom_whiskerRight_eTensorHom (u₁ u₂ a b c : C) (g : 𝟙_ V ⟶ (a ⟶[V] b)) :
    (postCompHom V u₁ g ▷ (u₂ ⟶[V] c)) ≫ eTensorHom V u₁ u₂ b c =
      eTensorHom V u₁ u₂ a c ≫
        postCompHom V (vTensor V u₁ u₂) (unitTensor V g (eId V c)) := by
  have hid : (ρ_ (u₂ ⟶[V] c)).inv ≫ ((u₂ ⟶[V] c) ◁ eId V c) ≫ eComp V u₂ c c =
      𝟙 (u₂ ⟶[V] c) := e_comp_id V u₂ c
  rw [← tensorHom_id, ← hid, postCompHom_eq, postCompHom_eq, unitTensor_def]
  rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
    e_braided_interchange_symm V u₁ a b u₂ c c]
  slice_lhs 1 3 => rw [tensorδ_whiskerLeft_unit V]
  rw [rightUnitor_inv_naturality_assoc, tensorHom_def (eTensorHom V u₁ u₂ a c)]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc]

@[reassoc]
private lemma whiskerLeft_postCompHom_eTensorHom (u₁ u₂ a b c : C) (g : 𝟙_ V ⟶ (b ⟶[V] c)) :
    ((u₁ ⟶[V] a) ◁ postCompHom V u₂ g) ≫ eTensorHom V u₁ u₂ a c =
      eTensorHom V u₁ u₂ a b ≫
        postCompHom V (vTensor V u₁ u₂) (unitTensor V (eId V a) g) := by
  have hid : (ρ_ (u₁ ⟶[V] a)).inv ≫ ((u₁ ⟶[V] a) ◁ eId V a) ≫ eComp V u₁ a a =
      𝟙 (u₁ ⟶[V] a) := e_comp_id V u₁ a
  rw [← id_tensorHom, ← hid, postCompHom_eq, postCompHom_eq, unitTensor_def]
  rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
    e_braided_interchange_symm V u₁ a a u₂ b c]
  slice_lhs 1 3 => rw [tensorδ_whiskerLeft_unit V]
  rw [rightUnitor_inv_naturality_assoc, tensorHom_def (eTensorHom V u₁ u₂ a b)]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc]

/-- Lax monoidal structure on $\mathrm{Tr}_{\mathcal{V}} :
\mathcal{C}^{\mathcal{V}} \to \mathcal{V}$ with unit `j_{1_C}` and laxitor `eTensorHom`
(Equation (3.1), `enriched.tex:1705-1709`). -/
instance instLaxMonoidalTraceFunctor : (traceFunctor V C).LaxMonoidal where
  ε := eId V (vUnit V C)
  μ X Y := eTensorHom V (vUnit V C) (vUnit V C)
    (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y) ≫
    eHomCast V (vUnit_tensor V (vUnit V C)) rfl
  μ_natural_left {X Y} f X' := by
    dsimp only [traceFunctor_obj, traceFunctor_map, forgetEnrichment_to_tensorObj,
      homTo_whiskerRight]
    rw [postCompHom_whiskerRight_eTensorHom_assoc, Category.assoc, ← eHomCast_dom_postCompHom']
  μ_natural_right X' {X Y} f := by
    dsimp only [traceFunctor_obj, traceFunctor_map, forgetEnrichment_to_tensorObj,
      homTo_whiskerLeft]
    rw [whiskerLeft_postCompHom_eTensorHom_assoc, Category.assoc, ← eHomCast_dom_postCompHom']
  associativity X Y Z := by
    let a := ForgetEnrichment.to V X
    let b := ForgetEnrichment.to V Y
    let c := ForgetEnrichment.to V Z
    let u := vUnit V C
    dsimp only [traceFunctor_obj, traceFunctor_map]
    rw [IsStrictMonoidal.associator_hom_eq X Y Z, homTo_eqToHom V]
    dsimp only [forgetEnrichment_to_tensorObj]
    rw [postCompHom_eId_eHomCast, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
    have hcastL : ∀ {u₁ u₂ : C} (hu : u₁ = u₂),
        (eHomCast V hu rfl ▷ (u ⟶[V] c)) ≫ eTensorHom V u₂ u (vTensor V a b) c =
          eTensorHom V u₁ u (vTensor V a b) c ≫
            eHomCast V (congrArg (vTensor V · u) hu) rfl := by
      intro u₁ u₂ hu; subst hu; simp
    have hcastR : ∀ {u₁ u₂ : C} (hu : u₁ = u₂),
        ((u ⟶[V] a) ◁ eHomCast V hu rfl) ≫ eTensorHom V u u₂ a (vTensor V b c) =
          eTensorHom V u u₁ a (vTensor V b c) ≫
            eHomCast V (congrArg (vTensor V u) hu) rfl := by
      intro u₁ u₂ hu; subst hu; simp
    slice_lhs 2 3 => rw [hcastL (vUnit_tensor V u)]
    slice_rhs 3 4 => rw [hcastR (vUnit_tensor V u)]
    simp only [Category.assoc, eHomCast_trans]
    have hass := congrArg (· ≫ eHomCast V
      ((congrArg (vTensor V u) (vUnit_tensor V u)).trans (vUnit_tensor V u)) rfl)
      (e_tensor_assoc_hom V u u u a b c)
    simpa only [Category.assoc, eHomCast_trans] using hass
  left_unitality X := by
    dsimp only [traceFunctor_obj, traceFunctor_map]
    rw [IsStrictMonoidal.leftUnitor_hom_eq X, homTo_eqToHom V]
    dsimp only [forgetEnrichment_to_tensorUnit, forgetEnrichment_to_tensorObj]
    rw [postCompHom_eId_eHomCast, ← cancel_epi (λ_ _).inv, Iso.inv_hom_id]
    simp only [Category.assoc, e_left_unitality_assoc, eHomCast_trans, eHomCast_rfl]
  right_unitality X := by
    dsimp only [traceFunctor_obj, traceFunctor_map]
    rw [IsStrictMonoidal.rightUnitor_hom_eq X, homTo_eqToHom V]
    dsimp only [forgetEnrichment_to_tensorUnit, forgetEnrichment_to_tensorObj]
    rw [postCompHom_eId_eHomCast, ← cancel_epi (ρ_ _).inv, Iso.inv_hom_id]
    simp only [Category.assoc, e_right_unitality_assoc, eHomCast_trans, eHomCast_rfl]

@[simp]
theorem traceFunctor_ε : Functor.LaxMonoidal.ε (traceFunctor V C) = eId V (vUnit V C) := rfl

@[simp]
theorem traceFunctor_μ (X Y : ForgetEnrichment V C) :
    Functor.LaxMonoidal.μ (traceFunctor V C) X Y =
      eTensorHom V (vUnit V C) (vUnit V C)
        (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y) ≫
      eHomCast V (vUnit_tensor V (vUnit V C)) rfl := rfl

/-- Remark 3.4 (`enriched.tex:1711-1720`): in a left-rigid $\mathcal{V}$-monoidal
category, Frobenius reciprocity induces a canonical isomorphism
$\mathrm{Tr}_{\mathcal{V}}(ab) \cong \mathrm{Tr}_{\mathcal{V}}(b^{**}a)$. -/
def rigidTraciator [LeftRigidVMonoidal V C] (a b : C) :
    (traceFunctor V C).obj (of V (vTensor V a b)) ≅
      (traceFunctor V C).obj (of V (vTensor V (leftDual V (leftDual V b)) a)) :=
  (vTensorRightHomIso V (vUnit V C) a (leftDual V b) b).symm ≪≫
    eqToIso (congrArg (· ⟶[V] a)
      ((vUnit_tensor V (leftDual V b)).trans (tensor_vUnit V (leftDual V b)).symm)) ≪≫
    vTensorLeftHomIso V (leftDual V (leftDual V b)) (leftDual V b) (vUnit V C) a

/-- Remark 3.4 (`enriched.tex:1713-1716`): given a $1_{\mathcal{V}}$-graded isomorphism
$b^{**} \cong b$ (e.g. from a $1_{\mathcal{V}}$-graded pivotal structure), `rigidTraciator`
composes to the traciator isomorphism
$\tau_{a,b} : \mathrm{Tr}_{\mathcal{V}}(ab) \cong \mathrm{Tr}_{\mathcal{V}}(ba)$. -/
def pivotalTraciator [LeftRigidVMonoidal V C] (a b : C)
    (piv : UnitGradedIso V (leftDual V (leftDual V b)) b) :
    (traceFunctor V C).obj (of V (vTensor V a b)) ≅
      (traceFunctor V C).obj (of V (vTensor V b a)) :=
  rigidTraciator V a b ≪≫
    (traceFunctor V C).mapIso (piv.toForgetIso ⊗ᵢ Iso.refl (of V a))

end TraceAndHomFunctors

end Papers.arxiv_1701_00567
