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

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Papers.arxiv_1701_00567.BasicNotions

/-!
# Rigidity in $\mathcal{V}$-Monoidal Categories

Formalizes Section 2.7 of Morrison and Penneys (`arXiv:1701.00567v1`), excluding $\ast$:
`VExactPairing`, `VExactPairing.unit`, `VExactPairing.tensor`, `ExactPairing` bridges,
`LeftRigidVMonoidal`, `RightRigidVMonoidal`, `RigidVMonoidal`, `StrictVDuals`,
`StrictVDualPairings`, `vRightMate`, `vLeftMate`, `leftDualIso`, `rightDualIso`, uniqueness of
duals (Remark 2.11), and Frobenius reciprocity (`vTensorRightHomIso`, `vTensorLeftHomIso`,
`vTensorRightDualHomIso`, `vTensorLeftDualHomIso`, and naturality).
-/

@[expose] public section

open CategoryTheory MonoidalCategory BraidedCategory

namespace Papers.arxiv_1701_00567

universe w v u₁

section UnitGradedOps
variable (V : Type v) [Category.{w} V] [MonoidalCategory V] {C : Type u₁}

section Enriched
variable [EnrichedCategory V C]

private lemma homOf_inj {a b : C} {f g : 𝟙_ V ⟶ (a ⟶[V] b)}
    (h : ForgetEnrichment.homOf V f = ForgetEnrichment.homOf V g) : f = g :=
  congrArg (ForgetEnrichment.homTo V) h

/-- Compose two `1_V`-graded morphisms `f : 1_V ⟶ (a ⟶[V] b)` and `g : 1_V ⟶ (b ⟶[V] c)`. -/
def unitComp {a b c : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (b ⟶[V] c)) :
    𝟙_ V ⟶ (a ⟶[V] c) := (λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ g) ≫ eComp V a b c

theorem unitComp_def {a b c : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (b ⟶[V] c)) :
    unitComp V f g = (λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ g) ≫ eComp V a b c := rfl
@[simp] theorem unitComp_eId_left {a b : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    unitComp V (eId V a) f = f := homOf_inj V (by simp [unitComp, ForgetEnrichment.homOf_comp])
@[simp] theorem unitComp_eId_right {a b : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    unitComp V f (eId V b) = f := homOf_inj V (by simp [unitComp, ForgetEnrichment.homOf_comp])
theorem unitComp_assoc {a b c d : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (b ⟶[V] c))
    (h : 𝟙_ V ⟶ (c ⟶[V] d)) : unitComp V (unitComp V f g) h = unitComp V f (unitComp V g h) :=
  homOf_inj V (by simp [unitComp, ForgetEnrichment.homOf_comp, Category.assoc])

/-- Post-composition morphism in `V` induced by `f : 1_V ⟶ (a ⟶[V] b)`. -/
def postCompHom (x : C) {a b : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) : (x ⟶[V] a) ⟶ (x ⟶[V] b) :=
  (ρ_ (x ⟶[V] a)).inv ≫ ((x ⟶[V] a) ◁ f) ≫ eComp V x a b

/-- Pre-composition morphism in `V` induced by `f : 1_V ⟶ (a ⟶[V] b)`. -/
def preCompHom (y : C) {a b : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) : (b ⟶[V] y) ⟶ (a ⟶[V] y) :=
  (λ_ (b ⟶[V] y)).inv ≫ (f ▷ (b ⟶[V] y)) ≫ eComp V a b y

theorem postCompHom_def (x : C) {a b : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    postCompHom V x f = (ρ_ (x ⟶[V] a)).inv ≫ ((x ⟶[V] a) ◁ f) ≫ eComp V x a b := rfl
theorem preCompHom_def (y : C) {a b : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    preCompHom V y f = (λ_ (b ⟶[V] y)).inv ≫ (f ▷ (b ⟶[V] y)) ≫ eComp V a b y := rfl

@[simp] theorem comp_postCompHom {x a b : C} (g : 𝟙_ V ⟶ (x ⟶[V] a)) (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    g ≫ postCompHom V x f = unitComp V g f := by
  dsimp [postCompHom, unitComp]
  rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc, unitors_inv_equal]
@[simp] theorem comp_preCompHom {a b y : C} (g : 𝟙_ V ⟶ (b ⟶[V] y)) (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    g ≫ preCompHom V y f = unitComp V f g := by
  dsimp [preCompHom, unitComp]; rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]
@[simp] theorem postCompHom_eId (x a : C) :
    postCompHom V x (eId V a) = 𝟙 (x ⟶[V] a) := by simp [postCompHom]
@[simp] theorem preCompHom_eId (a y : C) :
    preCompHom V y (eId V a) = 𝟙 (a ⟶[V] y) := by simp [preCompHom]
@[reassoc] theorem postCompHom_comp (x : C) {a b c : C} (f : 𝟙_ V ⟶ (a ⟶[V] b))
    (g : 𝟙_ V ⟶ (b ⟶[V] c)) :
    postCompHom V x f ≫ postCompHom V x g = postCompHom V x (unitComp V f g) := by
  dsimp [postCompHom, unitComp]; simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  slice_lhs 3 6 => rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc,
    tensorHom_def'_assoc, ← e_assoc']
  simp only [← Category.assoc]; congr 1; rw [tensorHom_def]; monoidal
@[reassoc] theorem preCompHom_comp (y : C) {a b c : C} (f : 𝟙_ V ⟶ (b ⟶[V] c))
    (g : 𝟙_ V ⟶ (a ⟶[V] b)) :
    preCompHom V y f ≫ preCompHom V y g = preCompHom V y (unitComp V g f) := by
  dsimp [preCompHom, unitComp]; simp only [Category.assoc, comp_whiskerRight]
  slice_lhs 3 6 => rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc,
    tensorHom_def_assoc, ← e_assoc]
  simp only [← Category.assoc]; congr 1; rw [tensorHom_def']; monoidal
@[reassoc] theorem preCompHom_postCompHom {a b c d : C} (f : 𝟙_ V ⟶ (a ⟶[V] b))
    (g : 𝟙_ V ⟶ (c ⟶[V] d)) :
    preCompHom V c f ≫ postCompHom V a g = postCompHom V b g ≫ preCompHom V d f := by
  dsimp [preCompHom, postCompHom]; simp only [Category.assoc]
  slice_lhs 3 6 => rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← e_assoc']
  slice_rhs 3 5 => rw [leftUnitor_inv_naturality_assoc, whisker_exchange]
  simp only [← Category.assoc]; congr 2
  rw [Category.assoc, Category.assoc, Category.assoc, rightUnitor_inv_naturality_assoc,
    ← tensorHom_def_assoc, ← tensorHom_id, associator_naturality, id_tensorHom]
  slice_rhs 2 4 => rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def']
  simp only [← Category.assoc]; congr 1; monoidal
end Enriched

section VMonoidalOps
variable [BraidedCategory V] [VMonoidalCategory V C]

@[reassoc] private lemma preCompHom_eHomCast {a a' b b' y y' : C} (ha : a = a') (hb : b = b')
    (hy : y = y') (f : 𝟙_ V ⟶ (a ⟶[V] b)) : eHomCast V hb hy ≫
      preCompHom V y' (f ≫ eHomCast V ha hb) = preCompHom V y f ≫ eHomCast V ha hy := by
  subst ha hb hy; simp
@[reassoc] private lemma postCompHom_eHomCast {x x' a a' b b' : C} (hx : x = x') (ha : a = a')
    (hb : b = b') (f : 𝟙_ V ⟶ (a ⟶[V] b)) : eHomCast V hx ha ≫
      postCompHom V x' (f ≫ eHomCast V ha hb) = postCompHom V x f ≫ eHomCast V hx hb := by
  subst hx ha hb; simp
@[reassoc] private lemma eHomCast_preCompHom {a a' b y y' : C} (ha : a = a') (hy : y = y')
    (f : 𝟙_ V ⟶ (b ⟶[V] a')) : eHomCast V ha hy ≫ preCompHom V y' f =
      preCompHom V y (f ≫ eHomCast V rfl ha.symm) ≫ eHomCast V rfl hy := by subst ha hy; simp
@[reassoc] private lemma eHomCast_postCompHom {x x' a b b' : C} (hx : x = x') (hb : b = b')
    (f : 𝟙_ V ⟶ (b' ⟶[V] a)) : eHomCast V hx hb ≫ postCompHom V x' f =
      postCompHom V x (f ≫ eHomCast V hb.symm rfl) ≫ eHomCast V hx rfl := by subst hx hb; simp
@[reassoc] private lemma postCompHom_eHomCast_cod (x : C) {a b b' : C} (hb : b = b')
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) : postCompHom V x (f ≫ eHomCast V rfl hb) =
      postCompHom V x f ≫ eHomCast V rfl hb := by subst hb; simp
@[reassoc] private lemma preCompHom_eHomCast_dom (y : C) {a a' b : C} (ha : a = a')
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) : preCompHom V y (f ≫ eHomCast V ha rfl) =
      preCompHom V y f ≫ eHomCast V ha rfl := by subst ha; simp
@[reassoc] private lemma eHomCast_dom_postCompHom {x x' a b : C} (hx : x = x')
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) : eHomCast V hx rfl ≫ postCompHom V x' f =
      postCompHom V x f ≫ eHomCast V hx rfl := by subst hx; simp

@[reassoc] private lemma tensorδ_natural {X₁ X₂ Y₁ Y₂ U₁ U₂ V₁ V₂ : V} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (g₁ : U₁ ⟶ V₁) (g₂ : U₂ ⟶ V₂) : ((f₁ ⊗ₘ g₁) ⊗ₘ f₂ ⊗ₘ g₂) ≫
      tensorδ Y₁ Y₂ V₁ V₂ = tensorδ X₁ X₂ U₁ U₂ ≫ ((f₁ ⊗ₘ f₂) ⊗ₘ g₁ ⊗ₘ g₂) := by
  rw [← Category.id_comp (((f₁ ⊗ₘ g₁) ⊗ₘ f₂ ⊗ₘ g₂) ≫ _), ← tensorδ_tensorμ, Category.assoc]
  slice_lhs 2 3 => rw [← tensorμ_natural]
  rw [Category.assoc, tensorμ_tensorδ, Category.comp_id]

private lemma comp_tensor_interchange {a₁ b₁ c₁ a₂ b₂ c₂ : C} {X₁ Y₁ X₂ Y₂ : V}
    (φ₁ : X₁ ⟶ (a₁ ⟶[V] b₁)) (ψ₁ : Y₁ ⟶ (b₁ ⟶[V] c₁))
    (φ₂ : X₂ ⟶ (a₂ ⟶[V] b₂)) (ψ₂ : Y₂ ⟶ (b₂ ⟶[V] c₂)) :
    ((φ₁ ⊗ₘ ψ₁) ⊗ₘ (φ₂ ⊗ₘ ψ₂)) ≫ (eComp V a₁ b₁ c₁ ⊗ₘ eComp V a₂ b₂ c₂) ≫
        eTensorHom V a₁ a₂ c₁ c₂ = tensorδ _ _ _ _ ≫ ((φ₁ ⊗ₘ φ₂) ⊗ₘ (ψ₁ ⊗ₘ ψ₂)) ≫
      (eTensorHom V a₁ a₂ b₁ b₂ ⊗ₘ eTensorHom V b₁ b₂ c₁ c₂) ≫
        eComp V (vTensor V a₁ a₂) (vTensor V b₁ b₂) (vTensor V c₁ c₂) := by
  rw [e_braided_interchange_symm, tensorδ_natural_assoc]

/-- Tensor two `1_V`-graded morphisms `f : 1_V ⟶ (a ⟶[V] c)` and `g : 1_V ⟶ (b ⟶[V] d)`. -/
def unitTensor {a b c d : C} (f : 𝟙_ V ⟶ (a ⟶[V] c)) (g : 𝟙_ V ⟶ (b ⟶[V] d)) :
    𝟙_ V ⟶ (vTensor V a b ⟶[V] vTensor V c d) := (λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ g) ≫ eTensorHom V a b c d

theorem unitTensor_def {a b c d : C} (f : 𝟙_ V ⟶ (a ⟶[V] c)) (g : 𝟙_ V ⟶ (b ⟶[V] d)) :
    unitTensor V f g = (λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ g) ≫ eTensorHom V a b c d := rfl
@[simp] theorem unitTensor_eId (a b : C) :
    unitTensor V (eId V a) (eId V b) = eId V (vTensor V a b) := e_tensor_id V a b
theorem unitTensor_eId_vUnit_left {a b : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    unitTensor V (eId V (vUnit V C)) f ≫
      eHomCast V (vUnit_tensor V a) (vUnit_tensor V b) = f := by
  dsimp [unitTensor]; rw [tensorHom_def', ← Category.assoc, ← leftUnitor_inv_naturality_assoc]
  simp only [Category.assoc, e_left_unitality_assoc, eHomCast_trans, eHomCast_rfl, Category.comp_id]
theorem unitTensor_eId_vUnit_right {a b : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    unitTensor V f (eId V (vUnit V C)) ≫
      eHomCast V (tensor_vUnit V a) (tensor_vUnit V b) = f := by
  dsimp [unitTensor]
  rw [tensorHom_def, ← Category.assoc, unitors_inv_equal, ← rightUnitor_inv_naturality_assoc]
  simp only [Category.assoc, e_right_unitality_assoc, eHomCast_trans, eHomCast_rfl,
    Category.comp_id]

private lemma unitComp_eHomCast_left {a a' b b' c : C} (ha : a = a') (hb : b = b')
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (b' ⟶[V] c)) : unitComp V (f ≫ eHomCast V ha hb) g =
      unitComp V f (g ≫ eHomCast V hb.symm rfl) ≫ eHomCast V ha rfl := by subst ha hb; simp
private lemma unitComp_eHomCast_right {a b c c' : C} (hc : c = c')
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (b ⟶[V] c)) :
    unitComp V f (g ≫ eHomCast V rfl hc) = unitComp V f g ≫ eHomCast V rfl hc := by subst hc; simp
private lemma unitComp_eHomCast_mid {a a' b b' b'' c c' : C} (ha : a = a') (hb : b = b')
    (hb'' : b'' = b') (hc : c = c') (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (b'' ⟶[V] c)) :
    unitComp V (f ≫ eHomCast V ha hb) (g ≫ eHomCast V hb'' hc) = unitComp V
      (f ≫ eHomCast V ha (hb.trans hb''.symm)) (g ≫ eHomCast V rfl hc) := by
  cases ha; cases hb; cases hb''; cases hc; simp
private lemma unitTensor_eHomCast_left {a a' b c c' d : C} (ha : a = a') (hc : c = c')
    (f : 𝟙_ V ⟶ (a ⟶[V] c)) (g : 𝟙_ V ⟶ (b ⟶[V] d)) : unitTensor V (f ≫ eHomCast V ha hc) g =
      unitTensor V f g ≫ eHomCast V (congrArg (vTensor V · b) ha)
        (congrArg (vTensor V · d) hc) := by subst ha hc; simp
private lemma unitTensor_eHomCast_right {a b b' c d d' : C} (hb : b = b') (hd : d = d')
    (f : 𝟙_ V ⟶ (a ⟶[V] c)) (g : 𝟙_ V ⟶ (b ⟶[V] d)) : unitTensor V f (g ≫ eHomCast V hb hd) =
      unitTensor V f g ≫ eHomCast V (congrArg (vTensor V a) hb)
        (congrArg (vTensor V c) hd) := by subst hb hd; simp

theorem unitTensor_assoc {a b c d e f' : C} (f : 𝟙_ V ⟶ (a ⟶[V] d)) (g : 𝟙_ V ⟶ (b ⟶[V] e))
    (h : 𝟙_ V ⟶ (c ⟶[V] f')) : unitTensor V (unitTensor V f g) h ≫
      eHomCast V (vTensor_assoc V a b c) (vTensor_assoc V d e f') =
      unitTensor V f (unitTensor V g h) := by
  dsimp [unitTensor]
  rw [tensorHom_def ((λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ g) ≫ eTensorHom V a b d e) h,
    tensorHom_def' f ((λ_ (𝟙_ V)).inv ≫ (g ⊗ₘ h) ≫ eTensorHom V b c e f')]
  simp only [Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  slice_lhs 4 7 => rw [← whisker_exchange_assoc, e_tensor_assoc_hom]
  slice_rhs 4 5 => rw [whisker_exchange]
  simp only [← Category.assoc]; congr 1; simp only [Category.assoc]
  slice_lhs 3 5 => rw [← tensorHom_def_assoc, associator_naturality]
  slice_rhs 3 4 => rw [← tensorHom_def']
  simp only [← Category.assoc]; congr 1; simp only [Category.assoc]
  rw [tensorHom_def, tensorHom_def', ← tensorHom_id, ← id_tensorHom, tensorHom_def']; monoidal
private lemma unitTensor_assoc' {a b c d e f' : C} (f : 𝟙_ V ⟶ (a ⟶[V] d))
    (g : 𝟙_ V ⟶ (b ⟶[V] e)) (h : 𝟙_ V ⟶ (c ⟶[V] f')) : unitTensor V (unitTensor V f g) h =
      unitTensor V f (unitTensor V g h) ≫
        eHomCast V (vTensor_assoc V a b c).symm (vTensor_assoc V d e f').symm := by
  rw [← unitTensor_assoc, Category.assoc, eHomCast_trans, eHomCast_rfl, Category.comp_id]
theorem unitTensor_unitComp_interchange {a b c d e f' : C} (f₁ : 𝟙_ V ⟶ (a ⟶[V] b))
    (f₂ : 𝟙_ V ⟶ (b ⟶[V] c)) (g₁ : 𝟙_ V ⟶ (d ⟶[V] e)) (g₂ : 𝟙_ V ⟶ (e ⟶[V] f')) :
    unitComp V (unitTensor V f₁ g₁) (unitTensor V f₂ g₂) =
      unitTensor V (unitComp V f₁ f₂) (unitComp V g₁ g₂) := by
  dsimp [unitComp, unitTensor]; simp only [← tensorHom_comp_tensorHom, Category.assoc]
  rw [e_braided_interchange]; slice_lhs 3 4 => rw [tensorμ_natural]
  have hμ : (λ_ (𝟙_ V)).inv ≫ ((λ_ (𝟙_ V)).inv ⊗ₘ (λ_ (𝟙_ V)).inv) ≫
      tensorμ (𝟙_ V) (𝟙_ V) (𝟙_ V) (𝟙_ V) = (λ_ (𝟙_ V)).inv ≫
      ((λ_ (𝟙_ V)).inv ⊗ₘ (λ_ (𝟙_ V)).inv) := by
    dsimp [tensorμ]; simp only [braiding_tensorUnit_left]; monoidal
  slice_lhs 1 3 => rw [hμ]
  simp only [Category.assoc]

/-- Left tensoring morphism in `V` induced by `f : 1_V ⟶ (a ⟶[V] b)`. -/
def tensorLeftHom (c d : C) {a b : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    (c ⟶[V] d) ⟶ (vTensor V a c ⟶[V] vTensor V b d) :=
  (λ_ (c ⟶[V] d)).inv ≫ (f ▷ (c ⟶[V] d)) ≫ eTensorHom V a c b d

/-- Right tensoring morphism in `V` induced by `f : 1_V ⟶ (a ⟶[V] b)`. -/
def tensorRightHom (c d : C) {a b : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    (c ⟶[V] d) ⟶ (vTensor V c a ⟶[V] vTensor V d b) :=
  (ρ_ (c ⟶[V] d)).inv ≫ ((c ⟶[V] d) ◁ f) ≫ eTensorHom V c a d b

theorem tensorLeftHom_def (c d : C) {a b : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    tensorLeftHom V c d f =
      (λ_ (c ⟶[V] d)).inv ≫ (f ▷ (c ⟶[V] d)) ≫ eTensorHom V a c b d := rfl
theorem tensorRightHom_def (c d : C) {a b : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    tensorRightHom V c d f =
      (ρ_ (c ⟶[V] d)).inv ≫ ((c ⟶[V] d) ◁ f) ≫ eTensorHom V c a d b := rfl

private lemma tensorLeftHom_eId_vUnit (c d : C) : tensorLeftHom V c d (eId V (vUnit V C)) =
    eHomCast V (vUnit_tensor V c).symm (vUnit_tensor V d).symm := e_left_unitality V c d
private lemma tensorRightHom_eId_vUnit (c d : C) : tensorRightHom V c d (eId V (vUnit V C)) =
    eHomCast V (tensor_vUnit V c).symm (tensor_vUnit V d).symm := e_right_unitality V c d
@[reassoc] private lemma tensorLeftHom_eId_comp (a b c d : C) :
    tensorLeftHom V c d (eId V b) ≫ tensorLeftHom V (vTensor V b c) (vTensor V b d) (eId V a) ≫
        eHomCast V (vTensor_assoc V a b c).symm (vTensor_assoc V a b d).symm =
      tensorLeftHom V c d (eId V (vTensor V a b)) := by
  have h : tensorLeftHom V c d (eId V b) ≫
      tensorLeftHom V (vTensor V b c) (vTensor V b d) (eId V a) =
      tensorLeftHom V c d (eId V (vTensor V a b)) ≫
        eHomCast V (vTensor_assoc V a b c) (vTensor_assoc V a b d) := by
    dsimp [tensorLeftHom]; simp only [Category.assoc]
    slice_lhs 3 5 => rw [leftUnitor_inv_naturality_assoc, whisker_exchange]
    slice_lhs 5 5 => rw [← Category.id_comp ((a ⟶[V] a) ◁ eTensorHom V b c b d),
      ← Iso.inv_hom_id (α_ (a ⟶[V] a) (b ⟶[V] b) (c ⟶[V] d))]
    simp only [Category.assoc]; slice_lhs 6 8 => rw [← e_tensor_assoc_hom]
    rw [← e_tensor_id V a b]; simp only [comp_whiskerRight, ← Category.assoc]
    congr 1; simp only [Category.assoc]; rw [tensorHom_def', comp_whiskerRight_assoc]; monoidal
  rw [← Category.assoc, h, Category.assoc, eHomCast_symm, Category.comp_id]
@[reassoc] private lemma tensorRightHom_eId_comp (a b c d : C) :
    tensorRightHom V c d (eId V a) ≫ tensorRightHom V (vTensor V c a) (vTensor V d a) (eId V b) ≫
        eHomCast V (vTensor_assoc V c a b) (vTensor_assoc V d a b) =
      tensorRightHom V c d (eId V (vTensor V a b)) := by
  dsimp [tensorRightHom]; simp only [Category.assoc]
  slice_lhs 3 7 =>
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, e_tensor_assoc_hom]
  rw [← e_tensor_id V a b]; simp only [MonoidalCategory.whiskerLeft_comp, ← Category.assoc]
  congr 1; simp only [Category.assoc]; rw [tensorHom_def, MonoidalCategory.whiskerLeft_comp_assoc]
  monoidal

@[reassoc] theorem postCompHom_tensorRightHom (a : C) {b c u w : C} (f : 𝟙_ V ⟶ (b ⟶[V] c))
    (g : 𝟙_ V ⟶ (u ⟶[V] w)) : postCompHom V a f ≫ tensorRightHom V a c g =
      tensorRightHom V a b (eId V u) ≫ postCompHom V (vTensor V a u) (unitTensor V f g) := by
  dsimp [postCompHom, tensorRightHom, unitTensor]
  slice_lhs 5 5 => rw [← unitComp_eId_left V g]; dsimp [unitComp]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  slice_lhs 2 8 => rw [rightUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc,
    ← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    ← tensorHom_def_assoc, ← tensorHom_def_assoc, ← id_tensorHom _ f, comp_tensor_interchange]
  slice_rhs 2 7 => rw [rightUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc,
    ← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    ← tensorHom_def_assoc, ← tensorHom_def, ← id_tensorHom]
  simp only [← Category.assoc, id_tensorHom]; congr 3
  dsimp [tensorδ]; simp only [Category.assoc, braiding_inv_tensorUnit_left]; monoidal

@[reassoc] theorem preCompHom_tensorRightHom (c : C) {a b u w : C} (f : 𝟙_ V ⟶ (a ⟶[V] b))
    (g : 𝟙_ V ⟶ (u ⟶[V] w)) : preCompHom V c f ≫ tensorRightHom V a c g =
      tensorRightHom V b c (eId V w) ≫ preCompHom V (vTensor V c w) (unitTensor V f g) := by
  dsimp [preCompHom, tensorRightHom, unitTensor]
  slice_lhs 5 5 => rw [← unitComp_eId_right V g]; dsimp [unitComp]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  slice_lhs 2 8 => rw [rightUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc,
    ← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    ← tensorHom_def_assoc, ← tensorHom_def_assoc, ← tensorHom_id, comp_tensor_interchange]
  simp only [comp_whiskerRight, Category.assoc]
  slice_rhs 2 7 => rw [leftUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    ← tensorHom_def'_assoc, ← id_tensorHom, ← tensorHom_def']
  simp only [← Category.assoc]; congr 3
  dsimp [tensorδ]; simp only [Category.assoc, braiding_inv_tensorUnit_left]; monoidal

@[reassoc] theorem postCompHom_tensorLeftHom (a : C) {b c u w : C} (f : 𝟙_ V ⟶ (b ⟶[V] c))
    (g : 𝟙_ V ⟶ (u ⟶[V] w)) : postCompHom V a f ≫ tensorLeftHom V a c g =
      tensorLeftHom V a b (eId V u) ≫ postCompHom V (vTensor V u a) (unitTensor V g f) := by
  dsimp [postCompHom, tensorLeftHom, unitTensor]
  slice_lhs 5 5 => rw [← unitComp_eId_left V g]; dsimp [unitComp]
  simp only [comp_whiskerRight, Category.assoc]
  slice_lhs 2 8 => rw [leftUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    ← tensorHom_def'_assoc, ← tensorHom_def'_assoc, ← id_tensorHom, comp_tensor_interchange]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  slice_rhs 2 7 => rw [rightUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc,
    ← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    ← tensorHom_def_assoc, ← tensorHom_id, ← tensorHom_def]
  simp only [← Category.assoc]; congr 3
  dsimp [tensorδ]; simp only [Category.assoc, braiding_inv_tensorUnit_right]; monoidal

@[reassoc] theorem preCompHom_tensorLeftHom (c : C) {a b u w : C} (f : 𝟙_ V ⟶ (a ⟶[V] b))
    (g : 𝟙_ V ⟶ (u ⟶[V] w)) : preCompHom V c f ≫ tensorLeftHom V a c g =
      tensorLeftHom V b c (eId V w) ≫ preCompHom V (vTensor V w c) (unitTensor V g f) := by
  dsimp [preCompHom, tensorLeftHom, unitTensor]
  slice_lhs 5 5 => rw [← unitComp_eId_right V g]; dsimp [unitComp]
  simp only [comp_whiskerRight, Category.assoc]
  slice_lhs 2 8 => rw [leftUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    ← tensorHom_def'_assoc, ← tensorHom_def'_assoc, ← tensorHom_id f, comp_tensor_interchange]
  slice_rhs 2 7 => rw [leftUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    ← tensorHom_def'_assoc, ← tensorHom_def', ← tensorHom_id]
  simp only [← Category.assoc, tensorHom_id]; congr 3
  dsimp [tensorδ]; simp only [Category.assoc, braiding_inv_tensorUnit_left]; monoidal

private lemma tensorRightHom_eq_postComp (a b : C) {u w : C} (g : 𝟙_ V ⟶ (u ⟶[V] w)) :
    tensorRightHom V a b g = tensorRightHom V a b (eId V u) ≫
      postCompHom V (vTensor V a u) (unitTensor V (eId V b) g) := by
  simpa using postCompHom_tensorRightHom V a (eId V b) g
private lemma tensorRightHom_eq_preComp (a b : C) {u w : C} (g : 𝟙_ V ⟶ (u ⟶[V] w)) :
    tensorRightHom V a b g = tensorRightHom V a b (eId V w) ≫
      preCompHom V (vTensor V b w) (unitTensor V (eId V a) g) := by
  simpa using preCompHom_tensorRightHom V b (eId V a) g
private lemma tensorLeftHom_eq_postComp (a b : C) {u w : C} (g : 𝟙_ V ⟶ (u ⟶[V] w)) :
    tensorLeftHom V a b g = tensorLeftHom V a b (eId V u) ≫
      postCompHom V (vTensor V u a) (unitTensor V g (eId V b)) := by
  simpa using postCompHom_tensorLeftHom V a (eId V b) g
private lemma tensorLeftHom_eq_preComp (a b : C) {u w : C} (g : 𝟙_ V ⟶ (u ⟶[V] w)) :
    tensorLeftHom V a b g = tensorLeftHom V a b (eId V w) ≫
      preCompHom V (vTensor V w b) (unitTensor V g (eId V a)) := by
  simpa using preCompHom_tensorLeftHom V b (eId V a) g
end VMonoidalOps
end UnitGradedOps

section UnitCatBridge
private structure UnitCat (_V : Type v) (C : Type u₁) : Type u₁ where val : C
private abbrev UnitCat.of (_V : Type v) {C : Type u₁} (x : C) : UnitCat _V C := ⟨x⟩

section UnitCatDefs
variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} [VMonoidalCategory V C]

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
    simp only [unitTensor_eHomCast_left, unitTensor_eHomCast_right, unitTensor_eId,
      unitComp_cast_id']
  triangle x y := UnitCat.homTo_inj V <| by
    change unitComp V (eId V _ ≫ eHomCast V _ _)
        (unitTensor V (eId V _) (eId V _ ≫ eHomCast V _ _)) =
      unitTensor V (eId V _ ≫ eHomCast V _ _) (eId V _)
    simp only [unitTensor_eHomCast_left, unitTensor_eHomCast_right, unitTensor_eId,
      unitComp_eId_cast_left, Category.assoc, eHomCast_trans]
    rw [← eId_comp_eHomCast V (vTensor_assoc V x.val (vUnit V C) y.val), Category.assoc,
      eHomCast_trans]

private lemma UnitCat.homTo_whiskerLeft (x : UnitCat V C) {y z : UnitCat V C} (f : y ⟶ z) :
    UnitCat.homTo V (x ◁ f) = unitTensor V (eId V x.val) (UnitCat.homTo V f) := rfl
private lemma UnitCat.homTo_whiskerRight {x y : UnitCat V C} (f : x ⟶ y) (z : UnitCat V C) :
    UnitCat.homTo V (f ▷ z) = unitTensor V (UnitCat.homTo V f) (eId V z.val) := rfl
private lemma UnitCat.homTo_associator_hom (x y z : UnitCat V C) :
    UnitCat.homTo V (α_ x y z).hom = eId V (vTensor V (vTensor V x.val y.val) z.val) ≫
      eHomCast V rfl (vTensor_assoc V x.val y.val z.val) := rfl
private lemma UnitCat.homTo_associator_inv (x y z : UnitCat V C) :
    UnitCat.homTo V (α_ x y z).inv = eId V (vTensor V x.val (vTensor V y.val z.val)) ≫
      eHomCast V rfl (vTensor_assoc V x.val y.val z.val).symm := rfl
private lemma UnitCat.homTo_leftUnitor_hom (x : UnitCat V C) : UnitCat.homTo V (λ_ x).hom =
    eId V (vTensor V (vUnit V C) x.val) ≫ eHomCast V rfl (vUnit_tensor V x.val) := rfl
private lemma UnitCat.homTo_leftUnitor_inv (x : UnitCat V C) : UnitCat.homTo V (λ_ x).inv =
    eId V x.val ≫ eHomCast V rfl (vUnit_tensor V x.val).symm := rfl
private lemma UnitCat.homTo_rightUnitor_hom (x : UnitCat V C) : UnitCat.homTo V (ρ_ x).hom =
    eId V (vTensor V x.val (vUnit V C)) ≫ eHomCast V rfl (tensor_vUnit V x.val) := rfl
private lemma UnitCat.homTo_rightUnitor_inv (x : UnitCat V C) : UnitCat.homTo V (ρ_ x).inv =
    eId V x.val ≫ eHomCast V rfl (tensor_vUnit V x.val).symm := rfl
end UnitCatDefs
end UnitCatBridge

section VExactPairings
variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} [VMonoidalCategory V C]

/-- An enriched exact pairing between objects `a` and `b` in a `V`-monoidal category `C`
(`a` is left dual to `b`, `b` is right dual to `a`). -/
class VExactPairing (a b : C) where
  /-- Coevaluation `1_V ⟶ C(1_C → a ⊗ b)`. -/
  coev : 𝟙_ V ⟶ (vUnit V C ⟶[V] vTensor V a b)
  /-- Evaluation `1_V ⟶ C(b ⊗ a → 1_C)`. -/
  ev : 𝟙_ V ⟶ (vTensor V b a ⟶[V] vUnit V C)
  /-- Zigzag axiom on `b`: `(id_b ⊗ coev) ≫ (ev ⊗ id_b) = id_b`. -/
  coev_ev : unitComp V (unitTensor V (eId V b) coev ≫
      eHomCast V (tensor_vUnit V b) (vTensor_assoc V b a b).symm)
    (unitTensor V ev (eId V b) ≫ eHomCast V rfl (vUnit_tensor V b)) = eId V b
  /-- Zigzag axiom on `a`: `(coev ⊗ id_a) ≫ (id_a ⊗ ev) = id_a`. -/
  ev_coev : unitComp V (unitTensor V coev (eId V a) ≫
      eHomCast V (vUnit_tensor V a) (vTensor_assoc V a b a))
    (unitTensor V (eId V a) ev ≫ eHomCast V rfl (tensor_vUnit V a)) = eId V a

/-- Coevaluation `1_V ⟶ C(1_C → a ⊗ b)` of a `VExactPairing V a b`. -/
def vCoev (a b : C) [VExactPairing V a b] : 𝟙_ V ⟶ (vUnit V C ⟶[V] vTensor V a b) :=
  VExactPairing.coev
/-- Evaluation `1_V ⟶ C(b ⊗ a → 1_C)` of a `VExactPairing V a b`. -/
def vEv (a b : C) [VExactPairing V a b] : 𝟙_ V ⟶ (vTensor V b a ⟶[V] vUnit V C) :=
  VExactPairing.ev

/-- First zigzag axiom `(id_b ⊗ coev) ≫ (ev ⊗ id_b) = id_b`. -/
@[simp] theorem vCoev_vEv (a b : C) [VExactPairing V a b] :
    unitComp V (unitTensor V (eId V b) (vCoev V a b) ≫
        eHomCast V (tensor_vUnit V b) (vTensor_assoc V b a b).symm)
      (unitTensor V (vEv V a b) (eId V b) ≫ eHomCast V rfl (vUnit_tensor V b)) = eId V b :=
  VExactPairing.coev_ev
/-- Second zigzag axiom `(coev ⊗ id_a) ≫ (id_a ⊗ ev) = id_a`. -/
@[simp] theorem vEv_vCoev (a b : C) [VExactPairing V a b] :
    unitComp V (unitTensor V (vCoev V a b) (eId V a) ≫
        eHomCast V (vUnit_tensor V a) (vTensor_assoc V a b a))
      (unitTensor V (eId V a) (vEv V a b) ≫ eHomCast V rfl (tensor_vUnit V a)) = eId V a :=
  VExactPairing.ev_coev

/-- Four-fold enriched presentation of the first zigzag axiom in `V`. -/
theorem vCoev_vEv_fourfold (a b : C) [VExactPairing V a b] :
    (λ_ (𝟙_ V)).inv ≫ ((λ_ (𝟙_ V)).inv ⊗ₘ (λ_ (𝟙_ V)).inv) ≫
      ((eId V b ⊗ₘ vCoev V a b) ⊗ₘ (vEv V a b ⊗ₘ eId V b)) ≫
      ((eTensorHom V b (vUnit V C) b (vTensor V a b) ≫
          eHomCast V (tensor_vUnit V b) (vTensor_assoc V b a b).symm) ⊗ₘ
        (eTensorHom V (vTensor V b a) b (vUnit V C) b ≫ eHomCast V rfl (vUnit_tensor V b))) ≫
      eComp V b (vTensor V (vTensor V b a) b) b = eId V b := by
  have h := vCoev_vEv V a b; dsimp [unitComp, unitTensor] at h
  simpa only [← tensorHom_comp_tensorHom_assoc, Category.assoc] using h
/-- Four-fold enriched presentation of the second zigzag axiom in `V`. -/
theorem vEv_vCoev_fourfold (a b : C) [VExactPairing V a b] :
    (λ_ (𝟙_ V)).inv ≫ ((λ_ (𝟙_ V)).inv ⊗ₘ (λ_ (𝟙_ V)).inv) ≫
      ((vCoev V a b ⊗ₘ eId V a) ⊗ₘ (eId V a ⊗ₘ vEv V a b)) ≫
      ((eTensorHom V (vUnit V C) a (vTensor V a b) a ≫
          eHomCast V (vUnit_tensor V a) (vTensor_assoc V a b a)) ⊗ₘ
        (eTensorHom V a (vTensor V b a) a (vUnit V C) ≫ eHomCast V rfl (tensor_vUnit V a))) ≫
      eComp V a (vTensor V a (vTensor V b a)) a = eId V a := by
  have h := vEv_vCoev V a b; dsimp [unitComp, unitTensor] at h
  simpa only [← tensorHom_comp_tensorHom_assoc, Category.assoc] using h

private lemma unitComp_eHomCast_cancel_iff {a a' b b' c c' : C} (ha : a = a') (hb : b = b')
    (hc : c = c') (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (b' ⟶[V] c))
    (k : 𝟙_ V ⟶ (a' ⟶[V] c')) :
    unitComp V f (g ≫ eHomCast V hb.symm rfl) = k ≫ eHomCast V ha.symm hc.symm ↔
      unitComp V (f ≫ eHomCast V ha hb) (g ≫ eHomCast V rfl hc) = k := by subst ha hb hc; simp
private lemma unitCat_coev_ev_iff (a b : C) (c : 𝟙_ V ⟶ (vUnit V C ⟶[V] vTensor V a b))
    (e : 𝟙_ V ⟶ (vTensor V b a ⟶[V] vUnit V C)) :
    (UnitCat.of V b ◁ UnitCat.homOf V c ≫
        (α_ (UnitCat.of V b) (UnitCat.of V a) (UnitCat.of V b)).inv ≫
        UnitCat.homOf V e ▷ UnitCat.of V b =
        (ρ_ (UnitCat.of V b)).hom ≫ (λ_ (UnitCat.of V b)).inv) ↔
    unitComp V (unitTensor V (eId V b) c ≫
        eHomCast V (tensor_vUnit V b) (vTensor_assoc V b a b).symm)
      (unitTensor V e (eId V b) ≫ eHomCast V rfl (vUnit_tensor V b)) = eId V b := by
  refine Iff.trans ⟨congrArg (UnitCat.homTo V), UnitCat.homTo_inj V⟩ ?_
  simp only [UnitCat.homTo_comp, UnitCat.homTo_whiskerLeft, UnitCat.homTo_whiskerRight,
    UnitCat.homTo_associator_inv, UnitCat.homTo_rightUnitor_hom, UnitCat.homTo_leftUnitor_inv,
    UnitCat.homTo_homOf, unitComp_eId_cast_left, Category.assoc, eHomCast_trans]
  exact unitComp_eHomCast_cancel_iff V (tensor_vUnit V b) (vTensor_assoc V b a b).symm
    (vUnit_tensor V b) (unitTensor V (eId V b) c) (unitTensor V e (eId V b)) (eId V b)
private lemma unitCat_ev_coev_iff (a b : C) (c : 𝟙_ V ⟶ (vUnit V C ⟶[V] vTensor V a b))
    (e : 𝟙_ V ⟶ (vTensor V b a ⟶[V] vUnit V C)) :
    (UnitCat.homOf V c ▷ UnitCat.of V a ≫
        (α_ (UnitCat.of V a) (UnitCat.of V b) (UnitCat.of V a)).hom ≫
        UnitCat.of V a ◁ UnitCat.homOf V e =
        (λ_ (UnitCat.of V a)).hom ≫ (ρ_ (UnitCat.of V a)).inv) ↔
    unitComp V (unitTensor V c (eId V a) ≫ eHomCast V (vUnit_tensor V a) (vTensor_assoc V a b a))
      (unitTensor V (eId V a) e ≫ eHomCast V rfl (tensor_vUnit V a)) = eId V a := by
  refine Iff.trans ⟨congrArg (UnitCat.homTo V), UnitCat.homTo_inj V⟩ ?_
  simp only [UnitCat.homTo_comp, UnitCat.homTo_whiskerLeft, UnitCat.homTo_whiskerRight,
    UnitCat.homTo_associator_hom, UnitCat.homTo_leftUnitor_hom, UnitCat.homTo_rightUnitor_inv,
    UnitCat.homTo_homOf, unitComp_eId_cast_left, Category.assoc, eHomCast_trans]
  exact unitComp_eHomCast_cancel_iff V (vUnit_tensor V a) (vTensor_assoc V a b a)
    (tensor_vUnit V a) (unitTensor V c (eId V a)) (unitTensor V (eId V a) e) (eId V a)
@[instance_reducible]
private def toUnitExactPairing (a b : C) (p : VExactPairing V a b) :
    ExactPairing (UnitCat.of V a) (UnitCat.of V b) where
  coevaluation' := UnitCat.homOf V p.coev; evaluation' := UnitCat.homOf V p.ev
  coevaluation_evaluation' := (unitCat_coev_ev_iff V a b p.coev p.ev).mpr p.coev_ev
  evaluation_coevaluation' := (unitCat_ev_coev_iff V a b p.coev p.ev).mpr p.ev_coev

/-- The tensor unit `vUnit V C` forms an exact pairing with itself. -/
@[instance_reducible]
def VExactPairing.unit : VExactPairing V (vUnit V C) (vUnit V C) where
  coev := eId V (vUnit V C) ≫ eHomCast V rfl (vUnit_tensor V (vUnit V C)).symm
  ev := eId V (vUnit V C) ≫ eHomCast V (vUnit_tensor V (vUnit V C)).symm rfl
  coev_ev := by
    simp only [unitTensor_eHomCast_right, unitTensor_eHomCast_left, unitTensor_eId, Category.assoc,
      eHomCast_trans, unitComp_eHomCast_left, unitComp_eId_left]
    rw [← eId_comp_eHomCast V (vUnit_tensor V (vUnit V C)).symm, Category.assoc, eHomCast_trans,
      eHomCast_rfl, Category.comp_id]
  ev_coev := by
    simp only [unitTensor_eHomCast_left, unitTensor_eHomCast_right, unitTensor_eId, Category.assoc,
      eHomCast_trans, unitComp_eHomCast_left, unitComp_eId_left]
    rw [← eId_comp_eHomCast V (vUnit_tensor V (vUnit V C)).symm, Category.assoc, eHomCast_trans,
      eHomCast_rfl, Category.comp_id]

@[instance_reducible]
private def unitTensorEP {a₁ b₁ a₂ b₂ : C} (p₁ : VExactPairing V a₁ b₁)
    (p₂ : VExactPairing V a₂ b₂) :
    ExactPairing (UnitCat.of V a₁ ⊗ UnitCat.of V a₂) (UnitCat.of V b₂ ⊗ UnitCat.of V b₁) :=
  @ExactPairing.tensor (UnitCat V C) _ _ (UnitCat.of V a₁) (UnitCat.of V a₂)
    (UnitCat.of V b₁) (UnitCat.of V b₂)
    (toUnitExactPairing V a₁ b₁ p₁) (toUnitExactPairing V a₂ b₂ p₂)
private lemma tensor_pairing_homTo {a₁ b₁ a₂ b₂ : C} (p₁ : VExactPairing V a₁ b₁)
    (p₂ : VExactPairing V a₂ b₂) :
    UnitCat.homTo V (unitTensorEP V p₁ p₂).coevaluation' = (unitComp V p₁.coev
      (unitTensor V (unitTensor V (eId V a₁) p₂.coev) (eId V b₁) ≫ eHomCast V (by simp) (by simp)) :
        𝟙_ V ⟶ (vUnit V C ⟶[V] vTensor V (vTensor V a₁ a₂) (vTensor V b₂ b₁))) ∧
    UnitCat.homTo V (unitTensorEP V p₁ p₂).evaluation' = (unitComp V
      (unitTensor V (eId V b₂) (unitTensor V p₁.ev (eId V a₂)) ≫ eHomCast V (by simp) (by simp))
        p₂.ev : 𝟙_ V ⟶ (vTensor V (vTensor V b₂ b₁) (vTensor V a₁ a₂) ⟶[V] vUnit V C)) := by
  let _ := toUnitExactPairing V a₁ b₁ p₁; let _ := toUnitExactPairing V a₂ b₂ p₂
  let A₁ := UnitCat.of V a₁; let A₂ := UnitCat.of V a₂
  let B₁ := UnitCat.of V b₁; let B₂ := UnitCat.of V b₂
  have hc1 : (⊗𝟙 : A₁ ⊗ B₁ ≅ (A₁ ⊗ 𝟙_ (UnitCat V C)) ⊗ B₁).hom = (ρ_ A₁).inv ▷ B₁ := by
    monoidal_coherence
  have hc2 : (⊗𝟙 : (A₁ ⊗ A₂ ⊗ B₂) ⊗ B₁ ≅ (A₁ ⊗ A₂) ⊗ B₂ ⊗ B₁).hom =
      (α_ A₁ (A₂ ⊗ B₂) B₁).hom ≫ A₁ ◁ (α_ A₂ B₂ B₁).hom ≫ (α_ A₁ A₂ (B₂ ⊗ B₁)).inv := by
    monoidal_coherence
  have he1 : (⊗𝟙 : (B₂ ⊗ B₁) ⊗ A₁ ⊗ A₂ ≅ B₂ ⊗ (B₁ ⊗ A₁) ⊗ A₂).hom =
      (α_ B₂ B₁ (A₁ ⊗ A₂)).hom ≫ B₂ ◁ (α_ B₁ A₁ A₂).inv := by monoidal_coherence
  have he2 : (⊗𝟙 : B₂ ⊗ 𝟙_ (UnitCat V C) ⊗ A₂ ≅ B₂ ⊗ A₂).hom = B₂ ◁ (λ_ A₂).hom := by
    monoidal_coherence
  constructor
  · dsimp only [unitTensorEP, ExactPairing.tensor, ExactPairing.coevaluation', monoidalComp,
      toUnitExactPairing, ExactPairing.coevaluation]
    rw [hc1, hc2]; simp only [UnitCat.homTo_comp, UnitCat.homTo_whiskerLeft,
      UnitCat.homTo_whiskerRight, UnitCat.homTo_associator_hom, UnitCat.homTo_associator_inv,
      UnitCat.homTo_rightUnitor_inv, UnitCat.homTo_id, UnitCat.homTo_homOf,
      unitTensor_eHomCast_left, unitTensor_eHomCast_right, unitTensor_eId, unitComp_eId_right,
      unitComp_eId_left, unitComp_eId_cast_right, unitComp_eHomCast_left, Category.assoc,
      eHomCast_trans]
  · dsimp only [unitTensorEP, ExactPairing.tensor, ExactPairing.evaluation', monoidalComp,
      toUnitExactPairing, ExactPairing.evaluation]
    rw [he1, he2]; simp only [UnitCat.homTo_comp, UnitCat.homTo_whiskerLeft,
      UnitCat.homTo_whiskerRight, UnitCat.homTo_associator_hom, UnitCat.homTo_associator_inv,
      UnitCat.homTo_leftUnitor_hom, UnitCat.homTo_id, UnitCat.homTo_homOf,
      unitTensor_eHomCast_right, unitTensor_eId, unitComp_eId_left, Category.assoc,
      eHomCast_trans, unitComp_eHomCast_left]

/-- The tensor product of two `VExactPairing`s `(a₁, b₁)` and `(a₂, b₂)` is an exact pairing
`(vTensor V a₁ a₂, vTensor V b₂ b₁)`. -/
@[instance_reducible]
def VExactPairing.tensor {a₁ b₁ a₂ b₂ : C} (p₁ : VExactPairing V a₁ b₁)
    (p₂ : VExactPairing V a₂ b₂) : VExactPairing V (vTensor V a₁ a₂) (vTensor V b₂ b₁) where
  coev := unitComp V p₁.coev (unitTensor V (unitTensor V (eId V a₁) p₂.coev) (eId V b₁) ≫
    eHomCast V (by simp) (by simp))
  ev := unitComp V (unitTensor V (eId V b₂) (unitTensor V p₁.ev (eId V a₂)) ≫
    eHomCast V (by simp) (by simp)) p₂.ev
  coev_ev := by
    have ⟨hc, he⟩ := tensor_pairing_homTo V p₁ p₂; rw [← hc, ← he]
    exact (unitCat_coev_ev_iff V (vTensor V a₁ a₂) (vTensor V b₂ b₁) _ _).mp
      (unitTensorEP V p₁ p₂).coevaluation_evaluation'
  ev_coev := by
    have ⟨hc, he⟩ := tensor_pairing_homTo V p₁ p₂; rw [← hc, ← he]
    exact (unitCat_ev_coev_iff V (vTensor V a₁ a₂) (vTensor V b₂ b₁) _ _).mp
      (unitTensorEP V p₁ p₂).evaluation_coevaluation'

section ForgetEnrichmentBridge
open ForgetEnrichment (of homOf homTo)

private lemma homOf_cast {a a' b b' : C} (ha : a = a') (hb : b = b') (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    homOf V (f ≫ eHomCast V ha hb) =
      eqToHom (congrArg (of V) ha.symm) ≫ homOf V f ≫ eqToHom (congrArg (of V) hb) := by
  subst ha hb; simp
private lemma whiskerLeft_eqToHom_fe [MonoidalCategory (ForgetEnrichment V C)]
    {x y y' : ForgetEnrichment V C} (h : y = y') :
    x ◁ eqToHom h = eqToHom (congrArg (x ⊗ ·) h) := by cases h; simp
private lemma eqToHom_whiskerRight_fe [MonoidalCategory (ForgetEnrichment V C)]
    {x x' y : ForgetEnrichment V C} (h : x = x') :
    eqToHom h ▷ y = eqToHom (congrArg (· ⊗ y) h) := by cases h; simp
private lemma fe_iso_inv_eqToHom
    {x y : ForgetEnrichment V C} (i : x ≅ y) (h : x = y) (hi : i.hom = eqToHom h) :
    i.inv = eqToHom h.symm := by
  rw [← Category.id_comp (eqToHom h.symm), ← i.inv_hom_id, Category.assoc, hi,
    eqToHom_trans, eqToHom_refl, Category.comp_id]
private lemma fe_conj_homOf_iff
    {x y : C} {X Y : ForgetEnrichment V C} (hx : X = of V x) (hy : of V y = Y)
    {f g : 𝟙_ V ⟶ (x ⟶[V] y)} :
    (eqToHom hx ≫ homOf V f ≫ eqToHom hy = eqToHom hx ≫ homOf V g ≫ eqToHom hy) ↔ f = g :=
  ⟨fun h ↦ homOf_inj V (by
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using
        congrArg (fun k ↦ eqToHom hx.symm ≫ k ≫ eqToHom hy.symm) h),
    fun h ↦ congrArg (fun k ↦ eqToHom hx ≫ homOf V k ≫ eqToHom hy) h⟩

section WithMonoidalForget
variable [MonoidalCategory (ForgetEnrichment V C)]
variable (hunit : 𝟙_ (ForgetEnrichment V C) = of V (vUnit V C))
  (htensor : ∀ x y : C, of V x ⊗ of V y = of V (vTensor V x y))
  (hleft : ∀ (x : C) {y z : C} (f : 𝟙_ V ⟶ (y ⟶[V] z)), of V x ◁ homOf V f =
    eqToHom (htensor x y) ≫ homOf V (unitTensor V (eId V x) f) ≫ eqToHom (htensor x z).symm)
  (hright : ∀ {x y : C} (f : 𝟙_ V ⟶ (x ⟶[V] y)) (z : C), homOf V f ▷ of V z =
    eqToHom (htensor x z) ≫ homOf V (unitTensor V f (eId V z)) ≫ eqToHom (htensor y z).symm)
  (hlunitor : ∀ x : C, (λ_ (of V x)).hom = eqToHom
    (((congrArg (· ⊗ of V x) hunit).trans (htensor (vUnit V C) x)).trans
      (congrArg (of V) (vUnit_tensor V x))))
  (hrunitor : ∀ x : C, (ρ_ (of V x)).hom = eqToHom
    (((congrArg (of V x ⊗ ·) hunit).trans (htensor x (vUnit V C))).trans
      (congrArg (of V) (tensor_vUnit V x))))
  (hassoc : ∀ x y z : C, (α_ (of V x) (of V y) (of V z)).hom = eqToHom
    (((congrArg (· ⊗ of V z) (htensor x y)).trans (htensor (vTensor V x y) z)).trans
      ((congrArg (of V) (vTensor_assoc V x y z)).trans
        ((htensor x (vTensor V y z)).symm.trans
          (congrArg (of V x ⊗ ·) (htensor y z).symm)))))
include hunit htensor hleft hright hlunitor hrunitor hassoc

private lemma fe_zigzag_coev_ev (a b : C) (c : 𝟙_ V ⟶ (vUnit V C ⟶[V] vTensor V a b))
    (e : 𝟙_ V ⟶ (vTensor V b a ⟶[V] vUnit V C)) :
    (of V b ◁ (eqToHom hunit ≫ homOf V c ≫ eqToHom (htensor a b).symm) ≫
      (α_ (of V b) (of V a) (of V b)).inv ≫
      (eqToHom (htensor b a) ≫ homOf V e ≫ eqToHom hunit.symm) ▷ of V b =
      (ρ_ (of V b)).hom ≫ (λ_ (of V b)).inv) ↔
    unitComp V (unitTensor V (eId V b) c ≫
        eHomCast V (tensor_vUnit V b) (vTensor_assoc V b a b).symm)
      (unitTensor V e (eId V b) ≫ eHomCast V rfl (vUnit_tensor V b)) = eId V b := by
  have hb₁ : of V b ⊗ 𝟙_ (ForgetEnrichment V C) = of V b := by rw [hunit, htensor, tensor_vUnit]
  have hb₂ : 𝟙_ (ForgetEnrichment V C) ⊗ of V b = of V b := by rw [hunit, htensor, vUnit_tensor]
  have hainv := fe_iso_inv_eqToHom V (α_ (of V b) (of V a) (of V b))
    (by simp only [htensor, vTensor_assoc]) (hassoc b a b)
  have hlinv := fe_iso_inv_eqToHom V (λ_ (of V b)) hb₂ (hlunitor b)
  rw [← fe_conj_homOf_iff V hb₁ hb₂.symm]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, whiskerLeft_eqToHom_fe,
    eqToHom_whiskerRight_fe, hleft, hright, hainv, hrunitor, hlinv, unitComp,
    ForgetEnrichment.homOf_comp, ForgetEnrichment.homOf_eId, homOf_cast, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

private lemma fe_zigzag_ev_coev (a b : C) (c : 𝟙_ V ⟶ (vUnit V C ⟶[V] vTensor V a b))
    (e : 𝟙_ V ⟶ (vTensor V b a ⟶[V] vUnit V C)) :
    ((eqToHom hunit ≫ homOf V c ≫ eqToHom (htensor a b).symm) ▷ of V a ≫
      (α_ (of V a) (of V b) (of V a)).hom ≫
      of V a ◁ (eqToHom (htensor b a) ≫ homOf V e ≫ eqToHom hunit.symm) =
      (λ_ (of V a)).hom ≫ (ρ_ (of V a)).inv) ↔
    unitComp V (unitTensor V c (eId V a) ≫ eHomCast V (vUnit_tensor V a) (vTensor_assoc V a b a))
      (unitTensor V (eId V a) e ≫ eHomCast V rfl (tensor_vUnit V a)) = eId V a := by
  have ha₁ : 𝟙_ (ForgetEnrichment V C) ⊗ of V a = of V a := by rw [hunit, htensor, vUnit_tensor]
  have ha₂ : of V a ⊗ 𝟙_ (ForgetEnrichment V C) = of V a := by rw [hunit, htensor, tensor_vUnit]
  have hrinv := fe_iso_inv_eqToHom V (ρ_ (of V a)) ha₂ (hrunitor a)
  rw [← fe_conj_homOf_iff V ha₁ ha₂.symm]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, whiskerLeft_eqToHom_fe,
    eqToHom_whiskerRight_fe, hleft, hright, hassoc, hlunitor, hrinv, unitComp,
    ForgetEnrichment.homOf_comp, ForgetEnrichment.homOf_eId, homOf_cast, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- Any `MonoidalCategory (ForgetEnrichment V C)` compatible with `vUnit`, `vTensor`, and
`unitTensor` transfers `VExactPairing V a b` to Mathlib's `ExactPairing`. -/
@[instance_reducible]
def VExactPairing.toExactPairing (a b : C) [VExactPairing V a b] :
    ExactPairing (of V a) (of V b) where
  coevaluation' := eqToHom hunit ≫ homOf V (vCoev V a b) ≫ eqToHom (htensor a b).symm
  evaluation' := eqToHom (htensor b a) ≫ homOf V (vEv V a b) ≫ eqToHom hunit.symm
  coevaluation_evaluation' := by
    exact (fe_zigzag_coev_ev V hunit htensor hleft hright hlunitor hrunitor hassoc a b
      (vCoev V a b) (vEv V a b)).mpr (vCoev_vEv V a b)
  evaluation_coevaluation' := by
    exact (fe_zigzag_ev_coev V hunit htensor hleft hright hlunitor hrunitor hassoc a b
      (vCoev V a b) (vEv V a b)).mpr (vEv_vCoev V a b)

/-- Conversely, an `ExactPairing` in a compatible `MonoidalCategory (ForgetEnrichment V C)`
gives a `VExactPairing V a b`. -/
@[instance_reducible]
def VExactPairing.ofExactPairing (a b : C) (p : ExactPairing (of V a) (of V b)) :
    VExactPairing V a b where
  coev := homTo V (X := of V (vUnit V C)) (Y := of V (vTensor V a b))
    (eqToHom hunit.symm ≫ p.coevaluation' ≫ eqToHom (htensor a b))
  ev := homTo V (X := of V (vTensor V b a)) (Y := of V (vUnit V C))
    (eqToHom (htensor b a).symm ≫ p.evaluation' ≫ eqToHom hunit)
  coev_ev := by
    rw [← fe_zigzag_coev_ev V hunit htensor hleft hright hlunitor hrunitor hassoc a b]
    simpa [Category.assoc] using p.coevaluation_evaluation'
  ev_coev := by
    rw [← fe_zigzag_ev_coev V hunit htensor hleft hright hlunitor hrunitor hassoc a b]
    simpa [Category.assoc] using p.evaluation_coevaluation'
end WithMonoidalForget
end ForgetEnrichmentBridge
end VExactPairings

section RigidityClasses
variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]

/-- A `V`-monoidal category with chosen left duals `c^*` (`VExactPairing V (leftDual c) c`). -/
class LeftRigidVMonoidal (C : Type u₁) [VMonoidalCategory V C] where
  /-- Left dual object `c^*` of `c`. -/
  leftDual : C → C
  /-- Exact pairing witness `(leftDual c, c)`. -/
  [leftExact : ∀ c : C, VExactPairing V (leftDual c) c]

/-- A `V`-monoidal category with chosen right preduals `c_*` (`VExactPairing V c (rightDual c)`). -/
class RightRigidVMonoidal (C : Type u₁) [VMonoidalCategory V C] where
  /-- Right dual (predual) object `c_*` of `c`. -/
  rightDual : C → C
  /-- Exact pairing witness `(c, rightDual c)`. -/
  [rightExact : ∀ c : C, VExactPairing V c (rightDual c)]

/-- A rigid `V`-monoidal category is both left rigid and right rigid. -/
class RigidVMonoidal (C : Type u₁) [VMonoidalCategory V C] extends
    LeftRigidVMonoidal V C, RightRigidVMonoidal V C

/-- Left dual object `c^*` in a left-rigid `V`-monoidal category. -/
def leftDual {C : Type u₁} [VMonoidalCategory V C] [LeftRigidVMonoidal V C] (c : C) : C :=
  LeftRigidVMonoidal.leftDual V c
/-- Right predual object `c_*` in a right-rigid `V`-monoidal category. -/
def rightDual {C : Type u₁} [VMonoidalCategory V C] [RightRigidVMonoidal V C] (c : C) : C :=
  RightRigidVMonoidal.rightDual V c

instance instVExactPairingLeftDual {C : Type u₁} [VMonoidalCategory V C]
    [LeftRigidVMonoidal V C] (c : C) : VExactPairing V (leftDual V c) c :=
  LeftRigidVMonoidal.leftExact c
instance instVExactPairingRightDual {C : Type u₁} [VMonoidalCategory V C]
    [RightRigidVMonoidal V C] (c : C) : VExactPairing V c (rightDual V c) :=
  RightRigidVMonoidal.rightExact c

/-- Strict duals on objects in a rigid `V`-monoidal category (Remark 2.11). -/
class StrictVDuals (C : Type u₁) [VMonoidalCategory V C] [RigidVMonoidal V C] : Prop where
  /-- Left dual of the unit object is the unit object. -/
  leftDual_vUnit : leftDual V (vUnit V C) = vUnit V C
  /-- Left dual reverses tensor products on the nose. -/
  leftDual_vTensor : ∀ a b : C,
    leftDual V (vTensor V a b) = vTensor V (leftDual V b) (leftDual V a)
  /-- Right predual of the unit object is the unit object. -/
  rightDual_vUnit : rightDual V (vUnit V C) = vUnit V C
  /-- Right predual reverses tensor products on the nose. -/
  rightDual_vTensor : ∀ a b : C,
    rightDual V (vTensor V a b) = vTensor V (rightDual V b) (rightDual V a)

/-- Strict dual pairings (Remark 2.11): chosen (co)evaluations agree with `unit`/`tensor`. -/
class StrictVDualPairings (C : Type u₁) [VMonoidalCategory V C] [RigidVMonoidal V C] : Prop
    extends StrictVDuals V C where
  /-- Left coevaluation on `vUnit V C` agrees with `VExactPairing.unit`. -/
  left_coev_vUnit : vCoev V (leftDual V (vUnit V C)) (vUnit V C) = (VExactPairing.unit V).coev ≫
    eHomCast V rfl (congrArg (vTensor V · (vUnit V C)) leftDual_vUnit.symm)
  /-- Left evaluation on `vUnit V C` agrees with `VExactPairing.unit`. -/
  left_ev_vUnit : vEv V (leftDual V (vUnit V C)) (vUnit V C) = (VExactPairing.unit V).ev ≫
    eHomCast V (congrArg (vTensor V (vUnit V C)) leftDual_vUnit.symm) rfl
  /-- Left coevaluation on `vTensor V a b` agrees with `VExactPairing.tensor`. -/
  left_coev_vTensor : ∀ a b : C, vCoev V (leftDual V (vTensor V a b)) (vTensor V a b) =
    (VExactPairing.tensor V (instVExactPairingLeftDual V b) (instVExactPairingLeftDual V a)).coev ≫
      eHomCast V rfl (congrArg (vTensor V · (vTensor V a b)) (leftDual_vTensor a b).symm)
  /-- Left evaluation on `vTensor V a b` agrees with `VExactPairing.tensor`. -/
  left_ev_vTensor : ∀ a b : C, vEv V (leftDual V (vTensor V a b)) (vTensor V a b) =
    (VExactPairing.tensor V (instVExactPairingLeftDual V b) (instVExactPairingLeftDual V a)).ev ≫
      eHomCast V (congrArg (vTensor V (vTensor V a b)) (leftDual_vTensor a b).symm) rfl
  /-- Right coevaluation on `vUnit V C` agrees with `VExactPairing.unit`. -/
  right_coev_vUnit : vCoev V (vUnit V C) (rightDual V (vUnit V C)) = (VExactPairing.unit V).coev ≫
    eHomCast V rfl (congrArg (vTensor V (vUnit V C)) rightDual_vUnit.symm)
  /-- Right evaluation on `vUnit V C` agrees with `VExactPairing.unit`. -/
  right_ev_vUnit : vEv V (vUnit V C) (rightDual V (vUnit V C)) = (VExactPairing.unit V).ev ≫
    eHomCast V (congrArg (vTensor V · (vUnit V C)) rightDual_vUnit.symm) rfl
  /-- Right coevaluation on `vTensor V a b` agrees with `VExactPairing.tensor`. -/
  right_coev_vTensor : ∀ a b : C, vCoev V (vTensor V a b) (rightDual V (vTensor V a b)) =
    (VExactPairing.tensor V (instVExactPairingRightDual V a)
        (instVExactPairingRightDual V b)).coev ≫
      eHomCast V rfl (congrArg (vTensor V (vTensor V a b)) (rightDual_vTensor a b).symm)
  /-- Right evaluation on `vTensor V a b` agrees with `VExactPairing.tensor`. -/
  right_ev_vTensor : ∀ a b : C, vEv V (vTensor V a b) (rightDual V (vTensor V a b)) =
    (VExactPairing.tensor V (instVExactPairingRightDual V a) (instVExactPairingRightDual V b)).ev ≫
      eHomCast V (congrArg (vTensor V · (vTensor V a b)) (rightDual_vTensor a b).symm) rfl
end RigidityClasses

section DualMatesAndUniqueness
variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} [VMonoidalCategory V C]

/-- Right adjoint mate of a `1_V`-graded morphism `f : 1_V ⟶ (a ⟶[V] b)`. -/
def vRightMate {a a' b b' : C} [VExactPairing V a a'] [VExactPairing V b b']
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) : 𝟙_ V ⟶ (b' ⟶[V] a') :=
  unitComp V (unitTensor V (eId V b') (vCoev V a a') ≫ eHomCast V (tensor_vUnit V b') rfl)
    (unitComp V (unitTensor V (eId V b') (unitTensor V f (eId V a')))
      (unitTensor V (vEv V b b') (eId V a') ≫
        eHomCast V (vTensor_assoc V b' b a') (vUnit_tensor V a')))

/-- Left adjoint mate of a `1_V`-graded morphism `f : 1_V ⟶ (a ⟶[V] b)`. -/
def vLeftMate {a a' b b' : C} [VExactPairing V a' a] [VExactPairing V b' b]
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) : 𝟙_ V ⟶ (b' ⟶[V] a') :=
  unitComp V (unitTensor V (vCoev V a' a) (eId V b') ≫ eHomCast V (vUnit_tensor V b') rfl)
    (unitComp V (unitTensor V (unitTensor V (eId V a') f) (eId V b'))
      (unitTensor V (eId V a') (vEv V b' b) ≫
        eHomCast V (vTensor_assoc V a' b b').symm (tensor_vUnit V a')))

theorem vRightMate_def {a a' b b' : C} [VExactPairing V a a'] [VExactPairing V b b']
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) : vRightMate V f =
      unitComp V (unitTensor V (eId V b') (vCoev V a a') ≫ eHomCast V (tensor_vUnit V b') rfl)
        (unitComp V (unitTensor V (eId V b') (unitTensor V f (eId V a')))
          (unitTensor V (vEv V b b') (eId V a') ≫
            eHomCast V (vTensor_assoc V b' b a') (vUnit_tensor V a'))) := rfl
theorem vLeftMate_def {a a' b b' : C} [VExactPairing V a' a] [VExactPairing V b' b]
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) : vLeftMate V f =
      unitComp V (unitTensor V (vCoev V a' a) (eId V b') ≫ eHomCast V (vUnit_tensor V b') rfl)
        (unitComp V (unitTensor V (unitTensor V (eId V a') f) (eId V b'))
          (unitTensor V (eId V a') (vEv V b' b) ≫
            eHomCast V (vTensor_assoc V a' b b').symm (tensor_vUnit V a'))) := rfl

private abbrev unitRightDual (a a' : C) (p : VExactPairing V a a') :
    HasRightDual (UnitCat.of V a) :=
  { rightDual := UnitCat.of V a', exact := toUnitExactPairing V a a' p }
private abbrev unitLeftDual (a a' : C) (p : VExactPairing V a' a) :
    HasLeftDual (UnitCat.of V a) :=
  { leftDual := UnitCat.of V a', exact := toUnitExactPairing V a' a p }

private lemma vRightMate_eq_unitCat {a a' b b' : C} (pa : VExactPairing V a a')
    (pb : VExactPairing V b b') (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    vRightMate V f = UnitCat.homTo V (@rightAdjointMate (UnitCat V C) _ _ (.of V a) (.of V b)
      (unitRightDual V a a' pa) (unitRightDual V b b' pb) (UnitCat.homOf V f)) := by
  dsimp only [vRightMate, rightAdjointMate, ExactPairing.coevaluation, ExactPairing.evaluation,
    HasRightDual.rightDual, HasRightDual.exact, unitRightDual, toUnitExactPairing,
    ExactPairing.coevaluation', ExactPairing.evaluation', vCoev, vEv]
  simp only [UnitCat.homTo_comp, UnitCat.homTo_whiskerLeft, UnitCat.homTo_whiskerRight,
    UnitCat.homTo_associator_inv, UnitCat.homTo_leftUnitor_hom, UnitCat.homTo_rightUnitor_inv,
    UnitCat.homTo_homOf, unitComp_eId_cast_right, unitComp_eHomCast_left, unitComp_eId_left,
    Category.assoc, eHomCast_trans, eHomCast_rfl, Category.comp_id]
private lemma vLeftMate_eq_unitCat {a a' b b' : C} (pa : VExactPairing V a' a)
    (pb : VExactPairing V b' b) (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    vLeftMate V f = UnitCat.homTo V (@leftAdjointMate (UnitCat V C) _ _ (.of V a) (.of V b)
      (unitLeftDual V a a' pa) (unitLeftDual V b b' pb) (UnitCat.homOf V f)) := by
  dsimp only [vLeftMate, leftAdjointMate, ExactPairing.coevaluation, ExactPairing.evaluation,
    HasLeftDual.leftDual, HasLeftDual.exact, unitLeftDual, toUnitExactPairing,
    ExactPairing.coevaluation', ExactPairing.evaluation', vCoev, vEv]
  simp only [UnitCat.homTo_comp, UnitCat.homTo_whiskerLeft, UnitCat.homTo_whiskerRight,
    UnitCat.homTo_associator_hom, UnitCat.homTo_rightUnitor_hom, UnitCat.homTo_leftUnitor_inv,
    UnitCat.homTo_homOf, unitComp_eId_cast_right, unitComp_eHomCast_left, unitComp_eId_left,
    Category.assoc, eHomCast_trans, eHomCast_rfl, Category.comp_id]

@[simp] theorem vRightMate_id {a a' : C} [pa : VExactPairing V a a'] :
    vRightMate V (eId V a) = eId V a' := by
  rw [vRightMate_eq_unitCat V pa pa]
  exact congrArg (UnitCat.homTo V) <| @rightAdjointMate_id _ _ _ _ (unitRightDual V a a' pa)
theorem vRightMate_comp {a a' b b' c c' : C} [pa : VExactPairing V a a']
    [pb : VExactPairing V b b'] [pc : VExactPairing V c c']
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (b ⟶[V] c)) :
    vRightMate V (a' := a') (b' := c') (unitComp V f g) = unitComp V
      (vRightMate V (a' := b') (b' := c') g) (vRightMate V (a' := a') (b' := b') f) := by
  rw [vRightMate_eq_unitCat V pa pc, vRightMate_eq_unitCat V pb pc, vRightMate_eq_unitCat V pa pb]
  exact congrArg (UnitCat.homTo V) <| @comp_rightAdjointMate (UnitCat V C) _ _ _ _ _
    (unitRightDual V a a' pa) (unitRightDual V b b' pb) (unitRightDual V c c' pc) _ _
theorem vCoev_comp_vRightMate {a a' b b' : C} [pa : VExactPairing V a a']
    [pb : VExactPairing V b b'] (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    unitComp V (vCoev V b b') (unitTensor V (eId V b) (vRightMate V (a' := a') (b' := b') f)) =
      unitComp V (vCoev V a a') (unitTensor V f (eId V a')) := by
  rw [vRightMate_eq_unitCat V pa pb]
  exact congrArg (UnitCat.homTo V) <| @coevaluation_comp_rightAdjointMate (UnitCat V C) _ _ _ _
    (unitRightDual V a a' pa) (unitRightDual V b b' pb) (UnitCat.homOf V f)
theorem vRightMate_comp_vEv {a a' b b' : C} [pa : VExactPairing V a a']
    [pb : VExactPairing V b b'] (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    unitComp V (unitTensor V (vRightMate V (a' := a') (b' := b') f) (eId V a)) (vEv V a a') =
      unitComp V (unitTensor V (eId V b') f) (vEv V b b') := by
  rw [vRightMate_eq_unitCat V pa pb]
  exact congrArg (UnitCat.homTo V) <| @rightAdjointMate_comp_evaluation (UnitCat V C) _ _ _ _
    (unitRightDual V a a' pa) (unitRightDual V b b' pb) (UnitCat.homOf V f)
@[simp] theorem vLeftMate_id {a a' : C} [pa : VExactPairing V a' a] :
    vLeftMate V (eId V a) = eId V a' := by
  rw [vLeftMate_eq_unitCat V pa pa]
  exact congrArg (UnitCat.homTo V) <| @leftAdjointMate_id _ _ _ _ (unitLeftDual V a a' pa)
theorem vLeftMate_comp {a a' b b' c c' : C} [pa : VExactPairing V a' a]
    [pb : VExactPairing V b' b] [pc : VExactPairing V c' c]
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (b ⟶[V] c)) :
    vLeftMate V (a' := a') (b' := c') (unitComp V f g) = unitComp V
      (vLeftMate V (a' := b') (b' := c') g) (vLeftMate V (a' := a') (b' := b') f) := by
  rw [vLeftMate_eq_unitCat V pa pc, vLeftMate_eq_unitCat V pb pc, vLeftMate_eq_unitCat V pa pb]
  exact congrArg (UnitCat.homTo V) <| @comp_leftAdjointMate (UnitCat V C) _ _ _ _ _
    (unitLeftDual V a a' pa) (unitLeftDual V b b' pb) (unitLeftDual V c c' pc) _ _
theorem vCoev_comp_vLeftMate {a a' b b' : C} [pa : VExactPairing V a' a]
    [pb : VExactPairing V b' b] (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    unitComp V (vCoev V b' b) (unitTensor V (vLeftMate V (a' := a') (b' := b') f) (eId V b)) =
      unitComp V (vCoev V a' a) (unitTensor V (eId V a') f) := by
  rw [vLeftMate_eq_unitCat V pa pb]
  exact congrArg (UnitCat.homTo V) <| @coevaluation_comp_leftAdjointMate (UnitCat V C) _ _ _ _
    (unitLeftDual V a a' pa) (unitLeftDual V b b' pb) (UnitCat.homOf V f)
theorem vLeftMate_comp_vEv {a a' b b' : C} [pa : VExactPairing V a' a]
    [pb : VExactPairing V b' b] (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    unitComp V (unitTensor V (eId V a) (vLeftMate V (a' := a') (b' := b') f)) (vEv V a' a) =
      unitComp V (unitTensor V f (eId V b')) (vEv V b' b) := by
  rw [vLeftMate_eq_unitCat V pa pb]
  exact congrArg (UnitCat.homTo V) <| @leftAdjointMate_comp_evaluation (UnitCat V C) _ _ _ _
    (unitLeftDual V a a' pa) (unitLeftDual V b b' pb) (UnitCat.homOf V f)

/-- Canonical `1_V`-graded isomorphism between two left duals `a₁, a₂` of `b`
(Remark 2.11). -/
def leftDualIso {a₁ a₂ b : C} (p₁ : VExactPairing V a₁ b) (p₂ : VExactPairing V a₂ b) :
    UnitGradedIso V a₁ a₂ where
  hom := @vLeftMate V _ _ _ C _ b a₂ b a₁ p₂ p₁ (eId V b)
  inv := @vLeftMate V _ _ _ C _ b a₁ b a₂ p₁ p₂ (eId V b)
  hom_inv_id := by
    change unitComp V _ _ = _
    rw [← vLeftMate_comp V (pa := p₁) (pb := p₂) (pc := p₁), unitComp_eId_left, vLeftMate_id]
  inv_hom_id := by
    change unitComp V _ _ = _
    rw [← vLeftMate_comp V (pa := p₂) (pb := p₁) (pc := p₂), unitComp_eId_left, vLeftMate_id]

/-- Canonical `1_V`-graded isomorphism between two right preduals `b₁, b₂` of `a`. -/
def rightDualIso {a b₁ b₂ : C} (p₁ : VExactPairing V a b₁) (p₂ : VExactPairing V a b₂) :
    UnitGradedIso V b₁ b₂ where
  hom := @vRightMate V _ _ _ C _ a b₂ a b₁ p₂ p₁ (eId V a)
  inv := @vRightMate V _ _ _ C _ a b₁ a b₂ p₁ p₂ (eId V a)
  hom_inv_id := by
    change unitComp V _ _ = _
    rw [← vRightMate_comp V (pa := p₁) (pb := p₂) (pc := p₁), unitComp_eId_left, vRightMate_id]
  inv_hom_id := by
    change unitComp V _ _ = _
    rw [← vRightMate_comp V (pa := p₂) (pb := p₁) (pc := p₂), unitComp_eId_left, vRightMate_id]

theorem leftDualIso_hom_coev {a₁ a₂ b : C} (p₁ : VExactPairing V a₁ b)
    (p₂ : VExactPairing V a₂ b) :
    unitComp V p₁.coev (unitTensor V (leftDualIso V p₁ p₂).hom (eId V b)) = p₂.coev := by
  simpa [vCoev, leftDualIso] using
    vCoev_comp_vLeftMate V (pa := p₂) (pb := p₁) (a' := a₂) (b' := a₁) (eId V b)
theorem leftDualIso_hom_ev {a₁ a₂ b : C} (p₁ : VExactPairing V a₁ b)
    (p₂ : VExactPairing V a₂ b) :
    unitComp V (unitTensor V (eId V b) (leftDualIso V p₁ p₂).hom) p₂.ev = p₁.ev := by
  simpa [vEv, leftDualIso] using
    vLeftMate_comp_vEv V (pa := p₂) (pb := p₁) (a' := a₂) (b' := a₁) (eId V b)
theorem rightDualIso_hom_coev {a b₁ b₂ : C} (p₁ : VExactPairing V a b₁)
    (p₂ : VExactPairing V a b₂) :
    unitComp V p₁.coev (unitTensor V (eId V a) (rightDualIso V p₁ p₂).hom) = p₂.coev := by
  simpa [vCoev, rightDualIso] using
    vCoev_comp_vRightMate V (pa := p₂) (pb := p₁) (a' := b₂) (b' := b₁) (eId V a)
theorem rightDualIso_hom_ev {a b₁ b₂ : C} (p₁ : VExactPairing V a b₁)
    (p₂ : VExactPairing V a b₂) :
    unitComp V (unitTensor V (rightDualIso V p₁ p₂).hom (eId V a)) p₂.ev = p₁.ev := by
  simpa [vEv, rightDualIso] using
    vRightMate_comp_vEv V (pa := p₂) (pb := p₁) (a' := b₂) (b' := b₁) (eId V a)

theorem leftDualIso_unique_of_coev {a₁ a₂ b : C} (p₁ : VExactPairing V a₁ b)
    (p₂ : VExactPairing V a₂ b) {u : 𝟙_ V ⟶ (a₁ ⟶[V] a₂)}
    (hu : unitComp V p₁.coev (unitTensor V u (eId V b)) = p₂.coev) :
    u = (leftDualIso V p₁ p₂).hom := UnitCat.homTo_inj V <| by
  let ep := toUnitExactPairing V a₁ b p₁
  have h := congrArg (@tensorRightHomEquiv (UnitCat V C) _ _ (𝟙_ _) (.of V a₁) (.of V b)
    (.of V a₂) ep).symm (show (@ExactPairing.coevaluation (UnitCat V C) _ _ (.of V a₁)
      (.of V b) ep ≫ UnitCat.homOf V u ▷ .of V b) = @ExactPairing.coevaluation (UnitCat V C)
      _ _ (.of V a₁) (.of V b) ep ≫ UnitCat.homOf V (leftDualIso V p₁ p₂).hom ▷ .of V b from
      hu.trans (leftDualIso_hom_coev V p₁ p₂).symm)
  simp only [@tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight _ _ _ _ _ _ ep,
    Iso.cancel_iso_hom_left] at h; exact h
theorem leftDualIso_unique_of_ev {a₁ a₂ b : C} (p₁ : VExactPairing V a₁ b)
    (p₂ : VExactPairing V a₂ b) {u : 𝟙_ V ⟶ (a₁ ⟶[V] a₂)}
    (hu : unitComp V (unitTensor V (eId V b) u) p₂.ev = p₁.ev) :
    u = (leftDualIso V p₁ p₂).hom := UnitCat.homTo_inj V <| by
  let d := unitLeftDual V b a₂ p₂
  have h := congrArg (@tensorLeftHomEquiv (UnitCat V C) _ _ (.of V a₁) d.leftDual
    (.of V b) (𝟙_ _) d.exact) (show (.of V b ◁ UnitCat.homOf V u ≫
      @ExactPairing.evaluation (UnitCat V C) _ _ d.leftDual (.of V b) d.exact) =
      .of V b ◁ UnitCat.homOf V (leftDualIso V p₁ p₂).hom ≫
      @ExactPairing.evaluation (UnitCat V C) _ _ d.leftDual (.of V b) d.exact from
      hu.trans (leftDualIso_hom_ev V p₁ p₂).symm)
  simp only [@tensorLeftHomEquiv_whiskerLeft_comp_evaluation _ _ _ _ _ d,
    Iso.cancel_iso_inv_right] at h; exact h
theorem leftDualIso_unique {a₁ a₂ b : C} (p₁ : VExactPairing V a₁ b) (p₂ : VExactPairing V a₂ b)
    (e : UnitGradedIso V a₁ a₂)
    (hcoev : unitComp V p₁.coev (unitTensor V e.hom (eId V b)) = p₂.coev) :
    e = leftDualIso V p₁ p₂ := by
  have hh := leftDualIso_unique_of_coev V p₁ p₂ hcoev
  ext <;> [exact hh; exact IsInverseOf.unique V (leftDualIso V p₁ p₂).hom_isInverseOf_inv
    (hh ▸ e.hom_isInverseOf_inv)]
theorem rightDualIso_unique_of_coev {a b₁ b₂ : C} (p₁ : VExactPairing V a b₁)
    (p₂ : VExactPairing V a b₂) {u : 𝟙_ V ⟶ (b₁ ⟶[V] b₂)}
    (hu : unitComp V p₁.coev (unitTensor V (eId V a) u) = p₂.coev) :
    u = (rightDualIso V p₁ p₂).hom := UnitCat.homTo_inj V <| by
  let ep := toUnitExactPairing V a b₁ p₁
  have h := congrArg (@tensorLeftHomEquiv (UnitCat V C) _ _ (𝟙_ _) (.of V a) (.of V b₁)
    (.of V b₂) ep).symm (show (@ExactPairing.coevaluation (UnitCat V C) _ _ (.of V a)
      (.of V b₁) ep ≫ .of V a ◁ UnitCat.homOf V u) = @ExactPairing.coevaluation (UnitCat V C)
      _ _ (.of V a) (.of V b₁) ep ≫ .of V a ◁ UnitCat.homOf V (rightDualIso V p₁ p₂).hom from
      hu.trans (rightDualIso_hom_coev V p₁ p₂).symm)
  simp only [@tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft _ _ _ _ _ _ ep,
    Iso.cancel_iso_hom_left] at h; exact h
theorem rightDualIso_unique_of_ev {a b₁ b₂ : C} (p₁ : VExactPairing V a b₁)
    (p₂ : VExactPairing V a b₂) {u : 𝟙_ V ⟶ (b₁ ⟶[V] b₂)}
    (hu : unitComp V (unitTensor V u (eId V a)) p₂.ev = p₁.ev) :
    u = (rightDualIso V p₁ p₂).hom := UnitCat.homTo_inj V <| by
  let d := unitRightDual V a b₂ p₂
  have h := congrArg (@tensorRightHomEquiv (UnitCat V C) _ _ (.of V b₁) (.of V a)
    d.rightDual (𝟙_ _) d.exact) (show (UnitCat.homOf V u ▷ .of V a ≫
      @ExactPairing.evaluation (UnitCat V C) _ _ (.of V a) d.rightDual d.exact) =
      UnitCat.homOf V (rightDualIso V p₁ p₂).hom ▷ .of V a ≫
      @ExactPairing.evaluation (UnitCat V C) _ _ (.of V a) d.rightDual d.exact from
      hu.trans (rightDualIso_hom_ev V p₁ p₂).symm)
  simp only [@tensorRightHomEquiv_whiskerRight_comp_evaluation _ _ _ _ _ d,
    Iso.cancel_iso_inv_right] at h; exact h
theorem rightDualIso_unique {a b₁ b₂ : C} (p₁ : VExactPairing V a b₁) (p₂ : VExactPairing V a b₂)
    (e : UnitGradedIso V b₁ b₂)
    (hcoev : unitComp V p₁.coev (unitTensor V (eId V a) e.hom) = p₂.coev) :
    e = rightDualIso V p₁ p₂ := by
  have hh := rightDualIso_unique_of_coev V p₁ p₂ hcoev
  ext <;> [exact hh; exact IsInverseOf.unique V (rightDualIso V p₁ p₂).hom_isInverseOf_inv
    (hh ▸ e.hom_isInverseOf_inv)]

/-- Canonical isomorphism `(1_C)^* ≅ 1_C`. -/
def leftDualUnitIso [LeftRigidVMonoidal V C] :
    UnitGradedIso V (leftDual V (vUnit V C)) (vUnit V C) :=
  leftDualIso V (instVExactPairingLeftDual V (vUnit V C)) (VExactPairing.unit V)
/-- Canonical isomorphism `(a ⊗ b)^* ≅ b^* ⊗ a^*`. -/
def leftDualTensorIso [LeftRigidVMonoidal V C] (a b : C) :
    UnitGradedIso V (leftDual V (vTensor V a b)) (vTensor V (leftDual V b) (leftDual V a)) :=
  leftDualIso V (instVExactPairingLeftDual V (vTensor V a b))
    (VExactPairing.tensor V (instVExactPairingLeftDual V b) (instVExactPairingLeftDual V a))
/-- Canonical isomorphism `(1_C)_* ≅ 1_C`. -/
def rightDualUnitIso [RightRigidVMonoidal V C] :
    UnitGradedIso V (rightDual V (vUnit V C)) (vUnit V C) :=
  rightDualIso V (instVExactPairingRightDual V (vUnit V C)) (VExactPairing.unit V)
/-- Canonical isomorphism `(a ⊗ b)_* ≅ b_* ⊗ a_*`. -/
def rightDualTensorIso [RightRigidVMonoidal V C] (a b : C) :
    UnitGradedIso V (rightDual V (vTensor V a b)) (vTensor V (rightDual V b) (rightDual V a)) :=
  rightDualIso V (instVExactPairingRightDual V (vTensor V a b))
    (VExactPairing.tensor V (instVExactPairingRightDual V a) (instVExactPairingRightDual V b))
end DualMatesAndUniqueness

section FrobeniusReciprocity
variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} [VMonoidalCategory V C]

@[reassoc] private lemma eHomCast_tensorRightHom {a a' d d' z : C} (ha : a = a')
    (hd : d = d') : eHomCast V ha hd ≫ tensorRightHom V a' d' (eId V z) =
      tensorRightHom V a d (eId V z) ≫
        eHomCast V (congrArg (vTensor V · z) ha) (congrArg (vTensor V · z) hd) := by
  subst ha hd; simp
@[reassoc] private lemma eHomCast_tensorLeftHom {a a' d d' z : C} (ha : a = a')
    (hd : d = d') : eHomCast V ha hd ≫ tensorLeftHom V a' d' (eId V z) =
      tensorLeftHom V a d (eId V z) ≫
        eHomCast V (congrArg (vTensor V z) ha) (congrArg (vTensor V z) hd) := by
  subst ha hd; simp

private lemma unitTensor_ev_coev_right (a x y : C) [VExactPairing V x y] :
    unitComp V (unitTensor V (unitTensor V (eId V a) (vCoev V x y)) (eId V x) ≫
        eHomCast V (by simp) (by simp))
      (unitTensor V (eId V (vTensor V a x)) (vEv V x y) ≫
        eHomCast V rfl (tensor_vUnit V (vTensor V a x))) = eId V (vTensor V a x) := by
  have h := congrArg (unitTensor V (eId V a)) (vEv_vCoev V x y)
  rwa [unitTensor_eId, ← unitComp_eId_left V (eId V a), ← unitTensor_unitComp_interchange,
    unitTensor_eHomCast_right, unitTensor_eHomCast_right, ← unitTensor_assoc, ← unitTensor_assoc,
    unitTensor_eId, Category.assoc, Category.assoc, eHomCast_trans, eHomCast_trans,
    unitComp_eHomCast_mid] at h
private lemma unitTensor_coev_ev_right (c x y : C) [VExactPairing V x y] :
    unitComp V (unitTensor V (eId V (vTensor V c y)) (vCoev V x y) ≫
        eHomCast V (tensor_vUnit V (vTensor V c y)) rfl)
      (unitTensor V (unitTensor V (eId V c) (vEv V x y)) (eId V y) ≫
        eHomCast V (by simp) (by simp)) = eId V (vTensor V c y) := by
  have h := congrArg (unitTensor V (eId V c)) (vCoev_vEv V x y)
  rw [unitTensor_eId, ← unitComp_eId_left V (eId V c), ← unitTensor_unitComp_interchange,
    unitTensor_eHomCast_right, unitTensor_eHomCast_right, ← unitTensor_assoc, ← unitTensor_assoc,
    unitTensor_eId, Category.assoc, Category.assoc, eHomCast_trans, eHomCast_trans,
    unitComp_eHomCast_mid] at h; rwa [unitComp_eHomCast_mid]
private lemma unitTensor_coev_ev_left (b x y : C) [VExactPairing V x y] :
    unitComp V (unitTensor V (eId V y) (unitTensor V (vCoev V x y) (eId V b)) ≫
        eHomCast V (by simp) (by simp))
      (unitTensor V (vEv V x y) (eId V (vTensor V y b)) ≫
        eHomCast V rfl (vUnit_tensor V (vTensor V y b))) = eId V (vTensor V y b) := by
  have h := congrArg (unitTensor V · (eId V b)) (vCoev_vEv V x y)
  rwa [unitTensor_eId, ← unitComp_eId_left V (eId V b), ← unitTensor_unitComp_interchange,
    unitTensor_eHomCast_left, unitTensor_eHomCast_left, unitTensor_assoc', unitTensor_assoc',
    unitTensor_eId, Category.assoc, Category.assoc, eHomCast_trans, eHomCast_trans,
    unitComp_eHomCast_mid] at h
private lemma unitTensor_ev_coev_left (c x y : C) [VExactPairing V x y] :
    unitComp V (unitTensor V (vCoev V x y) (eId V (vTensor V x c)) ≫
        eHomCast V (vUnit_tensor V (vTensor V x c)) rfl)
      (unitTensor V (eId V x) (unitTensor V (vEv V x y) (eId V c)) ≫
        eHomCast V (by simp) (by simp)) = eId V (vTensor V x c) := by
  have h := congrArg (unitTensor V · (eId V c)) (vEv_vCoev V x y)
  rw [unitTensor_eId, ← unitComp_eId_left V (eId V c), ← unitTensor_unitComp_interchange,
    unitTensor_eHomCast_left, unitTensor_eHomCast_left, unitTensor_assoc', unitTensor_assoc',
    unitTensor_eId, Category.assoc, Category.assoc, eHomCast_trans, eHomCast_trans,
    unitComp_eHomCast_mid] at h; rwa [unitComp_eHomCast_mid]

/-- Frobenius reciprocity isomorphism `(a ⊗ x ⟶[V] c) ≅ (a ⟶[V] c ⊗ y)` in `V` for any
exact pairing `VExactPairing V x y` (`enriched.tex:1594-1597`). -/
def vTensorRightHomIso (a c x y : C) [VExactPairing V x y] :
    (vTensor V a x ⟶[V] c) ≅ (a ⟶[V] vTensor V c y) where
  hom := tensorRightHom V (vTensor V a x) c (eId V y) ≫ eHomCast V (vTensor_assoc V a x y) rfl ≫
    preCompHom V (vTensor V c y)
      (unitTensor V (eId V a) (vCoev V x y) ≫ eHomCast V (tensor_vUnit V a) rfl)
  inv := tensorRightHom V a (vTensor V c y) (eId V x) ≫ eHomCast V rfl (vTensor_assoc V c y x) ≫
    postCompHom V (vTensor V a x)
      (unitTensor V (eId V c) (vEv V x y) ≫ eHomCast V rfl (tensor_vUnit V c))
  hom_inv_id := by
    simp only [Category.assoc]
    rw [preCompHom_tensorRightHom_assoc, eHomCast_tensorRightHom_assoc, eHomCast_preCompHom_assoc,
      eHomCast_rfl, Category.id_comp, ← preCompHom_eHomCast_assoc V rfl
        (vTensor_assoc V (vTensor V a x) y x) (vTensor_assoc V c y x),
      tensorRightHom_eId_comp_assoc, preCompHom_postCompHom, postCompHom_eHomCast_cod_assoc,
      Category.assoc, ← Category.assoc (tensorRightHom V _ _ (eId V (vTensor V y x))),
      ← tensorRightHom_eq_postComp, tensorRightHom_eq_preComp, tensorRightHom_eId_vUnit,
      Category.assoc, eHomCast_preCompHom_assoc, eHomCast_trans_assoc, eHomCast_rfl,
      Category.id_comp, preCompHom_comp, unitTensor_eHomCast_left]
    simp only [Category.assoc, eHomCast_trans, unitTensor_ev_coev_right, preCompHom_eId]
  inv_hom_id := by
    simp only [Category.assoc]
    rw [postCompHom_tensorRightHom_assoc, eHomCast_tensorRightHom_assoc, eHomCast_postCompHom_assoc,
      eHomCast_rfl, Category.id_comp, ← postCompHom_eHomCast_assoc V (vTensor_assoc V a x y)
        (vTensor_assoc V (vTensor V c y) x y) rfl, tensorRightHom_eId_comp_assoc,
      ← preCompHom_postCompHom, preCompHom_eHomCast_dom_assoc, Category.assoc,
      ← Category.assoc (tensorRightHom V _ _ (eId V (vTensor V x y))),
      ← tensorRightHom_eq_preComp, tensorRightHom_eq_postComp, tensorRightHom_eId_vUnit,
      Category.assoc, eHomCast_postCompHom_assoc, eHomCast_trans_assoc, eHomCast_rfl,
      Category.id_comp, postCompHom_comp, unitTensor_eHomCast_left]
    simp only [Category.assoc, eHomCast_trans, unitTensor_coev_ev_right, postCompHom_eId]

/-- Frobenius reciprocity isomorphism `(y ⊗ b ⟶[V] c) ≅ (b ⟶[V] x ⊗ c)` in `V` for any
exact pairing `VExactPairing V x y` (`enriched.tex:1594-1597`). -/
def vTensorLeftHomIso (x y b c : C) [VExactPairing V x y] :
    (vTensor V y b ⟶[V] c) ≅ (b ⟶[V] vTensor V x c) where
  hom := tensorLeftHom V (vTensor V y b) c (eId V x) ≫
    eHomCast V (vTensor_assoc V x y b).symm rfl ≫ preCompHom V (vTensor V x c)
      (unitTensor V (vCoev V x y) (eId V b) ≫ eHomCast V (vUnit_tensor V b) rfl)
  inv := tensorLeftHom V b (vTensor V x c) (eId V y) ≫
    eHomCast V rfl (vTensor_assoc V y x c).symm ≫ postCompHom V (vTensor V y b)
      (unitTensor V (vEv V x y) (eId V c) ≫ eHomCast V rfl (vUnit_tensor V c))
  hom_inv_id := by
    simp only [Category.assoc]
    rw [preCompHom_tensorLeftHom_assoc, eHomCast_tensorLeftHom_assoc, eHomCast_preCompHom_assoc,
      eHomCast_rfl, Category.id_comp, ← preCompHom_eHomCast_assoc V rfl
        (vTensor_assoc V y x (vTensor V y b)).symm (vTensor_assoc V y x c).symm,
      tensorLeftHom_eId_comp_assoc, preCompHom_postCompHom, postCompHom_eHomCast_cod_assoc,
      Category.assoc, ← Category.assoc (tensorLeftHom V _ _ (eId V (vTensor V y x))),
      ← tensorLeftHom_eq_postComp, tensorLeftHom_eq_preComp, tensorLeftHom_eId_vUnit,
      Category.assoc, eHomCast_preCompHom_assoc, eHomCast_trans_assoc, eHomCast_rfl,
      Category.id_comp, preCompHom_comp, unitTensor_eHomCast_right]
    simp only [Category.assoc, eHomCast_trans, unitTensor_coev_ev_left, preCompHom_eId]
  inv_hom_id := by
    simp only [Category.assoc]
    rw [postCompHom_tensorLeftHom_assoc, eHomCast_tensorLeftHom_assoc, eHomCast_postCompHom_assoc,
      eHomCast_rfl, Category.id_comp, ← postCompHom_eHomCast_assoc V (vTensor_assoc V x y b).symm
        (vTensor_assoc V x y (vTensor V x c)).symm rfl, tensorLeftHom_eId_comp_assoc,
      ← preCompHom_postCompHom, preCompHom_eHomCast_dom_assoc, Category.assoc,
      ← Category.assoc (tensorLeftHom V _ _ (eId V (vTensor V x y))),
      ← tensorLeftHom_eq_preComp, tensorLeftHom_eq_postComp, tensorLeftHom_eId_vUnit,
      Category.assoc, eHomCast_postCompHom_assoc, eHomCast_trans_assoc, eHomCast_rfl,
      Category.id_comp, postCompHom_comp, unitTensor_eHomCast_right]
    simp only [Category.assoc, eHomCast_trans, unitTensor_ev_coev_left, postCompHom_eId]

/-- Frobenius reciprocity for right preduals: `(a ⊗ b ⟶[V] c) ≅ (a ⟶[V] c ⊗ b_*)`. -/
def vTensorRightDualHomIso [RightRigidVMonoidal V C] (a b c : C) :
    (vTensor V a b ⟶[V] c) ≅ (a ⟶[V] vTensor V c (rightDual V b)) :=
  vTensorRightHomIso V a c b (rightDual V b)
/-- Frobenius reciprocity for left duals: `(a ⊗ b ⟶[V] c) ≅ (b ⟶[V] a^* ⊗ c)`. -/
def vTensorLeftDualHomIso [LeftRigidVMonoidal V C] (a b c : C) :
    (vTensor V a b ⟶[V] c) ≅ (b ⟶[V] vTensor V (leftDual V a) c) :=
  vTensorLeftHomIso V (leftDual V a) a b c

theorem vTensorRightHomIso_hom (a c x y : C) [VExactPairing V x y] :
    (vTensorRightHomIso V a c x y).hom =
      tensorRightHom V (vTensor V a x) c (eId V y) ≫ eHomCast V (vTensor_assoc V a x y) rfl ≫
        preCompHom V (vTensor V c y)
          (unitTensor V (eId V a) (vCoev V x y) ≫ eHomCast V (tensor_vUnit V a) rfl) := rfl
theorem vTensorRightHomIso_inv (a c x y : C) [VExactPairing V x y] :
    (vTensorRightHomIso V a c x y).inv =
      tensorRightHom V a (vTensor V c y) (eId V x) ≫ eHomCast V rfl (vTensor_assoc V c y x) ≫
        postCompHom V (vTensor V a x)
          (unitTensor V (eId V c) (vEv V x y) ≫ eHomCast V rfl (tensor_vUnit V c)) := rfl
theorem vTensorLeftHomIso_hom (x y b c : C) [VExactPairing V x y] :
    (vTensorLeftHomIso V x y b c).hom =
      tensorLeftHom V (vTensor V y b) c (eId V x) ≫
        eHomCast V (vTensor_assoc V x y b).symm rfl ≫
        preCompHom V (vTensor V x c)
          (unitTensor V (vCoev V x y) (eId V b) ≫ eHomCast V (vUnit_tensor V b) rfl) := rfl
theorem vTensorLeftHomIso_inv (x y b c : C) [VExactPairing V x y] :
    (vTensorLeftHomIso V x y b c).inv =
      tensorLeftHom V b (vTensor V x c) (eId V y) ≫
        eHomCast V rfl (vTensor_assoc V y x c).symm ≫
        postCompHom V (vTensor V y b)
          (unitTensor V (vEv V x y) (eId V c) ≫ eHomCast V rfl (vUnit_tensor V c)) := rfl
theorem vTensorRightDualHomIso_def [RightRigidVMonoidal V C] (a b c : C) :
    vTensorRightDualHomIso V a b c = vTensorRightHomIso V a c b (rightDual V b) := rfl
theorem vTensorRightDualHomIso_hom [RightRigidVMonoidal V C] (a b c : C) :
    (vTensorRightDualHomIso V a b c).hom =
      (vTensorRightHomIso V a c b (rightDual V b)).hom := rfl
theorem vTensorRightDualHomIso_inv [RightRigidVMonoidal V C] (a b c : C) :
    (vTensorRightDualHomIso V a b c).inv =
      (vTensorRightHomIso V a c b (rightDual V b)).inv := rfl
theorem vTensorLeftDualHomIso_def [LeftRigidVMonoidal V C] (a b c : C) :
    vTensorLeftDualHomIso V a b c = vTensorLeftHomIso V (leftDual V a) a b c := rfl
theorem vTensorLeftDualHomIso_hom [LeftRigidVMonoidal V C] (a b c : C) :
    (vTensorLeftDualHomIso V a b c).hom =
      (vTensorLeftHomIso V (leftDual V a) a b c).hom := rfl
theorem vTensorLeftDualHomIso_inv [LeftRigidVMonoidal V C] (a b c : C) :
    (vTensorLeftDualHomIso V a b c).inv =
      (vTensorLeftHomIso V (leftDual V a) a b c).inv := rfl

theorem vTensorRightHomIso_natural_left {a' a : C} (c x y : C) [VExactPairing V x y]
    (f : 𝟙_ V ⟶ (a' ⟶[V] a)) :
    preCompHom V c (unitTensor V f (eId V x)) ≫ (vTensorRightHomIso V a' c x y).hom =
      (vTensorRightHomIso V a c x y).hom ≫ preCompHom V (vTensor V c y) f := by
  dsimp [vTensorRightHomIso]; simp only [Category.assoc]
  rw [preCompHom_tensorRightHom_assoc, eHomCast_preCompHom_assoc, eHomCast_preCompHom,
    eHomCast_rfl, eHomCast_rfl, Category.id_comp, Category.comp_id, preCompHom_comp,
    preCompHom_comp]; congr 2; simp only [Category.assoc, eHomCast_trans]
  rw [unitComp_eHomCast_left, unitTensor_assoc', unitTensor_eId]
  conv_rhs => rw [← unitTensor_eId_vUnit_right V f, unitComp_eHomCast_left]
  simp only [Category.assoc, eHomCast_trans, unitComp_eHomCast_right,
    unitTensor_unitComp_interchange, unitComp_eId_right, unitComp_eId_left]
theorem vTensorRightHomIso_natural_right (a : C) {c c' : C} (x y : C) [VExactPairing V x y]
    (g : 𝟙_ V ⟶ (c ⟶[V] c')) :
    postCompHom V (vTensor V a x) g ≫ (vTensorRightHomIso V a c' x y).hom =
      (vTensorRightHomIso V a c x y).hom ≫ postCompHom V a (unitTensor V g (eId V y)) := by
  dsimp [vTensorRightHomIso]; simp only [Category.assoc]
  rw [postCompHom_tensorRightHom_assoc, ← eHomCast_dom_postCompHom_assoc, ← preCompHom_postCompHom]
theorem vTensorRightHomIso_natural_mid (a c : C) {x' x y' y : C}
    [px : VExactPairing V x y] [px' : VExactPairing V x' y'] (h : 𝟙_ V ⟶ (x' ⟶[V] x)) :
    preCompHom V c (unitTensor V (eId V a) h) ≫ (vTensorRightHomIso V a c x' y').hom =
      (vTensorRightHomIso V a c x y).hom ≫
        postCompHom V a (unitTensor V (eId V c) (vRightMate V (a' := y') (b' := y) h)) := by
  dsimp [vTensorRightHomIso]; simp only [Category.assoc]
  rw [preCompHom_tensorRightHom_assoc, eHomCast_preCompHom, eHomCast_rfl, Category.comp_id,
    preCompHom_comp]
  slice_rhs 3 4 => rw [preCompHom_postCompHom]
  slice_rhs 2 3 => rw [eHomCast_dom_postCompHom]
  slice_rhs 1 2 => rw [← tensorRightHom_eq_postComp, tensorRightHom_eq_preComp]
  simp only [Category.assoc]; rw [eHomCast_preCompHom, eHomCast_rfl, Category.comp_id,
    preCompHom_comp]; congr 2; simp only [Category.assoc, eHomCast_trans]
  rw [unitComp_eHomCast_left, unitComp_eHomCast_left, unitTensor_assoc']
  conv_rhs => rw [← unitTensor_eId V a x, unitTensor_assoc']
  simp only [Category.assoc, eHomCast_trans, unitComp_eHomCast_right,
    unitTensor_unitComp_interchange, unitComp_eId_left, vCoev_comp_vRightMate V h]
theorem vTensorLeftHomIso_natural_right (x y : C) {b' b : C} (c : C) [VExactPairing V x y]
    (f : 𝟙_ V ⟶ (b' ⟶[V] b)) :
    preCompHom V c (unitTensor V (eId V y) f) ≫ (vTensorLeftHomIso V x y b' c).hom =
      (vTensorLeftHomIso V x y b c).hom ≫ preCompHom V (vTensor V x c) f := by
  dsimp [vTensorLeftHomIso]; simp only [Category.assoc]
  rw [preCompHom_tensorLeftHom_assoc, eHomCast_preCompHom_assoc, eHomCast_preCompHom,
    eHomCast_rfl, eHomCast_rfl, Category.id_comp, Category.comp_id, preCompHom_comp,
    preCompHom_comp]; congr 2; simp only [Category.assoc, eHomCast_trans]
  rw [unitComp_eHomCast_left, ← unitTensor_assoc, unitTensor_eId]
  conv_rhs => rw [← unitTensor_eId_vUnit_left V f, unitComp_eHomCast_left]
  simp only [Category.assoc, eHomCast_trans, unitComp_eHomCast_right,
    unitTensor_unitComp_interchange, unitComp_eId_right, unitComp_eId_left]
theorem vTensorLeftHomIso_natural_cod (x y b : C) {c c' : C} [VExactPairing V x y]
    (g : 𝟙_ V ⟶ (c ⟶[V] c')) :
    postCompHom V (vTensor V y b) g ≫ (vTensorLeftHomIso V x y b c').hom =
      (vTensorLeftHomIso V x y b c).hom ≫ postCompHom V b (unitTensor V (eId V x) g) := by
  dsimp [vTensorLeftHomIso]; simp only [Category.assoc]
  rw [postCompHom_tensorLeftHom_assoc, ← eHomCast_dom_postCompHom_assoc, ← preCompHom_postCompHom]
theorem vTensorLeftHomIso_natural_mid {x' x y' y : C} (b c : C)
    [py : VExactPairing V x y] [py' : VExactPairing V x' y'] (h : 𝟙_ V ⟶ (y' ⟶[V] y)) :
    preCompHom V c (unitTensor V h (eId V b)) ≫ (vTensorLeftHomIso V x' y' b c).hom =
      (vTensorLeftHomIso V x y b c).hom ≫
        postCompHom V b (unitTensor V (vLeftMate V (a' := x') (b' := x) h) (eId V c)) := by
  dsimp [vTensorLeftHomIso]; simp only [Category.assoc]
  rw [preCompHom_tensorLeftHom_assoc, eHomCast_preCompHom, eHomCast_rfl, Category.comp_id,
    preCompHom_comp]
  slice_rhs 3 4 => rw [preCompHom_postCompHom]
  slice_rhs 2 3 => rw [eHomCast_dom_postCompHom]
  slice_rhs 1 2 => rw [← tensorLeftHom_eq_postComp, tensorLeftHom_eq_preComp]
  simp only [Category.assoc]; rw [eHomCast_preCompHom, eHomCast_rfl, Category.comp_id,
    preCompHom_comp]; congr 2; simp only [Category.assoc, eHomCast_trans]
  rw [unitComp_eHomCast_left, unitComp_eHomCast_left, ← unitTensor_assoc]
  conv_rhs => rw [← unitTensor_eId V y b, ← unitTensor_assoc]
  simp only [Category.assoc, eHomCast_trans, unitComp_eHomCast_right,
    unitTensor_unitComp_interchange, unitComp_eId_right, vCoev_comp_vLeftMate V h]
end FrobeniusReciprocity
end Papers.arxiv_1701_00567
