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

public import Mathlib.CategoryTheory.Monoidal.Center
public import TauCeti.CategoryTheory.Monoidal.Center.Rigid
public import Papers.arxiv_1701_00567.OplaxBraided
public import Papers.arxiv_1701_00567.UnderlyingCategory
public import Papers.arxiv_1701_00567.ComputingMates

import Papers.arxiv_1701_00567.StrictMonoidal

/-!
# Section 5: Braided Oplax Monoidal Functors from Enriched Monoidal Categories

Formalizes Section 5 (`enriched.tex:2026-2698`) of Morrison and Penneys (`arXiv:1701.00567v1`)
under standard Lean axioms.

Given a rigid $\mathcal{V}$-monoidal category $\mathcal{C}$ such that the categorified trace
$\mathrm{Tr}_{\mathcal{V}} : \mathcal{C}^{\mathcal{V}} \to \mathcal{V}$ admits a left adjoint
$\mathcal{F} : \mathcal{V} \to \mathcal{C}^{\mathcal{V}}$, we construct half-braidings
`halfBraidingHom` on $\mathcal{F}(v)$, lift $\mathcal{F}$ to an oplax monoidal functor into the
Drinfeld center, equip the reversed-braiding wrapper `RevCenter` with `MonoidalCategory`,
`BraidedCategory` (`reverseBraiding`), and `RigidCategory`, compute the mate of the enriched
tensor product (Proposition 5.3), and prove `(oplaxCenterLift adj).OplaxBraided`
(Proposition 5.4).

## Main declarations

- `Papers.arxiv_1701_00567.halfBraidingMate`,
  `Papers.arxiv_1701_00567.halfBraidingHom`: the half-braiding morphisms
  $e_{c, \mathcal{F}(v)} : c \otimes \mathcal{F}(v) \to \mathcal{F}(v) \otimes c$
  (Equation (5.1)).
- `Papers.arxiv_1701_00567.halfBraidingHom_vUnit`,
  `Papers.arxiv_1701_00567.halfBraidingHom_naturality_obj`,
  `Papers.arxiv_1701_00567.halfBraidingHom_tensor`,
  `Papers.arxiv_1701_00567.halfBraidingHom_naturality_V`,
  `Papers.arxiv_1701_00567.halfBraidingIso`: Lemma 5.2.
- `Papers.arxiv_1701_00567.centerLift`, `Papers.arxiv_1701_00567.RevCenter`,
  `Papers.arxiv_1701_00567.oplaxCenterLift`: lifting $\mathcal{F}$ to
  `Center (ForgetEnrichment V C)` and `RevCenter (ForgetEnrichment V C)`.
- `Papers.arxiv_1701_00567.homAdjunction_homEquiv_symm_eTensorHom`: Proposition 5.3.
- `Papers.arxiv_1701_00567.halfBraiding_braided_compat`,
  `Papers.arxiv_1701_00567.instOplaxBraidedCenterLift`: Proposition 5.4.

## Source correspondence

- `enriched.tex`, Section 5 (`lines 2026–2698`,
  `arXiv:1701.00567v1`).
-/

public section

namespace Papers.arxiv_1701_00567

open CategoryTheory MonoidalCategory BraidedCategory ForgetEnrichment

universe w v u₁ u₂ v₂

section HalfBraidingDef

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} [VMonoidalCategory V C] {F : V ⥤ ForgetEnrichment V C}

/-- The mate (Equation (5.1), `enriched.tex:2041-2045`) defining the half-braiding
$e_{c, \mathcal{F}(v)} : c \otimes \mathcal{F}(v) \to \mathcal{F}(v) \otimes c$ under
`homAdjunction adj c`. -/
def halfBraidingMate (adj : F ⊣ traceFunctor V C) (c : C) (v : V) :
    v ⟶ (c ⟶[V] vTensor V (ForgetEnrichment.to V (F.obj v)) c) :=
  (ρ_ v).inv ≫ ((adj.unit.app v : v ⟶ (vUnit V C ⟶[V] ForgetEnrichment.to V (F.obj v))) ⊗ₘ
    eId V c) ≫ eTensorHom V (vUnit V C) c (ForgetEnrichment.to V (F.obj v)) c ≫
    eHomCast V (vUnit_tensor V c) rfl

theorem halfBraidingMate_def (adj : F ⊣ traceFunctor V C) (c : C) (v : V) :
    halfBraidingMate adj c v =
      (ρ_ v).inv ≫ ((adj.unit.app v : v ⟶ (vUnit V C ⟶[V] ForgetEnrichment.to V (F.obj v))) ⊗ₘ
        eId V c) ≫ eTensorHom V (vUnit V C) c (ForgetEnrichment.to V (F.obj v)) c ≫
        eHomCast V (vUnit_tensor V c) rfl := by rfl

private def traceUnit (adj : F ⊣ traceFunctor V C) (v : V) :
    v ⟶ (vUnit V C ⟶[V] ForgetEnrichment.to V (F.obj v)) := adj.unit.app v

private lemma halfBraidingMate_eq_traceUnit (adj : F ⊣ traceFunctor V C) (c : C) (v : V) :
    halfBraidingMate adj c v =
      (ρ_ v).inv ≫ (traceUnit adj v ⊗ₘ eId V c) ≫
        eTensorHom V (vUnit V C) c (ForgetEnrichment.to V (F.obj v)) c ≫
        eHomCast V (vUnit_tensor V c) rfl := rfl

private lemma halfBraidingMate_eq_tensorRightHom (adj : F ⊣ traceFunctor V C) (c : C) (v : V) :
    halfBraidingMate adj c v = traceUnit adj v ≫
      tensorRightHom V (vUnit V C) (ForgetEnrichment.to V (F.obj v)) (eId V c) ≫
      eHomCast V (vUnit_tensor V c) rfl := by
  rw [halfBraidingMate_eq_traceUnit, tensorRightHom_def]; symm
  (slice_lhs 1 2 => rw [rightUnitor_inv_naturality]); simp only [Category.assoc]
  (slice_lhs 2 3 => rw [← tensorHom_def]); simp only [Category.assoc]

section LeftRigid

variable [LeftRigidVMonoidal V C]

/-- The half-braiding morphism $e_{c, \mathcal{F}(v)} : c \otimes \mathcal{F}(v) \to
\mathcal{F}(v) \otimes c$ (Equation (5.1), `enriched.tex:2039-2046`), defined as the
inverse mate of `halfBraidingMate adj c v` under `homAdjunction adj c`. -/
def halfBraidingHom (adj : F ⊣ traceFunctor V C) (c : C) (v : V) :
    ForgetEnrichment.of V c ⊗ F.obj v ⟶ F.obj v ⊗ ForgetEnrichment.of V c :=
  ((homAdjunction adj c).homEquiv v (F.obj v ⊗ ForgetEnrichment.of V c)).symm
    (halfBraidingMate adj c v)

theorem halfBraidingHom_def (adj : F ⊣ traceFunctor V C) (c : C) (v : V) :
    halfBraidingHom adj c v =
      ((homAdjunction adj c).homEquiv v (F.obj v ⊗ ForgetEnrichment.of V c)).symm
        (halfBraidingMate adj c v) := by rfl

theorem homAdjunction_homEquiv_halfBraidingHom (adj : F ⊣ traceFunctor V C) (c : C) (v : V) :
    (homAdjunction adj c).homEquiv v (F.obj v ⊗ ForgetEnrichment.of V c)
        (halfBraidingHom adj c v) = halfBraidingMate adj c v := by
  rw [halfBraidingHom_def]; exact ((homAdjunction adj c).homEquiv _ _).apply_symm_apply _

end LeftRigid

end HalfBraidingDef

section HalfBraidings

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} [VMonoidalCategory V C] {F : V ⥤ ForgetEnrichment V C}

private lemma homTo_comp_unitComp_local {X Y Z : ForgetEnrichment V C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    homTo V (f ≫ g) = unitComp V (homTo V f) (homTo V g) := by
  rw [ForgetEnrichment.homTo_comp, unitComp_def, Category.assoc]
private lemma homTo_eqToHom_local {X Y : ForgetEnrichment V C} (h : X = Y) :
    homTo V (eqToHom h) = eId V (ForgetEnrichment.to V X) ≫
      eHomCast V rfl (congrArg (ForgetEnrichment.to V) h) := by subst h; simp
private lemma postCompHom_eId_eHomCast_local (u : C) {x y : C} (h : x = y) :
    postCompHom V u (eId V x ≫ eHomCast V rfl h) = eHomCast V rfl h := by subst h; simp
private lemma eHomCast_dom_postCompHom_local {x x' a b : C} (hx : x = x')
    (g : 𝟙_ V ⟶ (a ⟶[V] b)) :
    eHomCast V hx rfl ≫ postCompHom V x' g = postCompHom V x g ≫ eHomCast V hx rfl := by
  subst hx; simp
private lemma preCompHom_eHomCast_local {a a' b b' y y' : C} (ha : a = a') (hb : b = b')
    (hy : y = y') (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    eHomCast V hb hy ≫ preCompHom V y' (f ≫ eHomCast V ha hb) =
      preCompHom V y f ≫ eHomCast V ha hy := by subst ha hb hy; simp
private lemma preCompHom_eHomCast_cancel_local {a a' b b' y : C} (ha : a = a') (hb : b = b')
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    preCompHom V y (f ≫ eHomCast V ha hb) ≫ eHomCast V ha.symm rfl =
      eHomCast V hb.symm rfl ≫ preCompHom V y f := by subst ha hb; simp
private lemma tensorRightHom_eq_preComp_local (a b : C) {u w : C} (g : 𝟙_ V ⟶ (u ⟶[V] w)) :
    tensorRightHom V a b g = tensorRightHom V a b (eId V w) ≫
      preCompHom V (vTensor V b w) (unitTensor V (eId V a) g) := by
  simpa only [preCompHom_eId, Category.id_comp, unitTensor_eId] using
    preCompHom_tensorRightHom V b (eId V a) g
private lemma tensorLeftHom_eq_preComp_local (a b : C) {u w : C} (g : 𝟙_ V ⟶ (u ⟶[V] w)) :
    tensorLeftHom V a b g = tensorLeftHom V a b (eId V w) ≫
      preCompHom V (vTensor V w b) (unitTensor V g (eId V a)) := by
  simpa only [preCompHom_eId, Category.id_comp, unitTensor_eId] using
    preCompHom_tensorLeftHom V b (eId V a) g
private lemma eHomCast_tensorLeftHom_local {a a' d d' z : C} (ha : a = a') (hd : d = d') :
    eHomCast V ha hd ≫ tensorLeftHom V a' d' (eId V z) = tensorLeftHom V a d (eId V z) ≫
      eHomCast V (congrArg (vTensor V z) ha) (congrArg (vTensor V z) hd) := by subst ha hd; simp
private lemma eHomCast_tensorRightHom_local {a a' d d' z : C} (ha : a = a') (hd : d = d') :
    eHomCast V ha hd ≫ tensorRightHom V a' d' (eId V z) = tensorRightHom V a d (eId V z) ≫
      eHomCast V (congrArg (vTensor V · z) ha) (congrArg (vTensor V · z) hd) := by
  subst ha hd; simp
private lemma e_tensor_assoc_hom_symm_local (a b c d e f : C) :
    (eTensorHom V a b d e ▷ (c ⟶[V] f)) ≫ eTensorHom V (vTensor V a b) c (vTensor V d e) f =
      (α_ (a ⟶[V] d) (b ⟶[V] e) (c ⟶[V] f)).hom ≫ ((a ⟶[V] d) ◁ eTensorHom V b c e f) ≫
        eTensorHom V a (vTensor V b c) d (vTensor V e f) ≫
        eHomCast V (vTensor_assoc V a b c).symm (vTensor_assoc V d e f).symm := by
  have h := congrArg (· ≫ eHomCast V (vTensor_assoc V a b c).symm (vTensor_assoc V d e f).symm)
    (e_tensor_assoc_hom V a b c d e f)
  simpa only [Category.assoc, eHomCast_trans, eHomCast_rfl, Category.comp_id] using h
private lemma e_tensor_assoc_inv_local (a b c d e f : C) :
    (α_ (a ⟶[V] d) (b ⟶[V] e) (c ⟶[V] f)).inv ≫ (eTensorHom V a b d e ▷ (c ⟶[V] f)) ≫
        eTensorHom V (vTensor V a b) c (vTensor V d e) f ≫
        eHomCast V (vTensor_assoc V a b c) (vTensor_assoc V d e f) =
      ((a ⟶[V] d) ◁ eTensorHom V b c e f) ≫ eTensorHom V a (vTensor V b c) d (vTensor V e f) :=
  by rw [e_tensor_assoc_hom, Iso.inv_hom_id_assoc]

private lemma tensorLeftHom_eId_comp_local (a b c d : C) :
    tensorLeftHom V c d (eId V b) ≫ tensorLeftHom V (vTensor V b c) (vTensor V b d) (eId V a) ≫
        eHomCast V (vTensor_assoc V a b c).symm (vTensor_assoc V a b d).symm =
      tensorLeftHom V c d (eId V (vTensor V a b)) := by
  have h : tensorLeftHom V c d (eId V b) ≫
      tensorLeftHom V (vTensor V b c) (vTensor V b d) (eId V a) = tensorLeftHom V c d
      (eId V (vTensor V a b)) ≫ eHomCast V (vTensor_assoc V a b c) (vTensor_assoc V a b d) := by
    simp only [tensorLeftHom_def, Category.assoc]
    (slice_lhs 3 5 => rw [leftUnitor_inv_naturality_assoc, whisker_exchange])
    (slice_lhs 5 5 => rw [← Category.id_comp ((a ⟶[V] a) ◁ eTensorHom V b c b d),
      ← Iso.inv_hom_id (α_ (a ⟶[V] a) (b ⟶[V] b) (c ⟶[V] d))])
    simp only [Category.assoc]; (slice_lhs 6 8 => rw [← e_tensor_assoc_hom])
    rw [← e_tensor_id V a b]; simp only [comp_whiskerRight, ← Category.assoc]
    congr 1; simp only [Category.assoc]; rw [tensorHom_def', comp_whiskerRight_assoc]; monoidal
  rw [← Category.assoc, h, Category.assoc, eHomCast_symm, Category.comp_id]
private lemma tensorRightHom_eId_comp_local (a b c d : C) :
    tensorRightHom V c d (eId V a) ≫ tensorRightHom V (vTensor V c a) (vTensor V d a) (eId V b) ≫
        eHomCast V (vTensor_assoc V c a b) (vTensor_assoc V d a b) =
      tensorRightHom V c d (eId V (vTensor V a b)) := by
  simp only [tensorRightHom_def, Category.assoc]
  slice_lhs 3 7 =>
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, e_tensor_assoc_hom]
  rw [← e_tensor_id V a b]; simp only [MonoidalCategory.whiskerLeft_comp, ← Category.assoc]
  congr 1; simp only [Category.assoc]
  rw [tensorHom_def, MonoidalCategory.whiskerLeft_comp_assoc]; monoidal
private lemma tensorLeftHom_tensorRightHom_comm_local (a b c d : C) :
    tensorLeftHom V c d (eId V a) ≫
        tensorRightHom V (vTensor V a c) (vTensor V a d) (eId V b) ≫
        eHomCast V (vTensor_assoc V a c b) (vTensor_assoc V a d b) =
      tensorRightHom V c d (eId V b) ≫
        tensorLeftHom V (vTensor V c b) (vTensor V d b) (eId V a) := by
  simp only [tensorLeftHom_def, tensorRightHom_def, Category.assoc]
  (slice_lhs 3 7 =>
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, e_tensor_assoc_hom])
  (slice_rhs 3 5 => rw [leftUnitor_inv_naturality_assoc, whisker_exchange])
  simp only [← Category.assoc]; congr 2; simp only [Category.assoc]
  (slice_lhs 2 3 => rw [rightUnitor_inv_naturality]); (slice_lhs 3 4 => rw [← whisker_exchange])
  (slice_lhs 4 5 => rw [associator_naturality_left]); monoidal
private lemma tensorδ_whiskerLeft_unit_local (X₁ X₂ Y₁ Y₂ : V) (h₁ : 𝟙_ V ⟶ X₂)
    (h₂ : 𝟙_ V ⟶ Y₂) :
    ((ρ_ X₁).inv ⊗ₘ (ρ_ Y₁).inv) ≫ ((X₁ ◁ h₁) ⊗ₘ (Y₁ ◁ h₂)) ≫ tensorδ X₁ Y₁ X₂ Y₂ =
      (ρ_ (X₁ ⊗ Y₁)).inv ≫ ((X₁ ⊗ Y₁) ◁ ((λ_ (𝟙_ V)).inv ≫ (h₁ ⊗ₘ h₂))) := by
  have ht : ((X₁ ◁ h₁) ⊗ₘ (Y₁ ◁ h₂)) ≫ tensorδ X₁ Y₁ X₂ Y₂ =
      tensorδ X₁ Y₁ (𝟙_ V) (𝟙_ V) ≫ ((X₁ ⊗ Y₁) ◁ (h₁ ⊗ₘ h₂)) := by
    have hm := congrArg (tensorδ X₁ Y₁ (𝟙_ V) (𝟙_ V) ≫ · ≫ tensorδ X₁ Y₁ X₂ Y₂)
      (tensorμ_natural (𝟙 X₁) (𝟙 Y₁) h₁ h₂)
    simp only [Category.assoc, tensorδ_tensorμ_assoc, tensorμ_tensorδ, Category.comp_id,
      id_tensorHom_id] at hm
    simpa only [MonoidalCategory.id_tensorHom] using hm.symm
  rw [ht, ← Category.assoc, MonoidalCategory.whiskerLeft_comp]; simp only [← Category.assoc]
  congr 1; dsimp [tensorδ]; simp only [braiding_inv_tensorUnit_right]; monoidal
@[reassoc]
private lemma postCompHom_whiskerRight_eTensorHom_local (u₁ u₂ a b c : C)
    (g : 𝟙_ V ⟶ (a ⟶[V] b)) :
    (postCompHom V u₁ g ▷ (u₂ ⟶[V] c)) ≫ eTensorHom V u₁ u₂ b c =
      eTensorHom V u₁ u₂ a c ≫ postCompHom V (vTensor V u₁ u₂) (unitTensor V g (eId V c)) := by
  have hid : (ρ_ (u₂ ⟶[V] c)).inv ≫ ((u₂ ⟶[V] c) ◁ eId V c) ≫ eComp V u₂ c c =
      𝟙 (u₂ ⟶[V] c) := e_comp_id V u₂ c
  rw [← tensorHom_id, ← hid, postCompHom_def, postCompHom_def, unitTensor_def,
    ← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
    e_braided_interchange_symm V u₁ a b u₂ c c]
  (slice_lhs 1 3 => rw [tensorδ_whiskerLeft_unit_local])
  rw [rightUnitor_inv_naturality_assoc, tensorHom_def (eTensorHom V u₁ u₂ a c)]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc]
@[reassoc]
private lemma whiskerLeft_postCompHom_eTensorHom_local (u₁ u₂ a b c : C) (g : 𝟙_ V ⟶ (b ⟶[V] c)) :
    ((u₁ ⟶[V] a) ◁ postCompHom V u₂ g) ≫ eTensorHom V u₁ u₂ a c =
      eTensorHom V u₁ u₂ a b ≫ postCompHom V (vTensor V u₁ u₂) (unitTensor V (eId V a) g) := by
  have hid : (ρ_ (u₁ ⟶[V] a)).inv ≫ ((u₁ ⟶[V] a) ◁ eId V a) ≫ eComp V u₁ a a =
      𝟙 (u₁ ⟶[V] a) := e_comp_id V u₁ a
  rw [← id_tensorHom, ← hid, postCompHom_def, postCompHom_def, unitTensor_def,
    ← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
    e_braided_interchange_symm V u₁ a a u₂ b c]
  (slice_lhs 1 3 => rw [tensorδ_whiskerLeft_unit_local])
  rw [rightUnitor_inv_naturality_assoc, tensorHom_def (eTensorHom V u₁ u₂ a b)]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc]

section LeftRigid

variable [LeftRigidVMonoidal V C]

private lemma mate_via_tensorLeftHom (adj : F ⊣ traceFunctor V C) (a : C) (v : V)
    {B : ForgetEnrichment V C} (f : of V a ⊗ F.obj v ⟶ B) :
    (homAdjunction adj a).homEquiv v B f =
      traceUnit adj v ≫
        tensorLeftHom V (vUnit V C) (ForgetEnrichment.to V (F.obj v)) (eId V a) ≫
        eHomCast V (tensor_vUnit V a) rfl ≫
        postCompHom V a (homTo V (X := of V a ⊗ F.obj v) (Y := B) f) := by
  rw [homAdjunction_homEquiv]
  dsimp only [homFromFunctor_obj, forgetEnrichment_to_tensorObj, to_of]
  (conv_rhs => rw [tensorLeftHom_def, ← Category.assoc, leftUnitor_inv_naturality_assoc,
    ← tensorHom_def'_assoc, Category.assoc, Category.assoc]); rfl
private lemma mate_halfBraidingHom_local (adj : F ⊣ traceFunctor V C) (c : C) (v : V) :
    traceUnit adj v ≫ tensorLeftHom V (vUnit V C) (ForgetEnrichment.to V (F.obj v)) (eId V c) ≫
        eHomCast V (tensor_vUnit V c) rfl ≫ postCompHom V c (homTo V (X := of V c ⊗ F.obj v)
          (Y := F.obj v ⊗ of V c) (halfBraidingHom adj c v)) = halfBraidingMate adj c v := by
  rw [← mate_via_tensorLeftHom, homAdjunction_homEquiv_halfBraidingHom]
private lemma mate_evalMor_local (adj : F ⊣ traceFunctor V C) (a b : C) :
    traceUnit adj (a ⟶[V] b) ≫
        tensorLeftHom V (vUnit V C) (ForgetEnrichment.to V (F.obj (a ⟶[V] b))) (eId V a) ≫
        eHomCast V (tensor_vUnit V a) rfl ≫ postCompHom V a (homTo V (X := of V a ⊗
          F.obj (a ⟶[V] b)) (Y := of V b) (evalMor adj a b)) = 𝟙 (a ⟶[V] b) := by
  rw [← mate_via_tensorLeftHom, homAdjunction_homEquiv_evalMor]

/-- Lemma 5.2 (unit component, `enriched.tex:2053`):
$e_{1_{\mathcal{C}}, \mathcal{F}(v)} = \mathrm{id}_{\mathcal{F}(v)}$ up to strict unitors. -/
theorem halfBraidingHom_vUnit (adj : F ⊣ traceFunctor V C) (v : V) :
    halfBraidingHom adj (vUnit V C) v = (λ_ (F.obj v)).hom ≫ (ρ_ (F.obj v)).inv := by
  apply ((homAdjunction adj (vUnit V C)).homEquiv v (F.obj v ⊗ of V (vUnit V C))).injective
  rw [homAdjunction_homEquiv_halfBraidingHom, halfBraidingMate_eq_tensorRightHom,
    mate_via_tensorLeftHom]
  dsimp only [homFromFunctor_obj, forgetEnrichment_to_tensorObj, to_of]
  rw [tensorLeftHom_def, tensorRightHom_def, e_left_unitality, e_right_unitality]
  have hiso : ((λ_ (F.obj v)).hom ≫ (ρ_ (F.obj v)).inv :
      of V (vUnit V C) ⊗ F.obj v ⟶ F.obj v ⊗ of V (vUnit V C)) = eqToHom
      ((IsStrictMonoidal.tensorUnit_tensorObj (F.obj v)).trans
        (IsStrictMonoidal.tensorObj_tensorUnit (F.obj v)).symm) := by
    rw [IsStrictMonoidal.leftUnitor_hom_eq, IsStrictMonoidal.rightUnitor_inv_eq, eqToHom_trans]
  rw [hiso, homTo_eqToHom_local]; dsimp only [forgetEnrichment_to_tensorObj, to_of]
  rw [postCompHom_eId_eHomCast_local]; simp only [eHomCast_trans]

/-- Lemma 5.2 (naturality in $\mathcal{C}^{\mathcal{V}}$,
`enriched.tex:2055-2384`): $(f \triangleright \mathcal{F}(v)) \circ e_{b, \mathcal{F}(v)} =
e_{a, \mathcal{F}(v)} \circ (\mathcal{F}(v) \triangleleft f)$ for $f : a \to b$. -/
@[reassoc]
theorem halfBraidingHom_naturality_obj (adj : F ⊣ traceFunctor V C) {a b : C}
    (f : of V a ⟶ of V b) (v : V) :
    (f ▷ F.obj v) ≫ halfBraidingHom adj b v = halfBraidingHom adj a v ≫ (F.obj v ◁ f) := by
  apply ((homAdjunction adj a).homEquiv v (F.obj v ⊗ of V b)).injective
  let fv := ForgetEnrichment.to V (F.obj v); let f' : 𝟙_ V ⟶ (a ⟶[V] b) := homTo V f
  have hrhs : (homAdjunction adj a).homEquiv v (F.obj v ⊗ of V b)
        (halfBraidingHom adj a v ≫ (F.obj v ◁ f)) = traceUnit adj v ≫
      tensorRightHom V (vUnit V C) fv f' ≫ eHomCast V (vUnit_tensor V a) rfl := by
    have hm : (homAdjunction adj a).homEquiv v (F.obj v ⊗ of V b)
          (halfBraidingHom adj a v ≫ (F.obj v ◁ f)) =
        (homAdjunction adj a).homEquiv v (F.obj v ⊗ of V a) (halfBraidingHom adj a v) ≫
          (homFromFunctor V a).map (F.obj v ◁ f) := by
      simpa only [leftMulFunctor_obj] using (homAdjunction adj a).homEquiv_naturality_right
        (X := v) (Y := F.obj v ⊗ of V a) (Y' := F.obj v ⊗ of V b)
        (halfBraidingHom adj a v) (F.obj v ◁ f)
    rw [hm, homAdjunction_homEquiv_halfBraidingHom, halfBraidingMate_eq_tensorRightHom]
    dsimp only [homFromFunctor_obj, homFromFunctor_map, forgetEnrichment_to_tensorObj, to_of]
    rw [homTo_whiskerLeft]; dsimp only [to_of]
    rw [Category.assoc, Category.assoc, eHomCast_dom_postCompHom_local]
    have hpt := (postCompHom_tensorRightHom V (vUnit V C) (eId V fv) f').symm
    rw [postCompHom_eId, Category.id_comp] at hpt; (slice_lhs 2 3 => rw [hpt])
  have hlhs : (homAdjunction adj a).homEquiv v (F.obj v ⊗ of V b)
        ((f ▷ F.obj v) ≫ halfBraidingHom adj b v) = traceUnit adj v ≫
      tensorRightHom V (vUnit V C) fv f' ≫ eHomCast V (vUnit_tensor V a) rfl := by
    refine (mate_via_tensorLeftHom adj a v ((f ▷ F.obj v) ≫ halfBraidingHom adj b v)).trans ?_
    dsimp only [homFromFunctor_obj]
    rw [homTo_comp_unitComp_local, ← postCompHom_comp, homTo_whiskerRight]
    dsimp only [to_of, forgetEnrichment_to_tensorObj]
    (slice_lhs 3 4 => rw [eHomCast_dom_postCompHom_local (tensor_vUnit V a)])
    have hpt1 := (postCompHom_tensorLeftHom V (vUnit V C) (eId V fv) f').symm
    rw [postCompHom_eId, Category.id_comp] at hpt1; (slice_lhs 2 3 => rw [hpt1])
    rw [tensorLeftHom_eq_preComp_local (vUnit V C) fv f']
    have hfu : unitTensor V f' (eId V (vUnit V C)) =
        f' ≫ eHomCast V (tensor_vUnit V a).symm (tensor_vUnit V b).symm := by
      simpa only [Category.assoc, eHomCast_trans, eHomCast_rfl, Category.comp_id] using
        congrArg (· ≫ eHomCast V (tensor_vUnit V a).symm (tensor_vUnit V b).symm)
          (unitTensor_eId_vUnit_right V f')
    rw [hfu]; simp only [Category.assoc]
    (slice_lhs 3 4 =>
      rw [preCompHom_eHomCast_cancel_local (tensor_vUnit V a).symm (tensor_vUnit V b).symm f'])
    simp only [Category.assoc]; (slice_lhs 4 5 => rw [preCompHom_postCompHom])
    (slice_lhs 1 4 => rw [mate_halfBraidingHom_local]); rw [halfBraidingMate_eq_tensorRightHom]
    simp only [Category.assoc]
    have hpre2 : eHomCast V (vUnit_tensor V b) rfl ≫ preCompHom V (vTensor V fv b) f' =
        preCompHom V (vTensor V fv b) (unitTensor V (eId V (vUnit V C)) f') ≫
          eHomCast V (vUnit_tensor V a) rfl := by
      have h := preCompHom_eHomCast_local (y := vTensor V fv b) (y' := vTensor V fv b)
        (vUnit_tensor V a) (vUnit_tensor V b) rfl (unitTensor V (eId V (vUnit V C)) f')
      rwa [unitTensor_eId_vUnit_left] at h
    (slice_lhs 3 4 => rw [hpre2])
    (slice_lhs 2 3 => rw [← tensorRightHom_eq_preComp_local (vUnit V C) fv f'])
  exact hlhs.trans hrhs.symm

/-- Lemma 5.2 (hexagon / monoidality in $\mathcal{C}^{\mathcal{V}}$,
`enriched.tex:2385-2527`): $e_{ab, \mathcal{F}(v)} = (\mathrm{id}_a \otimes e_{b, \mathcal{F}(v)})
\circ (e_{a, \mathcal{F}(v)} \otimes \mathrm{id}_b)$ up to associators. -/
theorem halfBraidingHom_tensor (adj : F ⊣ traceFunctor V C) (a b : C) (v : V) :
    halfBraidingHom adj (vTensor V a b) v =
      (α_ (of V a) (of V b) (F.obj v)).hom ≫ (of V a ◁ halfBraidingHom adj b v) ≫
        (α_ (of V a) (F.obj v) (of V b)).inv ≫ (halfBraidingHom adj a v ▷ of V b) ≫
        (α_ (F.obj v) (of V a) (of V b)).hom := by
  apply ((homAdjunction adj (vTensor V a b)).homEquiv v
    (F.obj v ⊗ of V (vTensor V a b))).injective
  let fv := ForgetEnrichment.to V (F.obj v)
  let ha' : 𝟙_ V ⟶ (vTensor V a fv ⟶[V] vTensor V fv a) :=
    homTo V (X := of V a ⊗ F.obj v) (Y := F.obj v ⊗ of V a) (halfBraidingHom adj a v)
  let hb' : 𝟙_ V ⟶ (vTensor V b fv ⟶[V] vTensor V fv b) :=
    homTo V (X := of V b ⊗ F.obj v) (Y := F.obj v ⊗ of V b) (halfBraidingHom adj b v)
  let target : v ⟶ (vTensor V a b ⟶[V] vTensor V fv (vTensor V a b)) :=
    traceUnit adj v ≫ tensorRightHom V (vUnit V C) fv (eId V a) ≫
      tensorRightHom V (vTensor V (vUnit V C) a) (vTensor V fv a) (eId V b) ≫
      eHomCast V ((vTensor_assoc V (vUnit V C) a b).trans (vUnit_tensor V (vTensor V a b)))
        (vTensor_assoc V fv a b)
  have hlhs : (homAdjunction adj (vTensor V a b)).homEquiv v
      (F.obj v ⊗ of V (vTensor V a b)) (halfBraidingHom adj (vTensor V a b) v) = target := by
    rw [homAdjunction_homEquiv_halfBraidingHom, halfBraidingMate_eq_tensorRightHom,
      ← tensorRightHom_eId_comp_local a b (vUnit V C) fv]
    dsimp only [homFromFunctor_obj, forgetEnrichment_to_tensorObj, to_of]
    simp only [Category.assoc, eHomCast_trans]; rfl
  let rhs : of V (vTensor V a b) ⊗ F.obj v ⟶ F.obj v ⊗ of V (vTensor V a b) :=
    (α_ (of V a) (of V b) (F.obj v)).hom ≫ (of V a ◁ halfBraidingHom adj b v) ≫
      (α_ (of V a) (F.obj v) (of V b)).inv ≫ (halfBraidingHom adj a v ▷ of V b) ≫
      (α_ (F.obj v) (of V a) (of V b)).hom
  have hrhs : (homAdjunction adj (vTensor V a b)).homEquiv v
      (F.obj v ⊗ of V (vTensor V a b)) rhs = target := by
    refine (mate_via_tensorLeftHom adj (vTensor V a b) v rhs).trans ?_
    dsimp only [homFromFunctor_obj, rhs]
    simp only [homTo_comp_unitComp_local, ← postCompHom_comp]
    rw [IsStrictMonoidal.associator_hom_eq, IsStrictMonoidal.associator_inv_eq,
      IsStrictMonoidal.associator_hom_eq, homTo_eqToHom_local, homTo_eqToHom_local,
      homTo_eqToHom_local, homTo_whiskerLeft, homTo_whiskerRight]
    dsimp only [forgetEnrichment_to_tensorObj, to_of]
    rw [postCompHom_eId_eHomCast_local, postCompHom_eId_eHomCast_local,
      postCompHom_eId_eHomCast_local, ← tensorLeftHom_eId_comp_local a b (vUnit V C) fv]
    simp only [Category.assoc]; (slice_lhs 4 6 => simp only [eHomCast_trans])
    (slice_lhs 3 4 => rw [← eHomCast_tensorLeftHom_local (tensor_vUnit V b) rfl])
    simp only [Category.assoc]
    (slice_lhs 4 5 => rw [← postCompHom_tensorLeftHom V b hb' (eId V a)])
    (slice_lhs 1 4 => rw [mate_halfBraidingHom_local]); rw [halfBraidingMate_eq_tensorRightHom]
    simp only [Category.assoc]
    (slice_lhs 3 4 => rw [eHomCast_tensorLeftHom_local (vUnit_tensor V b) rfl])
    (slice_lhs 2 3 => rw [← tensorLeftHom_tensorRightHom_comm_local a b (vUnit V C) fv])
    simp only [Category.assoc]; (slice_lhs 4 6 => simp only [eHomCast_trans])
    (slice_lhs 3 4 => rw [← eHomCast_tensorRightHom_local (tensor_vUnit V a) rfl])
    simp only [Category.assoc]
    (slice_lhs 4 5 => rw [← postCompHom_tensorRightHom V a ha' (eId V b)])
    (slice_lhs 1 4 => rw [mate_halfBraidingHom_local]); rw [halfBraidingMate_eq_tensorRightHom]
    simp only [Category.assoc]
    (slice_lhs 3 4 => rw [eHomCast_tensorRightHom_local (vUnit_tensor V a) rfl])
    simp only [Category.assoc, eHomCast_trans]; rfl
  exact hlhs.trans hrhs.symm

/-- Lemma 5.2 (naturality in $\mathcal{V}$, `enriched.tex:2048-2051`):
$(c \triangleleft \mathcal{F}(g)) \circ e_{c, \mathcal{F}(v)} =
e_{c, \mathcal{F}(u)} \circ (\mathcal{F}(g) \triangleright c)$ for $g : u \to v$. -/
@[reassoc]
theorem halfBraidingHom_naturality_V (adj : F ⊣ traceFunctor V C) (c : C) {u v : V}
    (g : u ⟶ v) :
    (of V c ◁ F.map g) ≫ halfBraidingHom adj c v =
      halfBraidingHom adj c u ≫ (F.map g ▷ of V c) := by
  apply ((homAdjunction adj c).homEquiv u (F.obj v ⊗ of V c)).injective
  have hlhs : (homAdjunction adj c).homEquiv u (F.obj v ⊗ of V c)
        ((of V c ◁ F.map g) ≫ halfBraidingHom adj c v) = g ≫ halfBraidingMate adj c v := by
    refine ((homAdjunction adj c).homEquiv_naturality_left (X' := u) (X := v)
      (Y := F.obj v ⊗ of V c) g (halfBraidingHom adj c v)).trans ?_
    rw [homAdjunction_homEquiv_halfBraidingHom]; rfl
  have hrhs : (homAdjunction adj c).homEquiv u (F.obj v ⊗ of V c)
        (halfBraidingHom adj c u ≫ (F.map g ▷ of V c)) = halfBraidingMate adj c u ≫
      postCompHom V c (unitTensor V (homTo V (F.map g)) (eId V c)) := by
    refine ((homAdjunction adj c).homEquiv_naturality_right (X := u) (Y := F.obj u ⊗ of V c)
      (Y' := F.obj v ⊗ of V c) (halfBraidingHom adj c u) (F.map g ▷ of V c)).trans ?_
    rw [homAdjunction_homEquiv_halfBraidingHom]; dsimp only [homFromFunctor_map]
    rw [homTo_whiskerRight]; rfl
  refine hlhs.trans (Eq.trans ?_ hrhs.symm)
  rw [halfBraidingMate_eq_traceUnit, halfBraidingMate_eq_traceUnit]
  dsimp only [homFromFunctor_obj, forgetEnrichment_to_tensorObj, to_of]
  simp only [Category.assoc]; slice_lhs 1 2 => rw [rightUnitor_inv_naturality]
  have hnat : g ≫ traceUnit adj v =
      traceUnit adj u ≫ postCompHom V (vUnit V C) (homTo V (F.map g)) := adj.unit.naturality g
  slice_lhs 2 3 => rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, hnat,
    ← Category.comp_id (eId V c), ← tensorHom_comp_tensorHom, tensorHom_id]
  simp only [Category.assoc]; congr 2
  rw [eHomCast_dom_postCompHom_local (vUnit_tensor V c), ← Category.assoc,
    postCompHom_whiskerRight_eTensorHom_local, Category.assoc]

end LeftRigid

section Rigid

variable [RigidVMonoidal V C]

/-- Explicit inverse $e_{c, \mathcal{F}(v)}^{-1} : \mathcal{F}(v) \otimes c \to
c \otimes \mathcal{F}(v)$ (`enriched.tex:2528-2568`), defined using rigidity (`rightDual V c`). -/
def halfBraidingInv (adj : F ⊣ traceFunctor V C) (c : C) (v : V) :
    F.obj v ⊗ of V c ⟶ of V c ⊗ F.obj v :=
  (λ_ (F.obj v ⊗ of V c)).inv ≫
    (η_ (of V c) ((of V c)ᘁ : ForgetEnrichment V C) ▷ (F.obj v ⊗ of V c)) ≫
    (α_ (of V c) ((of V c)ᘁ : ForgetEnrichment V C) (F.obj v ⊗ of V c)).hom ≫
    (of V c ◁ (α_ ((of V c)ᘁ : ForgetEnrichment V C) (F.obj v) (of V c)).inv) ≫
    (of V c ◁ (halfBraidingHom adj (rightDual V c) v ▷ of V c)) ≫
    (of V c ◁ (α_ (F.obj v) ((of V c)ᘁ : ForgetEnrichment V C) (of V c)).hom) ≫
    (α_ (of V c) (F.obj v) (((of V c)ᘁ : ForgetEnrichment V C) ⊗ of V c)).inv ≫
    ((of V c ⊗ F.obj v) ◁ ε_ (of V c) ((of V c)ᘁ : ForgetEnrichment V C)) ≫
    (ρ_ (of V c ⊗ F.obj v)).hom

theorem halfBraidingInv_def (adj : F ⊣ traceFunctor V C) (c : C) (v : V) :
    halfBraidingInv adj c v =
      (λ_ (F.obj v ⊗ of V c)).inv ≫
        (η_ (of V c) ((of V c)ᘁ : ForgetEnrichment V C) ▷ (F.obj v ⊗ of V c)) ≫
        (α_ (of V c) ((of V c)ᘁ : ForgetEnrichment V C) (F.obj v ⊗ of V c)).hom ≫
        (of V c ◁ (α_ ((of V c)ᘁ : ForgetEnrichment V C) (F.obj v) (of V c)).inv) ≫
        (of V c ◁ (halfBraidingHom adj (rightDual V c) v ▷ of V c)) ≫
        (of V c ◁ (α_ (F.obj v) ((of V c)ᘁ : ForgetEnrichment V C) (of V c)).hom) ≫
        (α_ (of V c) (F.obj v) (((of V c)ᘁ : ForgetEnrichment V C) ⊗ of V c)).inv ≫
        ((of V c ⊗ F.obj v) ◁ ε_ (of V c) ((of V c)ᘁ : ForgetEnrichment V C)) ≫
        (ρ_ (of V c ⊗ F.obj v)).hom := by rfl

private lemma zigzag_rightDual_of (c : C) :
    (homOf V (vCoev V c (rightDual V c)) ▷ of V c) ≫
        (α_ (of V c) (of V (rightDual V c)) (of V c)).hom ≫
        (of V c ◁ homOf V (vEv V c (rightDual V c))) = (λ_ (of V c)).hom ≫ (ρ_ (of V c)).inv := by
  have hc := ExactPairing.evaluation_coevaluation (of V c) ((of V c)ᘁ : ForgetEnrichment V C)
  rw [forgetEnrichment_rightCoev, forgetEnrichment_rightEv] at hc
  simpa only [forgetEnrichment_rightDual] using hc

/-- Lemma 5.2 (left inverse, `enriched.tex:2528-2568`):
$e_{c, \mathcal{F}(v)} \circ e_{c, \mathcal{F}(v)}^{-1} = \mathrm{id}_{c \mathcal{F}(v)}$. -/
@[reassoc]
theorem halfBraidingHom_comp_inv (adj : F ⊣ traceFunctor V C) (c : C) (v : V) :
    halfBraidingHom adj c v ≫ halfBraidingInv adj c v = 𝟙 (of V c ⊗ F.obj v) := by
  let oc := of V c; let d := of V (rightDual V c); let fv := F.obj v
  let coev : 𝟙_ (ForgetEnrichment V C) ⟶ oc ⊗ d := homOf V (vCoev V c (rightDual V c))
  let ev : d ⊗ oc ⟶ 𝟙_ (ForgetEnrichment V C) := homOf V (vEv V c (rightDual V c))
  rw [halfBraidingInv_def, forgetEnrichment_rightCoev, forgetEnrichment_rightEv]
  simp only [forgetEnrichment_rightDual]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  have h1 : ((oc ⊗ d) ◁ halfBraidingHom adj c v) ≫ (α_ oc d (fv ⊗ oc)).hom ≫
        (oc ◁ (α_ d fv oc).inv) ≫ (oc ◁ (halfBraidingHom adj (rightDual V c) v ▷ oc)) ≫
        (oc ◁ (α_ fv d oc).hom) = (α_ oc d (oc ⊗ fv)).hom ≫ (oc ◁ (α_ d oc fv).inv) ≫
        (oc ◁ halfBraidingHom adj (vTensor V (rightDual V c) c) v) := by
    rw [associator_naturality_right_assoc]; congr 1
    simp only [← MonoidalCategory.whiskerLeft_comp]; congr 1
    rw [halfBraidingHom_tensor adj (rightDual V c) c v, Iso.inv_hom_id_assoc]
  have hnat : halfBraidingHom adj (vTensor V (rightDual V c) c) v ≫ (fv ◁ ev) =
      (ev ▷ fv) ≫ (λ_ fv).hom ≫ (ρ_ fv).inv := by
    have h := (halfBraidingHom_naturality_obj adj ev v).symm; rwa [halfBraidingHom_vUnit] at h
  have hη : (coev ▷ (oc ⊗ fv)) ≫ (α_ (oc ⊗ d) oc fv).inv =
      (α_ (𝟙_ (ForgetEnrichment V C)) oc fv).inv ≫ ((coev ▷ oc) ▷ fv) :=
    associator_inv_naturality_left coev oc fv
  have hpent : (α_ oc d (oc ⊗ fv)).hom ≫ (oc ◁ (α_ d oc fv).inv) =
      (α_ (oc ⊗ d) oc fv).inv ≫ ((α_ oc d oc).hom ▷ fv) ≫ (α_ oc (d ⊗ oc) fv).hom := by monoidal
  (slice_lhs 3 7 => rw [h1]); simp only [Category.assoc]
  (slice_lhs 6 7 => rw [← associator_inv_naturality_right])
  (slice_lhs 5 6 => rw [← MonoidalCategory.whiskerLeft_comp]; exact congrArg (_ ◁ ·) hnat)
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  (slice_lhs 3 4 => rw [hpent]); simp only [Category.assoc]
  (slice_lhs 2 3 => rw [hη]); simp only [Category.assoc]
  (slice_lhs 5 6 => rw [← associator_naturality_middle]); simp only [Category.assoc]
  (slice_lhs 3 5 => rw [← comp_whiskerRight, ← comp_whiskerRight, zigzag_rightDual_of]); monoidal

/-- Lemma 5.2 (right inverse, `enriched.tex:2528-2568`):
$e_{c, \mathcal{F}(v)}^{-1} \circ e_{c, \mathcal{F}(v)} = \mathrm{id}_{\mathcal{F}(v) c}$. -/
@[reassoc]
theorem halfBraidingInv_comp_hom (adj : F ⊣ traceFunctor V C) (c : C) (v : V) :
    halfBraidingInv adj c v ≫ halfBraidingHom adj c v = 𝟙 (F.obj v ⊗ of V c) := by
  let oc := of V c; let d := of V (rightDual V c); let fv := F.obj v
  let coev : 𝟙_ (ForgetEnrichment V C) ⟶ oc ⊗ d := homOf V (vCoev V c (rightDual V c))
  let ev : d ⊗ oc ⟶ 𝟙_ (ForgetEnrichment V C) := homOf V (vEv V c (rightDual V c))
  rw [halfBraidingInv_def, forgetEnrichment_rightCoev, forgetEnrichment_rightEv]
  simp only [forgetEnrichment_rightDual, Category.assoc]
  (slice_lhs 9 10 => rw [← rightUnitor_naturality]); (slice_lhs 8 9 => rw [whisker_exchange])
  have hmid : (α_ oc d (fv ⊗ oc)).hom ≫ (oc ◁ (α_ d fv oc).inv) ≫
        (oc ◁ (halfBraidingHom adj (rightDual V c) v ▷ oc)) ≫ (oc ◁ (α_ fv d oc).hom) ≫
        (α_ oc fv (d ⊗ oc)).inv ≫ (halfBraidingHom adj c v ▷ (d ⊗ oc)) =
      (α_ (oc ⊗ d) fv oc).inv ≫ (halfBraidingHom adj (vTensor V c (rightDual V c)) v ▷ oc) ≫
        (α_ fv (oc ⊗ d) oc).hom ≫ (fv ◁ (α_ oc d oc).hom) ≫ (α_ fv oc (d ⊗ oc)).inv := by
    have hwl : oc ◁ (halfBraidingHom adj (rightDual V c) v ▷ oc) = (α_ oc (d ⊗ fv) oc).inv ≫
        ((oc ◁ halfBraidingHom adj (rightDual V c) v) ▷ oc) ≫ (α_ oc (fv ⊗ d) oc).hom := by
      symm; rw [associator_naturality_middle, Iso.inv_hom_id_assoc]
    have hwr : halfBraidingHom adj c v ▷ (d ⊗ oc) = (α_ (oc ⊗ fv) d oc).inv ≫
        ((halfBraidingHom adj c v ▷ d) ▷ oc) ≫ (α_ (fv ⊗ oc) d oc).hom := by
      symm; rw [associator_naturality_left, Iso.inv_hom_id_assoc]
    have hp1 : (α_ oc d (fv ⊗ oc)).hom ≫ (oc ◁ (α_ d fv oc).inv) ≫ (α_ oc (d ⊗ fv) oc).inv =
        (α_ (oc ⊗ d) fv oc).inv ≫ ((α_ oc d fv).hom ▷ oc) := by monoidal
    have hp2 : (α_ oc (fv ⊗ d) oc).hom ≫ (oc ◁ (α_ fv d oc).hom) ≫
        (α_ oc fv (d ⊗ oc)).inv ≫ (α_ (oc ⊗ fv) d oc).inv = (α_ oc fv d).inv ▷ oc := by monoidal
    have hp3 : (α_ (fv ⊗ oc) d oc).hom = ((α_ fv oc d).hom ▷ oc) ≫ (α_ fv (oc ⊗ d) oc).hom ≫
        (fv ◁ (α_ oc d oc).hom) ≫ (α_ fv oc (d ⊗ oc)).inv := by monoidal
    rw [hwl, hwr]; simp only [Category.assoc]; (slice_lhs 1 3 => rw [hp1])
    (slice_lhs 4 7 => rw [hp2]); rw [hp3]; simp only [Category.assoc]
    rw [halfBraidingHom_tensor adj c (rightDual V c) v]
    simp only [comp_whiskerRight, Category.assoc]; dsimp only [oc, d, fv]
  (slice_lhs 3 8 => rw [hmid]); (slice_lhs 2 3 => rw [associator_inv_naturality_left])
  have hnat : ((coev ▷ fv) ▷ oc) ≫ (halfBraidingHom adj (vTensor V c (rightDual V c)) v ▷ oc) =
      (((λ_ fv).hom ≫ (ρ_ fv).inv) ▷ oc) ≫ ((fv ◁ coev) ▷ oc) := by
    have h := halfBraidingHom_naturality_obj adj coev v; rw [halfBraidingHom_vUnit] at h
    rw [← comp_whiskerRight, ← comp_whiskerRight]; exact congrArg (· ▷ oc) h
  have hcoev : ((fv ◁ coev) ▷ oc) ≫ (α_ fv (oc ⊗ d) oc).hom =
      (α_ fv (𝟙_ (ForgetEnrichment V C)) oc).hom ≫ (fv ◁ (coev ▷ oc)) :=
    associator_naturality_middle fv coev oc
  have hev : (α_ fv oc (d ⊗ oc)).inv ≫ ((fv ⊗ oc) ◁ ev) =
      (fv ◁ (oc ◁ ev)) ≫ (α_ fv oc (𝟙_ (ForgetEnrichment V C))).inv :=
    (associator_inv_naturality_right fv oc ev).symm
  (slice_lhs 3 4 => rw [hnat]); (slice_lhs 4 5 => rw [hcoev]); (slice_lhs 7 8 => rw [hev])
  (slice_lhs 5 7 => rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
    zigzag_rightDual_of]); monoidal

/-- `halfBraidingHom adj c v` is an isomorphism (Lemma 5.2). -/
instance isIso_halfBraidingHom (adj : F ⊣ traceFunctor V C) (c : C) (v : V) :
    IsIso (halfBraidingHom adj c v) :=
  ⟨halfBraidingInv adj c v, halfBraidingHom_comp_inv adj c v, halfBraidingInv_comp_hom adj c v⟩

/-- The half-braiding isomorphism $e_{c, \mathcal{F}(v)} : c \otimes \mathcal{F}(v) \cong
\mathcal{F}(v) \otimes c$ (Lemma 5.2, `enriched.tex:2048-2568`). -/
def halfBraidingIso (adj : F ⊣ traceFunctor V C) (c : C) (v : V) :
    of V c ⊗ F.obj v ≅ F.obj v ⊗ of V c where
  hom := halfBraidingHom adj c v; inv := halfBraidingInv adj c v
  hom_inv_id := halfBraidingHom_comp_inv adj c v; inv_hom_id := halfBraidingInv_comp_hom adj c v

@[simp] theorem halfBraidingIso_hom (adj : F ⊣ traceFunctor V C) (c : C) (v : V) :
    (halfBraidingIso adj c v).hom = halfBraidingHom adj c v := by rfl
@[simp] theorem halfBraidingIso_inv (adj : F ⊣ traceFunctor V C) (c : C) (v : V) :
    (halfBraidingIso adj c v).inv = halfBraidingInv adj c v := by rfl

/-- The `HalfBraiding (F.obj v)` structure in `Center (ForgetEnrichment V C)`. Note that
Mathlib's `HalfBraiding X` expects `X ⊗ U ≅ U ⊗ X` (`X` on the left), so we store
`(halfBraidingIso adj (ForgetEnrichment.to V U) v).symm`, making `(β U).inv = halfBraidingHom`
and aligning `RevCenter` with Morrison–Penneys' left-object convention. -/
def halfBraiding (adj : F ⊣ traceFunctor V C) (v : V) : HalfBraiding (F.obj v) where
  β X := (halfBraidingIso adj (ForgetEnrichment.to V X) v).symm
  monoidal X Y := by
    let x := ForgetEnrichment.to V X; let y := ForgetEnrichment.to V Y
    apply (cancel_mono (halfBraidingHom adj (vTensor V x y) v)).mp
    have hcomp : ((halfBraidingIso adj (ForgetEnrichment.to V (X ⊗ Y)) v).symm).hom ≫
          halfBraidingHom adj (vTensor V x y) v = 𝟙 (F.obj v ⊗ (X ⊗ Y)) := by
      dsimp only [Iso.symm_hom, forgetEnrichment_to_tensorObj]
      rw [halfBraidingIso_inv]; exact halfBraidingInv_comp_hom adj _ v
    refine hcomp.trans (Eq.symm ?_); dsimp only [Iso.symm_hom]
    rw [halfBraidingIso_inv, halfBraidingIso_inv, halfBraidingHom_tensor adj x y v]
    dsimp only [x, y, of_to]; simp only [Category.assoc, Iso.inv_hom_id_assoc]
    (slice_lhs 4 5 =>
      rw [← MonoidalCategory.whiskerLeft_comp, halfBraidingInv_comp_hom]
      dsimp only [x, y, of_to]; rw [MonoidalCategory.whiskerLeft_id])
    simp only [Category.assoc, Category.id_comp, Iso.hom_inv_id_assoc]
    (slice_lhs 2 3 =>
      rw [← comp_whiskerRight, halfBraidingInv_comp_hom]
      dsimp only [x, y, of_to]; rw [id_whiskerRight])
    simp only [Category.id_comp, Iso.inv_hom_id]
  naturality {X Y} f := by
    let x := ForgetEnrichment.to V X; let y := ForgetEnrichment.to V Y
    have hnat := halfBraidingHom_naturality_obj adj (f : of V x ⟶ of V y) v
    dsimp only [Iso.symm_hom]
    rw [halfBraidingIso_inv, halfBraidingIso_inv, ← cancel_epi (halfBraidingHom adj x v),
      halfBraidingHom_comp_inv_assoc, ← cancel_mono (halfBraidingHom adj y v), Category.assoc,
      Category.assoc, halfBraidingInv_comp_hom]
    dsimp only [x, y, of_to]; rw [Category.comp_id]; exact hnat.symm

@[simp] theorem halfBraiding_β (adj : F ⊣ traceFunctor V C) (v : V) (X : ForgetEnrichment V C) :
    (halfBraiding adj v).β X = (halfBraidingIso adj (ForgetEnrichment.to V X) v).symm := by rfl

end Rigid

end HalfBraidings

section CenterLift

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} [VMonoidalCategory V C] {F : V ⥤ ForgetEnrichment V C}

private lemma whiskerLeft_eHomCast_eTensorHom_local {u₁ u₂ u₂' a c : C} (hu : u₂ = u₂') :
    ((u₁ ⟶[V] a) ◁ eHomCast V hu rfl) ≫ eTensorHom V u₁ u₂' a c =
      eTensorHom V u₁ u₂ a c ≫ eHomCast V (congrArg (vTensor V u₁) hu) rfl := by subst hu; simp

private lemma whiskerRight_eHomCast_eTensorHom_local {u₁ u₁' u₂ a c : C} (hu : u₁ = u₁') :
    (eHomCast V hu rfl ▷ (u₂ ⟶[V] c)) ≫ eTensorHom V u₁' u₂ a c =
      eTensorHom V u₁ u₂ a c ≫ eHomCast V (congrArg (vTensor V · u₂) hu) rfl := by subst hu; simp

private lemma postCompHom_tensor_vUnit_cast_local {a b : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) (c : C) :
    postCompHom V (vTensor V c (vUnit V C)) f =
      eHomCast V (tensor_vUnit V c) rfl ≫ postCompHom V c f ≫
        eHomCast V (tensor_vUnit V c).symm rfl := by
  rw [← Category.assoc, eHomCast_dom_postCompHom_local, Category.assoc, eHomCast_trans,
    eHomCast_rfl, Category.comp_id]

private lemma traceUnit_comp_postComp_η (adj : F ⊣ traceFunctor V C)
    [F.OplaxMonoidal] [adj.IsMonoidal] :
    traceUnit adj (𝟙_ V) ≫ postCompHom V (vUnit V C) (homTo V (Functor.OplaxMonoidal.η F)) =
      eId V (vUnit V C) := by
  have ha := (Adjunction.homEquiv_unit adj (𝟙_ V) (of V (vUnit V C))
    (Functor.OplaxMonoidal.η F)).symm
  have hb : adj.homEquiv (𝟙_ V) (of V (vUnit V C)) (Functor.OplaxMonoidal.η F) =
      eId V (vUnit V C) := by
    rw [traceAdj_oplax_η_eq adj]
    exact (adj.homEquiv (𝟙_ V) (of V (vUnit V C))).apply_symm_apply _
  exact ha.trans hb

private lemma traceUnit_comp_postComp_δ (adj : F ⊣ traceFunctor V C)
    [F.OplaxMonoidal] [adj.IsMonoidal] (u v : V) :
    traceUnit adj (u ⊗ v) ≫ postCompHom V (vUnit V C) (homTo V (Functor.OplaxMonoidal.δ F u v)) =
      (traceUnit adj u ⊗ₘ traceUnit adj v) ≫ eTensorHom V (vUnit V C) (vUnit V C)
          (ForgetEnrichment.to V (F.obj u)) (ForgetEnrichment.to V (F.obj v)) ≫
        eHomCast V (vUnit_tensor V (vUnit V C)) rfl := by
  have ha := (Adjunction.homEquiv_unit adj (u ⊗ v) (F.obj u ⊗ F.obj v)
    (Functor.OplaxMonoidal.δ F u v)).symm
  have hb : adj.homEquiv (u ⊗ v) (F.obj u ⊗ F.obj v) (Functor.OplaxMonoidal.δ F u v) =
      (traceUnit adj u ⊗ₘ traceUnit adj v) ≫ eTensorHom V (vUnit V C) (vUnit V C)
          (ForgetEnrichment.to V (F.obj u)) (ForgetEnrichment.to V (F.obj v)) ≫
        eHomCast V (vUnit_tensor V (vUnit V C)) rfl := by
    rw [traceAdj_oplax_δ_eq adj u v]
    exact (adj.homEquiv (u ⊗ v) (F.obj u ⊗ F.obj v)).apply_symm_apply _
  exact ha.trans hb

private lemma simplify_eId_unit_halfBraidingHom [LeftRigidVMonoidal V C]
    (adj : F ⊣ traceFunctor V C) (c : C) (w : V) :
    (λ_ w).inv ≫ (eId V c ⊗ₘ traceUnit adj w) ≫
        eTensorHom V c (vUnit V C) c (ForgetEnrichment.to V (F.obj w)) ≫
        eHomCast V (tensor_vUnit V c) rfl ≫
        postCompHom V c (homTo V (X := of V c ⊗ F.obj w) (Y := F.obj w ⊗ of V c)
          (halfBraidingHom adj c w)) = halfBraidingMate adj c w := by
  symm; rw [← homAdjunction_homEquiv_halfBraidingHom adj c w, mate_via_tensorLeftHom,
    tensorLeftHom_def, ← Category.assoc, leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]
  simp only [Category.assoc]

variable [RigidVMonoidal V C]

/-- Lift of the left adjoint $\mathcal{F} : \mathcal{V} \to \mathcal{C}^{\mathcal{V}}$ to the
Drinfeld center `Center (ForgetEnrichment V C)` (Lemma 5.2, `enriched.tex:2595`). -/
@[expose] def centerLift (adj : F ⊣ traceFunctor V C) : V ⥤ Center (ForgetEnrichment V C) where
  obj v := ⟨F.obj v, halfBraiding adj v⟩
  map {u v} g :=
    { f := F.map g
      comm := fun U ↦ by
        change (F.map g ▷ U) ≫ ((halfBraiding adj v).β U).hom =
          ((halfBraiding adj u).β U).hom ≫ (U ◁ F.map g)
        rw [halfBraiding_β, halfBraiding_β]; dsimp only [Iso.symm_hom]
        rw [halfBraidingIso_inv, halfBraidingIso_inv,
          ← cancel_epi (halfBraidingHom adj (ForgetEnrichment.to V U) u),
          halfBraidingHom_comp_inv_assoc,
          ← cancel_mono (halfBraidingHom adj (ForgetEnrichment.to V U) v),
          Category.assoc, Category.assoc, halfBraidingInv_comp_hom]
        dsimp only [of_to]; rw [Category.comp_id]
        exact (halfBraidingHom_naturality_V adj (ForgetEnrichment.to V U) g).symm }
  map_id v := Center.ext _ _ (F.map_id v)
  map_comp f g := Center.ext _ _ (F.map_comp f g)

@[simp] theorem centerLift_obj_fst (adj : F ⊣ traceFunctor V C) (v : V) :
    ((centerLift adj).obj v).1 = F.obj v := rfl
@[simp] theorem centerLift_obj_snd (adj : F ⊣ traceFunctor V C) (v : V) :
    ((centerLift adj).obj v).2 = halfBraiding adj v := rfl
@[simp] theorem centerLift_map_f (adj : F ⊣ traceFunctor V C) {u v : V} (g : u ⟶ v) :
    ((centerLift adj).map g).f = F.map g := rfl

theorem centerLift_forget_eq (adj : F ⊣ traceFunctor V C) :
    centerLift adj ⋙ Center.forget (ForgetEnrichment V C) = F :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ by
    change F.map f = 𝟙 _ ≫ F.map f ≫ 𝟙 _; simp only [Category.id_comp, Category.comp_id]

private lemma centerLift_η_comm (adj : F ⊣ traceFunctor V C) [F.OplaxMonoidal] [adj.IsMonoidal]
    (U : ForgetEnrichment V C) :
    (Functor.OplaxMonoidal.η F ▷ U) ≫ ((𝟙_ (Center (ForgetEnrichment V C))).2.β U).hom =
      ((halfBraiding adj (𝟙_ V)).β U).hom ≫ (U ◁ Functor.OplaxMonoidal.η F) := by
  let c := ForgetEnrichment.to V U
  change (Functor.OplaxMonoidal.η F ▷ of V c) ≫ ((λ_ (of V c)).hom ≫ (ρ_ (of V c)).inv) =
    halfBraidingInv adj c (𝟙_ V) ≫ (of V c ◁ Functor.OplaxMonoidal.η F)
  rw [← cancel_epi (halfBraidingHom adj c (𝟙_ V)), halfBraidingHom_comp_inv_assoc]
  apply ((homAdjunction adj c).homEquiv (𝟙_ V) (of V c ⊗ 𝟙_ (ForgetEnrichment V C))).injective
  have hlhs : (homAdjunction adj c).homEquiv (𝟙_ V) (of V c ⊗ 𝟙_ (ForgetEnrichment V C))
        (halfBraidingHom adj c (𝟙_ V) ≫ (Functor.OplaxMonoidal.η F ▷ of V c) ≫
          (λ_ (of V c)).hom ≫ (ρ_ (of V c)).inv) =
      eId V c ≫ eHomCast V rfl (tensor_vUnit V c).symm := by
    refine ((homAdjunction adj c).homEquiv_naturality_right (X := 𝟙_ V)
      (Y := F.obj (𝟙_ V) ⊗ of V c) (Y' := of V c ⊗ 𝟙_ (ForgetEnrichment V C))
      (halfBraidingHom adj c (𝟙_ V)) ((Functor.OplaxMonoidal.η F ▷ of V c) ≫
        (λ_ (of V c)).hom ≫ (ρ_ (of V c)).inv)).trans ?_
    rw [homAdjunction_homEquiv_halfBraidingHom, halfBraidingMate_eq_traceUnit]
    dsimp only [homFromFunctor_obj, homFromFunctor_map, forgetEnrichment_to_tensorObj, to_of]
    have hiso : ((λ_ (of V c)).hom ≫ (ρ_ (of V c)).inv) = eqToHom
        ((IsStrictMonoidal.tensorUnit_tensorObj (of V c)).trans
          (IsStrictMonoidal.tensorObj_tensorUnit (of V c)).symm) := by
      rw [IsStrictMonoidal.leftUnitor_hom_eq, IsStrictMonoidal.rightUnitor_inv_eq, eqToHom_trans]
    rw [homTo_comp_unitComp_local, ← postCompHom_comp, homTo_whiskerRight, hiso,
      homTo_eqToHom_local]
    dsimp only [forgetEnrichment_to_tensorUnit, forgetEnrichment_to_tensorObj, to_of]
    rw [postCompHom_eId_eHomCast_local]; simp only [Category.assoc]
    (slice_lhs 4 5 => rw [eHomCast_dom_postCompHom_local (vUnit_tensor V c)])
    (slice_lhs 3 4 => rw [← postCompHom_whiskerRight_eTensorHom_local])
    simp only [Category.assoc]
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, traceUnit_comp_postComp_η,
      Category.comp_id, ← unitors_inv_equal, e_tensor_id_assoc,
      ← eId_comp_eHomCast V (vUnit_tensor V c)]; simp only [Category.assoc, eHomCast_trans]
  have hrhs : (homAdjunction adj c).homEquiv (𝟙_ V) (of V c ⊗ 𝟙_ (ForgetEnrichment V C))
        (of V c ◁ Functor.OplaxMonoidal.η F) =
      eId V c ≫ eHomCast V rfl (tensor_vUnit V c).symm := by
    refine (mate_via_tensorLeftHom adj c (𝟙_ V) (of V c ◁ Functor.OplaxMonoidal.η F)).trans ?_
    dsimp only [homFromFunctor_obj]; rw [tensorLeftHom_def, homTo_whiskerLeft]
    dsimp only [forgetEnrichment_to_tensorUnit, forgetEnrichment_to_tensorObj, to_of]
    rw [← Category.assoc (traceUnit adj (𝟙_ V)), leftUnitor_inv_naturality_assoc,
      ← tensorHom_def'_assoc]; simp only [Category.assoc]
    (slice_lhs 4 5 => rw [eHomCast_dom_postCompHom_local (tensor_vUnit V c)])
    (slice_lhs 3 4 => rw [← whiskerLeft_postCompHom_eTensorHom_local]); simp only [Category.assoc]
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      traceUnit_comp_postComp_η, e_tensor_id_assoc, ← eId_comp_eHomCast V (tensor_vUnit V c),
      Category.assoc, eHomCast_trans]
  exact hlhs.trans hrhs.symm

private lemma centerLift_δ_comm (adj : F ⊣ traceFunctor V C) [F.OplaxMonoidal] [adj.IsMonoidal]
    (u v : V) (U : ForgetEnrichment V C) :
    (Functor.OplaxMonoidal.δ F u v ▷ U) ≫
        (((centerLift adj).obj u ⊗ (centerLift adj).obj v).2.β U).hom =
      (((centerLift adj).obj (u ⊗ v)).2.β U).hom ≫ (U ◁ Functor.OplaxMonoidal.δ F u v) := by
  let c := ForgetEnrichment.to V U; let oc := of V c
  let fu := ForgetEnrichment.to V (F.obj u); let fv := ForgetEnrichment.to V (F.obj v)
  let δF := Functor.OplaxMonoidal.δ F u v
  change (δF ▷ oc) ≫ ((α_ (F.obj u) (F.obj v) oc).hom ≫ (F.obj u ◁ halfBraidingInv adj c v) ≫
        (α_ (F.obj u) oc (F.obj v)).inv ≫ (halfBraidingInv adj c u ▷ F.obj v) ≫
        (α_ oc (F.obj u) (F.obj v)).hom) =
    halfBraidingInv adj c (u ⊗ v) ≫ (oc ◁ δF)
  rw [← cancel_epi (halfBraidingHom adj c (u ⊗ v)), halfBraidingHom_comp_inv_assoc,
    ← cancel_mono (α_ oc (F.obj u) (F.obj v)).inv,
    ← cancel_mono (halfBraidingHom adj c u ▷ F.obj v),
    ← cancel_mono (α_ (F.obj u) oc (F.obj v)).hom,
    ← cancel_mono (F.obj u ◁ halfBraidingHom adj c v),
    ← cancel_mono (α_ (F.obj u) (F.obj v) oc).inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
    halfBraidingInv_comp_hom, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc]
  (slice_lhs 4 5 => rw [← MonoidalCategory.whiskerLeft_comp, halfBraidingInv_comp_hom,
    MonoidalCategory.whiskerLeft_id])
  simp only [Category.id_comp, Iso.hom_inv_id, Category.comp_id]
  apply ((homAdjunction adj c).homEquiv (u ⊗ v) ((F.obj u ⊗ F.obj v) ⊗ oc)).injective
  let rhs : oc ⊗ F.obj (u ⊗ v) ⟶ (F.obj u ⊗ F.obj v) ⊗ oc :=
    (oc ◁ δF) ≫ (α_ oc (F.obj u) (F.obj v)).inv ≫ (halfBraidingHom adj c u ▷ F.obj v) ≫
      (α_ (F.obj u) oc (F.obj v)).hom ≫ (F.obj u ◁ halfBraidingHom adj c v) ≫
      (α_ (F.obj u) (F.obj v) oc).inv
  let target : u ⊗ v ⟶ (c ⟶[V] vTensor V (vTensor V fu fv) c) :=
    (ρ_ (u ⊗ v)).inv ≫ ((traceUnit adj u ⊗ₘ traceUnit adj v) ⊗ₘ eId V c) ≫
      (α_ (vUnit V C ⟶[V] fu) (vUnit V C ⟶[V] fv) (c ⟶[V] c)).hom ≫
      ((vUnit V C ⟶[V] fu) ◁ eTensorHom V (vUnit V C) c fv c) ≫
      eTensorHom V (vUnit V C) (vTensor V (vUnit V C) c) fu (vTensor V fv c) ≫
      eHomCast V ((congrArg (vTensor V (vUnit V C)) (vUnit_tensor V c)).trans
        (vUnit_tensor V c)) (vTensor_assoc V fu fv c).symm
  have hlhs : (homAdjunction adj c).homEquiv (u ⊗ v) ((F.obj u ⊗ F.obj v) ⊗ oc)
      (halfBraidingHom adj c (u ⊗ v) ≫ (δF ▷ oc)) = target := by
    refine ((homAdjunction adj c).homEquiv_naturality_right (X := u ⊗ v)
      (Y := F.obj (u ⊗ v) ⊗ oc) (Y' := (F.obj u ⊗ F.obj v) ⊗ oc)
      (halfBraidingHom adj c (u ⊗ v)) (δF ▷ oc)).trans ?_
    rw [homAdjunction_homEquiv_halfBraidingHom, halfBraidingMate_eq_traceUnit]
    dsimp only [homFromFunctor_obj, homFromFunctor_map, to_of]; rw [homTo_whiskerRight]
    dsimp only [oc, to_of, forgetEnrichment_to_tensorObj]; simp only [Category.assoc]
    (slice_lhs 4 5 => rw [eHomCast_dom_postCompHom_local (vUnit_tensor V c)])
    (slice_lhs 3 4 => rw [← postCompHom_whiskerRight_eTensorHom_local])
    simp only [Category.assoc]
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, traceUnit_comp_postComp_δ,
      Category.comp_id, tensorHom_def', comp_whiskerRight, comp_whiskerRight,
      ← tensorHom_def'_assoc]
    simp only [Category.assoc]
    (slice_lhs 4 5 => rw [whiskerRight_eHomCast_eTensorHom_local (vUnit_tensor V (vUnit V C))])
    simp only [Category.assoc]; (slice_lhs 5 6 => simp only [eHomCast_trans])
    (slice_lhs 3 4 => rw [e_tensor_assoc_hom_symm_local])
    simp only [Category.assoc, eHomCast_trans]; rfl
  have hrhs : (homAdjunction adj c).homEquiv (u ⊗ v) ((F.obj u ⊗ F.obj v) ⊗ oc) rhs = target := by
    refine (mate_via_tensorLeftHom adj c (u ⊗ v) rhs).trans ?_
    dsimp only [homFromFunctor_obj, rhs]
    simp only [homTo_comp_unitComp_local, ← postCompHom_comp]
    rw [IsStrictMonoidal.associator_inv_eq, IsStrictMonoidal.associator_hom_eq,
      IsStrictMonoidal.associator_inv_eq, homTo_eqToHom_local, homTo_eqToHom_local,
      homTo_eqToHom_local, homTo_whiskerLeft, homTo_whiskerRight, homTo_whiskerLeft]
    dsimp only [oc, forgetEnrichment_to_tensorObj, to_of]
    rw [postCompHom_eId_eHomCast_local, postCompHom_eId_eHomCast_local,
      postCompHom_eId_eHomCast_local, tensorLeftHom_def, ← Category.assoc (traceUnit adj (u ⊗ v)),
      leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]; simp only [Category.assoc]
    (slice_lhs 4 5 => rw [eHomCast_dom_postCompHom_local (tensor_vUnit V c)])
    (slice_lhs 3 4 => rw [← whiskerLeft_postCompHom_eTensorHom_local]); simp only [Category.assoc]
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      traceUnit_comp_postComp_δ, tensorHom_def, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp, ← tensorHom_def_assoc]; simp only [Category.assoc]
    (slice_lhs 4 5 => rw [whiskerLeft_eHomCast_eTensorHom_local (vUnit_tensor V (vUnit V C))])
    simp only [Category.assoc]; (slice_lhs 3 4 => rw [← e_tensor_assoc_inv_local])
    simp only [Category.assoc, eHomCast_trans]; (slice_lhs 2 3 => rw [associator_inv_naturality])
    have hl' : (λ_ (u ⊗ v)).inv ≫ (α_ (𝟙_ V) u v).inv = (λ_ u).inv ▷ v := by monoidal
    simp only [Category.assoc]; (slice_lhs 1 2 => rw [hl']); simp only [Category.assoc]
    (slice_lhs 5 6 => rw [eHomCast_dom_postCompHom_local
      ((congrArg (vTensor V · (vUnit V C)) (tensor_vUnit V c)).trans (tensor_vUnit V c))])
    (slice_lhs 4 5 => rw [← postCompHom_whiskerRight_eTensorHom_local])
    simp only [Category.assoc]; (slice_lhs 2 3 => rw [tensorHom_def]); simp only [Category.assoc]
    (slice_lhs 3 4 => rw [whisker_exchange]); (slice_lhs 4 5 => rw [whisker_exchange])
    rw [postCompHom_tensor_vUnit_cast_local]; simp only [comp_whiskerRight, Category.assoc]
    (slice_lhs 1 5 => rw [← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight,
      ← comp_whiskerRight, simplify_eId_unit_halfBraidingHom adj c u,
      halfBraidingMate_eq_traceUnit, comp_whiskerRight, comp_whiskerRight, comp_whiskerRight])
    simp only [Category.assoc]; (slice_lhs 4 5 => rw [← comp_whiskerRight, eHomCast_trans])
    (slice_lhs 4 5 => rw [← whisker_exchange])
    (slice_lhs 5 6 => rw [whiskerRight_eHomCast_eTensorHom_local
      ((vUnit_tensor V c).trans (tensor_vUnit V c).symm)])
    (slice_lhs 3 4 => rw [← whisker_exchange]); (slice_lhs 2 3 => rw [← tensorHom_def])
    (slice_lhs 3 4 => rw [e_tensor_assoc_hom_symm_local])
    simp only [Category.assoc, eHomCast_trans]
    (slice_lhs 6 7 => rw [eHomCast_dom_postCompHom_local])
    (slice_lhs 5 6 => rw [← whiskerLeft_postCompHom_eTensorHom_local]); simp only [Category.assoc]
    (slice_lhs 2 3 => rw [associator_naturality]); simp only [Category.assoc]
    (slice_lhs 3 4 => rw [tensorHom_def]); simp only [Category.assoc]
    have ht : ((ρ_ u).inv ▷ v) ≫ (α_ u (𝟙_ V) v).hom ≫ (traceUnit adj u ▷ (𝟙_ V ⊗ v)) =
        (traceUnit adj u ▷ v) ≫ ((vUnit V C ⟶[V] fu) ◁ (λ_ v).inv) := by
      have htri : ((ρ_ u).inv ▷ v) ≫ (α_ u (𝟙_ V) v).hom = u ◁ (λ_ v).inv := by monoidal
      rw [← Category.assoc, htri, whisker_exchange]
    (slice_lhs 1 3 => rw [ht]); rw [postCompHom_tensor_vUnit_cast_local]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    (slice_lhs 2 6 => rw [← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, simplify_eId_unit_halfBraidingHom adj c v,
      halfBraidingMate_eq_traceUnit, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp])
    simp only [Category.assoc]
    (slice_lhs 5 6 => rw [← MonoidalCategory.whiskerLeft_comp, eHomCast_trans])
    (slice_lhs 5 6 => rw [whiskerLeft_eHomCast_eTensorHom_local
      ((vUnit_tensor V c).trans (tensor_vUnit V c).symm)])
    simp only [Category.assoc, eHomCast_trans]; (slice_lhs 1 2 => rw [← whisker_exchange])
    (slice_lhs 2 3 => rw [← tensorHom_def])
    have hρ : u ◁ (ρ_ v).inv = (ρ_ (u ⊗ v)).inv ≫ (α_ u v (𝟙_ V)).hom := by monoidal
    rw [hρ]; simp only [Category.assoc]; (slice_lhs 2 3 => rw [← associator_naturality])
    simp only [Category.assoc]; rfl
  exact hlhs.trans hrhs.symm

/-- `centerLift adj` is an oplax monoidal functor `V ⥤ Center (ForgetEnrichment V C)`
lifting `F.OplaxMonoidal` (Lemma 5.2, `enriched.tex:2595`). -/
instance instOplaxMonoidalCenterLift (adj : F ⊣ traceFunctor V C)
    [F.OplaxMonoidal] [adj.IsMonoidal] : (centerLift adj).OplaxMonoidal where
  η := ⟨Functor.OplaxMonoidal.η F, fun U ↦ by exact centerLift_η_comm adj U⟩
  δ u v := ⟨Functor.OplaxMonoidal.δ F u v, fun U ↦ by exact centerLift_δ_comm adj u v U⟩
  δ_natural_left f X' := Center.ext _ _ <|
    Functor.OplaxMonoidal.δ_natural_left (F := F) f X'
  δ_natural_right X' f := Center.ext _ _ <|
    Functor.OplaxMonoidal.δ_natural_right (F := F) X' f
  oplax_associativity X Y Z := Center.ext _ _ <|
    Functor.OplaxMonoidal.oplax_associativity (F := F) X Y Z
  oplax_left_unitality X := Center.ext _ _ <| by
    dsimp only [Center.comp_f, Center.whiskerRight_f, centerLift_obj_fst, centerLift_map_f]
    rw [Center.leftUnitor_inv_f]; exact Functor.OplaxMonoidal.oplax_left_unitality (F := F) X
  oplax_right_unitality X := Center.ext _ _ <| by
    dsimp only [Center.comp_f, Center.whiskerLeft_f, centerLift_obj_fst, centerLift_map_f]
    rw [Center.rightUnitor_inv_f]; exact Functor.OplaxMonoidal.oplax_right_unitality (F := F) X

@[simp] theorem centerLift_η_f (adj : F ⊣ traceFunctor V C) [F.OplaxMonoidal] [adj.IsMonoidal] :
    (Functor.OplaxMonoidal.η (centerLift adj)).f = Functor.OplaxMonoidal.η F := rfl
@[simp] theorem centerLift_δ_f (adj : F ⊣ traceFunctor V C) [F.OplaxMonoidal] [adj.IsMonoidal]
    (u v : V) :
    (Functor.OplaxMonoidal.δ (centerLift adj) u v).f = Functor.OplaxMonoidal.δ F u v := rfl

end CenterLift

section ReversedCenter

/-- The Drinfeld center of `T` equipped with `BraidedCategory.reverseBraiding`, whose braiding
`(β_ X Y).hom` is `(β_ Y.toCenter X.toCenter).inv`, matching Morrison–Penneys' convention
$e_{c, \mathcal{F}(v)} : c \otimes \mathcal{F}(v) \to \mathcal{F}(v) \otimes c$. -/
structure RevCenter (T : Type u₁) [Category.{w} T] [MonoidalCategory T] : Type (max u₁ w) where
  /-- Construct an object of `RevCenter T` from an object of `Center T`. -/
  of ::
  /-- The underlying object in `Center T`. -/
  toCenter : Center T

namespace RevCenter

section Category

variable {T : Type u₁} [Category.{w} T] [MonoidalCategory T]

/-- Morphisms in `RevCenter T` are morphisms between the underlying objects in `Center T`. -/
@[ext] structure Hom (X Y : RevCenter T) : Type w where
  /-- Underlying morphism in `Center T`. -/
  toHom : X.toCenter ⟶ Y.toCenter

instance : Quiver (RevCenter T) where Hom := Hom

@[ext] theorem ext {X Y : RevCenter T} (f g : X ⟶ Y) (w : f.toHom = g.toHom) : f = g := by
  cases f; cases g; congr

instance : Category (RevCenter T) where
  id X := ⟨𝟙 X.toCenter⟩
  comp f g := ⟨f.toHom ≫ g.toHom⟩

@[simp] theorem id_toHom (X : RevCenter T) : (𝟙 X : X ⟶ X).toHom = 𝟙 X.toCenter := rfl
@[simp] theorem comp_toHom {X Y Z : RevCenter T} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toHom = f.toHom ≫ g.toHom := rfl

noncomputable instance : MonoidalCategory (RevCenter T) where
  tensorObj X Y := ⟨X.toCenter ⊗ Y.toCenter⟩
  whiskerLeft X _ _ g := ⟨X.toCenter ◁ g.toHom⟩
  whiskerRight f Y := ⟨f.toHom ▷ Y.toCenter⟩
  tensorHom f g := ⟨f.toHom ⊗ₘ g.toHom⟩
  tensorUnit := ⟨𝟙_ (Center T)⟩
  associator X Y Z :=
    { hom := ⟨(α_ X.toCenter Y.toCenter Z.toCenter).hom⟩
      inv := ⟨(α_ X.toCenter Y.toCenter Z.toCenter).inv⟩ }
  leftUnitor X := { hom := ⟨(λ_ X.toCenter).hom⟩, inv := ⟨(λ_ X.toCenter).inv⟩ }
  rightUnitor X := { hom := ⟨(ρ_ X.toCenter).hom⟩, inv := ⟨(ρ_ X.toCenter).inv⟩ }
  tensorHom_def _ _ := by apply RevCenter.ext; simp [tensorHom_def]
  id_tensorHom_id _ _ := by apply RevCenter.ext; simp
  tensorHom_comp_tensorHom _ _ _ _ := by apply RevCenter.ext; simp
  whiskerLeft_id _ _ := by apply RevCenter.ext; simp
  id_whiskerRight _ _ := by apply RevCenter.ext; simp
  associator_naturality _ _ _ := by apply RevCenter.ext; simp
  leftUnitor_naturality _ := by apply RevCenter.ext; simp
  rightUnitor_naturality _ := by apply RevCenter.ext; simp
  pentagon _ _ _ _ := by apply RevCenter.ext; simp
  triangle _ _ := by apply RevCenter.ext; simp

@[simp] theorem tensor_toCenter (X Y : RevCenter T) :
    (X ⊗ Y).toCenter = X.toCenter ⊗ Y.toCenter := rfl
@[simp] theorem tensorUnit_toCenter : (𝟙_ (RevCenter T)).toCenter = 𝟙_ (Center T) := rfl
@[simp] theorem whiskerLeft_toHom (X : RevCenter T) {Y₁ Y₂ : RevCenter T} (f : Y₁ ⟶ Y₂) :
    (X ◁ f).toHom = X.toCenter ◁ f.toHom := rfl
@[simp] theorem whiskerRight_toHom {X₁ X₂ : RevCenter T} (f : X₁ ⟶ X₂) (Y : RevCenter T) :
    (f ▷ Y).toHom = f.toHom ▷ Y.toCenter := rfl
@[simp] theorem tensorHom_toHom {X₁ Y₁ X₂ Y₂ : RevCenter T} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).toHom = f.toHom ⊗ₘ g.toHom := rfl
@[simp] theorem associator_hom_toHom (X Y Z : RevCenter T) :
    (α_ X Y Z).hom.toHom = (α_ X.toCenter Y.toCenter Z.toCenter).hom := rfl
@[simp] theorem associator_inv_toHom (X Y Z : RevCenter T) :
    (α_ X Y Z).inv.toHom = (α_ X.toCenter Y.toCenter Z.toCenter).inv := rfl
@[simp] theorem leftUnitor_hom_toHom (X : RevCenter T) :
    (λ_ X).hom.toHom = (λ_ X.toCenter).hom := rfl
@[simp] theorem leftUnitor_inv_toHom (X : RevCenter T) :
    (λ_ X).inv.toHom = (λ_ X.toCenter).inv := rfl
@[simp] theorem rightUnitor_hom_toHom (X : RevCenter T) :
    (ρ_ X).hom.toHom = (ρ_ X.toCenter).hom := rfl
@[simp] theorem rightUnitor_inv_toHom (X : RevCenter T) :
    (ρ_ X).inv.toHom = (ρ_ X.toCenter).inv := rfl

noncomputable instance : BraidedCategory (RevCenter T) where
  braiding X Y :=
    { hom := ⟨(β_ Y.toCenter X.toCenter).inv⟩, inv := ⟨(β_ Y.toCenter X.toCenter).hom⟩ }
  braiding_naturality_right X {_ _} f :=
    RevCenter.ext _ _ (BraidedCategory.braiding_inv_naturality_right X.toCenter f.toHom)
  braiding_naturality_left {_ _} f Z :=
    RevCenter.ext _ _ (BraidedCategory.braiding_inv_naturality_left f.toHom Z.toCenter)
  hexagon_forward X Y Z :=
    RevCenter.ext _ _ (BraidedCategory.hexagon_reverse_inv Y.toCenter Z.toCenter X.toCenter)
  hexagon_reverse X Y Z :=
    RevCenter.ext _ _ (BraidedCategory.hexagon_forward_inv Z.toCenter X.toCenter Y.toCenter)

@[simp] theorem braiding_hom_toHom (X Y : RevCenter T) :
    (β_ X Y).hom.toHom = (β_ Y.toCenter X.toCenter).inv := rfl
@[simp] theorem braiding_inv_toHom (X Y : RevCenter T) :
    (β_ X Y).inv.toHom = (β_ Y.toCenter X.toCenter).hom := rfl

noncomputable instance instRightRigid [RigidCategory T] : RightRigidCategory (RevCenter T) where
  rightDual X :=
    { rightDual := ⟨X.toCenterᘁ⟩
      exact :=
        { coevaluation' := ⟨η_ X.toCenter X.toCenterᘁ⟩, evaluation' := ⟨ε_ X.toCenter X.toCenterᘁ⟩
          coevaluation_evaluation' := RevCenter.ext _ _ (by
            simpa only [comp_toHom, whiskerLeft_toHom, whiskerRight_toHom, associator_inv_toHom,
              rightUnitor_hom_toHom, leftUnitor_inv_toHom] using
              ExactPairing.coevaluation_evaluation X.toCenter (X.toCenterᘁ))
          evaluation_coevaluation' := RevCenter.ext _ _ (by
            simpa only [comp_toHom, whiskerLeft_toHom, whiskerRight_toHom, associator_hom_toHom,
              leftUnitor_hom_toHom, rightUnitor_inv_toHom] using
              ExactPairing.evaluation_coevaluation X.toCenter (X.toCenterᘁ)) } }

noncomputable instance instRigid [RigidCategory T] : RigidCategory (RevCenter T) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

variable (T)

/-- Underlying-center functor `RevCenter T ⥤ Center T`. -/
@[expose] def toCenterFunctor : RevCenter T ⥤ Center T where obj X := X.toCenter; map f := f.toHom

noncomputable instance : (toCenterFunctor T).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ (Center T)), μIso := fun X Y ↦ Iso.refl (X.toCenter ⊗ Y.toCenter)
      μIso_hom_natural_left := fun _ _ ↦ by dsimp [toCenterFunctor]; simp
      μIso_hom_natural_right := fun _ _ ↦ by dsimp [toCenterFunctor]; simp
      associativity := fun _ _ _ ↦ by dsimp [toCenterFunctor]; simp
      left_unitality := fun _ ↦ by dsimp [toCenterFunctor]; simp
      right_unitality := fun _ ↦ by dsimp [toCenterFunctor]; simp }

@[simp] theorem toCenterFunctor_ε : Functor.LaxMonoidal.ε (toCenterFunctor T) = 𝟙 _ := rfl
@[simp] theorem toCenterFunctor_η : Functor.OplaxMonoidal.η (toCenterFunctor T) = 𝟙 _ := rfl
@[simp] theorem toCenterFunctor_μ (X Y : RevCenter T) :
    Functor.LaxMonoidal.μ (toCenterFunctor T) X Y = 𝟙 _ := rfl
@[simp] theorem toCenterFunctor_δ (X Y : RevCenter T) :
    Functor.OplaxMonoidal.δ (toCenterFunctor T) X Y = 𝟙 _ := rfl

/-- Inclusion functor `Center T ⥤ RevCenter T`. -/
@[expose] def ofCenterFunctor : Center T ⥤ RevCenter T where obj X := ⟨X⟩; map f := ⟨f⟩

@[simp] theorem ofCenterFunctor_obj (X : Center T) :
    (ofCenterFunctor T).obj X = ⟨X⟩ := rfl
@[simp] theorem ofCenterFunctor_map {X Y : Center T} (f : X ⟶ Y) :
    (ofCenterFunctor T).map f = ⟨f⟩ := rfl

/-- Forgetful strong monoidal functor `RevCenter T ⥤ T` (`R` in Morrison–Penneys). -/
@[expose] def forget : RevCenter T ⥤ T := toCenterFunctor T ⋙ Center.forget T

noncomputable instance : (forget T).Monoidal :=
  inferInstanceAs ((toCenterFunctor T ⋙ Center.forget T).Monoidal)

instance : (forget T).ReflectsIsomorphisms where
  reflects f hf := by
    have : IsIso f.toHom.f := hf; have : IsIso f.toHom := Center.isIso_of_f_isIso f.toHom
    exact ⟨⟨inv f.toHom⟩, RevCenter.ext _ _ (by simp), RevCenter.ext _ _ (by simp)⟩

@[simp] theorem forget_obj (X : RevCenter T) : (forget T).obj X = X.toCenter.1 := rfl
@[simp] theorem forget_map {X Y : RevCenter T} (f : X ⟶ Y) : (forget T).map f = f.toHom.f := rfl
@[simp] theorem forget_ε : Functor.LaxMonoidal.ε (forget T) = 𝟙 (𝟙_ T) :=
  (Functor.LaxMonoidal.comp_ε (toCenterFunctor T) (Center.forget T)).trans <|
    (congrArg₂ (· ≫ ·) (Center.forget_ε T) ((Center.forget T).map_id (𝟙_ (Center T)))).trans
      (Category.id_comp _)
@[simp] theorem forget_η : Functor.OplaxMonoidal.η (forget T) = 𝟙 (𝟙_ T) :=
  (Functor.OplaxMonoidal.comp_η (toCenterFunctor T) (Center.forget T)).trans <|
    (congrArg₂ (· ≫ ·) ((Center.forget T).map_id (𝟙_ (Center T))) (Center.forget_η T)).trans
      (Category.id_comp _)
@[simp] theorem forget_μ (X Y : RevCenter T) :
    Functor.LaxMonoidal.μ (forget T) X Y = 𝟙 (X.toCenter.1 ⊗ Y.toCenter.1) :=
  (Functor.LaxMonoidal.comp_μ (toCenterFunctor T) (Center.forget T) X Y).trans <|
    (congrArg₂ (· ≫ ·) (Center.forget_μ X.toCenter Y.toCenter)
      ((Center.forget T).map_id (X.toCenter ⊗ Y.toCenter))).trans (Category.id_comp _)
@[simp] theorem forget_δ (X Y : RevCenter T) :
    Functor.OplaxMonoidal.δ (forget T) X Y = 𝟙 (X.toCenter.1 ⊗ Y.toCenter.1) :=
  (Functor.OplaxMonoidal.comp_δ (toCenterFunctor T) (Center.forget T) X Y).trans <|
    (congrArg₂ (· ≫ ·) ((Center.forget T).map_id (X.toCenter ⊗ Y.toCenter))
      (Center.forget_δ X.toCenter Y.toCenter)).trans (Category.id_comp _)

/-- Lift any functor `G : V ⥤ Center T` to `V ⥤ RevCenter T`. -/
@[expose] def liftFunctor {V : Type v} [Category.{v₂} V] (G : V ⥤ Center T) : V ⥤ RevCenter T :=
  G ⋙ ofCenterFunctor T

end Category

end RevCenter

end ReversedCenter

section OplaxCenterLift

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} [VMonoidalCategory V C] [RigidVMonoidal V C] {F : V ⥤ ForgetEnrichment V C}

/-- Lift of $\mathcal{F} : \mathcal{V} \to \mathcal{C}^{\mathcal{V}}$ into the reversed
Drinfeld center `RevCenter (ForgetEnrichment V C)` (Lemma 5.2, `enriched.tex:2595`). -/
@[expose] def oplaxCenterLift (adj : F ⊣ traceFunctor V C) :
    V ⥤ RevCenter (ForgetEnrichment V C) :=
  RevCenter.liftFunctor (ForgetEnrichment V C) (centerLift adj)

@[simp] theorem oplaxCenterLift_obj_toCenter (adj : F ⊣ traceFunctor V C) (v : V) :
    ((oplaxCenterLift adj).obj v).toCenter = (centerLift adj).obj v := rfl
@[simp] theorem oplaxCenterLift_map_toHom (adj : F ⊣ traceFunctor V C) {u v : V} (g : u ⟶ v) :
    ((oplaxCenterLift adj).map g).toHom = (centerLift adj).map g := rfl

/-- `oplaxCenterLift adj` is oplax monoidal, lifting `F.OplaxMonoidal`. -/
noncomputable instance instOplaxMonoidalOplaxCenterLift (adj : F ⊣ traceFunctor V C)
    [F.OplaxMonoidal] [adj.IsMonoidal] : (oplaxCenterLift adj).OplaxMonoidal where
  η := ⟨Functor.OplaxMonoidal.η (centerLift adj)⟩
  δ u v := ⟨Functor.OplaxMonoidal.δ (centerLift adj) u v⟩
  δ_natural_left f X' := RevCenter.ext _ _ <|
    Functor.OplaxMonoidal.δ_natural_left (F := centerLift adj) f X'
  δ_natural_right X' f := RevCenter.ext _ _ <|
    Functor.OplaxMonoidal.δ_natural_right (F := centerLift adj) X' f
  oplax_associativity X Y Z := RevCenter.ext _ _ <|
    Functor.OplaxMonoidal.oplax_associativity (F := centerLift adj) X Y Z
  oplax_left_unitality X := RevCenter.ext _ _ <|
    Functor.OplaxMonoidal.oplax_left_unitality (F := centerLift adj) X
  oplax_right_unitality X := RevCenter.ext _ _ <|
    Functor.OplaxMonoidal.oplax_right_unitality (F := centerLift adj) X

@[simp] theorem oplaxCenterLift_η_toHom_f (adj : F ⊣ traceFunctor V C)
    [F.OplaxMonoidal] [adj.IsMonoidal] :
    (Functor.OplaxMonoidal.η (oplaxCenterLift adj)).toHom.f = Functor.OplaxMonoidal.η F := rfl
@[simp] theorem oplaxCenterLift_δ_toHom_f (adj : F ⊣ traceFunctor V C)
    [F.OplaxMonoidal] [adj.IsMonoidal] (u v : V) :
    (Functor.OplaxMonoidal.δ (oplaxCenterLift adj) u v).toHom.f =
      Functor.OplaxMonoidal.δ F u v := rfl

theorem oplaxCenterLift_forget_eq (adj : F ⊣ traceFunctor V C) :
    oplaxCenterLift adj ⋙ RevCenter.forget (ForgetEnrichment V C) = F :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ by
    change F.map f = 𝟙 _ ≫ F.map f ≫ 𝟙 _; simp only [Category.id_comp, Category.comp_id]

theorem oplaxCenterLift_forget_η (adj : F ⊣ traceFunctor V C) [F.OplaxMonoidal] [adj.IsMonoidal] :
    Functor.OplaxMonoidal.η (oplaxCenterLift adj ⋙ RevCenter.forget (ForgetEnrichment V C)) =
      Functor.OplaxMonoidal.η F := by
  rw [Functor.OplaxMonoidal.comp_η, RevCenter.forget_map, oplaxCenterLift_η_toHom_f,
    RevCenter.forget_η]; exact Category.comp_id _

theorem oplaxCenterLift_forget_δ (adj : F ⊣ traceFunctor V C) [F.OplaxMonoidal] [adj.IsMonoidal]
    (u v : V) :
    Functor.OplaxMonoidal.δ (oplaxCenterLift adj ⋙ RevCenter.forget (ForgetEnrichment V C)) u v =
      Functor.OplaxMonoidal.δ F u v := by
  rw [Functor.OplaxMonoidal.comp_δ, RevCenter.forget_map, oplaxCenterLift_δ_toHom_f,
    RevCenter.forget_δ]; exact Category.comp_id _

instance isIso_oplaxCenterLift_η (adj : F ⊣ traceFunctor V C) [F.OplaxMonoidal] [adj.IsMonoidal]
    [IsIso (Functor.OplaxMonoidal.η F)] :
    IsIso (Functor.OplaxMonoidal.η (oplaxCenterLift adj)) := by
  have : IsIso ((RevCenter.forget (ForgetEnrichment V C)).map
      (Functor.OplaxMonoidal.η (oplaxCenterLift adj))) := by
    change IsIso (Functor.OplaxMonoidal.η F); infer_instance
  exact isIso_of_reflects_iso _ (RevCenter.forget (ForgetEnrichment V C))

theorem isIso_oplaxCenterLift_η_iff (adj : F ⊣ traceFunctor V C)
    [F.OplaxMonoidal] [adj.IsMonoidal] :
    IsIso (Functor.OplaxMonoidal.η (oplaxCenterLift adj)) ↔ IsIso (Functor.OplaxMonoidal.η F) :=
  ⟨fun _ ↦ by
    have h := (RevCenter.forget (ForgetEnrichment V C)).map_isIso
      (Functor.OplaxMonoidal.η (oplaxCenterLift adj))
    change IsIso (Functor.OplaxMonoidal.η F) at h; exact h, fun _ ↦ inferInstance⟩

end OplaxCenterLift

section MateOfTensorProduct

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} [VMonoidalCategory V C] {F : V ⥤ ForgetEnrichment V C}

private lemma tensorRightHom_tensorLeftHom_eComp (a b c d : C) :
    (tensorRightHom V a b (eId V c) ⊗ₘ tensorLeftHom V c d (eId V b)) ≫
        eComp V (vTensor V a c) (vTensor V b c) (vTensor V b d) =
      eTensorHom V a c b d := by
  rw [tensorRightHom_def, tensorLeftHom_def, ← tensorHom_comp_tensorHom_assoc,
    ← tensorHom_comp_tensorHom_assoc, e_braided_interchange V a b b c c d]
  have hnat : (((a ⟶[V] b) ◁ eId V c) ⊗ₘ (eId V b ▷ (c ⟶[V] d))) ≫
        tensorμ (a ⟶[V] b) (c ⟶[V] c) (b ⟶[V] b) (c ⟶[V] d) =
      tensorμ (a ⟶[V] b) (𝟙_ V) (𝟙_ V) (c ⟶[V] d) ≫
        (((a ⟶[V] b) ◁ eId V b) ⊗ₘ (eId V c ▷ (c ⟶[V] d))) := by
    simpa only [tensorHom_id, id_tensorHom] using
      tensorμ_natural (𝟙 (a ⟶[V] b)) (eId V c) (eId V b) (𝟙 (c ⟶[V] d))
  have hunit : ((ρ_ (a ⟶[V] b)).inv ⊗ₘ (λ_ (c ⟶[V] d)).inv) ≫
        tensorμ (a ⟶[V] b) (𝟙_ V) (𝟙_ V) (c ⟶[V] d) =
      (ρ_ (a ⟶[V] b)).inv ⊗ₘ (λ_ (c ⟶[V] d)).inv := by
    dsimp [tensorμ]; simp only [braiding_tensorUnit_left]; monoidal
  (slice_lhs 2 3 => rw [hnat]); (slice_lhs 1 2 => rw [hunit])
  rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc,
    e_comp_id, e_id_comp, id_tensorHom_id, Category.id_comp]

variable [RigidVMonoidal V C]

private lemma homAdjunction_homEquiv_halfBraiding_evalMor (adj : F ⊣ traceFunctor V C)
    (a b c : C) :
    (homAdjunction adj (vTensor V a c)).homEquiv (a ⟶[V] b) (of V (vTensor V b c))
        (((α_ (of V a) (of V c) (F.obj (a ⟶[V] b))).hom ≫
          (of V a ◁ halfBraidingHom adj c (a ⟶[V] b)) ≫
          (α_ (of V a) (F.obj (a ⟶[V] b)) (of V c)).inv ≫ (evalMor adj a b ▷ of V c) :
            of V (vTensor V a c) ⊗ F.obj (a ⟶[V] b) ⟶ of V (vTensor V b c))) =
      tensorRightHom V a b (eId V c) := by
  let u := (a ⟶[V] b); let fu := ForgetEnrichment.to V (F.obj u)
  let hb' : 𝟙_ V ⟶ (vTensor V c fu ⟶[V] vTensor V fu c) :=
    homTo V (X := of V c ⊗ F.obj u) (Y := F.obj u ⊗ of V c) (halfBraidingHom adj c u)
  let ev' : 𝟙_ V ⟶ (vTensor V a fu ⟶[V] b) :=
    homTo V (X := of V a ⊗ F.obj u) (Y := of V b) (evalMor adj a b)
  let f : of V (vTensor V a c) ⊗ F.obj u ⟶ of V (vTensor V b c) :=
    (α_ (of V a) (of V c) (F.obj u)).hom ≫ (of V a ◁ halfBraidingHom adj c u) ≫
      (α_ (of V a) (F.obj u) (of V c)).inv ≫ (evalMor adj a b ▷ of V c)
  change (homAdjunction adj (vTensor V a c)).homEquiv u (of V (vTensor V b c)) f =
    tensorRightHom V a b (eId V c)
  refine (mate_via_tensorLeftHom adj (vTensor V a c) u f).trans ?_
  dsimp only [homFromFunctor_obj, f]; simp only [homTo_comp_unitComp_local, ← postCompHom_comp]
  rw [IsStrictMonoidal.associator_hom_eq, IsStrictMonoidal.associator_inv_eq, homTo_eqToHom_local,
    homTo_eqToHom_local, homTo_whiskerLeft, homTo_whiskerRight]
  dsimp only [forgetEnrichment_to_tensorObj, to_of]
  rw [postCompHom_eId_eHomCast_local, postCompHom_eId_eHomCast_local,
    ← tensorLeftHom_eId_comp_local a c (vUnit V C) fu]
  simp only [Category.assoc]; (slice_lhs 4 6 => simp only [eHomCast_trans])
  (slice_lhs 3 4 => rw [← eHomCast_tensorLeftHom_local (tensor_vUnit V c) rfl])
  simp only [Category.assoc]
  (slice_lhs 4 5 => rw [← postCompHom_tensorLeftHom V c hb' (eId V a)])
  (slice_lhs 1 4 => rw [mate_halfBraidingHom_local]); rw [halfBraidingMate_eq_tensorRightHom]
  simp only [Category.assoc]
  (slice_lhs 3 4 => rw [eHomCast_tensorLeftHom_local (vUnit_tensor V c) rfl])
  (slice_lhs 2 3 => rw [← tensorLeftHom_tensorRightHom_comm_local a c (vUnit V C) fu])
  simp only [Category.assoc]; (slice_lhs 4 6 => simp only [eHomCast_trans])
  (slice_lhs 3 4 => rw [← eHomCast_tensorRightHom_local (tensor_vUnit V a) rfl])
  simp only [Category.assoc]
  (slice_lhs 4 5 => rw [← postCompHom_tensorRightHom V a ev' (eId V c)])
  (slice_lhs 1 4 => rw [mate_evalMor_local]); rw [Category.id_comp]

private lemma homAdjunction_homEquiv_whiskerLeft_evalMor (adj : F ⊣ traceFunctor V C)
    (b c d : C) :
    (homAdjunction adj (vTensor V b c)).homEquiv (c ⟶[V] d) (of V (vTensor V b d))
        (((α_ (of V b) (of V c) (F.obj (c ⟶[V] d))).hom ≫ (of V b ◁ evalMor adj c d) :
            of V (vTensor V b c) ⊗ F.obj (c ⟶[V] d) ⟶ of V (vTensor V b d))) =
      tensorLeftHom V c d (eId V b) := by
  let v := (c ⟶[V] d); let fv := ForgetEnrichment.to V (F.obj v)
  let ev' : 𝟙_ V ⟶ (vTensor V c fv ⟶[V] d) :=
    homTo V (X := of V c ⊗ F.obj v) (Y := of V d) (evalMor adj c d)
  let g : of V (vTensor V b c) ⊗ F.obj v ⟶ of V (vTensor V b d) :=
    (α_ (of V b) (of V c) (F.obj v)).hom ≫ (of V b ◁ evalMor adj c d)
  refine (mate_via_tensorLeftHom adj (vTensor V b c) v g).trans ?_
  dsimp only [homFromFunctor_obj, g]; simp only [homTo_comp_unitComp_local, ← postCompHom_comp]
  rw [IsStrictMonoidal.associator_hom_eq, homTo_eqToHom_local,
    homTo_whiskerLeft V (of V b) (evalMor adj c d)]
  dsimp only [forgetEnrichment_to_tensorObj, to_of]
  rw [postCompHom_eId_eHomCast_local, ← tensorLeftHom_eId_comp_local b c (vUnit V C) fv]
  simp only [Category.assoc]; (slice_lhs 4 6 => simp only [eHomCast_trans])
  (slice_lhs 3 4 => rw [← eHomCast_tensorLeftHom_local (tensor_vUnit V c) rfl])
  simp only [Category.assoc]
  (slice_lhs 4 5 => rw [← postCompHom_tensorLeftHom V c ev' (eId V b)])
  (slice_lhs 1 4 => rw [mate_evalMor_local]); rw [Category.id_comp]

/-- Proposition 5.3 (`enriched.tex:2598-2622`): the inverse mate of
`eTensorHom V a c b d` under `homAdjunction adj (vTensor V a c)` factors through `δ F`,
`halfBraidingHom adj c (a ⟶[V] b)`, and `evalMor adj a b ⊗ₘ evalMor adj c d`. -/
theorem homAdjunction_homEquiv_symm_eTensorHom (adj : F ⊣ traceFunctor V C)
    [F.OplaxMonoidal] [adj.IsMonoidal] (a b c d : C) :
    ((homAdjunction adj (vTensor V a c)).homEquiv ((a ⟶[V] b) ⊗ (c ⟶[V] d))
        (of V (vTensor V b d))).symm (eTensorHom V a c b d) =
      (of V (vTensor V a c) ◁ Functor.OplaxMonoidal.δ F (a ⟶[V] b) (c ⟶[V] d)) ≫
        (α_ (of V a) (of V c) (F.obj (a ⟶[V] b) ⊗ F.obj (c ⟶[V] d))).hom ≫
        (of V a ◁ (α_ (of V c) (F.obj (a ⟶[V] b)) (F.obj (c ⟶[V] d))).inv) ≫
        (of V a ◁ (halfBraidingHom adj c (a ⟶[V] b) ▷ F.obj (c ⟶[V] d))) ≫
        (of V a ◁ (α_ (F.obj (a ⟶[V] b)) (of V c) (F.obj (c ⟶[V] d))).hom) ≫
        (α_ (of V a) (F.obj (a ⟶[V] b)) (of V c ⊗ F.obj (c ⟶[V] d))).inv ≫
        (evalMor adj a b ⊗ₘ evalMor adj c d) := by
  let u := (a ⟶[V] b); let v := (c ⟶[V] d)
  let oa := of V a; let ob := of V b; let oc := of V c; let fu := F.obj u; let fv := F.obj v
  let f : of V (vTensor V a c) ⊗ fu ⟶ of V (vTensor V b c) := (α_ oa oc fu).hom ≫
    (oa ◁ halfBraidingHom adj c u) ≫ (α_ oa fu oc).inv ≫ (evalMor adj a b ▷ oc)
  let g : of V (vTensor V b c) ⊗ fv ⟶ of V (vTensor V b d) :=
    (α_ ob oc fv).hom ≫ (ob ◁ evalMor adj c d)
  have hcomp : (of V (vTensor V a c) ◁ Functor.OplaxMonoidal.δ F u v) ≫
        (α_ (of V (vTensor V a c)) fu fv).inv ≫ (f ▷ fv) ≫ g =
      (of V (vTensor V a c) ◁ Functor.OplaxMonoidal.δ F u v) ≫ (α_ oa oc (fu ⊗ fv)).hom ≫
        (oa ◁ (α_ oc fu fv).inv) ≫ (oa ◁ (halfBraidingHom adj c u ▷ fv)) ≫
        (oa ◁ (α_ fu oc fv).hom) ≫ (α_ oa fu (oc ⊗ fv)).inv ≫
        (evalMor adj a b ⊗ₘ evalMor adj c d) := by
    congr 1; dsimp only [f, g, forgetEnrichment_tensorObj]
    simp only [comp_whiskerRight, Category.assoc]
    have hmid : (oa ◁ halfBraidingHom adj c u) ▷ fv = (α_ oa (oc ⊗ fu) fv).hom ≫
        (oa ◁ (halfBraidingHom adj c u ▷ fv)) ≫ (α_ oa (fu ⊗ oc) fv).inv := by
      rw [← Category.comp_id ((oa ◁ halfBraidingHom adj c u) ▷ fv),
        ← Iso.hom_inv_id (α_ oa (fu ⊗ oc) fv), associator_naturality_middle_assoc]
    have hleft : ((evalMor adj a b ▷ oc) ▷ fv) ≫ (α_ ob oc fv).hom =
        (α_ (oa ⊗ fu) oc fv).hom ≫ (evalMor adj a b ▷ (oc ⊗ fv)) :=
      associator_naturality_left (evalMor adj a b) oc fv
    rw [hmid]; simp only [Category.assoc]; (slice_lhs 7 8 => rw [hleft])
    have h1 : (α_ (of V (vTensor V a c)) fu fv).inv ≫ ((α_ oa oc fu).hom ▷ fv) ≫
          (α_ oa (oc ⊗ fu) fv).hom = (α_ oa oc (fu ⊗ fv)).hom ≫ (oa ◁ (α_ oc fu fv).inv) := by
      change (α_ (oa ⊗ oc) fu fv).inv ≫ _ = _; monoidal
    have h2 : (α_ oa (fu ⊗ oc) fv).inv ≫ ((α_ oa fu oc).inv ▷ fv) ≫ (α_ (oa ⊗ fu) oc fv).hom =
        (oa ◁ (α_ fu oc fv).hom) ≫ (α_ oa fu (oc ⊗ fv)).inv := by monoidal
    (slice_lhs 1 3 => rw [h1]); (slice_lhs 4 6 => rw [h2])
    simp only [Category.assoc, tensorHom_def]; dsimp only [ob]
  rw [← hcomp]
  refine ((homAdjunction adj (vTensor V a c)).homEquiv (u ⊗ v)
    (of V (vTensor V b d))).symm_apply_eq.mpr ?_
  symm; refine (homAdjunction_homEquiv_comp adj f g).trans ?_; dsimp only [u, v, f, g]
  rw [homAdjunction_homEquiv_halfBraiding_evalMor, homAdjunction_homEquiv_whiskerLeft_evalMor]
  exact tensorRightHom_tensorLeftHom_eComp a b c d

end MateOfTensorProduct

section BraidedLift

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} [VMonoidalCategory V C] [RigidVMonoidal V C] {F : V ⥤ ForgetEnrichment V C}

private lemma homAdjunction_vUnit_homEquiv_id (adj : F ⊣ traceFunctor V C) (w : V) :
    (homAdjunction adj (vUnit V C)).homEquiv w (F.obj w) (λ_ (F.obj w)).hom =
      traceUnit adj w := by
  rw [homAdjunction_homEquiv, show (λ_ (F.obj w)).hom = eqToHom
      (IsStrictMonoidal.tensorUnit_tensorObj (F.obj w))
    from IsStrictMonoidal.leftUnitor_hom_eq (F.obj w), homTo_eqToHom_local]
  dsimp only [forgetEnrichment_to_tensorUnit, forgetEnrichment_to_tensorObj, to_of]
  rw [postCompHom_eId_eHomCast_local]
  change (λ_ w).inv ≫ (eId V (vUnit V C) ⊗ₘ traceUnit adj w) ≫
      eTensorHom V (vUnit V C) (vUnit V C) (vUnit V C) (ForgetEnrichment.to V (F.obj w)) ≫
      eHomCast V (tensor_vUnit V (vUnit V C)) rfl ≫
      eHomCast V rfl (vUnit_tensor V (ForgetEnrichment.to V (F.obj w))) = traceUnit adj w
  rw [eHomCast_trans, tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc]
  (slice_lhs 2 4 => rw [e_left_unitality]); rw [eHomCast_trans, eHomCast_rfl, Category.comp_id]

private lemma homAdjunction_vUnit_homEquiv (adj : F ⊣ traceFunctor V C) (w : V)
    {B : ForgetEnrichment V C} (h : F.obj w ⟶ B) :
    (homAdjunction adj (vUnit V C)).homEquiv w B ((λ_ (F.obj w)).hom ≫ h) =
      adj.homEquiv w B h := by
  let f : (leftMulFunctor F (vUnit V C)).obj w ⟶ F.obj w := (λ_ (F.obj w)).hom
  change (homAdjunction adj (vUnit V C)).homEquiv w B (f ≫ h) = adj.homEquiv w B h
  rw [(homAdjunction adj (vUnit V C)).homEquiv_naturality_right, homFromFunctor_map]
  dsimp only [f]; rw [homAdjunction_vUnit_homEquiv_id adj w, traceUnit]
  exact (Adjunction.homEquiv_unit adj w B h).symm

/-- Proposition 5.4 (morphism identity, `enriched.tex:2624-2696`):
$\mathcal{F}(\beta_{u,v})\circ\mu_{v,u}=\mu_{u,v}\circ e_{\mathcal{F}(u),\mathcal{F}(v)}$. -/
theorem halfBraiding_braided_compat (adj : F ⊣ traceFunctor V C)
    [F.OplaxMonoidal] [adj.IsMonoidal] (u v : V) :
    F.map (β_ u v).hom ≫ Functor.OplaxMonoidal.δ F v u =
      Functor.OplaxMonoidal.δ F u v ≫
        halfBraidingHom adj (ForgetEnrichment.to V (F.obj u)) v := by
  apply (adj.homEquiv (u ⊗ v) (F.obj v ⊗ F.obj u)).injective
  let fu := ForgetEnrichment.to V (F.obj u); let fv := ForgetEnrichment.to V (F.obj v)
  have hL : adj.homEquiv (u ⊗ v) (F.obj v ⊗ F.obj u)
        (F.map (β_ u v).hom ≫ Functor.OplaxMonoidal.δ F v u) =
      (β_ u v).hom ≫ (traceUnit adj v ⊗ₘ traceUnit adj u) ≫
        eTensorHom V (vUnit V C) (vUnit V C) fv fu ≫
        eHomCast V (vUnit_tensor V (vUnit V C)) rfl := by
    rw [adj.homEquiv_naturality_left, traceAdj_oplax_δ_eq adj v u]
    exact congrArg ((β_ u v).hom ≫ ·) ((adj.homEquiv _ _).apply_symm_apply _)
  have htrv : traceUnit adj v = (λ_ v).inv ≫ (eId V (vUnit V C) ⊗ₘ traceUnit adj v) ≫
      eComp V (vUnit V C) (vUnit V C) fv := by
    conv_lhs => rw [← Category.comp_id (traceUnit adj v), ← e_id_comp V (vUnit V C) fv,
      leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]
  have htru : traceUnit adj u = (ρ_ u).inv ≫ (traceUnit adj u ⊗ₘ eId V fu) ≫
      eComp V (vUnit V C) fu fu := by
    conv_lhs => rw [← Category.comp_id (traceUnit adj u), ← e_comp_id V (vUnit V C) fu,
      rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc]
  have hbraid : (β_ u v).hom ≫ ((λ_ v).inv ⊗ₘ (ρ_ u).inv) ≫ tensorδ (𝟙_ V) u v (𝟙_ V) =
      (λ_ u).inv ⊗ₘ (ρ_ v).inv := by
    have hbraidμ : ((λ_ u).inv ⊗ₘ (ρ_ v).inv) ≫ tensorμ (𝟙_ V) u v (𝟙_ V) =
        (β_ u v).hom ≫ ((λ_ v).inv ⊗ₘ (ρ_ u).inv) := by
      dsimp [tensorμ]
      have hm1 : ((λ_ u).inv ⊗ₘ (ρ_ v).inv) ≫ (α_ (𝟙_ V) u (v ⊗ 𝟙_ V)).hom ≫
          (𝟙_ V ◁ (α_ u v (𝟙_ V)).inv) = (λ_ (u ⊗ v)).inv ≫ (𝟙_ V ◁ (ρ_ (u ⊗ v)).inv) := by
        monoidal
      have hm2 : (λ_ (v ⊗ u)).inv ≫ (𝟙_ V ◁ (ρ_ (v ⊗ u)).inv) ≫ (𝟙_ V ◁ (α_ v u (𝟙_ V)).hom) ≫
          (α_ (𝟙_ V) v (u ⊗ 𝟙_ V)).inv = (λ_ v).inv ⊗ₘ (ρ_ u).inv := by monoidal
      (slice_lhs 1 3 => rw [hm1])
      (slice_lhs 2 3 => rw [← MonoidalCategory.whiskerLeft_comp, ← rightUnitor_inv_naturality,
        MonoidalCategory.whiskerLeft_comp])
      simp only [Category.assoc]; rw [← leftUnitor_inv_naturality_assoc, hm2]
    rw [← Category.assoc, ← hbraidμ, Category.assoc, tensorμ_tensorδ, Category.comp_id]
  have hR : adj.homEquiv (u ⊗ v) (F.obj v ⊗ F.obj u)
        (Functor.OplaxMonoidal.δ F u v ≫ halfBraidingHom adj fu v) =
      (traceUnit adj u ⊗ₘ halfBraidingMate adj fu v) ≫
        eComp V (vUnit V C) fu (vTensor V fv fu) := by
    rw [← homAdjunction_vUnit_homEquiv adj (u ⊗ v)]
    let f0 : of V (vUnit V C) ⊗ F.obj u ⟶ of V fu := (λ_ (F.obj u)).hom
    let g0 : of V fu ⊗ F.obj v ⟶ of V (vTensor V fv fu) := halfBraidingHom adj fu v
    have hnat : (λ_ (F.obj (u ⊗ v))).hom ≫ Functor.OplaxMonoidal.δ F u v ≫
          halfBraidingHom adj fu v =
        (of V (vUnit V C) ◁ Functor.OplaxMonoidal.δ F u v) ≫
          (α_ (of V (vUnit V C)) (F.obj u) (F.obj v)).inv ≫ (f0 ▷ F.obj v) ≫ g0 := by
      dsimp only [f0, g0]; rw [← Category.assoc (λ_ (F.obj (u ⊗ v))).hom,
        ← leftUnitor_naturality, Category.assoc, leftUnitor_tensor_hom_assoc]; rfl
    refine (congrArg ((homAdjunction adj (vUnit V C)).homEquiv (u ⊗ v) _) hnat).trans ?_
    change (homAdjunction adj (vUnit V C)).homEquiv (u ⊗ v) (of V (vTensor V fv fu))
        ((of V (vUnit V C) ◁ Functor.OplaxMonoidal.δ F u v) ≫
          (α_ (of V (vUnit V C)) (F.obj u) (F.obj v)).inv ≫ (f0 ▷ F.obj v) ≫ g0) = _
    rw [homAdjunction_homEquiv_comp]
    have hid : (homAdjunction adj (vUnit V C)).homEquiv u (of V fu) f0 = traceUnit adj u := by
      dsimp only [f0, fu, of_to]; exact homAdjunction_vUnit_homEquiv_id adj u
    have hhb : (homAdjunction adj fu).homEquiv v (of V (vTensor V fv fu)) g0 =
        halfBraidingMate adj fu v := by
      dsimp only [g0, fv, of_to]; exact homAdjunction_homEquiv_halfBraidingHom adj fu v
    rw [hid, hhb]; rfl
  refine hL.trans (Eq.trans ?_ hR.symm)
  conv_lhs => rw [htrv, htru]; simp only [← tensorHom_comp_tensorHom, Category.assoc]
  (slice_lhs 4 5 =>
    rw [e_braided_interchange_symm V (vUnit V C) (vUnit V C) fv (vUnit V C) fu fu])
  have hδnat : ((eId V (vUnit V C) ⊗ₘ traceUnit adj v) ⊗ₘ (traceUnit adj u ⊗ₘ eId V fu)) ≫
        tensorδ (vUnit V C ⟶[V] vUnit V C) (vUnit V C ⟶[V] fu) (vUnit V C ⟶[V] fv) (fu ⟶[V] fu) =
      tensorδ (𝟙_ V) u v (𝟙_ V) ≫
        ((eId V (vUnit V C) ⊗ₘ traceUnit adj u) ⊗ₘ (traceUnit adj v ⊗ₘ eId V fu)) := by
    rw [← Category.id_comp (_ ≫ tensorδ _ _ _ _), ← tensorδ_tensorμ, Category.assoc]
    (slice_lhs 2 3 => rw [← tensorμ_natural])
    rw [Category.assoc, tensorμ_tensorδ, Category.comp_id]
  (slice_lhs 3 4 => rw [hδnat]); (slice_lhs 1 3 => rw [hbraid]); simp only [Category.assoc]
  (slice_lhs 4 5 =>
    rw [eComp_comp_eHomCast V (vUnit_tensor V (vUnit V C)) (vUnit_tensor V fu) rfl])
  rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc]
  congr 2
  · rw [Category.assoc, Category.assoc, tensorHom_def', Category.assoc,
      ← leftUnitor_inv_naturality_assoc]
    (slice_lhs 2 4 => rw [e_left_unitality]); rw [eHomCast_trans, eHomCast_rfl, Category.comp_id]
  · rw [Category.assoc, Category.assoc]; rfl

/-- Proposition 5.4 (`enriched.tex:2624-2696`): `oplaxCenterLift adj` is a braided
oplax monoidal functor `V ⥤ RevCenter (ForgetEnrichment V C)`. -/
noncomputable instance instOplaxBraidedCenterLift (adj : F ⊣ traceFunctor V C)
    [F.OplaxMonoidal] [adj.IsMonoidal] : (oplaxCenterLift adj).OplaxBraided where
  braided u v := RevCenter.ext _ _ <| Center.ext _ _ <| by
    have hβ : (β_ ((centerLift adj).obj v) ((centerLift adj).obj u)).inv.f =
        halfBraidingHom adj (ForgetEnrichment.to V (F.obj u)) v := Center.braiding_inv_f' _ _
    change F.map (β_ u v).hom ≫ Functor.OplaxMonoidal.δ F v u =
      Functor.OplaxMonoidal.δ F u v ≫
        (β_ ((centerLift adj).obj v) ((centerLift adj).obj u)).inv.f
    rw [hβ]; exact halfBraiding_braided_compat adj u v

end BraidedLift

end Papers.arxiv_1701_00567
