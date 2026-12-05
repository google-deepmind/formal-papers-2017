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

public import Mathlib.CategoryTheory.Enriched.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.CategoryTheory.Enriched.NaturalTransformation
public import Papers.arxiv_1701_00567.BasicNotions
import Papers.arxiv_1701_00567.GradedNatTrans

/-!
# $\mathcal{V}$-Monoidal Functors, Separate Naturality, and Equivalences

Formalizes Section 2.6 and Appendix A.3 of Morrison and Penneys (`arXiv:1701.00567v1`) under
standard Lean axioms: `VMonoidalFunctor`, `IsStrict` / `mkStrict`, `naturality_iff_separate`
(Lemma A.2), `VMonoidalFunctor.id`/`comp`/`comp_assoc`,
`VMonoidalNatIso`, and `VMonoidalEquivalence`.
-/

@[expose] public section
open CategoryTheory MonoidalCategory BraidedCategory Opposite ForgetEnrichment
namespace Papers.arxiv_1701_00567
universe w v u₁ u₂ u₃ u₄

section Helpers
variable (V : Type v) [Category.{w} V] [MonoidalCategory V]

/-- Postcomposition `- ∘ g` on `(X ⟶[V] Y)` by `g : 1_V ⟶ (Y ⟶[V] Z)`. -/
abbrev ePostComp {E : Type u₃} [EnrichedCategory V E] (X Y : E) {Z : E}
    (g : 𝟙_ V ⟶ (Y ⟶[V] Z)) : (X ⟶[V] Y) ⟶ (X ⟶[V] Z) :=
  (ρ_ (X ⟶[V] Y)).inv ≫ ((X ⟶[V] Y) ◁ g) ≫ eComp V X Y Z

/-- Precomposition `g ∘ -` on `(X ⟶[V] Y)` by `g : 1_V ⟶ (W ⟶[V] X)`. -/
abbrev ePreComp {E : Type u₃} [EnrichedCategory V E] {W X : E}
    (g : 𝟙_ V ⟶ (W ⟶[V] X)) (Y : E) : (X ⟶[V] Y) ⟶ (W ⟶[V] Y) :=
  (λ_ (X ⟶[V] Y)).inv ≫ (g ▷ (X ⟶[V] Y)) ≫ eComp V W X Y

variable {V}
private theorem gradedComp_def {C : Type u₁} [EnrichedCategory V C] {u v : V} {a b c : C}
    (f : u ⟶ (a ⟶[V] b)) (g : v ⟶ (b ⟶[V] c)) :
    gradedComp V f g = (f ⊗ₘ g) ≫ eComp V a b c := rfl
private theorem gradedTensor_def [BraidedCategory V] {C : Type u₁} [VMonoidalCategory V C]
    {u v : V} {a b c d : C} (f : u ⟶ (a ⟶[V] c)) (g : v ⟶ (b ⟶[V] d)) :
    gradedTensor V f g = (f ⊗ₘ g) ≫ eTensorHom V a b c d := rfl
private theorem eHomCast_def [BraidedCategory V] {C : Type u₁} [VMonoidalCategory V C]
    {a a' b b' : C} (ha : a = a') (hb : b = b') :
    eHomCast V ha hb = eqToHom (by subst ha; subst hb; rfl) := rfl
private theorem homOf_map {C : Type u₁} {D : Type u₂} [EnrichedCategory V C]
    [EnrichedCategory V D] (F : EnrichedFunctor V C D) {a b : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    homOf V (f ≫ F.map a b) = F.forget.map (homOf V f) := rfl

theorem homOf_injective {C : Type u₁} [EnrichedCategory V C] {X Y : C} :
    Function.Injective (homOf V (C := C) (X := X) (Y := Y)) :=
  fun _ _ h ↦ by simpa using congrArg (homTo V) h
theorem homOf_eHomCast [BraidedCategory V] {C : Type u₁} [VMonoidalCategory V C]
    {a a' b b' : C} (ha : a = a') (hb : b = b') (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    homOf V (f ≫ eHomCast V ha hb) =
      eqToHom (congrArg (of V) ha.symm) ≫ homOf V f ≫ eqToHom (congrArg (of V) hb) := by
  subst ha; subst hb; simp
theorem homOf_eId_eHomCast [BraidedCategory V] {C : Type u₁} [VMonoidalCategory V C] {a b : C}
    (h : a = b) : homOf V (eId V a ≫ eHomCast V rfl h) = eqToHom (congrArg (of V) h) := by
  subst h; simp
theorem homOf_gradedComp {C : Type u₁} [EnrichedCategory V C] {a b c : C}
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (b ⟶[V] c)) :
    homOf V ((λ_ (𝟙_ V)).inv ≫ gradedComp V f g) = homOf V f ≫ homOf V g := homOf_comp V f g
private theorem gradedComp_homOf_eq {C : Type u₁} [EnrichedCategory V C] {a b c d : C}
    {f₁ : 𝟙_ V ⟶ (a ⟶[V] b)} {g₁ : 𝟙_ V ⟶ (b ⟶[V] d)}
    {f₂ : 𝟙_ V ⟶ (a ⟶[V] c)} {g₂ : 𝟙_ V ⟶ (c ⟶[V] d)}
    (h : homOf V f₁ ≫ homOf V g₁ = homOf V f₂ ≫ homOf V g₂) :
    (λ_ (𝟙_ V)).inv ≫ gradedComp V f₁ g₁ = (λ_ (𝟙_ V)).inv ≫ gradedComp V f₂ g₂ :=
  homOf_injective ((homOf_gradedComp f₁ g₁).trans (h.trans (homOf_gradedComp f₂ g₂).symm))
theorem ePostComp_eId_eHomCast [BraidedCategory V] {C : Type u₁} [VMonoidalCategory V C]
    {w x y : C} (hy : x = y) :
    ePostComp V w x (eId V x ≫ eHomCast V rfl hy) = eHomCast V rfl hy := by subst hy; simp
theorem ePreComp_eId_eHomCast [BraidedCategory V] {C : Type u₁} [VMonoidalCategory V C]
    {x y z : C} (hx : x = y) :
    ePreComp V (eId V x ≫ eHomCast V rfl hx) z = eHomCast V hx.symm rfl := by subst hx; simp

theorem gradedComp_eId_left {C : Type u₁} [EnrichedCategory V C] {a b : C}
    (g : 𝟙_ V ⟶ (a ⟶[V] b)) : (λ_ (𝟙_ V)).inv ≫ gradedComp V (eId V a) g = g := by
  rw [gradedComp_def, tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc,
    e_id_comp, Category.comp_id]
theorem gradedComp_eId_right {C : Type u₁} [EnrichedCategory V C] {a b : C}
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) : (λ_ (𝟙_ V)).inv ≫ gradedComp V f (eId V b) = f := by
  rw [gradedComp_def, unitors_inv_equal, tensorHom_def, Category.assoc,
    ← rightUnitor_inv_naturality_assoc, e_comp_id, Category.comp_id]
theorem gradedComp_eId_eId {C : Type u₁} [EnrichedCategory V C] (a : C) :
    (λ_ (𝟙_ V)).inv ≫ gradedComp V (eId V a) (eId V a) = eId V a := gradedComp_eId_left _
private theorem gradedComp_eq_comp_ePostComp {C : Type u₁} [EnrichedCategory V C] {a b c : C}
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (b ⟶[V] c)) :
    (λ_ (𝟙_ V)).inv ≫ gradedComp V f g = f ≫ ePostComp V a b g := by
  rw [gradedComp_def, ePostComp, unitors_inv_equal, rightUnitor_inv_naturality_assoc,
    ← tensorHom_def_assoc]
private theorem gradedComp_eq_comp_ePreComp {C : Type u₁} [EnrichedCategory V C] {a b c : C}
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (b ⟶[V] c)) :
    (λ_ (𝟙_ V)).inv ≫ gradedComp V f g = g ≫ ePreComp V f c := by
  rw [gradedComp_def, ePreComp, leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]

/-- Equivalence between `1_V`-graded naturality and post/pre-composition in `V`. -/
theorem unitGradedNat_iff_ePostComp_ePreComp [BraidedCategory V] {C : Type u₁}
    {D : Type u₂} [EnrichedCategory V C] [EnrichedCategory V D] {F G : EnrichedFunctor V C D}
    {X Y : C} (aX : 𝟙_ V ⟶ (F.obj X ⟶[V] G.obj X)) (aY : 𝟙_ V ⟶ (F.obj Y ⟶[V] G.obj Y)) :
    ((β_ (𝟙_ V) (X ⟶[V] Y)).hom ≫ (F.map X Y ⊗ₘ aY) ≫ eComp V (F.obj X) (F.obj Y) (G.obj Y) =
        (aX ⊗ₘ G.map X Y) ≫ eComp V (F.obj X) (G.obj X) (G.obj Y)) ↔
      F.map X Y ≫ ePostComp V (F.obj X) (F.obj Y) aY = G.map X Y ≫ ePreComp V aX (G.obj Y) :=
  TauCeti.unitGradedNaturality_iff F G X Y aX aY
theorem unitGradedNatTrans_naturality_homOf [BraidedCategory V] {C : Type u₁} {D : Type u₂}
    [EnrichedCategory V C] [EnrichedCategory V D] {F G : EnrichedFunctor V C D}
    (σ : TauCeti.UnitGradedNatTrans F G) {X Y : C} (f : 𝟙_ V ⟶ (X ⟶[V] Y)) :
    F.forget.map (homOf V f) ≫ homOf V (σ.app Y) =
      homOf V (σ.app X) ≫ G.forget.map (homOf V f) := by
  have h := σ.toOrdinary.naturality (homOf V f)
  rwa [TauCeti.UnitGradedNatTrans.toOrdinary_app, TauCeti.UnitGradedNatTrans.toOrdinary_app] at h
theorem gradedComp_iso_cancel {X : Type u₁} [EnrichedCategory V X] {a b c : X}
    (e₁ : UnitGradedIso V a b) (e₂ : UnitGradedIso V b c) :
    (λ_ (𝟙_ V)).inv ≫ gradedComp V ((λ_ (𝟙_ V)).inv ≫ gradedComp V e₁.hom e₂.hom)
        ((λ_ (𝟙_ V)).inv ≫ gradedComp V e₂.inv e₁.inv) = eId V a := by
  apply homOf_injective; rw [homOf_gradedComp, homOf_gradedComp, homOf_gradedComp, homOf_eId,
    Category.assoc]; slice_lhs 2 3 => exact e₂.toForgetIso.hom_inv_id
  rw [Category.id_comp]; exact e₁.toForgetIso.hom_inv_id
theorem map_gradedIso_hom_inv {X : Type u₁} {Y : Type u₂} [EnrichedCategory V X]
    [EnrichedCategory V Y] (H : EnrichedFunctor V X Y) {a b : X} (e : UnitGradedIso V a b) :
    (λ_ (𝟙_ V)).inv ≫ gradedComp V (e.hom ≫ H.map a b) (e.inv ≫ H.map b a) =
      eId V (H.obj a) := by
  apply homOf_injective; rw [homOf_gradedComp, homOf_map, homOf_map, ← H.forget.map_comp]
  change H.forget.map (e.toForgetIso.hom ≫ e.toForgetIso.inv) = _
  rw [e.toForgetIso.hom_inv_id, H.forget.map_id, homOf_eId]; rfl

section BraidedHelpers
variable [BraidedCategory V]
@[reassoc] private theorem tensorμ_tensorUnit_mid (X Y : V) :
    tensorμ X (𝟙_ V) (𝟙_ V) Y = 𝟙 ((X ⊗ 𝟙_ V) ⊗ (𝟙_ V ⊗ Y)) := by
  have hb : (β_ (𝟙_ V) (𝟙_ V)).hom = 𝟙 _ := by rw [braiding_tensorUnit_left, unitors_equal]; simp
  dsimp only [tensorμ]; simp only [hb]; monoidal_coherence
theorem gradedTensor_comp_gradedTensor {C : Type u₁} [VMonoidalCategory V C] {a b c d e f : C}
    (f₁ : 𝟙_ V ⟶ (a ⟶[V] c)) (f₂ : 𝟙_ V ⟶ (c ⟶[V] e)) (g₁ : 𝟙_ V ⟶ (b ⟶[V] d))
    (g₂ : 𝟙_ V ⟶ (d ⟶[V] f)) : (λ_ (𝟙_ V)).inv ≫ gradedComp V ((λ_ (𝟙_ V)).inv ≫
        gradedTensor V f₁ g₁) ((λ_ (𝟙_ V)).inv ≫ gradedTensor V f₂ g₂) =
      (λ_ (𝟙_ V)).inv ≫ gradedTensor V ((λ_ (𝟙_ V)).inv ≫ gradedComp V f₁ f₂)
        ((λ_ (𝟙_ V)).inv ≫ gradedComp V g₁ g₂) := by
  rw [gradedComp_def, gradedTensor_def, gradedTensor_def, gradedComp_def, gradedComp_def,
    gradedTensor_def, ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc,
    Category.assoc, e_braided_interchange V a c e b d f]
  slice_lhs 3 4 => rw [tensorμ_natural f₁ g₁ f₂ g₂]
  rw [tensorμ_tensorUnit_mid_assoc]; symm
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc]
theorem gradedTensor_eId_left_unit {C : Type u₁} [VMonoidalCategory V C] {a b : C}
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) : (λ_ (𝟙_ V)).inv ≫ gradedTensor V (eId V (vUnit V C)) f =
      f ≫ eHomCast V (vUnit_tensor V a).symm (vUnit_tensor V b).symm := by
  rw [gradedTensor_def, tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc,
    e_left_unitality]
theorem gradedTensor_eId_right_unit {C : Type u₁} [VMonoidalCategory V C] {a b : C}
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) : (λ_ (𝟙_ V)).inv ≫ gradedTensor V f (eId V (vUnit V C)) =
      f ≫ eHomCast V (tensor_vUnit V a).symm (tensor_vUnit V b).symm := by
  rw [gradedTensor_def, tensorHom_def, unitors_inv_equal, Category.assoc,
    ← rightUnitor_inv_naturality_assoc, e_right_unitality]
theorem gradedTensor_eId_eId {C : Type u₁} [VMonoidalCategory V C] (a b : C) :
    (λ_ (𝟙_ V)).inv ≫ gradedTensor V (eId V a) (eId V b) = eId V (vTensor V a b) := by
  rw [gradedTensor_def, e_tensor_id]
end BraidedHelpers
end Helpers

section SeparateNaturality
variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} {D : Type u₂} [VMonoidalCategory V C] [VMonoidalCategory V D]

/-- Left separate naturality (Equation (A.1)) for `alpha` along `F`. -/
def LeftNaturalityForVMonoidal (F : EnrichedFunctor V C D) (alpha : ∀ a b : C,
      𝟙_ V ⟶ (F.obj (vTensor V a b) ⟶[V] vTensor V (F.obj a) (F.obj b))) : Prop :=
  ∀ a b c : C, (ρ_ (a ⟶[V] c)).inv ≫ ((a ⟶[V] c) ◁ eId V b) ≫ eTensorHom V a b c b ≫
      F.map (vTensor V a b) (vTensor V c b) ≫ ePostComp V _ _ (alpha c b) =
    F.map a c ≫ (ρ_ (F.obj a ⟶[V] F.obj c)).inv ≫ ((F.obj a ⟶[V] F.obj c) ◁ eId V (F.obj b)) ≫
      eTensorHom V (F.obj a) (F.obj b) (F.obj c) (F.obj b) ≫ ePreComp V (alpha a b) _
/-- Right separate naturality (Equation (A.2)) for `alpha` along `F`. -/
def RightNaturalityForVMonoidal (F : EnrichedFunctor V C D) (alpha : ∀ a b : C,
      𝟙_ V ⟶ (F.obj (vTensor V a b) ⟶[V] vTensor V (F.obj a) (F.obj b))) : Prop :=
  ∀ a b d : C, (λ_ (b ⟶[V] d)).inv ≫ (eId V a ▷ (b ⟶[V] d)) ≫ eTensorHom V a b a d ≫
      F.map (vTensor V a b) (vTensor V a d) ≫ ePostComp V _ _ (alpha a d) =
    F.map b d ≫ (λ_ (F.obj b ⟶[V] F.obj d)).inv ≫ (eId V (F.obj a) ▷ (F.obj b ⟶[V] F.obj d)) ≫
      eTensorHom V (F.obj a) (F.obj b) (F.obj a) (F.obj d) ≫ ePreComp V (alpha a b) _
/-- Joint naturality (Equation (2.3)) for `alpha` along `F`. -/
def NaturalityForVMonoidal (F : EnrichedFunctor V C D) (alpha : ∀ a b : C,
      𝟙_ V ⟶ (F.obj (vTensor V a b) ⟶[V] vTensor V (F.obj a) (F.obj b))) : Prop :=
  ∀ a b c d : C, eTensorHom V a b c d ≫ F.map (vTensor V a b) (vTensor V c d) ≫
      ePostComp V _ _ (alpha c d) =
    (F.map a c ⊗ₘ F.map b d) ≫ eTensorHom V (F.obj a) (F.obj b) (F.obj c) (F.obj d) ≫
      ePreComp V (alpha a b) _
/-- Associativity (`enriched.tex:1397-1413`) for `alpha` along `F`. -/
def AssociativityForVMonoidal (F : EnrichedFunctor V C D) (alpha : ∀ a b : C,
      𝟙_ V ⟶ (F.obj (vTensor V a b) ⟶[V] vTensor V (F.obj a) (F.obj b))) : Prop :=
  ∀ a b c : C, ((λ_ (𝟙_ V)).inv ≫ gradedComp V (alpha (vTensor V a b) c)
        ((λ_ (𝟙_ V)).inv ≫ gradedTensor V (alpha a b) (eId V (F.obj c)))) ≫
      eHomCast V (congrArg F.obj (vTensor_assoc V a b c))
        (vTensor_assoc V (F.obj a) (F.obj b) (F.obj c)) =
    (λ_ (𝟙_ V)).inv ≫ gradedComp V (alpha a (vTensor V b c))
      ((λ_ (𝟙_ V)).inv ≫ gradedTensor V (eId V (F.obj a)) (alpha b c))

@[reassoc] private theorem eTensorHom_eq_comp_left_right {E : Type u₃}
    [VMonoidalCategory V E] (a b c d : E) :
    ((ρ_ (a ⟶[V] c)).inv ⊗ₘ (λ_ (b ⟶[V] d)).inv) ≫ ((((a ⟶[V] c) ◁ eId V b) ≫
        eTensorHom V a b c b) ⊗ₘ ((eId V c ▷ (b ⟶[V] d)) ≫ eTensorHom V c b c d)) ≫
      eComp V (vTensor V a b) (vTensor V c b) (vTensor V c d) = eTensorHom V a b c d := by
  have hnat : (((a ⟶[V] c) ◁ eId V b) ⊗ₘ (eId V c ▷ (b ⟶[V] d))) ≫
      tensorμ (a ⟶[V] c) (b ⟶[V] b) (c ⟶[V] c) (b ⟶[V] d) =
      tensorμ (a ⟶[V] c) (𝟙_ V) (𝟙_ V) (b ⟶[V] d) ≫
        (((a ⟶[V] c) ◁ eId V c) ⊗ₘ (eId V b ▷ (b ⟶[V] d))) := by
    simpa [id_tensorHom, tensorHom_id] using
      tensorμ_natural (𝟙 (a ⟶[V] c)) (eId V b) (eId V c) (𝟙 (b ⟶[V] d))
  rw [← tensorHom_comp_tensorHom_assoc, e_braided_interchange V a c c b b d, reassoc_of% hnat,
    tensorμ_tensorUnit_mid_assoc]
  slice_lhs 1 2 => rw [tensorHom_comp_tensorHom]
  slice_lhs 1 2 =>
    rw [tensorHom_comp_tensorHom, Category.assoc, Category.assoc, e_comp_id V a c, e_id_comp V b d]
  rw [id_tensorHom_id, Category.id_comp]

omit [BraidedCategory V] in
private theorem eComp_postComp_right {E : Type u₃} [EnrichedCategory V E] {X₁ X₂ : V}
    {Y Z W U : E} (f : X₁ ⟶ (Y ⟶[V] Z)) (h : X₂ ⟶ (Z ⟶[V] W)) (g : 𝟙_ V ⟶ (W ⟶[V] U)) :
    (f ⊗ₘ h) ≫ eComp V Y Z W ≫ ePostComp V Y W g =
      (f ⊗ₘ (h ≫ ePostComp V Z W g)) ≫ eComp V Y Z U := by
  have hm : (ρ_ ((Y ⟶[V] Z) ⊗ (Z ⟶[V] W))).inv ≫ (((Y ⟶[V] Z) ⊗ (Z ⟶[V] W)) ◁ g) ≫
      (α_ (Y ⟶[V] Z) (Z ⟶[V] W) (W ⟶[V] U)).hom =
      (Y ⟶[V] Z) ◁ ((ρ_ (Z ⟶[V] W)).inv ≫ ((Z ⟶[V] W) ◁ g)) := by monoidal
  dsimp only [ePostComp]; rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    ← e_assoc', reassoc_of% hm, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  slice_lhs 1 3 =>
    rw [← MonoidalCategory.whiskerLeft_comp, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id]
  have h2 : (Y ⟶[V] Z) ◁ eComp V Z W U = 𝟙 (Y ⟶[V] Z) ⊗ₘ eComp V Z W U := (id_tensorHom _ _).symm
  rw [h2, ← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id]
  simp only [Category.assoc]

omit [BraidedCategory V] in
private theorem eComp_preComp_left {E : Type u₃} [EnrichedCategory V E] {X₁ X₂ : V}
    {W X Y Z : E} (f : X₁ ⟶ (X ⟶[V] Y)) (h : X₂ ⟶ (Y ⟶[V] Z)) (g : 𝟙_ V ⟶ (W ⟶[V] X)) :
    (f ⊗ₘ h) ≫ eComp V X Y Z ≫ ePreComp V g Z =
      ((f ≫ ePreComp V g Y) ⊗ₘ h) ≫ eComp V W Y Z := by
  have hm : (λ_ ((X ⟶[V] Y) ⊗ (Y ⟶[V] Z))).inv ≫ (g ▷ ((X ⟶[V] Y) ⊗ (Y ⟶[V] Z))) ≫
      (α_ (W ⟶[V] X) (X ⟶[V] Y) (Y ⟶[V] Z)).inv =
      ((λ_ (X ⟶[V] Y)).inv ≫ (g ▷ (X ⟶[V] Y))) ▷ (Y ⟶[V] Z) := by monoidal
  dsimp only [ePreComp]; rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, ← e_assoc,
    reassoc_of% hm, comp_whiskerRight, Category.assoc]
  slice_lhs 1 3 =>
    rw [← comp_whiskerRight, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have h2 : eComp V W X Y ▷ (Y ⟶[V] Z) = eComp V W X Y ⊗ₘ 𝟙 (Y ⟶[V] Z) := (tensorHom_id _ _).symm
  rw [h2, ← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id]
  simp only [Category.assoc]

omit [BraidedCategory V] in
private theorem eComp_postComp_mid_eq_preComp {E : Type u₃} [EnrichedCategory V E] {X₁ X₂ : V}
    {Y Z Z' W : E} (f : X₁ ⟶ (Y ⟶[V] Z)) (h : X₂ ⟶ (Z' ⟶[V] W)) (g : 𝟙_ V ⟶ (Z ⟶[V] Z')) :
    ((f ≫ ePostComp V Y Z g) ⊗ₘ h) ≫ eComp V Y Z' W =
      (f ⊗ₘ (h ≫ ePreComp V g W)) ≫ eComp V Y Z W := by
  conv_lhs => rw [← Category.comp_id h, ← tensorHom_comp_tensorHom, tensorHom_id]
  conv_rhs => rw [← Category.comp_id f, ← tensorHom_comp_tensorHom, id_tensorHom]
  rw [Category.assoc, Category.assoc]; congr 1; dsimp only [ePostComp, ePreComp]
  have hm : ((ρ_ (Y ⟶[V] Z)).inv ▷ (Z' ⟶[V] W)) ≫ (α_ (Y ⟶[V] Z) (𝟙_ V) (Z' ⟶[V] W)).hom =
      (Y ⟶[V] Z) ◁ (λ_ (Z' ⟶[V] W)).inv := by monoidal
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, ← e_assoc',
    associator_naturality_middle_assoc, reassoc_of% hm]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- Lemma A.2 (`enriched.tex:4505-4811`): joint naturality of
`alpha` holds iff both separate naturalities hold. -/
theorem naturality_iff_separate (F : EnrichedFunctor V C D) (alpha : ∀ a b : C,
      𝟙_ V ⟶ (F.obj (vTensor V a b) ⟶[V] vTensor V (F.obj a) (F.obj b))) :
    NaturalityForVMonoidal V F alpha ↔
      LeftNaturalityForVMonoidal V F alpha ∧ RightNaturalityForVMonoidal V F alpha := by
  refine ⟨fun h ↦ ⟨fun a b c ↦ ?_, fun a b d ↦ ?_⟩, fun ⟨hL, hR⟩ a b c d ↦ ?_⟩
  · rw [h a b c b]; slice_lhs 2 3 => rw [← id_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, F.map_id b, tensorHom_def]
    rw [rightUnitor_inv_naturality_assoc]; simp only [Category.assoc]
  · rw [h a b a d]; slice_lhs 2 3 => rw [← tensorHom_id, tensorHom_comp_tensorHom,
      F.map_id a, Category.id_comp, tensorHom_def']
    rw [leftUnitor_inv_naturality_assoc]; simp only [Category.assoc]
  · let L := (ρ_ (a ⟶[V] c)).inv ≫ ((a ⟶[V] c) ◁ eId V b) ≫ eTensorHom V a b c b ≫
      F.map (vTensor V a b) (vTensor V c b)
    let R := (λ_ (b ⟶[V] d)).inv ≫ (eId V c ▷ (b ⟶[V] d)) ≫ eTensorHom V c b c d ≫
      F.map (vTensor V c b) (vTensor V c d)
    let DL := F.map a c ≫ (ρ_ (F.obj a ⟶[V] F.obj c)).inv ≫ ((F.obj a ⟶[V] F.obj c) ◁
      eId V (F.obj b)) ≫ eTensorHom V (F.obj a) (F.obj b) (F.obj c) (F.obj b)
    let DR := F.map b d ≫ (λ_ (F.obj b ⟶[V] F.obj d)).inv ≫ (eId V (F.obj c) ▷
      (F.obj b ⟶[V] F.obj d)) ≫ eTensorHom V (F.obj c) (F.obj b) (F.obj c) (F.obj d)
    have h1 : eTensorHom V a b c d ≫ F.map (vTensor V a b) (vTensor V c d) ≫
        ePostComp V _ _ (alpha c d) = (L ⊗ₘ R) ≫ eComp V _ _ _ ≫
          ePostComp V _ _ (alpha c d) := by
      rw [← eTensorHom_eq_comp_left_right V a b c d]; simp only [Category.assoc]
      slice_lhs 3 4 => rw [F.map_comp]
      rw [← Category.assoc (L ⊗ₘ R)]; simp only [L, R, ← tensorHom_comp_tensorHom, Category.assoc]
    have h2 : (DL ⊗ₘ DR) ≫ eComp V _ _ _ = (F.map a c ⊗ₘ F.map b d) ≫
        eTensorHom V (F.obj a) (F.obj b) (F.obj c) (F.obj d) := by
      rw [← eTensorHom_eq_comp_left_right V (F.obj a) (F.obj b) (F.obj c) (F.obj d)]
      simp only [DL, DR, ← tensorHom_comp_tensorHom, Category.assoc]
    rw [h1, eComp_postComp_right, show R ≫ ePostComp V _ _ (alpha c d) =
        DR ≫ ePreComp V (alpha c b) _ by simpa [R, DR, Category.assoc] using hR c b d,
      ← eComp_postComp_mid_eq_preComp, show L ≫ ePostComp V _ _ (alpha c b) =
        DL ≫ ePreComp V (alpha a b) _ by simpa [L, DL, Category.assoc] using hL a b c,
      ← eComp_preComp_left, ← Category.assoc _ (eComp V _ _ _), h2, Category.assoc]
end SeparateNaturality

section VMonoidalFunctorDef
/-- A (strictly unital) $\mathcal{V}$-monoidal functor $(\mathcal{F}, \alpha)$ between
$\mathcal{V}$-monoidal categories `C` and `D` (Section 2.6). -/
structure VMonoidalFunctor (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    (C : Type u₁) [VMonoidalCategory V C] (D : Type u₂) [VMonoidalCategory V D]
    extends EnrichedFunctor V C D where
  /-- Strict preservation of the tensor unit object: `F(1_C) = 1_D`. -/
  obj_tensorUnit : obj (vUnit V C) = vUnit V D
  /-- Tensorator `1_V`-graded isomorphism `α_{a,b} : F(ab) ≅ F(a)F(b)`. -/
  tensorator (a b : C) : UnitGradedIso V (obj (vTensor V a b)) (vTensor V (obj a) (obj b))
  /-- Strict unitality of the tensorator: `α_{1_C, 1_C} = j_{1_D}` (via `eHomCast`). -/
  tensorator_unit : (tensorator (vUnit V C) (vUnit V C)).hom ≫
      eHomCast V ((congrArg obj (vUnit_tensor V (vUnit V C))).trans obj_tensorUnit)
        ((congrArg₂ (vTensor V) obj_tensorUnit obj_tensorUnit).trans
          (vUnit_tensor V (vUnit V D))) = eId V (vUnit V D)
  /-- Naturality of the tensorator (Equation (2.3)). -/
  naturality : ∀ a b c d : C, eTensorHom V a b c d ≫ map (vTensor V a b) (vTensor V c d) ≫
      ePostComp V _ _ (tensorator c d).hom =
    (map a c ⊗ₘ map b d) ≫ eTensorHom V (obj a) (obj b) (obj c) (obj d) ≫
      ePreComp V (tensorator a b).hom _
  /-- Associativity of the tensorator (`enriched.tex:1397-1413`). -/
  assoc : ∀ a b c : C, ((λ_ (𝟙_ V)).inv ≫ gradedComp V ((tensorator (vTensor V a b) c).hom)
        ((λ_ (𝟙_ V)).inv ≫ gradedTensor V (tensorator a b).hom (eId V (obj c)))) ≫
      eHomCast V (congrArg obj (vTensor_assoc V a b c))
        (vTensor_assoc V (obj a) (obj b) (obj c)) =
    (λ_ (𝟙_ V)).inv ≫ gradedComp V ((tensorator a (vTensor V b c)).hom)
      ((λ_ (𝟙_ V)).inv ≫ gradedTensor V (eId V (obj a)) (tensorator b c).hom)

namespace VMonoidalFunctor
section Basic
variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {B : Type u₁} {C : Type u₂} {D : Type u₃} {E : Type u₄}
variable [VMonoidalCategory V B] [VMonoidalCategory V C] [VMonoidalCategory V D]
  [VMonoidalCategory V E]

/-- Extensionality for $\mathcal{V}$-monoidal functors. -/
@[ext (iff := false)]
theorem ext {F G : VMonoidalFunctor V C D} (h_obj : ∀ X : C, F.obj X = G.obj X)
    (h_map : ∀ X Y : C, F.map X Y ≫ eHomCast V (h_obj X) (h_obj Y) = G.map X Y)
    (h_tens : ∀ a b : C, (F.tensorator a b).hom ≫ eHomCast V (h_obj (vTensor V a b))
        (congrArg₂ (vTensor V) (h_obj a) (h_obj b)) = (G.tensorator a b).hom) : F = G := by
  have hEF : F.toEnrichedFunctor = G.toEnrichedFunctor :=
    EnrichedFunctor.ext V h_obj fun X Y ↦ by simpa [eHomCast_def] using h_map X Y
  cases F with | mk F_ef _ F_tens _ _ _ => cases G with | mk G_ef _ G_tens _ _ _ =>
  dsimp at hEF; subst hEF
  have ht : F_tens = G_tens := funext₂ fun a b ↦ by
    have hhom : (F_tens a b).hom = (G_tens a b).hom := by simpa using h_tens a b
    have hi1 := (F_tens a b).hom_isInverseOf_inv; rw [hhom] at hi1
    exact UnitGradedIso.ext hhom (IsInverseOf.unique V hi1 (G_tens a b).hom_isInverseOf_inv).symm
  subst ht; rfl

/-- Strict preservation of the tensor-unit identity `F_{1_C → 1_C}(j_{1_C}) = j_{1_D}`. -/
theorem map_tensorUnit (F : VMonoidalFunctor V C D) : eId V (vUnit V C) ≫
    F.map (vUnit V C) (vUnit V C) ≫ eHomCast V F.obj_tensorUnit F.obj_tensorUnit =
      eId V (vUnit V D) := by rw [← Category.assoc, F.map_id (vUnit V C), eId_comp_eHomCast]
theorem leftNaturality (F : VMonoidalFunctor V C D) :
    LeftNaturalityForVMonoidal V F.toEnrichedFunctor (fun a b ↦ (F.tensorator a b).hom) :=
  ((naturality_iff_separate V F.toEnrichedFunctor _).mp F.naturality).1
theorem rightNaturality (F : VMonoidalFunctor V C D) :
    RightNaturalityForVMonoidal V F.toEnrichedFunctor (fun a b ↦ (F.tensorator a b).hom) :=
  ((naturality_iff_separate V F.toEnrichedFunctor _).mp F.naturality).2
theorem naturality_homOf (F : VMonoidalFunctor V C D) {a b c d : C} (f : 𝟙_ V ⟶ (a ⟶[V] c))
    (g : 𝟙_ V ⟶ (b ⟶[V] d)) : F.toEnrichedFunctor.forget.map (homOf V
        ((λ_ (𝟙_ V)).inv ≫ gradedTensor V f g)) ≫ homOf V (F.tensorator c d).hom =
      homOf V (F.tensorator a b).hom ≫ homOf V
        ((λ_ (𝟙_ V)).inv ≫ gradedTensor V (f ≫ F.map a c) (g ≫ F.map b d)) := by
  change homOf V (((λ_ (𝟙_ V)).inv ≫ gradedTensor V f g) ≫ F.map _ _) ≫
      homOf V (F.tensorator c d).hom = _
  rw [← homOf_gradedComp, ← homOf_gradedComp]; congr 1
  rw [gradedComp_eq_comp_ePostComp, gradedComp_eq_comp_ePreComp, gradedTensor_def,
    gradedTensor_def, ← tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc,
    Category.assoc, F.naturality a b c d]; simp only [Category.assoc]

/-- Construct a $\mathcal{V}$-monoidal functor from separate left and right naturalities. -/
def mkOfSeparate (F : EnrichedFunctor V C D) (obj_tensorUnit : F.obj (vUnit V C) = vUnit V D)
    (tensorator : ∀ a b : C,
      UnitGradedIso V (F.obj (vTensor V a b)) (vTensor V (F.obj a) (F.obj b)))
    (tensorator_unit : (tensorator (vUnit V C) (vUnit V C)).hom ≫
        eHomCast V ((congrArg F.obj (vUnit_tensor V (vUnit V C))).trans obj_tensorUnit)
          ((congrArg₂ (vTensor V) obj_tensorUnit obj_tensorUnit).trans
            (vUnit_tensor V (vUnit V D))) = eId V (vUnit V D))
    (left_nat : LeftNaturalityForVMonoidal V F (fun a b ↦ (tensorator a b).hom))
    (right_nat : RightNaturalityForVMonoidal V F (fun a b ↦ (tensorator a b).hom))
    (assoc : AssociativityForVMonoidal V F (fun a b ↦ (tensorator a b).hom)) :
    VMonoidalFunctor V C D :=
  ⟨F, obj_tensorUnit, tensorator, tensorator_unit,
    (naturality_iff_separate V F _).mpr ⟨left_nat, right_nat⟩, assoc⟩

section Strict
/-- A $\mathcal{V}$-monoidal functor is **strict** if its tensorator is the identity. -/
def IsStrict (F : VMonoidalFunctor V C D) : Prop :=
  ∃ h : ∀ a b : C, F.obj (vTensor V a b) = vTensor V (F.obj a) (F.obj b),
    ∀ a b : C, (F.tensorator a b).hom = eId V (F.obj (vTensor V a b)) ≫ eHomCast V rfl (h a b)
theorem IsStrict.obj_vTensor {F : VMonoidalFunctor V C D} (h : F.IsStrict) (a b : C) :
    F.obj (vTensor V a b) = vTensor V (F.obj a) (F.obj b) := h.1 a b

/-- Canonical identity tensorator associated to `F.obj (ab) = F(a)F(b)`. -/
@[simps] def strictTensorator (F : EnrichedFunctor V C D)
    (h_tensor : ∀ a b : C, F.obj (vTensor V a b) = vTensor V (F.obj a) (F.obj b))
    (a b : C) : UnitGradedIso V (F.obj (vTensor V a b)) (vTensor V (F.obj a) (F.obj b)) where
  hom := eId V (F.obj (vTensor V a b)) ≫ eHomCast V rfl (h_tensor a b)
  inv := eId V (vTensor V (F.obj a) (F.obj b)) ≫ eHomCast V rfl (h_tensor a b).symm
  hom_inv_id := by apply homOf_injective; simp [homOf_comp, homOf_eHomCast]
  inv_hom_id := by apply homOf_injective; simp [homOf_comp, homOf_eHomCast]

/-- The associativity condition holds automatically for strict tensorators
(`enriched.tex:1415-1416`). -/
theorem strict_assoc (F : EnrichedFunctor V C D)
    (h_tensor : ∀ a b : C, F.obj (vTensor V a b) = vTensor V (F.obj a) (F.obj b)) :
    AssociativityForVMonoidal V F (fun a b ↦ (strictTensorator F h_tensor a b).hom) := by
  intro a b c; apply homOf_injective
  have hL : (λ_ (𝟙_ V)).inv ≫ gradedTensor V (strictTensorator F h_tensor a b).hom
      (eId V (F.obj c)) = eId V _ ≫
        eHomCast V rfl (congrArg (fun x ↦ vTensor V x (F.obj c)) (h_tensor a b)) := by
    rw [gradedTensor_def, strictTensorator_hom, ← Category.comp_id (eId V (F.obj c)),
      ← eHomCast_rfl V (F.obj c) (F.obj c), ← tensorHom_comp_tensorHom, Category.assoc,
      ← eTensorHom_comp_eHomCast V rfl rfl (h_tensor a b) rfl, e_tensor_id_assoc]
  have hR : (λ_ (𝟙_ V)).inv ≫ gradedTensor V (eId V (F.obj a))
      (strictTensorator F h_tensor b c).hom =
      eId V _ ≫ eHomCast V rfl (congrArg (vTensor V (F.obj a)) (h_tensor b c)) := by
    rw [gradedTensor_def, strictTensorator_hom, ← Category.comp_id (eId V (F.obj a)),
      ← eHomCast_rfl V (F.obj a) (F.obj a), ← tensorHom_comp_tensorHom, Category.assoc,
      ← eTensorHom_comp_eHomCast V rfl rfl rfl (h_tensor b c), e_tensor_id_assoc]
  rw [homOf_eHomCast, homOf_gradedComp, homOf_gradedComp, hL, hR]
  dsimp only [strictTensorator]
  rw [homOf_eId_eHomCast, homOf_eId_eHomCast, homOf_eId_eHomCast, homOf_eId_eHomCast]; simp

/-- Construct a strict $\mathcal{V}$-monoidal functor (`enriched.tex:1415-1416`). -/
def mkStrict (F : EnrichedFunctor V C D) (h_unit : F.obj (vUnit V C) = vUnit V D)
    (h_tensor : ∀ a b : C, F.obj (vTensor V a b) = vTensor V (F.obj a) (F.obj b))
    (h_nat : ∀ a b c d : C, eTensorHom V a b c d ≫ F.map (vTensor V a b) (vTensor V c d) ≫
        eHomCast V (h_tensor a b) (h_tensor c d) =
      (F.map a c ⊗ₘ F.map b d) ≫ eTensorHom V (F.obj a) (F.obj b) (F.obj c) (F.obj d)) :
    VMonoidalFunctor V C D where
  toEnrichedFunctor := F; obj_tensorUnit := h_unit; tensorator := strictTensorator F h_tensor
  tensorator_unit := by dsimp [strictTensorator]; simp
  naturality a b c d := by
    dsimp [strictTensorator]; rw [ePostComp_eId_eHomCast (h_tensor c d),
      ePreComp_eId_eHomCast (h_tensor a b)]
    simpa [Category.assoc] using congrArg (· ≫ eHomCast V (h_tensor a b).symm rfl) (h_nat a b c d)
  assoc := strict_assoc F h_tensor
theorem mkStrict_isStrict (F : EnrichedFunctor V C D) (h_unit : F.obj (vUnit V C) = vUnit V D)
    (h_tensor : ∀ a b : C, F.obj (vTensor V a b) = vTensor V (F.obj a) (F.obj b))
    (h_nat : ∀ a b c d : C, eTensorHom V a b c d ≫ F.map (vTensor V a b) (vTensor V c d) ≫
        eHomCast V (h_tensor a b) (h_tensor c d) =
      (F.map a c ⊗ₘ F.map b d) ≫ eTensorHom V (F.obj a) (F.obj b) (F.obj c) (F.obj d)) :
    (mkStrict F h_unit h_tensor h_nat).IsStrict := ⟨h_tensor, fun _ _ ↦ rfl⟩

/-- Construct a strict $\mathcal{V}$-monoidal functor from separate strict naturalities. -/
def mkStrictOfSeparate (F : EnrichedFunctor V C D) (h_unit : F.obj (vUnit V C) = vUnit V D)
    (h_tensor : ∀ a b : C, F.obj (vTensor V a b) = vTensor V (F.obj a) (F.obj b))
    (h_left : ∀ a b c : C, (ρ_ (a ⟶[V] c)).inv ≫ ((a ⟶[V] c) ◁ eId V b) ≫
        eTensorHom V a b c b ≫ F.map (vTensor V a b) (vTensor V c b) ≫
          eHomCast V (h_tensor a b) (h_tensor c b) =
        F.map a c ≫ (ρ_ (F.obj a ⟶[V] F.obj c)).inv ≫ ((F.obj a ⟶[V] F.obj c) ◁ eId V (F.obj b)) ≫
          eTensorHom V (F.obj a) (F.obj b) (F.obj c) (F.obj b))
    (h_right : ∀ a b d : C, (λ_ (b ⟶[V] d)).inv ≫ (eId V a ▷ (b ⟶[V] d)) ≫
        eTensorHom V a b a d ≫ F.map (vTensor V a b) (vTensor V a d) ≫
          eHomCast V (h_tensor a b) (h_tensor a d) =
        F.map b d ≫ (λ_ (F.obj b ⟶[V] F.obj d)).inv ≫ (eId V (F.obj a) ▷ (F.obj b ⟶[V] F.obj d)) ≫
          eTensorHom V (F.obj a) (F.obj b) (F.obj a) (F.obj d)) : VMonoidalFunctor V C D :=
  mkOfSeparate F h_unit (strictTensorator F h_tensor) (by dsimp [strictTensorator]; simp)
    (fun a b c ↦ by
      dsimp only [strictTensorator]
      rw [ePostComp_eId_eHomCast (h_tensor c b), ePreComp_eId_eHomCast (h_tensor a b)]
      simpa [Category.assoc] using
        congrArg (· ≫ eHomCast V (h_tensor a b).symm rfl) (h_left a b c))
    (fun a b d ↦ by
      dsimp only [strictTensorator]
      rw [ePostComp_eId_eHomCast (h_tensor a d), ePreComp_eId_eHomCast (h_tensor a b)]
      simpa [Category.assoc] using
        congrArg (· ≫ eHomCast V (h_tensor a b).symm rfl) (h_right a b d))
    (strict_assoc F h_tensor)
end Strict
end Basic

section TensorFunctors
/-- The enriched endofunctor `a ⊗_C - : C ⥤ C` on a `V`-monoidal category `C`. -/
def leftTensorFunctor (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    (C : Type u₁) [VMonoidalCategory V C] (a : C) : EnrichedFunctor V C C where
  obj b := vTensor V a b
  map b d := (λ_ (b ⟶[V] d)).inv ≫ (eId V a ▷ (b ⟶[V] d)) ≫ eTensorHom V a b a d
  map_id b := by rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc, e_tensor_id]
  map_comp b c d := by
    have hμ : ∀ X Y : V, ((λ_ X).inv ⊗ₘ (λ_ Y).inv) ≫ tensorμ (𝟙_ V) X (𝟙_ V) Y =
        (λ_ (X ⊗ Y)).inv ≫ ((λ_ (𝟙_ V)).inv ▷ (X ⊗ Y)) := fun X Y ↦ by
      dsimp only [tensorμ]; rw [braiding_tensorUnit_right]; monoidal
    rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc,
      e_braided_interchange V a a a b c d]
    slice_rhs 2 3 => rw [← tensorHom_id (eId V a), ← tensorHom_id (eId V a),
      tensorμ_natural (eId V a) (𝟙 _) (eId V a) (𝟙 _)]
    slice_rhs 1 2 => rw [hμ]
    rw [Category.assoc, Category.assoc, Category.assoc]
    slice_rhs 3 4 => rw [id_tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    slice_rhs 2 3 => rw [← tensorHom_id (λ_ (𝟙_ V)).inv, tensorHom_comp_tensorHom]
    rw [Category.id_comp, ← gradedComp_def, gradedComp_eId_eId a, ← Category.assoc, tensorHom_def']
    simp only [Category.assoc]; rw [← leftUnitor_inv_naturality_assoc]

/-- The enriched endofunctor `- ⊗_C b : C ⥤ C` on a `V`-monoidal category `C`. -/
def rightTensorFunctor (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    (C : Type u₁) [VMonoidalCategory V C] (b : C) : EnrichedFunctor V C C where
  obj a := vTensor V a b
  map a c := (ρ_ (a ⟶[V] c)).inv ≫ ((a ⟶[V] c) ◁ eId V b) ≫ eTensorHom V a b c b
  map_id a := by
    rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc, ← unitors_inv_equal, e_tensor_id]
  map_comp a c e := by
    have hμ : ∀ X Y : V, ((ρ_ X).inv ⊗ₘ (ρ_ Y).inv) ≫ tensorμ X (𝟙_ V) Y (𝟙_ V) =
        (ρ_ (X ⊗ Y)).inv ≫ ((X ⊗ Y) ◁ (λ_ (𝟙_ V)).inv) := fun X Y ↦ by
      dsimp only [tensorμ]; rw [braiding_tensorUnit_left]; monoidal
    rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc,
      e_braided_interchange V a c e b b b]
    slice_rhs 2 3 => rw [← id_tensorHom (X := a ⟶[V] c) (eId V b),
      ← id_tensorHom (X := c ⟶[V] e) (eId V b), tensorμ_natural (𝟙 _) (eId V b) (𝟙 _) (eId V b)]
    slice_rhs 1 2 => rw [hμ]
    rw [Category.assoc, Category.assoc, Category.assoc]
    slice_rhs 3 4 => rw [id_tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    slice_rhs 2 3 => rw [← id_tensorHom _ (λ_ (𝟙_ V)).inv, tensorHom_comp_tensorHom]
    rw [Category.id_comp, ← gradedComp_def, gradedComp_eId_eId b, ← Category.assoc, tensorHom_def]
    simp only [Category.assoc]; rw [← rightUnitor_inv_naturality_assoc]

/-- The identity $\mathcal{V}$-monoidal functor on `C`. -/
def id (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    (C : Type u₁) [VMonoidalCategory V C] : VMonoidalFunctor V C C where
  toEnrichedFunctor := EnrichedFunctor.id V C; obj_tensorUnit := rfl
  tensorator a b := ⟨eId V (vTensor V a b), eId V (vTensor V a b),
    by dsimp only [EnrichedFunctor.id]; exact gradedComp_eId_eId _,
    by dsimp only [EnrichedFunctor.id]; exact gradedComp_eId_eId _⟩
  tensorator_unit := by dsimp only [EnrichedFunctor.id]; exact eId_comp_eHomCast V _
  naturality a b c d := by dsimp [EnrichedFunctor.id, ePostComp, ePreComp]; simp
  assoc a b c := by
    apply homOf_injective; refine (homOf_eHomCast _ _ _).trans ?_; dsimp only [EnrichedFunctor.id]
    rw [homOf_gradedComp, homOf_gradedComp, gradedTensor_eId_eId, gradedTensor_eId_eId]
    simp only [homOf_eId, Category.comp_id, Category.id_comp]
    exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
end TensorFunctors

section Composition
variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {B : Type u₁} {C : Type u₂} {D : Type u₃} {E : Type u₄}
variable [VMonoidalCategory V B] [VMonoidalCategory V C] [VMonoidalCategory V D]
  [VMonoidalCategory V E]

/-- For fixed `a : C`, `α_{a, -}` as a `1_V`-graded natural transformation. -/
def tensoratorRightNatTrans (F : VMonoidalFunctor V C D) (a : C) :
    TauCeti.UnitGradedNatTrans ((leftTensorFunctor V C a).comp V F.toEnrichedFunctor)
      (F.toEnrichedFunctor.comp V (leftTensorFunctor V D (F.obj a))) where
  app b := (F.tensorator a b).hom
  naturality b d := (unitGradedNat_iff_ePostComp_ePreComp
    (F := (leftTensorFunctor V C a).comp V F.toEnrichedFunctor)
    (G := F.toEnrichedFunctor.comp V (leftTensorFunctor V D (F.obj a)))
    (F.tensorator a b).hom (F.tensorator a d).hom).mpr (by
      dsimp only [leftTensorFunctor, EnrichedFunctor.comp]; simpa [Category.assoc] using
        F.rightNaturality a b d)

/-- For fixed `b : C`, `α_{-, b}` as a `1_V`-graded natural transformation. -/
def tensoratorLeftNatTrans (F : VMonoidalFunctor V C D) (b : C) :
    TauCeti.UnitGradedNatTrans ((rightTensorFunctor V C b).comp V F.toEnrichedFunctor)
      (F.toEnrichedFunctor.comp V (rightTensorFunctor V D (F.obj b))) where
  app a := (F.tensorator a b).hom
  naturality a c := (unitGradedNat_iff_ePostComp_ePreComp
    (F := (rightTensorFunctor V C b).comp V F.toEnrichedFunctor)
    (G := F.toEnrichedFunctor.comp V (rightTensorFunctor V D (F.obj b)))
    (F.tensorator a b).hom (F.tensorator c b).hom).mpr (by
      dsimp only [rightTensorFunctor, EnrichedFunctor.comp]; simpa [Category.assoc] using
        F.leftNaturality a b c)

@[simp] theorem id_obj (X : C) : (id V C).obj X = X := rfl
@[simp] theorem id_map (X Y : C) : (id V C).map X Y = 𝟙 (X ⟶[V] Y) := rfl
@[simp] theorem id_tensorator_hom (a b : C) :
    ((id V C).tensorator a b).hom = eId V (vTensor V a b) := rfl
@[simp] theorem id_tensorator_inv (a b : C) :
    ((id V C).tensorator a b).inv = eId V (vTensor V a b) := rfl
theorem id_isStrict : (id V C).IsStrict := ⟨fun _ _ ↦ rfl, fun a b ↦ by simp⟩

theorem gradedNatTrans_precomp_unit {u : V} {P Q : EnrichedFunctor V B C}
    (σ : GradedNatTrans ((Center.ofBraided V).obj u) P Q) (f : 𝟙_ V ⟶ u) (x y : B) :
    (β_ (𝟙_ V) (x ⟶[V] y)).hom ≫ (P.map x y ⊗ₘ (f ≫ σ.app y)) ≫
        eComp V (P.obj x) (P.obj y) (Q.obj y) =
      ((f ≫ σ.app x) ⊗ₘ Q.map x y) ≫ eComp V (P.obj x) (Q.obj x) (Q.obj y) :=
  ((enrichedNatTransYoneda P Q).map (op f) σ).naturality x y

theorem unitHCompLeft_natural (F : EnrichedFunctor V B C) {G H : EnrichedFunctor V C D}
    (μ : TauCeti.UnitGradedNatTrans G H) (x y : B) :
    (β_ (𝟙_ V) (x ⟶[V] y)).hom ≫ ((F.comp V G).map x y ⊗ₘ μ.app (F.obj y)) ≫
        eComp V (G.obj (F.obj x)) (G.obj (F.obj y)) (H.obj (F.obj y)) =
      (μ.app (F.obj x) ⊗ₘ (F.comp V H).map x y) ≫
        eComp V (G.obj (F.obj x)) (H.obj (F.obj x)) (H.obj (F.obj y)) := by
  let σ := gradedNatTransHComp V (TauCeti.UnitGradedNatTrans.id F) μ
  have happ (z : B) : (λ_ (𝟙_ V)).inv ≫ σ.app z = μ.app (F.obj z) := by
    let m : 𝟙_ V ⟶ (G.obj (F.obj z) ⟶[V] H.obj (F.obj z)) := μ.app (F.obj z)
    dsimp only [σ]; rw [gradedNatTransHComp_app, TauCeti.UnitGradedNatTrans.id_app]
    change (λ_ (𝟙_ V)).inv ≫ (eId V (F.obj z) ⊗ₘ m) ≫ (G.map _ _ ▷ _) ≫ eComp V _ _ _ = m
    rw [← tensorHom_id (G.map _ _), ← Category.assoc (eId V _ ⊗ₘ m), tensorHom_comp_tensorHom,
      Category.comp_id, G.map_id]; exact gradedComp_eId_left m
  have hn := gradedNatTrans_precomp_unit σ (λ_ (𝟙_ V)).inv x y; rwa [happ x, happ y] at hn

theorem unitHCompRight_natural {F G : EnrichedFunctor V B C}
    (κ : TauCeti.UnitGradedNatTrans F G) (H : EnrichedFunctor V C D) (x y : B) :
    (β_ (𝟙_ V) (x ⟶[V] y)).hom ≫
        ((F.comp V H).map x y ⊗ₘ (κ.app y ≫ H.map (F.obj y) (G.obj y))) ≫
        eComp V (H.obj (F.obj x)) (H.obj (F.obj y)) (H.obj (G.obj y)) =
      ((κ.app x ≫ H.map (F.obj x) (G.obj x)) ⊗ₘ (G.comp V H).map x y) ≫
        eComp V (H.obj (F.obj x)) (H.obj (G.obj x)) (H.obj (G.obj y)) := by
  let σ := gradedNatTransHComp V κ (TauCeti.UnitGradedNatTrans.id H)
  have happ (z : B) : (λ_ (𝟙_ V)).inv ≫ σ.app z = κ.app z ≫ H.map (F.obj z) (G.obj z) := by
    let k : 𝟙_ V ⟶ (F.obj z ⟶[V] G.obj z) := κ.app z
    dsimp only [σ]; rw [gradedNatTransHComp_app, TauCeti.UnitGradedNatTrans.id_app]
    change (λ_ (𝟙_ V)).inv ≫ (k ⊗ₘ eId V (H.obj (G.obj z))) ≫ (H.map _ _ ▷ _) ≫ eComp V _ _ _ =
      k ≫ H.map (F.obj z) (G.obj z)
    rw [← tensorHom_id (H.map _ _), ← Category.assoc (k ⊗ₘ _), tensorHom_comp_tensorHom,
      Category.comp_id]; exact gradedComp_eId_right (k ≫ H.map (F.obj z) (G.obj z))
  have hn := gradedNatTrans_precomp_unit σ (λ_ (𝟙_ V)).inv x y; rwa [happ x, happ y] at hn

private theorem tensorator_unit_forget (F : VMonoidalFunctor V C D) :
    homOf V (F.tensorator (vUnit V C) (vUnit V C)).hom =
      eqToHom (congrArg (of V) ((congrArg F.obj (vUnit_tensor V (vUnit V C))).trans
        F.obj_tensorUnit)) ≫ eqToHom (congrArg (of V) ((congrArg₂ (vTensor V)
          F.obj_tensorUnit F.obj_tensorUnit).trans (vUnit_tensor V (vUnit V D)))).symm := by
  have h := congrArg (homOf V) F.tensorator_unit
  rw [homOf_eHomCast, homOf_eId] at h
  simpa [Category.assoc] using congrArg (fun q ↦ eqToHom (congrArg (of V) ((congrArg F.obj
    (vUnit_tensor V (vUnit V C))).trans F.obj_tensorUnit)) ≫ q ≫ eqToHom (congrArg (of V)
      ((congrArg₂ (vTensor V) F.obj_tensorUnit F.obj_tensorUnit).trans
        (vUnit_tensor V (vUnit V D)))).symm) h

theorem comp_tensorator_unit (F : VMonoidalFunctor V B C) (G : VMonoidalFunctor V C D) :
    ((λ_ (𝟙_ V)).inv ≫ gradedComp V ((F.tensorator (vUnit V B) (vUnit V B)).hom ≫ G.map _ _)
          (G.tensorator (F.obj (vUnit V B)) (F.obj (vUnit V B))).hom) ≫
        eHomCast V ((congrArg (fun x ↦ G.obj (F.obj x)) (vUnit_tensor V (vUnit V B))).trans
            ((congrArg G.obj F.obj_tensorUnit).trans G.obj_tensorUnit))
          ((congrArg₂ (vTensor V) ((congrArg G.obj F.obj_tensorUnit).trans G.obj_tensorUnit)
            ((congrArg G.obj F.obj_tensorUnit).trans G.obj_tensorUnit)).trans
            (vUnit_tensor V (vUnit V D))) = eId V (vUnit V D) := by
  apply homOf_injective
  have hGF : ∀ {u : C} (hu : u = vUnit V C), homOf V (G.tensorator u u).hom =
      eqToHom (congrArg (of V) (congrArg G.obj (congrArg₂ (vTensor V) hu hu))) ≫
        homOf V (G.tensorator (vUnit V C) (vUnit V C)).hom ≫ eqToHom (congrArg (of V)
          (congrArg₂ (vTensor V) (congrArg G.obj hu).symm (congrArg G.obj hu).symm)) := by
    rintro u rfl; simp
  rw [homOf_eHomCast, homOf_gradedComp, homOf_map, homOf_eId, tensorator_unit_forget F,
    hGF F.obj_tensorUnit, tensorator_unit_forget G, G.toEnrichedFunctor.forget.map_comp]
  simp only [eqToHom_map, EnrichedFunctor.forget_obj, eqToHom_trans, eqToHom_refl]

private theorem comp_whisker_nat (F : VMonoidalFunctor V B C) (G : VMonoidalFunctor V C D)
    {SB : EnrichedFunctor V B B} {SC : EnrichedFunctor V C C} {SD : EnrichedFunctor V D D}
    (κ : TauCeti.UnitGradedNatTrans (SB.comp V F.toEnrichedFunctor)
      (F.toEnrichedFunctor.comp V SC))
    (μ : TauCeti.UnitGradedNatTrans (SC.comp V G.toEnrichedFunctor)
      (G.toEnrichedFunctor.comp V SD)) (x y : B) :
    (SB.comp V (F.toEnrichedFunctor.comp V G.toEnrichedFunctor)).map x y ≫ ePostComp V _ _
        ((λ_ (𝟙_ V)).inv ≫ gradedComp V (κ.app y ≫ G.map _ _) (μ.app (F.obj y))) =
      ((F.toEnrichedFunctor.comp V G.toEnrichedFunctor).comp V SD).map x y ≫ ePreComp V
        ((λ_ (𝟙_ V)).inv ≫ gradedComp V (κ.app x ≫ G.map _ _) (μ.app (F.obj x))) _ := by
  let h1 : TauCeti.UnitGradedNatTrans (SB.comp V (F.toEnrichedFunctor.comp V G.toEnrichedFunctor))
      (F.toEnrichedFunctor.comp V (SC.comp V G.toEnrichedFunctor)) :=
    { app := fun z ↦ κ.app z ≫ G.map _ _, naturality := fun a b ↦ by
        simpa only [Center.ofBraided, Center.ofBraidedObj, EnrichedFunctor.comp, Category.assoc]
          using unitHCompRight_natural κ G.toEnrichedFunctor a b }
  let h2 : TauCeti.UnitGradedNatTrans (F.toEnrichedFunctor.comp V (SC.comp V G.toEnrichedFunctor))
      ((F.toEnrichedFunctor.comp V G.toEnrichedFunctor).comp V SD) :=
    { app := fun z ↦ μ.app (F.obj z), naturality := fun a b ↦ by
        simpa only [Center.ofBraided, Center.ofBraidedObj, EnrichedFunctor.comp, Category.assoc]
          using unitHCompLeft_natural F.toEnrichedFunctor μ a b }
  exact (unitGradedNat_iff_ePostComp_ePreComp _ _).mp
    (gradedNatTrans_precomp_unit (gradedNatTransVComp V h1 h2) (λ_ (𝟙_ V)).inv x y)

theorem comp_leftNaturality (F : VMonoidalFunctor V B C) (G : VMonoidalFunctor V C D) :
    LeftNaturalityForVMonoidal V (F.toEnrichedFunctor.comp V G.toEnrichedFunctor)
      (fun a b ↦ (λ_ (𝟙_ V)).inv ≫ gradedComp V ((F.tensorator a b).hom ≫ G.map _ _)
        (G.tensorator (F.obj a) (F.obj b)).hom) := fun a b c ↦ by
  have h := comp_whisker_nat F G
    (tensoratorLeftNatTrans F b) (tensoratorLeftNatTrans G (F.obj b)) a c
  dsimp only [rightTensorFunctor, tensoratorLeftNatTrans, EnrichedFunctor.comp] at h ⊢
  simpa [Category.assoc] using h

theorem comp_rightNaturality (F : VMonoidalFunctor V B C) (G : VMonoidalFunctor V C D) :
    RightNaturalityForVMonoidal V (F.toEnrichedFunctor.comp V G.toEnrichedFunctor)
      (fun a b ↦ (λ_ (𝟙_ V)).inv ≫ gradedComp V ((F.tensorator a b).hom ≫ G.map _ _)
        (G.tensorator (F.obj a) (F.obj b)).hom) := fun a b d ↦ by
  have h := comp_whisker_nat F G
    (tensoratorRightNatTrans F a) (tensoratorRightNatTrans G (F.obj a)) b d
  dsimp only [leftTensorFunctor, tensoratorRightNatTrans, EnrichedFunctor.comp] at h ⊢
  simpa [Category.assoc] using h

theorem comp_associativity (F : VMonoidalFunctor V B C) (G : VMonoidalFunctor V C D) :
    AssociativityForVMonoidal V (F.toEnrichedFunctor.comp V G.toEnrichedFunctor)
      (fun a b ↦ (λ_ (𝟙_ V)).inv ≫ gradedComp V ((F.tensorator a b).hom ≫ G.map _ _)
          (G.tensorator (F.obj a) (F.obj b)).hom) := by
  intro a b c; apply homOf_injective
  have h0 := congrArg (G.toEnrichedFunctor.forget.map ∘ homOf V) (F.assoc a b c)
  simp only [Function.comp_apply, homOf_eHomCast, homOf_gradedComp,
    G.toEnrichedFunctor.forget.map_comp, eqToHom_map, EnrichedFunctor.forget_obj] at h0
  have hFa' := congrArg (· ≫ eqToHom (congrArg (of V)
      (congrArg G.obj (vTensor_assoc V (F.obj a) (F.obj b) (F.obj c)))).symm) h0
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hFa'
  simp only [← homOf_map] at hFa'
  have hGa := congrArg (homOf V) (G.assoc (F.obj a) (F.obj b) (F.obj c))
  rw [homOf_eHomCast, homOf_gradedComp, homOf_gradedComp] at hGa
  have hGL := G.naturality_homOf (F.tensorator a b).hom (eId V (F.obj c))
  have hGR := G.naturality_homOf (eId V (F.obj a)) (F.tensorator b c).hom
  rw [G.map_id, ← homOf_map] at hGL hGR
  have hsp {x₁ x₂ x₃ y₁ y₂ y₃ : D} (f₁ : 𝟙_ V ⟶ (x₁ ⟶[V] x₂)) (f₂ : 𝟙_ V ⟶ (x₂ ⟶[V] x₃))
      (g₁ : 𝟙_ V ⟶ (y₁ ⟶[V] y₂)) (g₂ : 𝟙_ V ⟶ (y₂ ⟶[V] y₃)) :
      homOf V ((λ_ (𝟙_ V)).inv ≫ gradedTensor V ((λ_ (𝟙_ V)).inv ≫ gradedComp V f₁ f₂)
          ((λ_ (𝟙_ V)).inv ≫ gradedComp V g₁ g₂)) =
        homOf V ((λ_ (𝟙_ V)).inv ≫ gradedTensor V f₁ g₁) ≫
          homOf V ((λ_ (𝟙_ V)).inv ≫ gradedTensor V f₂ g₂) := by
    rw [← homOf_gradedComp, gradedTensor_comp_gradedTensor]
  dsimp only [AssociativityForVMonoidal, EnrichedFunctor.comp]
  refine (homOf_eHomCast _ _ _).trans ?_
  rw [homOf_gradedComp, homOf_gradedComp, homOf_gradedComp, homOf_gradedComp]
  conv_lhs => rw [← gradedComp_eId_eId (G.obj (F.obj c)), hsp]
  conv_rhs => rw [← gradedComp_eId_eId (G.obj (F.obj a)), hsp]
  have reassocMid {p q r s t q' : ForgetEnrichment V D} {f : p ⟶ q} {g : q ⟶ r} {h : r ⟶ s}
      {k : s ⟶ t} {g' : q ⟶ q'} {h' : q' ⟶ s} (hm : g' ≫ h' = g ≫ h) :
      (f ≫ g) ≫ (h ≫ k) = (f ≫ g') ≫ (h' ≫ k) := by
    rw [Category.assoc, ← Category.assoc g, ← hm, Category.assoc, ← Category.assoc]
  have assocBridge {p₀ p₁ p₂ p₃ p₄ q₂ q₃ q₄ : ForgetEnrichment V D} {e₀ : p₀ ⟶ p₁}
      {a₁ : p₁ ⟶ p₂} {c₁ : p₂ ⟶ p₃} {bd₁ : p₃ ⟶ p₄} {e₃ : p₄ ⟶ q₄} {a₂ : p₀ ⟶ q₂} {c₂ : q₂ ⟶ q₃}
      {e₁ : q₃ ⟶ p₃} {bd₂ : q₃ ⟶ q₄} (h1 : e₀ ≫ a₁ ≫ c₁ = a₂ ≫ c₂ ≫ e₁)
      (h2 : e₁ ≫ bd₁ ≫ e₃ = bd₂) : e₀ ≫ ((a₁ ≫ c₁) ≫ bd₁) ≫ e₃ = (a₂ ≫ c₂) ≫ bd₂ := by
    calc e₀ ≫ ((a₁ ≫ c₁) ≫ bd₁) ≫ e₃ = (e₀ ≫ a₁ ≫ c₁) ≫ (bd₁ ≫ e₃) := by simp [Category.assoc]
      _ = a₂ ≫ c₂ ≫ (e₁ ≫ bd₁ ≫ e₃) := by rw [h1]; simp [Category.assoc]
      _ = (a₂ ≫ c₂) ≫ bd₂ := by rw [h2]; simp [Category.assoc]
  rw [reassocMid hGL, reassocMid hGR]; exact assocBridge hFa' hGa

/-- Composition of $\mathcal{V}$-monoidal functors (`enriched.tex:1438-1508`). -/
def comp (F : VMonoidalFunctor V B C) (G : VMonoidalFunctor V C D) : VMonoidalFunctor V B D :=
  mkOfSeparate (F.toEnrichedFunctor.comp V G.toEnrichedFunctor)
    ((congrArg G.obj F.obj_tensorUnit).trans G.obj_tensorUnit)
    (fun a b ↦
      let m : UnitGradedIso V (G.obj (F.obj (vTensor V a b)))
          (G.obj (vTensor V (F.obj a) (F.obj b))) :=
        ⟨(F.tensorator a b).hom ≫ G.map _ _, (F.tensorator a b).inv ≫ G.map _ _,
          map_gradedIso_hom_inv _ _, map_gradedIso_hom_inv _ (F.tensorator a b).symm⟩
      ⟨(λ_ (𝟙_ V)).inv ≫ gradedComp V m.hom (G.tensorator (F.obj a) (F.obj b)).hom,
        (λ_ (𝟙_ V)).inv ≫ gradedComp V (G.tensorator (F.obj a) (F.obj b)).inv m.inv,
        gradedComp_iso_cancel m _, gradedComp_iso_cancel (G.tensorator _ _).symm m.symm⟩)
    (comp_tensorator_unit F G) (comp_leftNaturality F G) (comp_rightNaturality F G)
    (comp_associativity F G)

@[simp] theorem comp_obj (F : VMonoidalFunctor V B C) (G : VMonoidalFunctor V C D) (x : B) :
    (F.comp G).obj x = G.obj (F.obj x) := rfl
@[simp] theorem comp_map (F : VMonoidalFunctor V B C) (G : VMonoidalFunctor V C D) (x y : B) :
    (F.comp G).map x y = F.map x y ≫ G.map (F.obj x) (F.obj y) := rfl
@[simp] theorem comp_tensorator_hom (F : VMonoidalFunctor V B C) (G : VMonoidalFunctor V C D)
    (a b : B) : ((F.comp G).tensorator a b).hom = (λ_ (𝟙_ V)).inv ≫
      gradedComp V ((F.tensorator a b).hom ≫ G.map _ _)
        (G.tensorator (F.obj a) (F.obj b)).hom := rfl
@[simp] theorem comp_tensorator_inv (F : VMonoidalFunctor V B C) (G : VMonoidalFunctor V C D)
    (a b : B) : ((F.comp G).tensorator a b).inv = (λ_ (𝟙_ V)).inv ≫
      gradedComp V (G.tensorator (F.obj a) (F.obj b)).inv
        ((F.tensorator a b).inv ≫ G.map _ _) := rfl
@[simp] theorem id_comp (F : VMonoidalFunctor V C D) : (id V C).comp F = F := by
  refine ext (fun _ ↦ rfl) (fun _ _ ↦ by simp) fun a b ↦ ?_
  dsimp only [comp_tensorator_hom, id_obj, id_tensorator_hom]
  simpa [eHomCast_def] using gradedComp_eId_left (F.tensorator a b).hom
@[simp] theorem comp_id (F : VMonoidalFunctor V C D) : F.comp (id V D) = F := by
  refine ext (fun _ ↦ rfl) (fun _ _ ↦ by simp) fun a b ↦ ?_
  dsimp only [comp_tensorator_hom, id_obj, id_map, id_tensorator_hom]
  simpa [eHomCast_def] using gradedComp_eId_right (F.tensorator a b).hom

/-- Strict associativity of $\mathcal{V}$-monoidal functor composition
(`enriched.tex:1455-1508`). -/
theorem comp_assoc (F : VMonoidalFunctor V B C) (G : VMonoidalFunctor V C D)
    (H : VMonoidalFunctor V D E) : (F.comp G).comp H = F.comp (G.comp H) := by
  refine ext (fun _ ↦ rfl) (fun _ _ ↦ by simp) fun a b ↦ ?_
  apply homOf_injective; dsimp only [comp_obj, comp_map, comp_tensorator_hom]
  simp only [eHomCast_rfl, Category.comp_id]
  rw [homOf_gradedComp, homOf_map, homOf_gradedComp, homOf_gradedComp, homOf_gradedComp,
    ← Category.assoc (F.tensorator a b).hom]
  simp only [homOf_map, Functor.map_comp]; simp only [Category.assoc]

theorem IsStrict.comp {F : VMonoidalFunctor V B C} {G : VMonoidalFunctor V C D}
    (hF : F.IsStrict) (hG : G.IsStrict) : (F.comp G).IsStrict := by
  rcases hF with ⟨hFo, hFt⟩; rcases hG with ⟨hGo, hGt⟩
  refine ⟨fun a b ↦ (congrArg G.obj (hFo a b)).trans (hGo (F.obj a) (F.obj b)), fun a b ↦ ?_⟩
  apply homOf_injective; dsimp only [comp_obj, comp_tensorator_hom]
  refine Eq.trans ?_ (homOf_eId_eHomCast _).symm
  simp only [homOf_gradedComp, homOf_map, hFt a b, hGt (F.obj a) (F.obj b),
    homOf_eId_eHomCast, eqToHom_map, EnrichedFunctor.forget_obj, eqToHom_trans]
end Composition
end VMonoidalFunctor
end VMonoidalFunctorDef

section NatIsoAndEquiv
section NatIso
variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {B : Type u₁} {C : Type u₂} {D : Type u₃}
variable [VMonoidalCategory V B] [VMonoidalCategory V C] [VMonoidalCategory V D]

/-- A $1_{\mathcal{V}}$-graded monoidal natural isomorphism between $\mathcal{V}$-monoidal
functors `F, G : VMonoidalFunctor V C D`. -/
structure VMonoidalNatIso (F G : VMonoidalFunctor V C D) where
  /-- Forward `1_V`-graded natural transformation `F ⟹ G`. -/
  hom : TauCeti.UnitGradedNatTrans F.toEnrichedFunctor G.toEnrichedFunctor
  /-- Inverse `1_V`-graded natural transformation `G ⟹ F`. -/
  inv : TauCeti.UnitGradedNatTrans G.toEnrichedFunctor F.toEnrichedFunctor
  /-- Left-to-right inverse identity at each object. -/
  hom_inv_id : ∀ a : C, (λ_ (𝟙_ V)).inv ≫ gradedComp V (hom.app a) (inv.app a) = eId V (F.obj a)
  /-- Right-to-left inverse identity at each object. -/
  inv_hom_id : ∀ a : C, (λ_ (𝟙_ V)).inv ≫ gradedComp V (inv.app a) (hom.app a) = eId V (G.obj a)
  /-- Compatibility with tensorators: `α^F_{a,b} ≫ (σ_a ⊗ σ_b) = σ_{ab} ≫ α^G_{a,b}`. -/
  tensorator_compat : ∀ a b : C,
    (λ_ (𝟙_ V)).inv ≫ gradedComp V (F.tensorator a b).hom
        ((λ_ (𝟙_ V)).inv ≫ gradedTensor V (hom.app a) (hom.app b)) =
      (λ_ (𝟙_ V)).inv ≫ gradedComp V (hom.app (vTensor V a b)) (G.tensorator a b).hom

namespace VMonoidalNatIso
@[ext] theorem ext {F G : VMonoidalFunctor V C D} {σ τ : VMonoidalNatIso F G}
    (h : ∀ a : C, σ.hom.app a = τ.hom.app a) : σ = τ := by
  have hhom : σ.hom = τ.hom := GradedNatTrans.ext (funext h)
  have hinv : σ.inv = τ.inv := GradedNatTrans.ext (funext fun a ↦ by
    have hi1 : IsInverseOf V (σ.hom.app a) (σ.inv.app a) := ⟨σ.hom_inv_id a, σ.inv_hom_id a⟩
    rw [h a] at hi1; exact (IsInverseOf.unique V hi1 ⟨τ.hom_inv_id a, τ.inv_hom_id a⟩).symm)
  cases σ; cases τ; subst hhom; subst hinv; rfl

/-- The `UnitGradedIso` at a component `a : C`. -/
def componentIso {F G : VMonoidalFunctor V C D} (σ : VMonoidalNatIso F G) (a : C) :
    UnitGradedIso V (F.obj a) (G.obj a) :=
  ⟨σ.hom.app a, σ.inv.app a, σ.hom_inv_id a, σ.inv_hom_id a⟩

theorem homOf_tensorator_compat {F G : VMonoidalFunctor V C D} (σ : VMonoidalNatIso F G)
    (a b : C) : homOf V (F.tensorator a b).hom ≫ homOf V
        ((λ_ (𝟙_ V)).inv ≫ gradedTensor V (σ.componentIso a).hom (σ.componentIso b).hom) =
      homOf V (σ.componentIso (vTensor V a b)).hom ≫ homOf V (G.tensorator a b).hom :=
  (homOf_gradedComp _ _).symm.trans ((congrArg (homOf V)
    (σ.tensorator_compat a b)).trans (homOf_gradedComp _ _))

/-- Unit component compatibility: `σ_{1_C} = j_{1_D}`. -/
theorem unit_app {F G : VMonoidalFunctor V C D} (σ : VMonoidalNatIso F G) :
    σ.hom.app (vUnit V C) ≫ eHomCast V F.obj_tensorUnit G.obj_tensorUnit = eId V (vUnit V D) := by
  apply homOf_injective
  let ui := (eqToIso (congrArg (of V) F.obj_tensorUnit)).symm ≪≫
    (σ.componentIso (vUnit V C)).toForgetIso ≪≫ eqToIso (congrArg (of V) G.obj_tensorUnit)
  have hts : ∀ {x y : D} (hx : x = vUnit V D) (hy : y = vUnit V D) (f : 𝟙_ V ⟶ (x ⟶[V] y)),
      homOf V ((λ_ (𝟙_ V)).inv ≫ gradedTensor V f f) = eqToHom (congrArg (of V)
        ((congrArg₂ (vTensor V) hx hx).trans (vUnit_tensor V (vUnit V D)))) ≫
        homOf V (f ≫ eHomCast V hx hy) ≫ homOf V (f ≫ eHomCast V hx hy) ≫ eqToHom (congrArg
          (of V) ((congrArg₂ (vTensor V) hy hy).trans (vUnit_tensor V (vUnit V D))).symm) := by
    rintro x y rfl rfl f
    rw [show (λ_ (𝟙_ V)).inv ≫ gradedTensor V f f = (λ_ (𝟙_ V)).inv ≫
        gradedComp V ((λ_ (𝟙_ V)).inv ≫ gradedTensor V (eId V (vUnit V D)) f)
          ((λ_ (𝟙_ V)).inv ≫ gradedTensor V f (eId V (vUnit V D))) by
        rw [gradedTensor_comp_gradedTensor, gradedComp_eId_left, gradedComp_eId_right],
      homOf_gradedComp, gradedTensor_eId_left_unit, gradedTensor_eId_right_unit,
      homOf_eHomCast, homOf_eHomCast]; simp
  have hcast : ∀ {x y : C} (h : x = y), homOf V (σ.componentIso x).hom =
      eqToHom (congrArg (of V) (congrArg F.obj h)) ≫ homOf V (σ.componentIso y).hom ≫
        eqToHom (congrArg (of V) (congrArg G.obj h).symm) := by rintro x _ rfl; simp
  have htc := σ.homOf_tensorator_compat (vUnit V C) (vUnit V C)
  rw [hts F.obj_tensorUnit G.obj_tensorUnit, hcast (vUnit_tensor V (vUnit V C)),
    VMonoidalFunctor.tensorator_unit_forget F, VMonoidalFunctor.tensorator_unit_forget G] at htc
  have hpre := congrArg (fun q ↦ eqToHom (congrArg (of V)
      ((congrArg F.obj (vUnit_tensor V (vUnit V C))).trans F.obj_tensorUnit)).symm ≫ q ≫
    eqToHom (congrArg (of V) ((congrArg₂ (vTensor V) G.obj_tensorUnit
      G.obj_tensorUnit).trans (vUnit_tensor V (vUnit V D))))) htc.symm
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, homOf_eHomCast] at hpre
  have hsq : ui.hom ≫ ui.hom = eqToHom (congrArg (of V) F.obj_tensorUnit).symm ≫
      homOf V (σ.componentIso (vUnit V C)).hom ≫
      eqToHom (congrArg (of V) (G.obj_tensorUnit.trans F.obj_tensorUnit.symm)) ≫
      homOf V (σ.componentIso (vUnit V C)).hom ≫ eqToHom (congrArg (of V) G.obj_tensorUnit) := by
    simp only [ui, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv,
      UnitGradedIso.toForgetIso_hom, Category.assoc, eqToHom_trans_assoc]
  have hu : ui.hom ≫ ui.hom = ui.hom := hsq.trans hpre.symm
  have h1 : ui.hom = 𝟙 _ := by simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Category.id_comp] using congrArg (· ≫ ui.inv) hu
  change homOf V ((σ.componentIso (vUnit V C)).hom ≫ _) = _
  rw [homOf_eHomCast, homOf_eId]; exact h1

/-- Construct a `VMonoidalNatIso` from pointwise `UnitGradedIso`s and naturality of `.hom`. -/
def ofComponents {F G : VMonoidalFunctor V C D}
    (app : ∀ a : C, UnitGradedIso V (F.obj a) (G.obj a)) (naturality : ∀ a b : C,
      (β_ (𝟙_ V) (a ⟶[V] b)).hom ≫ (F.map a b ⊗ₘ (app b).hom) ≫
          eComp V (F.obj a) (F.obj b) (G.obj b) =
        ((app a).hom ⊗ₘ G.map a b) ≫ eComp V (F.obj a) (G.obj a) (G.obj b))
    (tensorator_compat : ∀ a b : C, (λ_ (𝟙_ V)).inv ≫ gradedComp V (F.tensorator a b).hom
          ((λ_ (𝟙_ V)).inv ≫ gradedTensor V (app a).hom (app b).hom) =
        (λ_ (𝟙_ V)).inv ≫ gradedComp V (app (vTensor V a b)).hom (G.tensorator a b).hom) :
    VMonoidalNatIso F G where
  hom := { app := fun a ↦ (app a).hom, naturality := naturality }
  inv :=
    { app := fun a ↦ (app a).inv
      naturality := fun a b ↦ by
        have h1 := (TauCeti.unitGradedNaturality_iff F.toEnrichedFunctor G.toEnrichedFunctor
          a b (app a).hom (app b).hom).mp (naturality a b)
        let fm : (a ⟶[V] b) ⟶ (of V (F.obj a) ⟶[V] of V (F.obj b)) := F.map a b
        let gm : (a ⟶[V] b) ⟶ (of V (G.obj a) ⟶[V] of V (G.obj b)) := G.map a b
        change fm ≫ eHomWhiskerLeft V _ (app b).toForgetIso.hom =
          gm ≫ eHomWhiskerRight V (app a).toForgetIso.hom _ at h1
        have h2 : gm ≫ eHomWhiskerLeft V _ (app b).toForgetIso.inv =
            fm ≫ eHomWhiskerRight V (app a).toForgetIso.inv _ := by
          rw [← Category.id_comp (eHomWhiskerLeft V _ _), ← eHomWhiskerRight_id,
            ← (app a).toForgetIso.inv_hom_id, eHomWhiskerRight_comp_assoc, ← Category.assoc gm,
            ← h1, Category.assoc, ← Category.assoc (eHomWhiskerLeft V _ _), eHom_whisker_exchange,
            Category.assoc, ← eHomWhiskerLeft_comp, (app b).toForgetIso.hom_inv_id,
            eHomWhiskerLeft_id, Category.comp_id]
        exact (TauCeti.unitGradedNaturality_iff G.toEnrichedFunctor F.toEnrichedFunctor
          a b (app a).inv (app b).inv).mpr h2 }
  hom_inv_id a := (app a).hom_inv_id; inv_hom_id a := (app a).inv_hom_id
  tensorator_compat := tensorator_compat

/-- Reflexive $\mathcal{V}$-monoidal natural isomorphism. -/
def refl (F : VMonoidalFunctor V C D) : VMonoidalNatIso F F where
  hom :=
    { app := fun a ↦ eId V (F.obj a)
      naturality := fun a b ↦ by
        simpa [TauCeti.UnitGradedNatTrans.id_app] using
          (TauCeti.UnitGradedNatTrans.id F.toEnrichedFunctor).naturality a b }
  inv :=
    { app := fun a ↦ eId V (F.obj a)
      naturality := fun a b ↦ by
        simpa [TauCeti.UnitGradedNatTrans.id_app] using
          (TauCeti.UnitGradedNatTrans.id F.toEnrichedFunctor).naturality a b }
  hom_inv_id _ := gradedComp_eId_eId _; inv_hom_id _ := gradedComp_eId_eId _
  tensorator_compat a b := by
    apply homOf_injective; rw [homOf_gradedComp, homOf_gradedComp, gradedTensor_eId_eId,
      homOf_eId, homOf_eId, Category.comp_id, Category.id_comp]

/-- Symmetric $\mathcal{V}$-monoidal natural isomorphism. -/
def symm {F G : VMonoidalFunctor V C D} (σ : VMonoidalNatIso F G) : VMonoidalNatIso G F where
  hom := σ.inv; inv := σ.hom; hom_inv_id := σ.inv_hom_id; inv_hom_id := σ.hom_inv_id
  tensorator_compat a b := by
    let sa := (σ.componentIso a).hom; let sb := (σ.componentIso b).hom
    let ia := (σ.componentIso a).inv; let ib := (σ.componentIso b).inv
    change (λ_ (𝟙_ V)).inv ≫ gradedComp V (G.tensorator a b).hom
        ((λ_ (𝟙_ V)).inv ≫ gradedTensor V ia ib) =
      (λ_ (𝟙_ V)).inv ≫ gradedComp V (σ.componentIso (vTensor V a b)).inv (F.tensorator a b).hom
    apply gradedComp_homOf_eq
    have h1 : homOf V (σ.componentIso (vTensor V a b)).inv ≫
        homOf V (σ.componentIso (vTensor V a b)).hom = 𝟙 _ :=
      (homOf_gradedComp _ _).symm.trans ((congrArg (homOf V)
        (σ.inv_hom_id (vTensor V a b))).trans (homOf_eId V _))
    have h2 : homOf V ((λ_ (𝟙_ V)).inv ≫ gradedTensor V sa sb) ≫
        homOf V ((λ_ (𝟙_ V)).inv ≫ gradedTensor V ia ib) = 𝟙 _ := by
      rw [← homOf_gradedComp, gradedTensor_comp_gradedTensor, gradedComp_def, gradedComp_def,
        (σ.componentIso a).hom_inv_id, (σ.componentIso b).hom_inv_id, gradedTensor_eId_eId,
        homOf_eId]
    rw [← Category.id_comp (homOf V _), ← h1, Category.assoc, Category.assoc]
    slice_lhs 2 3 => rw [← σ.homOf_tensorator_compat a b]
    rw [Category.assoc (homOf V (F.tensorator a b).hom), h2, Category.comp_id]

theorem comp_unitNatTrans_naturality {F G H : EnrichedFunctor V C D}
    (σ : TauCeti.UnitGradedNatTrans F G) (τ : TauCeti.UnitGradedNatTrans G H) (a b : C) :
    (β_ (𝟙_ V) (a ⟶[V] b)).hom ≫ (F.map a b ⊗ₘ ((λ_ (𝟙_ V)).inv ≫ gradedComp V (σ.app b)
        (τ.app b))) ≫ eComp V (F.obj a) (F.obj b) (H.obj b) =
      (((λ_ (𝟙_ V)).inv ≫ gradedComp V (σ.app a) (τ.app a)) ⊗ₘ H.map a b) ≫
        eComp V (F.obj a) (H.obj a) (H.obj b) :=
  VMonoidalFunctor.gradedNatTrans_precomp_unit (gradedNatTransVComp V σ τ) (λ_ (𝟙_ V)).inv a b

/-- Transitive composition of $\mathcal{V}$-monoidal natural isomorphisms. -/
def trans {F G H : VMonoidalFunctor V C D} (σ : VMonoidalNatIso F G)
    (τ : VMonoidalNatIso G H) : VMonoidalNatIso F H where
  hom := { app := fun a ↦ (λ_ (𝟙_ V)).inv ≫ gradedComp V (σ.hom.app a) (τ.hom.app a)
           naturality := fun a b ↦ comp_unitNatTrans_naturality σ.hom τ.hom a b }
  inv := { app := fun a ↦ (λ_ (𝟙_ V)).inv ≫ gradedComp V (τ.inv.app a) (σ.inv.app a)
           naturality := fun a b ↦ comp_unitNatTrans_naturality τ.inv σ.inv a b }
  hom_inv_id a := gradedComp_iso_cancel (σ.componentIso a) (τ.componentIso a)
  inv_hom_id a := gradedComp_iso_cancel (τ.componentIso a).symm (σ.componentIso a).symm
  tensorator_compat a b := by
    let sa := (σ.componentIso a).hom; let sb := (σ.componentIso b).hom
    let ta := (τ.componentIso a).hom; let tb := (τ.componentIso b).hom
    change (λ_ (𝟙_ V)).inv ≫ gradedComp V (F.tensorator a b).hom ((λ_ (𝟙_ V)).inv ≫
        gradedTensor V ((λ_ (𝟙_ V)).inv ≫ gradedComp V sa ta)
          ((λ_ (𝟙_ V)).inv ≫ gradedComp V sb tb)) =
      (λ_ (𝟙_ V)).inv ≫ gradedComp V ((λ_ (𝟙_ V)).inv ≫ gradedComp V
        (σ.componentIso (vTensor V a b)).hom (τ.componentIso (vTensor V a b)).hom)
        (H.tensorator a b).hom
    apply gradedComp_homOf_eq
    rw [← gradedTensor_comp_gradedTensor, homOf_gradedComp, homOf_gradedComp, ← Category.assoc,
      σ.homOf_tensorator_compat a b, Category.assoc, τ.homOf_tensorator_compat a b,
      ← Category.assoc]

/-- Turn an equality `F = G` into a `VMonoidalNatIso F G`. -/
def ofEq {F G : VMonoidalFunctor V C D} (h : F = G) : VMonoidalNatIso F G := h ▸ refl F

/-- Left whiskering of a `VMonoidalNatIso` by a `VMonoidalFunctor`. -/
def whiskerLeft (F : VMonoidalFunctor V B C) {G H : VMonoidalFunctor V C D}
    (σ : VMonoidalNatIso G H) : VMonoidalNatIso (F.comp G) (F.comp H) where
  hom := { app := fun a ↦ σ.hom.app (F.obj a), naturality := fun a b ↦
    VMonoidalFunctor.unitHCompLeft_natural F.toEnrichedFunctor σ.hom a b }
  inv := { app := fun a ↦ σ.inv.app (F.obj a), naturality := fun a b ↦
    VMonoidalFunctor.unitHCompLeft_natural F.toEnrichedFunctor σ.inv a b }
  hom_inv_id a := σ.hom_inv_id (F.obj a); inv_hom_id a := σ.inv_hom_id (F.obj a)
  tensorator_compat a b := by
    change (λ_ (𝟙_ V)).inv ≫ gradedComp V ((F.comp G).tensorator a b).hom
        ((λ_ (𝟙_ V)).inv ≫ gradedTensor V (σ.componentIso (F.obj a)).hom
          (σ.componentIso (F.obj b)).hom) =
      (λ_ (𝟙_ V)).inv ≫ gradedComp V (σ.componentIso (F.obj (vTensor V a b))).hom
        ((F.comp H).tensorator a b).hom
    apply gradedComp_homOf_eq
    dsimp only [VMonoidalFunctor.comp_tensorator_hom, VMonoidalFunctor.comp_obj]
    rw [homOf_gradedComp, homOf_gradedComp, Category.assoc,
      σ.homOf_tensorator_compat (F.obj a) (F.obj b), ← Category.assoc, homOf_map, homOf_map]
    slice_lhs 1 2 => exact unitGradedNatTrans_naturality_homOf σ.hom (F.tensorator a b).hom
    rw [Category.assoc]; rfl

/-- Right whiskering of a `VMonoidalNatIso` by a `VMonoidalFunctor`. -/
def whiskerRight {F G : VMonoidalFunctor V B C} (σ : VMonoidalNatIso F G)
    (H : VMonoidalFunctor V C D) : VMonoidalNatIso (F.comp H) (G.comp H) where
  hom := { app := fun a ↦ σ.hom.app a ≫ H.map (F.obj a) (G.obj a), naturality := fun a b ↦
    VMonoidalFunctor.unitHCompRight_natural σ.hom H.toEnrichedFunctor a b }
  inv := { app := fun a ↦ σ.inv.app a ≫ H.map (G.obj a) (F.obj a), naturality := fun a b ↦
    VMonoidalFunctor.unitHCompRight_natural σ.inv H.toEnrichedFunctor a b }
  hom_inv_id a := map_gradedIso_hom_inv H.toEnrichedFunctor (σ.componentIso a)
  inv_hom_id a := map_gradedIso_hom_inv H.toEnrichedFunctor (σ.componentIso a).symm
  tensorator_compat a b := by
    let sa := (σ.componentIso a).hom; let sb := (σ.componentIso b).hom
    let sab := (σ.componentIso (vTensor V a b)).hom
    change (λ_ (𝟙_ V)).inv ≫ gradedComp V ((F.comp H).tensorator a b).hom
        ((λ_ (𝟙_ V)).inv ≫ gradedTensor V (sa ≫ H.map _ _) (sb ≫ H.map _ _)) =
      (λ_ (𝟙_ V)).inv ≫ gradedComp V (sab ≫ H.map _ _) ((G.comp H).tensorator a b).hom
    apply gradedComp_homOf_eq
    dsimp only [VMonoidalFunctor.comp_tensorator_hom, VMonoidalFunctor.comp_obj]
    have hs1 := congrArg H.toEnrichedFunctor.forget.map (σ.homOf_tensorator_compat a b)
    rw [H.toEnrichedFunctor.forget.map_comp, H.toEnrichedFunctor.forget.map_comp,
      ← homOf_map, ← homOf_map, ← homOf_map, ← homOf_map] at hs1
    have hH := H.naturality_homOf sa sb; rw [← homOf_map] at hH
    rw [homOf_gradedComp, homOf_gradedComp]
    exact (Category.assoc _ _ _).trans ((congrArg _ hH.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hs1).trans (Category.assoc _ _ _))))

/-- Forget enrichment to an ordinary natural isomorphism `F.forget ≅ G.forget`. -/
def toForgetNatIso {F G : VMonoidalFunctor V C D} (σ : VMonoidalNatIso F G) :
    F.toEnrichedFunctor.forget ≅ G.toEnrichedFunctor.forget :=
  NatIso.ofComponents (fun X ↦ (σ.componentIso (ForgetEnrichment.to V X)).toForgetIso)
    fun {X Y} f ↦ by
      have h := unitGradedNatTrans_naturality_homOf σ.hom (homTo V f)
      rwa [homOf_homTo] at h
end VMonoidalNatIso
end NatIso

/-- Equivalence of $\mathcal{V}$-monoidal categories (`enriched.tex:1545, 3650`). -/
structure VMonoidalEquivalence (V : Type v) [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] (C : Type u₁) [VMonoidalCategory V C]
    (D : Type u₂) [VMonoidalCategory V D] where
  /-- Forward $\mathcal{V}$-monoidal functor `C → D`. -/
  functor : VMonoidalFunctor V C D
  /-- Inverse $\mathcal{V}$-monoidal functor `D → C`. -/
  inverse : VMonoidalFunctor V D C
  /-- Unit $1_{\mathcal{V}}$-graded monoidal natural isomorphism `id_C ⟹ functor.comp inverse`. -/
  unitIso : VMonoidalNatIso (VMonoidalFunctor.id V C) (functor.comp inverse)
  /-- Counit `1_V`-graded monoidal natural isomorphism `inverse.comp functor ⟹ id_D`. -/
  counitIso : VMonoidalNatIso (inverse.comp functor) (VMonoidalFunctor.id V D)

namespace VMonoidalEquivalence
/-- Reflexive $\mathcal{V}$-monoidal equivalence. -/
def refl (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    (C : Type u₁) [VMonoidalCategory V C] : VMonoidalEquivalence V C C :=
  ⟨VMonoidalFunctor.id V C, VMonoidalFunctor.id V C,
    VMonoidalNatIso.ofEq (VMonoidalFunctor.id_comp _).symm,
    VMonoidalNatIso.ofEq (VMonoidalFunctor.id_comp _)⟩

section Ops
variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {B : Type u₁} {C : Type u₂} {D : Type u₃}
variable [VMonoidalCategory V B] [VMonoidalCategory V C] [VMonoidalCategory V D]

/-- Symmetric $\mathcal{V}$-monoidal equivalence. -/
def symm (e : VMonoidalEquivalence V C D) : VMonoidalEquivalence V D C :=
  ⟨e.inverse, e.functor, e.counitIso.symm, e.unitIso.symm⟩

/-- Transitive composition of $\mathcal{V}$-monoidal equivalences. -/
def trans (e₁ : VMonoidalEquivalence V B C) (e₂ : VMonoidalEquivalence V C D) :
    VMonoidalEquivalence V B D where
  functor := e₁.functor.comp e₂.functor; inverse := e₂.inverse.comp e₁.inverse
  unitIso := e₁.unitIso.trans ((VMonoidalNatIso.whiskerLeft e₁.functor
    ((VMonoidalNatIso.ofEq (VMonoidalFunctor.id_comp _).symm).trans
      (VMonoidalNatIso.whiskerRight e₂.unitIso e₁.inverse))).trans
    (VMonoidalNatIso.ofEq (by rw [VMonoidalFunctor.comp_assoc,
      ← VMonoidalFunctor.comp_assoc e₁.functor])))
  counitIso := ((VMonoidalNatIso.ofEq (by rw [VMonoidalFunctor.comp_assoc,
      ← VMonoidalFunctor.comp_assoc e₁.inverse])).trans
    (VMonoidalNatIso.whiskerLeft e₂.inverse
      ((VMonoidalNatIso.whiskerRight e₁.counitIso e₂.functor).trans
        (VMonoidalNatIso.ofEq (VMonoidalFunctor.id_comp _))))).trans e₂.counitIso

/-- Construct a `VMonoidalEquivalence` from strict mutual inverse `VMonoidalFunctor`s. -/
def ofStrictInverse (F : VMonoidalFunctor V C D) (G : VMonoidalFunctor V D C)
    (hFG : F.comp G = VMonoidalFunctor.id V C) (hGF : G.comp F = VMonoidalFunctor.id V D) :
    VMonoidalEquivalence V C D :=
  ⟨F, G, VMonoidalNatIso.ofEq hFG.symm, VMonoidalNatIso.ofEq hGF⟩

theorem strict_comp_eq_id {X : Type u₁} {Y : Type u₂}
    [VMonoidalCategory V X] [VMonoidalCategory V Y]
    (F : VMonoidalFunctor V X Y) (G : VMonoidalFunctor V Y X) (hF : F.IsStrict) (hG : G.IsStrict)
    (h_obj : ∀ x : X, G.obj (F.obj x) = x) (h_map : ∀ a b : X,
      F.map a b ≫ G.map (F.obj a) (F.obj b) ≫ eHomCast V (h_obj a) (h_obj b) = 𝟙 _) :
    F.comp G = VMonoidalFunctor.id V X := by
  rcases hF with ⟨_, hFt⟩; rcases hG with ⟨_, hGt⟩
  refine VMonoidalFunctor.ext h_obj (fun a b ↦ by simpa [Category.assoc] using h_map a b)
    fun a b ↦ ?_
  apply homOf_injective
  change homOf V (((λ_ (𝟙_ V)).inv ≫ gradedComp V ((F.tensorator a b).hom ≫ G.map _ _)
      (G.tensorator (F.obj a) (F.obj b)).hom) ≫ eHomCast V (h_obj (vTensor V a b))
        (congrArg₂ (vTensor V) (h_obj a) (h_obj b))) = homOf V (eId V _)
  rw [homOf_eHomCast, homOf_gradedComp, homOf_map, hFt a b, hGt (F.obj a) (F.obj b),
    homOf_eId, homOf_eId_eHomCast, homOf_eId_eHomCast]
  simp only [eqToHom_map, EnrichedFunctor.forget_obj, eqToHom_trans, eqToHom_refl]

/-- Construct a `VMonoidalEquivalence` from mutual strict `VMonoidalFunctor`s whose object
and hom-maps are mutual inverses (Section 7 of `enriched.tex`). -/
def ofStrictObjMapInverse (F : VMonoidalFunctor V C D) (G : VMonoidalFunctor V D C)
    (hF : F.IsStrict) (hG : G.IsStrict)
    (hGF_obj : ∀ c : C, G.obj (F.obj c) = c) (hFG_obj : ∀ d : D, F.obj (G.obj d) = d)
    (hGF_map : ∀ a b : C,
      F.map a b ≫ G.map (F.obj a) (F.obj b) ≫ eHomCast V (hGF_obj a) (hGF_obj b) = 𝟙 _)
    (hFG_map : ∀ a b : D,
      G.map a b ≫ F.map (G.obj a) (G.obj b) ≫ eHomCast V (hFG_obj a) (hFG_obj b) = 𝟙 _) :
    VMonoidalEquivalence V C D :=
  ofStrictInverse F G (strict_comp_eq_id F G hF hG hGF_obj hGF_map)
    (strict_comp_eq_id G F hG hF hFG_obj hFG_map)

/-- Construct a `VMonoidalEquivalence` from two `VMonoidalFunctor`s and componentwise
`UnitGradedIso` unit/counit natural isomorphisms compatible with tensorators. -/
def ofIsoInverse (F : VMonoidalFunctor V C D) (G : VMonoidalFunctor V D C)
    (unitApp : ∀ a : C, UnitGradedIso V a (G.obj (F.obj a))) (unitNat : ∀ a b : C,
      (β_ (𝟙_ V) (a ⟶[V] b)).hom ≫ (𝟙 (a ⟶[V] b) ⊗ₘ (unitApp b).hom) ≫
          eComp V a b (G.obj (F.obj b)) =
        ((unitApp a).hom ⊗ₘ (F.map a b ≫ G.map (F.obj a) (F.obj b))) ≫
          eComp V a (G.obj (F.obj a)) (G.obj (F.obj b)))
    (unitCompat : ∀ a b : C, (λ_ (𝟙_ V)).inv ≫ gradedComp V (eId V (vTensor V a b))
          ((λ_ (𝟙_ V)).inv ≫ gradedTensor V (unitApp a).hom (unitApp b).hom) =
        (λ_ (𝟙_ V)).inv ≫ gradedComp V (unitApp (vTensor V a b)).hom ((λ_ (𝟙_ V)).inv ≫
          gradedComp V ((F.tensorator a b).hom ≫ G.map _ _)
            (G.tensorator (F.obj a) (F.obj b)).hom))
    (counitApp : ∀ b : D, UnitGradedIso V (F.obj (G.obj b)) b) (counitNat : ∀ a b : D,
      (β_ (𝟙_ V) (a ⟶[V] b)).hom ≫
          ((G.map a b ≫ F.map (G.obj a) (G.obj b)) ⊗ₘ (counitApp b).hom) ≫
          eComp V (F.obj (G.obj a)) (F.obj (G.obj b)) b =
        ((counitApp a).hom ⊗ₘ 𝟙 (a ⟶[V] b)) ≫ eComp V (F.obj (G.obj a)) a b)
    (counitCompat : ∀ a b : D, (λ_ (𝟙_ V)).inv ≫ gradedComp V ((λ_ (𝟙_ V)).inv ≫
          gradedComp V ((G.tensorator a b).hom ≫ F.map _ _)
            (F.tensorator (G.obj a) (G.obj b)).hom)
          ((λ_ (𝟙_ V)).inv ≫ gradedTensor V (counitApp a).hom (counitApp b).hom) =
        (λ_ (𝟙_ V)).inv ≫ gradedComp V (counitApp (vTensor V a b)).hom (eId V (vTensor V a b))) :
    VMonoidalEquivalence V C D where
  functor := F; inverse := G
  unitIso := VMonoidalNatIso.ofComponents unitApp unitNat fun a b ↦ by simpa using unitCompat a b
  counitIso :=
    VMonoidalNatIso.ofComponents counitApp counitNat fun a b ↦ by simpa using counitCompat a b

/-- Underlying ordinary category equivalence `ForgetEnrichment V C ≌ ForgetEnrichment V D`. -/
def toForgetEquivalence (e : VMonoidalEquivalence V C D) :
    ForgetEnrichment V C ≌ ForgetEnrichment V D :=
  CategoryTheory.Equivalence.mk
    e.functor.toEnrichedFunctor.forget e.inverse.toEnrichedFunctor.forget
    ((EnrichedFunctor.forgetId V C).symm ≪≫
      (VMonoidalNatIso.toForgetNatIso e.unitIso : (EnrichedFunctor.id V C).forget ≅
        (e.functor.toEnrichedFunctor.comp V e.inverse.toEnrichedFunctor).forget) ≪≫
      EnrichedFunctor.forgetComp e.functor.toEnrichedFunctor e.inverse.toEnrichedFunctor)
    ((EnrichedFunctor.forgetComp e.inverse.toEnrichedFunctor e.functor.toEnrichedFunctor).symm ≪≫
      (VMonoidalNatIso.toForgetNatIso e.counitIso :
        (e.inverse.toEnrichedFunctor.comp V e.functor.toEnrichedFunctor).forget ≅
          (EnrichedFunctor.id V D).forget) ≪≫ EnrichedFunctor.forgetId V D)
end Ops
end VMonoidalEquivalence
end NatIsoAndEquiv
end Papers.arxiv_1701_00567
