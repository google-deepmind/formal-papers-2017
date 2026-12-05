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

public import Papers.arxiv_1701_00567.MainEquivalence
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Functoriality of the Center-Lift Construction under $\mathcal{V}$-Monoidal Equivalences

Shows that the center-lift construction $\mathcal{C} \mapsto (\mathcal{C}^{\mathcal{V}},
\mathcal{F}^Z)$ respects $\mathcal{V}$-monoidal equivalences (`VMonoidalEquivalence`), producing
a `PairEquivalence` (Definition 7.1, `enriched.tex:3408-3459`) so that Theorem 1.1
(`enriched.tex:116-127`) descends to equivalence classes under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1701_00567.traceComparisonNatTrans` and
  `Papers.arxiv_1701_00567.instIsMonoidalTraceComparisonNatTrans`: the monoidal natural
  transformation $\mathrm{Tr}_{\mathcal{V}}^{\mathcal{C}} \to G^{\mathcal{V}} \circ
  \mathrm{Tr}_{\mathcal{V}}^{\mathcal{D}}$ induced by a $\mathcal{V}$-monoidal functor $G$.
- `Papers.arxiv_1701_00567.isIso_vMonoidalEquiv_map` and
  `Papers.arxiv_1701_00567.traceComparisonIso`: every $\mathcal{V}$-monoidal equivalence induces
  isomorphisms on hom-objects and a monoidal natural isomorphism on trace functors.
- `Papers.arxiv_1701_00567.vMonoidalEquivToPairEquiv`: given rigid $\mathcal{V}$-monoidal
  categories $\mathcal{C}, \mathcal{D}$ with monoidal left adjoints to their trace functors and a
  $\mathcal{V}$-monoidal equivalence $e : \mathcal{C} \simeq_{\mathcal{V}} \mathcal{D}$, constructs
  the induced `PairEquivalence (oplaxCenterLift adjC) (oplaxCenterLift adjD)`.

## Source correspondence

- `enriched.tex`, Theorem 1.1 (`lines 116-127`) and
  Section 7 (`lines 3408-3459`, `arXiv:1701.00567v1`).
-/

public section

namespace Papers.arxiv_1701_00567

open CategoryTheory MonoidalCategory BraidedCategory

universe w v u₁ u₂

/-! ### 1. Enriched and Monoidal Helpers for `VMonoidalFunctor` -/

section Helpers

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} {D : Type u₂} [VMonoidalCategory V C] [VMonoidalCategory V D]

/-- Strong monoidal structure on `e.toForgetEquivalence.functor`. -/
scoped instance instMonoidalToForgetEquivFunctor (e : VMonoidalEquivalence V C D) :
    e.toForgetEquivalence.functor.Monoidal :=
  instMonoidalUnderlyingFunctor e.functor

/-- Strong monoidal structure on `e.toForgetEquivalence.inverse`. -/
scoped instance instMonoidalToForgetEquivInverse (e : VMonoidalEquivalence V C D) :
    e.toForgetEquivalence.inverse.Monoidal :=
  instMonoidalUnderlyingFunctor e.inverse

private lemma eHomCast_dom_postCompHom {x x' a b : C} (hx : x = x') (g : 𝟙_ V ⟶ (a ⟶[V] b)) :
    eHomCast V hx rfl ≫ postCompHom V x' g = postCompHom V x g ≫ eHomCast V hx rfl := by
  subst hx; simp

private lemma postCompHom_map_eq (F : EnrichedFunctor V C D) (u : C) {a b : C}
    (g : 𝟙_ V ⟶ (a ⟶[V] b)) :
    postCompHom V u g ≫ F.map u b = F.map u a ≫ postCompHom V (F.obj u) (g ≫ F.map a b) := by
  rw [postCompHom_def, postCompHom_def, Category.assoc, Category.assoc, F.map_comp u a b,
    rightUnitor_inv_naturality_assoc]
  congr 1
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]
  rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc]
  simp only [Category.id_comp, Category.comp_id]

private lemma eHomCast_dom_map (F : EnrichedFunctor V C D) {x x' y : C} (hx : x = x') :
    eHomCast V hx rfl ≫ F.map x' y = F.map x y ≫ eHomCast V (congrArg F.obj hx) rfl := by
  subst hx; simp

private lemma homTo_eqToHom_local {X Y : ForgetEnrichment V C} (h : X = Y) :
    ForgetEnrichment.homTo V (eqToHom h) =
      eId V (ForgetEnrichment.to V X) ≫
        eHomCast V rfl (congrArg (ForgetEnrichment.to V) h) := by
  subst h; simp

private lemma postCompHom_eId_eHomCast_local (u : C) {x y : C} (h : x = y) :
    postCompHom V u (eId V x ≫ eHomCast V rfl h) = eHomCast V rfl h := by
  subst h; simp

private lemma eId_eHomCast_eq {a b : C} (h : a = b) :
    eId V a ≫ eHomCast V h rfl = eId V b ≫ eHomCast V rfl h.symm := by
  subst h; simp

private lemma postCompHom_unitGradedIso_hom_inv (u : C) {a b : C} (i : UnitGradedIso V a b) :
    postCompHom V u i.hom ≫ postCompHom V u i.inv = 𝟙 (u ⟶[V] a) := by
  rw [postCompHom_comp, unitComp_def, i.hom_inv_id, postCompHom_eId]

private lemma postCompHom_unitGradedIso_inv_hom (u : C) {a b : C} (i : UnitGradedIso V a b) :
    postCompHom V u i.inv ≫ postCompHom V u i.hom = 𝟙 (u ⟶[V] b) := by
  rw [postCompHom_comp, unitComp_def, i.inv_hom_id, postCompHom_eId]

private lemma preCompHom_unitGradedIso_hom_inv {a b : C} (i : UnitGradedIso V a b) (u : C) :
    ePreComp V i.hom u ≫ ePreComp V i.inv u = 𝟙 (b ⟶[V] u) := by
  change preCompHom V u i.hom ≫ preCompHom V u i.inv = _
  rw [preCompHom_comp, unitComp_def, i.inv_hom_id, preCompHom_eId]

private lemma preCompHom_unitGradedIso_inv_hom {a b : C} (i : UnitGradedIso V a b) (u : C) :
    ePreComp V i.inv u ≫ ePreComp V i.hom u = 𝟙 (a ⟶[V] u) := by
  change preCompHom V u i.inv ≫ preCompHom V u i.hom = _
  rw [preCompHom_comp, unitComp_def, i.hom_inv_id, preCompHom_eId]

omit [MonoidalCategory V] [BraidedCategory V] in
private lemma isIso_of_comp_isIso {X Y Z W : V} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    [IsIso (f ≫ g)] [IsIso (g ≫ h)] : IsIso f := by
  have hg_left : (inv (f ≫ g) ≫ f) ≫ g = 𝟙 Z := by
    rw [Category.assoc, IsIso.inv_hom_id]
  have hg_right : g ≫ (h ≫ inv (g ≫ h)) = 𝟙 Y := by
    rw [← Category.assoc, IsIso.hom_inv_id]
  have hlr : inv (f ≫ g) ≫ f = h ≫ inv (g ≫ h) := by
    calc inv (f ≫ g) ≫ f = (inv (f ≫ g) ≫ f) ≫ 𝟙 Y := (Category.comp_id _).symm
      _ = (inv (f ≫ g) ≫ f) ≫ (g ≫ (h ≫ inv (g ≫ h))) := by rw [hg_right]
      _ = ((inv (f ≫ g) ≫ f) ≫ g) ≫ (h ≫ inv (g ≫ h)) := (Category.assoc _ _ _).symm
      _ = h ≫ inv (g ≫ h) := by rw [hg_left, Category.id_comp]
  have _ : IsIso g := ⟨h ≫ inv (g ≫ h), hg_right, hlr ▸ hg_left⟩
  have hf_eq : f = (f ≫ g) ≫ inv g := by rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [hf_eq]
  infer_instance

@[reassoc]
private lemma eTensorHom_comp_eHomCast_dom {a₁ a₂ b₁ b₂ c d : C}
    (ha : a₁ = a₂) (hb : b₁ = b₂) :
    (eHomCast V ha rfl ⊗ₘ eHomCast V hb rfl) ≫ eTensorHom V a₂ b₂ c d =
      eTensorHom V a₁ b₁ c d ≫ eHomCast V (congrArg₂ (vTensor V) ha hb) rfl := by
  subst ha; subst hb; simp

private lemma vMonoidalFunctor_tensorator_unit_right (F : VMonoidalFunctor V C D) (a : C) :
    (F.tensorator a (vUnit V C)).hom =
      eId V (F.obj (vTensor V a (vUnit V C))) ≫
        eHomCast V rfl ((congrArg F.obj (tensor_vUnit V a)).trans
          ((tensor_vUnit V (F.obj a)).symm.trans
            (congrArg (vTensor V (F.obj a)) F.obj_tensorUnit.symm))) := by
  apply homOf_injective
  let G := F.toEnrichedFunctor.forget
  have h1 : G.map (ρ_ (ForgetEnrichment.of V a)).hom =
      Functor.OplaxMonoidal.δ G (ForgetEnrichment.of V a) (𝟙_ (ForgetEnrichment V C)) ≫
        (G.obj (ForgetEnrichment.of V a) ◁ Functor.OplaxMonoidal.η G) ≫
        (ρ_ (G.obj (ForgetEnrichment.of V a))).hom :=
    Functor.Monoidal.map_rightUnitor (F := G) (ForgetEnrichment.of V a)
  have hδ : Functor.OplaxMonoidal.δ G (ForgetEnrichment.of V a) (𝟙_ (ForgetEnrichment V C)) =
      ForgetEnrichment.homOf V (F.tensorator a (vUnit V C)).hom :=
    underlyingFunctor_δ F (ForgetEnrichment.of V a) (𝟙_ (ForgetEnrichment V C))
  have hη : ForgetEnrichment.of V (F.obj a) ◁ Functor.OplaxMonoidal.η G =
      eqToHom (congrArg (ForgetEnrichment.of V (F.obj a) ⊗ ·)
        (congrArg (ForgetEnrichment.of V) F.obj_tensorUnit)) := by
    rw [underlyingFunctor_η F]
    have hw : ∀ {y y' : ForgetEnrichment V D} (hy : y = y'),
        ForgetEnrichment.of V (F.obj a) ◁ eqToHom hy =
          eqToHom (congrArg (ForgetEnrichment.of V (F.obj a) ⊗ ·) hy) := by
      intro y y' hy; subst hy; simp
    exact hw _
  have hGr : G.map (ρ_ (ForgetEnrichment.of V a)).hom =
      eqToHom (congrArg (ForgetEnrichment.of V) (congrArg F.obj (tensor_vUnit V a))) := by
    rw [IsStrictMonoidal.rightUnitor_hom_eq (ForgetEnrichment.of V a), eqToHom_map]
  have hrG : (ρ_ (G.obj (ForgetEnrichment.of V a))).hom =
      eqToHom (congrArg (ForgetEnrichment.of V) (tensor_vUnit V (F.obj a))) :=
    IsStrictMonoidal.rightUnitor_hom_eq (G.obj (ForgetEnrichment.of V a))
  rw [hδ, hGr, hrG] at h1
  dsimp only [G, EnrichedFunctor.forget_obj, ForgetEnrichment.to_of] at h1 hη
  rw [hη, eqToHom_trans] at h1
  have h2 := congrArg (· ≫ eqToHom (congrArg (ForgetEnrichment.of V)
      ((tensor_vUnit V (F.obj a)).symm.trans
        (congrArg (vTensor V (F.obj a)) F.obj_tensorUnit.symm)))) h1.symm
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h2
  rw [homOf_eId_eHomCast]
  exact h2

private lemma vMonoidalFunctor_tensorator_unit_left (F : VMonoidalFunctor V C D) (a : C) :
    (F.tensorator (vUnit V C) a).hom =
      eId V (F.obj (vTensor V (vUnit V C) a)) ≫
        eHomCast V rfl ((congrArg F.obj (vUnit_tensor V a)).trans
          ((vUnit_tensor V (F.obj a)).symm.trans
            (congrArg (vTensor V · (F.obj a)) F.obj_tensorUnit.symm))) := by
  apply homOf_injective
  let G := F.toEnrichedFunctor.forget
  have h1 : G.map (λ_ (ForgetEnrichment.of V a)).hom =
      Functor.OplaxMonoidal.δ G (𝟙_ (ForgetEnrichment V C)) (ForgetEnrichment.of V a) ≫
        (Functor.OplaxMonoidal.η G ▷ G.obj (ForgetEnrichment.of V a)) ≫
        (λ_ (G.obj (ForgetEnrichment.of V a))).hom :=
    Functor.Monoidal.map_leftUnitor (F := G) (ForgetEnrichment.of V a)
  have hδ : Functor.OplaxMonoidal.δ G (𝟙_ (ForgetEnrichment V C)) (ForgetEnrichment.of V a) =
      ForgetEnrichment.homOf V (F.tensorator (vUnit V C) a).hom :=
    underlyingFunctor_δ F (𝟙_ (ForgetEnrichment V C)) (ForgetEnrichment.of V a)
  have hη : Functor.OplaxMonoidal.η G ▷ ForgetEnrichment.of V (F.obj a) =
      eqToHom (congrArg (· ⊗ ForgetEnrichment.of V (F.obj a))
        (congrArg (ForgetEnrichment.of V) F.obj_tensorUnit)) := by
    rw [underlyingFunctor_η F]
    have hw : ∀ {x x' : ForgetEnrichment V D} (hx : x = x'),
        eqToHom hx ▷ ForgetEnrichment.of V (F.obj a) =
          eqToHom (congrArg (· ⊗ ForgetEnrichment.of V (F.obj a)) hx) := by
      intro x x' hx; subst hx; simp
    exact hw _
  have hGl : G.map (λ_ (ForgetEnrichment.of V a)).hom =
      eqToHom (congrArg (ForgetEnrichment.of V) (congrArg F.obj (vUnit_tensor V a))) := by
    rw [IsStrictMonoidal.leftUnitor_hom_eq (ForgetEnrichment.of V a), eqToHom_map]
  have hlG : (λ_ (G.obj (ForgetEnrichment.of V a))).hom =
      eqToHom (congrArg (ForgetEnrichment.of V) (vUnit_tensor V (F.obj a))) :=
    IsStrictMonoidal.leftUnitor_hom_eq (G.obj (ForgetEnrichment.of V a))
  rw [hδ, hGl, hlG] at h1
  dsimp only [G, EnrichedFunctor.forget_obj, ForgetEnrichment.to_of] at h1 hη
  rw [hη, eqToHom_trans] at h1
  have h2 := congrArg (· ≫ eqToHom (congrArg (ForgetEnrichment.of V)
      ((vUnit_tensor V (F.obj a)).symm.trans
        (congrArg (vTensor V · (F.obj a)) F.obj_tensorUnit.symm)))) h1.symm
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h2
  rw [homOf_eId_eHomCast]
  exact h2

private lemma tensorδ_whiskerLeft_unit_local (X₁ X₂ Y₁ Y₂ : V) (h₁ : 𝟙_ V ⟶ X₂) (h₂ : 𝟙_ V ⟶ Y₂) :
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

private lemma postCompHom_whiskerRight_eTensorHom_local (u₁ u₂ a b c : C) (g : 𝟙_ V ⟶ (a ⟶[V] b)) :
    (postCompHom V u₁ g ▷ (u₂ ⟶[V] c)) ≫ eTensorHom V u₁ u₂ b c =
      eTensorHom V u₁ u₂ a c ≫
        postCompHom V (vTensor V u₁ u₂) (unitTensor V g (eId V c)) := by
  have hid : (ρ_ (u₂ ⟶[V] c)).inv ≫ ((u₂ ⟶[V] c) ◁ eId V c) ≫ eComp V u₂ c c =
      𝟙 (u₂ ⟶[V] c) := e_comp_id V u₂ c
  rw [← tensorHom_id, ← hid, postCompHom_def, postCompHom_def, unitTensor_def]
  rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
    e_braided_interchange_symm V u₁ a b u₂ c c]
  slice_lhs 1 3 => rw [tensorδ_whiskerLeft_unit_local]
  rw [rightUnitor_inv_naturality_assoc, tensorHom_def (eTensorHom V u₁ u₂ a c)]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc]

private lemma whiskerLeft_postCompHom_eTensorHom_local (u₁ u₂ a b c : C) (g : 𝟙_ V ⟶ (b ⟶[V] c)) :
    ((u₁ ⟶[V] a) ◁ postCompHom V u₂ g) ≫ eTensorHom V u₁ u₂ a c =
      eTensorHom V u₁ u₂ a b ≫
        postCompHom V (vTensor V u₁ u₂) (unitTensor V (eId V a) g) := by
  have hid : (ρ_ (u₁ ⟶[V] a)).inv ≫ ((u₁ ⟶[V] a) ◁ eId V a) ≫ eComp V u₁ a a =
      𝟙 (u₁ ⟶[V] a) := e_comp_id V u₁ a
  rw [← id_tensorHom, ← hid, postCompHom_def, postCompHom_def, unitTensor_def]
  rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
    e_braided_interchange_symm V u₁ a a u₂ b c]
  slice_lhs 1 3 => rw [tensorδ_whiskerLeft_unit_local]
  rw [rightUnitor_inv_naturality_assoc, tensorHom_def (eTensorHom V u₁ u₂ a b)]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc]

end Helpers

/-! ### 2. Trace Comparison Monoidal Natural Isomorphism -/

section TraceComparison

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} {D : Type u₂} [VMonoidalCategory V C] [VMonoidalCategory V D]

/-- Component of the trace comparison natural transformation
$\mathrm{Tr}_{\mathcal{V}}^{\mathcal{C}}(X) \to \mathrm{Tr}_{\mathcal{V}}^{\mathcal{D}}(F(X))$
for a $\mathcal{V}$-monoidal functor `F : VMonoidalFunctor V C D`. -/
@[expose] def traceComparisonApp (F : VMonoidalFunctor V C D) (X : ForgetEnrichment V C) :
    (vUnit V C ⟶[V] ForgetEnrichment.to V X) ⟶
      (vUnit V D ⟶[V] F.obj (ForgetEnrichment.to V X)) :=
  F.map (vUnit V C) (ForgetEnrichment.to V X) ≫ eHomCast V F.obj_tensorUnit rfl

/-- Natural transformation $\mathrm{Tr}_{\mathcal{V}}^{\mathcal{C}} \to
F^{\mathcal{V}} \circ \mathrm{Tr}_{\mathcal{V}}^{\mathcal{D}}$ induced by a
$\mathcal{V}$-monoidal functor `F : VMonoidalFunctor V C D`. -/
@[expose] def traceComparisonNatTrans (F : VMonoidalFunctor V C D) :
    traceFunctor V C ⟶ F.toEnrichedFunctor.forget ⋙ traceFunctor V D where
  app X := traceComparisonApp F X
  naturality {X Y} f := by
    let a := ForgetEnrichment.to V X
    let b := ForgetEnrichment.to V Y
    change postCompHom V (vUnit V C) (ForgetEnrichment.homTo V f) ≫
        (F.map (vUnit V C) b ≫ eHomCast V F.obj_tensorUnit rfl) =
      (F.map (vUnit V C) a ≫ eHomCast V F.obj_tensorUnit rfl) ≫
        postCompHom V (vUnit V D) (ForgetEnrichment.homTo V f ≫ F.map a b)
    rw [← Category.assoc, postCompHom_map_eq F.toEnrichedFunctor (vUnit V C)
      (ForgetEnrichment.homTo V f), Category.assoc, ← eHomCast_dom_postCompHom, Category.assoc]

@[simp]
theorem traceComparisonNatTrans_app (F : VMonoidalFunctor V C D) (X : ForgetEnrichment V C) :
    (traceComparisonNatTrans F).app X =
      F.map (vUnit V C) (ForgetEnrichment.to V X) ≫ eHomCast V F.obj_tensorUnit rfl := rfl

/-- `traceComparisonNatTrans F` is a monoidal natural transformation between lax monoidal
functors. -/
scoped instance instIsMonoidalTraceComparisonNatTrans (F : VMonoidalFunctor V C D) :
    NatTrans.IsMonoidal (traceComparisonNatTrans F) where
  unit := by
    have hεR : Functor.LaxMonoidal.ε (F.toEnrichedFunctor.forget ⋙ traceFunctor V D) =
        eId V (vUnit V D) ≫ eHomCast V rfl F.obj_tensorUnit.symm := by
      rw [Functor.LaxMonoidal.comp_ε, traceFunctor_ε, underlyingFunctor_ε F, traceFunctor_map,
        homTo_eqToHom_local]
      dsimp only [forgetEnrichment_to_tensorUnit]
      exact congrArg (eId V (vUnit V D) ≫ ·) (postCompHom_eId_eHomCast_local (vUnit V D) _)
    rw [hεR]
    change eId V (vUnit V C) ≫ (F.map (vUnit V C) (vUnit V C) ≫
        eHomCast V F.obj_tensorUnit rfl) =
      eId V (vUnit V D) ≫ eHomCast V rfl F.obj_tensorUnit.symm
    rw [← Category.assoc, F.map_id (vUnit V C)]
    exact eId_eHomCast_eq F.obj_tensorUnit
  tensor X Y := by
    let a := ForgetEnrichment.to V X
    let b := ForgetEnrichment.to V Y
    change (eTensorHom V (vUnit V C) (vUnit V C) a b ≫
          eHomCast V (vUnit_tensor V (vUnit V C)) rfl) ≫
        (F.map (vUnit V C) (vTensor V a b) ≫ eHomCast V F.obj_tensorUnit rfl) =
      ((F.map (vUnit V C) a ≫ eHomCast V F.obj_tensorUnit rfl) ⊗ₘ
          (F.map (vUnit V C) b ≫ eHomCast V F.obj_tensorUnit rfl)) ≫
        (eTensorHom V (vUnit V D) (vUnit V D) (F.obj a) (F.obj b) ≫
          eHomCast V (vUnit_tensor V (vUnit V D)) rfl) ≫
        postCompHom V (vUnit V D) (F.tensorator a b).inv
    have hinv : postCompHom V (vUnit V D) (F.tensorator a b).inv ≫
        postCompHom V (vUnit V D) (F.tensorator a b).hom =
        𝟙 (vUnit V D ⟶[V] vTensor V (F.obj a) (F.obj b)) :=
      postCompHom_unitGradedIso_inv_hom (vUnit V D) (F.tensorator a b)
    have hhom : postCompHom V (vUnit V D) (F.tensorator a b).hom ≫
        postCompHom V (vUnit V D) (F.tensorator a b).inv =
        𝟙 (vUnit V D ⟶[V] F.obj (vTensor V a b)) :=
      postCompHom_unitGradedIso_hom_inv (vUnit V D) (F.tensorator a b)
    have _ : IsIso (postCompHom V (vUnit V D) (F.tensorator a b).hom) :=
      ⟨postCompHom V (vUnit V D) (F.tensorator a b).inv, hhom, hinv⟩
    rw [← cancel_mono (postCompHom V (vUnit V D) (F.tensorator a b).hom)]
    simp only [Category.assoc, hinv, Category.comp_id]
    slice_lhs 2 3 => rw [eHomCast_dom_map F.toEnrichedFunctor (vUnit_tensor V (vUnit V C))]
    slice_lhs 3 4 => rw [eHomCast_trans]
    slice_lhs 3 4 => rw [eHomCast_dom_postCompHom]
    have hnat : eTensorHom V (vUnit V C) (vUnit V C) a b ≫
          F.map (vTensor V (vUnit V C) (vUnit V C)) (vTensor V a b) ≫
          postCompHom V (F.obj (vTensor V (vUnit V C) (vUnit V C))) (F.tensorator a b).hom =
        (F.map (vUnit V C) a ⊗ₘ F.map (vUnit V C) b) ≫
          eTensorHom V (F.obj (vUnit V C)) (F.obj (vUnit V C)) (F.obj a) (F.obj b) ≫
          ePreComp V (F.tensorator (vUnit V C) (vUnit V C)).hom _ :=
      F.naturality (vUnit V C) (vUnit V C) a b
    have htu : (F.tensorator (vUnit V C) (vUnit V C)).hom =
        eId V (F.obj (vTensor V (vUnit V C) (vUnit V C))) ≫
          eHomCast V rfl (((congrArg F.obj (vUnit_tensor V (vUnit V C))).trans
            F.obj_tensorUnit).trans ((congrArg₂ (vTensor V) F.obj_tensorUnit F.obj_tensorUnit).trans
              (vUnit_tensor V (vUnit V D))).symm) := by
      have h0 := congrArg (· ≫ eHomCast V
        ((congrArg F.obj (vUnit_tensor V (vUnit V C))).trans F.obj_tensorUnit).symm
        ((congrArg₂ (vTensor V) F.obj_tensorUnit F.obj_tensorUnit).trans
          (vUnit_tensor V (vUnit V D))).symm) F.tensorator_unit
      rw [Category.assoc, eHomCast_trans, eHomCast_rfl, Category.comp_id] at h0
      rw [h0]
      have hcast : ∀ {x y z : D} (hx : x = z) (hy : y = z),
          eId V z ≫ eHomCast V hx.symm hy.symm = eId V x ≫ eHomCast V rfl (hx.trans hy.symm) := by
        intro x y z hx hy; subst hx; subst hy; simp
      exact hcast ((congrArg F.obj (vUnit_tensor V (vUnit V C))).trans F.obj_tensorUnit)
        ((congrArg₂ (vTensor V) F.obj_tensorUnit F.obj_tensorUnit).trans
          (vUnit_tensor V (vUnit V D)))
    have hpre : ePreComp V (F.tensorator (vUnit V C) (vUnit V C)).hom
          (vTensor V (F.obj a) (F.obj b)) =
        eHomCast V (((congrArg₂ (vTensor V) F.obj_tensorUnit F.obj_tensorUnit).trans
          (vUnit_tensor V (vUnit V D))).trans
          ((congrArg F.obj (vUnit_tensor V (vUnit V C))).trans F.obj_tensorUnit).symm) rfl := by
      rw [htu, ePreComp_eId_eHomCast]
    slice_lhs 1 3 => rw [hnat]
    rw [Category.assoc, Category.assoc, hpre, eHomCast_trans]
    rw [← tensorHom_comp_tensorHom_assoc, eTensorHom_comp_eHomCast_dom_assoc, eHomCast_trans]

/-- Every $\mathcal{V}$-monoidal equivalence induces isomorphisms on all hom-objects. -/
theorem isIso_vMonoidalEquiv_map (e : VMonoidalEquivalence V C D) (a b : C) :
    IsIso (e.functor.map a b) := by
  let ua : UnitGradedIso V a (e.inverse.obj (e.functor.obj a)) := e.unitIso.componentIso a
  let ub : UnitGradedIso V b (e.inverse.obj (e.functor.obj b)) := e.unitIso.componentIso b
  have hunit : e.functor.map a b ≫ e.inverse.map (e.functor.obj a) (e.functor.obj b) =
      ePostComp V a b ub.hom ≫ ePreComp V ua.inv (e.inverse.obj (e.functor.obj b)) := by
    have h0 := (unitGradedNat_iff_ePostComp_ePreComp (F := EnrichedFunctor.id V C)
      (G := e.functor.toEnrichedFunctor.comp V e.inverse.toEnrichedFunctor)
      ua.hom ub.hom).mp (e.unitIso.hom.naturality a b)
    change 𝟙 (a ⟶[V] b) ≫ ePostComp V a b ub.hom =
      (e.functor.map a b ≫ e.inverse.map (e.functor.obj a) (e.functor.obj b)) ≫
        ePreComp V ua.hom (e.inverse.obj (e.functor.obj b)) at h0
    rw [Category.id_comp] at h0
    have h1 := congrArg (· ≫ ePreComp V ua.inv (e.inverse.obj (e.functor.obj b))) h0.symm
    rw [Category.assoc, preCompHom_unitGradedIso_hom_inv ua, Category.comp_id] at h1
    exact h1
  have h1_iso : IsIso (e.functor.map a b ≫ e.inverse.map (e.functor.obj a) (e.functor.obj b)) := by
    rw [hunit]
    have _ : IsIso (ePostComp V a b ub.hom) :=
      ⟨ePostComp V a (e.inverse.obj (e.functor.obj b)) ub.inv,
        postCompHom_unitGradedIso_hom_inv a ub, postCompHom_unitGradedIso_inv_hom a ub⟩
    have _ : IsIso (ePreComp V ua.inv (e.inverse.obj (e.functor.obj b))) :=
      ⟨ePreComp V ua.hom (e.inverse.obj (e.functor.obj b)),
        preCompHom_unitGradedIso_inv_hom ua _, preCompHom_unitGradedIso_hom_inv ua _⟩
    infer_instance
  let ca : UnitGradedIso V (e.functor.obj (e.inverse.obj (e.functor.obj a))) (e.functor.obj a) :=
    e.counitIso.componentIso (e.functor.obj a)
  let cb : UnitGradedIso V (e.functor.obj (e.inverse.obj (e.functor.obj b))) (e.functor.obj b) :=
    e.counitIso.componentIso (e.functor.obj b)
  have hcounit : e.inverse.map (e.functor.obj a) (e.functor.obj b) ≫
        e.functor.map (e.inverse.obj (e.functor.obj a)) (e.inverse.obj (e.functor.obj b)) =
      ePreComp V ca.hom (e.functor.obj b) ≫
        ePostComp V (e.functor.obj (e.inverse.obj (e.functor.obj a))) (e.functor.obj b) cb.inv := by
    have h0 := (unitGradedNat_iff_ePostComp_ePreComp
      (F := e.inverse.toEnrichedFunctor.comp V e.functor.toEnrichedFunctor)
      (G := EnrichedFunctor.id V D) ca.hom cb.hom).mp
        (e.counitIso.hom.naturality (e.functor.obj a) (e.functor.obj b))
    change (e.inverse.map (e.functor.obj a) (e.functor.obj b) ≫
        e.functor.map (e.inverse.obj (e.functor.obj a)) (e.inverse.obj (e.functor.obj b))) ≫
          ePostComp V (e.functor.obj (e.inverse.obj (e.functor.obj a)))
            (e.functor.obj (e.inverse.obj (e.functor.obj b))) cb.hom =
      𝟙 (e.functor.obj a ⟶[V] e.functor.obj b) ≫ ePreComp V ca.hom (e.functor.obj b) at h0
    rw [Category.id_comp] at h0
    have h1 := congrArg (· ≫ ePostComp V (e.functor.obj (e.inverse.obj (e.functor.obj a)))
      (e.functor.obj b) cb.inv) h0
    have hcancel : ePostComp V (e.functor.obj (e.inverse.obj (e.functor.obj a)))
        (e.functor.obj (e.inverse.obj (e.functor.obj b))) cb.hom ≫
          ePostComp V (e.functor.obj (e.inverse.obj (e.functor.obj a)))
            (e.functor.obj b) cb.inv =
        𝟙 (e.functor.obj (e.inverse.obj (e.functor.obj a)) ⟶[V]
          e.functor.obj (e.inverse.obj (e.functor.obj b))) :=
      postCompHom_unitGradedIso_hom_inv _ cb
    rw [Category.assoc, hcancel, Category.comp_id] at h1
    exact h1
  have h2_iso : IsIso (e.inverse.map (e.functor.obj a) (e.functor.obj b) ≫
      e.functor.map (e.inverse.obj (e.functor.obj a)) (e.inverse.obj (e.functor.obj b))) := by
    rw [hcounit]
    have _ : IsIso (ePreComp V ca.hom (e.functor.obj b)) :=
      ⟨ePreComp V ca.inv (e.functor.obj b),
        preCompHom_unitGradedIso_hom_inv ca _, preCompHom_unitGradedIso_inv_hom ca _⟩
    have _ : IsIso (ePostComp V (e.functor.obj (e.inverse.obj (e.functor.obj a)))
        (e.functor.obj b) cb.inv) :=
      ⟨ePostComp V _ _ cb.hom,
        postCompHom_unitGradedIso_inv_hom _ cb, postCompHom_unitGradedIso_hom_inv _ cb⟩
    infer_instance
  exact isIso_of_comp_isIso (e.functor.map a b) (e.inverse.map (e.functor.obj a) (e.functor.obj b))
    (e.functor.map (e.inverse.obj (e.functor.obj a)) (e.inverse.obj (e.functor.obj b)))

/-- Monoidal natural isomorphism
$\tau : \mathrm{Tr}_{\mathcal{V}}^{\mathcal{C}} \cong e^{\mathcal{V}} \circ
\mathrm{Tr}_{\mathcal{V}}^{\mathcal{D}}$ induced by a $\mathcal{V}$-monoidal equivalence
`e : VMonoidalEquivalence V C D`. -/
@[expose] noncomputable def traceComparisonIso (e : VMonoidalEquivalence V C D) :
    traceFunctor V C ≅ e.toForgetEquivalence.functor ⋙ traceFunctor V D :=
  NatIso.ofComponents
    (fun X ↦
      have h1 : IsIso (e.functor.map (vUnit V C) (ForgetEnrichment.to V X)) :=
        isIso_vMonoidalEquiv_map e (vUnit V C) (ForgetEnrichment.to V X)
      have h2 : IsIso (eHomCast V e.functor.obj_tensorUnit (rfl : e.functor.obj
          (ForgetEnrichment.to V X) = _)) :=
        ⟨eHomCast V e.functor.obj_tensorUnit.symm rfl,
          by rw [eHomCast_trans, eHomCast_rfl], by rw [eHomCast_trans, eHomCast_rfl]⟩
      have hcomp : IsIso ((traceComparisonNatTrans e.functor).app X) := by
        rw [traceComparisonNatTrans_app]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2
      @asIso _ _ _ _ ((traceComparisonNatTrans e.functor).app X) hcomp)
    (fun f ↦ (traceComparisonNatTrans e.functor).naturality f)

@[simp]
theorem traceComparisonIso_hom_app (e : VMonoidalEquivalence V C D) (X : ForgetEnrichment V C) :
    (traceComparisonIso e).hom.app X =
      e.functor.map (vUnit V C) (ForgetEnrichment.to V X) ≫
        eHomCast V e.functor.obj_tensorUnit rfl := rfl

scoped instance instIsMonoidalTraceComparisonIsoHom (e : VMonoidalEquivalence V C D) :
    NatTrans.IsMonoidal (traceComparisonIso e).hom where
  unit := by
    have h := (instIsMonoidalTraceComparisonNatTrans e.functor).unit
    rw [Functor.LaxMonoidal.comp_ε] at h ⊢
    change Functor.LaxMonoidal.ε (traceFunctor V C) ≫
        (traceComparisonNatTrans e.functor).app (𝟙_ (ForgetEnrichment V C)) =
      Functor.LaxMonoidal.ε (traceFunctor V D) ≫
        (traceFunctor V D).map (Functor.LaxMonoidal.ε e.functor.toEnrichedFunctor.forget)
    exact h
  tensor X Y := by
    have h := (instIsMonoidalTraceComparisonNatTrans e.functor).tensor X Y
    rw [Functor.LaxMonoidal.comp_μ] at h ⊢
    change Functor.LaxMonoidal.μ (traceFunctor V C) X Y ≫
        (traceComparisonNatTrans e.functor).app (X ⊗ Y) =
      ((traceComparisonNatTrans e.functor).app X ⊗ₘ
          (traceComparisonNatTrans e.functor).app Y) ≫
        Functor.LaxMonoidal.μ (traceFunctor V D)
            (e.functor.toEnrichedFunctor.forget.obj X)
            (e.functor.toEnrichedFunctor.forget.obj Y) ≫
          (traceFunctor V D).map (Functor.LaxMonoidal.μ e.functor.toEnrichedFunctor.forget X Y)
    exact h

private lemma vMonoidalFunctor_eTensorHom_right_unit (F : VMonoidalFunctor V C D) (c b : C)
    {v : V} (f : v ⟶ (vUnit V C ⟶[V] b)) :
    (eId V (F.obj c) ⊗ₘ (f ≫ traceComparisonApp F (ForgetEnrichment.of V b))) ≫
        eTensorHom V (F.obj c) (vUnit V D) (F.obj c) (F.obj b) ≫
        eHomCast V (tensor_vUnit V (F.obj c)) rfl ≫
        postCompHom V (F.obj c) (F.tensorator c b).inv =
      (eId V c ⊗ₘ f) ≫ eTensorHom V c (vUnit V C) c b ≫
        eHomCast V (tensor_vUnit V c) rfl ≫ F.map c (vTensor V c b) := by
  have hinv := postCompHom_unitGradedIso_inv_hom (F.obj c) (F.tensorator c b)
  have hhom := postCompHom_unitGradedIso_hom_inv (F.obj c) (F.tensorator c b)
  have _ : IsIso (postCompHom V (F.obj c) (F.tensorator c b).hom) :=
    ⟨postCompHom V (F.obj c) (F.tensorator c b).inv, hhom, hinv⟩
  rw [← cancel_mono (postCompHom V (F.obj c) (F.tensorator c b).hom)]
  simp only [Category.assoc]
  rw [hinv, Category.comp_id]
  have hnat : eTensorHom V c (vUnit V C) c b ≫
        F.map (vTensor V c (vUnit V C)) (vTensor V c b) ≫
        postCompHom V (F.obj (vTensor V c (vUnit V C))) (F.tensorator c b).hom =
      (F.map c c ⊗ₘ F.map (vUnit V C) b) ≫
        eTensorHom V (F.obj c) (F.obj (vUnit V C)) (F.obj c) (F.obj b) ≫
        ePreComp V (F.tensorator c (vUnit V C)).hom (vTensor V (F.obj c) (F.obj b)) :=
    F.naturality c (vUnit V C) c b
  have hpre : ePreComp V (F.tensorator c (vUnit V C)).hom (vTensor V (F.obj c) (F.obj b)) =
      eHomCast V ((congrArg (vTensor V (F.obj c)) F.obj_tensorUnit).trans
        ((tensor_vUnit V (F.obj c)).trans (congrArg F.obj (tensor_vUnit V c)).symm)) rfl := by
    rw [vMonoidalFunctor_tensorator_unit_right F c, ePreComp_eId_eHomCast]
  symm
  slice_lhs 3 4 => rw [eHomCast_dom_map F.toEnrichedFunctor (tensor_vUnit V c)]
  slice_lhs 4 5 => rw [eHomCast_dom_postCompHom]
  slice_lhs 2 4 => rw [hnat]
  rw [Category.assoc, Category.assoc, hpre, eHomCast_trans]
  rw [tensorHom_comp_tensorHom_assoc, F.map_id c]
  dsimp only [traceComparisonApp, ForgetEnrichment.to_of]
  have hsplit : (eId V (F.obj c) ⊗ₘ (f ≫ F.map (vUnit V C) b ≫ eHomCast V F.obj_tensorUnit rfl)) =
      (eId V (F.obj c) ⊗ₘ (f ≫ F.map (vUnit V C) b)) ≫
        (eHomCast V (rfl : F.obj c = F.obj c) rfl ⊗ₘ eHomCast V F.obj_tensorUnit rfl) := by
    rw [tensorHom_comp_tensorHom, eHomCast_rfl, Category.comp_id, Category.assoc]
  rw [hsplit, Category.assoc, eTensorHom_comp_eHomCast_dom_assoc, eHomCast_trans]

private lemma vMonoidalFunctor_eTensorHom_left_unit (F : VMonoidalFunctor V C D) (c b : C)
    {v : V} (f : v ⟶ (vUnit V C ⟶[V] b)) :
    (f ⊗ₘ eId V c) ≫ eTensorHom V (vUnit V C) c b c ≫
        eHomCast V (vUnit_tensor V c) rfl ≫ F.map c (vTensor V b c) ≫
        postCompHom V (F.obj c) (F.tensorator b c).hom =
      ((f ≫ traceComparisonApp F (ForgetEnrichment.of V b)) ⊗ₘ eId V (F.obj c)) ≫
        eTensorHom V (vUnit V D) (F.obj c) (F.obj b) (F.obj c) ≫
        eHomCast V (vUnit_tensor V (F.obj c)) rfl := by
  have hnat : eTensorHom V (vUnit V C) c b c ≫
        F.map (vTensor V (vUnit V C) c) (vTensor V b c) ≫
        postCompHom V (F.obj (vTensor V (vUnit V C) c)) (F.tensorator b c).hom =
      (F.map (vUnit V C) b ⊗ₘ F.map c c) ≫
        eTensorHom V (F.obj (vUnit V C)) (F.obj c) (F.obj b) (F.obj c) ≫
        ePreComp V (F.tensorator (vUnit V C) c).hom (vTensor V (F.obj b) (F.obj c)) :=
    F.naturality (vUnit V C) c b c
  have hpre : ePreComp V (F.tensorator (vUnit V C) c).hom (vTensor V (F.obj b) (F.obj c)) =
      eHomCast V ((congrArg (vTensor V · (F.obj c)) F.obj_tensorUnit).trans
        ((vUnit_tensor V (F.obj c)).trans (congrArg F.obj (vUnit_tensor V c)).symm)) rfl := by
    rw [vMonoidalFunctor_tensorator_unit_left F c, ePreComp_eId_eHomCast]
  slice_lhs 3 4 => rw [eHomCast_dom_map F.toEnrichedFunctor (vUnit_tensor V c)]
  slice_lhs 4 5 => rw [eHomCast_dom_postCompHom]
  slice_lhs 2 4 => rw [hnat]
  rw [Category.assoc, Category.assoc, hpre, eHomCast_trans]
  rw [tensorHom_comp_tensorHom_assoc, F.map_id c]
  dsimp only [traceComparisonApp, ForgetEnrichment.to_of]
  have hsplit : ((f ≫ F.map (vUnit V C) b ≫ eHomCast V F.obj_tensorUnit rfl) ⊗ₘ eId V (F.obj c)) =
      ((f ≫ F.map (vUnit V C) b) ⊗ₘ eId V (F.obj c)) ≫
        (eHomCast V F.obj_tensorUnit rfl ⊗ₘ eHomCast V (rfl : F.obj c = F.obj c) rfl) := by
    rw [tensorHom_comp_tensorHom, eHomCast_rfl, Category.comp_id, Category.assoc]
  rw [hsplit, Category.assoc, eTensorHom_comp_eHomCast_dom_assoc, eHomCast_trans]

end TraceComparison

/-! ### 3. Action Coherence and Pair Equivalence -/

section Functoriality

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} {D : Type u₂}
variable [VMonoidalCategory V C] [RigidVMonoidal V C]
variable [VMonoidalCategory V D] [RigidVMonoidal V D]
variable {FC : V ⥤ ForgetEnrichment V C} {FD : V ⥤ ForgetEnrichment V D}

private lemma isMonoidal_ofNatIsoRight {C₁ : Type*} [Category* C₁] [MonoidalCategory C₁]
    {C₂ : Type*} [Category* C₂] [MonoidalCategory C₂]
    {L : C₁ ⥤ C₂} {R₁ R₂ : C₂ ⥤ C₁} (adj : L ⊣ R₁) (ρ : R₁ ≅ R₂)
    [L.OplaxMonoidal] [R₁.LaxMonoidal] [R₂.LaxMonoidal]
    [adj.IsMonoidal] [NatTrans.IsMonoidal ρ.hom] :
    (adj.ofNatIsoRight ρ).IsMonoidal where
  leftAdjoint_ε := by
    have hε : Functor.LaxMonoidal.ε R₁ ≫ ρ.hom.app (𝟙_ C₂) = Functor.LaxMonoidal.ε R₂ :=
      NatTrans.IsMonoidal.unit
    have hunit : (adj.ofNatIsoRight ρ).unit.app (𝟙_ C₁) =
        adj.unit.app (𝟙_ C₁) ≫ ρ.hom.app (L.obj (𝟙_ C₁)) := by
      simp [Adjunction.ofNatIsoRight]
    rw [hunit, ← hε, Adjunction.IsMonoidal.leftAdjoint_ε (adj := adj), Category.assoc,
      ρ.hom.naturality (Functor.OplaxMonoidal.η L), Category.assoc]
  leftAdjoint_μ X Y := by
    have hμ : Functor.LaxMonoidal.μ R₂ X Y =
        (ρ.inv.app X ⊗ₘ ρ.inv.app Y) ≫ Functor.LaxMonoidal.μ R₁ X Y ≫ ρ.hom.app (X ⊗ Y) := by
      have ht : Functor.LaxMonoidal.μ R₁ X Y ≫ ρ.hom.app (X ⊗ Y) =
          (ρ.hom.app X ⊗ₘ ρ.hom.app Y) ≫ Functor.LaxMonoidal.μ R₂ X Y :=
        NatTrans.IsMonoidal.tensor X Y
      have h1 := congrArg ((ρ.inv.app X ⊗ₘ ρ.inv.app Y) ≫ ·) ht
      rw [tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_app, Iso.inv_hom_id_app,
        id_tensorHom_id, Category.id_comp] at h1
      exact h1.symm
    have hunit : (adj.ofNatIsoRight ρ).unit.app (R₂.obj X ⊗ R₂.obj Y) =
        adj.unit.app (R₂.obj X ⊗ R₂.obj Y) ≫ ρ.hom.app (L.obj (R₂.obj X ⊗ R₂.obj Y)) := by
      simp [Adjunction.ofNatIsoRight]
    have hcounit : ∀ Z, (adj.ofNatIsoRight ρ).counit.app Z =
        L.map (ρ.inv.app Z) ≫ adj.counit.app Z := fun Z ↦ by
      simp [Adjunction.ofNatIsoRight]
    rw [hunit, hcounit X, hcounit Y, hμ, Adjunction.IsMonoidal.leftAdjoint_μ (adj := adj)]
    simp only [Category.assoc, Functor.id_obj]
    rw [← adj.unit_naturality_assoc, ← R₁.map_comp_assoc,
      ← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom, ρ.hom.naturality]

private lemma leftAdjointUniq_pair_η {C₁ : Type*} [Category* C₁] [MonoidalCategory C₁]
    {C₂ : Type*} [Category* C₂] [MonoidalCategory C₂]
    {L₁ L₂ : C₁ ⥤ C₂} {R : C₂ ⥤ C₁} (adj₁ : L₁ ⊣ R) (adj₂ : L₂ ⊣ R)
    [L₁.OplaxMonoidal] [L₂.OplaxMonoidal] [R.LaxMonoidal]
    [adj₁.IsMonoidal] [adj₂.IsMonoidal] :
    Functor.OplaxMonoidal.η L₁ =
      (Adjunction.leftAdjointUniq adj₁ adj₂).hom.app (𝟙_ C₁) ≫ Functor.OplaxMonoidal.η L₂ := by
  apply (adj₁.homEquiv (𝟙_ C₁) (𝟙_ C₂)).injective
  rw [adj₁.homEquiv_unit, adj₁.homEquiv_unit, R.map_comp, ← Category.assoc,
    Adjunction.unit_leftAdjointUniq_hom_app, adj₁.unit_app_unit_comp_map_η,
    adj₂.unit_app_unit_comp_map_η]

private lemma leftAdjointUniq_pair_δ {C₁ : Type*} [Category* C₁] [MonoidalCategory C₁]
    {C₂ : Type*} [Category* C₂] [MonoidalCategory C₂]
    {L₁ L₂ : C₁ ⥤ C₂} {R : C₂ ⥤ C₁} (adj₁ : L₁ ⊣ R) (adj₂ : L₂ ⊣ R)
    [L₁.OplaxMonoidal] [L₂.OplaxMonoidal] [R.LaxMonoidal]
    [adj₁.IsMonoidal] [adj₂.IsMonoidal] (u v : C₁) :
    Functor.OplaxMonoidal.δ L₁ u v ≫
        ((Adjunction.leftAdjointUniq adj₁ adj₂).hom.app u ⊗ₘ
          (Adjunction.leftAdjointUniq adj₁ adj₂).hom.app v) =
      (Adjunction.leftAdjointUniq adj₁ adj₂).hom.app (u ⊗ v) ≫ Functor.OplaxMonoidal.δ L₂ u v := by
  apply (adj₁.homEquiv (u ⊗ v) (L₂.obj u ⊗ L₂.obj v)).injective
  rw [adj₁.homEquiv_unit, adj₁.homEquiv_unit, R.map_comp, R.map_comp, ← Category.assoc,
    ← Category.assoc, Adjunction.unit_leftAdjointUniq_hom_app, Category.assoc,
    adj₁.unit_app_tensor_comp_map_δ_assoc, adj₂.unit_app_tensor_comp_map_δ,
    ← Functor.LaxMonoidal.μ_natural, tensorHom_comp_tensorHom_assoc,
    Adjunction.unit_leftAdjointUniq_hom_app, Adjunction.unit_leftAdjointUniq_hom_app]

/-- Composite right-adjoint isomorphism `e.inverse ⋙ traceFunctor V C ≅ traceFunctor V D`. -/
private noncomputable def transportTraceIso (e : VMonoidalEquivalence V C D) :
    e.toForgetEquivalence.inverse ⋙ traceFunctor V C ≅ traceFunctor V D :=
  Functor.isoWhiskerLeft e.toForgetEquivalence.inverse (traceComparisonIso e) ≪≫
    (Functor.associator e.toForgetEquivalence.inverse e.toForgetEquivalence.functor
      (traceFunctor V D)).symm ≪≫
    Functor.isoWhiskerRight e.toForgetEquivalence.counitIso (traceFunctor V D) ≪≫
    Functor.leftUnitor (traceFunctor V D)

omit [RigidVMonoidal V C] [RigidVMonoidal V D] in
private lemma isMonoidal_transportTraceIso_hom (e : VMonoidalEquivalence V C D) :
    NatTrans.IsMonoidal (transportTraceIso e).hom := by
  dsimp only [transportTraceIso, Iso.trans_hom, Iso.symm_hom]
  have h1 : NatTrans.IsMonoidal
      (Functor.isoWhiskerLeft e.toForgetEquivalence.inverse (traceComparisonIso e)).hom := by
    rw [Functor.isoWhiskerLeft_hom]
    exact NatTrans.IsMonoidal.whiskerLeft (traceComparisonIso e).hom
  have h2 : NatTrans.IsMonoidal (Functor.associator e.toForgetEquivalence.inverse
      e.toForgetEquivalence.functor (traceFunctor V D)).inv := inferInstance
  have h3 : NatTrans.IsMonoidal
      (Functor.isoWhiskerRight e.toForgetEquivalence.counitIso (traceFunctor V D)).hom := by
    rw [Functor.isoWhiskerRight_hom]; infer_instance
  have h4 : NatTrans.IsMonoidal (Functor.leftUnitor (traceFunctor V D)).hom := inferInstance
  infer_instance

/-- Transported adjunction `FC ⋙ e.toForgetEquivalence.functor ⊣ traceFunctor V D`. -/
private noncomputable def transportedAdjunction (adjC : FC ⊣ traceFunctor V C)
    (e : VMonoidalEquivalence V C D) :
    FC ⋙ e.toForgetEquivalence.functor ⊣ traceFunctor V D :=
  (adjC.comp e.toForgetEquivalence.toAdjunction).ofNatIsoRight (transportTraceIso e)

omit [RigidVMonoidal V C] [RigidVMonoidal V D] in
private lemma transportedAdjunction_unit_app (adjC : FC ⊣ traceFunctor V C)
    (e : VMonoidalEquivalence V C D) (v : V) :
    (transportedAdjunction adjC e).unit.app v =
      adjC.unit.app v ≫ (traceComparisonIso e).hom.app (FC.obj v) := by
  have h1 : (transportedAdjunction adjC e).unit.app v =
      (adjC.unit.app v ≫
        (traceFunctor V C).map (e.toForgetEquivalence.unit.app (FC.obj v))) ≫
        (transportTraceIso e).hom.app (e.toForgetEquivalence.functor.obj (FC.obj v)) := by
    simp only [transportedAdjunction, Adjunction.ofNatIsoRight, Adjunction.comp,
      Adjunction.mk'_unit, Functor.comp_obj, Functor.id_obj, NatTrans.comp_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Functor.rightUnitor_inv_app, Equivalence.toAdjunction_unit,
      Category.id_comp, Category.comp_id, Category.assoc]
  have h2 : (transportTraceIso e).hom.app (e.toForgetEquivalence.functor.obj (FC.obj v)) =
      (traceComparisonIso e).hom.app
          (e.toForgetEquivalence.inverse.obj (e.toForgetEquivalence.functor.obj (FC.obj v))) ≫
        (traceFunctor V D).map
          (e.toForgetEquivalence.counit.app (e.toForgetEquivalence.functor.obj (FC.obj v))) := by
    simp [transportTraceIso]
  rw [h1, h2]
  simp only [Category.assoc]
  have hnat := (traceComparisonIso e).hom.naturality (e.toForgetEquivalence.unit.app (FC.obj v))
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
  rw [reassoc_of% hnat, ← (traceFunctor V D).map_comp,
    e.toForgetEquivalence.functor_unit_comp, (traceFunctor V D).map_id, Category.comp_id]

/-- Action coherence isomorphism
$\gamma : \mathcal{F}_{\mathcal{C}} \circ e^{\mathcal{V}} \cong \mathcal{F}_{\mathcal{D}}$
obtained from uniqueness of left adjoints to $\mathrm{Tr}_{\mathcal{V}}^{\mathcal{D}}$. -/
noncomputable def actionCoherenceIso
    (adjC : FC ⊣ traceFunctor V C) (adjD : FD ⊣ traceFunctor V D)
    (e : VMonoidalEquivalence V C D) :
    forgetF (oplaxCenterLift adjC) ⋙ e.toForgetEquivalence.functor ≅
      forgetF (oplaxCenterLift adjD) :=
  let γ0 := Adjunction.leftAdjointUniq (transportedAdjunction adjC e) adjD
  NatIso.ofComponents (fun v ↦ γ0.app v) (fun f ↦ γ0.hom.naturality f)

private lemma actionCoherenceIso_unit_hom
    (adjC : FC ⊣ traceFunctor V C) (adjD : FD ⊣ traceFunctor V D)
    (e : VMonoidalEquivalence V C D) (v : V) :
    adjC.unit.app v ≫ (traceComparisonIso e).hom.app (FC.obj v) ≫
        (traceFunctor V D).map ((actionCoherenceIso adjC adjD e).hom.app v) =
      adjD.unit.app v := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app (transportedAdjunction adjC e) adjD v
  rw [transportedAdjunction_unit_app, Category.assoc] at h
  exact h

private lemma actionCoherenceIso_unit_inv
    (adjC : FC ⊣ traceFunctor V C) (adjD : FD ⊣ traceFunctor V D)
    (e : VMonoidalEquivalence V C D) (v : V) :
    adjD.unit.app v ≫ (traceFunctor V D).map ((actionCoherenceIso adjC adjD e).inv.app v) =
      adjC.unit.app v ≫ (traceComparisonIso e).hom.app (FC.obj v) := by
  let f : e.toForgetEquivalence.functor.obj (FC.obj v) ⟶ FD.obj v :=
    (actionCoherenceIso adjC adjD e).hom.app v
  let g : FD.obj v ⟶ e.toForgetEquivalence.functor.obj (FC.obj v) :=
    (actionCoherenceIso adjC adjD e).inv.app v
  have hfg : f ≫ g = 𝟙 (e.toForgetEquivalence.functor.obj (FC.obj v)) :=
    Iso.hom_inv_id_app (actionCoherenceIso adjC adjD e) v
  have h0 : (adjC.unit.app v ≫ (traceComparisonIso e).hom.app (FC.obj v) ≫
        (traceFunctor V D).map f) ≫ (traceFunctor V D).map g =
      adjD.unit.app v ≫ (traceFunctor V D).map g :=
    congrArg (· ≫ (traceFunctor V D).map g) (actionCoherenceIso_unit_hom adjC adjD e v)
  have hcancel : (traceFunctor V D).map f ≫ (traceFunctor V D).map g =
      𝟙 ((traceFunctor V D).obj (e.toForgetEquivalence.functor.obj (FC.obj v))) := by
    rw [← (traceFunctor V D).map_comp, hfg, (traceFunctor V D).map_id]
  have h1 : (adjC.unit.app v ≫ (traceComparisonIso e).hom.app (FC.obj v) ≫
        (traceFunctor V D).map f) ≫ (traceFunctor V D).map g =
      adjC.unit.app v ≫ (traceComparisonIso e).hom.app (FC.obj v) := by
    rw [Category.assoc, Category.assoc, hcancel]
    dsimp only [Functor.comp_obj]
    rw [Category.comp_id]
  exact h0.symm.trans h1

private lemma actionCoherenceIso_compat_halfBraiding
    (adjC : FC ⊣ traceFunctor V C) (adjD : FD ⊣ traceFunctor V D)
    (e : VMonoidalEquivalence V C D) (X : ForgetEnrichment V C) (v : V) :
    e.toForgetEquivalence.functor.map
          (centerHalfBraiding (oplaxCenterLift adjC) X v).hom ≫
        Functor.OplaxMonoidal.δ e.toForgetEquivalence.functor
          ((forgetF (oplaxCenterLift adjC)).obj v) X ≫
        ((actionCoherenceIso adjC adjD e).hom.app v ▷
          e.toForgetEquivalence.functor.obj X) =
      Functor.OplaxMonoidal.δ e.toForgetEquivalence.functor X
          ((forgetF (oplaxCenterLift adjC)).obj v) ≫
        (e.toForgetEquivalence.functor.obj X ◁
          (actionCoherenceIso adjC adjD e).hom.app v) ≫
        (centerHalfBraiding (oplaxCenterLift adjD)
          (e.toForgetEquivalence.functor.obj X) v).hom := by
  let G := e.toForgetEquivalence.functor
  let γ := actionCoherenceIso adjC adjD e
  let c : C := ForgetEnrichment.to V X
  let d : D := e.functor.obj c
  let bC : C := ForgetEnrichment.to V (FC.obj v)
  let bD : D := ForgetEnrichment.to V (FD.obj v)
  let FCv := (forgetF (oplaxCenterLift adjC)).obj v
  let FDv := (forgetF (oplaxCenterLift adjD)).obj v
  let γhom' : G.obj FCv ⟶ FDv := γ.hom.app v
  let γinv' : FDv ⟶ G.obj FCv := γ.inv.app v
  have hγ_hi' : γhom' ≫ γinv' = 𝟙 (G.obj FCv) := Iso.hom_inv_id_app γ v
  let γhom : G.obj (FC.obj v) ⟶ FD.obj v := γ.hom.app v
  let γinv : FD.obj v ⟶ G.obj (FC.obj v) := γ.inv.app v
  have hhbC : (centerHalfBraiding (oplaxCenterLift adjC) X v).hom = halfBraidingHom adjC c v := by
    rw [centerHalfBraiding_hom]
    change ((halfBraiding adjC v).β X).inv = _
    rw [halfBraiding_β]
    exact halfBraidingIso_hom adjC c v
  have hhbD : (centerHalfBraiding (oplaxCenterLift adjD) (G.obj X) v).hom =
      halfBraidingHom adjD d v := by
    rw [centerHalfBraiding_hom]
    change ((halfBraiding adjD v).β (G.obj X)).inv = _
    rw [halfBraiding_β]
    exact halfBraidingIso_hom adjD d v
  have hgoal_eq : G.map (centerHalfBraiding (oplaxCenterLift adjC) X v).hom =
      G.map (halfBraidingHom adjC c v) := congrArg G.map hhbC
  suffices hgoal : (G.obj X ◁ γinv') ≫
        Functor.LaxMonoidal.μ G X FCv ≫
        G.map (centerHalfBraiding (oplaxCenterLift adjC) X v).hom ≫
        Functor.OplaxMonoidal.δ G FCv X ≫
        (γhom' ▷ G.obj X) =
      (centerHalfBraiding (oplaxCenterLift adjD) (G.obj X) v).hom by
    have h1 := congrArg (Functor.OplaxMonoidal.δ G X FCv ≫ (G.obj X ◁ γhom') ≫ ·) hgoal
    rw [← Category.assoc (G.obj X ◁ γhom'),
      ← MonoidalCategory.whiskerLeft_comp, hγ_hi', MonoidalCategory.whiskerLeft_id,
      Category.id_comp, ← Category.assoc, Functor.Monoidal.δ_μ, Category.id_comp] at h1
    exact h1
  have hm : (ForgetEnrichment.of V d ◁ γinv) ≫
        (Functor.LaxMonoidal.μ G (ForgetEnrichment.of V c) (FC.obj v) :
          ForgetEnrichment.of V d ⊗ G.obj (FC.obj v) ⟶
            G.obj (ForgetEnrichment.of V c ⊗ FC.obj v)) ≫
        G.map (halfBraidingHom adjC c v) ≫
        (Functor.OplaxMonoidal.δ G (FC.obj v) (ForgetEnrichment.of V c) :
          G.obj (FC.obj v ⊗ ForgetEnrichment.of V c) ⟶
            G.obj (FC.obj v) ⊗ ForgetEnrichment.of V d) ≫
        (γhom ▷ ForgetEnrichment.of V d) =
      halfBraidingHom adjD d v := by
    apply ((homAdjunction adjD d).homEquiv v (FD.obj v ⊗ ForgetEnrichment.of V d)).injective
    have hrhs : (homAdjunction adjD d).homEquiv v (FD.obj v ⊗ ForgetEnrichment.of V d)
        (halfBraidingHom adjD d v) = halfBraidingMate adjD d v :=
      homAdjunction_homEquiv_halfBraidingHom adjD d v
    rw [hrhs, halfBraidingMate_def]
    refine (homAdjunction_homEquiv adjD d _).trans ?_
    let uC : v ⟶ (vUnit V C ⟶[V] bC) := adjC.unit.app v
    let uD : v ⟶ (vUnit V D ⟶[V] bD) := adjD.unit.app v
    let γinv_to : 𝟙_ V ⟶ (bD ⟶[V] e.functor.obj bC) :=
      ForgetEnrichment.homTo V (X := FD.obj v) (Y := G.obj (FC.obj v)) γinv
    let γhom_to : 𝟙_ V ⟶ (e.functor.obj bC ⟶[V] bD) :=
      ForgetEnrichment.homTo V (X := G.obj (FC.obj v)) (Y := FD.obj v) γhom
    let g₁ : 𝟙_ V ⟶ (vTensor V d bD ⟶[V] vTensor V d (e.functor.obj bC)) :=
      ForgetEnrichment.homTo V (X := ForgetEnrichment.of V d ⊗ FD.obj v)
        (Y := ForgetEnrichment.of V d ⊗ G.obj (FC.obj v)) (ForgetEnrichment.of V d ◁ γinv)
    let g₂ : 𝟙_ V ⟶ (vTensor V d (e.functor.obj bC) ⟶[V] e.functor.obj (vTensor V c bC)) :=
      (e.functor.tensorator c bC).inv
    let g₃ : 𝟙_ V ⟶ (e.functor.obj (vTensor V c bC) ⟶[V] e.functor.obj (vTensor V bC c)) :=
      ForgetEnrichment.homTo V (X := ForgetEnrichment.of V c ⊗ FC.obj v)
        (Y := FC.obj v ⊗ ForgetEnrichment.of V c) (halfBraidingHom adjC c v) ≫
        e.functor.map (vTensor V c bC) (vTensor V bC c)
    let g₄ : 𝟙_ V ⟶ (e.functor.obj (vTensor V bC c) ⟶[V] vTensor V (e.functor.obj bC) d) :=
      (e.functor.tensorator bC c).hom
    let g₅ : 𝟙_ V ⟶ (vTensor V (e.functor.obj bC) d ⟶[V] vTensor V bD d) :=
      ForgetEnrichment.homTo V (X := G.obj (FC.obj v) ⊗ ForgetEnrichment.of V d)
        (Y := FD.obj v ⊗ ForgetEnrichment.of V d) (γhom ▷ ForgetEnrichment.of V d)
    let m₁ : ForgetEnrichment.of V d ⊗ FD.obj v ⟶ ForgetEnrichment.of V d ⊗ G.obj (FC.obj v) :=
      ForgetEnrichment.of V d ◁ γinv
    let m₂ : ForgetEnrichment.of V d ⊗ G.obj (FC.obj v) ⟶
        G.obj (ForgetEnrichment.of V c ⊗ FC.obj v) :=
      Functor.LaxMonoidal.μ G (ForgetEnrichment.of V c) (FC.obj v)
    let m₃ : G.obj (ForgetEnrichment.of V c ⊗ FC.obj v) ⟶
        G.obj (FC.obj v ⊗ ForgetEnrichment.of V c) :=
      G.map (halfBraidingHom adjC c v)
    let m₄ : G.obj (FC.obj v ⊗ ForgetEnrichment.of V c) ⟶
        G.obj (FC.obj v) ⊗ ForgetEnrichment.of V d :=
      Functor.OplaxMonoidal.δ G (FC.obj v) (ForgetEnrichment.of V c)
    let m₅ : G.obj (FC.obj v) ⊗ ForgetEnrichment.of V d ⟶
        FD.obj v ⊗ ForgetEnrichment.of V d :=
      γhom ▷ ForgetEnrichment.of V d
    have hpost : postCompHom V d (ForgetEnrichment.homTo V (m₁ ≫ m₂ ≫ m₃ ≫ m₄ ≫ m₅)) =
        postCompHom V d g₁ ≫ postCompHom V d g₂ ≫ postCompHom V d g₃ ≫
          postCompHom V d g₄ ≫ postCompHom V d g₅ := by
      have hc : ∀ {A B E : ForgetEnrichment V D} (p : A ⟶ B) (q : B ⟶ E),
          postCompHom V d (ForgetEnrichment.homTo V (p ≫ q)) =
            postCompHom V d (ForgetEnrichment.homTo V p) ≫
              postCompHom V d (ForgetEnrichment.homTo V q) := by
        intro A B E p q
        rw [ForgetEnrichment.homTo_comp, Category.assoc, ← unitComp_def, postCompHom_comp]
      rw [hc, hc, hc, hc]
      rfl
    change (λ_ v).inv ≫ (eId V d ⊗ₘ uD) ≫ eTensorHom V d (vUnit V D) d bD ≫
        eHomCast V (tensor_vUnit V d)
          (rfl : vTensor V d bD = ForgetEnrichment.to V (ForgetEnrichment.of V d ⊗ FD.obj v)) ≫
        postCompHom V d (ForgetEnrichment.homTo V (X := ForgetEnrichment.of V d ⊗ FD.obj v)
          (Y := FD.obj v ⊗ ForgetEnrichment.of V d) (m₁ ≫ m₂ ≫ m₃ ≫ m₄ ≫ m₅)) =
      (ρ_ v).inv ≫ (uD ⊗ₘ eId V d) ≫ eTensorHom V (vUnit V D) d bD d ≫
        eHomCast V (vUnit_tensor V d) rfl
    rw [hpost]
    -- Step 1: push `postCompHom V d g₁` past `eHomCast` and `eTensorHom` into `uD`.
    have hg₁ : g₁ = unitTensor V (eId V d) γinv_to := by
      change ForgetEnrichment.homTo V (ForgetEnrichment.of V d ◁ γinv) = _
      rw [homTo_whiskerLeft]
      rfl
    have hstep1 : (eId V d ⊗ₘ uD) ≫ eTensorHom V d (vUnit V D) d bD ≫
          eHomCast V (tensor_vUnit V d) rfl ≫ postCompHom V d g₁ =
        (eId V d ⊗ₘ (uC ≫ traceComparisonApp e.functor (FC.obj v))) ≫
          eTensorHom V d (vUnit V D) d (e.functor.obj bC) ≫
          eHomCast V (tensor_vUnit V d) rfl := by
      rw [hg₁, eHomCast_dom_postCompHom]
      slice_lhs 2 3 => rw [← whiskerLeft_postCompHom_eTensorHom_local]
      simp only [Category.assoc]
      rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
      have hu : uD ≫ postCompHom V (vUnit V D) γinv_to =
          uC ≫ traceComparisonApp e.functor (FC.obj v) :=
        actionCoherenceIso_unit_inv adjC adjD e v
      rw [hu]
    slice_lhs 2 5 => rw [hstep1]
    simp only [Category.assoc]
    -- Step 2: apply `vMonoidalFunctor_eTensorHom_right_unit` to absorb `postCompHom V d g₂`.
    have hstep2 : (eId V d ⊗ₘ (uC ≫ traceComparisonApp e.functor (FC.obj v))) ≫
          eTensorHom V d (vUnit V D) d (e.functor.obj bC) ≫
          eHomCast V (tensor_vUnit V d) rfl ≫ postCompHom V d g₂ =
        (eId V c ⊗ₘ uC) ≫ eTensorHom V c (vUnit V C) c bC ≫
          eHomCast V (tensor_vUnit V c) rfl ≫ e.functor.map c (vTensor V c bC) :=
      vMonoidalFunctor_eTensorHom_right_unit e.functor c bC uC
    slice_lhs 2 5 => rw [hstep2]
    simp only [Category.assoc]
    -- Step 3: pull `postCompHom V d g₃` left past `e.functor.map` and evaluate `halfBraidingHom`.
    have hstep3 : e.functor.map c (vTensor V c bC) ≫ postCompHom V d g₃ =
        postCompHom V c (ForgetEnrichment.homTo V (X := ForgetEnrichment.of V c ⊗ FC.obj v)
          (halfBraidingHom adjC c v)) ≫ e.functor.map c (vTensor V bC c) :=
      (postCompHom_map_eq e.functor.toEnrichedFunctor c _).symm
    slice_lhs 5 6 => rw [hstep3]
    simp only [Category.assoc]
    have hCmate : (λ_ v).inv ≫ (eId V c ⊗ₘ uC) ≫ eTensorHom V c (vUnit V C) c bC ≫
          eHomCast V (tensor_vUnit V c) rfl ≫
          postCompHom V c (ForgetEnrichment.homTo V (X := ForgetEnrichment.of V c ⊗ FC.obj v)
            (halfBraidingHom adjC c v)) =
        (ρ_ v).inv ≫ (uC ⊗ₘ eId V c) ≫ eTensorHom V (vUnit V C) c bC c ≫
          eHomCast V (vUnit_tensor V c) rfl := by
      have hm := (homAdjunction_homEquiv adjC c (halfBraidingHom adjC c v)).symm.trans
        (homAdjunction_homEquiv_halfBraidingHom adjC c v)
      rw [halfBraidingMate_def] at hm
      exact hm
    slice_lhs 1 5 => rw [hCmate]
    simp only [Category.assoc]
    -- Step 4: apply `vMonoidalFunctor_eTensorHom_left_unit` to absorb `postCompHom V d g₄`.
    have hstep4 : (uC ⊗ₘ eId V c) ≫ eTensorHom V (vUnit V C) c bC c ≫
          eHomCast V (vUnit_tensor V c) rfl ≫ e.functor.map c (vTensor V bC c) ≫
          postCompHom V d g₄ =
        ((uC ≫ traceComparisonApp e.functor (FC.obj v)) ⊗ₘ eId V d) ≫
          eTensorHom V (vUnit V D) d (e.functor.obj bC) d ≫
          eHomCast V (vUnit_tensor V d) rfl :=
      vMonoidalFunctor_eTensorHom_left_unit e.functor c bC uC
    slice_lhs 2 6 => rw [hstep4]
    simp only [Category.assoc]
    -- Step 5: push `postCompHom V d g₅` past `eHomCast` and `eTensorHom` into `uC ≫ τ`.
    have hg₅ : g₅ = unitTensor V γhom_to (eId V d) := by
      change ForgetEnrichment.homTo V (γhom ▷ ForgetEnrichment.of V d) = _
      rw [homTo_whiskerRight]
      rfl
    rw [hg₅, eHomCast_dom_postCompHom]
    slice_lhs 3 4 => rw [← postCompHom_whiskerRight_eTensorHom_local]
    slice_lhs 2 3 => rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    have hu' : (uC ≫ traceComparisonApp e.functor (FC.obj v)) ≫
          postCompHom V (vUnit V D) γhom_to = uD := by
      rw [Category.assoc]
      exact actionCoherenceIso_unit_hom adjC adjD e v
    rw [hu', Category.assoc]
  exact (congrArg (fun k ↦ (G.obj X ◁ γinv') ≫ Functor.LaxMonoidal.μ G X FCv ≫
    k ≫ Functor.OplaxMonoidal.δ G FCv X ≫ (γhom' ▷ G.obj X)) hgoal_eq).trans
      (hm.trans hhbD.symm)

/-- Functoriality of the center-lift construction under $\mathcal{V}$-monoidal equivalences:
any $\mathcal{V}$-monoidal equivalence `e : VMonoidalEquivalence V C D` induces a
`PairEquivalence (oplaxCenterLift adjC) (oplaxCenterLift adjD)`. -/
@[expose] noncomputable def vMonoidalEquivToPairEquiv
    (adjC : FC ⊣ traceFunctor V C) (adjD : FD ⊣ traceFunctor V D)
    [FC.OplaxMonoidal] [adjC.IsMonoidal] [FD.OplaxMonoidal] [adjD.IsMonoidal]
    (e : VMonoidalEquivalence V C D) :
    PairEquivalence (oplaxCenterLift adjC) (oplaxCenterLift adjD) where
  e := e.toForgetEquivalence
  γ := actionCoherenceIso adjC adjD e
  pair_δ u v := by
    have _ : NatTrans.IsMonoidal (transportTraceIso e).hom := isMonoidal_transportTraceIso_hom e
    have _ : (transportedAdjunction adjC e).IsMonoidal :=
      isMonoidal_ofNatIsoRight (adjC.comp e.toForgetEquivalence.toAdjunction) (transportTraceIso e)
    have h := leftAdjointUniq_pair_δ (transportedAdjunction adjC e) adjD u v
    rw [Functor.OplaxMonoidal.comp_δ, Category.assoc] at h
    have hδC : Functor.OplaxMonoidal.δ (forgetF (oplaxCenterLift adjC)) u v =
        Functor.OplaxMonoidal.δ FC u v := oplaxCenterLift_forget_δ adjC u v
    have hδD : Functor.OplaxMonoidal.δ (forgetF (oplaxCenterLift adjD)) u v =
        Functor.OplaxMonoidal.δ FD u v := oplaxCenterLift_forget_δ adjD u v
    rw [hδC, hδD]
    exact h
  pair_η := by
    have _ : NatTrans.IsMonoidal (transportTraceIso e).hom := isMonoidal_transportTraceIso_hom e
    have _ : (transportedAdjunction adjC e).IsMonoidal :=
      isMonoidal_ofNatIsoRight (adjC.comp e.toForgetEquivalence.toAdjunction) (transportTraceIso e)
    have h := leftAdjointUniq_pair_η (transportedAdjunction adjC e) adjD
    rw [Functor.OplaxMonoidal.comp_η] at h
    have hηC : Functor.OplaxMonoidal.η (forgetF (oplaxCenterLift adjC)) =
        Functor.OplaxMonoidal.η FC := oplaxCenterLift_forget_η adjC
    have hηD : Functor.OplaxMonoidal.η (forgetF (oplaxCenterLift adjD)) =
        Functor.OplaxMonoidal.η FD := oplaxCenterLift_forget_η adjD
    rw [hηC, hηD]
    exact h
  compat_halfBraiding X v := by
    exact actionCoherenceIso_compat_halfBraiding adjC adjD e X v

@[simp]
theorem vMonoidalEquivToPairEquiv_e
    (adjC : FC ⊣ traceFunctor V C) (adjD : FD ⊣ traceFunctor V D)
    [FC.OplaxMonoidal] [adjC.IsMonoidal] [FD.OplaxMonoidal] [adjD.IsMonoidal]
    (e : VMonoidalEquivalence V C D) :
    (vMonoidalEquivToPairEquiv adjC adjD e).e = e.toForgetEquivalence := rfl

end Functoriality

end Papers.arxiv_1701_00567
