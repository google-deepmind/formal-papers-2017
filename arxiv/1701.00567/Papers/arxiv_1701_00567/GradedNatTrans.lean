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
public import TauCeti.CategoryTheory.Enriched.NaturalTransformation

/-!
# Graded Natural Transformations and Braided Interchange

Formalizes Section 2.2 and Appendix A.2 of Morrison and Penneys (`arXiv:1701.00567v1`):

## Main declarations

- `Papers.arxiv_1701_00567.enrichedFunctor_id_comp`,
  `Papers.arxiv_1701_00567.enrichedFunctor_comp_id`,
  `Papers.arxiv_1701_00567.enrichedFunctor_comp_assoc`: strict identity and associativity laws
  for composition of $\mathcal{V}$-functors.
- `Papers.arxiv_1701_00567.gradedNatTransVComp` (`_unit`, `_assoc`, `_assoc_yoneda`):
  vertical composition of graded natural transformations and its associativity.
- `Papers.arxiv_1701_00567.gradedNatTransHComp` (`_assoc`, `_assoc_yoneda`):
  horizontal composition of graded natural transformations and its associativity.
- `Papers.arxiv_1701_00567.gradedNatTrans_braided_interchange`: braided interchange law
  relating vertical and horizontal composition of graded natural transformations.

## Source correspondence

- `enriched.tex`, Section 2.2 (Lemma 2.2,
  Lemma 2.3, Lemma 2.4) and
  Appendix A.2 (`arXiv:1701.00567v1`).
-/

@[expose] public section

open CategoryTheory MonoidalCategory BraidedCategory Opposite

namespace Papers.arxiv_1701_00567

universe w v u₁ u₂ u₃ u₄

section GradedNatTrans

variable (V : Type v) [Category.{w} V] [MonoidalCategory V]
variable {B : Type u₁} {C : Type u₂} {D : Type u₃} {E : Type u₄}
variable [EnrichedCategory V B] [EnrichedCategory V C] [EnrichedCategory V D]
  [EnrichedCategory V E]

/-- Left unitality of enriched functor composition. -/
theorem enrichedFunctor_id_comp (F : EnrichedFunctor V B C) :
    (EnrichedFunctor.id V B).comp V F = F :=
  EnrichedFunctor.ext V (fun _ ↦ rfl) fun _ _ ↦ by
    dsimp [EnrichedFunctor.id, EnrichedFunctor.comp]
    simp

/-- Right unitality of enriched functor composition. -/
theorem enrichedFunctor_comp_id (F : EnrichedFunctor V B C) :
    F.comp V (EnrichedFunctor.id V C) = F :=
  EnrichedFunctor.ext V (fun _ ↦ rfl) fun _ _ ↦ by
    dsimp [EnrichedFunctor.id, EnrichedFunctor.comp]
    simp

/-- Composition of enriched functors is strictly associative (Section 2.2). -/
theorem enrichedFunctor_comp_assoc
    (F : EnrichedFunctor V B C) (G : EnrichedFunctor V C D) (H : EnrichedFunctor V D E) :
    (F.comp V G).comp V H = F.comp V (G.comp V H) :=
  EnrichedFunctor.ext V (fun _ ↦ rfl) fun _ _ ↦ by
    dsimp [EnrichedFunctor.comp]
    simp

section BraidedGraded

variable [BraidedCategory V]

/-- Transport a graded natural transformation along functor equalities `F = F'` and `G = G'`. -/
def gradedNatTransCast {u : V} {F F' G G' : EnrichedFunctor V C D}
    (hF : F = F') (hG : G = G')
    (sigma : GradedNatTrans ((Center.ofBraided V).obj u) F G) :
    GradedNatTrans ((Center.ofBraided V).obj u) F' G' where
  app a := sigma.app a ≫ eqToHom (by cases hF; cases hG; rfl)
  naturality a b := by
    cases hF; cases hG
    simpa using sigma.naturality a b

@[simp]
theorem gradedNatTransCast_app {u : V} {F F' G G' : EnrichedFunctor V C D}
    (hF : F = F') (hG : G = G')
    (sigma : GradedNatTrans ((Center.ofBraided V).obj u) F G) (a : C) :
    (gradedNatTransCast V hF hG sigma).app a =
      sigma.app a ≫ eqToHom (by cases hF; cases hG; rfl) := rfl

/-- Vertical composition of a `u`-graded natural transformation `λ : F ⟹ G` and a `v`-graded
natural transformation `μ : G ⟹ H` is a `(u ⊗ v)`-graded natural transformation `F ⟹ H`
(Lemma 2.2, Section 2.2). -/
@[simps]
def gradedNatTransVComp {u v : V} {F G H : EnrichedFunctor V C D}
    (lam : GradedNatTrans ((Center.ofBraided V).obj u) F G)
    (mu : GradedNatTrans ((Center.ofBraided V).obj v) G H) :
    GradedNatTrans ((Center.ofBraided V).obj (u ⊗ v)) F H where
  app a := (lam.app a ⊗ₘ mu.app a) ≫ eComp V (F.obj a) (G.obj a) (H.obj a)
  naturality a b := by
    let f : ∀ x : C, u ⟶ (F.obj x ⟶[V] G.obj x) := fun x ↦ lam.app x
    let g : ∀ x : C, v ⟶ (G.obj x ⟶[V] H.obj x) := fun x ↦ mu.app x
    have hlam : (β_ u (a ⟶[V] b)).hom ≫ (F.map a b ⊗ₘ f b) ≫
        eComp V (F.obj a) (F.obj b) (G.obj b) =
      (f a ⊗ₘ G.map a b) ≫ eComp V (F.obj a) (G.obj a) (G.obj b) := lam.naturality a b
    have hmu : (β_ v (a ⟶[V] b)).hom ≫ (G.map a b ⊗ₘ g b) ≫
        eComp V (G.obj a) (G.obj b) (H.obj b) =
      (g a ⊗ₘ H.map a b) ≫ eComp V (G.obj a) (H.obj a) (H.obj b) := mu.naturality a b
    change (β_ (u ⊗ v) (a ⟶[V] b)).hom ≫
        (F.map a b ⊗ₘ (f b ⊗ₘ g b) ≫ eComp V (F.obj b) (G.obj b) (H.obj b)) ≫
        eComp V (F.obj a) (F.obj b) (H.obj b) =
      (((f a ⊗ₘ g a) ≫ eComp V (F.obj a) (G.obj a) (H.obj a)) ⊗ₘ H.map a b) ≫
        eComp V (F.obj a) (H.obj a) (H.obj b)
    let X := a ⟶[V] b
    have hL :
        (F.map a b ⊗ₘ (f b ⊗ₘ g b) ≫ eComp V (F.obj b) (G.obj b) (H.obj b)) ≫
          eComp V (F.obj a) (F.obj b) (H.obj b) =
        (α_ X u v).inv ≫
          (((F.map a b ⊗ₘ f b) ≫ eComp V (F.obj a) (F.obj b) (G.obj b)) ▷ v) ≫
          ((F.obj a ⟶[V] G.obj b) ◁ g b) ≫
          eComp V (F.obj a) (G.obj b) (H.obj b) := by
      conv_lhs =>
        rw [← Category.comp_id (F.map a b), ← tensorHom_comp_tensorHom_assoc, id_tensorHom,
          ← e_assoc V (F.obj a) (F.obj b) (G.obj b) (H.obj b),
          associator_inv_naturality_assoc]
      slice_lhs 2 3 =>
        rw [← tensorHom_id (eComp V (F.obj a) (F.obj b) (G.obj b)) (G.obj b ⟶[V] H.obj b),
          tensorHom_comp_tensorHom, Category.comp_id, tensorHom_def]
      simp only [Category.assoc]
      dsimp only [X]
    have hM :
        (((f a ⊗ₘ G.map a b) ≫ eComp V (F.obj a) (G.obj a) (G.obj b)) ▷ v) ≫
          ((F.obj a ⟶[V] G.obj b) ◁ g b) ≫
          eComp V (F.obj a) (G.obj b) (H.obj b) =
        ((f a ▷ X) ▷ v) ≫ (α_ (F.obj a ⟶[V] G.obj a) X v).hom ≫
          ((F.obj a ⟶[V] G.obj a) ◁
            ((G.map a b ⊗ₘ g b) ≫ eComp V (G.obj a) (G.obj b) (H.obj b))) ≫
          eComp V (F.obj a) (G.obj a) (H.obj b) := by
      symm
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
        ← e_assoc V (F.obj a) (G.obj a) (G.obj b) (H.obj b),
        tensorHom_def (G.map a b) (g b), MonoidalCategory.whiskerLeft_comp, Category.assoc,
        ← associator_naturality_middle_assoc, ← associator_naturality_right_assoc,
        Iso.hom_inv_id_assoc]
      slice_lhs 3 4 => rw [whisker_exchange]
      slice_lhs 1 2 => rw [← comp_whiskerRight, ← tensorHom_def]
      slice_lhs 1 2 => rw [← comp_whiskerRight]
      simp only [Category.assoc]
    have hfront :
        (α_ u v X).hom ≫ (u ◁ (β_ v X).hom) ≫ (α_ u X v).inv ≫
          ((f a ▷ X) ▷ v) ≫ (α_ (F.obj a ⟶[V] G.obj a) X v).hom =
        ((f a ▷ v) ▷ X) ≫ (α_ (F.obj a ⟶[V] G.obj a) v X).hom ≫
          ((F.obj a ⟶[V] G.obj a) ◁ (β_ v X).hom) := by
      rw [← associator_inv_naturality_left_assoc, Iso.inv_hom_id, Category.comp_id]
      slice_lhs 2 3 => rw [whisker_exchange]
      rw [← associator_naturality_left_assoc]
    have hR :
        ((f a ▷ v) ▷ X) ≫ (α_ (F.obj a ⟶[V] G.obj a) v X).hom ≫
          ((F.obj a ⟶[V] G.obj a) ◁
            ((g a ⊗ₘ H.map a b) ≫ eComp V (G.obj a) (H.obj a) (H.obj b))) ≫
          eComp V (F.obj a) (G.obj a) (H.obj b) =
        (((f a ⊗ₘ g a) ≫ eComp V (F.obj a) (G.obj a) (H.obj a)) ⊗ₘ H.map a b) ≫
          eComp V (F.obj a) (H.obj a) (H.obj b) := by
      rw [tensorHom_def (g a) (H.map a b), MonoidalCategory.whiskerLeft_comp, Category.assoc,
        MonoidalCategory.whiskerLeft_comp, Category.assoc, ← associator_naturality_middle_assoc,
        ← Category.assoc ((f a ▷ v) ▷ X), ← comp_whiskerRight, ← tensorHom_def]
      slice_lhs 2 3 => rw [← associator_naturality_right]
      rw [Category.assoc, Category.assoc]
      slice_lhs 3 5 => rw [e_assoc']
      slice_lhs 2 3 => rw [whisker_exchange]
      slice_lhs 1 2 => rw [← comp_whiskerRight]
      slice_lhs 1 2 => rw [← tensorHom_def]
    calc
      (β_ (u ⊗ v) X).hom ≫
          (F.map a b ⊗ₘ (f b ⊗ₘ g b) ≫ eComp V (F.obj b) (G.obj b) (H.obj b)) ≫
          eComp V (F.obj a) (F.obj b) (H.obj b)
        = (α_ u v X).hom ≫ (u ◁ (β_ v X).hom) ≫ (α_ u X v).inv ≫
          ((β_ u X).hom ▷ v) ≫
          (((F.map a b ⊗ₘ f b) ≫ eComp V (F.obj a) (F.obj b) (G.obj b)) ▷ v) ≫
          ((F.obj a ⟶[V] G.obj b) ◁ g b) ≫
          eComp V (F.obj a) (G.obj b) (H.obj b) := by
          rw [hL, braiding_tensor_left_hom]
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = (α_ u v X).hom ≫ (u ◁ (β_ v X).hom) ≫ (α_ u X v).inv ≫
          (((f a ⊗ₘ G.map a b) ≫ eComp V (F.obj a) (G.obj a) (G.obj b)) ▷ v) ≫
          ((F.obj a ⟶[V] G.obj b) ◁ g b) ≫
          eComp V (F.obj a) (G.obj b) (H.obj b) := by
          rw [← comp_whiskerRight_assoc, hlam]
      _ = ((f a ▷ v) ▷ X) ≫ (α_ (F.obj a ⟶[V] G.obj a) v X).hom ≫
          ((F.obj a ⟶[V] G.obj a) ◁ ((β_ v X).hom ≫ (G.map a b ⊗ₘ g b) ≫
            eComp V (G.obj a) (G.obj b) (H.obj b))) ≫
          eComp V (F.obj a) (G.obj a) (H.obj b) := by
          rw [hM]
          slice_lhs 1 5 => rw [hfront]
          simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
      _ = ((f a ▷ v) ▷ X) ≫ (α_ (F.obj a ⟶[V] G.obj a) v X).hom ≫
          ((F.obj a ⟶[V] G.obj a) ◁
            ((g a ⊗ₘ H.map a b) ≫ eComp V (G.obj a) (H.obj a) (H.obj b))) ≫
          eComp V (F.obj a) (G.obj a) (H.obj b) := by
          rw [hmu]
      _ = (((f a ⊗ₘ g a) ≫ eComp V (F.obj a) (G.obj a) (H.obj a)) ⊗ₘ H.map a b) ≫
          eComp V (F.obj a) (H.obj a) (H.obj b) := hR

/-- Vertical composition of `1_V`-graded transformations restricts to
`TauCeti.UnitGradedNatTrans.comp`. -/
theorem gradedNatTransVComp_unit {F G H : EnrichedFunctor V C D}
    (lam : TauCeti.UnitGradedNatTrans F G) (mu : TauCeti.UnitGradedNatTrans G H) (a : C) :
    (λ_ (𝟙_ V)).inv ≫ (gradedNatTransVComp V lam mu).app a =
      (TauCeti.UnitGradedNatTrans.comp lam mu).app a := by
  let f : 𝟙_ V ⟶ (F.obj a ⟶[V] G.obj a) := lam.app a
  let g : 𝟙_ V ⟶ (G.obj a ⟶[V] H.obj a) := mu.app a
  change (λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ g) ≫ eComp V (F.obj a) (G.obj a) (H.obj a) =
    (TauCeti.UnitGradedNatTrans.comp lam mu).app a
  rw [TauCeti.UnitGradedNatTrans.comp_app, eHomEquiv_comp]
  rfl

/-- Vertical composition of graded natural transformations is associative up to the associator
in `V` (Lemma 2.2, Section 2.2). -/
@[reassoc]
theorem gradedNatTransVComp_assoc {u v w : V} {F G H I : EnrichedFunctor V C D}
    (lam : GradedNatTrans ((Center.ofBraided V).obj u) F G)
    (mu : GradedNatTrans ((Center.ofBraided V).obj v) G H)
    (nu : GradedNatTrans ((Center.ofBraided V).obj w) H I) (a : C) :
    (α_ u v w).hom ≫ (gradedNatTransVComp V lam (gradedNatTransVComp V mu nu)).app a =
      (gradedNatTransVComp V (gradedNatTransVComp V lam mu) nu).app a := by
  let la : u ⟶ (F.obj a ⟶[V] G.obj a) := lam.app a
  let ma : v ⟶ (G.obj a ⟶[V] H.obj a) := mu.app a
  let na : w ⟶ (H.obj a ⟶[V] I.obj a) := nu.app a
  change (α_ u v w).hom ≫
      (la ⊗ₘ (ma ⊗ₘ na) ≫ eComp V (G.obj a) (H.obj a) (I.obj a)) ≫
        eComp V (F.obj a) (G.obj a) (I.obj a) =
    ((la ⊗ₘ ma) ≫ eComp V (F.obj a) (G.obj a) (H.obj a) ⊗ₘ na) ≫
      eComp V (F.obj a) (H.obj a) (I.obj a)
  conv_lhs =>
    rw [← Category.comp_id la, ← tensorHom_comp_tensorHom_assoc, id_tensorHom]
  slice_lhs 3 4 => rw [← e_assoc V (F.obj a) (G.obj a) (H.obj a) (I.obj a)]
  rw [← associator_naturality_assoc, Iso.hom_inv_id_assoc]
  conv_rhs =>
    rw [← Category.comp_id na, ← tensorHom_comp_tensorHom_assoc, tensorHom_id]

/-- Presheaf-level statement of associativity for vertical composition of graded natural
transformations. -/
theorem gradedNatTransVComp_assoc_yoneda {u v w : V} {F G H I : EnrichedFunctor V C D}
    (lam : GradedNatTrans ((Center.ofBraided V).obj u) F G)
    (mu : GradedNatTrans ((Center.ofBraided V).obj v) G H)
    (nu : GradedNatTrans ((Center.ofBraided V).obj w) H I) :
    (enrichedNatTransYoneda F I).map (Opposite.op (α_ u v w).hom)
        (gradedNatTransVComp V lam (gradedNatTransVComp V mu nu)) =
      gradedNatTransVComp V (gradedNatTransVComp V lam mu) nu := by
  apply GradedNatTrans.ext
  funext a
  exact gradedNatTransVComp_assoc V lam mu nu a

/-- Horizontal composition of a `u`-graded natural transformation `κ : F ⟹ G`
(`F, G : C ⥤ D`) and a `v`-graded natural transformation `λ : H ⟹ I` (`H, I : D ⥤ E`)
is a `(u ⊗ v)`-graded natural transformation `F ∘ H ⟹ G ∘ I`
(Lemma 2.3, Section 2.2 & Appendix A.2). -/
@[simps]
def gradedNatTransHComp {u v : V} {F G : EnrichedFunctor V C D} {H I : EnrichedFunctor V D E}
    (kappa : GradedNatTrans ((Center.ofBraided V).obj u) F G)
    (lam : GradedNatTrans ((Center.ofBraided V).obj v) H I) :
    GradedNatTrans ((Center.ofBraided V).obj (u ⊗ v)) (F.comp V H) (G.comp V I) where
  app a :=
    (kappa.app a ⊗ₘ lam.app (G.obj a)) ≫
      (H.map (F.obj a) (G.obj a) ▷ (H.obj (G.obj a) ⟶[V] I.obj (G.obj a))) ≫
      eComp V (H.obj (F.obj a)) (H.obj (G.obj a)) (I.obj (G.obj a))
  naturality a b := by
    let ka : u ⟶ (F.obj a ⟶[V] G.obj a) := kappa.app a
    let kb : u ⟶ (F.obj b ⟶[V] G.obj b) := kappa.app b
    let lGa : v ⟶ (H.obj (G.obj a) ⟶[V] I.obj (G.obj a)) := lam.app (G.obj a)
    let lGb : v ⟶ (H.obj (G.obj b) ⟶[V] I.obj (G.obj b)) := lam.app (G.obj b)
    have hkappa : (β_ u (a ⟶[V] b)).hom ≫ (F.map a b ⊗ₘ kb) ≫
        eComp V (F.obj a) (F.obj b) (G.obj b) =
      (ka ⊗ₘ G.map a b) ≫ eComp V (F.obj a) (G.obj a) (G.obj b) := kappa.naturality a b
    have hlam : (β_ v (G.obj a ⟶[V] G.obj b)).hom ≫ (H.map (G.obj a) (G.obj b) ⊗ₘ lGb) ≫
        eComp V (H.obj (G.obj a)) (H.obj (G.obj b)) (I.obj (G.obj b)) =
      (lGa ⊗ₘ I.map (G.obj a) (G.obj b)) ≫
        eComp V (H.obj (G.obj a)) (I.obj (G.obj a)) (I.obj (G.obj b)) :=
      lam.naturality (G.obj a) (G.obj b)
    let X := a ⟶[V] b
    let IGb := H.obj (G.obj b) ⟶[V] I.obj (G.obj b)
    change (β_ (u ⊗ v) X).hom ≫
        ((F.map a b ≫ H.map (F.obj a) (F.obj b)) ⊗ₘ
          (kb ⊗ₘ lGb) ≫ (H.map (F.obj b) (G.obj b) ▷ IGb) ≫
          eComp V (H.obj (F.obj b)) (H.obj (G.obj b)) (I.obj (G.obj b))) ≫
        eComp V (H.obj (F.obj a)) (H.obj (F.obj b)) (I.obj (G.obj b)) =
      (((ka ⊗ₘ lGa) ≫ (H.map (F.obj a) (G.obj a) ▷ (H.obj (G.obj a) ⟶[V] I.obj (G.obj a))) ≫
          eComp V (H.obj (F.obj a)) (H.obj (G.obj a)) (I.obj (G.obj a))) ⊗ₘ
          (G.map a b ≫ I.map (G.obj a) (G.obj b))) ≫
        eComp V (H.obj (F.obj a)) (I.obj (G.obj a)) (I.obj (G.obj b))
    have hL :
        ((F.map a b ≫ H.map (F.obj a) (F.obj b)) ⊗ₘ
            (kb ⊗ₘ lGb) ≫ (H.map (F.obj b) (G.obj b) ▷ IGb) ≫
            eComp V (H.obj (F.obj b)) (H.obj (G.obj b)) (I.obj (G.obj b))) ≫
          eComp V (H.obj (F.obj a)) (H.obj (F.obj b)) (I.obj (G.obj b)) =
        (α_ X u v).inv ≫
          ((((F.map a b ⊗ₘ kb) ≫ eComp V (F.obj a) (F.obj b) (G.obj b)) ≫
            H.map (F.obj a) (G.obj b)) ▷ v) ≫
          ((H.obj (F.obj a) ⟶[V] H.obj (G.obj b)) ◁ lGb) ≫
          eComp V (H.obj (F.obj a)) (H.obj (G.obj b)) (I.obj (G.obj b)) := by
      conv_lhs =>
        rw [← Category.comp_id (F.map a b ≫ H.map (F.obj a) (F.obj b)),
          ← tensorHom_comp_tensorHom_assoc (F.map a b ≫ H.map (F.obj a) (F.obj b)) (kb ⊗ₘ lGb)
            (𝟙 _) ((H.map (F.obj b) (G.obj b) ▷ IGb) ≫
              eComp V (H.obj (F.obj b)) (H.obj (G.obj b)) (I.obj (G.obj b))),
          id_tensorHom, MonoidalCategory.whiskerLeft_comp_assoc]
      slice_lhs 3 4 =>
        rw [← e_assoc V (H.obj (F.obj a)) (H.obj (F.obj b)) (H.obj (G.obj b))
          (I.obj (G.obj b))]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc _ _ (eComp V _ _ _)]
      slice_lhs 1 2 =>
        rw [← id_tensorHom (H.obj (F.obj a) ⟶[V] H.obj (F.obj b)),
          ← tensorHom_id (H.map (F.obj b) (G.obj b)) IGb,
          tensorHom_comp_tensorHom, Category.comp_id,
          tensorHom_comp_tensorHom, Category.comp_id]
      rw [Category.assoc, Category.assoc, associator_inv_naturality_assoc]
      slice_lhs 2 3 =>
        rw [← tensorHom_id (eComp V (H.obj (F.obj a)) (H.obj (F.obj b)) (H.obj (G.obj b))) IGb,
          tensorHom_comp_tensorHom, Category.comp_id,
          ← tensorHom_comp_tensorHom_assoc, ← EnrichedFunctor.map_comp,
          ← Category.assoc, tensorHom_def]
      simp only [Category.assoc]
      rfl
    have hM :
        ((((ka ⊗ₘ G.map a b) ≫ eComp V (F.obj a) (G.obj a) (G.obj b)) ≫
            H.map (F.obj a) (G.obj b)) ▷ v) ≫
          ((H.obj (F.obj a) ⟶[V] H.obj (G.obj b)) ◁ lGb) ≫
          eComp V (H.obj (F.obj a)) (H.obj (G.obj b)) (I.obj (G.obj b)) =
        ((ka ▷ X) ▷ v) ≫ (α_ (F.obj a ⟶[V] G.obj a) X v).hom ≫
          ((H.map (F.obj a) (G.obj a) ▷ (X ⊗ v))) ≫
          ((H.obj (F.obj a) ⟶[V] H.obj (G.obj a)) ◁
            ((G.map a b ⊗ₘ 𝟙 v) ≫
              ((H.map (G.obj a) (G.obj b) ⊗ₘ lGb) ≫
              eComp V (H.obj (G.obj a)) (H.obj (G.obj b)) (I.obj (G.obj b))))) ≫
          eComp V (H.obj (F.obj a)) (H.obj (G.obj a)) (I.obj (G.obj b)) := by
      symm
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
        MonoidalCategory.whiskerLeft_comp, Category.assoc,
        ← e_assoc V (H.obj (F.obj a)) (H.obj (G.obj a)) (H.obj (G.obj b)) (I.obj (G.obj b)),
        tensorHom_id (G.map a b) v,
        tensorHom_def (H.map (G.obj a) (G.obj b)) lGb,
        MonoidalCategory.whiskerLeft_comp, Category.assoc]
      simp only [Category.assoc]
      slice_lhs 2 3 => rw [← associator_naturality_left]
      slice_lhs 3 4 => rw [← associator_naturality_middle]
      slice_lhs 4 5 => rw [← associator_naturality_middle]
      slice_lhs 5 7 =>
        rw [← associator_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id]
      slice_lhs 5 6 => rw [whisker_exchange]
      slice_lhs 2 3 => rw [← comp_whiskerRight, ← whisker_exchange, comp_whiskerRight]
      slice_lhs 1 2 => rw [← comp_whiskerRight, ← tensorHom_def]
      slice_lhs 2 3 => rw [← comp_whiskerRight, ← tensorHom_def]
      slice_lhs 2 3 => rw [← comp_whiskerRight, ← EnrichedFunctor.map_comp]
      slice_lhs 1 2 => rw [← comp_whiskerRight, ← Category.assoc]
      simp only [Category.assoc]
    have hfront :
        (α_ u v X).hom ≫ (u ◁ (β_ v X).hom) ≫ (α_ u X v).inv ≫
          ((ka ▷ X) ▷ v) ≫ (α_ (F.obj a ⟶[V] G.obj a) X v).hom ≫
          (H.map (F.obj a) (G.obj a) ▷ (X ⊗ v)) ≫
          ((H.obj (F.obj a) ⟶[V] H.obj (G.obj a)) ◁ (G.map a b ⊗ₘ 𝟙 v)) =
        ((ka ▷ v) ▷ X) ≫ ((H.map (F.obj a) (G.obj a) ▷ v) ▷ X) ≫
          (α_ (H.obj (F.obj a) ⟶[V] H.obj (G.obj a)) v X).hom ≫
          ((H.obj (F.obj a) ⟶[V] H.obj (G.obj a)) ◁ (v ◁ G.map a b)) ≫
          ((H.obj (F.obj a) ⟶[V] H.obj (G.obj a)) ◁ (β_ v (G.obj a ⟶[V] G.obj b)).hom) := by
      rw [← associator_inv_naturality_left_assoc, Iso.inv_hom_id_assoc]
      slice_lhs 2 3 => rw [whisker_exchange]
      slice_lhs 1 2 => rw [← associator_naturality_left]
      simp only [Category.assoc]
      congr 1
      slice_lhs 2 3 => rw [whisker_exchange]
      slice_lhs 1 2 => rw [← associator_naturality_left]
      simp only [Category.assoc]
      congr 1; congr 1
      rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
        tensorHom_id, braiding_naturality_right]
    have hR :
        ((ka ▷ v) ▷ X) ≫ ((H.map (F.obj a) (G.obj a) ▷ v) ▷ X) ≫
          (α_ (H.obj (F.obj a) ⟶[V] H.obj (G.obj a)) v X).hom ≫
          ((H.obj (F.obj a) ⟶[V] H.obj (G.obj a)) ◁ (v ◁ G.map a b)) ≫
          ((H.obj (F.obj a) ⟶[V] H.obj (G.obj a)) ◁
            ((lGa ⊗ₘ I.map (G.obj a) (G.obj b)) ≫
              eComp V (H.obj (G.obj a)) (I.obj (G.obj a)) (I.obj (G.obj b)))) ≫
          eComp V (H.obj (F.obj a)) (H.obj (G.obj a)) (I.obj (G.obj b)) =
        (((ka ⊗ₘ lGa) ≫
            (H.map (F.obj a) (G.obj a) ▷ (H.obj (G.obj a) ⟶[V] I.obj (G.obj a))) ≫
            eComp V (H.obj (F.obj a)) (H.obj (G.obj a)) (I.obj (G.obj a))) ⊗ₘ
            (G.map a b ≫ I.map (G.obj a) (G.obj b))) ≫
          eComp V (H.obj (F.obj a)) (I.obj (G.obj a)) (I.obj (G.obj b)) := by
      rw [MonoidalCategory.whiskerLeft_comp_assoc (H.obj (F.obj a) ⟶[V] H.obj (G.obj a))
          (lGa ⊗ₘ I.map (G.obj a) (G.obj b)),
        ← MonoidalCategory.whiskerLeft_comp_assoc (H.obj (F.obj a) ⟶[V] H.obj (G.obj a))
          (v ◁ G.map a b),
        ← id_tensorHom v (G.map a b), tensorHom_comp_tensorHom, Category.id_comp,
        tensorHom_def lGa (G.map a b ≫ I.map (G.obj a) (G.obj b)),
        MonoidalCategory.whiskerLeft_comp, Category.assoc]
      slice_lhs 3 4 => rw [← associator_naturality_middle]
      rw [Category.assoc, Category.assoc]
      slice_lhs 4 5 => rw [← associator_naturality_right]
      rw [Category.assoc, Category.assoc]
      slice_lhs 5 7 => rw [e_assoc']
      slice_lhs 4 5 => rw [whisker_exchange]
      slice_lhs 2 3 => rw [← comp_whiskerRight, ← whisker_exchange]
      simp only [Category.assoc]
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← tensorHom_def_assoc,
        ← tensorHom_def_assoc, Category.assoc]
    calc
      (β_ (u ⊗ v) X).hom ≫
          ((F.map a b ≫ H.map (F.obj a) (F.obj b)) ⊗ₘ
            (kb ⊗ₘ lGb) ≫ (H.map (F.obj b) (G.obj b) ▷ IGb) ≫
            eComp V (H.obj (F.obj b)) (H.obj (G.obj b)) (I.obj (G.obj b))) ≫
          eComp V (H.obj (F.obj a)) (H.obj (F.obj b)) (I.obj (G.obj b))
        = (α_ u v X).hom ≫ (u ◁ (β_ v X).hom) ≫ (α_ u X v).inv ≫
          ((β_ u X).hom ▷ v) ≫
          ((((F.map a b ⊗ₘ kb) ≫ eComp V (F.obj a) (F.obj b) (G.obj b)) ≫
            H.map (F.obj a) (G.obj b)) ▷ v) ≫
          ((H.obj (F.obj a) ⟶[V] H.obj (G.obj b)) ◁ lGb) ≫
          eComp V (H.obj (F.obj a)) (H.obj (G.obj b)) (I.obj (G.obj b)) := by
          rw [hL, braiding_tensor_left_hom]
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = (α_ u v X).hom ≫ (u ◁ (β_ v X).hom) ≫ (α_ u X v).inv ≫
          ((((ka ⊗ₘ G.map a b) ≫ eComp V (F.obj a) (G.obj a) (G.obj b)) ≫
            H.map (F.obj a) (G.obj b)) ▷ v) ≫
          ((H.obj (F.obj a) ⟶[V] H.obj (G.obj b)) ◁ lGb) ≫
          eComp V (H.obj (F.obj a)) (H.obj (G.obj b)) (I.obj (G.obj b)) := by
          rw [← comp_whiskerRight_assoc, ← Category.assoc (β_ u X).hom, hkappa]
      _ = ((ka ▷ v) ▷ X) ≫ ((H.map (F.obj a) (G.obj a) ▷ v) ▷ X) ≫
          (α_ (H.obj (F.obj a) ⟶[V] H.obj (G.obj a)) v X).hom ≫
          ((H.obj (F.obj a) ⟶[V] H.obj (G.obj a)) ◁ (v ◁ G.map a b)) ≫
          ((H.obj (F.obj a) ⟶[V] H.obj (G.obj a)) ◁
            ((β_ v (G.obj a ⟶[V] G.obj b)).hom ≫
              (H.map (G.obj a) (G.obj b) ⊗ₘ lGb) ≫
              eComp V (H.obj (G.obj a)) (H.obj (G.obj b)) (I.obj (G.obj b)))) ≫
          eComp V (H.obj (F.obj a)) (H.obj (G.obj a)) (I.obj (G.obj b)) := by
          rw [hM]
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
          slice_lhs 1 7 => rw [hfront]
          simp only [Category.assoc]
      _ = _ := by
          rw [hlam]
          exact hR

/-- Horizontal composition of graded natural transformations is associative up to the associator
in `V` (Lemma 2.3, Section 2.2 & Appendix A.2). -/
@[reassoc]
theorem gradedNatTransHComp_assoc {u v w : V}
    {A : Type*} [EnrichedCategory V A]
    {F₁ G₁ : EnrichedFunctor V A B}
    {F₂ G₂ : EnrichedFunctor V B C}
    {F₃ G₃ : EnrichedFunctor V C D}
    (kappa : GradedNatTrans ((Center.ofBraided V).obj u) F₁ G₁)
    (lam : GradedNatTrans ((Center.ofBraided V).obj v) F₂ G₂)
    (mu : GradedNatTrans ((Center.ofBraided V).obj w) F₃ G₃) (a : A) :
    (α_ u v w).hom ≫ (gradedNatTransHComp V kappa (gradedNatTransHComp V lam mu)).app a =
      (gradedNatTransHComp V (gradedNatTransHComp V kappa lam) mu).app a := by
  let ka : u ⟶ (F₁.obj a ⟶[V] G₁.obj a) := kappa.app a
  let la : v ⟶ (F₂.obj (G₁.obj a) ⟶[V] G₂.obj (G₁.obj a)) := lam.app (G₁.obj a)
  let ma : w ⟶ (F₃.obj (G₂.obj (G₁.obj a)) ⟶[V] G₃.obj (G₂.obj (G₁.obj a))) :=
    mu.app (G₂.obj (G₁.obj a))
  let X₁ := F₁.obj a ⟶[V] G₁.obj a
  let X₂ := F₂.obj (G₁.obj a) ⟶[V] G₂.obj (G₁.obj a)
  let X₃ := F₃.obj (G₂.obj (G₁.obj a)) ⟶[V] G₃.obj (G₂.obj (G₁.obj a))
  let F₂m := F₂.map (F₁.obj a) (G₁.obj a)
  let F₃_1 := F₃.map (F₂.obj (F₁.obj a)) (F₂.obj (G₁.obj a))
  let F₃_2 := F₃.map (F₂.obj (G₁.obj a)) (G₂.obj (G₁.obj a))
  change (α_ u v w).hom ≫
      (ka ⊗ₘ (la ⊗ₘ ma) ≫ (F₃_2 ▷ X₃) ≫
        eComp V (F₃.obj (F₂.obj (G₁.obj a))) (F₃.obj (G₂.obj (G₁.obj a)))
          (G₃.obj (G₂.obj (G₁.obj a)))) ≫
      ((F₂m ≫ F₃_1) ▷ (F₃.obj (F₂.obj (G₁.obj a)) ⟶[V] G₃.obj (G₂.obj (G₁.obj a)))) ≫
      eComp V (F₃.obj (F₂.obj (F₁.obj a))) (F₃.obj (F₂.obj (G₁.obj a)))
        (G₃.obj (G₂.obj (G₁.obj a))) =
    ((ka ⊗ₘ la) ≫ (F₂m ▷ X₂) ≫
        eComp V (F₂.obj (F₁.obj a)) (F₂.obj (G₁.obj a)) (G₂.obj (G₁.obj a)) ⊗ₘ ma) ≫
      (F₃.map (F₂.obj (F₁.obj a)) (G₂.obj (G₁.obj a)) ▷ X₃) ≫
      eComp V (F₃.obj (F₂.obj (F₁.obj a))) (F₃.obj (G₂.obj (G₁.obj a)))
        (G₃.obj (G₂.obj (G₁.obj a)))
  conv_lhs =>
    rw [← Category.comp_id ka, ← tensorHom_comp_tensorHom_assoc, id_tensorHom,
      MonoidalCategory.whiskerLeft_comp_assoc]
  rw [← associator_naturality_assoc]
  conv_rhs =>
    rw [← Category.comp_id ma, ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
      comp_whiskerRight_assoc]
  slice_rhs 3 4 =>
    rw [← comp_whiskerRight, EnrichedFunctor.map_comp, comp_whiskerRight]
  rw [Category.assoc]
  congr 1
  slice_lhs 1 2 => rw [← associator_naturality_middle]
  rw [Category.assoc]
  slice_lhs 3 4 => rw [whisker_exchange]
  rw [← Category.assoc]
  slice_lhs 2 3 => rw [← associator_naturality_left]
  rw [Category.assoc, Category.assoc]
  slice_lhs 4 5 => rw [← e_assoc V]
  slice_lhs 3 4 => rw [Iso.hom_inv_id]
  simp only [Category.id_comp]
  slice_lhs 1 2 => rw [← comp_whiskerRight]
  slice_lhs 1 2 => rw [← comp_whiskerRight]
  slice_rhs 1 2 => rw [← comp_whiskerRight]
  slice_rhs 1 2 => rw [← comp_whiskerRight]
  congr 1
  congr 1
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, ← tensorHom_def_assoc]
  conv_rhs => rw [← tensorHom_id F₂m X₂, tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- Presheaf-level statement of associativity for horizontal composition of graded natural
transformations. -/
theorem gradedNatTransHComp_assoc_yoneda {u v w : V}
    {A : Type*} [EnrichedCategory V A]
    {F₁ G₁ : EnrichedFunctor V A B}
    {F₂ G₂ : EnrichedFunctor V B C}
    {F₃ G₃ : EnrichedFunctor V C D}
    (kappa : GradedNatTrans ((Center.ofBraided V).obj u) F₁ G₁)
    (lam : GradedNatTrans ((Center.ofBraided V).obj v) F₂ G₂)
    (mu : GradedNatTrans ((Center.ofBraided V).obj w) F₃ G₃) :
    (enrichedNatTransYoneda (F₁.comp V (F₂.comp V F₃))
          (G₁.comp V (G₂.comp V G₃))).map (Opposite.op (α_ u v w).hom)
        (gradedNatTransHComp V kappa (gradedNatTransHComp V lam mu)) =
      gradedNatTransCast V (enrichedFunctor_comp_assoc V F₁ F₂ F₃)
        (enrichedFunctor_comp_assoc V G₁ G₂ G₃)
        (gradedNatTransHComp V (gradedNatTransHComp V kappa lam) mu) := by
  apply GradedNatTrans.ext
  funext a
  have h := gradedNatTransHComp_assoc V kappa lam mu a
  dsimp [gradedNatTransCast, EnrichedFunctor.comp] at h ⊢
  rw [Category.comp_id]
  exact h

/-- Braided interchange law for vertical and horizontal composition of graded natural
transformations (Lemma 2.4, Section 2.2 &
Appendix A.2). -/
@[reassoc]
theorem gradedNatTrans_braided_interchange {u v w x : V}
    {F G H : EnrichedFunctor V C D}
    {I J K : EnrichedFunctor V D E}
    (kappa : GradedNatTrans ((Center.ofBraided V).obj u) F G)
    (mu : GradedNatTrans ((Center.ofBraided V).obj w) G H)
    (lam : GradedNatTrans ((Center.ofBraided V).obj v) I J)
    (nu : GradedNatTrans ((Center.ofBraided V).obj x) J K) (a : C) :
    tensorμ u v w x ≫
        (gradedNatTransHComp V (gradedNatTransVComp V kappa mu)
          (gradedNatTransVComp V lam nu)).app a =
      (gradedNatTransVComp V (gradedNatTransHComp V kappa lam)
        (gradedNatTransHComp V mu nu)).app a := by
  let ka : u ⟶ (F.obj a ⟶[V] G.obj a) := kappa.app a
  let ma : w ⟶ (G.obj a ⟶[V] H.obj a) := mu.app a
  let lGa : v ⟶ (I.obj (G.obj a) ⟶[V] J.obj (G.obj a)) := lam.app (G.obj a)
  let lHa : v ⟶ (I.obj (H.obj a) ⟶[V] J.obj (H.obj a)) := lam.app (H.obj a)
  let nHa : x ⟶ (J.obj (H.obj a) ⟶[V] K.obj (H.obj a)) := nu.app (H.obj a)
  have hlam : (β_ v (G.obj a ⟶[V] H.obj a)).hom ≫ (I.map (G.obj a) (H.obj a) ⊗ₘ lHa) ≫
      eComp V (I.obj (G.obj a)) (I.obj (H.obj a)) (J.obj (H.obj a)) =
    (lGa ⊗ₘ J.map (G.obj a) (H.obj a)) ≫
      eComp V (I.obj (G.obj a)) (J.obj (G.obj a)) (J.obj (H.obj a)) :=
    lam.naturality (G.obj a) (H.obj a)
  have hfour : ∀ (p q r s t : E),
      (eComp V p q r ⊗ₘ eComp V r s t) ≫ eComp V p r t =
        (α_ (p ⟶[V] q) (q ⟶[V] r) ((r ⟶[V] s) ⊗ (s ⟶[V] t))).hom ≫
          ((p ⟶[V] q) ◁ (α_ (q ⟶[V] r) (r ⟶[V] s) (s ⟶[V] t)).inv) ≫
          ((p ⟶[V] q) ◁ (eComp V q r s ▷ (s ⟶[V] t))) ≫
          ((p ⟶[V] q) ◁ eComp V q s t) ≫ eComp V p q t := by
    intro p q r s t
    calc
      (eComp V p q r ⊗ₘ eComp V r s t) ≫ eComp V p r t
        = (eComp V p q r ▷ ((r ⟶[V] s) ⊗ (s ⟶[V] t))) ≫
          ((p ⟶[V] r) ◁ eComp V r s t) ≫ eComp V p r t := by
          rw [tensorHom_def, Category.assoc]
      _ = (eComp V p q r ▷ ((r ⟶[V] s) ⊗ (s ⟶[V] t))) ≫
          (α_ (p ⟶[V] r) (r ⟶[V] s) (s ⟶[V] t)).inv ≫
          (eComp V p r s ▷ (s ⟶[V] t)) ≫ eComp V p s t := by
          rw [← e_assoc V p r s t]
      _ = (α_ ((p ⟶[V] q) ⊗ (q ⟶[V] r)) (r ⟶[V] s) (s ⟶[V] t)).inv ≫
          (((eComp V p q r ▷ (r ⟶[V] s)) ≫ eComp V p r s) ▷ (s ⟶[V] t)) ≫
          eComp V p s t := by
          rw [associator_inv_naturality_left_assoc, comp_whiskerRight_assoc]
      _ = (α_ ((p ⟶[V] q) ⊗ (q ⟶[V] r)) (r ⟶[V] s) (s ⟶[V] t)).inv ≫
          ((α_ (p ⟶[V] q) (q ⟶[V] r) (r ⟶[V] s)).hom ▷ (s ⟶[V] t)) ≫
          (((p ⟶[V] q) ◁ eComp V q r s) ▷ (s ⟶[V] t)) ≫
          (eComp V p q s ▷ (s ⟶[V] t)) ≫ eComp V p s t := by
          rw [← e_assoc' V p q r s, comp_whiskerRight, comp_whiskerRight,
            Category.assoc, Category.assoc]
      _ = (α_ ((p ⟶[V] q) ⊗ (q ⟶[V] r)) (r ⟶[V] s) (s ⟶[V] t)).inv ≫
          ((α_ (p ⟶[V] q) (q ⟶[V] r) (r ⟶[V] s)).hom ▷ (s ⟶[V] t)) ≫
          (α_ (p ⟶[V] q) ((q ⟶[V] r) ⊗ (r ⟶[V] s)) (s ⟶[V] t)).hom ≫
          ((p ⟶[V] q) ◁ (eComp V q r s ▷ (s ⟶[V] t))) ≫
          ((p ⟶[V] q) ◁ eComp V q s t) ≫ eComp V p q t := by
          slice_lhs 4 5 => rw [← e_assoc' V p q s t]
          slice_lhs 3 4 => rw [associator_naturality_middle]
          simp only [Category.assoc]
      _ = _ := by
          have hp :
              (α_ ((p ⟶[V] q) ⊗ (q ⟶[V] r)) (r ⟶[V] s) (s ⟶[V] t)).inv ≫
                  ((α_ (p ⟶[V] q) (q ⟶[V] r) (r ⟶[V] s)).hom ▷ (s ⟶[V] t)) ≫
                  (α_ (p ⟶[V] q) ((q ⟶[V] r) ⊗ (r ⟶[V] s)) (s ⟶[V] t)).hom =
                (α_ (p ⟶[V] q) (q ⟶[V] r) ((r ⟶[V] s) ⊗ (s ⟶[V] t))).hom ≫
                  ((p ⟶[V] q) ◁ (α_ (q ⟶[V] r) (r ⟶[V] s) (s ⟶[V] t)).inv) := by
            monoidal_coherence
          slice_lhs 1 3 => exact hp
          simp only [Category.assoc]
  have hmidPush :
      ∀ {P P' Q Q' R : V} {S : V} (f : Q ⟶ Q') (g : P' ⟶ R),
        ((P ◁ f) ⊗ₘ (g ▷ S)) ≫
            (α_ P Q' (R ⊗ S)).hom ≫ (P ◁ (α_ Q' R S).inv) =
          (α_ P Q (P' ⊗ S)).hom ≫ (P ◁ (α_ Q P' S).inv) ≫ (P ◁ ((f ⊗ₘ g) ▷ S)) := by
    intro P P' Q Q' R S f g
    calc
      ((P ◁ f) ⊗ₘ (g ▷ S)) ≫ (α_ P Q' (R ⊗ S)).hom ≫ (P ◁ (α_ Q' R S).inv)
        = ((P ◁ f) ▷ (P' ⊗ S)) ≫ ((P ⊗ Q') ◁ (g ▷ S)) ≫ (α_ P Q' (R ⊗ S)).hom ≫
            (P ◁ (α_ Q' R S).inv) := by rw [tensorHom_def, Category.assoc]
      _ = ((P ◁ f) ▷ (P' ⊗ S)) ≫ (α_ P Q' (P' ⊗ S)).hom ≫
            (P ◁ (Q' ◁ (g ▷ S) ≫ (α_ Q' R S).inv)) := by
            rw [associator_naturality_right_assoc, MonoidalCategory.whiskerLeft_comp]
      _ = (α_ P Q (P' ⊗ S)).hom ≫
            (P ◁ (f ▷ (P' ⊗ S) ≫ (α_ Q' P' S).inv ≫ ((Q' ◁ g) ▷ S))) := by
            rw [associator_naturality_middle_assoc, associator_inv_naturality_middle,
              ← MonoidalCategory.whiskerLeft_comp]
      _ = (α_ P Q (P' ⊗ S)).hom ≫ (P ◁ (α_ Q P' S).inv) ≫ (P ◁ ((f ⊗ₘ g) ▷ S)) := by
            rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, ← tensorHom_def,
              MonoidalCategory.whiskerLeft_comp]
  let ka1 : u ⟶ (I.obj (F.obj a) ⟶[V] I.obj (G.obj a)) :=
    ka ≫ I.map (F.obj a) (G.obj a)
  let A := I.obj (F.obj a) ⟶[V] I.obj (G.obj a)
  let B := G.obj a ⟶[V] H.obj a
  let C' := J.obj (H.obj a) ⟶[V] K.obj (H.obj a)
  let IK_H := I.obj (H.obj a) ⟶[V] K.obj (H.obj a)
  change tensorμ u v w x ≫
      (((ka ⊗ₘ ma) ≫ eComp V (F.obj a) (G.obj a) (H.obj a) ⊗ₘ
          (lHa ⊗ₘ nHa) ≫ eComp V (I.obj (H.obj a)) (J.obj (H.obj a)) (K.obj (H.obj a))) ≫
        (I.map (F.obj a) (H.obj a) ▷ IK_H) ≫
        eComp V (I.obj (F.obj a)) (I.obj (H.obj a)) (K.obj (H.obj a))) =
    (((ka ⊗ₘ lGa) ≫
          (I.map (F.obj a) (G.obj a) ▷ (I.obj (G.obj a) ⟶[V] J.obj (G.obj a))) ≫
          eComp V (I.obj (F.obj a)) (I.obj (G.obj a)) (J.obj (G.obj a)) ⊗ₘ
        (ma ⊗ₘ nHa) ≫
          (J.map (G.obj a) (H.obj a) ▷ C') ≫
          eComp V (J.obj (G.obj a)) (J.obj (H.obj a)) (K.obj (H.obj a))) ≫
      eComp V (I.obj (F.obj a)) (J.obj (G.obj a)) (K.obj (H.obj a)))
  have hLside :
      tensorμ u v w x ≫
          (((ka ⊗ₘ ma) ≫ eComp V (F.obj a) (G.obj a) (H.obj a) ⊗ₘ
              (lHa ⊗ₘ nHa) ≫ eComp V (I.obj (H.obj a)) (J.obj (H.obj a)) (K.obj (H.obj a))) ≫
            (I.map (F.obj a) (H.obj a) ▷ IK_H) ≫
            eComp V (I.obj (F.obj a)) (I.obj (H.obj a)) (K.obj (H.obj a))) =
        ((ka1 ⊗ₘ 𝟙 v) ⊗ₘ (ma ⊗ₘ nHa)) ≫
          (α_ A v (B ⊗ C')).hom ≫ (A ◁ (α_ v B C').inv) ≫
          (A ◁ (((β_ v B).hom ≫ (I.map (G.obj a) (H.obj a) ⊗ₘ lHa) ≫
            eComp V (I.obj (G.obj a)) (I.obj (H.obj a)) (J.obj (H.obj a))) ▷ C')) ≫
          (A ◁ eComp V (I.obj (G.obj a)) (J.obj (H.obj a)) (K.obj (H.obj a))) ≫
          eComp V (I.obj (F.obj a)) (I.obj (G.obj a)) (K.obj (H.obj a)) := by
    have hcomp_L :
        ((ka ⊗ₘ ma) ≫ eComp V (F.obj a) (G.obj a) (H.obj a) ⊗ₘ
            (lHa ⊗ₘ nHa) ≫ eComp V (I.obj (H.obj a)) (J.obj (H.obj a)) (K.obj (H.obj a))) ≫
          (I.map (F.obj a) (H.obj a) ▷ IK_H) ≫
          eComp V (I.obj (F.obj a)) (I.obj (H.obj a)) (K.obj (H.obj a)) =
        ((ka1 ⊗ₘ ma) ⊗ₘ (lHa ⊗ₘ nHa)) ≫
          ((𝟙 A ⊗ₘ I.map (G.obj a) (H.obj a)) ⊗ₘ
            (𝟙 (I.obj (H.obj a) ⟶[V] J.obj (H.obj a)) ⊗ₘ 𝟙 C')) ≫
          (eComp V (I.obj (F.obj a)) (I.obj (G.obj a)) (I.obj (H.obj a)) ⊗ₘ
            eComp V (I.obj (H.obj a)) (J.obj (H.obj a)) (K.obj (H.obj a))) ≫
          eComp V (I.obj (F.obj a)) (I.obj (H.obj a)) (K.obj (H.obj a)) := by
      have hmid0 :
          (eComp V (F.obj a) (G.obj a) (H.obj a) ⊗ₘ
              eComp V (I.obj (H.obj a)) (J.obj (H.obj a)) (K.obj (H.obj a))) ≫
              (I.map (F.obj a) (H.obj a) ▷ IK_H) =
            ((I.map (F.obj a) (G.obj a) ⊗ₘ I.map (G.obj a) (H.obj a)) ⊗ₘ
              (𝟙 (I.obj (H.obj a) ⟶[V] J.obj (H.obj a)) ⊗ₘ 𝟙 C')) ≫
              (eComp V (I.obj (F.obj a)) (I.obj (G.obj a)) (I.obj (H.obj a)) ⊗ₘ
                eComp V (I.obj (H.obj a)) (J.obj (H.obj a)) (K.obj (H.obj a))) := by
        conv_rhs =>
          rw [tensorHom_comp_tensorHom, tensorHom_id, id_whiskerRight, Category.id_comp,
            ← EnrichedFunctor.map_comp, ← Category.comp_id
              (eComp V (I.obj (H.obj a)) (J.obj (H.obj a)) (K.obj (H.obj a))),
            ← tensorHom_comp_tensorHom, tensorHom_id]
      have hleft : (ka ⊗ₘ ma) ≫ (I.map (F.obj a) (G.obj a) ⊗ₘ I.map (G.obj a) (H.obj a)) =
          (ka1 ⊗ₘ ma) ≫ (𝟙 A ⊗ₘ I.map (G.obj a) (H.obj a)) := by
        rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
      rw [← tensorHom_comp_tensorHom_assoc (ka ⊗ₘ ma) (lHa ⊗ₘ nHa)
        (eComp V (F.obj a) (G.obj a) (H.obj a))
        (eComp V (I.obj (H.obj a)) (J.obj (H.obj a)) (K.obj (H.obj a)))]
      slice_lhs 2 3 => rw [hmid0]
      slice_lhs 1 2 =>
        rw [tensorHom_comp_tensorHom, hleft, ← Category.comp_id (lHa ⊗ₘ nHa),
          ← Category.id_comp (𝟙 (I.obj (H.obj a) ⟶[V] J.obj (H.obj a)) ⊗ₘ 𝟙 C'),
          ← tensorHom_comp_tensorHom]
      simp only [Category.assoc, Category.id_comp, Category.comp_id]
    rw [hcomp_L, hfour (I.obj (F.obj a)) (I.obj (G.obj a)) (I.obj (H.obj a))
      (J.obj (H.obj a)) (K.obj (H.obj a))]
    have hpre :
        tensorμ u v w x ≫ ((ka1 ⊗ₘ ma) ⊗ₘ (lHa ⊗ₘ nHa)) =
          ((ka1 ⊗ₘ 𝟙 v) ⊗ₘ (ma ⊗ₘ nHa)) ≫ tensorμ A v B C' ≫
            ((𝟙 A ⊗ₘ 𝟙 B) ⊗ₘ (lHa ⊗ₘ 𝟙 C')) := by
      rw [tensorμ_natural_assoc ka1 (𝟙 v) ma nHa, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id, Category.comp_id, Category.comp_id]
    rw [← Category.assoc, ← Category.assoc, hpre]
    simp only [Category.assoc]
    congr 1
    slice_lhs 2 3 =>
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id,
        id_tensorHom, tensorHom_id]
    have htm :
        tensorμ A v B C' =
          (α_ A v (B ⊗ C')).hom ≫ (A ◁ (α_ v B C').inv) ≫ (A ◁ ((β_ v B).hom ▷ C')) ≫
            (A ◁ (α_ B v C').hom) ≫ (α_ A B (v ⊗ C')).inv := rfl
    rw [htm]
    simp only [Category.assoc]
    congr 2
    have hm :
        A ◁ (α_ B v C').hom ≫ (α_ A B (v ⊗ C')).inv ≫
            ((A ◁ I.map (G.obj a) (H.obj a)) ⊗ₘ (lHa ▷ C')) ≫
            (α_ A (I.obj (G.obj a) ⟶[V] I.obj (H.obj a))
              ((I.obj (H.obj a) ⟶[V] J.obj (H.obj a)) ⊗ C')).hom ≫
            (A ◁ (α_ (I.obj (G.obj a) ⟶[V] I.obj (H.obj a))
              (I.obj (H.obj a) ⟶[V] J.obj (H.obj a)) C').inv) =
          A ◁ ((I.map (G.obj a) (H.obj a) ⊗ₘ lHa) ▷ C') := by
      rw [hmidPush (P := A) (P' := v) (Q := B)
          (R := I.obj (H.obj a) ⟶[V] J.obj (H.obj a)) (S := C')
          (I.map (G.obj a) (H.obj a)) lHa,
        Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
    slice_lhs 2 6 => exact hm
    slice_lhs 2 3 =>
      rw [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight]
    slice_lhs 1 2 =>
      rw [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight]
    simp only [Category.assoc]
    rfl
  have hRside :
      (((ka ⊗ₘ lGa) ≫
            (I.map (F.obj a) (G.obj a) ▷ (I.obj (G.obj a) ⟶[V] J.obj (G.obj a))) ≫
            eComp V (I.obj (F.obj a)) (I.obj (G.obj a)) (J.obj (G.obj a)) ⊗ₘ
          (ma ⊗ₘ nHa) ≫
            (J.map (G.obj a) (H.obj a) ▷ C') ≫
            eComp V (J.obj (G.obj a)) (J.obj (H.obj a)) (K.obj (H.obj a))) ≫
        eComp V (I.obj (F.obj a)) (J.obj (G.obj a)) (K.obj (H.obj a))) =
        ((ka1 ⊗ₘ 𝟙 v) ⊗ₘ (ma ⊗ₘ nHa)) ≫
          (α_ A v (B ⊗ C')).hom ≫ (A ◁ (α_ v B C').inv) ≫
          (A ◁ (((lGa ⊗ₘ J.map (G.obj a) (H.obj a)) ≫
            eComp V (I.obj (G.obj a)) (J.obj (G.obj a)) (J.obj (H.obj a))) ▷ C')) ≫
          (A ◁ eComp V (I.obj (G.obj a)) (J.obj (H.obj a)) (K.obj (H.obj a))) ≫
          eComp V (I.obj (F.obj a)) (I.obj (G.obj a)) (K.obj (H.obj a)) := by
    have hcomp_R :
        ((ka ⊗ₘ lGa) ≫
            (I.map (F.obj a) (G.obj a) ▷ (I.obj (G.obj a) ⟶[V] J.obj (G.obj a))) ≫
            eComp V (I.obj (F.obj a)) (I.obj (G.obj a)) (J.obj (G.obj a)) ⊗ₘ
          (ma ⊗ₘ nHa) ≫
            (J.map (G.obj a) (H.obj a) ▷ C') ≫
            eComp V (J.obj (G.obj a)) (J.obj (H.obj a)) (K.obj (H.obj a))) ≫
          eComp V (I.obj (F.obj a)) (J.obj (G.obj a)) (K.obj (H.obj a)) =
        ((ka1 ⊗ₘ 𝟙 v) ⊗ₘ (ma ⊗ₘ nHa)) ≫
          ((A ◁ lGa) ⊗ₘ (J.map (G.obj a) (H.obj a) ▷ C')) ≫
          (eComp V (I.obj (F.obj a)) (I.obj (G.obj a)) (J.obj (G.obj a)) ⊗ₘ
            eComp V (J.obj (G.obj a)) (J.obj (H.obj a)) (K.obj (H.obj a))) ≫
          eComp V (I.obj (F.obj a)) (J.obj (G.obj a)) (K.obj (H.obj a)) := by
      have h1 : (ka ⊗ₘ lGa) ≫
          (I.map (F.obj a) (G.obj a) ▷ (I.obj (G.obj a) ⟶[V] J.obj (G.obj a))) =
          (ka1 ⊗ₘ 𝟙 v) ≫ (A ◁ lGa) := by
        rw [← tensorHom_id (I.map (F.obj a) (G.obj a)), tensorHom_comp_tensorHom,
          Category.comp_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
          Category.id_comp]
      rw [← Category.assoc (ka ⊗ₘ lGa), h1, ← Category.assoc (ma ⊗ₘ nHa),
        Category.assoc (ka1 ⊗ₘ 𝟙 v), Category.assoc (ma ⊗ₘ nHa),
        ← tensorHom_comp_tensorHom (ka1 ⊗ₘ 𝟙 v) (ma ⊗ₘ nHa), Category.assoc,
        ← tensorHom_comp_tensorHom_assoc (A ◁ lGa) (J.map (G.obj a) (H.obj a) ▷ C')]
    rw [hcomp_R, hfour (I.obj (F.obj a)) (I.obj (G.obj a)) (J.obj (G.obj a))
      (J.obj (H.obj a)) (K.obj (H.obj a))]
    congr 1
    slice_lhs 1 3 =>
      rw [hmidPush (P := A) (P' := B) (Q := v)
        (R := J.obj (G.obj a) ⟶[V] J.obj (H.obj a)) (S := C')
        lGa (J.map (G.obj a) (H.obj a))]
    slice_lhs 3 4 =>
      rw [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight]
    simp only [Category.assoc]
    rfl
  rw [hLside, hRside, hlam]

/-- Presheaf-level statement of the braided interchange law for vertical and horizontal composition
of graded natural transformations. -/
theorem gradedNatTrans_braided_interchange_yoneda {u v w x : V}
    {F G H : EnrichedFunctor V C D}
    {I J K : EnrichedFunctor V D E}
    (kappa : GradedNatTrans ((Center.ofBraided V).obj u) F G)
    (mu : GradedNatTrans ((Center.ofBraided V).obj w) G H)
    (lam : GradedNatTrans ((Center.ofBraided V).obj v) I J)
    (nu : GradedNatTrans ((Center.ofBraided V).obj x) J K) :
    (enrichedNatTransYoneda (F.comp V I) (H.comp V K)).map (Opposite.op (tensorμ u v w x))
        (gradedNatTransHComp V (gradedNatTransVComp V kappa mu)
          (gradedNatTransVComp V lam nu)) =
      gradedNatTransVComp V (gradedNatTransHComp V kappa lam)
        (gradedNatTransHComp V mu nu) := by
  apply GradedNatTrans.ext
  funext a
  exact gradedNatTrans_braided_interchange V kappa mu lam nu a

end BraidedGraded

end GradedNatTrans

end Papers.arxiv_1701_00567
