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
public import Papers.arxiv_1701_00567.EnrichingFromOplax
public import Papers.arxiv_1701_00567.EnrichingFromOplaxMonoidal
public import Papers.arxiv_1701_00567.OplaxBraidedLift

/-!
# Section 6.5: Equivalence $\mathcal{T} \dslash \mathcal{F}^{\mathcal{V}} \simeq \mathcal{T}$

Formalizes Section 6.5 (Definition 6.11, Equation (6.2), Proposition 6.12, and
Equation (6.3), `enriched.tex:3204-3365`) of Morrison and Penneys (`arXiv:1701.00567v1`)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1701_00567.instIsIsoForgetF_η`: invertibility of `η (forgetF FZ)` from
  `[IsIso (Functor.OplaxMonoidal.η FZ)]`.
- `Papers.arxiv_1701_00567.quotFromT` and
  `Papers.arxiv_1701_00567.instMonoidalQuotFromT`: the inverse strong monoidal functor
  $G^{-1} : \mathcal{T} \to \mathcal{T} \dslash \mathcal{F}^{\mathcal{V}}$ (defined without
  assuming `[IsIso (Functor.OplaxMonoidal.η FZ)]`).
- `Papers.arxiv_1701_00567.quotToT`, `Papers.arxiv_1701_00567.instMonoidalQuotToT`,
  `Papers.arxiv_1701_00567.quotForgetEquiv`, and
  `Papers.arxiv_1701_00567.instIsMonoidalQuotForgetEquiv`: the monoidal equivalence
  $G : \mathcal{T} \dslash \mathcal{F}^{\mathcal{V}} \simeq \mathcal{T}$
  (Proposition 6.12, Equation (6.2)).
- `Papers.arxiv_1701_00567.postCompHom_ofTHom` and
  `Papers.arxiv_1701_00567.traceFunctor_map_eq`: compatibility of post-composition and the
  categorified trace functor with `quotRightHom` and `quotToT`.
- `Papers.arxiv_1701_00567.quotLeftAdjoint`,
  `Papers.arxiv_1701_00567.quotTraceAdjunction`, and
  `Papers.arxiv_1701_00567.instIsMonoidalQuotTraceAdjunction`: the composite monoidal adjunction
  `quotLeftAdjoint adj ⊣ traceFunctor V (QuotCat adj)` (Equation (6.3)), together with
  comparison lemmas for `homAdjunction` and `oplaxCenterLift`.

## Source correspondence

- `enriched.tex`, Section 6.5 (Definition 6.11–Proposition 6.12,
  `lines 3204–3365`, `arXiv:1701.00567v1`).

## Formalization notes

In Proposition 6.12 (`enriched.tex:3241-3351`), the paper omits the unitality assumption
`[IsIso (Functor.OplaxMonoidal.η FZ)]`. While `quotFromT` (`G⁻¹`) and `postCompHom_ofTHom` do not
need it, `quotToT` (`G`), `quotForgetEquiv`, and `quotTraceAdjunction` genuinely require
`[IsIso (Functor.OplaxMonoidal.η FZ)]` (see `Papers/arxiv-1701.00567/README.md`).
-/

public section

namespace Papers.arxiv_1701_00567

open CategoryTheory MonoidalCategory BraidedCategory

universe w w' v u₁

/-! ### 1. Functors `quotFromT`, `quotToT`, and Equivalence `quotForgetEquiv` -/

section QuotEquiv

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
variable {T : Type u₁} [Category.{w'} T] [MonoidalCategory T]
variable {R : T ⥤ V} {FZ : V ⥤ RevCenter T}

/-- Invertibility of `η FZ` transfers to `η (forgetF FZ)`. -/
instance instIsIsoForgetF_η [FZ.OplaxMonoidal] [IsIso (Functor.OplaxMonoidal.η FZ)] :
    IsIso (Functor.OplaxMonoidal.η (forgetF FZ)) := by
  rw [forgetF_η, ← RevCenter.forget_map]
  exact (RevCenter.forget T).map_isIso _

variable [RigidCategory T] [FZ.OplaxMonoidal]

/-- Inverse functor $G^{-1} : \mathcal{T} \to \mathcal{T} \dslash \mathcal{F}^{\mathcal{V}}$
(`enriched.tex:3353`), defined via `ofTHom` without assuming
`[IsIso (Functor.OplaxMonoidal.η FZ)]`. -/
@[expose] noncomputable def quotFromT (adj : forgetF FZ ⊣ R) :
    T ⥤ ForgetEnrichment V (QuotCat adj) where
  obj c := ForgetEnrichment.of V (QuotCat.of c)
  map f := ForgetEnrichment.homOf V (ofTHom adj (a := QuotCat.of _) (b := QuotCat.of _) f)
  map_id _ := by rw [ofTHom_id, ForgetEnrichment.homOf_eId]
  map_comp _ _ := by rw [ofTHom_comp, unitComp_def, ForgetEnrichment.homOf_comp]

@[simp]
theorem quotFromT_obj (adj : forgetF FZ ⊣ R) (c : T) :
    (quotFromT adj).obj c = ForgetEnrichment.of V (QuotCat.of c) := rfl

@[simp]
theorem quotFromT_map (adj : forgetF FZ ⊣ R) {a b : T} (f : a ⟶ b) :
    (quotFromT adj).map f =
      ForgetEnrichment.homOf V (ofTHom adj (a := QuotCat.of a) (b := QuotCat.of b) f) := rfl

/-- Left adjoint $\mathcal{F}' = \mathcal{F} \circ G^{-1} : \mathcal{V} \to
\mathcal{T} \dslash \mathcal{F}^{\mathcal{V}}$ (`enriched.tex:3354`). -/
@[expose] noncomputable def quotLeftAdjoint (adj : forgetF FZ ⊣ R) :
    V ⥤ ForgetEnrichment V (QuotCat adj) :=
  forgetF FZ ⋙ quotFromT adj

@[simp]
theorem quotLeftAdjoint_obj (adj : forgetF FZ ⊣ R) (v : V) :
    (quotLeftAdjoint adj).obj v = ForgetEnrichment.of V (QuotCat.of ((forgetF FZ).obj v)) := rfl

@[simp]
theorem quotLeftAdjoint_map (adj : forgetF FZ ⊣ R) {u v : V} (f : u ⟶ v) :
    (quotLeftAdjoint adj).map f =
      ForgetEnrichment.homOf V (ofTHom adj (a := QuotCat.of _) (b := QuotCat.of _)
        ((forgetF FZ).map f)) := rfl

/-- Post-composition by `ofTHom adj g` in `QuotCat adj` agrees with
`(quotRightHom R a₀).map g` (`enriched.tex:3230-3238`), without assuming `IsIso η`. -/
theorem postCompHom_ofTHom (adj : forgetF FZ ⊣ R) (a₀ : QuotCat adj) {x₀ y₀ : QuotCat adj}
    (g : x₀.to ⟶ y₀.to) :
    postCompHom V a₀ (ofTHom adj g) = (quotRightHom R a₀).map g := by
  apply quotHom_ext_of_mate adj a₀ y₀
  let u : V := (a₀ ⟶[V] x₀)
  have hrhs : (a₀.to ◁ (forgetF FZ).map ((quotRightHom R a₀).map g)) ≫ quotEvalMor adj a₀ y₀ =
      quotEvalMor adj a₀ x₀ ≫ g := by
    rw [← quotAdj_homEquiv_symm_eq, ← Category.id_comp ((quotRightHom R a₀).map g),
      ← quotAdj_homEquiv_quotEvalMor adj a₀ x₀, ← quotAdj_homEquiv_comp]
    exact ((quotAdj adj a₀).homEquiv u y₀.to).symm_apply_apply _
  refine Eq.trans ?_ hrhs.symm
  rw [postCompHom_def, QuotCat.eComp_def, CategoryTheory.Functor.map_comp,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, CategoryTheory.Functor.map_comp,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, quotComp_eval]
  let v : V := (quotRightHom R a₀).obj x₀.to
  let w : V := (quotRightHom R x₀).obj y₀.to
  let g' : 𝟙_ V ⟶ w := ofTHom adj g
  change (a₀.to ◁ (forgetF FZ).map (ρ_ v).inv) ≫ (a₀.to ◁ (forgetF FZ).map (v ◁ g')) ≫
      (a₀.to ◁ Functor.OplaxMonoidal.δ (forgetF FZ) v w) ≫
      (α_ a₀.to ((forgetF FZ).obj v) ((forgetF FZ).obj w)).inv ≫
      (quotEvalMor adj a₀ x₀ ▷ (forgetF FZ).obj w) ≫ quotEvalMor adj x₀ y₀ =
    quotEvalMor adj a₀ x₀ ≫ g
  slice_lhs 2 3 =>
    rw [← MonoidalCategory.whiskerLeft_comp, ← Functor.OplaxMonoidal.δ_natural_right,
      MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  slice_lhs 3 4 => rw [associator_inv_naturality_right]
  slice_lhs 4 5 => rw [whisker_exchange]
  simp only [Category.assoc]
  have hev : (x₀.to ◁ (forgetF FZ).map g') ≫ quotEvalMor adj x₀ y₀ =
      (x₀.to ◁ Functor.OplaxMonoidal.η (forgetF FZ)) ≫ (ρ_ x₀.to).hom ≫ g :=
    ofTHom_eval adj g
  slice_lhs 5 6 => rw [hev]
  slice_lhs 4 5 => rw [← whisker_exchange]
  slice_lhs 5 6 => rw [rightUnitor_naturality]
  simp only [Category.assoc]
  slice_lhs 3 4 => rw [← associator_inv_naturality_right]
  slice_lhs 1 3 =>
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← Functor.OplaxMonoidal.right_unitality]
  have htri : (a₀.to ◁ (ρ_ ((forgetF FZ).obj v)).inv) ≫
      (α_ a₀.to ((forgetF FZ).obj v) (𝟙_ T)).inv ≫
      (ρ_ (a₀.to ⊗ (forgetF FZ).obj v)).hom = 𝟙 (a₀.to ⊗ (forgetF FZ).obj v) := by
    monoidal
  slice_lhs 1 3 => rw [htri]
  simp only [Category.id_comp]

section WithIsoEta

variable [IsIso (Functor.OplaxMonoidal.η FZ)]

/-- Forward functor $G : \mathcal{T} \dslash \mathcal{F}^{\mathcal{V}} \to \mathcal{T}$
(`enriched.tex:3208-3238`), defined on morphisms as the mate of `ForgetEnrichment.homTo V f`
and requiring `[IsIso (Functor.OplaxMonoidal.η FZ)]`. -/
@[expose] noncomputable def quotToT (adj : forgetF FZ ⊣ R) :
    ForgetEnrichment V (QuotCat adj) ⥤ T where
  obj a := (ForgetEnrichment.to V a).to
  map {a b} f :=
    let a₀ := ForgetEnrichment.to V a
    let b₀ := ForgetEnrichment.to V b
    (ρ_ a₀.to).inv ≫ (a₀.to ◁ inv (Functor.OplaxMonoidal.η (forgetF FZ))) ≫
      (a₀.to ◁ (forgetF FZ).map (ForgetEnrichment.homTo V f)) ≫ quotEvalMor adj a₀ b₀
  map_id a := by
    dsimp only
    rw [ForgetEnrichment.homTo_id, ← ofTHom_id adj (ForgetEnrichment.to V a), ofTHom_eval]
    simp only [← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id, Iso.inv_hom_id]
  map_comp {a b c} f g := by
    dsimp only
    have hfrom : ∀ {x y : ForgetEnrichment V (QuotCat adj)} (m : x ⟶ y),
        ofTHom adj (a := ForgetEnrichment.to V x) (b := ForgetEnrichment.to V y)
          ((ρ_ (ForgetEnrichment.to V x).to).inv ≫
            ((ForgetEnrichment.to V x).to ◁ inv (Functor.OplaxMonoidal.η (forgetF FZ))) ≫
            ((ForgetEnrichment.to V x).to ◁ (forgetF FZ).map (ForgetEnrichment.homTo V m)) ≫
            quotEvalMor adj (ForgetEnrichment.to V x) (ForgetEnrichment.to V y)) =
          ForgetEnrichment.homTo V m := by
      intro x y m
      apply quotHom_ext_of_mate adj (ForgetEnrichment.to V x) (ForgetEnrichment.to V y)
      rw [ofTHom_eval]
      simp only [Iso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        IsIso.hom_inv_id_assoc]
    have hto : ∀ {x₀ y₀ : QuotCat adj} (k : x₀.to ⟶ y₀.to),
        (ρ_ x₀.to).inv ≫ (x₀.to ◁ inv (Functor.OplaxMonoidal.η (forgetF FZ))) ≫
          (x₀.to ◁ (forgetF FZ).map (ofTHom adj k)) ≫ quotEvalMor adj x₀ y₀ = k := by
      intro x₀ y₀ k
      rw [ofTHom_eval]
      simp only [← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id_assoc]
    rw [ForgetEnrichment.homTo_comp, Category.assoc, ← unitComp_def]
    conv_lhs =>
      rw [← hfrom f, ← hfrom g, ← ofTHom_comp]
    exact hto _

@[simp] theorem quotToT_obj (adj : forgetF FZ ⊣ R) (a : ForgetEnrichment V (QuotCat adj)) :
    (quotToT adj).obj a = (ForgetEnrichment.to V a).to := rfl

@[simp] theorem quotToT_map (adj : forgetF FZ ⊣ R) {a b : ForgetEnrichment V (QuotCat adj)}
    (f : a ⟶ b) :
    (quotToT adj).map f = (ρ_ (ForgetEnrichment.to V a).to).inv ≫
      ((ForgetEnrichment.to V a).to ◁ inv (Functor.OplaxMonoidal.η (forgetF FZ))) ≫
      ((ForgetEnrichment.to V a).to ◁ (forgetF FZ).map (ForgetEnrichment.homTo V f)) ≫
      quotEvalMor adj (ForgetEnrichment.to V a) (ForgetEnrichment.to V b) := rfl

/-- Left inverse cancellation: `quotToT adj` cancels `ForgetEnrichment.homOf V ∘ ofTHom adj`. -/
theorem quotToT_map_homOf_ofTHom (adj : forgetF FZ ⊣ R) {a₀ b₀ : QuotCat adj}
    (g : a₀.to ⟶ b₀.to) :
    (quotToT adj).map (ForgetEnrichment.homOf V (ofTHom adj g)) = g := by
  rw [quotToT_map]
  change (ρ_ a₀.to).inv ≫ (a₀.to ◁ inv (Functor.OplaxMonoidal.η (forgetF FZ))) ≫
      (a₀.to ◁ (forgetF FZ).map (ofTHom adj g)) ≫ quotEvalMor adj a₀ b₀ = g
  rw [ofTHom_eval]; simp only [← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id_assoc]

/-- `ofTHom adj` applied to `(quotToT adj).map f` recovers `ForgetEnrichment.homTo V f`. -/
theorem ofTHom_quotToT_map (adj : forgetF FZ ⊣ R) {a b : ForgetEnrichment V (QuotCat adj)}
    (f : a ⟶ b) :
    ofTHom adj (a := ForgetEnrichment.to V a) (b := ForgetEnrichment.to V b) ((quotToT adj).map f) =
      ForgetEnrichment.homTo V f := by
  apply quotHom_ext_of_mate adj (ForgetEnrichment.to V a) (ForgetEnrichment.to V b)
  have hev : ((ForgetEnrichment.to V a).to ◁
        (forgetF FZ).map (ofTHom adj (a := ForgetEnrichment.to V a)
          (b := ForgetEnrichment.to V b) ((quotToT adj).map f))) ≫
        quotEvalMor adj (ForgetEnrichment.to V a) (ForgetEnrichment.to V b) =
      ((ForgetEnrichment.to V a).to ◁ Functor.OplaxMonoidal.η (forgetF FZ)) ≫
        (ρ_ (ForgetEnrichment.to V a).to).hom ≫ (quotToT adj).map f :=
    ofTHom_eval adj ((quotToT adj).map f)
  have hmap : ((ForgetEnrichment.to V a).to ◁ Functor.OplaxMonoidal.η (forgetF FZ)) ≫
        (ρ_ (ForgetEnrichment.to V a).to).hom ≫ (quotToT adj).map f =
      ((ForgetEnrichment.to V a).to ◁ Functor.OplaxMonoidal.η (forgetF FZ)) ≫
        (ρ_ (ForgetEnrichment.to V a).to).hom ≫ (ρ_ (ForgetEnrichment.to V a).to).inv ≫
        ((ForgetEnrichment.to V a).to ◁ inv (Functor.OplaxMonoidal.η (forgetF FZ))) ≫
        ((ForgetEnrichment.to V a).to ◁ (forgetF FZ).map (ForgetEnrichment.homTo V f)) ≫
        quotEvalMor adj (ForgetEnrichment.to V a) (ForgetEnrichment.to V b) := rfl
  rw [hev, hmap, ← Category.assoc (ρ_ (ForgetEnrichment.to V a).to).hom, Iso.hom_inv_id,
    Category.id_comp, ← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Right inverse cancellation: `ForgetEnrichment.homOf V ∘ ofTHom adj` cancels `quotToT adj`. -/
theorem homOf_ofTHom_quotToT_map (adj : forgetF FZ ⊣ R) {a b : ForgetEnrichment V (QuotCat adj)}
    (f : a ⟶ b) :
    ForgetEnrichment.homOf V (ofTHom adj (a := ForgetEnrichment.to V a)
      (b := ForgetEnrichment.to V b) ((quotToT adj).map f)) = f := by
  rw [ofTHom_quotToT_map, ForgetEnrichment.homOf_homTo]

private lemma quotToT_map_quotFromT_map_raw (adj : forgetF FZ ⊣ R) {a b : T} (g : a ⟶ b) :
    (quotToT adj).map ((quotFromT adj).map g) = g := by
  have h : (quotToT adj).map ((quotFromT adj).map g) =
      (ρ_ a).inv ≫ (a ◁ inv (Functor.OplaxMonoidal.η (forgetF FZ))) ≫
        (a ◁ (forgetF FZ).map (ofTHom adj (a := QuotCat.of a) (b := QuotCat.of b) g)) ≫
        quotEvalMor adj (QuotCat.of a) (QuotCat.of b) := rfl
  rw [h, ofTHom_eval]; simp only [← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id_assoc]; rfl

private lemma quotFromT_map_quotToT_map_raw (adj : forgetF FZ ⊣ R)
    {X Y : ForgetEnrichment V (QuotCat adj)} (f : X ⟶ Y) :
    (quotFromT adj).map ((quotToT adj).map f) = f := by
  have h : (quotFromT adj).map ((quotToT adj).map f) =
      ForgetEnrichment.homOf V (ofTHom adj (a := ForgetEnrichment.to V X)
        (b := ForgetEnrichment.to V Y) ((quotToT adj).map f)) := rfl
  rw [h, ofTHom_quotToT_map, ForgetEnrichment.homOf_homTo]

@[simp] theorem quotToT_comp_quotFromT (adj : forgetF FZ ⊣ R) :
    quotToT adj ⋙ quotFromT adj = 𝟭 (ForgetEnrichment V (QuotCat adj)) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ by
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map]
    rw [quotFromT_map_quotToT_map_raw]; change f = 𝟙 X ≫ f ≫ 𝟙 Y; simp

@[simp] theorem quotFromT_comp_quotToT (adj : forgetF FZ ⊣ R) :
    quotFromT adj ⋙ quotToT adj = 𝟭 T :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b g ↦ by
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map]
    rw [quotToT_map_quotFromT_map_raw]; change g = 𝟙 a ≫ g ≫ 𝟙 b; simp

/-- `quotToT adj` is full (Equation (6.2), `enriched.tex:3231-3238`). -/
noncomputable instance instFullQuotToT (adj : forgetF FZ ⊣ R) : (quotToT adj).Full where
  map_surjective g := ⟨(quotFromT adj).map g, quotToT_map_quotFromT_map_raw adj g⟩

/-- `quotToT adj` is faithful (Equation (6.2), `enriched.tex:3231-3238`). -/
instance instFaithfulQuotToT (adj : forgetF FZ ⊣ R) : (quotToT adj).Faithful where
  map_injective {a b f₁ f₂} h := by
    rw [← homOf_ofTHom_quotToT_map adj f₁, ← homOf_ofTHom_quotToT_map adj f₂, h]

/-- `quotToT adj` is essentially surjective (identity on underlying objects). -/
instance instEssSurjQuotToT (adj : forgetF FZ ⊣ R) : (quotToT adj).EssSurj where
  mem_essImage c := ⟨(quotFromT adj).obj c, ⟨Iso.refl c⟩⟩

/-- `quotToT adj` is an equivalence of categories (Proposition 6.12). -/
noncomputable instance instIsEquivalenceQuotToT (adj : forgetF FZ ⊣ R) :
    (quotToT adj).IsEquivalence where

theorem quotToT_comp_quotFromT_obj (adj : forgetF FZ ⊣ R)
    (X : ForgetEnrichment V (QuotCat adj)) : (quotToT adj ⋙ quotFromT adj).obj X = X := rfl

theorem quotFromT_comp_quotToT_obj (adj : forgetF FZ ⊣ R) (c : T) :
    (quotFromT adj ⋙ quotToT adj).obj c = c := rfl

/-- Equivalence of categories `ForgetEnrichment V (QuotCat adj) ≌ T` (Proposition 6.12,
`enriched.tex:3241-3289`). -/
@[expose] noncomputable def quotForgetEquiv (adj : forgetF FZ ⊣ R) :
    ForgetEnrichment V (QuotCat adj) ≌ T where
  functor := quotToT adj
  inverse := quotFromT adj
  unitIso := NatIso.ofComponents
    (fun X ↦ eqToIso (quotToT_comp_quotFromT_obj adj X).symm) fun {X Y} f ↦ by
      have hnat : (quotFromT adj).map ((quotToT adj).map f) =
          eqToHom (quotToT_comp_quotFromT_obj adj X) ≫ f ≫
            eqToHom (quotToT_comp_quotFromT_obj adj Y).symm := by
        rw [quotFromT_map_quotToT_map_raw]; change f = 𝟙 X ≫ f ≫ 𝟙 Y; simp
      dsimp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map, eqToIso.hom]
      rw [hnat]; simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  counitIso := NatIso.ofComponents
    (fun c ↦ eqToIso (quotFromT_comp_quotToT_obj adj c)) fun {a b} g ↦ by
      have hnat : (quotToT adj).map ((quotFromT adj).map g) =
          eqToHom (quotFromT_comp_quotToT_obj adj a) ≫ g ≫
            eqToHom (quotFromT_comp_quotToT_obj adj b).symm := by
        rw [quotToT_map_quotFromT_map_raw]; change g = 𝟙 a ≫ g ≫ 𝟙 b; simp
      dsimp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map, eqToIso.hom]
      rw [hnat]; simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  functor_unitIso_comp X := by
    dsimp only [NatIso.ofComponents_hom_app, eqToIso.hom]
    have hm : (quotToT adj).map (eqToHom (quotToT_comp_quotFromT_obj adj X).symm) =
        eqToHom (congrArg (quotToT adj).obj (quotToT_comp_quotFromT_obj adj X).symm) := by
      have h : (quotToT adj).map (eqToHom (quotToT_comp_quotFromT_obj adj X).symm) =
          𝟙 ((quotToT adj).obj X) := by
        change (quotToT adj).map (𝟙 X) = 𝟙 ((quotToT adj).obj X)
        exact CategoryTheory.Functor.map_id (quotToT adj) X
      rw [h]; rfl
    rw [hm, eqToHom_trans, eqToHom_refl]

@[simp] theorem quotForgetEquiv_functor (adj : forgetF FZ ⊣ R) :
    (quotForgetEquiv adj).functor = quotToT adj := rfl

@[simp] theorem quotForgetEquiv_inverse (adj : forgetF FZ ⊣ R) :
    (quotForgetEquiv adj).inverse = quotFromT adj := rfl

@[simp] theorem quotForgetEquiv_unitIso_hom_app (adj : forgetF FZ ⊣ R)
    (X : ForgetEnrichment V (QuotCat adj)) :
    (quotForgetEquiv adj).unitIso.hom.app X =
      eqToHom (quotToT_comp_quotFromT_obj adj X).symm := rfl

@[simp] theorem quotForgetEquiv_unitIso_inv_app (adj : forgetF FZ ⊣ R)
    (X : ForgetEnrichment V (QuotCat adj)) :
    (quotForgetEquiv adj).unitIso.inv.app X =
      eqToHom (quotToT_comp_quotFromT_obj adj X) := rfl

@[simp] theorem quotForgetEquiv_counitIso_hom_app (adj : forgetF FZ ⊣ R) (c : T) :
    (quotForgetEquiv adj).counitIso.hom.app c =
      eqToHom (quotFromT_comp_quotToT_obj adj c) := rfl

@[simp] theorem quotForgetEquiv_counitIso_inv_app (adj : forgetF FZ ⊣ R) (c : T) :
    (quotForgetEquiv adj).counitIso.inv.app c =
      eqToHom (quotFromT_comp_quotToT_obj adj c).symm := rfl

@[simp] theorem quotForgetEquiv_unit_app (adj : forgetF FZ ⊣ R)
    (X : ForgetEnrichment V (QuotCat adj)) :
    (quotForgetEquiv adj).unit.app X =
      eqToHom (quotToT_comp_quotFromT_obj adj X).symm := rfl

@[simp] theorem quotForgetEquiv_counit_app (adj : forgetF FZ ⊣ R) (c : T) :
    (quotForgetEquiv adj).counit.app c =
      eqToHom (quotFromT_comp_quotToT_obj adj c) := rfl

private lemma quotToT_map_eqToHom (adj : forgetF FZ ⊣ R)
    {X Y : ForgetEnrichment V (QuotCat adj)} (h : X = Y) :
    (quotToT adj).map (eqToHom h) = eqToHom (congrArg (quotToT adj).obj h) := by
  subst h; rw [eqToHom_refl, CategoryTheory.Functor.map_id, eqToHom_refl]

theorem quotLeftAdjoint_comp_quotToT_eq (adj : forgetF FZ ⊣ R) :
    quotLeftAdjoint adj ⋙ quotToT adj = forgetF FZ :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ g ↦ by
    dsimp only [Functor.comp_obj, Functor.comp_map, quotLeftAdjoint]
    rw [quotToT_map_quotFromT_map_raw]
    change (forgetF FZ).map g = 𝟙 _ ≫ (forgetF FZ).map g ≫ 𝟙 _; simp

end WithIsoEta

end QuotEquiv

/-! ### 2. Monoidal Equivalence and Composite Adjunction (6.3) -/

section MonoidalEquivAndCompositeAdjunction

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {T : Type u₁} [Category.{w'} T] [MonoidalCategory T] [IsStrictMonoidal T]
  [RigidCategory T]
variable {R : T ⥤ V} {FZ : V ⥤ RevCenter T} [FZ.OplaxMonoidal] [FZ.OplaxBraided]

theorem quotFromT_unit_eq (adj : forgetF FZ ⊣ R) :
    𝟙_ (ForgetEnrichment V (QuotCat adj)) = (quotFromT adj).obj (𝟙_ T) := rfl

theorem quotFromT_tensor_eq (adj : forgetF FZ ⊣ R) (X Y : T) :
    (quotFromT adj).obj X ⊗ (quotFromT adj).obj Y = (quotFromT adj).obj (X ⊗ Y) := rfl

omit [BraidedCategory V] [IsStrictMonoidal T] [FZ.OplaxBraided] in
private lemma quotFromT_map_eqToHom (adj : forgetF FZ ⊣ R) {a b : T} (h : a = b) :
    (quotFromT adj).map (eqToHom h) = eqToHom (congrArg (quotFromT adj).obj h) := by
  subst h; rw [eqToHom_refl, CategoryTheory.Functor.map_id, eqToHom_refl]

private lemma homOf_comp_eHomCast_quot (adj : forgetF FZ ⊣ R) {a a' b b' : QuotCat adj}
    (ha : a = a') (hb : b = b') (g : 𝟙_ V ⟶ (a ⟶[V] b)) :
    ForgetEnrichment.homOf V (g ≫ eHomCast V ha hb) =
      eqToHom (congrArg (ForgetEnrichment.of V) ha.symm) ≫ ForgetEnrichment.homOf V g ≫
        eqToHom (congrArg (ForgetEnrichment.of V) hb) := by
  subst ha hb; simp

private lemma quotFromT_whiskerLeft_ofTHom (adj : forgetF FZ ⊣ R) (X : T) {Y₁ Y₂ : T}
    (f : Y₁ ⟶ Y₂) :
    (quotFromT adj).obj X ◁ (quotFromT adj).map f =
      eqToHom (quotFromT_tensor_eq adj X Y₁) ≫ (quotFromT adj).map (X ◁ f) ≫
        eqToHom (quotFromT_tensor_eq adj X Y₂).symm := by
  have h1 : unitTensor V (ofTHom adj (a := QuotCat.of X) (b := QuotCat.of X) (𝟙 X))
        (ofTHom adj (a := QuotCat.of Y₁) (b := QuotCat.of Y₂) f) =
      ofTHom adj (a := QuotCat.of (X ⊗ Y₁)) (b := QuotCat.of (X ⊗ Y₂)) (𝟙 X ⊗ₘ f) ≫
        eHomCast V (quot_vTensor_eq adj (QuotCat.of X) (QuotCat.of Y₁)).symm
          (quot_vTensor_eq adj (QuotCat.of X) (QuotCat.of Y₂)).symm := by
    have h2 : unitTensor V (ofTHom adj (a := QuotCat.of X) (b := QuotCat.of X) (𝟙 X))
          (ofTHom adj (a := QuotCat.of Y₁) (b := QuotCat.of Y₂) f) ≫
          eHomCast V (rfl : vTensor V (QuotCat.of X) (QuotCat.of Y₁) = _)
            (rfl : vTensor V (QuotCat.of X) (QuotCat.of Y₂) = _) =
        ofTHom adj (a := QuotCat.of (X ⊗ Y₁)) (b := QuotCat.of (X ⊗ Y₂)) (𝟙 X ⊗ₘ f) ≫
          eHomCast V ((quot_vTensor_eq adj (QuotCat.of X) (QuotCat.of Y₁)).symm.trans rfl)
            ((quot_vTensor_eq adj (QuotCat.of X) (QuotCat.of Y₂)).symm.trans rfl) := by
      rw [← ofTHom_tensor]; rfl
    simpa only [eHomCast_rfl, Category.comp_id] using h2
  have hid : ofTHom adj (a := QuotCat.of X) (b := QuotCat.of X) (𝟙 X) =
      eId V (QuotCat.of X) := ofTHom_id adj (QuotCat.of X)
  have h3 : (quotFromT adj).obj X ◁ (quotFromT adj).map f =
      ForgetEnrichment.homOf V
        (unitTensor V (ofTHom adj (a := QuotCat.of X) (b := QuotCat.of X) (𝟙 X))
          (ofTHom adj (a := QuotCat.of Y₁) (b := QuotCat.of Y₂) f)) := by
    rw [hid]
    exact (homOf_eId_whiskerLeft (V := V) (QuotCat.of X)
      (ofTHom adj (a := QuotCat.of Y₁) (b := QuotCat.of Y₂) f)).symm
  rw [h3, congrArg (ForgetEnrichment.homOf V) h1, homOf_comp_eHomCast_quot, id_tensorHom]; rfl

private lemma quotFromT_whiskerRight_ofTHom (adj : forgetF FZ ⊣ R) {X₁ X₂ : T}
    (f : X₁ ⟶ X₂) (Y : T) :
    (quotFromT adj).map f ▷ (quotFromT adj).obj Y =
      eqToHom (quotFromT_tensor_eq adj X₁ Y) ≫ (quotFromT adj).map (f ▷ Y) ≫
        eqToHom (quotFromT_tensor_eq adj X₂ Y).symm := by
  have h1 : unitTensor V (ofTHom adj (a := QuotCat.of X₁) (b := QuotCat.of X₂) f)
        (ofTHom adj (a := QuotCat.of Y) (b := QuotCat.of Y) (𝟙 Y)) =
      ofTHom adj (a := QuotCat.of (X₁ ⊗ Y)) (b := QuotCat.of (X₂ ⊗ Y)) (f ⊗ₘ 𝟙 Y) ≫
        eHomCast V (quot_vTensor_eq adj (QuotCat.of X₁) (QuotCat.of Y)).symm
          (quot_vTensor_eq adj (QuotCat.of X₂) (QuotCat.of Y)).symm := by
    have h2 : unitTensor V (ofTHom adj (a := QuotCat.of X₁) (b := QuotCat.of X₂) f)
          (ofTHom adj (a := QuotCat.of Y) (b := QuotCat.of Y) (𝟙 Y)) ≫
          eHomCast V (rfl : vTensor V (QuotCat.of X₁) (QuotCat.of Y) = _)
            (rfl : vTensor V (QuotCat.of X₂) (QuotCat.of Y) = _) =
        ofTHom adj (a := QuotCat.of (X₁ ⊗ Y)) (b := QuotCat.of (X₂ ⊗ Y)) (f ⊗ₘ 𝟙 Y) ≫
          eHomCast V ((quot_vTensor_eq adj (QuotCat.of X₁) (QuotCat.of Y)).symm.trans rfl)
            ((quot_vTensor_eq adj (QuotCat.of X₂) (QuotCat.of Y)).symm.trans rfl) := by
      rw [← ofTHom_tensor]; rfl
    simpa only [eHomCast_rfl, Category.comp_id] using h2
  have hid : ofTHom adj (a := QuotCat.of Y) (b := QuotCat.of Y) (𝟙 Y) =
      eId V (QuotCat.of Y) := ofTHom_id adj (QuotCat.of Y)
  have h3 : (quotFromT adj).map f ▷ (quotFromT adj).obj Y =
      ForgetEnrichment.homOf V
        (unitTensor V (ofTHom adj (a := QuotCat.of X₁) (b := QuotCat.of X₂) f)
          (ofTHom adj (a := QuotCat.of Y) (b := QuotCat.of Y) (𝟙 Y))) := by
    rw [hid]
    exact (homOf_whiskerRight_eId (V := V)
      (ofTHom adj (a := QuotCat.of X₁) (b := QuotCat.of X₂) f) (QuotCat.of Y)).symm
  rw [h3, congrArg (ForgetEnrichment.homOf V) h1, homOf_comp_eHomCast_quot, tensorHom_id]; rfl

omit [BraidedCategory V] [IsStrictMonoidal T] [RigidCategory T]
  [FZ.OplaxMonoidal] [FZ.OplaxBraided] in
private lemma eqToHom_whiskerRight {C : Type*} [Category C] [MonoidalCategory C]
    {A B : C} (h : A = B) (D : C) : eqToHom h ▷ D = eqToHom (congrArg (· ⊗ D) h) := by
  subst h; simp

omit [BraidedCategory V] [IsStrictMonoidal T] [RigidCategory T]
  [FZ.OplaxMonoidal] [FZ.OplaxBraided] in
private lemma eqToHom_whiskerLeft {C : Type*} [Category C] [MonoidalCategory C]
    (A : C) {B D : C} (h : B = D) : A ◁ eqToHom h = eqToHom (congrArg (A ⊗ ·) h) := by
  subst h; simp

/-- Strong monoidal structure on `quotFromT adj` with identity structure isomorphisms,
without assuming `[IsIso (Functor.OplaxMonoidal.η FZ)]`. -/
noncomputable instance instMonoidalQuotFromT (adj : forgetF FZ ⊣ R) :
    (quotFromT adj).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := eqToIso (quotFromT_unit_eq adj)
      μIso := fun X Y ↦ eqToIso (quotFromT_tensor_eq adj X Y)
      μIso_hom_natural_left := fun {X Y} f X' ↦ by
        dsimp only [eqToIso.hom]
        rw [quotFromT_whiskerRight_ofTHom, Category.assoc, Category.assoc, eqToHom_trans,
          eqToHom_refl, Category.comp_id]
      μIso_hom_natural_right := fun {Y Y'} X f ↦ by
        dsimp only [eqToIso.hom]
        rw [quotFromT_whiskerLeft_ofTHom, Category.assoc, Category.assoc, eqToHom_trans,
          eqToHom_refl, Category.comp_id]
      associativity := fun X Y Z ↦ by
        dsimp only [eqToIso.hom]
        rw [eqToHom_whiskerRight, eqToHom_whiskerLeft,
          IsStrictMonoidal.associator_hom_eq X Y Z,
          quotFromT_map_eqToHom, IsStrictMonoidal.associator_hom_eq]; simp only [eqToHom_trans]
      left_unitality := fun X ↦ by
        dsimp only [eqToIso.hom]
        rw [eqToHom_whiskerRight, IsStrictMonoidal.leftUnitor_hom_eq X, quotFromT_map_eqToHom,
          IsStrictMonoidal.leftUnitor_hom_eq]; simp only [eqToHom_trans]
      right_unitality := fun X ↦ by
        dsimp only [eqToIso.hom]
        rw [eqToHom_whiskerLeft, IsStrictMonoidal.rightUnitor_hom_eq X, quotFromT_map_eqToHom,
          IsStrictMonoidal.rightUnitor_hom_eq]; simp only [eqToHom_trans] }

@[simp] theorem quotFromT_ε (adj : forgetF FZ ⊣ R) :
    Functor.LaxMonoidal.ε (quotFromT adj) = eqToHom (quotFromT_unit_eq adj) := rfl

@[simp] theorem quotFromT_η (adj : forgetF FZ ⊣ R) :
    Functor.OplaxMonoidal.η (quotFromT adj) = eqToHom (quotFromT_unit_eq adj).symm := rfl

@[simp] theorem quotFromT_μ (adj : forgetF FZ ⊣ R) (X Y : T) :
    Functor.LaxMonoidal.μ (quotFromT adj) X Y = eqToHom (quotFromT_tensor_eq adj X Y) := rfl

@[simp] theorem quotFromT_δ (adj : forgetF FZ ⊣ R) (X Y : T) :
    Functor.OplaxMonoidal.δ (quotFromT adj) X Y = eqToHom (quotFromT_tensor_eq adj X Y).symm := rfl

/-- The oplax monoidal instance on `quotLeftAdjoint adj := forgetF FZ ⋙ quotFromT adj`. -/
noncomputable instance instOplaxMonoidalQuotLeftAdjoint (adj : forgetF FZ ⊣ R) :
    (quotLeftAdjoint adj).OplaxMonoidal :=
  inferInstanceAs ((forgetF FZ ⋙ quotFromT adj).OplaxMonoidal)

theorem quotLeftAdjoint_η (adj : forgetF FZ ⊣ R) :
    Functor.OplaxMonoidal.η (quotLeftAdjoint adj) =
      (quotFromT adj).map (Functor.OplaxMonoidal.η (forgetF FZ)) ≫
        eqToHom (quotFromT_unit_eq adj).symm :=
  Functor.OplaxMonoidal.comp_η (forgetF FZ) (quotFromT adj)

theorem quotLeftAdjoint_δ (adj : forgetF FZ ⊣ R) (u v : V) :
    Functor.OplaxMonoidal.δ (quotLeftAdjoint adj) u v =
      (quotFromT adj).map (Functor.OplaxMonoidal.δ (forgetF FZ) u v) ≫
        eqToHom (quotFromT_tensor_eq adj ((forgetF FZ).obj u) ((forgetF FZ).obj v)).symm :=
  Functor.OplaxMonoidal.comp_δ (forgetF FZ) (quotFromT adj) u v

private lemma eqToHom_tensorHom_quot {adj : forgetF FZ ⊣ R}
    {A A' B B' : ForgetEnrichment V (QuotCat adj)} (hA : A = A') (hB : B = B') :
    eqToHom hA ⊗ₘ eqToHom hB = eqToHom (congrArg₂ (· ⊗ ·) hA hB) := by
  subst hA hB; simp

private lemma quotEvalMor_eHomCast_dom (adj : forgetF FZ ⊣ R) {x x' y : QuotCat adj}
    (hx : x' = x) :
    (x.to ◁ (forgetF FZ).map (eHomCast V hx (rfl : y = y))) ≫ quotEvalMor adj x y =
      (eqToHom (congrArg QuotCat.to hx.symm) ▷ (forgetF FZ).obj (x' ⟶[V] y)) ≫
        quotEvalMor adj x' y := by
  subst hx; simp

omit [IsStrictMonoidal T] [RigidCategory T] in
private lemma quotHalfBraid_whisker_right_local {A B U V₀ V₁ : T}
    (h : B ⊗ U ⟶ U ⊗ B) (g : V₀ ⟶ V₁) :
    (α_ A B (U ⊗ V₀)).hom ≫ (A ◁ (α_ B U V₀).inv) ≫ (A ◁ (h ▷ V₀)) ≫
        (A ◁ (α_ U B V₀).hom) ≫ (α_ A U (B ⊗ V₀)).inv ≫ ((A ⊗ U) ◁ (B ◁ g)) =
      ((A ⊗ B) ◁ (U ◁ g)) ≫ (α_ A B (U ⊗ V₁)).hom ≫ (A ◁ (α_ B U V₁).inv) ≫
        (A ◁ (h ▷ V₁)) ≫ (A ◁ (α_ U B V₁).hom) ≫ (α_ A U (B ⊗ V₁)).inv := by
  slice_lhs 5 6 => rw [← associator_inv_naturality_right]
  slice_lhs 4 5 => rw [← MonoidalCategory.whiskerLeft_comp, ← associator_naturality_right,
    MonoidalCategory.whiskerLeft_comp]
  slice_lhs 3 4 => rw [← MonoidalCategory.whiskerLeft_comp, ← whisker_exchange,
    MonoidalCategory.whiskerLeft_comp]
  slice_lhs 2 3 => rw [← MonoidalCategory.whiskerLeft_comp, ← associator_inv_naturality_right,
    MonoidalCategory.whiskerLeft_comp]
  slice_lhs 1 2 => rw [← associator_naturality_right]
  simp only [Category.assoc]

omit [IsStrictMonoidal T] [RigidCategory T] in
private lemma quotHalfBraid_whisker_left_local {A B U₀ U₁ V₀ : T} {f : U₀ ⟶ U₁}
    (h₁ : B ⊗ U₀ ⟶ U₀ ⊗ B) (h₂ : B ⊗ U₁ ⟶ U₁ ⊗ B) (hf : (B ◁ f) ≫ h₂ = h₁ ≫ (f ▷ B)) :
    ((A ⊗ B) ◁ (f ▷ V₀)) ≫ (α_ A B (U₁ ⊗ V₀)).hom ≫ (A ◁ (α_ B U₁ V₀).inv) ≫
        (A ◁ (h₂ ▷ V₀)) ≫ (A ◁ (α_ U₁ B V₀).hom) ≫ (α_ A U₁ (B ⊗ V₀)).inv =
      (α_ A B (U₀ ⊗ V₀)).hom ≫ (A ◁ (α_ B U₀ V₀).inv) ≫ (A ◁ (h₁ ▷ V₀)) ≫
        (A ◁ (α_ U₀ B V₀).hom) ≫ (α_ A U₀ (B ⊗ V₀)).inv ≫ ((A ◁ f) ▷ (B ⊗ V₀)) := by
  slice_lhs 1 2 => rw [associator_naturality_right]
  slice_lhs 2 3 => rw [← MonoidalCategory.whiskerLeft_comp, associator_inv_naturality_middle,
    MonoidalCategory.whiskerLeft_comp]
  slice_lhs 3 4 => rw [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight, hf,
    comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  slice_lhs 4 5 => rw [← MonoidalCategory.whiskerLeft_comp, associator_naturality_left,
    MonoidalCategory.whiskerLeft_comp]
  slice_lhs 5 6 => rw [associator_inv_naturality_middle]

omit [BraidedCategory V] [IsStrictMonoidal T] [FZ.OplaxBraided] in
private lemma quotTensorHom_mate_tensorHom_local (adj : forgetF FZ ⊣ R)
    {a b c d : QuotCat adj} {u v : V} (f : u ⟶ (a ⟶[V] c)) (g : v ⟶ (b ⟶[V] d)) :
    ((a.to ⊗ b.to) ◁ (forgetF FZ).map ((f ⊗ₘ g) ≫ quotTensorHom adj a b c d)) ≫
        quotEvalMor adj (QuotCat.of (a.to ⊗ b.to)) (QuotCat.of (c.to ⊗ d.to)) =
      ((a.to ⊗ b.to) ◁ Functor.OplaxMonoidal.δ (forgetF FZ) u v) ≫
        (α_ a.to b.to ((forgetF FZ).obj u ⊗ (forgetF FZ).obj v)).hom ≫
        (a.to ◁ (α_ b.to ((forgetF FZ).obj u) ((forgetF FZ).obj v)).inv) ≫
        (a.to ◁ ((centerHalfBraiding FZ b.to u).hom ▷ (forgetF FZ).obj v)) ≫
        (a.to ◁ (α_ ((forgetF FZ).obj u) b.to ((forgetF FZ).obj v)).hom) ≫
        (α_ a.to ((forgetF FZ).obj u) (b.to ⊗ (forgetF FZ).obj v)).inv ≫
        (((a.to ◁ (forgetF FZ).map f) ≫ quotEvalMor adj a c) ⊗ₘ
          ((b.to ◁ (forgetF FZ).map g) ≫ quotEvalMor adj b d)) := by
  rw [CategoryTheory.Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    quotTensorHom_eval, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← Functor.OplaxMonoidal.δ_natural, MonoidalCategory.whiskerLeft_comp_assoc]
  congr 1
  rw [tensorHom_def ((forgetF FZ).map f) ((forgetF FZ).map g),
    MonoidalCategory.whiskerLeft_comp_assoc]
  slice_lhs 2 7 => rw [← quotHalfBraid_whisker_right_local]
  slice_lhs 1 6 =>
    rw [quotHalfBraid_whisker_left_local _ _ (centerHalfBraiding_natural_V FZ b.to f)]
  simp only [Category.assoc]
  congr 5
  rw [← tensorHom_def_assoc, tensorHom_comp_tensorHom]

section WithIsoEta

variable [IsIso (Functor.OplaxMonoidal.η FZ)]

theorem quotToT_unit_eq (adj : forgetF FZ ⊣ R) :
    𝟙_ T = (quotToT adj).obj (𝟙_ (ForgetEnrichment V (QuotCat adj))) := rfl

theorem quotToT_tensor_eq (adj : forgetF FZ ⊣ R) (X Y : ForgetEnrichment V (QuotCat adj)) :
    (quotToT adj).obj X ⊗ (quotToT adj).obj Y = (quotToT adj).obj (X ⊗ Y) := rfl

private lemma quotToT_whiskerLeft (adj : forgetF FZ ⊣ R)
    (X : ForgetEnrichment V (QuotCat adj)) {Y₁ Y₂ : ForgetEnrichment V (QuotCat adj)}
    (f : Y₁ ⟶ Y₂) :
    (quotToT adj).obj X ◁ (quotToT adj).map f =
      eqToHom (quotToT_tensor_eq adj X Y₁) ≫ (quotToT adj).map (X ◁ f) ≫
        eqToHom (quotToT_tensor_eq adj X Y₂).symm := by
  have h : (quotToT adj).map ((quotFromT adj).obj ((quotToT adj).obj X) ◁
        (quotFromT adj).map ((quotToT adj).map f)) =
      (quotToT adj).map
        (eqToHom (quotFromT_tensor_eq adj ((quotToT adj).obj X) ((quotToT adj).obj Y₁)) ≫
          (quotFromT adj).map ((quotToT adj).obj X ◁ (quotToT adj).map f) ≫
          eqToHom (quotFromT_tensor_eq adj ((quotToT adj).obj X)
            ((quotToT adj).obj Y₂)).symm) :=
    congrArg (quotToT adj).map
      (quotFromT_whiskerLeft_ofTHom adj ((quotToT adj).obj X) ((quotToT adj).map f))
  have hL : (quotFromT adj).obj ((quotToT adj).obj X) ◁
      (quotFromT adj).map ((quotToT adj).map f) = X ◁ f :=
    congrArg (X ◁ ·) (quotFromT_map_quotToT_map_raw adj f)
  rw [hL, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    quotToT_map_eqToHom, quotToT_map_eqToHom, quotToT_map_quotFromT_map_raw] at h
  let A := (quotToT adj).obj X ⊗ (quotToT adj).obj Y₁
  let B := (quotToT adj).obj X ⊗ (quotToT adj).obj Y₂
  have h1 : eqToHom (congrArg (quotToT adj).obj (quotFromT_tensor_eq adj
      ((quotToT adj).obj X) ((quotToT adj).obj Y₁))) = 𝟙 A := by
    change eqToHom (rfl : A = A) = _; exact eqToHom_refl A rfl
  have h2 : eqToHom (congrArg (quotToT adj).obj (quotFromT_tensor_eq adj
      ((quotToT adj).obj X) ((quotToT adj).obj Y₂)).symm) = 𝟙 B := by
    change eqToHom (rfl : B = B) = _; exact eqToHom_refl B rfl
  have h0 : (quotToT adj).map (X ◁ f) = (quotToT adj).obj X ◁ (quotToT adj).map f :=
    h.trans ((congrArg₂ (· ≫ ·) h1 ((congrArg (((quotToT adj).obj X ◁ (quotToT adj).map f) ≫ ·)
      h2).trans (Category.comp_id _))).trans (Category.id_comp _))
  have e1 : eqToHom (quotToT_tensor_eq adj X Y₁) = 𝟙 A := by
    change eqToHom (rfl : A = A) = _; exact eqToHom_refl A rfl
  have e2 : eqToHom (quotToT_tensor_eq adj X Y₂).symm = 𝟙 B := by
    change eqToHom (rfl : B = B) = _; exact eqToHom_refl B rfl
  exact h0.symm.trans ((congrArg₂ (· ≫ ·) e1
    ((congrArg ((quotToT adj).map (X ◁ f) ≫ ·) e2).trans (Category.comp_id _))).trans
      (Category.id_comp _)).symm

private lemma quotToT_whiskerRight (adj : forgetF FZ ⊣ R)
    {X₁ X₂ : ForgetEnrichment V (QuotCat adj)} (f : X₁ ⟶ X₂)
    (Y : ForgetEnrichment V (QuotCat adj)) :
    (quotToT adj).map f ▷ (quotToT adj).obj Y =
      eqToHom (quotToT_tensor_eq adj X₁ Y) ≫ (quotToT adj).map (f ▷ Y) ≫
        eqToHom (quotToT_tensor_eq adj X₂ Y).symm := by
  have h : (quotToT adj).map ((quotFromT adj).map ((quotToT adj).map f) ▷
        (quotFromT adj).obj ((quotToT adj).obj Y)) =
      (quotToT adj).map
        (eqToHom (quotFromT_tensor_eq adj ((quotToT adj).obj X₁) ((quotToT adj).obj Y)) ≫
          (quotFromT adj).map ((quotToT adj).map f ▷ (quotToT adj).obj Y) ≫
          eqToHom (quotFromT_tensor_eq adj ((quotToT adj).obj X₂)
            ((quotToT adj).obj Y)).symm) :=
    congrArg (quotToT adj).map
      (quotFromT_whiskerRight_ofTHom adj ((quotToT adj).map f) ((quotToT adj).obj Y))
  have hL : (quotFromT adj).map ((quotToT adj).map f) ▷
      (quotFromT adj).obj ((quotToT adj).obj Y) = f ▷ Y :=
    congrArg (· ▷ Y) (quotFromT_map_quotToT_map_raw adj f)
  rw [hL, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    quotToT_map_eqToHom, quotToT_map_eqToHom, quotToT_map_quotFromT_map_raw] at h
  let A := (quotToT adj).obj X₁ ⊗ (quotToT adj).obj Y
  let B := (quotToT adj).obj X₂ ⊗ (quotToT adj).obj Y
  have h1 : eqToHom (congrArg (quotToT adj).obj (quotFromT_tensor_eq adj
      ((quotToT adj).obj X₁) ((quotToT adj).obj Y))) = 𝟙 A := by
    change eqToHom (rfl : A = A) = _; exact eqToHom_refl A rfl
  have h2 : eqToHom (congrArg (quotToT adj).obj (quotFromT_tensor_eq adj
      ((quotToT adj).obj X₂) ((quotToT adj).obj Y)).symm) = 𝟙 B := by
    change eqToHom (rfl : B = B) = _; exact eqToHom_refl B rfl
  have h0 : (quotToT adj).map (f ▷ Y) = (quotToT adj).map f ▷ (quotToT adj).obj Y :=
    h.trans ((congrArg₂ (· ≫ ·) h1 ((congrArg (((quotToT adj).map f ▷ (quotToT adj).obj Y) ≫ ·)
      h2).trans (Category.comp_id _))).trans (Category.id_comp _))
  have e1 : eqToHom (quotToT_tensor_eq adj X₁ Y) = 𝟙 A := by
    change eqToHom (rfl : A = A) = _; exact eqToHom_refl A rfl
  have e2 : eqToHom (quotToT_tensor_eq adj X₂ Y).symm = 𝟙 B := by
    change eqToHom (rfl : B = B) = _; exact eqToHom_refl B rfl
  exact h0.symm.trans ((congrArg₂ (· ≫ ·) e1
    ((congrArg ((quotToT adj).map (f ▷ Y) ≫ ·) e2).trans (Category.comp_id _))).trans
      (Category.id_comp _)).symm

/-- Strong monoidal structure on `quotToT adj` with identity structure isomorphisms
(Proposition 6.12, `enriched.tex:3291-3350`). -/
noncomputable instance instMonoidalQuotToT (adj : forgetF FZ ⊣ R) : (quotToT adj).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := eqToIso (quotToT_unit_eq adj)
      μIso := fun X Y ↦ eqToIso (quotToT_tensor_eq adj X Y)
      μIso_hom_natural_left := fun {X Y} f X' ↦ by
        dsimp only [eqToIso.hom]
        rw [quotToT_whiskerRight, Category.assoc, Category.assoc, eqToHom_trans,
          eqToHom_refl, Category.comp_id]
      μIso_hom_natural_right := fun {Y Y'} X f ↦ by
        dsimp only [eqToIso.hom]
        rw [quotToT_whiskerLeft, Category.assoc, Category.assoc, eqToHom_trans,
          eqToHom_refl, Category.comp_id]
      associativity := fun X Y Z ↦ by
        dsimp only [eqToIso.hom]
        rw [eqToHom_whiskerRight, eqToHom_whiskerLeft,
          IsStrictMonoidal.associator_hom_eq X Y Z,
          quotToT_map_eqToHom, IsStrictMonoidal.associator_hom_eq]; simp only [eqToHom_trans]
      left_unitality := fun X ↦ by
        dsimp only [eqToIso.hom]
        rw [eqToHom_whiskerRight, IsStrictMonoidal.leftUnitor_hom_eq X, quotToT_map_eqToHom,
          IsStrictMonoidal.leftUnitor_hom_eq]; simp only [eqToHom_trans]
      right_unitality := fun X ↦ by
        dsimp only [eqToIso.hom]
        rw [eqToHom_whiskerLeft, IsStrictMonoidal.rightUnitor_hom_eq X, quotToT_map_eqToHom,
          IsStrictMonoidal.rightUnitor_hom_eq]; simp only [eqToHom_trans] }

@[simp] theorem quotToT_ε (adj : forgetF FZ ⊣ R) :
    Functor.LaxMonoidal.ε (quotToT adj) = eqToHom (quotToT_unit_eq adj) := rfl

@[simp] theorem quotToT_η (adj : forgetF FZ ⊣ R) :
    Functor.OplaxMonoidal.η (quotToT adj) = eqToHom (quotToT_unit_eq adj).symm := rfl

@[simp] theorem quotToT_μ (adj : forgetF FZ ⊣ R) (X Y : ForgetEnrichment V (QuotCat adj)) :
    Functor.LaxMonoidal.μ (quotToT adj) X Y = eqToHom (quotToT_tensor_eq adj X Y) := rfl

@[simp] theorem quotToT_δ (adj : forgetF FZ ⊣ R) (X Y : ForgetEnrichment V (QuotCat adj)) :
    Functor.OplaxMonoidal.δ (quotToT adj) X Y = eqToHom (quotToT_tensor_eq adj X Y).symm := rfl

noncomputable instance instMonoidalQuotForgetEquivFunctor (adj : forgetF FZ ⊣ R) :
    (quotForgetEquiv adj).functor.Monoidal := inferInstanceAs ((quotToT adj).Monoidal)

noncomputable instance instMonoidalQuotForgetEquivInverse (adj : forgetF FZ ⊣ R) :
    (quotForgetEquiv adj).inverse.Monoidal := inferInstanceAs ((quotFromT adj).Monoidal)

/-- Proposition 6.12 (`enriched.tex:3241-3351`): `quotForgetEquiv adj` is a
monoidal equivalence of categories `ForgetEnrichment V (QuotCat adj) ≌ T`. -/
noncomputable instance instIsMonoidalQuotForgetEquiv (adj : forgetF FZ ⊣ R) :
    (quotForgetEquiv adj).IsMonoidal := by
  let C := ForgetEnrichment V (QuotCat adj)
  have hu : NatTrans.IsMonoidal (quotForgetEquiv adj).unit := by
    refine ⟨?_, fun X Y ↦ ?_⟩
    · have h1 : Functor.LaxMonoidal.ε (𝟭 C) = 𝟙 (𝟙_ C) := Functor.LaxMonoidal.id_ε (C := C)
      have h2 : (quotForgetEquiv adj).unit.app (𝟙_ C) = 𝟙 (𝟙_ C) := by
        change eqToHom (rfl : 𝟙_ C = 𝟙_ C) = _; exact eqToHom_refl (𝟙_ C) rfl
      have hl : Functor.LaxMonoidal.ε (𝟭 C) ≫ (quotForgetEquiv adj).unit.app (𝟙_ C) = 𝟙 (𝟙_ C) :=
        (congrArg₂ (· ≫ ·) h1 h2).trans (Category.id_comp _)
      have hε1 : (quotForgetEquiv adj).inverse.map
          (Functor.LaxMonoidal.ε (quotForgetEquiv adj).functor) = 𝟙 (𝟙_ C) := by
        change (quotFromT adj).map (eqToHom (rfl : 𝟙_ T = 𝟙_ T)) = _
        rw [eqToHom_refl, CategoryTheory.Functor.map_id]; rfl
      have hε2 : Functor.LaxMonoidal.ε (quotForgetEquiv adj).inverse = 𝟙 (𝟙_ C) := by
        change eqToHom (rfl : 𝟙_ C = 𝟙_ C) = _; exact eqToHom_refl (𝟙_ C) rfl
      have hr : Functor.LaxMonoidal.ε
          ((quotForgetEquiv adj).functor ⋙ (quotForgetEquiv adj).inverse) = 𝟙 (𝟙_ C) :=
        (Functor.LaxMonoidal.comp_ε _ _).trans
          ((congrArg₂ (· ≫ ·) hε2 hε1).trans (Category.id_comp _))
      exact hl.trans hr.symm
    · have h1 : Functor.LaxMonoidal.μ (𝟭 C) X Y = 𝟙 (X ⊗ Y) := Functor.LaxMonoidal.id_μ X Y
      have h2 : (quotForgetEquiv adj).unit.app (X ⊗ Y) = 𝟙 (X ⊗ Y) := by
        change eqToHom (rfl : X ⊗ Y = X ⊗ Y) = _; exact eqToHom_refl (X ⊗ Y) rfl
      have hl : Functor.LaxMonoidal.μ (𝟭 C) X Y ≫ (quotForgetEquiv adj).unit.app (X ⊗ Y) =
          𝟙 (X ⊗ Y) :=
        (congrArg₂ (· ≫ ·) h1 h2).trans (Category.id_comp _)
      have huX : (quotForgetEquiv adj).unit.app X = 𝟙 X := by
        change eqToHom (rfl : X = X) = _; exact eqToHom_refl X rfl
      have huY : (quotForgetEquiv adj).unit.app Y = 𝟙 Y := by
        change eqToHom (rfl : Y = Y) = _; exact eqToHom_refl Y rfl
      have ht : (quotForgetEquiv adj).unit.app X ⊗ₘ (quotForgetEquiv adj).unit.app Y =
          𝟙 (X ⊗ Y) :=
        (congrArg₂ (· ⊗ₘ ·) huX huY).trans
          ((MonoidalCategory.id_tensorHom X (𝟙 Y)).trans (MonoidalCategory.whiskerLeft_id X Y))
      have hμ1 : (quotForgetEquiv adj).inverse.map
          (Functor.LaxMonoidal.μ (quotForgetEquiv adj).functor X Y) = 𝟙 (X ⊗ Y) := by
        change (quotFromT adj).map (eqToHom (rfl : (quotToT adj).obj (X ⊗ Y) =
          (quotToT adj).obj (X ⊗ Y))) = _
        rw [eqToHom_refl, CategoryTheory.Functor.map_id]; rfl
      have hμ2 : Functor.LaxMonoidal.μ (quotForgetEquiv adj).inverse
          ((quotForgetEquiv adj).functor.obj X) ((quotForgetEquiv adj).functor.obj Y) =
          𝟙 (X ⊗ Y) := by
        change eqToHom (rfl : X ⊗ Y = X ⊗ Y) = _; exact eqToHom_refl (X ⊗ Y) rfl
      have hμ : Functor.LaxMonoidal.μ
          ((quotForgetEquiv adj).functor ⋙ (quotForgetEquiv adj).inverse) X Y = 𝟙 (X ⊗ Y) :=
        (Functor.LaxMonoidal.comp_μ _ _ X Y).trans
          ((congrArg₂ (· ≫ ·) hμ2 hμ1).trans (Category.id_comp _))
      have hr : ((quotForgetEquiv adj).unit.app X ⊗ₘ (quotForgetEquiv adj).unit.app Y) ≫
            Functor.LaxMonoidal.μ
              ((quotForgetEquiv adj).functor ⋙ (quotForgetEquiv adj).inverse) X Y = 𝟙 (X ⊗ Y) :=
        (congrArg₂ (· ≫ ·) ht hμ).trans (Category.id_comp _)
      exact hl.trans hr.symm
  exact Equivalence.isMonoidal_of_isMonoidal_unit (quotForgetEquiv adj)

/-- Compatibility of `traceFunctor V (QuotCat adj)` with `quotRightHom` and `quotToT`. -/
theorem traceFunctor_map_eq (adj : forgetF FZ ⊣ R)
    {X Y : ForgetEnrichment V (QuotCat adj)} (f : X ⟶ Y) :
    (traceFunctor V (QuotCat adj)).map f =
      (quotRightHom R (QuotCat.of (𝟙_ T))).map ((quotToT adj).map f) := by
  rw [traceFunctor_map, ← ofTHom_quotToT_map adj f]
  exact postCompHom_ofTHom adj (QuotCat.of (𝟙_ T)) ((quotToT adj).map f)

theorem quotToT_map_quotLeftAdjoint_η (adj : forgetF FZ ⊣ R) :
    (quotToT adj).map (Functor.OplaxMonoidal.η (quotLeftAdjoint adj)) =
      Functor.OplaxMonoidal.η (forgetF FZ) := by
  have hη := congrArg (quotToT adj).map (quotLeftAdjoint_η adj)
  have hmc : (quotToT adj).map ((quotFromT adj).map (Functor.OplaxMonoidal.η (forgetF FZ)) ≫
        eqToHom (quotFromT_unit_eq adj).symm) =
      (quotToT adj).map ((quotFromT adj).map (Functor.OplaxMonoidal.η (forgetF FZ))) ≫
        (quotToT adj).map (eqToHom (quotFromT_unit_eq adj).symm) :=
    CategoryTheory.Functor.map_comp (quotToT adj) _ _
  have h2 : ((quotToT adj).map ((quotFromT adj).map (Functor.OplaxMonoidal.η (forgetF FZ))) :
        (forgetF FZ).obj (𝟙_ V) ⟶ 𝟙_ T) =
      Functor.OplaxMonoidal.η (forgetF FZ) :=
    quotToT_map_quotFromT_map_raw adj _
  have h3 : (quotToT adj).map (eqToHom (quotFromT_unit_eq adj).symm) = 𝟙 (𝟙_ T) :=
    (quotToT_map_eqToHom adj (quotFromT_unit_eq adj).symm).trans (by
      change eqToHom (rfl : 𝟙_ T = 𝟙_ T) = _; exact eqToHom_refl (𝟙_ T) rfl)
  exact hη.trans (hmc.trans ((congrArg₂ (· ≫ ·) h2 h3).trans (Category.comp_id _)))

theorem quotToT_map_quotLeftAdjoint_δ (adj : forgetF FZ ⊣ R) (u v : V) :
    (quotToT adj).map (Functor.OplaxMonoidal.δ (quotLeftAdjoint adj) u v) =
      Functor.OplaxMonoidal.δ (forgetF FZ) u v := by
  have hδ := congrArg (quotToT adj).map (quotLeftAdjoint_δ adj u v)
  have hmc : (quotToT adj).map ((quotFromT adj).map (Functor.OplaxMonoidal.δ (forgetF FZ) u v) ≫
        eqToHom (quotFromT_tensor_eq adj ((forgetF FZ).obj u) ((forgetF FZ).obj v)).symm) =
      (quotToT adj).map ((quotFromT adj).map (Functor.OplaxMonoidal.δ (forgetF FZ) u v)) ≫
        (quotToT adj).map (eqToHom
          (quotFromT_tensor_eq adj ((forgetF FZ).obj u) ((forgetF FZ).obj v)).symm) :=
    CategoryTheory.Functor.map_comp (quotToT adj) _ _
  have h2 : ((quotToT adj).map ((quotFromT adj).map (Functor.OplaxMonoidal.δ (forgetF FZ) u v)) :
        (forgetF FZ).obj (u ⊗ v) ⟶ (forgetF FZ).obj u ⊗ (forgetF FZ).obj v) =
      Functor.OplaxMonoidal.δ (forgetF FZ) u v :=
    quotToT_map_quotFromT_map_raw adj _
  have h3 : (quotToT adj).map (eqToHom (quotFromT_tensor_eq adj
        ((forgetF FZ).obj u) ((forgetF FZ).obj v)).symm) =
      𝟙 ((forgetF FZ).obj u ⊗ (forgetF FZ).obj v) :=
    (quotToT_map_eqToHom adj (quotFromT_tensor_eq adj
      ((forgetF FZ).obj u) ((forgetF FZ).obj v)).symm).trans (by
        change eqToHom (rfl : (forgetF FZ).obj u ⊗ (forgetF FZ).obj v =
          (forgetF FZ).obj u ⊗ (forgetF FZ).obj v) = _
        exact eqToHom_refl _ rfl)
  exact hδ.trans (hmc.trans ((congrArg₂ (· ≫ ·) h2 h3).trans (Category.comp_id _)))

theorem quotLeftAdjoint_comp_quotToT_η (adj : forgetF FZ ⊣ R) :
    Functor.OplaxMonoidal.η (quotLeftAdjoint adj ⋙ quotToT adj) =
      Functor.OplaxMonoidal.η (forgetF FZ) := by
  have h1 := Functor.OplaxMonoidal.comp_η (quotLeftAdjoint adj) (quotToT adj)
  have h2 : Functor.OplaxMonoidal.η (quotToT adj) = 𝟙 (𝟙_ T) := by
    change eqToHom (rfl : 𝟙_ T = 𝟙_ T) = _; exact eqToHom_refl (𝟙_ T) rfl
  exact h1.trans ((congrArg₂ (· ≫ ·) (quotToT_map_quotLeftAdjoint_η adj) h2).trans
    (Category.comp_id _))

theorem quotLeftAdjoint_comp_quotToT_δ (adj : forgetF FZ ⊣ R) (u v : V) :
    Functor.OplaxMonoidal.δ (quotLeftAdjoint adj ⋙ quotToT adj) u v =
      Functor.OplaxMonoidal.δ (forgetF FZ) u v := by
  have h1 := Functor.OplaxMonoidal.comp_δ (quotLeftAdjoint adj) (quotToT adj) u v
  have h2 : Functor.OplaxMonoidal.δ (quotToT adj) ((quotLeftAdjoint adj).obj u)
      ((quotLeftAdjoint adj).obj v) = 𝟙 ((forgetF FZ).obj u ⊗ (forgetF FZ).obj v) := by
    change eqToHom (rfl : (forgetF FZ).obj u ⊗ (forgetF FZ).obj v =
      (forgetF FZ).obj u ⊗ (forgetF FZ).obj v) = _
    exact eqToHom_refl _ rfl
  exact h1.trans ((congrArg₂ (· ≫ ·) (quotToT_map_quotLeftAdjoint_δ adj u v) h2).trans
    (Category.comp_id _))

private def quotUnitLeftIso (adj : forgetF FZ ⊣ R) (v : V) :
    (quotLeftMul FZ (QuotCat.of (adj := adj) (𝟙_ T))).obj v ≅ (forgetF FZ).obj v :=
  λ_ ((forgetF FZ).obj v)

/-- Composite adjunction `quotLeftAdjoint adj ⊣ traceFunctor V (QuotCat adj)`
(Equation (6.3), `enriched.tex:3357-3364`). -/
noncomputable def quotTraceAdjunction (adj : forgetF FZ ⊣ R) :
    quotLeftAdjoint adj ⊣ traceFunctor V (QuotCat adj) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun v X ↦
        { toFun := fun h ↦
            (quotAdj adj (QuotCat.of (𝟙_ T))).homEquiv v (ForgetEnrichment.to V X).to
              ((quotUnitLeftIso adj v).hom ≫ (quotToT adj).map h)
          invFun := fun k ↦
            (quotFromT adj).map ((quotUnitLeftIso adj v).inv ≫
              ((quotAdj adj (QuotCat.of (𝟙_ T))).homEquiv v (ForgetEnrichment.to V X).to).symm k)
          left_inv := fun h ↦ by
            have h1 : ((quotAdj adj (QuotCat.of (𝟙_ T))).homEquiv v
                (ForgetEnrichment.to V X).to).symm
                ((quotAdj adj (QuotCat.of (𝟙_ T))).homEquiv v (ForgetEnrichment.to V X).to
                  ((quotUnitLeftIso adj v).hom ≫ (quotToT adj).map h)) =
                (quotUnitLeftIso adj v).hom ≫ (quotToT adj).map h :=
              Equiv.symm_apply_apply _ _
            have h2 : (quotUnitLeftIso adj v).inv ≫
                ((quotUnitLeftIso adj v).hom ≫ (quotToT adj).map h) =
                (quotToT adj).map h :=
              Iso.inv_hom_id_assoc _ _
            exact (congrArg (quotFromT adj).map
              ((congrArg ((quotUnitLeftIso adj v).inv ≫ ·) h1).trans h2)).trans
              (quotFromT_map_quotToT_map_raw adj h)
          right_inv := fun k ↦ by
            have h1 := quotToT_map_quotFromT_map_raw adj ((quotUnitLeftIso adj v).inv ≫
              ((quotAdj adj (QuotCat.of (𝟙_ T))).homEquiv v (ForgetEnrichment.to V X).to).symm k)
            have h2 : (quotUnitLeftIso adj v).hom ≫
                ((quotUnitLeftIso adj v).inv ≫
                  ((quotAdj adj (QuotCat.of (𝟙_ T))).homEquiv v
                    (ForgetEnrichment.to V X).to).symm k) =
                ((quotAdj adj (QuotCat.of (𝟙_ T))).homEquiv v
                  (ForgetEnrichment.to V X).to).symm k :=
              Iso.hom_inv_id_assoc _ _
            exact (congrArg ((quotAdj adj (QuotCat.of (𝟙_ T))).homEquiv v
              (ForgetEnrichment.to V X).to)
              ((congrArg ((quotUnitLeftIso adj v).hom ≫ ·) h1).trans h2)).trans
              (Equiv.apply_symm_apply _ k) }
      homEquiv_naturality_left_symm := fun {v' v X} f g ↦ by
        let g' : v ⟶ (quotRightHom R (QuotCat.of (𝟙_ T))).obj (ForgetEnrichment.to V X).to := g
        have hnat : (quotUnitLeftIso adj v').inv ≫
              (quotLeftMul FZ (QuotCat.of (adj := adj) (𝟙_ T))).map f =
            (forgetF FZ).map f ≫ (quotUnitLeftIso adj v).inv := by
          change (λ_ ((forgetF FZ).obj v')).inv ≫ (𝟙_ T ◁ (forgetF FZ).map f) =
            (forgetF FZ).map f ≫ (λ_ ((forgetF FZ).obj v)).inv
          exact (leftUnitor_inv_naturality ((forgetF FZ).map f)).symm
        have h1 : (quotUnitLeftIso adj v').inv ≫
              ((quotAdj adj (QuotCat.of (𝟙_ T))).homEquiv v'
                (ForgetEnrichment.to V X).to).symm (f ≫ g) =
            (forgetF FZ).map f ≫ (quotUnitLeftIso adj v).inv ≫
              ((quotAdj adj (QuotCat.of (𝟙_ T))).homEquiv v
                (ForgetEnrichment.to V X).to).symm g := by
          have hsymm : ((quotAdj adj (QuotCat.of (𝟙_ T))).homEquiv v'
                (ForgetEnrichment.to V X).to).symm (f ≫ g) =
              (quotLeftMul FZ (QuotCat.of (adj := adj) (𝟙_ T))).map f ≫
                ((quotAdj adj (QuotCat.of (𝟙_ T))).homEquiv v
                  (ForgetEnrichment.to V X).to).symm g' :=
            (quotAdj adj (QuotCat.of (𝟙_ T))).homEquiv_naturality_left_symm f g'
          rw [hsymm, ← Category.assoc, hnat, Category.assoc]
        exact (congrArg (quotFromT adj).map h1).trans
          (CategoryTheory.Functor.map_comp (quotFromT adj) _ _)
      homEquiv_naturality_right := fun {v X Y} h f ↦ by
        have ha : (quotUnitLeftIso adj v).hom ≫ (quotToT adj).map (h ≫ f) =
            ((quotUnitLeftIso adj v).hom ≫ (quotToT adj).map h) ≫ (quotToT adj).map f :=
          (congrArg ((quotUnitLeftIso adj v).hom ≫ ·)
            (CategoryTheory.Functor.map_comp (quotToT adj) h f)).trans
            (Category.assoc _ _ _).symm
        have hc := congrArg
          ((quotAdj adj (QuotCat.of (𝟙_ T))).homEquiv v (ForgetEnrichment.to V Y).to) ha
        have hd := (quotAdj adj (QuotCat.of (𝟙_ T))).homEquiv_naturality_right
          ((quotUnitLeftIso adj v).hom ≫ (quotToT adj).map h) ((quotToT adj).map f)
        have he := congrArg (((quotAdj adj (QuotCat.of (𝟙_ T))).homEquiv v
          (ForgetEnrichment.to V X).to) ((quotUnitLeftIso adj v).hom ≫ (quotToT adj).map h) ≫ ·)
          (traceFunctor_map_eq adj f).symm
        exact hc.trans (hd.trans he) }

theorem quotTraceAdjunction_homEquiv_apply (adj : forgetF FZ ⊣ R) (v : V)
    (X : ForgetEnrichment V (QuotCat adj)) (h : (quotLeftAdjoint adj).obj v ⟶ X) :
    (quotTraceAdjunction adj).homEquiv v X h =
      (quotAdj adj (QuotCat.of (𝟙_ T))).homEquiv v (ForgetEnrichment.to V X).to
        (((λ_ ((forgetF FZ).obj v)).hom :
          (quotLeftMul FZ (QuotCat.of (adj := adj) (𝟙_ T))).obj v ⟶ _) ≫ (quotToT adj).map h) := by
  rw [quotTraceAdjunction, Adjunction.mkOfHomEquiv_homEquiv]; rfl

theorem quotTraceAdjunction_homEquiv_symm_apply (adj : forgetF FZ ⊣ R) (v : V)
    (X : ForgetEnrichment V (QuotCat adj)) (k : v ⟶ (traceFunctor V (QuotCat adj)).obj X) :
    ((quotTraceAdjunction adj).homEquiv v X).symm k =
      (quotFromT adj).map ((λ_ ((forgetF FZ).obj v)).inv ≫
        (((quotAdj adj (QuotCat.of (𝟙_ T))).homEquiv v (ForgetEnrichment.to V X).to).symm k :
          𝟙_ T ⊗ (forgetF FZ).obj v ⟶ _)) := by
  rw [quotTraceAdjunction, Adjunction.mkOfHomEquiv_homEquiv]; rfl

theorem quotTraceAdjunction_unit_app (adj : forgetF FZ ⊣ R) (v : V) :
    (quotTraceAdjunction adj).unit.app v =
      (quotAdj adj (QuotCat.of (𝟙_ T))).homEquiv v ((forgetF FZ).obj v)
        ((λ_ ((forgetF FZ).obj v)).hom :
          (quotLeftMul FZ (QuotCat.of (adj := adj) (𝟙_ T))).obj v ⟶ _) := by
  rw [← Adjunction.homEquiv_id, quotTraceAdjunction_homEquiv_apply]
  have hid : ((quotToT adj).map (𝟙 ((quotLeftAdjoint adj).obj v)) :
      (forgetF FZ).obj v ⟶ (forgetF FZ).obj v) = 𝟙 ((forgetF FZ).obj v) :=
    CategoryTheory.Functor.map_id (quotToT adj) ((quotLeftAdjoint adj).obj v)
  have hmor : (((λ_ ((forgetF FZ).obj v)).hom :
        (quotLeftMul FZ (QuotCat.of (adj := adj) (𝟙_ T))).obj v ⟶ _) ≫
        (quotToT adj).map (𝟙 ((quotLeftAdjoint adj).obj v))) =
      ((λ_ ((forgetF FZ).obj v)).hom :
        (quotLeftMul FZ (QuotCat.of (adj := adj) (𝟙_ T))).obj v ⟶ _) :=
    (congrArg (((λ_ ((forgetF FZ).obj v)).hom :
      (quotLeftMul FZ (QuotCat.of (adj := adj) (𝟙_ T))).obj v ⟶ _) ≫ ·) hid).trans
        (Category.comp_id _)
  exact congrArg ((quotAdj adj (QuotCat.of (𝟙_ T))).homEquiv v ((forgetF FZ).obj v)) hmor

theorem quotTraceAdjunction_counit_app (adj : forgetF FZ ⊣ R)
    (X : ForgetEnrichment V (QuotCat adj)) :
    (quotTraceAdjunction adj).counit.app X =
      (quotFromT adj).map ((λ_ ((forgetF FZ).obj ((quotRightHom R (QuotCat.of (𝟙_ T))).obj
        (ForgetEnrichment.to V X).to))).inv ≫
        quotEvalMor adj (QuotCat.of (𝟙_ T)) (ForgetEnrichment.to V X)) := by
  rw [← (quotTraceAdjunction adj).homEquiv_symm_id X, quotTraceAdjunction_homEquiv_symm_apply]
  change (quotFromT adj).map ((λ_ _).inv ≫ ((quotAdj adj (QuotCat.of (𝟙_ T))).homEquiv
    ((quotRightHom R (QuotCat.of (𝟙_ T))).obj (ForgetEnrichment.to V X).to)
    (ForgetEnrichment.to V X).to).symm
    (𝟙 ((quotRightHom R (QuotCat.of (𝟙_ T))).obj (ForgetEnrichment.to V X).to))) = _
  rw [quotAdj_homEquiv_symm_id]

theorem quotToT_map_quotTraceAdjunction_counit_app (adj : forgetF FZ ⊣ R)
    (X : ForgetEnrichment V (QuotCat adj)) :
    (quotToT adj).map ((quotTraceAdjunction adj).counit.app X) =
      (λ_ ((forgetF FZ).obj ((quotRightHom R (QuotCat.of (𝟙_ T))).obj
        (ForgetEnrichment.to V X).to))).inv ≫
        quotEvalMor adj (QuotCat.of (𝟙_ T)) (ForgetEnrichment.to V X) := by
  have hc : ((quotTraceAdjunction adj).counit.app X :
      (quotFromT adj).obj ((forgetF FZ).obj ((quotRightHom R (QuotCat.of (𝟙_ T))).obj
        (ForgetEnrichment.to V X).to)) ⟶ (quotFromT adj).obj (ForgetEnrichment.to V X).to) =
      (quotFromT adj).map ((λ_ ((forgetF FZ).obj ((quotRightHom R (QuotCat.of (𝟙_ T))).obj
        (ForgetEnrichment.to V X).to))).inv ≫
        quotEvalMor adj (QuotCat.of (𝟙_ T)) (ForgetEnrichment.to V X)) :=
    quotTraceAdjunction_counit_app adj X
  exact (congrArg (quotToT adj).map hc).trans (quotToT_map_quotFromT_map_raw adj _)

@[reassoc]
theorem quotEvalMor_quotTraceAdjunction_unit (adj : forgetF FZ ⊣ R) (v : V) :
    (𝟙_ T ◁ (forgetF FZ).map ((quotTraceAdjunction adj).unit.app v)) ≫
        quotEvalMor adj (QuotCat.of (𝟙_ T)) (QuotCat.of ((forgetF FZ).obj v)) =
      (λ_ ((forgetF FZ).obj v)).hom := by
  have h := ((quotAdj adj (QuotCat.of (𝟙_ T))).homEquiv v ((forgetF FZ).obj v)).symm_apply_apply
    ((λ_ ((forgetF FZ).obj v)).hom :
      (quotLeftMul FZ (QuotCat.of (adj := adj) (𝟙_ T))).obj v ⟶ _)
  have hsymm : ((quotAdj adj (QuotCat.of (𝟙_ T))).homEquiv v ((forgetF FZ).obj v)).symm
      ((quotTraceAdjunction adj).unit.app v) =
      (𝟙_ T ◁ (forgetF FZ).map ((quotTraceAdjunction adj).unit.app v)) ≫
        quotEvalMor adj (QuotCat.of (𝟙_ T)) (QuotCat.of ((forgetF FZ).obj v)) :=
    quotAdj_homEquiv_symm_eq adj (QuotCat.of (𝟙_ T)) (QuotCat.of ((forgetF FZ).obj v)) _
  have hunit : (quotTraceAdjunction adj).unit.app v =
      (quotAdj adj (QuotCat.of (𝟙_ T))).homEquiv v ((forgetF FZ).obj v)
        ((λ_ ((forgetF FZ).obj v)).hom :
          (quotLeftMul FZ (QuotCat.of (adj := adj) (𝟙_ T))).obj v ⟶ _) :=
    quotTraceAdjunction_unit_app adj v
  exact hsymm.symm.trans ((congrArg ((quotAdj adj (QuotCat.of (𝟙_ T))).homEquiv v
    ((forgetF FZ).obj v)).symm hunit).trans h)

private lemma quotTraceAdjunction_leftAdjoint_ε (adj : forgetF FZ ⊣ R) :
    Functor.LaxMonoidal.ε (traceFunctor V (QuotCat adj)) =
      (quotTraceAdjunction adj).unit.app (𝟙_ V) ≫
        (traceFunctor V (QuotCat adj)).map (Functor.OplaxMonoidal.η (quotLeftAdjoint adj)) := by
  have hL : (Functor.LaxMonoidal.ε (traceFunctor V (QuotCat adj)) :
        𝟙_ V ⟶ (quotRightHom R (QuotCat.of (𝟙_ T))).obj (𝟙_ T)) =
      (quotAdj adj (QuotCat.of (𝟙_ T))).homEquiv (𝟙_ V) (𝟙_ T)
        ((𝟙_ T ◁ Functor.OplaxMonoidal.η (forgetF FZ)) ≫ (ρ_ (𝟙_ T)).hom) :=
    quotUnit_def adj (QuotCat.of (𝟙_ T))
  have hmor : (𝟙_ T ◁ Functor.OplaxMonoidal.η (forgetF FZ)) ≫ (ρ_ (𝟙_ T)).hom =
      (λ_ ((forgetF FZ).obj (𝟙_ V))).hom ≫ Functor.OplaxMonoidal.η (forgetF FZ) := by
    rw [← leftUnitor_naturality, unitors_equal]
  have hcomp := quotAdj_homEquiv_comp adj (QuotCat.of (𝟙_ T))
    (QuotCat.of ((forgetF FZ).obj (𝟙_ V))) (QuotCat.of (𝟙_ T))
    ((λ_ ((forgetF FZ).obj (𝟙_ V))).hom :
      (quotLeftMul FZ (QuotCat.of (adj := adj) (𝟙_ T))).obj (𝟙_ V) ⟶ _)
    (Functor.OplaxMonoidal.η (forgetF FZ))
  have hu : ((quotTraceAdjunction adj).unit.app (𝟙_ V) :
        𝟙_ V ⟶ (quotRightHom R (QuotCat.of (𝟙_ T))).obj ((forgetF FZ).obj (𝟙_ V))) =
      (quotAdj adj (QuotCat.of (𝟙_ T))).homEquiv (𝟙_ V) ((forgetF FZ).obj (𝟙_ V))
        ((λ_ ((forgetF FZ).obj (𝟙_ V))).hom :
          (quotLeftMul FZ (QuotCat.of (adj := adj) (𝟙_ T))).obj (𝟙_ V) ⟶ _) :=
    quotTraceAdjunction_unit_app adj (𝟙_ V)
  have hm : ((traceFunctor V (QuotCat adj)).map (Functor.OplaxMonoidal.η (quotLeftAdjoint adj)) :
        (quotRightHom R (QuotCat.of (𝟙_ T))).obj ((forgetF FZ).obj (𝟙_ V)) ⟶ _) =
      (quotRightHom R (QuotCat.of (𝟙_ T))).map (Functor.OplaxMonoidal.η (forgetF FZ)) :=
    (traceFunctor_map_eq adj _).trans
      (congrArg (quotRightHom R (QuotCat.of (𝟙_ T))).map (quotToT_map_quotLeftAdjoint_η adj))
  exact hL.trans ((congrArg ((quotAdj adj (QuotCat.of (𝟙_ T))).homEquiv (𝟙_ V) (𝟙_ T))
    hmor).trans (hcomp.trans (congrArg₂ (· ≫ ·) hu.symm hm.symm)))

private lemma quotTraceAdjunction_leftAdjoint_μ (adj : forgetF FZ ⊣ R)
    (X Y : ForgetEnrichment V (QuotCat adj)) :
    Functor.LaxMonoidal.μ (traceFunctor V (QuotCat adj)) X Y =
      (quotTraceAdjunction adj).unit.app
          ((traceFunctor V (QuotCat adj)).obj X ⊗ (traceFunctor V (QuotCat adj)).obj Y) ≫
        (traceFunctor V (QuotCat adj)).map
          (Functor.OplaxMonoidal.δ (quotLeftAdjoint adj)
              ((traceFunctor V (QuotCat adj)).obj X) ((traceFunctor V (QuotCat adj)).obj Y) ≫
            ((quotTraceAdjunction adj).counit.app X ⊗ₘ
              (quotTraceAdjunction adj).counit.app Y)) := by
  let a₀ := ForgetEnrichment.to V X
  let b₀ := ForgetEnrichment.to V Y
  let c := QuotCat.of (adj := adj) (𝟙_ T)
  let u : V := (traceFunctor V (QuotCat adj)).obj X
  let v : V := (traceFunctor V (QuotCat adj)).obj Y
  let Fu := (forgetF FZ).obj u
  let Fv := (forgetF FZ).obj v
  let e1 : 𝟙_ T ⊗ Fu ⟶ a₀.to := quotEvalMor adj c a₀
  let e2 : 𝟙_ T ⊗ Fv ⟶ b₀.to := quotEvalMor adj c b₀
  have hvc : vTensor V c c = c := vUnit_tensor V c
  have hrhs : (quotTraceAdjunction adj).unit.app (u ⊗ v) ≫
        (traceFunctor V (QuotCat adj)).map
          (Functor.OplaxMonoidal.δ (quotLeftAdjoint adj) u v ≫
            ((quotTraceAdjunction adj).counit.app X ⊗ₘ
              (quotTraceAdjunction adj).counit.app Y)) =
      (quotAdj adj c).homEquiv (u ⊗ v) (a₀.to ⊗ b₀.to)
        ((quotUnitLeftIso adj (u ⊗ v)).hom ≫
          Functor.OplaxMonoidal.δ (forgetF FZ) u v ≫
          (((λ_ Fu).inv ≫ e1) ⊗ₘ ((λ_ Fv).inv ≫ e2))) := by
    let f₀ : c.to ⊗ (forgetF FZ).obj (u ⊗ v) ⟶ (forgetF FZ).obj (u ⊗ v) :=
      (λ_ ((forgetF FZ).obj (u ⊗ v))).hom
    let g₀ : (forgetF FZ).obj (u ⊗ v) ⟶ a₀.to ⊗ b₀.to :=
      (quotToT adj).map (Functor.OplaxMonoidal.δ (quotLeftAdjoint adj) u v ≫
        ((quotTraceAdjunction adj).counit.app X ⊗ₘ (quotTraceAdjunction adj).counit.app Y))
    have hstep : (quotTraceAdjunction adj).unit.app (u ⊗ v) ≫
          (traceFunctor V (QuotCat adj)).map
            (Functor.OplaxMonoidal.δ (quotLeftAdjoint adj) u v ≫
              ((quotTraceAdjunction adj).counit.app X ⊗ₘ
                (quotTraceAdjunction adj).counit.app Y)) =
        (quotAdj adj c).homEquiv (u ⊗ v) ((forgetF FZ).obj (u ⊗ v)) f₀ ≫
          (quotRightHom R c).map g₀ := by
      have hu : ((quotTraceAdjunction adj).unit.app (u ⊗ v) :
            u ⊗ v ⟶ (quotRightHom R c).obj ((forgetF FZ).obj (u ⊗ v))) =
          (quotAdj adj c).homEquiv (u ⊗ v) ((forgetF FZ).obj (u ⊗ v)) f₀ :=
        quotTraceAdjunction_unit_app adj (u ⊗ v)
      have hm₀ : ((traceFunctor V (QuotCat adj)).map
            (Functor.OplaxMonoidal.δ (quotLeftAdjoint adj) u v ≫
              ((quotTraceAdjunction adj).counit.app X ⊗ₘ
                (quotTraceAdjunction adj).counit.app Y)) :
            (quotRightHom R c).obj ((forgetF FZ).obj (u ⊗ v)) ⟶ _) =
          (quotRightHom R c).map g₀ :=
        traceFunctor_map_eq adj _
      exact congrArg₂ (· ≫ ·) hu hm₀
    have hcomp := (quotAdj_homEquiv_comp adj c (QuotCat.of ((forgetF FZ).obj (u ⊗ v)))
      (QuotCat.of (a₀.to ⊗ b₀.to)) f₀ g₀).symm
    have hm : (quotToT adj).map ((quotTraceAdjunction adj).counit.app X ⊗ₘ
          (quotTraceAdjunction adj).counit.app Y) =
        (quotToT adj).map ((quotTraceAdjunction adj).counit.app X) ⊗ₘ
          (quotToT adj).map ((quotTraceAdjunction adj).counit.app Y) := by
      have hnat := Functor.OplaxMonoidal.δ_natural (quotToT adj)
        ((quotTraceAdjunction adj).counit.app X) ((quotTraceAdjunction adj).counit.app Y)
      have d1 : Functor.OplaxMonoidal.δ (quotToT adj) ((quotLeftAdjoint adj).obj u)
          ((quotLeftAdjoint adj).obj v) = 𝟙 ((forgetF FZ).obj u ⊗ (forgetF FZ).obj v) := by
        change eqToHom (rfl : ((forgetF FZ).obj u ⊗ (forgetF FZ).obj v) =
          ((forgetF FZ).obj u ⊗ (forgetF FZ).obj v)) = _; exact eqToHom_refl _ rfl
      have d2 : Functor.OplaxMonoidal.δ (quotToT adj) X Y = 𝟙 (a₀.to ⊗ b₀.to) := by
        change eqToHom (rfl : (a₀.to ⊗ b₀.to) = (a₀.to ⊗ b₀.to)) = _; exact eqToHom_refl _ rfl
      have hm_l : ((quotToT adj).map ((quotTraceAdjunction adj).counit.app X) ⊗ₘ
            (quotToT adj).map ((quotTraceAdjunction adj).counit.app Y)) =
          Functor.OplaxMonoidal.δ (quotToT adj) ((quotLeftAdjoint adj).obj u)
              ((quotLeftAdjoint adj).obj v) ≫
            ((quotToT adj).map ((quotTraceAdjunction adj).counit.app X) ⊗ₘ
              (quotToT adj).map ((quotTraceAdjunction adj).counit.app Y)) :=
        ((congrArg (· ≫ ((quotToT adj).map ((quotTraceAdjunction adj).counit.app X) ⊗ₘ
          (quotToT adj).map ((quotTraceAdjunction adj).counit.app Y))) d1).trans
            (Category.id_comp _)).symm
      have hm_r : (quotToT adj).map ((quotTraceAdjunction adj).counit.app X ⊗ₘ
              (quotTraceAdjunction adj).counit.app Y) ≫ Functor.OplaxMonoidal.δ (quotToT adj) X Y =
          (quotToT adj).map ((quotTraceAdjunction adj).counit.app X ⊗ₘ
            (quotTraceAdjunction adj).counit.app Y) :=
        (congrArg ((quotToT adj).map ((quotTraceAdjunction adj).counit.app X ⊗ₘ
          (quotTraceAdjunction adj).counit.app Y) ≫ ·) d2).trans (Category.comp_id _)
      exact hm_r.symm.trans (hnat.symm.trans hm_l.symm)
    have hg : g₀ = Functor.OplaxMonoidal.δ (forgetF FZ) u v ≫
        (((λ_ Fu).inv ≫ e1) ⊗ₘ ((λ_ Fv).inv ≫ e2)) := by
      have hmc := CategoryTheory.Functor.map_comp (quotToT adj)
        (Functor.OplaxMonoidal.δ (quotLeftAdjoint adj) u v)
        ((quotTraceAdjunction adj).counit.app X ⊗ₘ (quotTraceAdjunction adj).counit.app Y)
      have hten : (quotToT adj).map ((quotTraceAdjunction adj).counit.app X ⊗ₘ
            (quotTraceAdjunction adj).counit.app Y) =
          (((λ_ Fu).inv ≫ e1) ⊗ₘ ((λ_ Fv).inv ≫ e2)) :=
        hm.trans (congrArg₂ (· ⊗ₘ ·)
          (quotToT_map_quotTraceAdjunction_counit_app adj X)
          (quotToT_map_quotTraceAdjunction_counit_app adj Y))
      exact hmc.trans (congrArg₂ (· ≫ ·) (quotToT_map_quotLeftAdjoint_δ adj u v) hten)
    exact hstep.trans (hcomp.trans (congrArg ((quotAdj adj c).homEquiv (u ⊗ v) (a₀.to ⊗ b₀.to))
      (congrArg (f₀ ≫ ·) hg)))
  have heq : (quotAdj adj c).homEquiv (u ⊗ v) (a₀.to ⊗ b₀.to)
      ((quotUnitLeftIso adj (u ⊗ v)).hom ≫ Functor.OplaxMonoidal.δ (forgetF FZ) u v ≫
        (((λ_ Fu).inv ≫ e1) ⊗ₘ ((λ_ Fv).inv ≫ e2))) =
      quotTensorHom adj c c a₀ b₀ ≫ eHomCast V hvc rfl := by
    apply quotHom_ext_of_mate adj c (QuotCat.of (a₀.to ⊗ b₀.to))
    have hL : (c.to ◁ (forgetF FZ).map ((quotAdj adj c).homEquiv (u ⊗ v) (a₀.to ⊗ b₀.to)
          ((quotUnitLeftIso adj (u ⊗ v)).hom ≫ Functor.OplaxMonoidal.δ (forgetF FZ) u v ≫
            (((λ_ Fu).inv ≫ e1) ⊗ₘ ((λ_ Fv).inv ≫ e2))))) ≫
        quotEvalMor adj c (QuotCat.of (a₀.to ⊗ b₀.to)) =
        (λ_ ((forgetF FZ).obj (u ⊗ v))).hom ≫ Functor.OplaxMonoidal.δ (forgetF FZ) u v ≫
          (((λ_ Fu).inv ≫ e1) ⊗ₘ ((λ_ Fv).inv ≫ e2)) := by
      have hsymm := quotAdj_homEquiv_symm_eq adj c (QuotCat.of (a₀.to ⊗ b₀.to))
        ((quotAdj adj c).homEquiv (u ⊗ v) (a₀.to ⊗ b₀.to)
          ((quotUnitLeftIso adj (u ⊗ v)).hom ≫ Functor.OplaxMonoidal.δ (forgetF FZ) u v ≫
            (((λ_ Fu).inv ≫ e1) ⊗ₘ ((λ_ Fv).inv ≫ e2))))
      exact hsymm.symm.trans (((quotAdj adj c).homEquiv (u ⊗ v) (a₀.to ⊗ b₀.to)).symm_apply_apply _)
    have hcast : (c.to ◁ (forgetF FZ).map (quotTensorHom adj c c a₀ b₀ ≫
          eHomCast V hvc rfl)) ≫ quotEvalMor adj c (QuotCat.of (a₀.to ⊗ b₀.to)) =
        (eqToHom (congrArg QuotCat.to hvc.symm) ▷
            (forgetF FZ).obj ((c ⟶[V] a₀) ⊗ (c ⟶[V] b₀))) ≫
          ((c.to ⊗ c.to) ◁ (forgetF FZ).map (quotTensorHom adj c c a₀ b₀)) ≫
          quotEvalMor adj (vTensor V c c) (QuotCat.of (a₀.to ⊗ b₀.to)) := by
      have h1 := CategoryTheory.Functor.map_comp (forgetF FZ) (quotTensorHom adj c c a₀ b₀)
        (eHomCast V hvc (rfl : QuotCat.of (a₀.to ⊗ b₀.to) = _))
      have h2 := (congrArg (c.to ◁ ·) h1).trans (MonoidalCategory.whiskerLeft_comp _ _ _)
      have h3 := (congrArg (· ≫ quotEvalMor adj c (QuotCat.of (a₀.to ⊗ b₀.to))) h2).trans
        (Category.assoc _ _ _)
      have hq := quotEvalMor_eHomCast_dom adj (x := c) (x' := vTensor V c c)
        (y := QuotCat.of (a₀.to ⊗ b₀.to)) hvc
      have h4 := congrArg ((c.to ◁ (forgetF FZ).map (quotTensorHom adj c c a₀ b₀)) ≫ ·) hq
      have h5 : (c.to ◁ (forgetF FZ).map (quotTensorHom adj c c a₀ b₀)) ≫
            (eqToHom (congrArg QuotCat.to hvc.symm) ▷
              (forgetF FZ).obj (vTensor V c c ⟶[V] QuotCat.of (a₀.to ⊗ b₀.to))) ≫
            quotEvalMor adj (vTensor V c c) (QuotCat.of (a₀.to ⊗ b₀.to)) =
          (eqToHom (congrArg QuotCat.to hvc.symm) ▷
              (forgetF FZ).obj ((c ⟶[V] a₀) ⊗ (c ⟶[V] b₀))) ≫
            ((c.to ⊗ c.to) ◁ (forgetF FZ).map (quotTensorHom adj c c a₀ b₀)) ≫
            quotEvalMor adj (vTensor V c c) (QuotCat.of (a₀.to ⊗ b₀.to)) :=
        whisker_exchange_assoc (eqToHom (congrArg QuotCat.to hvc.symm))
          ((forgetF FZ).map (quotTensorHom adj c c a₀ b₀))
          (quotEvalMor adj (vTensor V c c) (QuotCat.of (a₀.to ⊗ b₀.to)))
      exact h3.trans (h4.trans h5)
    have heval : (eqToHom (congrArg QuotCat.to hvc.symm) ▷
            (forgetF FZ).obj ((c ⟶[V] a₀) ⊗ (c ⟶[V] b₀))) ≫
          ((c.to ⊗ c.to) ◁ (forgetF FZ).map (quotTensorHom adj c c a₀ b₀)) ≫
          quotEvalMor adj (vTensor V c c) (QuotCat.of (a₀.to ⊗ b₀.to)) =
        (eqToHom (congrArg QuotCat.to hvc.symm) ▷
            (forgetF FZ).obj ((c ⟶[V] a₀) ⊗ (c ⟶[V] b₀))) ≫
          ((𝟙_ T ⊗ 𝟙_ T) ◁ Functor.OplaxMonoidal.δ (forgetF FZ) u v) ≫
          (α_ (𝟙_ T) (𝟙_ T) (Fu ⊗ Fv)).hom ≫ (𝟙_ T ◁ (α_ (𝟙_ T) Fu Fv).inv) ≫
          (𝟙_ T ◁ (((λ_ Fu).hom ≫ (ρ_ Fu).inv) ▷ Fv)) ≫ (𝟙_ T ◁ (α_ Fu (𝟙_ T) Fv).hom) ≫
          (α_ (𝟙_ T) Fu (𝟙_ T ⊗ Fv)).inv ≫ (e1 ⊗ₘ e2) := by
      congr 1
      exact (quotTensorHom_eval adj c c a₀ b₀).trans (by rw [centerHalfBraiding_tensorUnit]; rfl)
    have hmon : (eqToHom (congrArg QuotCat.to hvc.symm) ▷
          (forgetF FZ).obj ((c ⟶[V] a₀) ⊗ (c ⟶[V] b₀))) ≫
        ((𝟙_ T ⊗ 𝟙_ T) ◁ Functor.OplaxMonoidal.δ (forgetF FZ) u v) ≫
        (α_ (𝟙_ T) (𝟙_ T) (Fu ⊗ Fv)).hom ≫ (𝟙_ T ◁ (α_ (𝟙_ T) Fu Fv).inv) ≫
        (𝟙_ T ◁ (((λ_ Fu).hom ≫ (ρ_ Fu).inv) ▷ Fv)) ≫ (𝟙_ T ◁ (α_ Fu (𝟙_ T) Fv).hom) ≫
        (α_ (𝟙_ T) Fu (𝟙_ T ⊗ Fv)).inv ≫ (e1 ⊗ₘ e2) =
        (λ_ ((forgetF FZ).obj (u ⊗ v))).hom ≫ Functor.OplaxMonoidal.δ (forgetF FZ) u v ≫
          (((λ_ Fu).inv ≫ e1) ⊗ₘ ((λ_ Fv).inv ≫ e2)) := by
      have hδ : (eqToHom (congrArg QuotCat.to hvc.symm) ▷
            (forgetF FZ).obj ((c ⟶[V] a₀) ⊗ (c ⟶[V] b₀))) ≫
          ((𝟙_ T ⊗ 𝟙_ T) ◁ Functor.OplaxMonoidal.δ (forgetF FZ) u v) =
          (𝟙_ T ◁ Functor.OplaxMonoidal.δ (forgetF FZ) u v) ≫ ((λ_ (𝟙_ T)).inv ▷ (Fu ⊗ Fv)) := by
        have hl : eqToHom (congrArg QuotCat.to hvc.symm) = (λ_ (𝟙_ T)).inv :=
          (IsStrictMonoidal.leftUnitor_inv_eq (𝟙_ T)).symm
        rw [hl]
        exact (whisker_exchange (λ_ (𝟙_ T)).inv (Functor.OplaxMonoidal.δ (forgetF FZ) u v)).symm
      have hcoh : (λ_ (𝟙_ T)).inv ▷ (Fu ⊗ Fv) ≫ (α_ (𝟙_ T) (𝟙_ T) (Fu ⊗ Fv)).hom ≫
          (𝟙_ T ◁ (α_ (𝟙_ T) Fu Fv).inv) ≫ (𝟙_ T ◁ (((λ_ Fu).hom ≫ (ρ_ Fu).inv) ▷ Fv)) ≫
          (𝟙_ T ◁ (α_ Fu (𝟙_ T) Fv).hom) ≫ (α_ (𝟙_ T) Fu (𝟙_ T ⊗ Fv)).inv =
          (λ_ (Fu ⊗ Fv)).hom ≫ ((λ_ Fu).inv ⊗ₘ (λ_ Fv).inv) := by monoidal
      have hl1 := congrArg (· ≫ (α_ (𝟙_ T) (𝟙_ T) (Fu ⊗ Fv)).hom ≫
        (𝟙_ T ◁ (α_ (𝟙_ T) Fu Fv).inv) ≫ (𝟙_ T ◁ (((λ_ Fu).hom ≫ (ρ_ Fu).inv) ▷ Fv)) ≫
        (𝟙_ T ◁ (α_ Fu (𝟙_ T) Fv).hom) ≫ (α_ (𝟙_ T) Fu (𝟙_ T ⊗ Fv)).inv ≫ (e1 ⊗ₘ e2)) hδ
      have hl2 := congrArg ((𝟙_ T ◁ Functor.OplaxMonoidal.δ (forgetF FZ) u v) ≫ · ≫ (e1 ⊗ₘ e2))
        hcoh
      have hl3 : (𝟙_ T ◁ Functor.OplaxMonoidal.δ (forgetF FZ) u v) ≫
            ((λ_ (Fu ⊗ Fv)).hom ≫ ((λ_ Fu).inv ⊗ₘ (λ_ Fv).inv)) ≫ (e1 ⊗ₘ e2) =
          (λ_ ((forgetF FZ).obj (u ⊗ v))).hom ≫ Functor.OplaxMonoidal.δ (forgetF FZ) u v ≫
            (((λ_ Fu).inv ≫ e1) ⊗ₘ ((λ_ Fv).inv ≫ e2)) := by
        have hten : ((λ_ Fu).inv ⊗ₘ (λ_ Fv).inv) ≫ (e1 ⊗ₘ e2) =
            (((λ_ Fu).inv ≫ e1) ⊗ₘ ((λ_ Fv).inv ≫ e2)) :=
          tensorHom_comp_tensorHom (λ_ Fu).inv (λ_ Fv).inv e1 e2
        rw [Category.assoc ((λ_ (Fu ⊗ Fv)).hom), hten, ← Category.assoc, leftUnitor_naturality,
          Category.assoc]
      exact (Category.assoc _ _ _).symm.trans (hl1.trans ((Category.assoc _ _ _).trans (by
        simp only [Category.assoc] at hl2 hl3; exact hl2.trans hl3)))
    exact hL.trans (hmon.symm.trans (heval.symm.trans hcast.symm))
  have hμ : Functor.LaxMonoidal.μ (traceFunctor V (QuotCat adj)) X Y =
      quotTensorHom adj c c a₀ b₀ ≫ eHomCast V hvc rfl :=
    traceFunctor_μ V X Y
  exact hμ.trans (heq.symm.trans hrhs.symm)

/-- The composite adjunction `quotTraceAdjunction adj` is monoidal (`Adjunction.IsMonoidal`). -/
noncomputable instance instIsMonoidalQuotTraceAdjunction (adj : forgetF FZ ⊣ R) :
    (quotTraceAdjunction adj).IsMonoidal where
  leftAdjoint_ε := quotTraceAdjunction_leftAdjoint_ε adj
  leftAdjoint_μ := quotTraceAdjunction_leftAdjoint_μ adj

theorem oplaxCenterLift_quotTraceAdjunction_forget_eq (adj : forgetF FZ ⊣ R) :
    oplaxCenterLift (quotTraceAdjunction adj) ⋙
        RevCenter.forget (ForgetEnrichment V (QuotCat adj)) =
      quotLeftAdjoint adj :=
  oplaxCenterLift_forget_eq (quotTraceAdjunction adj)

theorem oplaxCenterLift_quotTraceAdjunction_forget_η (adj : forgetF FZ ⊣ R) :
    Functor.OplaxMonoidal.η (oplaxCenterLift (quotTraceAdjunction adj) ⋙
        RevCenter.forget (ForgetEnrichment V (QuotCat adj))) =
      Functor.OplaxMonoidal.η (quotLeftAdjoint adj) :=
  oplaxCenterLift_forget_η (quotTraceAdjunction adj)

theorem oplaxCenterLift_quotTraceAdjunction_forget_δ (adj : forgetF FZ ⊣ R) (u v : V) :
    Functor.OplaxMonoidal.δ (oplaxCenterLift (quotTraceAdjunction adj) ⋙
        RevCenter.forget (ForgetEnrichment V (QuotCat adj))) u v =
      Functor.OplaxMonoidal.δ (quotLeftAdjoint adj) u v :=
  oplaxCenterLift_forget_δ (quotTraceAdjunction adj) u v

theorem quotToT_map_oplaxCenterLift_η (adj : forgetF FZ ⊣ R) :
    (quotToT adj).map
        (Functor.OplaxMonoidal.η (oplaxCenterLift (quotTraceAdjunction adj))).toHom.f =
      Functor.OplaxMonoidal.η (forgetF FZ) :=
  (congrArg (quotToT adj).map (oplaxCenterLift_η_toHom_f (quotTraceAdjunction adj))).trans
    (quotToT_map_quotLeftAdjoint_η adj)

theorem quotToT_map_oplaxCenterLift_δ (adj : forgetF FZ ⊣ R) (u v : V) :
    (quotToT adj).map
        (Functor.OplaxMonoidal.δ (oplaxCenterLift (quotTraceAdjunction adj)) u v).toHom.f =
      Functor.OplaxMonoidal.δ (forgetF FZ) u v :=
  (congrArg (quotToT adj).map (oplaxCenterLift_δ_toHom_f (quotTraceAdjunction adj) u v)).trans
    (quotToT_map_quotLeftAdjoint_δ adj u v)

private lemma quot_homAdjunction_homEquiv_id (adj : forgetF FZ ⊣ R) (a : QuotCat adj) (v : V) :
    (homAdjunction (quotTraceAdjunction adj) a).homEquiv v
        (ForgetEnrichment.of V a ⊗ (quotLeftAdjoint adj).obj v)
        (𝟙 (ForgetEnrichment.of V a ⊗ (quotLeftAdjoint adj).obj v)) =
      (quotAdj adj a).homEquiv v (a.to ⊗ (forgetF FZ).obj v)
        (𝟙 (a.to ⊗ (forgetF FZ).obj v) : (quotLeftMul FZ a).obj v ⟶ _) := by
  apply quotHom_ext_of_mate adj a (QuotCat.of (a.to ⊗ (forgetF FZ).obj v))
  have hrhs : (a.to ◁ (forgetF FZ).map ((quotAdj adj a).homEquiv v (a.to ⊗ (forgetF FZ).obj v)
        (𝟙 (a.to ⊗ (forgetF FZ).obj v) : (quotLeftMul FZ a).obj v ⟶ _))) ≫
      quotEvalMor adj a (QuotCat.of (a.to ⊗ (forgetF FZ).obj v)) =
      𝟙 (a.to ⊗ (forgetF FZ).obj v) := by
    rw [← quotAdj_homEquiv_symm_eq]
    exact ((quotAdj adj a).homEquiv v (a.to ⊗ (forgetF FZ).obj v)).symm_apply_apply _
  refine Eq.trans ?_ hrhs.symm
  let c : QuotCat adj := QuotCat.of (𝟙_ T)
  let d : QuotCat adj := QuotCat.of ((forgetF FZ).obj v)
  let u : v ⟶ (c ⟶[V] d) := (quotTraceAdjunction adj).unit.app v
  have htv : QuotCat.of (adj := adj) (a.to ⊗ c.to) = a := tensor_vUnit V a
  have hm : (homAdjunction (quotTraceAdjunction adj) a).homEquiv v
        (ForgetEnrichment.of V a ⊗ (quotLeftAdjoint adj).obj v)
        (𝟙 (ForgetEnrichment.of V a ⊗ (quotLeftAdjoint adj).obj v)) =
      (λ_ v).inv ≫ (eId V a ⊗ₘ u) ≫ quotTensorHom adj a c a d ≫ eHomCast V htv rfl :=
    mate_id_leftMul (quotTraceAdjunction adj) a v
  have h1 : (a.to ◁ (forgetF FZ).map ((homAdjunction (quotTraceAdjunction adj) a).homEquiv v
        (ForgetEnrichment.of V a ⊗ (quotLeftAdjoint adj).obj v)
        (𝟙 (ForgetEnrichment.of V a ⊗ (quotLeftAdjoint adj).obj v)))) ≫
      quotEvalMor adj a (QuotCat.of (a.to ⊗ (forgetF FZ).obj v)) =
      (a.to ◁ (forgetF FZ).map (λ_ v).inv) ≫
        (a.to ◁ (forgetF FZ).map (eId V a ⊗ₘ u)) ≫
        (a.to ◁ (forgetF FZ).map (quotTensorHom adj a c a d)) ≫
        (a.to ◁ (forgetF FZ).map (eHomCast V htv (rfl : QuotCat.of (a.to ⊗ d.to) = _))) ≫
        quotEvalMor adj a (QuotCat.of (a.to ⊗ d.to)) := by
    have hmc1 : (forgetF FZ).map (((λ_ v).inv ≫ (eId V a ⊗ₘ u) ≫
          quotTensorHom adj a c a d ≫ eHomCast V htv (rfl : QuotCat.of (a.to ⊗ d.to) = _) :
          v ⟶ (a ⟶[V] QuotCat.of (a.to ⊗ d.to)))) =
        (forgetF FZ).map (λ_ v).inv ≫ (forgetF FZ).map (eId V a ⊗ₘ u) ≫
          (forgetF FZ).map (quotTensorHom adj a c a d) ≫
          (forgetF FZ).map (eHomCast V htv (rfl : QuotCat.of (a.to ⊗ d.to) = _)) := by
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        CategoryTheory.Functor.map_comp]
    have hm1 : (forgetF FZ).map ((homAdjunction (quotTraceAdjunction adj) a).homEquiv v
          (ForgetEnrichment.of V a ⊗ (quotLeftAdjoint adj).obj v)
          (𝟙 (ForgetEnrichment.of V a ⊗ (quotLeftAdjoint adj).obj v))) =
        (forgetF FZ).map (λ_ v).inv ≫ (forgetF FZ).map (eId V a ⊗ₘ u) ≫
          (forgetF FZ).map (quotTensorHom adj a c a d) ≫
          (forgetF FZ).map (eHomCast V htv (rfl : QuotCat.of (a.to ⊗ d.to) = _)) :=
      (congrArg (forgetF FZ).map hm).trans hmc1
    exact (congrArg (fun k ↦ (a.to ◁ k) ≫ quotEvalMor adj a (QuotCat.of (a.to ⊗ d.to)))
      hm1).trans (by simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc])
  have hcast : (a.to ◁ (forgetF FZ).map (eHomCast V htv
        (rfl : QuotCat.of (a.to ⊗ d.to) = _))) ≫
        quotEvalMor adj a (QuotCat.of (a.to ⊗ d.to)) =
      (eqToHom (congrArg QuotCat.to htv.symm) ▷
          (forgetF FZ).obj (QuotCat.of (a.to ⊗ c.to) ⟶[V] QuotCat.of (a.to ⊗ d.to))) ≫
        quotEvalMor adj (QuotCat.of (a.to ⊗ c.to)) (QuotCat.of (a.to ⊗ d.to)) :=
    quotEvalMor_eHomCast_dom adj htv
  have h2 : (a.to ◁ (forgetF FZ).map (λ_ v).inv) ≫
        (a.to ◁ (forgetF FZ).map (eId V a ⊗ₘ u)) ≫
        (a.to ◁ (forgetF FZ).map (quotTensorHom adj a c a d)) ≫
        (a.to ◁ (forgetF FZ).map (eHomCast V htv (rfl : QuotCat.of (a.to ⊗ d.to) = _))) ≫
        quotEvalMor adj a (QuotCat.of (a.to ⊗ d.to)) =
      (eqToHom (congrArg QuotCat.to htv.symm) ▷ (forgetF FZ).obj v) ≫
        ((a.to ⊗ 𝟙_ T) ◁ (forgetF FZ).map (λ_ v).inv) ≫
        ((a.to ⊗ c.to) ◁ (forgetF FZ).map ((eId V a ⊗ₘ u) ≫ quotTensorHom adj a c a d)) ≫
        quotEvalMor adj (QuotCat.of (a.to ⊗ c.to)) (QuotCat.of (a.to ⊗ d.to)) := by
    rw [hcast, ← whisker_exchange_assoc, ← whisker_exchange_assoc, CategoryTheory.Functor.map_comp,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
  let X := (forgetF FZ).obj v
  let η := Functor.OplaxMonoidal.η (forgetF FZ)
  have h3 : (eqToHom (congrArg QuotCat.to htv.symm) ▷ (forgetF FZ).obj v) ≫
        ((a.to ⊗ 𝟙_ T) ◁ (forgetF FZ).map (λ_ v).inv) ≫
        ((a.to ⊗ c.to) ◁ (forgetF FZ).map ((eId V a ⊗ₘ u) ≫ quotTensorHom adj a c a d)) ≫
        quotEvalMor adj (QuotCat.of (a.to ⊗ c.to)) (QuotCat.of (a.to ⊗ d.to)) =
      ((ρ_ a.to).inv ▷ X) ≫ ((a.to ⊗ 𝟙_ T) ◁ (forgetF FZ).map (λ_ v).inv) ≫
        ((a.to ⊗ 𝟙_ T) ◁ Functor.OplaxMonoidal.δ (forgetF FZ) (𝟙_ V) v) ≫
        (α_ a.to (𝟙_ T) ((forgetF FZ).obj (𝟙_ V) ⊗ X)).hom ≫
        (a.to ◁ (α_ (𝟙_ T) ((forgetF FZ).obj (𝟙_ V)) X).inv) ≫
        (a.to ◁ (((λ_ ((forgetF FZ).obj (𝟙_ V))).hom ≫ (ρ_ ((forgetF FZ).obj (𝟙_ V))).inv) ▷ X)) ≫
        (a.to ◁ (α_ ((forgetF FZ).obj (𝟙_ V)) (𝟙_ T) X).hom) ≫
        (α_ a.to ((forgetF FZ).obj (𝟙_ V)) (𝟙_ T ⊗ X)).inv ≫
        ((((a.to ◁ η) ≫ (ρ_ a.to).hom) ▷ (𝟙_ T ⊗ X)) ≫ (a.to ◁ (λ_ X).hom)) := by
    have hu_ev : (c.to ◁ (forgetF FZ).map u) ≫ quotEvalMor adj c d =
        (λ_ ((forgetF FZ).obj v)).hom := quotEvalMor_quotTraceAdjunction_unit adj v
    have hρ : eqToHom (congrArg QuotCat.to htv.symm) = (ρ_ a.to).inv :=
      (IsStrictMonoidal.rightUnitor_inv_eq a.to).symm
    rw [quotTensorHom_mate_tensorHom_local adj (eId V a) u, QuotCat.eId_def,
      quotAdj_homEquiv_symm_quotUnit, hu_ev, hρ, centerHalfBraiding_tensorUnit,
      tensorHom_def ((a.to ◁ η) ≫ (ρ_ a.to).hom) (λ_ X).hom]
  have hmon : ((ρ_ a.to).inv ▷ X) ≫ ((a.to ⊗ 𝟙_ T) ◁ (forgetF FZ).map (λ_ v).inv) ≫
        ((a.to ⊗ 𝟙_ T) ◁ Functor.OplaxMonoidal.δ (forgetF FZ) (𝟙_ V) v) ≫
        (α_ a.to (𝟙_ T) ((forgetF FZ).obj (𝟙_ V) ⊗ X)).hom ≫
        (a.to ◁ (α_ (𝟙_ T) ((forgetF FZ).obj (𝟙_ V)) X).inv) ≫
        (a.to ◁ (((λ_ ((forgetF FZ).obj (𝟙_ V))).hom ≫
          (ρ_ ((forgetF FZ).obj (𝟙_ V))).inv) ▷ X)) ≫
        (a.to ◁ (α_ ((forgetF FZ).obj (𝟙_ V)) (𝟙_ T) X).hom) ≫
        (α_ a.to ((forgetF FZ).obj (𝟙_ V)) (𝟙_ T ⊗ X)).inv ≫
        ((((a.to ◁ η) ≫ (ρ_ a.to).hom) ▷ (𝟙_ T ⊗ X)) ≫ (a.to ◁ (λ_ X).hom)) =
      𝟙 (a.to ⊗ X) := by
    rw [comp_whiskerRight (a.to ◁ η) (ρ_ a.to).hom]
    simp only [Category.assoc]
    slice_lhs 8 9 => rw [← associator_inv_naturality_middle]
    slice_lhs 7 8 => rw [← MonoidalCategory.whiskerLeft_comp, ← associator_naturality_left,
      MonoidalCategory.whiskerLeft_comp]
    slice_lhs 6 7 =>
      rw [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight, Category.assoc,
        ← rightUnitor_inv_naturality, ← Category.assoc, ← leftUnitor_naturality, Category.assoc,
        unitors_equal, Iso.hom_inv_id, Category.comp_id]
    slice_lhs 5 6 => rw [← MonoidalCategory.whiskerLeft_comp, ← associator_inv_naturality_middle,
      MonoidalCategory.whiskerLeft_comp]
    slice_lhs 4 5 => rw [← associator_naturality_right]
    slice_lhs 2 4 => rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← Functor.OplaxMonoidal.left_unitality]
    monoidal
  exact h1.trans (h2.trans (h3.trans hmon))

/-- Compatibility of `(homAdjunction (quotTraceAdjunction adj) a).homEquiv` with `quotAdj adj a`
and `quotToT adj` (used in Section 7 to compare half-braidings). -/
theorem homAdjunction_homEquiv_eq_quotAdj (adj : forgetF FZ ⊣ R) (a : QuotCat adj)
    (v : V) (B : ForgetEnrichment V (QuotCat adj))
    (f : ForgetEnrichment.of V a ⊗ (quotLeftAdjoint adj).obj v ⟶ B) :
    (homAdjunction (quotTraceAdjunction adj) a).homEquiv v B f =
      (quotAdj adj a).homEquiv v (ForgetEnrichment.to V B).to ((quotToT adj).map f) := by
  have heq := homAdjunction_homEquiv_eq_mate_id (quotTraceAdjunction adj) a f
  have hid := quot_homAdjunction_homEquiv_id adj a v
  let x₀ : QuotCat adj := QuotCat.of (a.to ⊗ (forgetF FZ).obj v)
  let y₀ : QuotCat adj := ForgetEnrichment.to V B
  have hpost : postCompHom V a (ForgetEnrichment.homTo V f) =
      (quotRightHom R a).map ((quotToT adj).map f) := by
    rw [← ofTHom_quotToT_map adj f]
    exact postCompHom_ofTHom adj a (x₀ := x₀) (y₀ := y₀) ((quotToT adj).map f)
  have hcomp : ((quotAdj adj a).homEquiv v x₀.to (𝟙 x₀.to)) ≫
        (quotRightHom R a).map ((quotToT adj).map f) =
      (quotAdj adj a).homEquiv v y₀.to ((quotToT adj).map f) :=
    ((quotAdj_homEquiv_comp adj a x₀ y₀ (𝟙 x₀.to) ((quotToT adj).map f)).symm).trans
      (congrArg ((quotAdj adj a).homEquiv v y₀.to) (Category.id_comp ((quotToT adj).map f)))
  refine heq.trans ?_
  change (homAdjunction (quotTraceAdjunction adj) a).homEquiv v
      (ForgetEnrichment.of V a ⊗ (quotLeftAdjoint adj).obj v)
      (𝟙 (ForgetEnrichment.of V a ⊗ (quotLeftAdjoint adj).obj v)) ≫
      postCompHom V a (ForgetEnrichment.homTo V f) = _
  rw [hid, hpost]
  exact hcomp

theorem quotToT_map_homAdjunction_homEquiv_symm (adj : forgetF FZ ⊣ R) (a : QuotCat adj)
    (v : V) (B : ForgetEnrichment V (QuotCat adj))
    (g : v ⟶ (a ⟶[V] ForgetEnrichment.to V B)) :
    (quotToT adj).map (((homAdjunction (quotTraceAdjunction adj) a).homEquiv v B).symm
        (g : v ⟶ (homFromFunctor V a).obj B)) =
      ((quotAdj adj a).homEquiv v (ForgetEnrichment.to V B).to).symm g := by
  apply ((quotAdj adj a).homEquiv v (ForgetEnrichment.to V B).to).injective
  let g' : v ⟶ (homFromFunctor V a).obj B := g
  have h := homAdjunction_homEquiv_eq_quotAdj adj a v B
    (((homAdjunction (quotTraceAdjunction adj) a).homEquiv v B).symm g')
  exact h.symm.trans ((((homAdjunction (quotTraceAdjunction adj) a).homEquiv v B).apply_symm_apply
    g').trans (((quotAdj adj a).homEquiv v (ForgetEnrichment.to V B).to).apply_symm_apply g).symm)

theorem quotToT_map_evalMor (adj : forgetF FZ ⊣ R) (a b : QuotCat adj) :
    (quotToT adj).map (evalMor (quotTraceAdjunction adj) a b) = quotEvalMor adj a b := by
  have hev : evalMor (quotTraceAdjunction adj) a b =
      ((homAdjunction (quotTraceAdjunction adj) a).homEquiv (a ⟶[V] b)
        (ForgetEnrichment.of V b)).symm (𝟙 (a ⟶[V] b) : (a ⟶[V] b) ⟶
          (homFromFunctor V a).obj (ForgetEnrichment.of V b)) :=
    evalMor_eq_homEquiv_symm_id (quotTraceAdjunction adj) a b
  exact (congrArg (quotToT adj).map hev).trans
    ((quotToT_map_homAdjunction_homEquiv_symm adj a (a ⟶[V] b) (ForgetEnrichment.of V b)
      (𝟙 (a ⟶[V] b))).trans (quotAdj_homEquiv_symm_id adj a b))

end WithIsoEta

end MonoidalEquivAndCompositeAdjunction

end Papers.arxiv_1701_00567
