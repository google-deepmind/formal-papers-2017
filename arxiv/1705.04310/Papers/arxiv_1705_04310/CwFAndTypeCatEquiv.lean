module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Ahrens, Peter LeFanu Lumsdaine,
   and Vladimir Voevodsky, "Categorical structures for type theory in univalent foundations",
   arXiv:1705.04310v2 (2018-09-08; Logical Methods in Computer Science 14(3), 2018,
   DOI: 10.23638/LMCS-14(3:18)2018), https://arxiv.org/abs/1705.04310. Original paper copyright
   (c) 2017-2018 Benedikt Ahrens, Peter LeFanu Lumsdaine, and Vladimir Voevodsky, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1705_04310.TermAndQQMorphismEquiv

/-!
# Equivalence between Categories with Families and Split Type-Categories

Formalization of the equivalence between Fiore-style categories with families and split
type-categories over an arbitrary category `C`, from Section 3.2 of Benedikt Ahrens,
Peter LeFanu Lumsdaine, and Vladimir Voevodsky, *Categorical structures for type theory in
univalent foundations* (`arXiv:1705.04310v2`, `ALV1-lmcs.tex`, 2018-09-08).

Building on the fiberwise equivalence between term-structures and `q`-morphism structures over a
fixed `ObjExtStructure C` established in `Papers.arxiv_1705_04310.TermAndQQMorphismEquiv`, we
assemble both:
- the fiberwise-strict groupoid equivalence `CwFStrictObj C ≌ Discrete (SplitTypeCatStructure C)`
  and quotient bijection `Quotient (cwfStrictSetoid C) ≃ SplitTypeCatStructure C` (varying only
  the term presheaf over a fixed object extension structure), and
- the full groupoid equivalence `CwFObj C ≌ SplitTypeCatObj C` and quotient bijection
  `Quotient (cwfSetoid C) ≃ Quotient (splitTypeCatSetoid C)` up to full isomorphism of CwF
  structures and split type-category structures on `C`.

## Main declarations

- **Isomorphisms and groupoids**: `CwFIso`, `SplitTypeCatIso`, `CwFStrictIso`, `CwFStrictObj`,
  `cwfStrictSetoid`, `CwFObj`, `cwfSetoid`, `SplitTypeCatObj`, `splitTypeCatSetoid`.
- **Equivalences**: `cwfToSplitTypeCat`, `splitTypeCatToCwF`,
  `cwfToSplitTypeCat_splitTypeCatToCwF`, `cwfStrictGroupoidEquivSplitTypeCat`,
  `cwfStrictQuotientEquivSplitTypeCat`, `cwfGroupoidEquivSplitTypeCatGroupoid`,
  `cwfQuotientEquivSplitTypeCat`.

## Source correspondence

Corresponds to `ALV1-lmcs.tex` (`arXiv:1705.04310v2`, 2018-09-08), Section 3.2 (lines 665–677):
- Problem 3.18 (`problem:equiv_sty_cwf`) and Construction 3.19 (`weq_sty_cwf`):
  `cwfStrictGroupoidEquivSplitTypeCat`, `cwfStrictQuotientEquivSplitTypeCat`,
  `cwfGroupoidEquivSplitTypeCatGroupoid`, `cwfQuotientEquivSplitTypeCat`.
-/

public section

namespace Papers.arxiv_1705_04310

open CategoryTheory Opposite

universe v u

section Problem18

variable {C : Type u} [Category.{v} C]

/-- An isomorphism between two CwF structures `K₁` and `K₂` on `C`. -/
structure CwFIso (K₁ K₂ : CwFStructure C) : Type (max u v) where
  /-- Natural isomorphism between the type presheaves. -/
  tyIso : K₁.ty ≅ K₂.ty
  /-- Natural isomorphism between the term presheaves. -/
  tmIso : K₁.tm ≅ K₂.tm
  /-- Compatibility with the typing projections `p`. -/
  p_comm : tmIso.hom ≫ K₂.p = K₁.p ≫ tyIso.hom
  /-- Isomorphisms between extended contexts over corresponding types. -/
  extIso : ∀ {Γ : C} (A : K₁.ty.obj (op Γ)),
    K₁.ext Γ A ≅ K₂.ext Γ (tyIso.hom.app (op Γ) A)
  /-- Compatibility with the display projections `π`. -/
  π_comm : ∀ {Γ : C} (A : K₁.ty.obj (op Γ)),
    (extIso A).hom ≫ K₂.π (tyIso.hom.app (op Γ) A) = K₁.π A
  /-- Compatibility with the generic variable terms `te`. -/
  te_comm : ∀ {Γ : C} (A : K₁.ty.obj (op Γ)),
    tmIso.hom.app (op (K₁.ext Γ A)) (K₁.te A) =
      K₂.tm.map (extIso A).hom.op (K₂.te (tyIso.hom.app (op Γ) A))

private lemma cwf_te_compextcompare (K : CwFStructure C) {Γ : C} {A B : K.ty.obj (op Γ)}
    (e : A = B) : K.tm.map (compextcompare K.ext e).hom.op (K.te B) = K.te A := by
  cases e; simp

private lemma cwfIso_extIso_congr_inv {K₁ K₂ : CwFStructure C} (e : CwFIso K₁ K₂) {Γ : C}
    {A₁ A₂ : K₁.ty.obj (op Γ)} (h : A₁ = A₂) :
    (compextcompare K₂.ext (congrArg (e.tyIso.hom.app (op Γ)) h)).hom ≫ (e.extIso A₂).inv =
      (e.extIso A₁).inv ≫ (compextcompare K₁.ext h).hom := by
  cases h; simp

/-- Canonical term-structure over `K.toObjExt` extracted directly from `K : CwFStructure C`. -/
@[expose] def cwfTerm (K : CwFStructure C) : TermStructure K.toObjExt :=
  ⟨K.tm, K.p, K.te, K.p_te, K.isPullback⟩

/-- Two CwF isomorphisms are equal whenever their type isomorphisms and context-extension
isomorphisms coincide (up to `compextcompare`). -/
lemma CwFIso.ext_ty_ext {K₁ K₂ : CwFStructure C} {e₁ e₂ : CwFIso K₁ K₂}
    (hty : e₁.tyIso = e₂.tyIso)
    (hext : ∀ {Γ : C} (A : K₁.ty.obj (op Γ)),
      (e₁.extIso A).hom ≫ (compextcompare K₂.ext
        (congrArg (fun (i : K₁.ty ≅ K₂.ty) ↦ i.hom.app (op Γ) A) hty)).hom =
        (e₂.extIso A).hom) :
    e₁ = e₂ := by
  obtain ⟨ty₁, tm₁, p₁, ext₁, π₁, te₁⟩ := e₁
  obtain ⟨ty₂, tm₂, p₂, ext₂, π₂, te₂⟩ := e₂
  simp only at hty; subst hty
  have hext' : @ext₁ = @ext₂ := funext fun _ ↦ funext fun A ↦ Iso.ext (by simpa using hext A)
  subst hext'
  have htm : tm₁ = tm₂ := Iso.ext (natTrans_from_term_eq_of_app_te (cwfTerm K₁)
    fun A ↦ (te₁ A).trans (te₂ A).symm)
  subst htm; rfl

/-- Heterogeneous variant of `CwFIso.ext_ty_ext` avoiding explicit `compextcompare`. -/
lemma CwFIso.ext_ty_ext_rfl {K₁ K₂ : CwFStructure C} {e₁ e₂ : CwFIso K₁ K₂}
    (hty : e₁.tyIso = e₂.tyIso)
    (hext : ∀ {Γ : C} (A : K₁.ty.obj (op Γ)), HEq (e₁.extIso A).hom (e₂.extIso A).hom) :
    e₁ = e₂ := by
  refine CwFIso.ext_ty_ext hty fun {Γ} A ↦ ?_
  have hc : ∀ {B₁ B₂ : K₂.ty.obj (op Γ)} (e : B₁ = B₂)
      {f : K₁.ext Γ A ⟶ K₂.ext Γ B₁} {g : K₁.ext Γ A ⟶ K₂.ext Γ B₂},
      HEq f g → f ≫ (compextcompare K₂.ext e).hom = g := by
    rintro _ _ rfl f g hfg; rw [eq_of_heq hfg, compextcompare_refl, Iso.refl_hom, Category.comp_id]
  exact hc _ (hext A)

/-- Variant of `CwFIso.ext_ty_ext` taking a pointwise type-isomorphism equality `h₁`. -/
lemma CwFIso.ext_ty_ext_with {K₁ K₂ : CwFStructure C} {e₁ e₂ : CwFIso K₁ K₂}
    (hty : e₁.tyIso = e₂.tyIso)
    (h₁ : ∀ {Γ : C} (A : K₁.ty.obj (op Γ)), e₁.tyIso.hom.app (op Γ) A = e₂.tyIso.hom.app (op Γ) A)
    (hext : ∀ {Γ : C} (A : K₁.ty.obj (op Γ)),
      (e₁.extIso A).hom ≫ (compextcompare K₂.ext (h₁ A)).hom = (e₂.extIso A).hom) :
    e₁ = e₂ := CwFIso.ext_ty_ext hty hext

/-- Identity isomorphism on a CwF structure `K`. -/
@[expose] def CwFIso.refl (K : CwFStructure C) : CwFIso K K :=
  ⟨Iso.refl K.ty, Iso.refl K.tm, by simp, fun _ ↦ Iso.refl _, fun _ ↦ Category.id_comp _,
    fun _ ↦ by simp⟩

@[simp]
lemma CwFIso.refl_tyIso (K : CwFStructure C) : (CwFIso.refl K).tyIso = Iso.refl K.ty := rfl

@[simp]
lemma CwFIso.refl_tmIso (K : CwFStructure C) : (CwFIso.refl K).tmIso = Iso.refl K.tm := rfl

@[simp]
lemma CwFIso.refl_extIso (K : CwFStructure C) {Γ : C} (A : K.ty.obj (op Γ)) :
    (CwFIso.refl K).extIso A = Iso.refl (K.ext Γ A) := rfl

/-- Inverse of a CwF isomorphism. -/
@[expose] def CwFIso.symm {K₁ K₂ : CwFStructure C} (e : CwFIso K₁ K₂) : CwFIso K₂ K₁ where
  tyIso := e.tyIso.symm
  tmIso := e.tmIso.symm
  p_comm := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, e.p_comm, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  extIso {Γ} B := compextcompare K₂.ext (by simp) ≪≫ (e.extIso (e.tyIso.inv.app (op Γ) B)).symm
  π_comm {Γ} B := by
    dsimp only [Iso.trans_hom, Iso.symm_hom]
    have hπ := congrArg ((e.extIso (e.tyIso.inv.app (op Γ) B)).inv ≫ ·)
      (e.π_comm (e.tyIso.inv.app (op Γ) B))
    dsimp only at hπ
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at hπ
    rw [Category.assoc, ← hπ, compextcompare_comp_proj]
  te_comm {Γ} B := by
    dsimp only [Iso.trans_hom, Iso.symm_hom]
    let A : K₁.ty.obj (op Γ) := e.tyIso.inv.app (op Γ) B
    have hB : e.tyIso.hom.app (op Γ) A = B := by
      change (e.tyIso.inv ≫ e.tyIso.hom).app (op Γ) B = B; simp
    have hte := congrArg (K₂.tm.map (e.extIso A).inv.op) (e.te_comm A).symm
    rw [← Functor.map_comp_apply, ← op_comp, Iso.inv_hom_id, op_id,
      CategoryTheory.Functor.map_id,
      types_id_apply] at hte
    have hte' := congrArg (K₂.tm.map (compextcompare K₂.ext hB.symm).hom.op) hte
    rw [cwf_te_compextcompare K₂ hB.symm, ← Functor.map_comp_apply, ← op_comp,
      ← NatTrans.naturality_apply e.tmIso.hom] at hte'
    simpa [← NatTrans.comp_app] using (congrArg (e.tmIso.inv.app (op (K₂.ext Γ B))) hte'.symm).symm

@[simp]
lemma CwFIso.symm_tyIso {K₁ K₂ : CwFStructure C} (e : CwFIso K₁ K₂) :
    e.symm.tyIso = e.tyIso.symm := rfl

@[simp]
lemma CwFIso.symm_tmIso {K₁ K₂ : CwFStructure C} (e : CwFIso K₁ K₂) :
    e.symm.tmIso = e.tmIso.symm := rfl

/-- Composition of CwF isomorphisms. -/
@[expose] def CwFIso.trans {K₁ K₂ K₃ : CwFStructure C} (e₁ : CwFIso K₁ K₂) (e₂ : CwFIso K₂ K₃) :
    CwFIso K₁ K₃ where
  tyIso := e₁.tyIso ≪≫ e₂.tyIso
  tmIso := e₁.tmIso ≪≫ e₂.tmIso
  p_comm := by
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, e₂.p_comm, ← Category.assoc, e₁.p_comm,
      Category.assoc]
  extIso {Γ} A := e₁.extIso A ≪≫ e₂.extIso (e₁.tyIso.hom.app (op Γ) A)
  π_comm {Γ} A := by
    dsimp only [Iso.trans_hom, NatTrans.comp_app, types_comp_apply]
    rw [Category.assoc, e₂.π_comm, e₁.π_comm]
  te_comm {Γ} A := by
    dsimp only [Iso.trans_hom, NatTrans.comp_app, types_comp_apply]
    rw [e₁.te_comm A, NatTrans.naturality_apply, e₂.te_comm, ← Functor.map_comp_apply, ← op_comp]

@[simp]
lemma CwFIso.trans_tyIso {K₁ K₂ K₃ : CwFStructure C}
    (e₁ : CwFIso K₁ K₂) (e₂ : CwFIso K₂ K₃) :
    (e₁.trans e₂).tyIso = e₁.tyIso ≪≫ e₂.tyIso := rfl

@[simp]
lemma CwFIso.trans_tmIso {K₁ K₂ K₃ : CwFStructure C}
    (e₁ : CwFIso K₁ K₂) (e₂ : CwFIso K₂ K₃) :
    (e₁.trans e₂).tmIso = e₁.tmIso ≪≫ e₂.tmIso := rfl

@[simp]
lemma CwFIso.trans_extIso {K₁ K₂ K₃ : CwFStructure C}
    (e₁ : CwFIso K₁ K₂) (e₂ : CwFIso K₂ K₃) {Γ : C} (A : K₁.ty.obj (op Γ)) :
    (e₁.trans e₂).extIso A = e₁.extIso A ≪≫ e₂.extIso (e₁.tyIso.hom.app (op Γ) A) := rfl

/-- An isomorphism between two split type-category structures `S₁` and `S₂` on `C`. -/
structure SplitTypeCatIso (S₁ S₂ : SplitTypeCatStructure C) : Type (max u v) where
  /-- Natural isomorphism between the underlying type presheaves. -/
  tyIso : S₁.toObjExt.ty ≅ S₂.toObjExt.ty
  /-- Isomorphisms between extended contexts over corresponding types. -/
  extIso : ∀ {Γ : C} (A : S₁.toObjExt.ty.obj (op Γ)),
    S₁.toObjExt.ext Γ A ≅ S₂.toObjExt.ext Γ (tyIso.hom.app (op Γ) A)
  /-- Compatibility with the display projections `π`. -/
  π_comm : ∀ {Γ : C} (A : S₁.toObjExt.ty.obj (op Γ)),
    (extIso A).hom ≫ S₂.toObjExt.π (tyIso.hom.app (op Γ) A) = S₁.toObjExt.π A
  /-- Compatibility with the lifted `q` morphisms. -/
  q_comm : ∀ {Γ' Γ : C} (f : Γ' ⟶ Γ) (A : S₁.toObjExt.ty.obj (op Γ)),
    (extIso (S₁.toObjExt.ty.map f.op A)).hom ≫
        (compextcompare S₂.toObjExt.ext (NatTrans.naturality_apply tyIso.hom f.op A)).hom ≫
        S₂.toTypeCat.q f (tyIso.hom.app (op Γ) A) =
      S₁.toTypeCat.q f A ≫ (extIso A).hom

private lemma splitTypeCat_q_congr_ty (S : SplitTypeCatStructure C) {Γ' Γ : C} (f : Γ' ⟶ Γ)
    {A₁ A₂ : S.toObjExt.ty.obj (op Γ)} (h : A₁ = A₂) :
    (compextcompare S.toObjExt.ext (congrArg (S.toObjExt.ty.map f.op) h)).hom ≫
        S.toTypeCat.q f A₂ = S.toTypeCat.q f A₁ ≫ (compextcompare S.toObjExt.ext h).hom := by
  cases h; rw [compextcompare_refl, compextcompare_refl, Iso.refl_hom]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Two split type-category isomorphisms are equal whenever their type isomorphisms and
context-extension isomorphisms coincide (up to `compextcompare`). -/
lemma SplitTypeCatIso.ext_eq {S₁ S₂ : SplitTypeCatStructure C} {e₁ e₂ : SplitTypeCatIso S₁ S₂}
    (hty : e₁.tyIso = e₂.tyIso)
    (hext : ∀ {Γ : C} (A : S₁.toObjExt.ty.obj (op Γ)),
      (e₁.extIso A).hom ≫ (compextcompare S₂.toObjExt.ext
        (congrArg (fun (i : S₁.toObjExt.ty ≅ S₂.toObjExt.ty) ↦ i.hom.app (op Γ) A) hty)).hom =
        (e₂.extIso A).hom) : e₁ = e₂ := by
  obtain ⟨ty₁, ext₁, π₁, q₁⟩ := e₁; obtain ⟨ty₂, ext₂, π₂, q₂⟩ := e₂
  simp only at hty; subst hty
  have hext' : @ext₁ = @ext₂ := funext fun _ ↦ funext fun A ↦ by
    have h := hext A; dsimp only at h
    rw [compextcompare_refl, Iso.refl_hom, Category.comp_id] at h; exact Iso.ext h
  subst hext'; rfl

/-- Heterogeneous variant of `SplitTypeCatIso.ext_eq` avoiding explicit `compextcompare`. -/
lemma SplitTypeCatIso.ext_eq_rfl {S₁ S₂ : SplitTypeCatStructure C}
    {e₁ e₂ : SplitTypeCatIso S₁ S₂} (hty : e₁.tyIso = e₂.tyIso)
    (hext : ∀ {Γ : C} (A : S₁.toObjExt.ty.obj (op Γ)), HEq (e₁.extIso A).hom (e₂.extIso A).hom) :
    e₁ = e₂ := by
  refine SplitTypeCatIso.ext_eq hty fun {Γ} A ↦ ?_
  have hc : ∀ {B₁ B₂ : S₂.toObjExt.ty.obj (op Γ)} (e : B₁ = B₂)
      {f : S₁.toObjExt.ext Γ A ⟶ S₂.toObjExt.ext Γ B₁}
      {g : S₁.toObjExt.ext Γ A ⟶ S₂.toObjExt.ext Γ B₂},
      HEq f g → f ≫ (compextcompare S₂.toObjExt.ext e).hom = g := by
    rintro _ _ rfl f g hfg; rw [eq_of_heq hfg, compextcompare_refl, Iso.refl_hom, Category.comp_id]
  exact hc _ (hext A)

/-- Variant of `SplitTypeCatIso.ext_eq` taking a pointwise type-isomorphism equality `h₁`. -/
lemma SplitTypeCatIso.ext_eq_with {S₁ S₂ : SplitTypeCatStructure C}
    {e₁ e₂ : SplitTypeCatIso S₁ S₂} (hty : e₁.tyIso = e₂.tyIso)
    (h₁ : ∀ {Γ : C} (A : S₁.toObjExt.ty.obj (op Γ)),
      e₁.tyIso.hom.app (op Γ) A = e₂.tyIso.hom.app (op Γ) A)
    (hext : ∀ {Γ : C} (A : S₁.toObjExt.ty.obj (op Γ)),
      (e₁.extIso A).hom ≫ (compextcompare S₂.toObjExt.ext (h₁ A)).hom = (e₂.extIso A).hom) :
    e₁ = e₂ := SplitTypeCatIso.ext_eq hty hext

/-- Identity isomorphism on a split type-category structure `S`. -/
@[expose] def SplitTypeCatIso.refl (S : SplitTypeCatStructure C) : SplitTypeCatIso S S where
  tyIso := Iso.refl S.toObjExt.ty
  extIso _ := Iso.refl _
  π_comm _ := Category.id_comp _
  q_comm _ _ := by
    dsimp only [Iso.refl_hom, NatTrans.id_app, types_id_apply]
    rw [compextcompare_refl, Iso.refl_hom]
    change (𝟙 _ ≫ 𝟙 _ ≫ S.toTypeCat.q _ _) = S.toTypeCat.q _ _ ≫ 𝟙 _
    rw [Category.id_comp, Category.id_comp, Category.comp_id]

private lemma splitTypeCatIso_extIso_congr {S₁ S₂ : SplitTypeCatStructure C}
    (e : SplitTypeCatIso S₁ S₂) {Γ : C} {A₁ A₂ : S₁.toObjExt.ty.obj (op Γ)} (h : A₁ = A₂) :
    (e.extIso A₁).hom ≫ (compextcompare S₂.toObjExt.ext (congrArg (e.tyIso.hom.app (op Γ)) h)).hom =
      (compextcompare S₁.toObjExt.ext h).hom ≫ (e.extIso A₂).hom := by
  cases h; rw [compextcompare_refl, compextcompare_refl, Iso.refl_hom, Iso.refl_hom,
    Category.comp_id, Category.id_comp]

private lemma splitTypeCatIso_extIso_congr_inv {S₁ S₂ : SplitTypeCatStructure C}
    (e : SplitTypeCatIso S₁ S₂) {Γ : C} {A₁ A₂ : S₁.toObjExt.ty.obj (op Γ)} (h : A₁ = A₂) :
    (compextcompare S₂.toObjExt.ext (congrArg (e.tyIso.hom.app (op Γ)) h)).hom ≫
        (e.extIso A₂).inv = (e.extIso A₁).inv ≫ (compextcompare S₁.toObjExt.ext h).hom := by
  cases h; rw [compextcompare_refl, compextcompare_refl, Iso.refl_hom, Iso.refl_hom,
    Category.id_comp, Category.comp_id]

/-- Inverse of a split type-category isomorphism. -/
@[expose] def SplitTypeCatIso.symm {S₁ S₂ : SplitTypeCatStructure C} (e : SplitTypeCatIso S₁ S₂) :
    SplitTypeCatIso S₂ S₁ where
  tyIso := e.tyIso.symm
  extIso {Γ} B :=
    compextcompare S₂.toObjExt.ext (by
      change B = (e.tyIso.inv ≫ e.tyIso.hom).app (op Γ) B; rw [Iso.inv_hom_id]; rfl) ≪≫
      (e.extIso (e.tyIso.inv.app (op Γ) B)).symm
  π_comm {Γ} B := by
    dsimp only [Iso.trans_hom, Iso.symm_hom]
    have hπ := congrArg ((e.extIso (e.tyIso.inv.app (op Γ) B)).inv ≫ ·)
      (e.π_comm (e.tyIso.inv.app (op Γ) B))
    dsimp only at hπ; rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at hπ
    rw [Category.assoc, ← hπ, compextcompare_comp_proj]
  q_comm {Γ' Γ} f B := by
    dsimp only [Iso.trans_hom, Iso.symm_hom]
    let A : S₁.toObjExt.ty.obj (op Γ) := e.tyIso.inv.app (op Γ) B
    have hB : e.tyIso.hom.app (op Γ) A = B := by
      change (e.tyIso.inv ≫ e.tyIso.hom).app (op Γ) B = B; rw [Iso.inv_hom_id]; rfl
    have hnat : e.tyIso.inv.app (op Γ') (S₂.toObjExt.ty.map f.op B) = S₁.toObjExt.ty.map f.op A :=
      NatTrans.naturality_apply e.tyIso.inv f.op B
    have hq : (compextcompare S₂.toObjExt.ext
          (NatTrans.naturality_apply e.tyIso.hom f.op A)).hom ≫
        S₂.toTypeCat.q f (e.tyIso.hom.app (op Γ) A) ≫ (e.extIso A).inv =
        (e.extIso (S₁.toObjExt.ty.map f.op A)).inv ≫ S₁.toTypeCat.q f A := by
      refine (Iso.eq_inv_comp (e.extIso (S₁.toObjExt.ty.map f.op A))).mpr ?_
      have hq' := congrArg (· ≫ (e.extIso A).inv) (e.q_comm f A); dsimp only at hq'
      refine ((congrArg ((e.extIso (S₁.toObjExt.ty.map f.op A)).hom ≫ ·)
        (Category.assoc _ _ _).symm).trans
        ((Category.assoc (e.extIso (S₁.toObjExt.ty.map f.op A)).hom _ _).symm.trans hq')).trans ?_
      exact (Category.assoc (S₁.toTypeCat.q f A) (e.extIso A).hom (e.extIso A).inv).trans
        ((congrArg (S₁.toTypeCat.q f A ≫ ·) (e.extIso A).hom_inv_id).trans (Category.comp_id _))
    have hcongr := splitTypeCatIso_extIso_congr_inv e hnat
    have he₀ : S₂.toObjExt.ty.map f.op B =
        e.tyIso.hom.app (op Γ') (e.tyIso.inv.app (op Γ') (S₂.toObjExt.ty.map f.op B)) := by
      change S₂.toObjExt.ty.map f.op B = (e.tyIso.inv ≫ e.tyIso.hom).app (op Γ') _
      rw [Iso.inv_hom_id]; rfl
    let c₀ := (compextcompare S₂.toObjExt.ext he₀).hom
    let inv₁ := (e.extIso (e.tyIso.inv.app (op Γ') (S₂.toObjExt.ty.map f.op B))).inv
    let c₁ := (compextcompare S₁.toObjExt.ext hnat).hom
    have s1 : (c₀ ≫ inv₁) ≫ c₁ ≫ S₁.toTypeCat.q f A =
        (c₀ ≫ (compextcompare S₂.toObjExt.ext (congrArg (e.tyIso.hom.app (op Γ')) hnat)).hom) ≫
          ((e.extIso (S₁.toObjExt.ty.map f.op A)).inv ≫ S₁.toTypeCat.q f A) :=
      ((Category.assoc c₀ inv₁ (c₁ ≫ _)).trans
        (congrArg (c₀ ≫ ·) (Category.assoc inv₁ c₁ _).symm)).trans
      ((congrArg (c₀ ≫ ·) (congrArg (· ≫ _) hcongr.symm)).trans
      ((congrArg (c₀ ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc c₀ _ _).symm))
    refine s1.trans ?_
    rw [compextcompare_hom_comp_hom, ← hq]
    refine (Category.assoc (compextcompare S₂.toObjExt.ext
      (he₀.trans (congrArg (e.tyIso.hom.app (op Γ')) hnat))).hom
      (compextcompare S₂.toObjExt.ext (NatTrans.naturality_apply e.tyIso.hom f.op A)).hom
      (S₂.toTypeCat.q f (e.tyIso.hom.app (op Γ) A) ≫ (e.extIso A).inv)).symm.trans ?_
    rw [compextcompare_hom_comp_hom]
    refine (Category.assoc (compextcompare S₂.toObjExt.ext
      (congrArg (S₂.toObjExt.ty.map f.op) hB.symm)).hom
      (S₂.toTypeCat.q f (e.tyIso.hom.app (op Γ) A)) (e.extIso A).inv).symm.trans ?_
    rw [splitTypeCat_q_congr_ty S₂ f hB.symm]
    exact Category.assoc (S₂.toTypeCat.q f B) _ (e.extIso A).inv

/-- Composition of split type-category isomorphisms. -/
@[expose] def SplitTypeCatIso.trans {S₁ S₂ S₃ : SplitTypeCatStructure C}
    (e₁ : SplitTypeCatIso S₁ S₂) (e₂ : SplitTypeCatIso S₂ S₃) : SplitTypeCatIso S₁ S₃ where
  tyIso := e₁.tyIso ≪≫ e₂.tyIso
  extIso {Γ} A := e₁.extIso A ≪≫ e₂.extIso (e₁.tyIso.hom.app (op Γ) A)
  π_comm {Γ} A := by
    dsimp only [Iso.trans_hom, NatTrans.comp_app, types_comp_apply]
    rw [Category.assoc, e₂.π_comm, e₁.π_comm]
  q_comm {Γ' Γ} f A := by
    dsimp only [Iso.trans_hom, NatTrans.comp_app, types_comp_apply]
    let B₂ : S₂.toObjExt.ty.obj (op Γ) := e₁.tyIso.hom.app (op Γ) A
    have hq₁ := e₁.q_comm f A; have hq₂ := e₂.q_comm f B₂
    have hcongr : (e₂.extIso (e₁.tyIso.hom.app (op Γ') (S₁.toObjExt.ty.map f.op A))).hom ≫
        (compextcompare S₃.toObjExt.ext
          (NatTrans.naturality_apply (e₁.tyIso.hom ≫ e₂.tyIso.hom) f.op A)).hom =
        (compextcompare S₂.toObjExt.ext (NatTrans.naturality_apply e₁.tyIso.hom f.op A)).hom ≫
          (e₂.extIso (S₂.toObjExt.ty.map f.op B₂)).hom ≫
          (compextcompare S₃.toObjExt.ext
            (NatTrans.naturality_apply e₂.tyIso.hom f.op B₂)).hom := by
      have h := congrArg (· ≫ (compextcompare S₃.toObjExt.ext
          (NatTrans.naturality_apply e₂.tyIso.hom f.op B₂)).hom)
        (splitTypeCatIso_extIso_congr e₂ (NatTrans.naturality_apply e₁.tyIso.hom f.op A))
      rw [Category.assoc, Category.assoc, compextcompare_hom_comp_hom] at h; exact h
    let p₁ := (e₁.extIso (S₁.toObjExt.ty.map f.op A)).hom
    let p₂ := (e₂.extIso (e₁.tyIso.hom.app (op Γ') (S₁.toObjExt.ty.map f.op A))).hom
    let c₃ := (compextcompare S₃.toObjExt.ext
      (NatTrans.naturality_apply (e₁.tyIso.hom ≫ e₂.tyIso.hom) f.op A)).hom
    let q₃ := S₃.toTypeCat.q f (e₂.tyIso.hom.app (op Γ) B₂)
    refine ((Category.assoc p₁ p₂ (c₃ ≫ q₃)).trans
      (congrArg (p₁ ≫ ·) (Category.assoc p₂ c₃ q₃).symm)).trans ?_
    rw [hcongr]
    let c₂ := (compextcompare S₂.toObjExt.ext (NatTrans.naturality_apply e₁.tyIso.hom f.op A)).hom
    let p₂' := (e₂.extIso (S₂.toObjExt.ty.map f.op B₂)).hom
    let c₃' := (compextcompare S₃.toObjExt.ext (NatTrans.naturality_apply e₂.tyIso.hom f.op B₂)).hom
    rw [(Category.assoc c₂ (p₂' ≫ c₃') q₃).trans (congrArg (c₂ ≫ ·) (Category.assoc p₂' c₃' q₃)),
      hq₂]
    have hstep3 : p₁ ≫ c₂ ≫ S₂.toTypeCat.q f B₂ ≫ (e₂.extIso B₂).hom =
        (p₁ ≫ c₂ ≫ S₂.toTypeCat.q f B₂) ≫ (e₂.extIso B₂).hom :=
      ((congrArg (p₁ ≫ ·) (Category.assoc c₂ _ _).symm).trans
        (Category.assoc p₁ _ (e₂.extIso B₂).hom).symm)
    exact hstep3.trans ((congrArg (· ≫ (e₂.extIso B₂).hom) hq₁).trans
      (Category.assoc (S₁.toTypeCat.q f A) (e₁.extIso A).hom (e₂.extIso B₂).hom))

/-- Fiberwise-strict isomorphism between two CwF structures on `C` with equal `toObjExt`. -/
@[ext]
structure CwFStrictIso (K₁ K₂ : CwFStructure C) : Type (max u v) where
  /-- Strict equality of the underlying object extension structures. -/
  objExtEq : K₁.toObjExt = K₂.toObjExt
  /-- Isomorphism of term-structures over the identified object extension structure. -/
  termIso : TermStructureIso (objExtEq ▸ cwfTerm K₁) (cwfTerm K₂)

/-- Every hom-type of fiberwise-strict CwF isomorphisms is a subsingleton. -/
theorem CwFStrictIso.subsingleton (K₁ K₂ : CwFStructure C) : Subsingleton (CwFStrictIso K₁ K₂) :=
  ⟨fun ⟨h₁, t₁⟩ ⟨h₂, t₂⟩ ↦ by
    have hh : h₁ = h₂ := Subsingleton.elim _ _; subst hh
    exact congrArg (CwFStrictIso.mk h₁) (Subsingleton.elim t₁ t₂)⟩

/-- Subsingleton instance for `CwFStrictIso K₁ K₂`. -/
instance instSubsingletonCwFStrictIso (K₁ K₂ : CwFStructure C) :
    Subsingleton (CwFStrictIso K₁ K₂) := CwFStrictIso.subsingleton K₁ K₂

/-- Casts a term-structure isomorphism along `X₁ = X₂` (symmetry). -/
@[expose] def termStructureIsoCastSymm {X₁ X₂ : ObjExtStructure C} {Y₁ : TermStructure X₁}
    {Y₂ : TermStructure X₂} (h : X₁ = X₂) (t : TermStructureIso (h ▸ Y₁) Y₂) :
    TermStructureIso (h.symm ▸ Y₂) Y₁ := by cases h; exact t.symm

/-- Casts term-structure isomorphisms along `X₁ = X₂` and `X₂ = X₃` (transitivity). -/
@[expose] def termStructureIsoCastTrans {X₁ X₂ X₃ : ObjExtStructure C}
    {Y₁ : TermStructure X₁} {Y₂ : TermStructure X₂} {Y₃ : TermStructure X₃}
    (h₁ : X₁ = X₂) (h₂ : X₂ = X₃)
    (t₁ : TermStructureIso (h₁ ▸ Y₁) Y₂) (t₂ : TermStructureIso (h₂ ▸ Y₂) Y₃) :
    TermStructureIso ((h₁.trans h₂) ▸ Y₁) Y₃ := by cases h₁; cases h₂; exact t₁.trans t₂

/-- Identity fiberwise-strict isomorphism on `K`. -/
@[expose] def CwFStrictIso.refl (K : CwFStructure C) : CwFStrictIso K K :=
  ⟨rfl, TermStructureIso.refl _⟩

/-- Inverse of a fiberwise-strict isomorphism. -/
@[expose] def CwFStrictIso.symm {K₁ K₂ : CwFStructure C} (e : CwFStrictIso K₁ K₂) :
    CwFStrictIso K₂ K₁ :=
  ⟨e.objExtEq.symm, termStructureIsoCastSymm e.objExtEq e.termIso⟩

/-- Composition of fiberwise-strict isomorphisms. -/
@[expose] def CwFStrictIso.trans {K₁ K₂ K₃ : CwFStructure C}
    (e₁ : CwFStrictIso K₁ K₂) (e₂ : CwFStrictIso K₂ K₃) : CwFStrictIso K₁ K₃ :=
  ⟨e₁.objExtEq.trans e₂.objExtEq,
    termStructureIsoCastTrans e₁.objExtEq e₂.objExtEq e₁.termIso e₂.termIso⟩

/-- Groupoid wrapper around `CwFStructure C` for fiberwise-strict morphisms `CwFStrictIso`. -/
@[ext]
structure CwFStrictObj (C : Type u) [Category.{v} C] where
  /-- The underlying CwF structure on `C`. -/
  toCwF : CwFStructure C

/-- Groupoid structure on `CwFStrictObj C`. -/
instance instGroupoidCwFStrictObj : Groupoid.{max u v} (CwFStrictObj C) :=
  { Hom := fun K₁ K₂ ↦ CwFStrictIso K₁.toCwF K₂.toCwF
    id := fun K ↦ CwFStrictIso.refl K.toCwF
    comp := fun e₁ e₂ ↦ CwFStrictIso.trans e₁ e₂
    inv := fun e ↦ CwFStrictIso.symm e
    id_comp := fun _ ↦ Subsingleton.elim _ _, comp_id := fun _ ↦ Subsingleton.elim _ _
    assoc := fun _ _ _ ↦ Subsingleton.elim _ _, inv_comp := fun _ ↦ Subsingleton.elim _ _
    comp_inv := fun _ ↦ Subsingleton.elim _ _ }

/-- Every hom-type in `CwFStrictObj C` is a subsingleton. -/
instance instSubsingletonCwFStrictObjHom (K₁ K₂ : CwFStrictObj C) : Subsingleton (K₁ ⟶ K₂) :=
  CwFStrictIso.subsingleton K₁.toCwF K₂.toCwF

/-- Fiberwise-strict equivalence relation on `CwFStructure C` over fixed `toObjExt`. -/
@[expose] def cwfStrictSetoid (C : Type u) [Category.{v} C] : Setoid (CwFStructure C) where
  r K₁ K₂ := Nonempty (CwFStrictIso K₁ K₂)
  iseqv := ⟨fun K ↦ ⟨CwFStrictIso.refl K⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

@[simp, grind =]
lemma cwfStrictSetoid_iff {K₁ K₂ : CwFStructure C} :
    (cwfStrictSetoid C).r K₁ K₂ ↔ Nonempty (CwFStrictIso K₁ K₂) := Iff.rfl

/-- Groupoid wrapper around `CwFStructure C` whose morphisms are `CwFIso`. -/
@[ext]
structure CwFObj (C : Type u) [Category.{v} C] where
  /-- The underlying CwF structure on `C`. -/
  toCwF : CwFStructure C

private lemma compextcompare_comp_compextcompare_eq_id {ty : C → Type v}
    (ext : (Γ : C) → ty Γ → C) {Γ : C} {A B : ty Γ} (e₁ : A = B) (e₂ : B = A) :
    (compextcompare ext e₁).hom ≫ (compextcompare ext e₂).hom = 𝟙 (ext Γ A) := by cases e₁; simp

/-- Groupoid structure on `CwFObj C` whose morphisms are `CwFIso`. -/
instance instGroupoidCwFObj : Groupoid.{max u v} (CwFObj C) where
  Hom K₁ K₂ := CwFIso K₁.toCwF K₂.toCwF
  id K := CwFIso.refl K.toCwF
  comp e₁ e₂ := CwFIso.trans e₁ e₂
  inv e := CwFIso.symm e
  id_comp e := CwFIso.ext_ty_ext_rfl
    (by dsimp only [CwFIso.trans, CwFIso.refl]; exact Iso.refl_trans e.tyIso) fun A ↦ by
      dsimp only [CwFIso.trans, CwFIso.refl, Iso.trans_hom, Iso.refl_hom, NatTrans.id_app,
        types_id_apply]
      exact heq_of_eq (Category.id_comp (e.extIso A).hom)
  comp_id e := CwFIso.ext_ty_ext_rfl
    (by dsimp only [CwFIso.trans, CwFIso.refl]; exact Iso.trans_refl e.tyIso) fun A ↦ by
      dsimp only [CwFIso.trans, CwFIso.refl, Iso.trans_hom, Iso.refl_hom]
      exact heq_of_eq (Category.comp_id (e.extIso A).hom)
  assoc e₁ e₂ e₃ := CwFIso.ext_ty_ext_rfl
    (by dsimp only [CwFIso.trans]; exact Iso.trans_assoc _ _ _) fun A ↦ by
      dsimp only [CwFIso.trans, Iso.trans_hom, NatTrans.comp_app, types_comp_apply]
      exact heq_of_eq (Category.assoc _ _ _)
  inv_comp e := CwFIso.ext_ty_ext_with
    (by dsimp only [CwFIso.trans, CwFIso.symm, CwFIso.refl]; exact Iso.symm_self_id e.tyIso)
    (fun {Γ} B ↦ by change (e.tyIso.inv ≫ e.tyIso.hom).app (op Γ) B = B; simp) fun {Γ} B ↦ by
      dsimp only [CwFIso.trans, CwFIso.symm, CwFIso.refl, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom]
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
      exact compextcompare_comp_compextcompare_eq_id _ _ _
  comp_inv e := CwFIso.ext_ty_ext_with
    (by dsimp only [CwFIso.trans, CwFIso.symm, CwFIso.refl]; exact Iso.self_symm_id e.tyIso)
    (fun {Γ} A ↦ by change (e.tyIso.hom ≫ e.tyIso.inv).app (op Γ) A = A; simp) fun {Γ} A ↦ by
      dsimp only [CwFIso.trans, CwFIso.symm, CwFIso.refl, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom]
      have hA : e.tyIso.inv.app (op Γ) (e.tyIso.hom.app (op Γ) A) = A := by
        change (e.tyIso.hom ≫ e.tyIso.inv).app (op Γ) A = A; simp
      rw [cwfIso_extIso_congr_inv e hA.symm, ← Category.assoc (e.extIso A).hom]
      exact (congrArg (· ≫ _) ((congrArg (· ≫ _) (e.extIso A).hom_inv_id).trans
        (Category.id_comp _))).trans (compextcompare_comp_compextcompare_eq_id _ _ _)

/-- Isomorphism equivalence relation on `CwFStructure C`. -/
@[expose] def cwfSetoid (C : Type u) [Category.{v} C] : Setoid (CwFStructure C) where
  r K₁ K₂ := Nonempty (CwFIso K₁ K₂)
  iseqv := ⟨fun K ↦ ⟨CwFIso.refl K⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

@[simp, grind =]
lemma cwfSetoid_iff {K₁ K₂ : CwFStructure C} :
    (cwfSetoid C).r K₁ K₂ ↔ Nonempty (CwFIso K₁ K₂) := Iff.rfl

/-- Groupoid wrapper around `SplitTypeCatStructure C` whose morphisms are `SplitTypeCatIso`. -/
@[ext]
structure SplitTypeCatObj (C : Type u) [Category.{v} C] where
  /-- The underlying split type-category structure on `C`. -/
  toSplitTypeCat : SplitTypeCatStructure C

/-- Groupoid structure on `SplitTypeCatObj C` whose morphisms are `SplitTypeCatIso`. -/
instance instGroupoidSplitTypeCatObj : Groupoid.{max u v} (SplitTypeCatObj C) where
  Hom S₁ S₂ := SplitTypeCatIso S₁.toSplitTypeCat S₂.toSplitTypeCat
  id S := SplitTypeCatIso.refl S.toSplitTypeCat
  comp e₁ e₂ := SplitTypeCatIso.trans e₁ e₂
  inv e := SplitTypeCatIso.symm e
  id_comp e := SplitTypeCatIso.ext_eq_rfl
    (by dsimp only [SplitTypeCatIso.trans, SplitTypeCatIso.refl]; exact Iso.refl_trans e.tyIso)
    fun A ↦ by
      dsimp only [SplitTypeCatIso.trans, SplitTypeCatIso.refl, Iso.trans_hom, Iso.refl_hom,
        NatTrans.id_app, types_id_apply]
      exact heq_of_eq (Category.id_comp (e.extIso A).hom)
  comp_id e := SplitTypeCatIso.ext_eq_rfl
    (by dsimp only [SplitTypeCatIso.trans, SplitTypeCatIso.refl]; exact Iso.trans_refl e.tyIso)
    fun A ↦ by
      dsimp only [SplitTypeCatIso.trans, SplitTypeCatIso.refl, Iso.trans_hom, Iso.refl_hom]
      exact heq_of_eq (Category.comp_id (e.extIso A).hom)
  assoc e₁ e₂ e₃ := SplitTypeCatIso.ext_eq_rfl
    (by dsimp only [SplitTypeCatIso.trans]; exact Iso.trans_assoc _ _ _) fun A ↦ by
      dsimp only [SplitTypeCatIso.trans, Iso.trans_hom, NatTrans.comp_app, types_comp_apply]
      exact heq_of_eq (Category.assoc _ _ _)
  inv_comp e :=
    have hty : (SplitTypeCatIso.trans (SplitTypeCatIso.symm e) e).tyIso =
        (SplitTypeCatIso.refl _).tyIso := by
      dsimp only [SplitTypeCatIso.trans, SplitTypeCatIso.symm, SplitTypeCatIso.refl]
      exact Iso.symm_self_id e.tyIso
    SplitTypeCatIso.ext_eq_with hty
      (fun {Γ} B ↦ by change (e.tyIso.inv ≫ e.tyIso.hom).app (op Γ) B = B; simp; rfl) fun {Γ} B ↦ by
        dsimp only [SplitTypeCatIso.trans, SplitTypeCatIso.symm, SplitTypeCatIso.refl,
          Iso.trans_hom, Iso.symm_hom, Iso.refl_hom]
        rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
        exact compextcompare_comp_compextcompare_eq_id _ _ _
  comp_inv e :=
    have hty : (SplitTypeCatIso.trans e (SplitTypeCatIso.symm e)).tyIso =
        (SplitTypeCatIso.refl _).tyIso := by
      dsimp only [SplitTypeCatIso.trans, SplitTypeCatIso.symm, SplitTypeCatIso.refl]
      exact Iso.self_symm_id e.tyIso
    SplitTypeCatIso.ext_eq_with hty
      (fun {Γ} A ↦ by change (e.tyIso.hom ≫ e.tyIso.inv).app (op Γ) A = A; simp; rfl) fun {Γ} A ↦ by
        dsimp only [SplitTypeCatIso.trans, SplitTypeCatIso.symm, SplitTypeCatIso.refl,
          Iso.trans_hom, Iso.symm_hom, Iso.refl_hom]
        have hA : e.tyIso.inv.app (op Γ) (e.tyIso.hom.app (op Γ) A) = A := by
          change (e.tyIso.hom ≫ e.tyIso.inv).app (op Γ) A = A; simp; rfl
        rw [splitTypeCatIso_extIso_congr_inv e hA.symm, ← Category.assoc (e.extIso A).hom]
        exact (congrArg (· ≫ _) ((congrArg (· ≫ _) (e.extIso A).hom_inv_id).trans
          (Category.id_comp _))).trans (compextcompare_comp_compextcompare_eq_id _ _ _)

/-- Isomorphism equivalence relation on `SplitTypeCatStructure C`. -/
@[expose]
def splitTypeCatSetoid (C : Type u) [Category.{v} C] : Setoid (SplitTypeCatStructure C) where
  r S₁ S₂ := Nonempty (SplitTypeCatIso S₁ S₂)
  iseqv := ⟨fun S ↦ ⟨SplitTypeCatIso.refl S⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

@[simp, grind =]
lemma splitTypeCatSetoid_iff {S₁ S₂ : SplitTypeCatStructure C} :
    (splitTypeCatSetoid C).r S₁ S₂ ↔ Nonempty (SplitTypeCatIso S₁ S₂) := Iff.rfl

/-- Problem 3.18 / Construction 3.19 (`problem:equiv_sty_cwf`): split type-category
structure constructed from a CwF structure `K` on `C`. -/
@[expose] noncomputable def cwfToSplitTypeCat (K : CwFStructure C) : SplitTypeCatStructure C :=
  (splitTypeCatRegroupedEquiv C).symm ⟨K.toObjExt, compatibleQQFromTerm (cwfTerm K)⟩

/-- Unfolding lemma for `cwfToSplitTypeCat`. -/
lemma cwfToSplitTypeCat_def (K : CwFStructure C) :
    cwfToSplitTypeCat K =
      (splitTypeCatRegroupedEquiv C).symm ⟨K.toObjExt, compatibleQQFromTerm (cwfTerm K)⟩ := rfl

/-- Problem 3.18 / Construction 3.19 (`problem:equiv_sty_cwf`): CwF structure constructed
from a split type-category structure `S` on `C`. -/
@[expose] noncomputable def splitTypeCatToCwF (S : SplitTypeCatStructure C) : CwFStructure C :=
  (cwfRegroupedEquiv C).symm ⟨S.toObjExt, compatibleTermFromQQ (splitTypeCatRegroupedEquiv C S).2⟩

/-- Unfolding lemma for `splitTypeCatToCwF`. -/
lemma splitTypeCatToCwF_def (S : SplitTypeCatStructure C) :
    splitTypeCatToCwF S = (cwfRegroupedEquiv C).symm
      ⟨S.toObjExt, compatibleTermFromQQ (splitTypeCatRegroupedEquiv C S).2⟩ := rfl

@[simp, grind =]
lemma toObjExt_cwfToSplitTypeCat (K : CwFStructure C) :
    (cwfToSplitTypeCat K).toObjExt = K.toObjExt := by
  rw [cwfToSplitTypeCat, ← splitTypeCatRegroupedEquiv_apply_fst]
  exact congrArg Sigma.fst ((splitTypeCatRegroupedEquiv C).right_inv _)

@[simp, grind =]
lemma toObjExt_splitTypeCatToCwF (S : SplitTypeCatStructure C) :
    (splitTypeCatToCwF S).toObjExt = S.toObjExt := by
  rw [splitTypeCatToCwF, ← cwfRegroupedEquiv_apply_fst]
  exact congrArg Sigma.fst ((cwfRegroupedEquiv C).apply_symm_apply
    ⟨S.toObjExt, compatibleTermFromQQ (splitTypeCatRegroupedEquiv C S).2⟩)

/-- Eta equality reconstructing `splitTypeCatRegroupedEquiv C S` around `S.toObjExt`. -/
lemma splitTypeCatRegroupedEquiv_eta (S : SplitTypeCatStructure C) :
    (⟨S.toObjExt, (splitTypeCatRegroupedEquiv C S).2⟩ :
      Σ X : ObjExtStructure C, QQMorphismStructure X) = splitTypeCatRegroupedEquiv C S := by
  have aux : ∀ (p : Σ X : ObjExtStructure C, QQMorphismStructure X) (X' : ObjExtStructure C)
      (h : p.1 = X'), (⟨X', (h ▸ p.2)⟩ : Σ X, QQMorphismStructure X) = p := by
    rintro ⟨_, _⟩ _ rfl; rfl
  exact aux (splitTypeCatRegroupedEquiv C S) S.toObjExt (splitTypeCatRegroupedEquiv_apply_fst S)

/-- Rewriting lemma identifying `cwfTerm K` with the cast of `(cwfRegroupedEquiv C K).2`. -/
lemma cwfTerm_eq_cast (K : CwFStructure C) :
    cwfTerm K = (cwfRegroupedEquiv_apply_fst K) ▸ (cwfRegroupedEquiv C K).2 := rfl

/-- Passing from `S` to `splitTypeCatToCwF S` and back recovers `S` on the nose. -/
@[simp, grind =]
lemma cwfToSplitTypeCat_splitTypeCatToCwF (S : SplitTypeCatStructure C) :
    cwfToSplitTypeCat (splitTypeCatToCwF S) = S := by
  have h1 : cwfRegroupedEquiv C (splitTypeCatToCwF S) =
      ⟨S.toObjExt, compatibleTermFromQQ (splitTypeCatRegroupedEquiv C S).2⟩ := by
    rw [splitTypeCatToCwF, (cwfRegroupedEquiv C).apply_symm_apply]
  have aux : ∀ {X₀ X₁ : ObjExtStructure C} (_ : X₀ = X₁) (Z₀ : QQMorphismStructure X₀)
      {q : Σ X : ObjExtStructure C, TermStructure X} (_ : q = ⟨X₀, compatibleTermFromQQ Z₀⟩)
      {X' : ObjExtStructure C} (hx : q.1 = X'),
      (⟨X', compatibleQQFromTerm (hx ▸ q.2)⟩ : Σ X, QQMorphismStructure X) = ⟨X₀, Z₀⟩ := by
    rintro X₀ X₁ rfl Z₀ ⟨X₂, Y₂⟩ hq X' rfl
    have hX₂ : X₂ = X₀ := congrArg Sigma.fst hq; subst hX₂
    have hY₂ : Y₂ = compatibleTermFromQQ Z₀ := eq_of_heq (Sigma.ext_iff.mp hq).2; subst hY₂
    rw [compatibleQQFromTerm_compatibleTermFromQQ]
  rw [cwfToSplitTypeCat, cwfTerm_eq_cast,
    aux (splitTypeCatRegroupedEquiv_apply_fst S).symm (splitTypeCatRegroupedEquiv C S).2 h1
      (cwfRegroupedEquiv_apply_fst (splitTypeCatToCwF S)), splitTypeCatRegroupedEquiv_eta]
  exact (splitTypeCatRegroupedEquiv C).symm_apply_apply S

/-- Fiberwise-strictly isomorphic CwF structures induce equal split type-category structures. -/
lemma cwfToSplitTypeCat_eq_of_strict {K₁ K₂ : CwFStructure C} (e : CwFStrictIso K₁ K₂) :
    cwfToSplitTypeCat K₁ = cwfToSplitTypeCat K₂ := by
  obtain ⟨hX, t⟩ := e
  have aux : ∀ {X₁ X₂ : ObjExtStructure C} (h : X₁ = X₂) (Y₁ : TermStructure X₁)
      (Y₂ : TermStructure X₂), TermStructureIso (h ▸ Y₁) Y₂ →
      (⟨X₁, compatibleQQFromTerm Y₁⟩ : Σ X, QQMorphismStructure X) =
        ⟨X₂, compatibleQQFromTerm Y₂⟩ := by
    rintro X₁ X₂ rfl Y₁ Y₂ t'; rw [compatibleQQFromTerm_eq_iff_nonempty_iso.mpr ⟨t'⟩]
  rw [cwfToSplitTypeCat, cwfToSplitTypeCat, aux hX (cwfTerm K₁) (cwfTerm K₂) t]

/-- Canonical fiberwise-strict unit isomorphism for `CwFStrictObj C`. -/
@[expose] noncomputable def cwfStrictIsoUnit (K : CwFStructure C) :
    CwFStrictIso K (splitTypeCatToCwF (cwfToSplitTypeCat K)) :=
  let ho : K.toObjExt = (splitTypeCatToCwF (cwfToSplitTypeCat K)).toObjExt :=
    (toObjExt_cwfToSplitTypeCat K).symm.trans (toObjExt_splitTypeCatToCwF _).symm
  ⟨ho, by
    have h1 : (⟨(cwfToSplitTypeCat K).toObjExt,
        (splitTypeCatRegroupedEquiv C (cwfToSplitTypeCat K)).2⟩ :
        Σ X : ObjExtStructure C, QQMorphismStructure X) =
        ⟨K.toObjExt, compatibleQQFromTerm (cwfTerm K)⟩ := by
      rw [splitTypeCatRegroupedEquiv_eta, cwfToSplitTypeCat,
        (splitTypeCatRegroupedEquiv C).apply_symm_apply]
    have hK' : cwfRegroupedEquiv C (splitTypeCatToCwF (cwfToSplitTypeCat K)) =
        ⟨(cwfToSplitTypeCat K).toObjExt,
          compatibleTermFromQQ (splitTypeCatRegroupedEquiv C (cwfToSplitTypeCat K)).2⟩ := by
      rw [splitTypeCatToCwF, (cwfRegroupedEquiv C).apply_symm_apply]
    have aux : ∀ {X' : ObjExtStructure C} {Z' : QQMorphismStructure X'}
        (_ : (⟨X', Z'⟩ : Σ X, QQMorphismStructure X) =
          ⟨K.toObjExt, compatibleQQFromTerm (cwfTerm K)⟩)
        {p : Σ X : ObjExtStructure C, TermStructure X} (_ : p = ⟨X', compatibleTermFromQQ Z'⟩)
        {X'' : ObjExtStructure C} (hx : p.1 = X'') (ho' : K.toObjExt = X''),
        TermStructureIso (ho' ▸ cwfTerm K) (hx ▸ p.2) := by
      rintro X' Z' h ⟨X₀, Y₀⟩ hp X'' rfl ho'
      have hX : X' = K.toObjExt := congrArg Sigma.fst h; subst hX
      have hZ : Z' = compatibleQQFromTerm (cwfTerm K) := eq_of_heq (Sigma.ext_iff.mp h).2; subst hZ
      have hX₀ : X₀ = K.toObjExt := congrArg Sigma.fst hp; subst hX₀
      have hY₀ : Y₀ = compatibleTermFromQQ (compatibleQQFromTerm (cwfTerm K)) :=
        eq_of_heq (Sigma.ext_iff.mp hp).2; subst hY₀
      exact (compatibleTermFromQQCompatibleQQFromTermIso (cwfTerm K)).symm
    exact (cwfTerm_eq_cast (splitTypeCatToCwF (cwfToSplitTypeCat K))).symm ▸
      aux h1 hK' (cwfRegroupedEquiv_apply_fst _) ho⟩

/-- Problem 3.18 / Construction 3.19 (`problem:equiv_sty_cwf`, `weq_sty_cwf`):
fiberwise-strict groupoid equivalence between `CwFStrictObj C` and
`Discrete (SplitTypeCatStructure C)`. -/
@[expose] noncomputable def cwfStrictGroupoidEquivSplitTypeCat :
    CwFStrictObj C ≌ Discrete (SplitTypeCatStructure C) where
  functor := ⟨fun K ↦ Discrete.mk (cwfToSplitTypeCat K.toCwF),
    fun e ↦ Discrete.eqToHom (cwfToSplitTypeCat_eq_of_strict e),
    fun _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩
  inverse := ⟨fun S ↦ ⟨splitTypeCatToCwF S.as⟩,
    fun g ↦ eqToHom (congrArg (fun s ↦ (⟨splitTypeCatToCwF s⟩ : CwFStrictObj C))
      (Discrete.eq_of_hom g)),
    fun _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩
  unitIso := NatIso.ofComponents
    (fun K ↦ (Groupoid.isoEquivHom _ _).symm (cwfStrictIsoUnit K.toCwF))
    (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents
    (fun S ↦ Discrete.eqToIso (cwfToSplitTypeCat_splitTypeCatToCwF S.as))
    (fun _ ↦ Subsingleton.elim _ _)
  functor_unitIso_comp := fun _ ↦ Subsingleton.elim _ _

/-- Problem 3.18 / Construction 3.19 (`problem:equiv_sty_cwf`, `weq_sty_cwf`):
fiberwise-strict quotient bijection between fiberwise-strict isomorphism classes of CwF
structures and split type-category structures on `C`. -/
@[expose] noncomputable def cwfStrictQuotientEquivSplitTypeCat :
    Quotient (cwfStrictSetoid C) ≃ SplitTypeCatStructure C where
  toFun := Quotient.lift cwfToSplitTypeCat fun _ _ ⟨e⟩ ↦ cwfToSplitTypeCat_eq_of_strict e
  invFun S := ⟦splitTypeCatToCwF S⟧
  left_inv := Quotient.ind fun K ↦ Quotient.sound ⟨(cwfStrictIsoUnit K).symm⟩
  right_inv := cwfToSplitTypeCat_splitTypeCatToCwF

@[simp, grind =]
lemma cwfStrictQuotientEquivSplitTypeCat_mk (K : CwFStructure C) :
    cwfStrictQuotientEquivSplitTypeCat (C := C) ⟦K⟧ = cwfToSplitTypeCat K := rfl

@[simp, grind =]
lemma cwfStrictQuotientEquivSplitTypeCat_symm_apply (S : SplitTypeCatStructure C) :
    (cwfStrictQuotientEquivSplitTypeCat (C := C)).symm S = ⟦splitTypeCatToCwF S⟧ := rfl

/-- Canonical natural isomorphism between `(cwfToSplitTypeCat K).toObjExt.ty` and `K.ty`. -/
@[expose] noncomputable def cwfToSplitTypeCatTyIso (K : CwFStructure C) :
    (cwfToSplitTypeCat K).toObjExt.ty ≅ K.ty := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

/-- Transport of a `CwFIso` to a `SplitTypeCatIso` between induced split type-categories. -/
@[expose] noncomputable def cwfToSplitTypeCatMap {K₁ K₂ : CwFStructure C} (φ : CwFIso K₁ K₂) :
    SplitTypeCatIso (cwfToSplitTypeCat K₁) (cwfToSplitTypeCat K₂) where
  tyIso := cwfToSplitTypeCatTyIso K₁ ≪≫ φ.tyIso ≪≫ (cwfToSplitTypeCatTyIso K₂).symm
  extIso := φ.extIso
  π_comm := φ.π_comm
  q_comm {Γ' Γ} f A := by
    let A₁ : K₁.ty.obj (op Γ) := A
    let A₁' : K₁.ty.obj (op Γ') := K₁.ty.map f.op A₁
    let A₂ : K₂.ty.obj (op Γ) := φ.tyIso.hom.app (op Γ) A₁
    let q₁ : K₁.ext Γ' A₁' ⟶ K₁.ext Γ A₁ := (compatibleQQFromTerm (cwfTerm K₁)).q f A₁
    let q₂ : K₂.ext Γ' (K₂.ty.map f.op A₂) ⟶ K₂.ext Γ A₂ :=
      (compatibleQQFromTerm (cwfTerm K₂)).q f A₂
    apply Yoneda.fullyFaithful.map_injective
    refine (K₂.isPullback A₂).hom_ext ?_ ?_
    · apply yonedaEquiv.injective
      have hL := yonedaEquiv_symm_naturality_left ((φ.extIso A₁').hom ≫
          (compextcompare K₂.ext (NatTrans.naturality_apply φ.tyIso.hom f.op A₁)).hom ≫ q₂)
        K₂.tm (K₂.te A₂)
      have hR := yonedaEquiv_symm_naturality_left (q₁ ≫ (φ.extIso A₁).hom) K₂.tm (K₂.te A₂)
      change yonedaEquiv (yoneda.map ((φ.extIso A₁').hom ≫
          (compextcompare K₂.ext (NatTrans.naturality_apply φ.tyIso.hom f.op A₁)).hom ≫ q₂) ≫
          yonedaEquiv.symm (K₂.te A₂)) =
        yonedaEquiv (yoneda.map (q₁ ≫ (φ.extIso A₁).hom) ≫ yonedaEquiv.symm (K₂.te A₂))
      rw [hL, hR, Equiv.apply_symm_apply, Equiv.apply_symm_apply, op_comp, op_comp,
        Functor.map_comp_apply, Functor.map_comp_apply, op_comp, Functor.map_comp_apply]
      have h1 : K₁.te A₁' = K₁.tm.map q₁.op (K₁.te A₁) :=
        compatible_compatibleQQFromTerm (cwfTerm K₁) f A₁
      have h2 : K₂.te (K₂.ty.map f.op A₂) = K₂.tm.map q₂.op (K₂.te A₂) :=
        compatible_compatibleQQFromTerm (cwfTerm K₂) f A₂
      change K₂.tm.map (φ.extIso A₁').hom.op (K₂.tm.map (compextcompare K₂.ext _).hom.op
          (K₂.tm.map q₂.op (K₂.te A₂))) =
        K₂.tm.map q₁.op (K₂.tm.map (φ.extIso A₁).hom.op (K₂.te A₂))
      rw [← h2, cwf_te_compextcompare K₂, ← φ.te_comm A₁', ← φ.te_comm A₁,
        ← NatTrans.naturality_apply, h1]
    · change yoneda.map ((φ.extIso A₁').hom ≫
          (compextcompare K₂.ext (NatTrans.naturality_apply φ.tyIso.hom f.op A₁)).hom ≫ q₂) ≫
          yoneda.map (K₂.π A₂) = yoneda.map (q₁ ≫ (φ.extIso A₁).hom) ≫ yoneda.map (K₂.π A₂)
      rw [← yoneda.map_comp, ← yoneda.map_comp]; refine congrArg yoneda.map ?_
      have hq₁π : q₁ ≫ K₁.π A₁ = K₁.π A₁' ≫ f :=
        (compatibleQQFromTerm (cwfTerm K₁)).q_comp_π f A₁
      have hq₂π : q₂ ≫ K₂.π A₂ = K₂.π (K₂.ty.map f.op A₂) ≫ f :=
        (compatibleQQFromTerm (cwfTerm K₂)).q_comp_π f A₂
      simp only [Category.assoc]
      rw [hq₂π, compextcompare_comp_proj_assoc, ← Category.assoc (φ.extIso A₁').hom, φ.π_comm,
        φ.π_comm A₁, hq₁π]

/-- Canonical `q`-morphism structure over `S.toObjExt` extracted from `S`. -/
@[expose] def splitTypeCatQQ (S : SplitTypeCatStructure C) : QQMorphismStructure S.toObjExt :=
  ⟨S.toTypeCat.q, S.toTypeCat.isPullback, S.isSplit.q_id, S.isSplit.q_comp⟩

/-- Transport of a `SplitTypeCatIso` to a `CwFIso` between induced CwF structures. -/
@[expose] noncomputable def splitTypeCatToCwFMap {S₁ S₂ : SplitTypeCatStructure C}
    (ψ : SplitTypeCatIso S₁ S₂) : CwFIso (splitTypeCatToCwF S₁) (splitTypeCatToCwF S₂) where
  tyIso := ψ.tyIso
  extIso := ψ.extIso
  π_comm := ψ.π_comm
  tmIso := NatIso.ofComponents
    (fun Γ ↦
      { hom := ↾fun x : (splitTypeCatToCwF S₁).tm.obj Γ ↦
          let A₁ : S₁.toObjExt.ty.obj Γ := x.1
          let s₁ : Γ.unop ⟶ S₁.toObjExt.ext Γ.unop A₁ := x.2.1
          have hs₁ : s₁ ≫ S₁.toObjExt.π A₁ = 𝟙 Γ.unop := x.2.2
          ⟨ψ.tyIso.hom.app Γ A₁, ⟨s₁ ≫ (ψ.extIso A₁).hom, by rw [Category.assoc, ψ.π_comm, hs₁]⟩⟩
        inv := ↾fun y : (splitTypeCatToCwF S₂).tm.obj Γ ↦
          let B₂ : S₂.toObjExt.ty.obj Γ := y.1
          let s₂ : Γ.unop ⟶ S₂.toObjExt.ext Γ.unop B₂ := y.2.1
          have hs₂ : s₂ ≫ S₂.toObjExt.π B₂ = 𝟙 Γ.unop := y.2.2
          ⟨ψ.tyIso.inv.app Γ B₂,
            ⟨s₂ ≫ (compextcompare S₂.toObjExt.ext (by
                change B₂ = (ψ.tyIso.inv ≫ ψ.tyIso.hom).app Γ B₂; rw [Iso.inv_hom_id]; rfl)).hom ≫
                (ψ.extIso _).inv,
              by
                have hπ := congrArg ((ψ.extIso (ψ.tyIso.inv.app Γ B₂)).inv ≫ ·)
                  (ψ.π_comm (ψ.tyIso.inv.app Γ B₂))
                dsimp only at hπ; rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at hπ
                simp only [Category.assoc]; rw [← hπ, compextcompare_comp_proj, hs₂]⟩⟩
        hom_inv_id := by
          refine ConcreteCategory.ext (TypeCat.Fun.ext (funext fun ⟨A, ⟨s, hs⟩⟩ ↦ ?_))
          dsimp only
          have hA : (ψ.tyIso.inv.app Γ (ψ.tyIso.hom.app Γ A) : S₁.toObjExt.ty.obj Γ) = A := by
            change (ψ.tyIso.hom ≫ ψ.tyIso.inv).app Γ A = A; simp; rfl
          refine section_sigma_ext hA ?_
          change ((s ≫ (ψ.extIso A).hom) ≫ (compextcompare S₂.toObjExt.ext _).hom ≫
              (ψ.extIso _).inv) ≫ (compextcompare S₁.toObjExt.ext hA).hom = s
          rw [splitTypeCatIso_extIso_congr_inv ψ hA.symm, Category.assoc s (ψ.extIso A).hom,
            ← Category.assoc (ψ.extIso A).hom, Iso.hom_inv_id, Category.id_comp, Category.assoc s,
            compextcompare_hom_comp_hom, compextcompare_refl, Iso.refl_hom, Category.comp_id]
        inv_hom_id := by
          refine ConcreteCategory.ext (TypeCat.Fun.ext (funext fun ⟨B, ⟨t, ht⟩⟩ ↦ ?_))
          dsimp only
          have hB : (ψ.tyIso.hom.app Γ (ψ.tyIso.inv.app Γ B) : S₂.toObjExt.ty.obj Γ) = B := by
            change (ψ.tyIso.inv ≫ ψ.tyIso.hom).app Γ B = B; simp; rfl
          refine section_sigma_ext hB ?_
          change ((t ≫ (compextcompare S₂.toObjExt.ext _).hom ≫
              (ψ.extIso (ψ.tyIso.inv.app Γ B)).inv) ≫ (ψ.extIso _).hom) ≫
              (compextcompare S₂.toObjExt.ext hB).hom = t
          rw [Category.assoc t, Category.assoc (compextcompare S₂.toObjExt.ext _).hom,
            Iso.inv_hom_id, Category.comp_id, Category.assoc t, compextcompare_hom_comp_hom,
            compextcompare_refl, Iso.refl_hom, Category.comp_id] })
    (fun {Γ₁ Γ₂} f ↦ by
      rcases Γ₁ with ⟨Γ₁⟩; rcases Γ₂ with ⟨Γ₂⟩; rcases f with ⟨f⟩
      refine ConcreteCategory.ext (TypeCat.Fun.ext (funext fun ⟨A, ⟨s, hs⟩⟩ ↦ ?_))
      dsimp only
      let A₁ : S₁.toObjExt.ty.obj (op Γ₁) := A
      let s₁ : Γ₁ ⟶ S₁.toObjExt.ext Γ₁ A₁ := s
      have hs₁ : s₁ ≫ S₁.toObjExt.π A₁ = 𝟙 Γ₁ := hs
      have hnat : ψ.tyIso.hom.app (op Γ₂) (S₁.toObjExt.ty.map f.op A₁) =
          S₂.toObjExt.ty.map f.op (ψ.tyIso.hom.app (op Γ₁) A₁) :=
        NatTrans.naturality_apply ψ.tyIso.hom f.op A₁
      refine section_sigma_ext hnat ?_
      let Z₁ := splitTypeCatQQ S₁; let Z₂ := splitTypeCatQQ S₂
      let l₁ := (Z₁.isPullback f A₁).lift (f ≫ s₁) (𝟙 Γ₂)
        (by rw [Category.assoc, hs₁, Category.comp_id, Category.id_comp])
      let l₂ := (Z₂.isPullback f (ψ.tyIso.hom.app (op Γ₁) A₁)).lift
        (f ≫ s₁ ≫ (ψ.extIso A₁).hom) (𝟙 Γ₂)
        (by rw [Category.assoc, Category.assoc, ψ.π_comm, hs₁, Category.comp_id, Category.id_comp])
      change (l₁ ≫ (ψ.extIso (S₁.toObjExt.ty.map f.op A₁)).hom) ≫
          (compextcompare S₂.toObjExt.ext hnat).hom = l₂
      refine (Z₂.isPullback f (ψ.tyIso.hom.app (op Γ₁) A₁)).hom_ext ?_ ?_
      · have hcomm_f : (ψ.extIso (S₁.toObjExt.ty.map f.op A₁)).hom ≫
            (compextcompare S₂.toObjExt.ext hnat).hom ≫ Z₂.q f (ψ.tyIso.hom.app (op Γ₁) A₁) =
            Z₁.q f A₁ ≫ (ψ.extIso A₁).hom := ψ.q_comm f A₁
        rw [Category.assoc, Category.assoc l₁, hcomm_f, ← Category.assoc l₁,
          (Z₁.isPullback f A₁).lift_fst, Category.assoc f, (Z₂.isPullback f _).lift_fst]
      · rw [Category.assoc, Category.assoc l₁, compextcompare_comp_proj, ψ.π_comm,
          (Z₁.isPullback f A₁).lift_snd, (Z₂.isPullback f _).lift_snd])
  p_comm := rfl
  te_comm {Γ} A := by
    dsimp only
    let A₁ : S₁.toObjExt.ty.obj (op Γ) := A
    let Z₁ := splitTypeCatQQ S₁; let Z₂ := splitTypeCatQQ S₂
    have hnat : ψ.tyIso.hom.app (op (S₁.toObjExt.ext Γ A₁))
        (S₁.toObjExt.ty.map (S₁.toObjExt.π A₁).op A₁) =
        S₂.toObjExt.ty.map (ψ.extIso A₁).hom.op
          (S₂.toObjExt.ty.map (S₂.toObjExt.π (ψ.tyIso.hom.app (op Γ) A₁)).op
            (ψ.tyIso.hom.app (op Γ) A₁)) := by
      rw [NatTrans.naturality_apply ψ.tyIso.hom (S₁.toObjExt.π A₁).op A₁, ← ψ.π_comm A₁, op_comp,
        Functor.map_comp_apply]
    refine section_sigma_ext hnat ?_
    let d₁ := (Z₁.isPullback (S₁.toObjExt.π A₁) A₁).lift (𝟙 _) (𝟙 _) rfl
    let d₂ := (Z₂.isPullback (S₂.toObjExt.π (ψ.tyIso.hom.app (op Γ) A₁))
      (ψ.tyIso.hom.app (op Γ) A₁)).lift (𝟙 _) (𝟙 _) rfl
    let l₂ := (Z₂.isPullback (ψ.extIso A₁).hom
      (S₂.toObjExt.ty.map (S₂.toObjExt.π (ψ.tyIso.hom.app (op Γ) A₁)).op
        (ψ.tyIso.hom.app (op Γ) A₁))).lift ((ψ.extIso A₁).hom ≫ d₂) (𝟙 _)
      (by rw [Category.assoc, (Z₂.isPullback _ _).lift_snd, Category.comp_id, Category.id_comp])
    change (d₁ ≫ (ψ.extIso (S₁.toObjExt.ty.map (S₁.toObjExt.π A₁).op A₁)).hom) ≫
        (compextcompare S₂.toObjExt.ext hnat).hom = l₂
    refine (Z₂.isPullback (ψ.extIso A₁).hom _).hom_ext ?_ ?_
    · refine (Z₂.isPullback (S₂.toObjExt.π (ψ.tyIso.hom.app (op Γ) A₁))
        (ψ.tyIso.hom.app (op Γ) A₁)).hom_ext ?_ ?_
      · have hq : (compextcompare S₂.toObjExt.ext hnat).hom ≫
            Z₂.q (ψ.extIso A₁).hom
              (S₂.toObjExt.ty.map (S₂.toObjExt.π (ψ.tyIso.hom.app (op Γ) A₁)).op
                (ψ.tyIso.hom.app (op Γ) A₁)) ≫
            Z₂.q (S₂.toObjExt.π (ψ.tyIso.hom.app (op Γ) A₁)) (ψ.tyIso.hom.app (op Γ) A₁) =
            (compextcompare S₂.toObjExt.ext
              (NatTrans.naturality_apply ψ.tyIso.hom (S₁.toObjExt.π A₁).op A₁)).hom ≫
            Z₂.q (S₁.toObjExt.π A₁) (ψ.tyIso.hom.app (op Γ) A₁) := by
          have hqarg := q_congr_arg Z₂ (ψ.π_comm A₁).symm (ψ.tyIso.hom.app (op Γ) A₁)
          rw [← hqarg, Z₂.q_comp (ψ.extIso A₁).hom (S₂.toObjExt.π _) (ψ.tyIso.hom.app (op Γ) A₁),
            ← Category.assoc (compextcompare S₂.toObjExt.ext _).hom,
            compextcompare_hom_comp_hom_assoc, compextcompare_hom_comp_hom_assoc, Category.assoc]
        have hcomm : (ψ.extIso (S₁.toObjExt.ty.map (S₁.toObjExt.π A₁).op A₁)).hom ≫
            (compextcompare S₂.toObjExt.ext
              (NatTrans.naturality_apply ψ.tyIso.hom (S₁.toObjExt.π A₁).op A₁)).hom ≫
            Z₂.q (S₁.toObjExt.π A₁) (ψ.tyIso.hom.app (op Γ) A₁) =
            Z₁.q (S₁.toObjExt.π A₁) A₁ ≫ (ψ.extIso A₁).hom := ψ.q_comm (S₁.toObjExt.π A₁) A₁
        rw [Category.assoc _ (Z₂.q (ψ.extIso A₁).hom _),
          Category.assoc (d₁ ≫ _), Category.assoc d₁, hq, hcomm,
          ← Category.assoc d₁, (Z₁.isPullback (S₁.toObjExt.π A₁) A₁).lift_fst, Category.id_comp,
          (Z₂.isPullback (ψ.extIso A₁).hom _).lift_fst, Category.assoc (ψ.extIso A₁).hom,
          (Z₂.isPullback (S₂.toObjExt.π _) _).lift_fst, Category.comp_id]
      · rw [Category.assoc _ (Z₂.q (ψ.extIso A₁).hom _),
          Category.assoc (d₁ ≫ _), Category.assoc d₁, Z₂.q_comp_π,
          ← Category.assoc (compextcompare S₂.toObjExt.ext hnat).hom,
          compextcompare_comp_proj, ← Category.assoc (ψ.extIso _).hom, ψ.π_comm,
          ← Category.assoc d₁, (Z₁.isPullback (S₁.toObjExt.π A₁) A₁).lift_snd,
          Category.id_comp, (Z₂.isPullback (ψ.extIso A₁).hom _).lift_fst,
          Category.assoc (ψ.extIso A₁).hom, (Z₂.isPullback (S₂.toObjExt.π _) _).lift_snd,
          Category.comp_id]
    · rw [Category.assoc (d₁ ≫ _), Category.assoc d₁, compextcompare_comp_proj,
        ψ.π_comm, (Z₁.isPullback (S₁.toObjExt.π A₁) A₁).lift_snd,
        (Z₂.isPullback (ψ.extIso A₁).hom _).lift_snd]

/-- Unit CwF isomorphism `K ⟶ splitTypeCatToCwF (cwfToSplitTypeCat K)`. -/
@[expose] noncomputable def cwfUnitCwFIso (K : CwFStructure C) :
    CwFIso K (splitTypeCatToCwF (cwfToSplitTypeCat K)) :=
  let e₀ := (compatibleTermFromQQCompatibleQQFromTermIso (cwfTerm K)).symm
  { tyIso := (cwfToSplitTypeCatTyIso K).symm
    extIso := fun _ ↦ Iso.refl _
    π_comm := fun _ ↦ Category.id_comp _
    tmIso := e₀.iso ≪≫ NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
    p_comm := NatTrans.ext (funext fun Γ ↦ ConcreteCategory.ext (TypeCat.Fun.ext (funext fun t ↦
      congrArg (fun α : K.tm ⟶ K.ty ↦ α.app Γ t) e₀.p_comm)))
    te_comm := fun {Γ} A ↦ (e₀.te_comm A).trans (by
      have hid : (compatibleTermFromQQ (compatibleQQFromTerm (cwfTerm K))).tm.map (𝟙 (K.ext Γ A)).op
          ((compatibleTermFromQQ (compatibleQQFromTerm (cwfTerm K))).te A) =
          (compatibleTermFromQQ (compatibleQQFromTerm (cwfTerm K))).te A := by
        rw [op_id, CategoryTheory.Functor.map_id]; rfl
      exact hid.symm) }

/-- Counit split type-category isomorphism `cwfToSplitTypeCat (splitTypeCatToCwF S) ⟶ S`. -/
@[expose] noncomputable def splitTypeCatCounitIso (S : SplitTypeCatStructure C) :
    SplitTypeCatIso (cwfToSplitTypeCat (splitTypeCatToCwF S)) S where
  tyIso := cwfToSplitTypeCatTyIso (splitTypeCatToCwF S)
  extIso := fun _ ↦ Iso.refl _
  π_comm := fun _ ↦ Category.id_comp _
  q_comm {Γ' Γ} f A := by
    let A₀ : S.toObjExt.ty.obj (op Γ) := A
    have hq_eq : (cwfToSplitTypeCat (splitTypeCatToCwF S)).toTypeCat.q f A₀ =
        S.toTypeCat.q f A₀ := by
      change (compatibleQQFromTerm (cwfTerm (splitTypeCatToCwF S))).q f A₀ =
        (splitTypeCatQQ S).q f A₀
      exact congrArg (fun Z : QQMorphismStructure S.toObjExt ↦ Z.q f A₀)
        (eq_compatibleQQFromTerm_of_compatible (compatible_compatibleTermFromQQ _)).symm
    have hc : ∀ (e : S.toObjExt.ty.map f.op A₀ = S.toObjExt.ty.map f.op A₀),
        (compextcompare S.toObjExt.ext e).hom ≫ S.toTypeCat.q f A₀ = S.toTypeCat.q f A₀ := by
      intro e; rw [compextcompare_refl, Iso.refl_hom]; exact Category.id_comp _
    exact (Category.id_comp _).trans ((hc _).trans (hq_eq.symm.trans (Category.comp_id _).symm))

/-- Problem 3.18 / Construction 3.19 (`problem:equiv_sty_cwf`, `weq_sty_cwf`): full
groupoid equivalence between `CwFObj C` and `SplitTypeCatObj C`. -/
@[expose]
noncomputable def cwfGroupoidEquivSplitTypeCatGroupoid : CwFObj C ≌ SplitTypeCatObj C where
  functor :=
    { obj := fun K ↦ ⟨cwfToSplitTypeCat K.toCwF⟩
      map := fun φ ↦ cwfToSplitTypeCatMap φ
      map_id := fun _ ↦ SplitTypeCatIso.ext_eq_rfl
        (by ext Γ A; simp [cwfToSplitTypeCatMap, cwfToSplitTypeCatTyIso]; rfl)
        fun _ ↦ by dsimp only [cwfToSplitTypeCatMap, CwFIso.refl, SplitTypeCatIso.refl]; rfl
      map_comp := fun _ _ ↦ SplitTypeCatIso.ext_eq_rfl
        (by ext Γ A; simp [cwfToSplitTypeCatMap, cwfToSplitTypeCatTyIso]; rfl)
        fun _ ↦ by dsimp only [cwfToSplitTypeCatMap, CwFIso.trans, SplitTypeCatIso.trans]; rfl }
  inverse :=
    { obj := fun S ↦ ⟨splitTypeCatToCwF S.toSplitTypeCat⟩
      map := fun ψ ↦ splitTypeCatToCwFMap ψ
      map_id := fun _ ↦ CwFIso.ext_ty_ext_rfl (by ext Γ A; simp [splitTypeCatToCwFMap]; rfl)
        fun _ ↦ by dsimp only [splitTypeCatToCwFMap, CwFIso.refl, SplitTypeCatIso.refl]; rfl
      map_comp := fun _ _ ↦ CwFIso.ext_ty_ext_rfl (by ext Γ A; simp [splitTypeCatToCwFMap]; rfl)
        fun _ ↦ by dsimp only [splitTypeCatToCwFMap, CwFIso.trans, SplitTypeCatIso.trans]; rfl }
  unitIso := NatIso.ofComponents
    (fun K ↦ (Groupoid.isoEquivHom _ _).symm (cwfUnitCwFIso K.toCwF))
    (fun φ ↦ CwFIso.ext_ty_ext_rfl
      (by ext Γ A; simp [cwfUnitCwFIso, cwfToSplitTypeCatTyIso, splitTypeCatToCwFMap,
        cwfToSplitTypeCatMap]; rfl) fun _ ↦ by
        dsimp [Groupoid.isoEquivHom, cwfUnitCwFIso, CwFIso.trans, splitTypeCatToCwFMap,
          cwfToSplitTypeCatMap]
        exact heq_of_eq ((Category.comp_id _).trans (Category.id_comp _).symm))
  counitIso := NatIso.ofComponents
    (fun S ↦ (Groupoid.isoEquivHom _ _).symm (splitTypeCatCounitIso S.toSplitTypeCat))
    (fun ψ ↦ SplitTypeCatIso.ext_eq_rfl
      (by ext Γ A; simp [splitTypeCatCounitIso, cwfToSplitTypeCatTyIso, cwfToSplitTypeCatMap,
        splitTypeCatToCwFMap]; rfl) fun _ ↦ by
        dsimp [Groupoid.isoEquivHom, splitTypeCatCounitIso, SplitTypeCatIso.trans,
          cwfToSplitTypeCatMap, splitTypeCatToCwFMap]
        exact heq_of_eq ((Category.comp_id _).trans (Category.id_comp _).symm))
  functor_unitIso_comp K := SplitTypeCatIso.ext_eq_rfl
    (by ext Γ A; simp [cwfUnitCwFIso, splitTypeCatCounitIso, cwfToSplitTypeCatTyIso,
      cwfToSplitTypeCatMap]; rfl) fun _ ↦ by
      dsimp [Groupoid.isoEquivHom, cwfUnitCwFIso, splitTypeCatCounitIso, SplitTypeCatIso.trans,
        SplitTypeCatIso.refl, cwfToSplitTypeCatMap]
      exact heq_of_eq (Category.id_comp _)

/-- Problem 3.18 / Construction 3.19 (`problem:equiv_sty_cwf`, `weq_sty_cwf`): full
quotient bijection between isomorphism classes of CwF structures and split type-category
structures on `C`. -/
@[expose] noncomputable def cwfQuotientEquivSplitTypeCat :
    Quotient (cwfSetoid C) ≃ Quotient (splitTypeCatSetoid C) where
  toFun := Quotient.lift (fun K ↦ ⟦cwfToSplitTypeCat K⟧) fun _ _ ⟨φ⟩ ↦
    Quotient.sound ⟨cwfToSplitTypeCatMap φ⟩
  invFun := Quotient.lift (fun S ↦ ⟦splitTypeCatToCwF S⟧) fun _ _ ⟨ψ⟩ ↦
    Quotient.sound ⟨splitTypeCatToCwFMap ψ⟩
  left_inv := Quotient.ind fun K ↦ Quotient.sound ⟨(cwfUnitCwFIso K).symm⟩
  right_inv := Quotient.ind fun S ↦ Quotient.sound ⟨splitTypeCatCounitIso S⟩

@[simp, grind =]
lemma cwfQuotientEquivSplitTypeCat_mk (K : CwFStructure C) :
    cwfQuotientEquivSplitTypeCat (C := C) ⟦K⟧ = ⟦cwfToSplitTypeCat K⟧ := rfl

@[simp, grind =]
lemma cwfQuotientEquivSplitTypeCat_symm_mk (S : SplitTypeCatStructure C) :
    (cwfQuotientEquivSplitTypeCat (C := C)).symm ⟦S⟧ = ⟦splitTypeCatToCwF S⟧ := rfl

end Problem18

end Papers.arxiv_1705_04310
