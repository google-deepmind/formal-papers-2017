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

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Yoneda

/-!
# Categorical Structures for Dependent Type Theory

Formalization of the basic categorical structures for dependent type theory from Section 3.1 and
early Section 3.2 of Benedikt Ahrens, Peter LeFanu Lumsdaine, and Vladimir Voevodsky, *Categorical
structures for type theory in univalent foundations* (`arXiv:1705.04310v2`, `ALV1-lmcs.tex`,
2018-09-08), over an arbitrary category `C` without a terminal object requirement.

## Main declarations

- `Papers.arxiv_1705_04310.CwFStructure`: Fiore-style category with families structure on `C`.
- `Papers.arxiv_1705_04310.compextcompare`: comparison isomorphism `ext Γ A ≅ ext Γ B` induced by
  an equality `A = B` of types over `Γ`, together with its `simp` and projection-compatibility API.
- `Papers.arxiv_1705_04310.TypeCatStructure`, `Papers.arxiv_1705_04310.IsSplitTypeCat`,
  `Papers.arxiv_1705_04310.SplitTypeCatStructure`: type-categories, the splitness conditions, and
  bundled split type-category structures on `C`.
- `Papers.arxiv_1705_04310.ObjExtStructure`, `Papers.arxiv_1705_04310.CwFStructure.toObjExt`,
  `Papers.arxiv_1705_04310.SplitTypeCatStructure.toObjExt`: split object extension structures and
  projections from CwF and split type-category structures.
- `Papers.arxiv_1705_04310.TermStructure`: functional term-structures over an object extension
  structure `X`, with extensionality `TermStructure.ext_eq`.
- `Papers.arxiv_1705_04310.QQMorphismStructure`: split `q`-morphism structures over an object
  extension structure `X`, with `@[ext]` theorem `QQMorphismStructure.ext`.
- `Papers.arxiv_1705_04310.Compatible`: compatibility relation between a term-structure and a
  `q`-morphism structure over `X`.
- `Papers.arxiv_1705_04310.cwfRegroupedEquiv`, `Papers.arxiv_1705_04310.splitTypeCatRegroupedEquiv`:
  regrouping equivalences identifying CwF structures and split type-category structures with
  dependent pairs over `ObjExtStructure C`.

## Source correspondence

Corresponds to `ALV1-lmcs.tex` (`arXiv:1705.04310v2`, 2018-09-08), Section 3.1 and early
Section 3.2 (lines 397–613):

- Definition 3.1 (`def:cwf.fiore`, `cwf_structure`): `CwFStructure`.
- Definition 3.2 (`ALV1-lmcs.tex:442-446`, comparison `Δ_e`): `compextcompare`.
- Definition 3.3 (`def:split.type.cat`, `typecat_structure`, `is_split_typecat`,
  `split_typecat_structure`): `TypeCatStructure`, `IsSplitTypeCat`, `SplitTypeCatStructure`.
- Definition 3.4 (`ALV1-lmcs.tex:525-539`, `obj_ext_structure`): `ObjExtStructure`.
- Definition 3.5 (`def:cartesian.generator`, `term_fun_structure`): `TermStructure`.
- Problem 3.6 (`prob:weq-cwf-regrouped`) and Construction 3.7 (`constr:weq-cwf-regrouped`,
  `weq_cwf_cwf'_structure`): `cwfRegroupedEquiv`.
- Definition 3.8 (`def:cartesian.q.mors`, `qq_morphism_structure`): `QQMorphismStructure`.
- Problem 3.9 (`problem:weq-typecat-regrouped`) and Construction 3.10
  (`constr:weq-typecat-regrouped`, `weq_standalone_to_regrouped`): `splitTypeCatRegroupedEquiv`.
- Definition 3.11 (`ALV1-lmcs.tex:607-613`, compatibility `compat_X(Y, Z)`): `Compatible`.
-/

public section

namespace Papers.arxiv_1705_04310

open CategoryTheory Opposite

universe v u

section

variable {C : Type u} [Category.{v} C]

/-! ### Categories with families and context-extension comparison -/

/-- Definition 3.1 (`def:cwf.fiore`): a category with families (à la Fiore) structure on
a category `C`, without a terminal object requirement. It consists of type and term presheaves
`ty` and `tm`, a typing projection `p`, context extension `(ext Γ A, π A)`, and generic terms
`te A` making the fiber squares pullbacks. -/
structure CwFStructure (C : Type u) [Category.{v} C] where
  /-- The presheaf of types. -/
  ty : Cᵒᵖ ⥤ Type v
  /-- The presheaf of terms. -/
  tm : Cᵒᵖ ⥤ Type v
  /-- The typing projection natural transformation from terms to types. -/
  p : tm ⟶ ty
  /-- Context extension assigning `ext Γ A` to a context `Γ` and type `A`. -/
  ext : (Γ : C) → ty.obj (op Γ) → C
  /-- The display projection morphism `ext Γ A ⟶ Γ`. -/
  π : ∀ {Γ : C} (A : ty.obj (op Γ)), ext Γ A ⟶ Γ
  /-- The generic variable term in `tm.obj (op (ext Γ A))`. -/
  te : ∀ {Γ : C} (A : ty.obj (op Γ)), tm.obj (op (ext Γ A))
  /-- Compatibility of `te A` with `p`: `p(te A) = (π A)^* A`. -/
  p_te : ∀ {Γ : C} (A : ty.obj (op Γ)), p.app (op (ext Γ A)) (te A) = ty.map (π A).op A
  /-- The Yoneda square representing the fiber of `p` over `A` is a pullback. -/
  isPullback : ∀ {Γ : C} (A : ty.obj (op Γ)),
    IsPullback (yonedaEquiv.symm (te A)) (yoneda.map (π A)) p (yonedaEquiv.symm A)

/-- Definition 3.2 (`ALV1-lmcs.tex:442-446`): the comparison isomorphism `ext Γ A ≅ ext Γ B`
induced by an equality `e : A = B` of types over `Γ`. -/
@[expose]
def compextcompare {ty : C → Type v} (ext : (Γ : C) → ty Γ → C) {Γ : C} {A B : ty Γ}
    (e : A = B) : ext Γ A ≅ ext Γ B :=
  eqToIso (congrArg (ext Γ) e)

/-- Unfolding lemma for `compextcompare`. -/
lemma compextcompare_def {ty : C → Type v} (ext : (Γ : C) → ty Γ → C) {Γ : C} {A B : ty Γ}
    (e : A = B) : compextcompare ext e = eqToIso (congrArg (ext Γ) e) :=
  rfl

@[simp]
lemma compextcompare_hom {ty : C → Type v} (ext : (Γ : C) → ty Γ → C) {Γ : C} {A B : ty Γ}
    (e : A = B) : (compextcompare ext e).hom = eqToHom (congrArg (ext Γ) e) :=
  rfl

@[simp]
lemma compextcompare_inv {ty : C → Type v} (ext : (Γ : C) → ty Γ → C) {Γ : C} {A B : ty Γ}
    (e : A = B) : (compextcompare ext e).inv = eqToHom (congrArg (ext Γ) e.symm) :=
  rfl

@[simp]
lemma compextcompare_refl {ty : C → Type v} (ext : (Γ : C) → ty Γ → C) {Γ : C} {A : ty Γ}
    (e : A = A) : compextcompare ext e = Iso.refl (ext Γ A) :=
  rfl

@[simp]
lemma compextcompare_trans {ty : C → Type v} (ext : (Γ : C) → ty Γ → C) {Γ : C} {A B D : ty Γ}
    (e₁ : A = B) (e₂ : B = D) :
    compextcompare ext e₁ ≪≫ compextcompare ext e₂ = compextcompare ext (e₁.trans e₂) := by
  cases e₁
  cases e₂
  ext
  simp

@[simp]
lemma compextcompare_symm {ty : C → Type v} (ext : (Γ : C) → ty Γ → C) {Γ : C} {A B : ty Γ}
    (e : A = B) : (compextcompare ext e).symm = compextcompare ext e.symm := by
  cases e
  rfl

/-- Composing `compextcompare ext e` with the display projection `π B` yields `π A`. -/
@[reassoc]
lemma compextcompare_comp_proj {ty : C → Type v} (ext : (Γ : C) → ty Γ → C)
    (π : ∀ {Γ : C} (A : ty Γ), ext Γ A ⟶ Γ) {Γ : C} {A B : ty Γ} (e : A = B) :
    (compextcompare ext e).hom ≫ π B = π A := by
  cases e
  simp

/-- Composing `(compextcompare ext e).inv` with the display projection `π A` yields `π B`. -/
@[reassoc]
lemma compextcompare_inv_comp_proj {ty : C → Type v} (ext : (Γ : C) → ty Γ → C)
    (π : ∀ {Γ : C} (A : ty Γ), ext Γ A ⟶ Γ) {Γ : C} {A B : ty Γ} (e : A = B) :
    (compextcompare ext e).inv ≫ π A = π B := by
  cases e
  simp

/-! ### Type-categories and split type-categories -/

/-- Definition 3.3 (`def:split.type.cat`): a type-category structure on a category `C`
(without a terminal object requirement), consisting of families of types `ty Γ`, context
extension `(ext Γ A, π A)`, type reindexing `reindex`, and pullback squares along `q f A`. -/
structure TypeCatStructure (C : Type u) [Category.{v} C] where
  /-- The type of types over each context `Γ : C`. -/
  ty : C → Type v
  /-- Context extension assigning `ext Γ A` to `Γ` and `A : ty Γ`. -/
  ext : (Γ : C) → ty Γ → C
  /-- The display projection morphism `ext Γ A ⟶ Γ`. -/
  π : ∀ {Γ : C} (A : ty Γ), ext Γ A ⟶ Γ
  /-- Reindexing of types along morphisms `f : Γ' ⟶ Γ`. -/
  reindex : ∀ {Γ' Γ : C}, (Γ' ⟶ Γ) → ty Γ → ty Γ'
  /-- Lift of a morphism `f : Γ' ⟶ Γ` to extended contexts. -/
  q : ∀ {Γ' Γ : C} (f : Γ' ⟶ Γ) (A : ty Γ), ext Γ' (reindex f A) ⟶ ext Γ A
  /-- Each square formed by `q f A` and the display projections is a pullback. -/
  isPullback : ∀ {Γ' Γ : C} (f : Γ' ⟶ Γ) (A : ty Γ),
    IsPullback (q f A) (π (reindex f A)) (π A) f

/-- Commutativity of the pullback square in a `TypeCatStructure`. -/
@[reassoc]
lemma TypeCatStructure.q_comp_π (T : TypeCatStructure C) {Γ' Γ : C} (f : Γ' ⟶ Γ) (A : T.ty Γ) :
    T.q f A ≫ T.π A = T.π (T.reindex f A) ≫ f :=
  (T.isPullback f A).w

/-- Extensionality for `TypeCatStructure`: two type-category structures on `C` are equal when
their type families are equal and their context extensions, projections, reindexing maps, and `q`
morphisms are heterogeneously equal. -/
lemma TypeCatStructure.ext_eq {T₁ T₂ : TypeCatStructure C}
    (hty : T₁.ty = T₂.ty) (hext : T₁.ext ≍ T₂.ext) (hπ : @T₁.π ≍ @T₂.π)
    (hreindex : @T₁.reindex ≍ @T₂.reindex) (hq : @T₁.q ≍ @T₂.q) : T₁ = T₂ := by
  obtain ⟨ty₁, ext₁, π₁, r₁, q₁, _⟩ := T₁
  obtain ⟨ty₂, ext₂, π₂, r₂, q₂, _⟩ := T₂
  simp only at hty
  subst hty
  cases eq_of_heq hext
  cases eq_of_heq hπ
  cases eq_of_heq hreindex
  cases eq_of_heq hq
  rfl

/-- Definition 3.3 (`def:split.type.cat`): strict functoriality (splitness) conditions
on a `TypeCatStructure`. -/
structure IsSplitTypeCat (T : TypeCatStructure C) : Prop where
  /-- Reindexing along an identity morphism is the identity. -/
  reindex_id : ∀ {Γ : C} (A : T.ty Γ), T.reindex (𝟙 Γ) A = A
  /-- `q` along an identity morphism agrees with the context-extension comparison isomorphism. -/
  q_id : ∀ {Γ : C} (A : T.ty Γ), T.q (𝟙 Γ) A = (compextcompare T.ext (reindex_id A)).hom
  /-- Reindexing is strictly functorial with respect to composition. -/
  reindex_comp : ∀ {Γ'' Γ' Γ : C} (f' : Γ'' ⟶ Γ') (f : Γ' ⟶ Γ) (A : T.ty Γ),
    T.reindex (f' ≫ f) A = T.reindex f' (T.reindex f A)
  /-- `q` is strictly functorial with respect to composition up to `compextcompare`. -/
  q_comp : ∀ {Γ'' Γ' Γ : C} (f' : Γ'' ⟶ Γ') (f : Γ' ⟶ Γ) (A : T.ty Γ),
    T.q (f' ≫ f) A =
      (compextcompare T.ext (reindex_comp f' f A)).hom ≫ T.q f' (T.reindex f A) ≫ T.q f A

/-- Definition 3.3 (`def:split.type.cat`): a split type-category structure on `C`,
bundling a `TypeCatStructure C` together with a proof of `IsSplitTypeCat`. -/
@[ext]
structure SplitTypeCatStructure (C : Type u) [Category.{v} C] where
  /-- The underlying type-category structure. -/
  toTypeCat : TypeCatStructure C
  /-- Proof that `toTypeCat` satisfies the splitness axioms. -/
  isSplit : IsSplitTypeCat toTypeCat

@[simp]
lemma SplitTypeCatStructure.reindex_id (S : SplitTypeCatStructure C) {Γ : C}
    (A : S.toTypeCat.ty Γ) : S.toTypeCat.reindex (𝟙 Γ) A = A :=
  S.isSplit.reindex_id A

@[simp]
lemma SplitTypeCatStructure.q_id (S : SplitTypeCatStructure C) {Γ : C}
    (A : S.toTypeCat.ty Γ) :
    S.toTypeCat.q (𝟙 Γ) A = (compextcompare S.toTypeCat.ext (S.isSplit.reindex_id A)).hom :=
  S.isSplit.q_id A

@[simp]
lemma SplitTypeCatStructure.reindex_comp (S : SplitTypeCatStructure C) {Γ'' Γ' Γ : C}
    (f' : Γ'' ⟶ Γ') (f : Γ' ⟶ Γ) (A : S.toTypeCat.ty Γ) :
    S.toTypeCat.reindex (f' ≫ f) A = S.toTypeCat.reindex f' (S.toTypeCat.reindex f A) :=
  S.isSplit.reindex_comp f' f A

@[simp]
lemma SplitTypeCatStructure.q_comp (S : SplitTypeCatStructure C) {Γ'' Γ' Γ : C}
    (f' : Γ'' ⟶ Γ') (f : Γ' ⟶ Γ) (A : S.toTypeCat.ty Γ) :
    S.toTypeCat.q (f' ≫ f) A =
      (compextcompare S.toTypeCat.ext (S.isSplit.reindex_comp f' f A)).hom ≫
        S.toTypeCat.q f' (S.toTypeCat.reindex f A) ≫ S.toTypeCat.q f A :=
  S.isSplit.q_comp f' f A

/-! ### Object extension structures, term-structures, and q-morphism structures -/

/-- Definition 3.4 (`ALV1-lmcs.tex:525-539`): a (split) object extension structure on `C`,
capturing the shared type presheaf and context extension data of CwF and split type-category
structures. -/
structure ObjExtStructure (C : Type u) [Category.{v} C] where
  /-- The presheaf of types. -/
  ty : Cᵒᵖ ⥤ Type v
  /-- Context extension assigning `ext Γ A` to `Γ` and `A : ty.obj (op Γ)`. -/
  ext : (Γ : C) → ty.obj (op Γ) → C
  /-- The display projection morphism `ext Γ A ⟶ Γ`. -/
  π : ∀ {Γ : C} (A : ty.obj (op Γ)), ext Γ A ⟶ Γ

/-- Extensionality for `ObjExtStructure`: two object extension structures on `C` are equal when
their type presheaves are equal and their context extensions and projections are heterogeneously
equal. -/
lemma ObjExtStructure.ext_eq {X₁ X₂ : ObjExtStructure C}
    (hty : X₁.ty = X₂.ty) (hext : X₁.ext ≍ X₂.ext) (hπ : @X₁.π ≍ @X₂.π) : X₁ = X₂ := by
  obtain ⟨ty₁, ext₁, π₁⟩ := X₁
  obtain ⟨ty₂, ext₂, π₂⟩ := X₂
  simp only at hty
  subst hty
  cases eq_of_heq hext
  cases eq_of_heq hπ
  rfl

/-- Pointwise extensionality for `ObjExtStructure`. -/
lemma ObjExtStructure.ext_eq_of_heq_apply {X₁ X₂ : ObjExtStructure C}
    (hty : X₁.ty = X₂.ty)
    (hext : ∀ (Γ : C) (A₁ : X₁.ty.obj (op Γ)) (A₂ : X₂.ty.obj (op Γ)),
      HEq A₁ A₂ → X₁.ext Γ A₁ = X₂.ext Γ A₂)
    (hπ : ∀ {Γ : C} (A₁ : X₁.ty.obj (op Γ)) (A₂ : X₂.ty.obj (op Γ)),
      HEq A₁ A₂ → HEq (X₁.π A₁) (X₂.π A₂)) : X₁ = X₂ := by
  obtain ⟨ty₁, ext₁, π₁⟩ := X₁
  obtain ⟨ty₂, ext₂, π₂⟩ := X₂
  simp only at hty
  subst hty
  have hext' : ext₁ = ext₂ := funext fun Γ ↦ funext fun A ↦ hext Γ A A HEq.rfl
  subst hext'
  have hπ' : @π₁ = @π₂ := funext fun _ ↦ funext fun A ↦ eq_of_heq (hπ A A HEq.rfl)
  subst hπ'
  rfl

/-- The underlying object extension structure of a `CwFStructure`. -/
@[expose, simps]
def CwFStructure.toObjExt (c : CwFStructure C) : ObjExtStructure C where
  ty := c.ty
  ext := c.ext
  π := c.π

/-- The underlying object extension structure of a `SplitTypeCatStructure`. -/
@[expose]
def SplitTypeCatStructure.toObjExt (S : SplitTypeCatStructure C) : ObjExtStructure C where
  ty :=
    { obj := fun Γ ↦ S.toTypeCat.ty Γ.unop
      map := fun f ↦ TypeCat.ofHom (S.toTypeCat.reindex f.unop)
      map_id := fun _ ↦ by
        ext A
        exact S.isSplit.reindex_id A
      map_comp := fun f g ↦ by
        ext A
        exact S.isSplit.reindex_comp g.unop f.unop A }
  ext := S.toTypeCat.ext
  π := S.toTypeCat.π

@[simp]
lemma SplitTypeCatStructure.toObjExt_ty_obj (S : SplitTypeCatStructure C) (Γ : Cᵒᵖ) :
    S.toObjExt.ty.obj Γ = S.toTypeCat.ty Γ.unop :=
  rfl

lemma SplitTypeCatStructure.toObjExt_ty_map (S : SplitTypeCatStructure C) {Γ Γ' : Cᵒᵖ}
    (f : Γ ⟶ Γ') :
    S.toObjExt.ty.map f = ↾S.toTypeCat.reindex f.unop :=
  rfl

@[simp]
lemma SplitTypeCatStructure.toObjExt_ty_map_apply (S : SplitTypeCatStructure C)
    {Γ' Γ : C} (f : Γ' ⟶ Γ) (A : S.toTypeCat.ty Γ) :
    dsimp% S.toObjExt.ty.map f.op A = S.toTypeCat.reindex f A :=
  rfl

@[simp]
lemma SplitTypeCatStructure.toObjExt_ext (S : SplitTypeCatStructure C) (Γ : C)
    (A : S.toTypeCat.ty Γ) :
    S.toObjExt.ext Γ A = S.toTypeCat.ext Γ A :=
  rfl

@[simp]
lemma SplitTypeCatStructure.toObjExt_π (S : SplitTypeCatStructure C) {Γ : C}
    (A : S.toTypeCat.ty Γ) :
    S.toObjExt.π A = S.toTypeCat.π A :=
  rfl

/-- Definition 3.5 (`def:cartesian.generator`): a (functional) term-structure over an
object extension structure `X` on `C`. -/
structure TermStructure {C : Type u} [Category.{v} C] (X : ObjExtStructure C) where
  /-- The presheaf of terms. -/
  tm : Cᵒᵖ ⥤ Type v
  /-- The typing projection natural transformation `tm ⟶ X.ty`. -/
  p : tm ⟶ X.ty
  /-- The generic variable term in `tm.obj (op (X.ext Γ A))`. -/
  te : ∀ {Γ : C} (A : X.ty.obj (op Γ)), tm.obj (op (X.ext Γ A))
  /-- Compatibility of `te A` with `p`: `p(te A) = (X.π A)^* A`. -/
  p_te : ∀ {Γ : C} (A : X.ty.obj (op Γ)), p.app (op (X.ext Γ A)) (te A) = X.ty.map (X.π A).op A
  /-- The Yoneda square representing the fiber of `p` over `A` is a pullback. -/
  isPullback : ∀ {Γ : C} (A : X.ty.obj (op Γ)),
    IsPullback (yonedaEquiv.symm (te A)) (yoneda.map (X.π A)) p (yonedaEquiv.symm A)

/-- Extensionality for `TermStructure`: two term-structures over `X` are equal when their term
presheaves are equal and their projections and generic terms are heterogeneously equal. -/
lemma TermStructure.ext_eq {X : ObjExtStructure C} {Y₁ Y₂ : TermStructure X}
    (htm : Y₁.tm = Y₂.tm) (hp : HEq Y₁.p Y₂.p)
    (hte : ∀ {Γ : C} (A : X.ty.obj (op Γ)), HEq (Y₁.te A) (Y₂.te A)) : Y₁ = Y₂ := by
  obtain ⟨tm₁, p₁, te₁, _, _⟩ := Y₁
  obtain ⟨tm₂, p₂, te₂, _, _⟩ := Y₂
  simp only at htm
  subst htm
  cases eq_of_heq hp
  have hte' : @te₁ = @te₂ := funext fun _ ↦ funext fun A ↦ eq_of_heq (hte A)
  subst hte'
  rfl

private lemma eqToHom_types_heq {α β : Type v} (h : α = β) (x : α) :
    HEq ((eqToHom h : α ⟶ β) x) x := by
  subst h
  rfl

/-- Extensionality for `TermStructure` expressed via `eqToHom` along `Y₁.tm = Y₂.tm`. -/
lemma TermStructure.ext_eq_of_eqToHom {X : ObjExtStructure C} {Y₁ Y₂ : TermStructure X}
    (htm : Y₁.tm = Y₂.tm)
    (hp : Y₁.p = eqToHom htm ≫ Y₂.p)
    (hte : ∀ {Γ : C} (A : X.ty.obj (op Γ)),
      (eqToHom htm).app (op (X.ext Γ A)) (Y₁.te A) = Y₂.te A) : Y₁ = Y₂ :=
  TermStructure.ext_eq htm (by rw [hp]; exact eqToHom_comp_heq Y₂.p htm) fun {Γ} A ↦ by
    have happ := hte A
    rw [eqToHom_app] at happ
    exact (eqToHom_types_heq _ (Y₁.te A)).symm.trans (heq_of_eq happ)

/-- Definition 3.8 (`def:cartesian.q.mors`): a (split) `q`-morphism structure over an
object extension structure `X` on `C`. -/
structure QQMorphismStructure {C : Type u} [Category.{v} C] (X : ObjExtStructure C) where
  /-- Lift `q f A : X.ext Γ' (X.ty.map f.op A) ⟶ X.ext Γ A` of a morphism `f : Γ' ⟶ Γ`. -/
  q : ∀ {Γ' Γ : C} (f : Γ' ⟶ Γ) (A : X.ty.obj (op Γ)),
    X.ext Γ' (X.ty.map f.op A) ⟶ X.ext Γ A
  /-- Each square formed by `q f A` and the display projections is a pullback. -/
  isPullback : ∀ {Γ' Γ : C} (f : Γ' ⟶ Γ) (A : X.ty.obj (op Γ)),
    IsPullback (q f A) (X.π (X.ty.map f.op A)) (X.π A) f
  /-- `q` along an identity morphism agrees with the context-extension comparison isomorphism. -/
  q_id : ∀ {Γ : C} (A : X.ty.obj (op Γ)),
    q (𝟙 Γ) A = (compextcompare X.ext (by simp)).hom
  /-- `q` is strictly functorial with respect to composition up to `compextcompare`. -/
  q_comp : ∀ {Γ'' Γ' Γ : C} (f' : Γ'' ⟶ Γ') (f : Γ' ⟶ Γ) (A : X.ty.obj (op Γ)),
    q (f' ≫ f) A =
      (compextcompare X.ext (by simp)).hom ≫ q f' (X.ty.map f.op A) ≫ q f A

attribute [scoped simp] QQMorphismStructure.q_id QQMorphismStructure.q_comp

/-- Commutativity of the pullback square in a `QQMorphismStructure`. -/
@[reassoc]
lemma QQMorphismStructure.q_comp_π {X : ObjExtStructure C} (Z : QQMorphismStructure X)
    {Γ' Γ : C} (f : Γ' ⟶ Γ) (A : X.ty.obj (op Γ)) :
    Z.q f A ≫ X.π A = X.π (X.ty.map f.op A) ≫ f :=
  (Z.isPullback f A).w

/-- Extensionality for `QQMorphismStructure`: two `q`-morphism structures over `X` are equal if
their `q` fields agree pointwise. -/
@[ext]
theorem QQMorphismStructure.ext {X : ObjExtStructure C} {Z₁ Z₂ : QQMorphismStructure X}
    (h : ∀ {Γ' Γ : C} (f : Γ' ⟶ Γ) (A : X.ty.obj (op Γ)), Z₁.q f A = Z₂.q f A) :
    Z₁ = Z₂ := by
  obtain ⟨q₁, _, _, _⟩ := Z₁
  obtain ⟨q₂, _, _, _⟩ := Z₂
  have hq : @q₁ = @q₂ := funext fun _ ↦ funext fun _ ↦ funext fun f ↦ funext fun A ↦ h f A
  subst hq
  rfl

/-! ### Compatibility and regrouping equivalences -/

/-- Definition 3.11 (`ALV1-lmcs.tex:607-613`): compatibility relation between a term-structure
`Y` and a `q`-morphism structure `Z` over `X`: reindexing `Y.te A` along `Z.q f A` yields
`Y.te (X.ty.map f.op A)`. -/
@[expose]
def Compatible {X : ObjExtStructure C} (Y : TermStructure X) (Z : QQMorphismStructure X) : Prop :=
  ∀ {Γ' Γ : C} (f : Γ' ⟶ Γ) (A : X.ty.obj (op Γ)),
    Y.te (X.ty.map f.op A) = Y.tm.map (Z.q f A).op (Y.te A)

/-- Unfolding lemma for `Compatible`. -/
lemma compatible_def {X : ObjExtStructure C} (Y : TermStructure X) (Z : QQMorphismStructure X) :
    Compatible Y Z =
      ∀ {Γ' Γ : C} (f : Γ' ⟶ Γ) (A : X.ty.obj (op Γ)),
        Y.te (X.ty.map f.op A) = Y.tm.map (Z.q f A).op (Y.te A) :=
  rfl

@[simp, grind =]
lemma compatible_iff {X : ObjExtStructure C} (Y : TermStructure X) (Z : QQMorphismStructure X) :
    Compatible Y Z ↔
      ∀ {Γ' Γ : C} (f : Γ' ⟶ Γ) (A : X.ty.obj (op Γ)),
        Y.te (X.ty.map f.op A) = Y.tm.map (Z.q f A).op (Y.te A) := by rfl

/-- Apply compatibility to a morphism `f : Γ' ⟶ Γ` and type `A : X.ty.obj (op Γ)`. -/
lemma Compatible.apply {X : ObjExtStructure C} {Y : TermStructure X} {Z : QQMorphismStructure X}
    (h : Compatible Y Z) {Γ' Γ : C} (f : Γ' ⟶ Γ) (A : X.ty.obj (op Γ)) :
    Y.te (X.ty.map f.op A) = Y.tm.map (Z.q f A).op (Y.te A) :=
  h f A

end

/-- Problem 3.6 (`prob:weq-cwf-regrouped`) / Construction 3.7
(`constr:weq-cwf-regrouped`): regrouping equivalence between CwF structures on `C` and
pairs `(X, Y)` of an object extension structure `X` on `C` and a term-structure `Y` over `X`. -/
@[expose]
def cwfRegroupedEquiv (C : Type u) [Category.{v} C] :
    CwFStructure C ≃ Σ X : ObjExtStructure C, TermStructure X where
  toFun c :=
    ⟨c.toObjExt,
      { tm := c.tm
        p := c.p
        te := c.te
        p_te := c.p_te
        isPullback := c.isPullback }⟩
  invFun p :=
    { ty := p.1.ty
      tm := p.2.tm
      p := p.2.p
      ext := p.1.ext
      π := p.1.π
      te := p.2.te
      p_te := p.2.p_te
      isPullback := p.2.isPullback }
  left_inv _ := rfl
  right_inv _ := rfl

section

variable {C : Type u} [Category.{v} C]

@[simp]
lemma cwfRegroupedEquiv_apply (c : CwFStructure C) :
    cwfRegroupedEquiv C c =
      ⟨c.toObjExt,
        { tm := c.tm
          p := c.p
          te := c.te
          p_te := c.p_te
          isPullback := c.isPullback }⟩ :=
  rfl

@[simp]
lemma cwfRegroupedEquiv_symm_apply (p : Σ X : ObjExtStructure C, TermStructure X) :
    (cwfRegroupedEquiv C).symm p =
      { ty := p.1.ty
        tm := p.2.tm
        p := p.2.p
        ext := p.1.ext
        π := p.1.π
        te := p.2.te
        p_te := p.2.p_te
        isPullback := p.2.isPullback } :=
  rfl

lemma cwfRegroupedEquiv_apply_fst (c : CwFStructure C) :
    (cwfRegroupedEquiv C c).1 = c.toObjExt :=
  rfl

lemma cwfRegroupedEquiv_apply_snd_tm (c : CwFStructure C) :
    (cwfRegroupedEquiv C c).2.tm = c.tm :=
  rfl

end

/-- Problem 3.9 (`problem:weq-typecat-regrouped`) / Construction 3.10
(`constr:weq-typecat-regrouped`): regrouping equivalence between split type-category
structures on `C` and pairs `(X, Z)` consisting of an object extension structure `X` on `C` and
a `q`-morphism structure `Z` over `X`. -/
@[expose]
def splitTypeCatRegroupedEquiv (C : Type u) [Category.{v} C] :
    SplitTypeCatStructure C ≃ Σ X : ObjExtStructure C, QQMorphismStructure X where
  toFun S :=
    ⟨S.toObjExt,
      { q := S.toTypeCat.q
        isPullback := S.toTypeCat.isPullback
        q_id := S.isSplit.q_id
        q_comp := S.isSplit.q_comp }⟩
  invFun p :=
    { toTypeCat :=
        { ty := fun Γ ↦ p.1.ty.obj (op Γ)
          ext := p.1.ext
          π := p.1.π
          reindex := fun f A ↦ p.1.ty.map f.op A
          q := p.2.q
          isPullback := p.2.isPullback }
      isSplit :=
        { reindex_id := fun A ↦ by simp
          q_id := p.2.q_id
          reindex_comp := fun f' f A ↦ by simp
          q_comp := p.2.q_comp } }
  left_inv _ := rfl
  right_inv _ := rfl

section

variable {C : Type u} [Category.{v} C]

@[simp]
lemma splitTypeCatRegroupedEquiv_apply (S : SplitTypeCatStructure C) :
    splitTypeCatRegroupedEquiv C S =
      ⟨S.toObjExt,
        { q := S.toTypeCat.q
          isPullback := S.toTypeCat.isPullback
          q_id := S.isSplit.q_id
          q_comp := S.isSplit.q_comp }⟩ :=
  rfl

@[simp]
lemma splitTypeCatRegroupedEquiv_symm_apply
    (p : Σ X : ObjExtStructure C, QQMorphismStructure X) :
    (splitTypeCatRegroupedEquiv C).symm p =
      { toTypeCat :=
          { ty := fun Γ ↦ p.1.ty.obj (op Γ)
            ext := p.1.ext
            π := p.1.π
            reindex := fun f A ↦ p.1.ty.map f.op A
            q := p.2.q
            isPullback := p.2.isPullback }
        isSplit :=
          { reindex_id := fun A ↦ by simp
            q_id := p.2.q_id
            reindex_comp := fun f' f A ↦ by simp
            q_comp := p.2.q_comp } } :=
  rfl

lemma splitTypeCatRegroupedEquiv_apply_fst (S : SplitTypeCatStructure C) :
    (splitTypeCatRegroupedEquiv C S).1 = S.toObjExt :=
  rfl

/-- Applying `splitTypeCatRegroupedEquiv` preserves the lifted `q`-morphisms. -/
lemma splitTypeCatRegroupedEquiv_apply_snd_q (S : SplitTypeCatStructure C) {Γ' Γ : C}
    (f : Γ' ⟶ Γ) (A : S.toTypeCat.ty Γ) :
    (splitTypeCatRegroupedEquiv C S).2.q f A = S.toTypeCat.q f A :=
  rfl

end

end Papers.arxiv_1705_04310
