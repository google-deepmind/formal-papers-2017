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

public import Papers.arxiv_1705_04310.CwFAndTypeCatEquiv
public import Papers.arxiv_1705_04310.RelativeUniverses

/-!
# Representable Maps of Presheaves and Comparison with CwF Structures

Formalization of representable maps of presheaves (Definition 5.1) and their equivalence with
Fiore-style CwF structures (Lemma 5.2) from Section 5.1 of Benedikt Ahrens, Peter LeFanu
Lumsdaine, and Vladimir Voevodsky, *Categorical structures for type theory in univalent
foundations* (`arXiv:1705.04310v2`, `ALV1-lmcs.tex`, 2018-09-08).

We formalize:
- fiber representations `FiberRep p A`, their isomorphisms `FiberRepIso`, and uniqueness up to
  unique isomorphism (`FiberRep.existsUnique_iso`), unique `PathGroupoid`-path
  (`FiberRep.existsUnique_path`), and strict equality in the gaunt case
  (`FiberRep.subsingleton_of_isGauntCategory`);
- representable maps of presheaves `IsRepresentable`, `RepMap C`, and their equivalence with
  `WeakRelUniverse (yoneda (C := C))`; and
- the equivalence between CwF structures and representable maps in the gaunt, fiberwise-strict,
  groupoid (`CwFObj C ≌ RepMapObj C`), and quotient (`Quotient (cwfSetoid C) ≃ Quotient
  (repMapSetoid C)`) settings.

## Main declarations

- **Fiber representations and representable maps**:
  - `FiberRep`, `FiberRep.ext_eq`, `FiberRep.equivFPullback`, `FiberRepIso`,
    `FiberRep.existsUnique_iso`, `FiberRep.existsUnique_path`,
    `FiberRep.subsingleton_of_isGauntCategory`.
  - `IsRepresentable`, `isRepresentable_def`, `isRepresentable_iff`,
    `isRepresentable_iff_weakRelUniverse`, `IsRepresentable.of_arrowIso`,
    `isRepresentable_iff_of_arrowIso`.
  - `RepMap`, `RepMap.toArrow`, `CwFStructure.isRepresentable_p`, `CwFStructure.toRepMap`,
    `RepMap.toCwF`, `RepMapIso`, `RepMapObj`, `instGroupoidRepMapObj`, `repMapSetoid`.
- **CwF to representable map equivalences**:
  - `cwfEquivRepMapOfIsGauntCategory`, `CwFFiberObj`, `CwFFiberIso`, `instGroupoidCwFFiberObj`,
    `cwfFiberGroupoidEquivRepMap`, `cwfForgetFunctor`, `cwfIsoOfRepMapIso`,
    `cwfGroupoidEquivRepMapGroupoid`, `cwfQuotientEquivRepMap`.

## Source correspondence

- `ALV1-lmcs.tex` (`arXiv:1705.04310v2`, 2018-09-08), Section 5.1 (*Representable maps of
  presheaves*, lines 989–1018):
  - Definition 5.1 (`def:rep_map`, `rep_map`): `FiberRep`, `IsRepresentable`, `RepMap`.
  - Lemma 5.2 (`lemma:map_cwf_rep_equiv`, `isweq_from_cwf_to_rep`):
    `FiberRep.existsUnique_iso`, `FiberRep.existsUnique_path`, `cwfEquivRepMapOfIsGauntCategory`,
    `cwfFiberGroupoidEquivRepMap`, `cwfGroupoidEquivRepMapGroupoid`, `cwfQuotientEquivRepMap`.
-/

public section

namespace Papers.arxiv_1705_04310

open CategoryTheory Opposite CategoryTheory.Limits

universe w v u

section RepresentableMaps

variable {C : Type u} [Category.{v} C]

/-- A representation of the fiber of a presheaf morphism `p : Arrow (Cᵒᵖ ⥤ Type v)` over a
type `A : p.right.obj (op Γ)`: an extended context `ext : C`, display projection `π : ext ⟶ Γ`,
and generic term `te : p.left.obj (op ext)` whose Yoneda square is a pullback. -/
structure FiberRep (p : Arrow (Cᵒᵖ ⥤ Type v)) {Γ : C} (A : p.right.obj (op Γ)) :
    Type (max u v) where
  /-- The extended context object `Γ.A`. -/
  ext : C
  /-- The display projection morphism `ext ⟶ Γ`. -/
  π : ext ⟶ Γ
  /-- The generic variable term in `p.left.obj (op ext)`. -/
  te : p.left.obj (op ext)
  /-- Compatibility of `te` with `p`: `p(te) = π^* A`. -/
  p_te : p.hom.app (op ext) te = p.right.map π.op A
  /-- The Yoneda square representing the fiber of `p` over `A` is a pullback. -/
  isPullback :
    IsPullback (yonedaEquiv.symm te) (yoneda.map π) p.hom (yonedaEquiv.symm A)

namespace FiberRep

/-- Extensionality for `FiberRep` using `eqToHom` along an equality of extended contexts. -/
lemma ext_eq {p : Arrow (Cᵒᵖ ⥤ Type v)} {Γ : C} {A : p.right.obj (op Γ)}
    {F₁ F₂ : FiberRep p A} (hext : F₁.ext = F₂.ext)
    (hπ : F₁.π = eqToHom hext ≫ F₂.π)
    (hte : F₁.te = p.left.map (eqToHom hext).op F₂.te) : F₁ = F₂ := by
  obtain ⟨e₁, π₁, t₁, _, _⟩ := F₁
  obtain ⟨e₂, π₂, t₂, _, _⟩ := F₂
  simp only at hext
  subst hext
  simp only [eqToHom_refl, Category.id_comp, op_id, CategoryTheory.Functor.map_id,
    types_id_apply] at hπ hte
  subst hπ hte
  rfl

/-- Equivalence between `FiberRep p A` and `FPullback yoneda p (yonedaEquiv.symm A)`. -/
@[expose] def equivFPullback (p : Arrow (Cᵒᵖ ⥤ Type v)) {Γ : C} (A : p.right.obj (op Γ)) :
    FiberRep p A ≃ FPullback (yoneda (C := C)) p (yonedaEquiv.symm A) where
  toFun F :=
    { dom := F.ext
      proj := F.π
      top := yonedaEquiv.symm F.te
      isPullback := F.isPullback }
  invFun F :=
    { ext := F.dom
      π := F.proj
      te := yonedaEquiv F.top
      p_te := by
        have hw : F.top ≫ p.hom = yoneda.map F.proj ≫ yonedaEquiv.symm A := F.w
        have h := congrArg yonedaEquiv hw
        rw [yonedaEquiv_comp, yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply] at h
        exact h
      isPullback := by
        simpa [Equiv.symm_apply_apply] using F.isPullback }
  left_inv F := by
    obtain ⟨e, π, t, hp, hpb⟩ := F
    simp
  right_inv F := by
    obtain ⟨d, pr, top, hpb⟩ := F
    dsimp only
    congr 1
    exact Equiv.symm_apply_apply yonedaEquiv top

@[simp]
lemma equivFPullback_apply_dom (p : Arrow (Cᵒᵖ ⥤ Type v)) {Γ : C} (A : p.right.obj (op Γ))
    (F : FiberRep p A) : (equivFPullback p A F).dom = F.ext := rfl

@[simp]
lemma equivFPullback_symm_apply_ext (p : Arrow (Cᵒᵖ ⥤ Type v)) {Γ : C} (A : p.right.obj (op Γ))
    (F : FPullback (yoneda (C := C)) p (yonedaEquiv.symm A)) :
    ((equivFPullback p A).symm F).ext = F.dom := rfl

end FiberRep

/-- An isomorphism between two fiber representations `F₁, F₂ : FiberRep p A` consists of an
isomorphism `iso : F₁.ext ≅ F₂.ext` commuting with `π` and `te`. -/
@[ext]
structure FiberRepIso {p : Arrow (Cᵒᵖ ⥤ Type v)} {Γ : C} {A : p.right.obj (op Γ)}
    (F₁ F₂ : FiberRep p A) : Type v where
  /-- The underlying isomorphism between extended contexts in `C`. -/
  iso : F₁.ext ≅ F₂.ext
  /-- Compatibility with the display projections. -/
  π_eq : iso.hom ≫ F₂.π = F₁.π
  /-- Compatibility with the generic terms. -/
  te_eq : p.left.map iso.hom.op F₂.te = F₁.te

attribute [scoped simp] FiberRepIso.te_eq

namespace FiberRepIso

attribute [reassoc (attr := simp)] π_eq

/-- Identity isomorphism of a fiber representation. -/
@[expose, simps]
def refl {p : Arrow (Cᵒᵖ ⥤ Type v)} {Γ : C} {A : p.right.obj (op Γ)} (F : FiberRep p A) :
    FiberRepIso F F where
  iso := Iso.refl F.ext
  π_eq := Category.id_comp F.π
  te_eq := by simp

/-- Inverse of a fiber representation isomorphism. -/
@[expose, simps]
def symm {p : Arrow (Cᵒᵖ ⥤ Type v)} {Γ : C} {A : p.right.obj (op Γ)} {F₁ F₂ : FiberRep p A}
    (φ : FiberRepIso F₁ F₂) : FiberRepIso F₂ F₁ where
  iso := φ.iso.symm
  π_eq := by simp [Iso.inv_comp_eq]
  te_eq := by
    have h : p.left.map φ.iso.inv.op (p.left.map φ.iso.hom.op F₂.te) =
        p.left.map φ.iso.inv.op F₁.te := congrArg _ φ.te_eq
    rw [← Functor.map_comp_apply, ← op_comp, Iso.inv_hom_id, op_id,
      CategoryTheory.Functor.map_id,
      types_id_apply] at h
    exact h.symm

/-- Composition of fiber representation isomorphisms. -/
@[expose, simps]
def trans {p : Arrow (Cᵒᵖ ⥤ Type v)} {Γ : C} {A : p.right.obj (op Γ)}
    {F₁ F₂ F₃ : FiberRep p A} (φ : FiberRepIso F₁ F₂) (ψ : FiberRepIso F₂ F₃) :
    FiberRepIso F₁ F₃ where
  iso := φ.iso ≪≫ ψ.iso
  π_eq := by simp
  te_eq := by
    dsimp
    rw [Functor.map_comp_apply, ψ.te_eq, φ.te_eq]

/-- Canonical isomorphism between any two fiber representations over `A`, obtained from the unique
`FPullbackIso` via full faithfulness of the Yoneda embedding. -/
@[expose]
noncomputable def canonical {p : Arrow (Cᵒᵖ ⥤ Type v)} {Γ : C} {A : p.right.obj (op Γ)}
    (F₁ F₂ : FiberRep p A) : FiberRepIso F₁ F₂ :=
  let φ := FPullbackIso.canonical (FiberRep.equivFPullback p A F₁)
    (FiberRep.equivFPullback p A F₂)
  { iso := φ.iso
    π_eq := φ.proj_eq
    te_eq := by
      apply yonedaEquiv.symm.injective
      rw [← yonedaEquiv_symm_naturality_left]
      exact φ.top_eq }

/-- There is at most one `FiberRepIso` between any two fiber representations of `p` over `A`. -/
instance instSubsingleton {p : Arrow (Cᵒᵖ ⥤ Type v)} {Γ : C} {A : p.right.obj (op Γ)}
    (F₁ F₂ : FiberRep p A) : Subsingleton (FiberRepIso F₁ F₂) where
  allEq φ ψ := by
    ext
    apply Yoneda.fullyFaithful.map_injective
    refine F₂.isPullback.hom_ext ?_ ?_
    · rw [yonedaEquiv_symm_naturality_left, φ.te_eq, yonedaEquiv_symm_naturality_left, ψ.te_eq]
    · rw [← yoneda.map_comp, ← yoneda.map_comp, φ.π_eq, ψ.π_eq]

/-- Any two fiber representations of `p` over `A` admit a unique `FiberRepIso`. -/
theorem existsUnique {p : Arrow (Cᵒᵖ ⥤ Type v)} {Γ : C} {A : p.right.obj (op Γ)}
    (F₁ F₂ : FiberRep p A) :
    ∃ φ : FiberRepIso F₁ F₂, ∀ ψ : FiberRepIso F₁ F₂, ψ = φ :=
  ⟨canonical F₁ F₂, fun ψ ↦ Subsingleton.elim ψ _⟩

end FiberRepIso

namespace FiberRep

/-- Any two fiber representations of `p` over `A` admit a unique isomorphism `F₁.ext ≅ F₂.ext` in
`C` commuting with the display projections and generic terms. -/
theorem existsUnique_iso {p : Arrow (Cᵒᵖ ⥤ Type v)} {Γ : C} {A : p.right.obj (op Γ)}
    (F₁ F₂ : FiberRep p A) :
    ∃! e : F₁.ext ≅ F₂.ext, e.hom ≫ F₂.π = F₁.π ∧ p.left.map e.hom.op F₂.te = F₁.te := by
  obtain ⟨φ, hφ⟩ := FiberRepIso.existsUnique F₁ F₂
  refine ⟨φ.iso, ⟨φ.π_eq, φ.te_eq⟩, fun e ⟨hπ, hte⟩ ↦ ?_⟩
  exact congrArg FiberRepIso.iso (hφ ⟨e, hπ, hte⟩)

/-- For any univalent `PathGroupoid` on `C`, two fiber representations of `p` over `A` admit a
unique path in `G.Hom F₁.ext F₂.ext` whose induced isomorphism commutes with `π` and `te`. -/
theorem existsUnique_path {G : PathGroupoid.{w} C} (hG : G.IsUnivalent)
    {p : Arrow (Cᵒᵖ ⥤ Type v)} {Γ : C} {A : p.right.obj (op Γ)} (F₁ F₂ : FiberRep p A) :
    ∃! q : G.Hom F₁.ext F₂.ext,
      (G.idToIso q).hom ≫ F₂.π = F₁.π ∧ p.left.map (G.idToIso q).hom.op F₂.te = F₁.te := by
  obtain ⟨e, ⟨hπ, hte⟩, he⟩ := existsUnique_iso F₁ F₂
  let q := (hG.isoToPathEquiv F₁.ext F₂.ext).symm e
  refine ⟨q, ?_, fun q' ⟨hπ', hte'⟩ ↦ ?_⟩
  · simp [q, hπ, hte]
  · apply (hG.isoToPathEquiv F₁.ext F₂.ext).injective
    simpa [q] using he (G.idToIso q') ⟨hπ', hte'⟩

/-- When `C` is gaunt, any two fiber representations of `p` over `A` are strictly equal. -/
theorem subsingleton_of_isGauntCategory (hC : IsGauntCategory C)
    (p : Arrow (Cᵒᵖ ⥤ Type v)) {Γ : C} (A : p.right.obj (op Γ)) :
    Subsingleton (FiberRep p A) := by
  let : Subsingleton (FPullback (yoneda (C := C)) p (yonedaEquiv.symm A)) :=
    FPullback.subsingleton_of_isGauntCategory hC
  exact (equivFPullback p A).subsingleton

end FiberRep

/-- Definition 5.1 (`def:rep_map`): a morphism `p : Arrow (Cᵒᵖ ⥤ Type v)` of presheaves
is representable (`rep_map`) when every fiber over `Γ : C` and `A : p.right.obj (op Γ)` admits at
least one representation. -/
@[expose] def IsRepresentable (p : Arrow (Cᵒᵖ ⥤ Type v)) : Prop :=
  ∀ {Γ : C} (A : p.right.obj (op Γ)), Nonempty (FiberRep p A)

/-- Unfolding lemma for `IsRepresentable`. -/
lemma isRepresentable_def (p : Arrow (Cᵒᵖ ⥤ Type v)) :
    IsRepresentable p = ∀ {Γ : C} (A : p.right.obj (op Γ)), Nonempty (FiberRep p A) :=
  rfl

@[simp, grind =]
theorem isRepresentable_iff (p : Arrow (Cᵒᵖ ⥤ Type v)) :
    IsRepresentable p ↔ ∀ {Γ : C} (A : p.right.obj (op Γ)), Nonempty (FiberRep p A) :=
  Iff.rfl

/-- `IsRepresentable` is equivalent to `WeakRelUniverse yoneda`. -/
theorem isRepresentable_iff_weakRelUniverse (p : Arrow (Cᵒᵖ ⥤ Type v)) :
    IsRepresentable p ↔ WeakRelUniverse (yoneda (C := C)) p := by
  rw [isRepresentable_iff, weakRelUniverse_iff]
  constructor
  · intro hp Γ f
    obtain ⟨F⟩ := hp (yonedaEquiv f)
    exact ⟨by simpa using FiberRep.equivFPullback p (yonedaEquiv f) F⟩
  · intro hp Γ A
    obtain ⟨F⟩ := hp (yonedaEquiv.symm A)
    exact ⟨(FiberRep.equivFPullback p A).symm F⟩

/-- `IsRepresentable` is preserved under isomorphism in `Arrow (Cᵒᵖ ⥤ Type v)`. -/
theorem IsRepresentable.of_arrowIso {p q : Arrow (Cᵒᵖ ⥤ Type v)} (φ : p ≅ q)
    (hp : IsRepresentable p) : IsRepresentable q := by
  rw [isRepresentable_iff_weakRelUniverse] at hp ⊢
  exact weakRelUniverse_of_arrowIso φ hp

/-- `IsRepresentable` is invariant under isomorphism in `Arrow (Cᵒᵖ ⥤ Type v)`. -/
theorem isRepresentable_iff_of_arrowIso {p q : Arrow (Cᵒᵖ ⥤ Type v)} (φ : p ≅ q) :
    IsRepresentable p ↔ IsRepresentable q :=
  ⟨IsRepresentable.of_arrowIso φ, IsRepresentable.of_arrowIso φ.symm⟩

/-- Definition 5.1 (`def:rep_map`): a representable map of presheaves on `C` (`rep_map`),
a natural transformation `p : tm ⟶ ty` whose fibers over every `A : ty.obj (op Γ)` admit a
representation. -/
@[ext]
structure RepMap (C : Type u) [Category.{v} C] : Type (max u (v + 1)) where
  /-- The presheaf of types. -/
  ty : Cᵒᵖ ⥤ Type v
  /-- The presheaf of terms. -/
  tm : Cᵒᵖ ⥤ Type v
  /-- The typing projection natural transformation `tm ⟶ ty`. -/
  p : tm ⟶ ty
  /-- Proof that `Arrow.mk p` is representable. -/
  isRepresentable : IsRepresentable (Arrow.mk p)

/-- The underlying arrow `Arrow.mk R.p` in `Cᵒᵖ ⥤ Type v` of a `RepMap C`. -/
@[expose] def RepMap.toArrow (R : RepMap C) : Arrow (Cᵒᵖ ⥤ Type v) :=
  Arrow.mk R.p

@[simp]
lemma RepMap.toArrow_left (R : RepMap C) : R.toArrow.left = R.tm := rfl

@[simp]
lemma RepMap.toArrow_right (R : RepMap C) : R.toArrow.right = R.ty := rfl

@[simp]
lemma RepMap.toArrow_hom (R : RepMap C) : R.toArrow.hom = R.p := rfl

/-- The underlying typing projection `K.p` of any `CwFStructure` is representable. -/
theorem CwFStructure.isRepresentable_p (K : CwFStructure C) :
    IsRepresentable (Arrow.mk K.p) :=
  fun A ↦ ⟨⟨K.ext _ A, K.π A, K.te A, K.p_te A, K.isPullback A⟩⟩

/-- Forgetful map from `CwFStructure C` to `RepMap C` forgetting chosen representations. -/
@[expose] def CwFStructure.toRepMap (K : CwFStructure C) : RepMap C where
  ty := K.ty
  tm := K.tm
  p := K.p
  isRepresentable := K.isRepresentable_p

@[simp]
lemma CwFStructure.toRepMap_ty (K : CwFStructure C) : K.toRepMap.ty = K.ty := rfl

@[simp]
lemma CwFStructure.toRepMap_tm (K : CwFStructure C) : K.toRepMap.tm = K.tm := rfl

@[simp]
lemma CwFStructure.toRepMap_p (K : CwFStructure C) : K.toRepMap.p = K.p := rfl

/-- Choose a `CwFStructure C` underlying a `RepMap C` via choice. -/
@[expose] noncomputable def RepMap.toCwF (R : RepMap C) : CwFStructure C where
  ty := R.ty
  tm := R.tm
  p := R.p
  ext _ A := (R.isRepresentable A).some.ext
  π A := (R.isRepresentable A).some.π
  te A := (R.isRepresentable A).some.te
  p_te A := (R.isRepresentable A).some.p_te
  isPullback A := (R.isRepresentable A).some.isPullback

@[simp]
lemma RepMap.toCwF_toRepMap (R : RepMap C) : R.toCwF.toRepMap = R := by
  rcases R with ⟨ty, tm, p, h⟩
  rfl

/-- An isomorphism between two representable maps `R₁, R₂ : RepMap C` consists of natural
isomorphisms `tyIso : R₁.ty ≅ R₂.ty` and `tmIso : R₁.tm ≅ R₂.tm` commuting with `p`. -/
@[ext]
structure RepMapIso (R₁ R₂ : RepMap C) : Type (max u v) where
  /-- Natural isomorphism between the type presheaves. -/
  tyIso : R₁.ty ≅ R₂.ty
  /-- Natural isomorphism between the term presheaves. -/
  tmIso : R₁.tm ≅ R₂.tm
  /-- Compatibility with the typing projections `p`. -/
  p_comm : tmIso.hom ≫ R₂.p = R₁.p ≫ tyIso.hom

namespace RepMapIso

/-- Identity isomorphism on a `RepMap C`. -/
@[expose, simps]
def refl (R : RepMap C) : RepMapIso R R where
  tyIso := Iso.refl R.ty
  tmIso := Iso.refl R.tm
  p_comm := by simp

/-- Inverse of a `RepMapIso`. -/
@[expose, simps]
def symm {R₁ R₂ : RepMap C} (φ : RepMapIso R₁ R₂) : RepMapIso R₂ R₁ where
  tyIso := φ.tyIso.symm
  tmIso := φ.tmIso.symm
  p_comm := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, φ.p_comm, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]

/-- Composition of `RepMapIso`s. -/
@[expose, simps]
def trans {R₁ R₂ R₃ : RepMap C} (φ : RepMapIso R₁ R₂) (ψ : RepMapIso R₂ R₃) :
    RepMapIso R₁ R₃ where
  tyIso := φ.tyIso ≪≫ ψ.tyIso
  tmIso := φ.tmIso ≪≫ ψ.tmIso
  p_comm := by
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, ψ.p_comm, ← Category.assoc, φ.p_comm,
      Category.assoc]

/-- Convert a `RepMapIso` to an isomorphism in `Arrow (Cᵒᵖ ⥤ Type v)`. -/
@[expose, simps!]
def toArrowIso {R₁ R₂ : RepMap C} (φ : RepMapIso R₁ R₂) : R₁.toArrow ≅ R₂.toArrow :=
  Arrow.isoMk φ.tmIso φ.tyIso φ.p_comm

/-- Recover a `RepMapIso` from an isomorphism in `Arrow (Cᵒᵖ ⥤ Type v)`. -/
@[expose, simps]
def ofArrowIso {R₁ R₂ : RepMap C} (φ : R₁.toArrow ≅ R₂.toArrow) : RepMapIso R₁ R₂ where
  tyIso := Arrow.rightFunc.mapIso φ
  tmIso := Arrow.leftFunc.mapIso φ
  p_comm := Arrow.w φ.hom

end RepMapIso

/-- Groupoid wrapper around `RepMap C` whose morphisms are `RepMapIso`. -/
@[ext]
structure RepMapObj (C : Type u) [Category.{v} C] : Type (max u (v + 1)) where
  /-- The underlying representable map of presheaves on `C`. -/
  toRepMap : RepMap C

/-- Groupoid structure on `RepMapObj C`. -/
instance instGroupoidRepMapObj : Groupoid.{max u v} (RepMapObj C) where
  Hom R₁ R₂ := RepMapIso R₁.toRepMap R₂.toRepMap
  id R := RepMapIso.refl R.toRepMap
  comp φ ψ := RepMapIso.trans φ ψ
  inv φ := RepMapIso.symm φ
  id_comp φ := by
    ext <;> simp
  comp_id φ := by
    ext <;> simp
  assoc φ ψ χ := by
    ext <;> simp
  inv_comp φ := by
    ext <;> simp
  comp_inv φ := by
    ext <;> simp

@[ext]
lemma RepMapObj.hom_ext {R₁ R₂ : RepMapObj C} {φ ψ : R₁ ⟶ R₂}
    (hty : φ.tyIso = ψ.tyIso) (htm : φ.tmIso = ψ.tmIso) : φ = ψ :=
  RepMapIso.ext hty htm

/-- Componentwise extensionality for morphisms in `RepMapObj C`. -/
lemma repMapIso_eq_of_app {R₁ R₂ : RepMapObj C} {φ ψ : R₁ ⟶ R₂}
    (hty : ∀ X x, φ.tyIso.hom.app X x = ψ.tyIso.hom.app X x)
    (htm : ∀ X x, φ.tmIso.hom.app X x = ψ.tmIso.hom.app X x) : φ = ψ :=
  RepMapObj.hom_ext
    (Iso.ext (NatTrans.ext (funext fun X ↦
      ConcreteCategory.ext (TypeCat.Fun.ext (funext (hty X))))))
    (Iso.ext (NatTrans.ext (funext fun X ↦
      ConcreteCategory.ext (TypeCat.Fun.ext (funext (htm X))))))

/-- Isomorphism equivalence relation on `RepMap C`. -/
@[expose] def repMapSetoid (C : Type u) [Category.{v} C] : Setoid (RepMap C) where
  r R₁ R₂ := Nonempty (RepMapIso R₁ R₂)
  iseqv :=
    { refl := fun R ↦ ⟨RepMapIso.refl R⟩
      symm := fun ⟨φ⟩ ↦ ⟨φ.symm⟩
      trans := fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩ }

@[simp, grind =]
lemma repMapSetoid_iff {R₁ R₂ : RepMap C} :
    (repMapSetoid C).r R₁ R₂ ↔ Nonempty (RepMapIso R₁ R₂) :=
  Iff.rfl

/-- Lemma 5.2 (`lemma:map_cwf_rep_equiv`, `isweq_from_cwf_to_rep`, gaunt specialization):
when `C` is gaunt, `CwFStructure.toRepMap : CwFStructure C → RepMap C` is an equivalence. -/
@[expose] noncomputable def cwfEquivRepMapOfIsGauntCategory (hC : IsGauntCategory C) :
    CwFStructure C ≃ RepMap C where
  toFun := CwFStructure.toRepMap
  invFun := RepMap.toCwF
  left_inv K := by
    let mkFromF (F : ∀ {Γ : C} (A : K.ty.obj (op Γ)), FiberRep (Arrow.mk K.p) A) :
        CwFStructure C :=
      { ty := K.ty
        tm := K.tm
        p := K.p
        ext := fun Γ A ↦ (F A).ext
        π := fun {Γ} A ↦ (F A).π
        te := fun {Γ} A ↦ (F A).te
        p_te := fun {Γ} A ↦ (F A).p_te
        isPullback := fun {Γ} A ↦ (F A).isPullback }
    have hF : (fun {Γ : C} (A : K.ty.obj (op Γ)) ↦ (K.isRepresentable_p A).some) =
        (fun {Γ : C} (A : K.ty.obj (op Γ)) ↦
          ⟨K.ext Γ A, K.π A, K.te A, K.p_te A, K.isPullback A⟩) := by
      funext Γ A
      exact (FiberRep.subsingleton_of_isGauntCategory hC (Arrow.mk K.p) A).allEq _ _
    exact congrArg mkFromF hF
  right_inv R := R.toCwF_toRepMap

@[simp]
lemma cwfEquivRepMapOfIsGauntCategory_apply (hC : IsGauntCategory C) (K : CwFStructure C) :
    cwfEquivRepMapOfIsGauntCategory hC K = K.toRepMap := rfl

/-- A `CwFStructure C` whose underlying arrow `(ty, tm, p)` equals a fixed
`p : Arrow (Cᵒᵖ ⥤ Type v)`, used to state the fiberwise uniqueness of representations over a
fixed map of presheaves. -/
@[ext]
structure CwFFiberObj (p : Arrow (Cᵒᵖ ⥤ Type v)) : Type (max u v) where
  /-- Chosen fiber representation over every `Γ : C` and `A : p.right.obj (op Γ)`. -/
  rep : ∀ {Γ : C} (A : p.right.obj (op Γ)), FiberRep p A

/-- Fiberwise isomorphism between two `CwFFiberObj p` structures fixing `(ty, tm, p)`. -/
@[ext]
structure CwFFiberIso {p : Arrow (Cᵒᵖ ⥤ Type v)} (K₁ K₂ : CwFFiberObj p) : Type (max u v) where
  /-- Pointwise fiber-representation isomorphism over every `Γ` and `A`. -/
  fiberIso : ∀ {Γ : C} (A : p.right.obj (op Γ)), FiberRepIso (K₁.rep A) (K₂.rep A)

/-- Groupoid structure on `CwFFiberObj p`. -/
instance instGroupoidCwFFiberObj (p : Arrow (Cᵒᵖ ⥤ Type v)) :
    Groupoid.{max u v} (CwFFiberObj p) where
  Hom K₁ K₂ := CwFFiberIso K₁ K₂
  id K := ⟨fun A ↦ FiberRepIso.refl (K.rep A)⟩
  comp φ ψ := ⟨fun A ↦ (φ.fiberIso A).trans (ψ.fiberIso A)⟩
  inv φ := ⟨fun A ↦ (φ.fiberIso A).symm⟩
  id_comp _ := CwFFiberIso.ext (funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _)
  comp_id _ := CwFFiberIso.ext (funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _)
  assoc _ _ _ := CwFFiberIso.ext (funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _)
  inv_comp _ := CwFFiberIso.ext (funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _)
  comp_inv _ := CwFFiberIso.ext (funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _)

/-- Every hom-type in `CwFFiberObj p` is a subsingleton. -/
instance instSubsingletonCwFFiberObjHom (p : Arrow (Cᵒᵖ ⥤ Type v)) (K₁ K₂ : CwFFiberObj p) :
    Subsingleton (K₁ ⟶ K₂) :=
  ⟨fun _ _ ↦ CwFFiberIso.ext (funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _)⟩

/-- Lemma 5.2 (`lemma:map_cwf_rep_equiv`, `isweq_from_cwf_to_rep`, fixed-arrow groupoid
equivalence): for a fixed presheaf map `p`, `CwFFiberObj p` is equivalent to the discrete
category `Discrete (PLift (IsRepresentable p))`. -/
@[expose]
noncomputable def cwfFiberGroupoidEquivRepMap (p : Arrow (Cᵒᵖ ⥤ Type v)) :
    CwFFiberObj p ≌ Discrete (PLift (IsRepresentable p)) where
  functor :=
    { obj K := Discrete.mk ⟨fun A ↦ ⟨K.rep A⟩⟩
      map _ := 𝟙 _ }
  inverse :=
    { obj h := ⟨fun A ↦ (h.as.down A).some⟩
      map {x y} f := eqToHom (by
        have hxy : x = y := Discrete.ext (Discrete.eq_of_hom f)
        subst hxy
        rfl) }
  unitIso := NatIso.ofComponents
    (fun K ↦ (Groupoid.isoEquivHom _ _).symm ⟨fun A ↦ FiberRepIso.canonical _ _⟩)
    (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents
    (fun _ ↦ Discrete.eqToIso rfl)
    (fun _ ↦ Discrete.hom_eq)
  functor_unitIso_comp _ := Discrete.hom_eq

/-- Forgetful functor `CwFObj C ⥤ RepMapObj C` forgetting chosen representations while preserving
isomorphisms. -/
@[expose] def cwfForgetFunctor (C : Type u) [Category.{v} C] : CwFObj C ⥤ RepMapObj C where
  obj K := ⟨K.toCwF.toRepMap⟩
  map φ := ⟨φ.tyIso, φ.tmIso, φ.p_comm⟩

@[simp]
lemma cwfForgetFunctor_obj (K : CwFObj C) :
    (cwfForgetFunctor C).obj K = ⟨K.toCwF.toRepMap⟩ := rfl

/-- Given a `RepMapIso` between the underlying representable maps of two CwF structures `K₁, K₂`,
there is a unique lift to a `CwFIso K₁ K₂`. -/
@[expose] noncomputable def cwfIsoOfRepMapIso {K₁ K₂ : CwFStructure C}
    (φ : RepMapIso K₁.toRepMap K₂.toRepMap) : CwFIso K₁ K₂ where
  tyIso := φ.tyIso
  tmIso := φ.tmIso
  p_comm := φ.p_comm
  extIso {Γ} A :=
    let tyIso : K₁.ty ≅ K₂.ty := φ.tyIso
    let tmIso : K₁.tm ≅ K₂.tm := φ.tmIso
    have p_comm : tmIso.hom ≫ K₂.p = K₁.p ≫ tyIso.hom := φ.p_comm
    let A₂ : K₂.ty.obj (op Γ) := tyIso.hom.app (op Γ) A
    have hsq : (yonedaEquiv.symm (K₁.te A) ≫ tmIso.hom) ≫ K₂.p =
        yoneda.map (K₁.π A) ≫ yonedaEquiv.symm A₂ := by
      rw [Category.assoc, p_comm, ← Category.assoc, (K₁.isPullback A).w, Category.assoc,
        yonedaEquiv_symm_naturality_right]
    let l := (K₂.isPullback A₂).lift (yonedaEquiv.symm (K₁.te A) ≫ tmIso.hom)
      (yoneda.map (K₁.π A)) hsq
    have hsqInv : (yonedaEquiv.symm (K₂.te A₂) ≫ tmIso.inv) ≫ K₁.p =
        yoneda.map (K₂.π A₂) ≫ yonedaEquiv.symm A := by
      have hpInv : tmIso.inv ≫ K₁.p = K₂.p ≫ tyIso.inv := (RepMapIso.symm φ).p_comm
      rw [Category.assoc, hpInv, ← Category.assoc, (K₂.isPullback A₂).w, Category.assoc,
        yonedaEquiv_symm_naturality_right]
      have hA : tyIso.inv.app (op Γ) A₂ = A := by
        change (tyIso.hom ≫ tyIso.inv).app (op Γ) A = A
        simp
      rw [hA]
    let lInv := (K₁.isPullback A).lift (yonedaEquiv.symm (K₂.te A₂) ≫ tmIso.inv)
      (yoneda.map (K₂.π A₂)) hsqInv
    have hl_inv : l ≫ lInv = 𝟙 (yoneda.obj (K₁.ext Γ A)) := by
      refine (K₁.isPullback A).hom_ext ?_ ?_
      · rw [Category.assoc, IsPullback.lift_fst, ← Category.assoc, IsPullback.lift_fst,
          Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
      · rw [Category.assoc, IsPullback.lift_snd, IsPullback.lift_snd, Category.id_comp]
    have hinv_l : lInv ≫ l = 𝟙 (yoneda.obj (K₂.ext Γ A₂)) := by
      refine (K₂.isPullback A₂).hom_ext ?_ ?_
      · rw [Category.assoc, IsPullback.lift_fst, ← Category.assoc, IsPullback.lift_fst,
          Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
      · rw [Category.assoc, IsPullback.lift_snd, IsPullback.lift_snd, Category.id_comp]
    Yoneda.fullyFaithful.preimageIso ⟨l, lInv, hl_inv, hinv_l⟩
  π_comm {Γ} A := by
    apply Yoneda.fullyFaithful.map_injective
    dsimp only
    rw [yoneda.map_comp, Functor.FullyFaithful.preimageIso_hom, Yoneda.fullyFaithful.map_preimage,
      IsPullback.lift_snd]
  te_comm {Γ} A := by
    apply yonedaEquiv.symm.injective
    dsimp only
    rw [← yonedaEquiv_symm_naturality_right, ← yonedaEquiv_symm_naturality_left,
      Functor.FullyFaithful.preimageIso_hom, Yoneda.fullyFaithful.map_preimage,
      IsPullback.lift_fst]

/-- The forgetful functor `cwfForgetFunctor C : CwFObj C ⥤ RepMapObj C` is faithful. -/
instance instFaithfulCwfForgetFunctor : (cwfForgetFunctor C).Faithful where
  map_injective {K₁ K₂} φ ψ h := by
    have hty : φ.tyIso = ψ.tyIso := congrArg RepMapIso.tyIso h
    refine CwFIso.ext_ty_ext hty fun {Γ} A ↦ ?_
    apply Yoneda.fullyFaithful.map_injective
    let A₂ : K₂.toCwF.ty.obj (op Γ) := ψ.tyIso.hom.app (op Γ) A
    have htm : φ.tmIso = ψ.tmIso := congrArg RepMapIso.tmIso h
    refine (K₂.toCwF.isPullback A₂).hom_ext ?_ ?_
    · apply yonedaEquiv.injective
      rw [yoneda.map_comp, Category.assoc]
      have hte : K₂.toCwF.tm.map (compextcompare K₂.toCwF.ext
          (congrArg (fun (i : K₁.toCwF.ty ≅ K₂.toCwF.ty) ↦ i.hom.app (op Γ) A) hty)).hom.op
          (K₂.toCwF.te A₂) = K₂.toCwF.te (φ.tyIso.hom.app (op Γ) A) := by
        have aux : ∀ {B₁ B₂ : K₂.toCwF.ty.obj (op Γ)} (hB : B₁ = B₂),
            K₂.toCwF.tm.map (compextcompare K₂.toCwF.ext hB).hom.op (K₂.toCwF.te B₂) =
              K₂.toCwF.te B₁ := by
          rintro _ _ rfl
          simp
        exact aux _
      rw [yonedaEquiv_symm_naturality_left, hte]
      have h1 : yonedaEquiv (yoneda.map (φ.extIso A).hom ≫
          yonedaEquiv.symm (K₂.toCwF.te (φ.tyIso.hom.app (op Γ) A))) =
          φ.tmIso.hom.app (op (K₁.toCwF.ext Γ A)) (K₁.toCwF.te A) := by
        rw [yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply, ← φ.te_comm A]
      have h2 : yonedaEquiv (yoneda.map (ψ.extIso A).hom ≫
          yonedaEquiv.symm (K₂.toCwF.te A₂)) =
          ψ.tmIso.hom.app (op (K₁.toCwF.ext Γ A)) (K₁.toCwF.te A) := by
        rw [yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply, ← ψ.te_comm A]
      rw [h1, h2, htm]
    · rw [yoneda.map_comp, Category.assoc, ← yoneda.map_comp, compextcompare_comp_proj,
        ← yoneda.map_comp, φ.π_comm, ← yoneda.map_comp, ψ.π_comm]

/-- The forgetful functor `cwfForgetFunctor C : CwFObj C ⥤ RepMapObj C` is full. -/
instance instFullCwfForgetFunctor : (cwfForgetFunctor C).Full where
  map_surjective φ := ⟨cwfIsoOfRepMapIso φ, RepMapObj.hom_ext rfl rfl⟩

/-- The forgetful functor `cwfForgetFunctor C : CwFObj C ⥤ RepMapObj C` is essentially
surjective. -/
instance instEssSurjCwfForgetFunctor : (cwfForgetFunctor C).EssSurj where
  mem_essImage R :=
    ⟨⟨R.toRepMap.toCwF⟩, ⟨Groupoid.isoEquivHom _ _ |>.symm (RepMapIso.refl R.toRepMap)⟩⟩

/-- Lemma 5.2 (`lemma:map_cwf_rep_equiv`, `isweq_from_cwf_to_rep`, groupoid equivalence):
for any category `C`, the forgetful functor `cwfForgetFunctor C : CwFObj C ⥤ RepMapObj C` is an
equivalence of groupoids. -/
@[expose] noncomputable def cwfGroupoidEquivRepMapGroupoid (C : Type u) [Category.{v} C] :
    CwFObj C ≌ RepMapObj C where
  functor := cwfForgetFunctor C
  inverse :=
    { obj R := ⟨R.toRepMap.toCwF⟩
      map ψ := cwfIsoOfRepMapIso ψ
      map_id _ := (cwfForgetFunctor C).map_injective (RepMapObj.hom_ext rfl rfl)
      map_comp _ _ := (cwfForgetFunctor C).map_injective (RepMapObj.hom_ext rfl rfl) }
  unitIso := NatIso.ofComponents
    (fun K ↦ (Groupoid.isoEquivHom _ _).symm (cwfIsoOfRepMapIso (RepMapIso.refl K.toCwF.toRepMap)))
    (fun _ ↦ (cwfForgetFunctor C).map_injective
      (repMapIso_eq_of_app (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)))
  counitIso := NatIso.ofComponents
    (fun R ↦ (Groupoid.isoEquivHom _ _).symm (RepMapIso.refl R.toRepMap))
    (fun _ ↦ repMapIso_eq_of_app (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
  functor_unitIso_comp _ := repMapIso_eq_of_app (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp]
lemma cwfGroupoidEquivRepMapGroupoid_functor (C : Type u) [Category.{v} C] :
    (cwfGroupoidEquivRepMapGroupoid C).functor = cwfForgetFunctor C := rfl

/-- Lemma 5.2 (`lemma:map_cwf_rep_equiv`, `isweq_from_cwf_to_rep`, quotient bijection):
bijection between isomorphism classes of CwF structures and isomorphism classes of representable
maps of presheaves on `C`. -/
@[expose] noncomputable def cwfQuotientEquivRepMap (C : Type u) [Category.{v} C] :
    Quotient (cwfSetoid C) ≃ Quotient (repMapSetoid C) where
  toFun := Quotient.lift (fun K ↦ ⟦K.toRepMap⟧) fun _ _ ⟨φ⟩ ↦
    Quotient.sound ⟨⟨φ.tyIso, φ.tmIso, φ.p_comm⟩⟩
  invFun := Quotient.lift (fun R ↦ ⟦R.toCwF⟧) fun _ _ ⟨ψ⟩ ↦
    Quotient.sound ⟨cwfIsoOfRepMapIso ψ⟩
  left_inv := Quotient.ind fun K ↦ Quotient.sound ⟨cwfIsoOfRepMapIso (RepMapIso.refl K.toRepMap)⟩
  right_inv := Quotient.ind fun R ↦ Quotient.sound ⟨RepMapIso.refl R⟩

@[simp, grind =]
lemma cwfQuotientEquivRepMap_mk (K : CwFStructure C) :
    cwfQuotientEquivRepMap C ⟦K⟧ = ⟦K.toRepMap⟧ := rfl

@[simp, grind =]
lemma cwfQuotientEquivRepMap_symm_mk (R : RepMap C) :
    (cwfQuotientEquivRepMap C).symm ⟦R⟧ = ⟦R.toCwF⟧ := rfl

end RepresentableMaps

end Papers.arxiv_1705_04310
