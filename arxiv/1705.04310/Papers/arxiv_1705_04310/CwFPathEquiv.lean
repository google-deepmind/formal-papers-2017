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

public import Papers.arxiv_1705_04310.RepresentableMaps
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Path-Groupoid CwF Equivalence and Non-Univalent Separation Witnesses

Formalization of the path-groupoid refinement of the equivalence between CwF structures and
representable maps of presheaves (Lemma 5.2) from Section 5.1 of Benedikt Ahrens, Peter LeFanu
Lumsdaine, and Vladimir Voevodsky, *Categorical structures for type theory in univalent
foundations* (`arXiv:1705.04310v2`, `ALV1-lmcs.tex`, 2018-09-08), together with separation
witnesses showing why univalence of the underlying `PathGroupoid C` is essential.

For an arbitrary category `C` equipped with a path groupoid `G : PathGroupoid C`, `CwFPathObj G`
uses `G`-paths rather than unconstrained categorical isomorphisms to identify extended contexts.
When `G.IsUnivalent` holds, `CwFPathObj G` is equivalent both to `CwFObj C` and to `RepMapObj C`.
By contrast, for the non-gaunt one-object groupoid `SingleObj (Multiplicative (ZMod 2))` equipped
with `PathGroupoid.discrete`, two CwF structures with the exact same underlying representable map
admit no `CwFPathIso`.

## Main declarations

- **Path-groupoid CwF isomorphisms and groupoid**:
  - `eqToPath`, `pathExtCompare`, `idToIso_pathExtCompare`.
  - `CwFPathObj`, `CwFPathIso`, `CwFPathIso.ext_ty_path`, `CwFPathIso.refl`, `CwFPathIso.symm`,
    `CwFPathIso.trans`, `instGroupoidCwFPathObj`, `CwFPathIso.toCwFIso`.
- **Univalent path-groupoid equivalences**:
  - `cwfPathForgetFunctor`, `cwfPathToCwFFunctor`, `cwfPathIsoOfCwFIso`,
    `cwfPathIsoOfRepMapIso`, `cwfPathGroupoidEquivCwFObj`, `cwfPathGroupoidEquivRepMapGroupoid`,
    `cwfPathSetoid`, `cwfPathSetoid_iff`, `cwfPathQuotientEquivCwFQuotient`,
    `cwfPathQuotientEquivRepMap`.
- **Separation witnesses for `PathGroupoid.discrete`**:
  - `not_isUnivalent_discrete_zmod2`, `not_nonempty_cwfPathIso_discrete_zmod2`.

## Source correspondence

- `ALV1-lmcs.tex` (`arXiv:1705.04310v2`, 2018-09-08), Section 5.1 (*Representable maps of
  presheaves*, lines 1003–1018):
  - Lemma 5.2 (`lemma:map_cwf_rep_equiv`, `isweq_from_cwf_to_rep`):
    `CwFPathObj`, `CwFPathIso`, `cwfPathGroupoidEquivRepMapGroupoid`,
    `cwfPathQuotientEquivRepMap`, `not_isUnivalent_discrete_zmod2`,
    `not_nonempty_cwfPathIso_discrete_zmod2`.
-/

public section

namespace Papers.arxiv_1705_04310

open CategoryTheory Opposite CategoryTheory.Limits

universe w v u

section PathGroupoidCwF

variable {C : Type u} [Category.{v} C]

/-- Path in `G : PathGroupoid C` induced by an equality of objects `a = b`. -/
@[expose]
def eqToPath (G : PathGroupoid.{w} C) {a b : C} (h : a = b) : G.Hom a b := by
  subst h
  exact G.id a

@[simp]
lemma eqToPath_refl (G : PathGroupoid.{w} C) (a : C) :
    eqToPath G (rfl : a = a) = G.id a := rfl

/-- Path in `G : PathGroupoid C` between `ext Γ A` and `ext Γ B` induced by `e : A = B`. -/
@[expose]
def pathExtCompare (G : PathGroupoid.{w} C) {ty : C → Type v}
    (ext : (Γ : C) → ty Γ → C) {Γ : C} {A B : ty Γ} (e : A = B) :
    G.Hom (ext Γ A) (ext Γ B) :=
  eqToPath G (congrArg (ext Γ) e)

@[simp]
lemma pathExtCompare_refl (G : PathGroupoid.{w} C) {ty : C → Type v}
    (ext : (Γ : C) → ty Γ → C) {Γ : C} (A : ty Γ) :
    pathExtCompare G ext (rfl : A = A) = G.id (ext Γ A) := rfl

/-- `G.idToIso` maps `pathExtCompare` to `compextcompare`. -/
lemma idToIso_pathExtCompare (G : PathGroupoid.{w} C) {ty : C → Type v}
    (ext : (Γ : C) → ty Γ → C) {Γ : C} {A B : ty Γ} (e : A = B) :
    G.idToIso (pathExtCompare G ext e) = compextcompare ext e := by
  cases e
  exact G.idToIso_id (ext Γ A)

private lemma cwf_te_compextcompare_path (K : CwFStructure C) {Γ : C} {A B : K.ty.obj (op Γ)}
    (e : A = B) : K.tm.map (compextcompare K.ext e).hom.op (K.te B) = K.te A := by
  cases e
  simp

/-- Groupoid wrapper around `CwFStructure C` whose context-extension identifications are paths in
a `PathGroupoid C`. -/
@[ext]
structure CwFPathObj (G : PathGroupoid.{w} C) : Type (max u (v + 1)) where
  /-- The underlying CwF structure on `C`. -/
  toCwF : CwFStructure C

/-- Path-level isomorphism between two CwF structures `K₁, K₂ : CwFPathObj G` where extended
contexts are identified by genuine `G`-paths rather than unconstrained categorical isomorphisms. -/
structure CwFPathIso {G : PathGroupoid.{w} C} (K₁ K₂ : CwFPathObj G) : Type (max u v w) where
  /-- Natural isomorphism between the type presheaves. -/
  tyIso : K₁.toCwF.ty ≅ K₂.toCwF.ty
  /-- Natural isomorphism between the term presheaves. -/
  tmIso : K₁.toCwF.tm ≅ K₂.toCwF.tm
  /-- Compatibility with the typing projections `p`. -/
  p_comm : tmIso.hom ≫ K₂.toCwF.p = K₁.toCwF.p ≫ tyIso.hom
  /-- Path in `G` identifying extended contexts over corresponding types. -/
  path : ∀ {Γ : C} (A : K₁.toCwF.ty.obj (op Γ)),
    G.Hom (K₁.toCwF.ext Γ A) (K₂.toCwF.ext Γ (tyIso.hom.app (op Γ) A))
  /-- Compatibility of `G.idToIso (path A)` with the display projections `π`. -/
  π_comm : ∀ {Γ : C} (A : K₁.toCwF.ty.obj (op Γ)),
    (G.idToIso (path A)).hom ≫ K₂.toCwF.π (tyIso.hom.app (op Γ) A) = K₁.toCwF.π A
  /-- Compatibility of `G.idToIso (path A)` with the generic variable terms `te`. -/
  te_comm : ∀ {Γ : C} (A : K₁.toCwF.ty.obj (op Γ)),
    tmIso.hom.app (op (K₁.toCwF.ext Γ A)) (K₁.toCwF.te A) =
      K₂.toCwF.tm.map (G.idToIso (path A)).hom.op (K₂.toCwF.te (tyIso.hom.app (op Γ) A))

/-- Extensionality for `CwFPathIso`: equality of `tyIso` and `path` (up to `pathExtCompare`)
determines equality of `CwFPathIso`. -/
lemma CwFPathIso.ext_ty_path {G : PathGroupoid.{w} C} {K₁ K₂ : CwFPathObj G}
    {e₁ e₂ : CwFPathIso K₁ K₂} (hty : e₁.tyIso = e₂.tyIso)
    (hpath : ∀ {Γ : C} (A : K₁.toCwF.ty.obj (op Γ)),
      G.comp (e₁.path A) (pathExtCompare G K₂.toCwF.ext
        (congrArg (fun (i : K₁.toCwF.ty ≅ K₂.toCwF.ty) ↦ i.hom.app (op Γ) A) hty)) =
        e₂.path A) :
    e₁ = e₂ := by
  obtain ⟨ty₁, tm₁, p₁, path₁, π₁, te₁⟩ := e₁
  obtain ⟨ty₂, tm₂, p₂, path₂, π₂, te₂⟩ := e₂
  simp only at hty
  subst hty
  have hpath' : @path₁ = @path₂ := funext fun _ ↦ funext fun A ↦ by
    simpa [pathExtCompare, eqToPath] using hpath A
  subst hpath'
  have htm : tm₁ = tm₂ := Iso.ext (natTrans_from_term_eq_of_app_te (cwfTerm K₁.toCwF)
    fun A ↦ (te₁ A).trans (te₂ A).symm)
  subst htm
  rfl

/-- Heterogeneous variant of `CwFPathIso.ext_ty_path` avoiding explicit `pathExtCompare`. -/
lemma CwFPathIso.ext_ty_path_rfl {G : PathGroupoid.{w} C} {K₁ K₂ : CwFPathObj G}
    {e₁ e₂ : CwFPathIso K₁ K₂} (hty : e₁.tyIso = e₂.tyIso)
    (hpath : ∀ {Γ : C} (A : K₁.toCwF.ty.obj (op Γ)), HEq (e₁.path A) (e₂.path A)) :
    e₁ = e₂ := by
  refine CwFPathIso.ext_ty_path hty fun {Γ} A ↦ ?_
  have hc : ∀ {B₁ B₂ : K₂.toCwF.ty.obj (op Γ)} (e : B₁ = B₂)
      {p : G.Hom (K₁.toCwF.ext Γ A) (K₂.toCwF.ext Γ B₁)}
      {q : G.Hom (K₁.toCwF.ext Γ A) (K₂.toCwF.ext Γ B₂)},
      HEq p q → G.comp p (pathExtCompare G K₂.toCwF.ext e) = q := by
    rintro _ _ rfl p q hpq
    rw [eq_of_heq hpq]
    exact G.comp_id _
  exact hc _ (hpath A)

/-- Variant of `CwFPathIso.ext_ty_path` taking a pointwise type-isomorphism equality `h₁`. -/
lemma CwFPathIso.ext_ty_path_with {G : PathGroupoid.{w} C} {K₁ K₂ : CwFPathObj G}
    {e₁ e₂ : CwFPathIso K₁ K₂} (hty : e₁.tyIso = e₂.tyIso)
    (h₁ : ∀ {Γ : C} (A : K₁.toCwF.ty.obj (op Γ)),
      e₁.tyIso.hom.app (op Γ) A = e₂.tyIso.hom.app (op Γ) A)
    (hpath : ∀ {Γ : C} (A : K₁.toCwF.ty.obj (op Γ)),
      G.comp (e₁.path A) (pathExtCompare G K₂.toCwF.ext (h₁ A)) = e₂.path A) :
    e₁ = e₂ :=
  CwFPathIso.ext_ty_path hty hpath

/-- Identity isomorphism on `CwFPathObj G`. -/
@[expose]
def CwFPathIso.refl {G : PathGroupoid.{w} C} (K : CwFPathObj G) : CwFPathIso K K where
  tyIso := Iso.refl K.toCwF.ty
  tmIso := Iso.refl K.toCwF.tm
  p_comm := by simp
  path {Γ} A := G.id (K.toCwF.ext Γ A)
  π_comm {Γ} A := by simp [G.idToIso_id]
  te_comm {Γ} A := by simp [G.idToIso_id]

@[simp]
lemma CwFPathIso.refl_tyIso {G : PathGroupoid.{w} C} (K : CwFPathObj G) :
    (CwFPathIso.refl K).tyIso = Iso.refl K.toCwF.ty := rfl

@[simp]
lemma CwFPathIso.refl_tmIso {G : PathGroupoid.{w} C} (K : CwFPathObj G) :
    (CwFPathIso.refl K).tmIso = Iso.refl K.toCwF.tm := rfl

@[simp]
lemma CwFPathIso.refl_path {G : PathGroupoid.{w} C} (K : CwFPathObj G)
    {Γ : C} (A : K.toCwF.ty.obj (op Γ)) :
    (CwFPathIso.refl K).path A = G.id (K.toCwF.ext Γ A) := rfl

/-- Inverse of a `CwFPathIso`. -/
@[expose]
def CwFPathIso.symm {G : PathGroupoid.{w} C} {K₁ K₂ : CwFPathObj G}
    (e : CwFPathIso K₁ K₂) : CwFPathIso K₂ K₁ where
  tyIso := e.tyIso.symm
  tmIso := e.tmIso.symm
  p_comm := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, e.p_comm, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  path {Γ} B := G.comp (pathExtCompare G K₂.toCwF.ext (by
    change B = (e.tyIso.inv ≫ e.tyIso.hom).app (op Γ) B; simp))
    (G.inv (e.path (e.tyIso.inv.app (op Γ) B)))
  π_comm {Γ} B := by
    rw [G.idToIso_comp, idToIso_pathExtCompare, Iso.trans_hom, G.idToIso_inv]
    have hπ := congrArg ((G.idToIso (e.path (e.tyIso.inv.app (op Γ) B))).inv ≫ ·)
      (e.π_comm (e.tyIso.inv.app (op Γ) B))
    dsimp only at hπ
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at hπ
    change ((compextcompare K₂.toCwF.ext _).hom ≫
        (G.idToIso (e.path (e.tyIso.inv.app (op Γ) B))).symm.hom) ≫
      K₁.toCwF.π (e.tyIso.inv.app (op Γ) B) = K₂.toCwF.π B
    rw [Iso.symm_hom, Category.assoc]
    erw [← hπ]
    exact compextcompare_comp_proj (ext := K₂.toCwF.ext) (fun {Γ'} A ↦ K₂.toCwF.π A) _
  te_comm {Γ} B := by
    rw [G.idToIso_comp, idToIso_pathExtCompare, Iso.trans_hom, G.idToIso_inv, Iso.symm_hom]
    let A : K₁.toCwF.ty.obj (op Γ) := e.tyIso.inv.app (op Γ) B
    have hB : e.tyIso.hom.app (op Γ) A = B := by
      change (e.tyIso.inv ≫ e.tyIso.hom).app (op Γ) B = B; simp
    have hte := congrArg (K₂.toCwF.tm.map (G.idToIso (e.path A)).inv.op) (e.te_comm A).symm
    change K₂.toCwF.tm.map (G.idToIso (e.path A)).inv.op
        (K₂.toCwF.tm.map (G.idToIso (e.path A)).hom.op (K₂.toCwF.te (e.tyIso.hom.app (op Γ) A))) =
      K₂.toCwF.tm.map (G.idToIso (e.path A)).inv.op
        (e.tmIso.hom.app (op (K₁.toCwF.ext Γ A)) (K₁.toCwF.te A)) at hte
    rw [← Functor.map_comp_apply, ← op_comp, Iso.inv_hom_id, op_id] at hte
    have hte0 : K₂.toCwF.te (e.tyIso.hom.app (op Γ) A) =
        K₂.toCwF.tm.map (G.idToIso (e.path A)).inv.op
          (e.tmIso.hom.app (op (K₁.toCwF.ext Γ A)) (K₁.toCwF.te A)) := by
      simpa using hte
    have hte' := congrArg (K₂.toCwF.tm.map (compextcompare K₂.toCwF.ext hB.symm).hom.op) hte0
    rw [cwf_te_compextcompare_path K₂.toCwF hB.symm, ← Functor.map_comp_apply, ← op_comp,
      ← NatTrans.naturality_apply e.tmIso.hom] at hte'
    simpa [← NatTrans.comp_app] using
      (congrArg (e.tmIso.inv.app (op (K₂.toCwF.ext Γ B))) hte'.symm).symm

@[simp]
lemma CwFPathIso.symm_tyIso {G : PathGroupoid.{w} C} {K₁ K₂ : CwFPathObj G}
    (e : CwFPathIso K₁ K₂) : e.symm.tyIso = e.tyIso.symm := rfl

@[simp]
lemma CwFPathIso.symm_tmIso {G : PathGroupoid.{w} C} {K₁ K₂ : CwFPathObj G}
    (e : CwFPathIso K₁ K₂) : e.symm.tmIso = e.tmIso.symm := rfl

/-- Composition of `CwFPathIso`s. -/
@[expose]
def CwFPathIso.trans {G : PathGroupoid.{w} C} {K₁ K₂ K₃ : CwFPathObj G}
    (e₁ : CwFPathIso K₁ K₂) (e₂ : CwFPathIso K₂ K₃) : CwFPathIso K₁ K₃ where
  tyIso := e₁.tyIso ≪≫ e₂.tyIso
  tmIso := e₁.tmIso ≪≫ e₂.tmIso
  p_comm := by
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, e₂.p_comm, ← Category.assoc, e₁.p_comm,
      Category.assoc]
  path {Γ} A := G.comp (e₁.path A) (e₂.path (e₁.tyIso.hom.app (op Γ) A))
  π_comm {Γ} A := by
    rw [G.idToIso_comp]
    dsimp only [Iso.trans_hom, NatTrans.comp_app, types_comp_apply]
    rw [Category.assoc, e₂.π_comm, e₁.π_comm]
  te_comm {Γ} A := by
    rw [G.idToIso_comp]
    dsimp only [Iso.trans_hom, NatTrans.comp_app, types_comp_apply]
    rw [e₁.te_comm A, NatTrans.naturality_apply, e₂.te_comm, ← Functor.map_comp_apply, ← op_comp]

@[simp]
lemma CwFPathIso.trans_tyIso {G : PathGroupoid.{w} C} {K₁ K₂ K₃ : CwFPathObj G}
    (e₁ : CwFPathIso K₁ K₂) (e₂ : CwFPathIso K₂ K₃) :
    (e₁.trans e₂).tyIso = e₁.tyIso ≪≫ e₂.tyIso := rfl

@[simp]
lemma CwFPathIso.trans_tmIso {G : PathGroupoid.{w} C} {K₁ K₂ K₃ : CwFPathObj G}
    (e₁ : CwFPathIso K₁ K₂) (e₂ : CwFPathIso K₂ K₃) :
    (e₁.trans e₂).tmIso = e₁.tmIso ≪≫ e₂.tmIso := rfl

@[simp]
lemma CwFPathIso.trans_path {G : PathGroupoid.{w} C} {K₁ K₂ K₃ : CwFPathObj G}
    (e₁ : CwFPathIso K₁ K₂) (e₂ : CwFPathIso K₂ K₃)
    {Γ : C} (A : K₁.toCwF.ty.obj (op Γ)) :
    (e₁.trans e₂).path A = G.comp (e₁.path A) (e₂.path (e₁.tyIso.hom.app (op Γ) A)) := rfl

private lemma cwfPathIso_inv_comp_aux {G : PathGroupoid.{w} C} {K₁ K₂ : CwFPathObj G}
    (e : CwFPathIso K₁ K₂) {Γ : C} {B : K₂.toCwF.ty.obj (op Γ)}
    (hB : e.tyIso.hom.app (op Γ) (e.tyIso.inv.app (op Γ) B) = B) :
    G.comp
      (G.comp
        (G.comp (pathExtCompare G K₂.toCwF.ext hB.symm)
          (G.inv (e.path (e.tyIso.inv.app (op Γ) B))))
        (e.path (e.tyIso.inv.app (op Γ) B)))
      (pathExtCompare G K₂.toCwF.ext hB) =
      G.id (K₂.toCwF.ext Γ B) := by
  rw [G.assoc (pathExtCompare G K₂.toCwF.ext hB.symm), G.inv_comp, G.comp_id]
  have h2 : ∀ {B' : K₂.toCwF.ty.obj (op Γ)} (h : B' = B),
      G.comp (pathExtCompare G K₂.toCwF.ext h.symm) (pathExtCompare G K₂.toCwF.ext h) =
        G.id (K₂.toCwF.ext Γ B) := by
    rintro B' rfl
    simp [pathExtCompare, eqToPath]
  exact h2 hB

private lemma cwfPathIso_comp_inv_aux {G : PathGroupoid.{w} C} {K₁ K₂ : CwFPathObj G}
    (e : CwFPathIso K₁ K₂) {Γ : C} {A : K₁.toCwF.ty.obj (op Γ)}
    (hA : e.tyIso.inv.app (op Γ) (e.tyIso.hom.app (op Γ) A) = A) :
    G.comp
      (G.comp (e.path A)
        (G.comp (pathExtCompare G K₂.toCwF.ext (congrArg (e.tyIso.hom.app (op Γ)) hA.symm))
          (G.inv (e.path (e.tyIso.inv.app (op Γ) (e.tyIso.hom.app (op Γ) A))))))
      (pathExtCompare G K₁.toCwF.ext hA) =
      G.id (K₁.toCwF.ext Γ A) := by
  have hsub : ∀ {B : K₁.toCwF.ty.obj (op Γ)} (hB : B = A),
      G.comp
        (G.comp (e.path A)
          (G.comp (pathExtCompare G K₂.toCwF.ext (congrArg (e.tyIso.hom.app (op Γ)) hB.symm))
            (G.inv (e.path B))))
        (pathExtCompare G K₁.toCwF.ext hB) =
        G.id (K₁.toCwF.ext Γ A) := by
    rintro B rfl
    simp [pathExtCompare, eqToPath]
  exact hsub hA

/-- Groupoid structure on `CwFPathObj G` with morphisms given by `CwFPathIso`. -/
instance instGroupoidCwFPathObj (G : PathGroupoid.{w} C) : Groupoid.{max u v w} (CwFPathObj G) where
  Hom K₁ K₂ := CwFPathIso K₁ K₂
  id K := CwFPathIso.refl K
  comp e₁ e₂ := CwFPathIso.trans e₁ e₂
  inv e := CwFPathIso.symm e
  id_comp e := CwFPathIso.ext_ty_path_rfl
    (by dsimp only [CwFPathIso.trans, CwFPathIso.refl]; exact Iso.refl_trans e.tyIso) fun A ↦ by
      dsimp only [CwFPathIso.trans, CwFPathIso.refl, Iso.trans_hom, Iso.refl_hom, NatTrans.id_app,
        types_id_apply]
      exact heq_of_eq (G.id_comp (e.path A))
  comp_id e := CwFPathIso.ext_ty_path_rfl
    (by dsimp only [CwFPathIso.trans, CwFPathIso.refl]; exact Iso.trans_refl e.tyIso) fun A ↦ by
      dsimp only [CwFPathIso.trans, CwFPathIso.refl]
      exact heq_of_eq (G.comp_id (e.path A))
  assoc e₁ e₂ e₃ := CwFPathIso.ext_ty_path_rfl
    (by dsimp only [CwFPathIso.trans]; exact Iso.trans_assoc _ _ _) fun A ↦ by
      dsimp only [CwFPathIso.trans, Iso.trans_hom, NatTrans.comp_app, types_comp_apply]
      exact heq_of_eq (G.assoc _ _ _)
  inv_comp {K₁ K₂} e := CwFPathIso.ext_ty_path_with
    (by
      dsimp only [CwFPathIso.trans, CwFPathIso.symm, CwFPathIso.refl]
      exact Iso.symm_self_id e.tyIso)
    (fun {Γ} B ↦ by
      dsimp only [CwFPathIso.trans, CwFPathIso.symm, CwFPathIso.refl, Iso.trans_hom, Iso.symm_hom,
        Iso.refl_hom, NatTrans.comp_app, NatTrans.id_app, types_comp_apply, types_id_apply]
      exact congrArg (fun α : K₂.toCwF.ty ⟶ K₂.toCwF.ty ↦ α.app (op Γ) B) e.tyIso.inv_hom_id)
    (fun {Γ} B ↦ by
      dsimp only [CwFPathIso.trans, CwFPathIso.symm, CwFPathIso.refl, Iso.trans_hom, Iso.symm_hom,
        Iso.refl_hom, NatTrans.comp_app, NatTrans.id_app, types_comp_apply, types_id_apply]
      have hB : e.tyIso.hom.app (op Γ) (e.tyIso.inv.app (op Γ) B) = B :=
        congrArg (fun α : K₂.toCwF.ty ⟶ K₂.toCwF.ty ↦ α.app (op Γ) B) e.tyIso.inv_hom_id
      exact cwfPathIso_inv_comp_aux e hB)
  comp_inv {K₁ K₂} e := CwFPathIso.ext_ty_path_with
    (by
      dsimp only [CwFPathIso.trans, CwFPathIso.symm, CwFPathIso.refl]
      exact Iso.self_symm_id e.tyIso)
    (fun {Γ} A ↦ by
      dsimp only [CwFPathIso.trans, CwFPathIso.symm, CwFPathIso.refl, Iso.trans_hom, Iso.symm_hom,
        Iso.refl_hom, NatTrans.comp_app, NatTrans.id_app, types_comp_apply, types_id_apply]
      exact congrArg (fun α : K₁.toCwF.ty ⟶ K₁.toCwF.ty ↦ α.app (op Γ) A) e.tyIso.hom_inv_id)
    (fun {Γ} A ↦ by
      dsimp only [CwFPathIso.trans, CwFPathIso.symm, CwFPathIso.refl, Iso.trans_hom, Iso.symm_hom,
        Iso.refl_hom, NatTrans.comp_app, NatTrans.id_app, types_comp_apply, types_id_apply]
      have hA : e.tyIso.inv.app (op Γ) (e.tyIso.hom.app (op Γ) A) = A :=
        congrArg (fun α : K₁.toCwF.ty ⟶ K₁.toCwF.ty ↦ α.app (op Γ) A) e.tyIso.hom_inv_id
      exact cwfPathIso_comp_inv_aux e hA)

/-- Convert a `CwFPathIso` to a categorical `CwFIso` via `G.idToIso`. -/
@[expose]
def CwFPathIso.toCwFIso {G : PathGroupoid.{w} C} {K₁ K₂ : CwFPathObj G}
    (φ : CwFPathIso K₁ K₂) : CwFIso K₁.toCwF K₂.toCwF where
  tyIso := φ.tyIso
  tmIso := φ.tmIso
  p_comm := φ.p_comm
  extIso A := G.idToIso (φ.path A)
  π_comm := φ.π_comm
  te_comm := φ.te_comm

@[simp]
lemma CwFPathIso.toCwFIso_tyIso {G : PathGroupoid.{w} C} {K₁ K₂ : CwFPathObj G}
    (φ : CwFPathIso K₁ K₂) : φ.toCwFIso.tyIso = φ.tyIso := rfl

@[simp]
lemma CwFPathIso.toCwFIso_extIso {G : PathGroupoid.{w} C} {K₁ K₂ : CwFPathObj G}
    (φ : CwFPathIso K₁ K₂) {Γ : C} (A : K₁.toCwF.ty.obj (op Γ)) :
    φ.toCwFIso.extIso A = G.idToIso (φ.path A) := rfl

/-- Forgetful functor `CwFPathObj G ⥤ RepMapObj C`. -/
@[expose]
def cwfPathForgetFunctor (G : PathGroupoid.{w} C) : CwFPathObj G ⥤ RepMapObj C where
  obj K := ⟨K.toCwF.toRepMap⟩
  map φ := ⟨φ.tyIso, φ.tmIso, φ.p_comm⟩

/-- Forgetful functor `CwFPathObj G ⥤ CwFObj C` converting `G`-paths to isomorphisms via
`G.idToIso`. -/
@[expose]
def cwfPathToCwFFunctor (G : PathGroupoid.{w} C) : CwFPathObj G ⥤ CwFObj C where
  obj K := ⟨K.toCwF⟩
  map φ := φ.toCwFIso
  map_id K := by
    change CwFPathIso.toCwFIso (CwFPathIso.refl K) = CwFIso.refl K.toCwF
    refine CwFIso.ext_ty_ext_rfl rfl fun {Γ} A ↦ ?_
    dsimp only [CwFPathIso.toCwFIso]
    simp [G.idToIso_id]
  map_comp φ ψ := by
    change CwFPathIso.toCwFIso (CwFPathIso.trans φ ψ) = CwFIso.trans φ.toCwFIso ψ.toCwFIso
    refine CwFIso.ext_ty_ext_rfl rfl fun {Γ} A ↦ ?_
    dsimp only [CwFPathIso.toCwFIso]
    simp [G.idToIso_comp]

/-- Lift a `CwFIso` to a `CwFPathIso` using univalence of `G : PathGroupoid C`. -/
@[expose] noncomputable def cwfPathIsoOfCwFIso {G : PathGroupoid.{w} C} (hG : G.IsUnivalent)
    {K₁ K₂ : CwFPathObj G} (φ : CwFIso K₁.toCwF K₂.toCwF) : CwFPathIso K₁ K₂ where
  tyIso := φ.tyIso
  tmIso := φ.tmIso
  p_comm := φ.p_comm
  path {Γ} A := (hG.isoToPathEquiv _ _).symm (φ.extIso A)
  π_comm {Γ} A := by
    rw [hG.idToIso_isoToPathEquiv_symm]
    exact φ.π_comm A
  te_comm {Γ} A := by
    rw [hG.idToIso_isoToPathEquiv_symm]
    exact φ.te_comm A

/-- Lift a `RepMapIso` to a `CwFPathIso` using univalence of `G : PathGroupoid C`. -/
@[expose] noncomputable def cwfPathIsoOfRepMapIso {G : PathGroupoid.{w} C} (hG : G.IsUnivalent)
    {K₁ K₂ : CwFPathObj G} (φ : RepMapIso K₁.toCwF.toRepMap K₂.toCwF.toRepMap) :
    CwFPathIso K₁ K₂ :=
  cwfPathIsoOfCwFIso hG (cwfIsoOfRepMapIso φ)

/-- When `G` is univalent, `cwfPathForgetFunctor G` is faithful. -/
lemma cwfPathForgetFunctor_map_injective {G : PathGroupoid.{w} C} (hG : G.IsUnivalent)
    {K₁ K₂ : CwFPathObj G} {φ ψ : K₁ ⟶ K₂}
    (h : (cwfPathForgetFunctor G).map φ = (cwfPathForgetFunctor G).map ψ) : φ = ψ := by
  have hiso : (cwfPathToCwFFunctor G).map φ = (cwfPathToCwFFunctor G).map ψ :=
    (cwfForgetFunctor C).map_injective h
  have hty : φ.tyIso = ψ.tyIso := congrArg RepMapIso.tyIso h
  refine CwFPathIso.ext_ty_path hty fun {Γ} A ↦ ?_
  have hext : (φ.toCwFIso.extIso A).hom ≫
      (compextcompare K₂.toCwF.ext (congrArg (fun (i : K₁.toCwF.ty ≅ K₂.toCwF.ty) ↦
        i.hom.app (op Γ) A) hty)).hom = (ψ.toCwFIso.extIso A).hom := by
    have aux : ∀ {e₁ e₂ : CwFIso K₁.toCwF K₂.toCwF} (he : e₁ = e₂)
        (hty' : e₁.tyIso = e₂.tyIso),
        (e₁.extIso A).hom ≫ (compextcompare K₂.toCwF.ext (congrArg
          (fun (i : K₁.toCwF.ty ≅ K₂.toCwF.ty) ↦ i.hom.app (op Γ) A) hty')).hom =
          (e₂.extIso A).hom := by
      rintro e₁ _ rfl _
      simp
    exact aux hiso hty
  apply (hG (K₁.toCwF.ext Γ A) (K₂.toCwF.ext Γ (ψ.tyIso.hom.app (op Γ) A))).1
  rw [G.idToIso_comp, idToIso_pathExtCompare]
  exact Iso.ext hext

/-- When `G : PathGroupoid C` is univalent, `CwFPathObj G` is equivalent to `CwFObj C`. -/
@[expose]
noncomputable def cwfPathGroupoidEquivCwFObj {G : PathGroupoid.{w} C} (hG : G.IsUnivalent) :
    CwFPathObj G ≌ CwFObj C where
  functor := cwfPathToCwFFunctor G
  inverse :=
    { obj K := ⟨K.toCwF⟩
      map φ := cwfPathIsoOfCwFIso hG φ
      map_id K := by
        apply cwfPathForgetFunctor_map_injective hG
        exact RepMapObj.hom_ext rfl rfl
      map_comp φ ψ := by
        apply cwfPathForgetFunctor_map_injective hG
        exact RepMapObj.hom_ext rfl rfl }
  unitIso := NatIso.ofComponents
    (fun K ↦ (Groupoid.isoEquivHom _ _).symm (CwFPathIso.refl K))
    (fun _ ↦ by
      apply cwfPathForgetFunctor_map_injective hG
      exact repMapIso_eq_of_app (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
  counitIso := NatIso.ofComponents
    (fun K ↦ (Groupoid.isoEquivHom _ _).symm (CwFIso.refl K.toCwF))
    (fun _ ↦ (cwfForgetFunctor C).map_injective
      (repMapIso_eq_of_app (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)))
  functor_unitIso_comp _ := (cwfForgetFunctor C).map_injective
    (repMapIso_eq_of_app (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))

/-- Lemma 5.2 (`lemma:map_cwf_rep_equiv`, univalent path-groupoid refinement,
`isweq_from_cwf_to_rep`): when `G : PathGroupoid C` is univalent,
`cwfPathForgetFunctor G : CwFPathObj G ⥤ RepMapObj C` is an equivalence of groupoids. -/
@[expose] noncomputable def cwfPathGroupoidEquivRepMapGroupoid {G : PathGroupoid.{w} C}
    (hG : G.IsUnivalent) :
    CwFPathObj G ≌ RepMapObj C where
  functor := cwfPathForgetFunctor G
  inverse :=
    { obj R := ⟨R.toRepMap.toCwF⟩
      map ψ := cwfPathIsoOfRepMapIso hG ψ
      map_id _ := cwfPathForgetFunctor_map_injective hG (RepMapObj.hom_ext rfl rfl)
      map_comp _ _ := cwfPathForgetFunctor_map_injective hG (RepMapObj.hom_ext rfl rfl) }
  unitIso := NatIso.ofComponents
    (fun K ↦ (Groupoid.isoEquivHom _ _).symm (cwfPathIsoOfRepMapIso hG
      (RepMapIso.refl K.toCwF.toRepMap)))
    (fun _ ↦ cwfPathForgetFunctor_map_injective hG
      (repMapIso_eq_of_app (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)))
  counitIso := NatIso.ofComponents
    (fun R ↦ (Groupoid.isoEquivHom _ _).symm (RepMapIso.refl R.toRepMap))
    (fun _ ↦ repMapIso_eq_of_app (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
  functor_unitIso_comp _ := repMapIso_eq_of_app (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Path-isomorphism equivalence relation on `CwFStructure C` over `G : PathGroupoid C`. -/
@[expose]
def cwfPathSetoid (G : PathGroupoid.{w} C) : Setoid (CwFStructure C) where
  r K₁ K₂ := Nonempty (CwFPathIso (⟨K₁⟩ : CwFPathObj G) ⟨K₂⟩)
  iseqv :=
    { refl := fun K ↦ ⟨CwFPathIso.refl ⟨K⟩⟩
      symm := fun ⟨φ⟩ ↦ ⟨CwFPathIso.symm φ⟩
      trans := fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨CwFPathIso.trans φ ψ⟩ }

@[simp]
lemma cwfPathSetoid_iff (G : PathGroupoid.{w} C) {K₁ K₂ : CwFStructure C} :
    (cwfPathSetoid G).r K₁ K₂ ↔ Nonempty (CwFPathIso (⟨K₁⟩ : CwFPathObj G) ⟨K₂⟩) := by rfl

/-- Equivalence between `Quotient (cwfPathSetoid G)` and `Quotient (cwfSetoid C)` when `G` is
univalent. -/
@[expose]
noncomputable def cwfPathQuotientEquivCwFQuotient {G : PathGroupoid.{w} C} (hG : G.IsUnivalent) :
    Quotient (cwfPathSetoid G) ≃ Quotient (cwfSetoid C) where
  toFun := Quotient.lift (fun K ↦ ⟦K⟧) fun _ _ ⟨φ⟩ ↦ Quotient.sound ⟨φ.toCwFIso⟩
  invFun := Quotient.lift (fun K ↦ ⟦K⟧) fun _ _ ⟨ψ⟩ ↦ Quotient.sound ⟨cwfPathIsoOfCwFIso hG ψ⟩
  left_inv := Quotient.ind fun K ↦ Quotient.sound ⟨CwFPathIso.refl ⟨K⟩⟩
  right_inv := Quotient.ind fun K ↦ Quotient.sound ⟨CwFIso.refl K⟩

@[simp, grind =]
lemma cwfPathQuotientEquivCwFQuotient_mk {G : PathGroupoid.{w} C} (hG : G.IsUnivalent)
    (K : CwFStructure C) :
    cwfPathQuotientEquivCwFQuotient hG ⟦K⟧ = ⟦K⟧ := rfl

@[simp, grind =]
lemma cwfPathQuotientEquivCwFQuotient_symm_mk {G : PathGroupoid.{w} C} (hG : G.IsUnivalent)
    (K : CwFStructure C) :
    (cwfPathQuotientEquivCwFQuotient hG).symm ⟦K⟧ = ⟦K⟧ := rfl

/-- Lemma 5.2 (`lemma:map_cwf_rep_equiv`, path-groupoid quotient bijection,
`isweq_from_cwf_to_rep`): when `G` is univalent, `G`-path isomorphism classes of CwF structures
correspond bijectively to isomorphism classes of representable maps of presheaves on `C`. -/
@[expose]
noncomputable def cwfPathQuotientEquivRepMap {G : PathGroupoid.{w} C} (hG : G.IsUnivalent) :
    Quotient (cwfPathSetoid G) ≃ Quotient (repMapSetoid C) where
  toFun := Quotient.lift (fun K ↦ ⟦K.toRepMap⟧) fun _ _ ⟨φ⟩ ↦
    Quotient.sound ⟨⟨φ.tyIso, φ.tmIso, φ.p_comm⟩⟩
  invFun := Quotient.lift (fun R ↦ ⟦R.toCwF⟧) fun _ _ ⟨ψ⟩ ↦
    Quotient.sound ⟨cwfPathIsoOfRepMapIso hG ψ⟩
  left_inv := Quotient.ind fun K ↦
    Quotient.sound ⟨cwfPathIsoOfRepMapIso hG (RepMapIso.refl K.toRepMap)⟩
  right_inv := Quotient.ind fun R ↦ Quotient.sound ⟨RepMapIso.refl R⟩

@[simp, grind =]
lemma cwfPathQuotientEquivRepMap_mk {G : PathGroupoid.{w} C} (hG : G.IsUnivalent)
    (K : CwFStructure C) :
    cwfPathQuotientEquivRepMap hG ⟦K⟧ = ⟦K.toRepMap⟧ := rfl

@[simp, grind =]
lemma cwfPathQuotientEquivRepMap_symm_mk {G : PathGroupoid.{w} C} (hG : G.IsUnivalent)
    (R : RepMap C) :
    (cwfPathQuotientEquivRepMap hG).symm ⟦R⟧ = ⟦R.toCwF⟧ := rfl

private lemma zmod2_sq_hom :
    let g : SingleObj.star (Multiplicative (ZMod 2)) ⟶
        SingleObj.star (Multiplicative (ZMod 2)) := Multiplicative.ofAdd (1 : ZMod 2)
    g ≫ g = 𝟙 (SingleObj.star (Multiplicative (ZMod 2))) := by
  intro g
  change Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1
  rw [← ofAdd_add]
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h, ofAdd_zero]

private lemma zmod2_one_ne_id :
    (Multiplicative.ofAdd (1 : ZMod 2) : SingleObj.star (Multiplicative (ZMod 2)) ⟶
      SingleObj.star (Multiplicative (ZMod 2))) ≠
      𝟙 (SingleObj.star (Multiplicative (ZMod 2))) := by
  intro h
  have hz : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h
  exact absurd hz (by decide)

private def zmod2SwapCwF : CwFStructure (SingleObj (Multiplicative (ZMod 2))) where
  ty := yoneda.obj (SingleObj.star (Multiplicative (ZMod 2)))
  tm := yoneda.obj (SingleObj.star (Multiplicative (ZMod 2)))
  p := 𝟙 _
  ext Γ _ := Γ
  π _ := Multiplicative.ofAdd (1 : ZMod 2)
  te A := (Multiplicative.ofAdd (1 : ZMod 2) : SingleObj.star _ ⟶ SingleObj.star _) ≫ A
  p_te _ := rfl
  isPullback {Γ} A := by
    refine IsPullback.of_forall_isPullback_app fun Δ ↦ ?_
    rw [CategoryTheory.Limits.Types.isPullback_iff]
    refine ⟨?_, ?_, ?_⟩
    · refine ConcreteCategory.ext (TypeCat.Fun.ext (funext fun g ↦ ?_))
      dsimp [yonedaEquiv]
      exact (Category.assoc g _ A).symm
    · intro g₁ g₂ ⟨_, hg₂⟩
      dsimp [yoneda] at hg₂
      let g : SingleObj.star (Multiplicative (ZMod 2)) ⟶
          SingleObj.star (Multiplicative (ZMod 2)) := Multiplicative.ofAdd (1 : ZMod 2)
      have h : (g₁ ≫ g) ≫ g = (g₂ ≫ g) ≫ g := congrArg (· ≫ g) hg₂
      rw [Category.assoc, Category.assoc, zmod2_sq_hom] at h
      exact (Category.comp_id g₁).symm.trans (h.trans (Category.comp_id g₂))
    · intro t f h
      let g : SingleObj.star (Multiplicative (ZMod 2)) ⟶
          SingleObj.star (Multiplicative (ZMod 2)) := Multiplicative.ofAdd (1 : ZMod 2)
      refine ⟨f ≫ g, ?_, ?_⟩
      · dsimp [yonedaEquiv, yoneda] at h ⊢
        change (f ≫ g) ≫ (g ≫ A) = t
        rw [Category.assoc, ← Category.assoc g, zmod2_sq_hom, Category.id_comp]
        exact h.symm
      · dsimp [yoneda]
        change (f ≫ g) ≫ g = f
        rw [Category.assoc, zmod2_sq_hom]
        exact Category.comp_id f

/-- Separation witness: the discrete path groupoid on the non-gaunt one-object groupoid
`SingleObj (Multiplicative (ZMod 2))` fails `PathGroupoid.IsUnivalent`. -/
theorem not_isUnivalent_discrete_zmod2 :
    ¬ (PathGroupoid.discrete (SingleObj (Multiplicative (ZMod 2)))).IsUnivalent := by
  intro h
  rw [PathGroupoid.isUnivalent_discrete_iff_isGauntCategory] at h
  exact not_isGauntCategory_of_faithful_zmod2 (𝟭 (SingleObj (Multiplicative (ZMod 2)))) h

/-- Separation witness showing why univalence of `G` is essential for `CwFPathObj G ≌ RepMapObj C`:
on `SingleObj (Multiplicative (ZMod 2))` with `PathGroupoid.discrete`, two CwF structures sharing
the exact same underlying representable map `𝟙 (yoneda.obj star)` admit a `RepMapIso` (even `rfl`)
yet admit no `CwFPathIso`, so `cwfPathForgetFunctor (PathGroupoid.discrete _)` fails to be full
and `CwFPathObj (PathGroupoid.discrete _) ≌ RepMapObj _` cannot commute over
`cwfPathForgetFunctor`. -/
theorem not_nonempty_cwfPathIso_discrete_zmod2 :
    ∃ K₁ K₂ : CwFStructure (SingleObj (Multiplicative (ZMod 2))),
      K₁.toRepMap = K₂.toRepMap ∧
        IsEmpty (CwFPathIso (G := PathGroupoid.discrete (SingleObj (Multiplicative (ZMod 2))))
          ⟨K₁⟩ ⟨K₂⟩) := by
  let K₁ : CwFStructure (SingleObj (Multiplicative (ZMod 2))) :=
    { ty := yoneda.obj (SingleObj.star (Multiplicative (ZMod 2)))
      tm := yoneda.obj (SingleObj.star (Multiplicative (ZMod 2)))
      p := 𝟙 _
      ext := fun Γ _ ↦ Γ
      π := fun _ ↦ 𝟙 _
      te := fun A ↦ A
      p_te := fun _ ↦ by simp
      isPullback := fun {Γ} A ↦ by
        refine IsPullback.of_forall_isPullback_app fun Δ ↦ ?_
        rw [CategoryTheory.Limits.Types.isPullback_iff]
        refine ⟨by simp [yonedaEquiv], ?_, ?_⟩
        · intro g₁ g₂ ⟨_, hg₂⟩
          simpa using hg₂
        · intro t f h
          refine ⟨f, ?_, by simp⟩
          dsimp [yonedaEquiv] at h ⊢
          simpa using h.symm }
  refine ⟨K₁, zmod2SwapCwF, rfl, ⟨fun φ ↦ ?_⟩⟩
  let x : SingleObj (Multiplicative (ZMod 2)) := SingleObj.star (Multiplicative (ZMod 2))
  let A : K₁.ty.obj (op x) := 𝟙 x
  have hπ := φ.π_comm (Γ := x) A
  have hEq : (PathGroupoid.discrete (SingleObj (Multiplicative (ZMod 2)))).idToIso
      (φ.path A) = Iso.refl x := rfl
  rw [hEq, Iso.refl_hom] at hπ
  change 𝟙 x ≫ Multiplicative.ofAdd (1 : ZMod 2) = 𝟙 x at hπ
  rw [Category.id_comp] at hπ
  exact zmod2_one_ne_id hπ

end PathGroupoidCwF

end Papers.arxiv_1705_04310
