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

public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Data.ZMod.Defs

/-!
# Univalent Categories, Path Groupoids, Functor Properties, and the Rezk Completion

Formalization of the foundational categorical setting in Sections 2.4 and 4.2 of Benedikt Ahrens,
Peter LeFanu Lumsdaine, and Vladimir Voevodsky, *Categorical structures for type theory in
univalent foundations* (`arXiv:1705.04310v2`, `ALV1-lmcs.tex`, 2018-09-08).

In Lean 4, propositional equality `Eq` is `Prop`-valued (truncated to truth values with UIP),
so requiring `(a = b) → (a ≅ b)` to be a bijection recovers the strict notion of a *gaunt*
category (skeletal with trivial automorphism groups), rather than univalent categories in
univalent foundations. To capture the exact 1-groupoid semantics of object equality, we pair a
category `C` with a `PathGroupoid C` carrying a groupoid of object paths and a functorial map
`idToIso : Hom a b → (a ≅ b)`.

## Main declarations

- **Canonical `idToIso` and gaunt categories**:
  - `idToIso`, `idToIso_def`, `idToIso_refl`, `idToIso_trans`, `idToIso_hom`, `idToIso_inv`,
    `idToIso_symm`, `idToIso_map`.
  - `IsGauntCategory`, `isGauntCategory_def`, `isGauntCategory_iff`,
    `isGauntCategory_iff_bijective_idToIso`, `isGauntCategory_discrete`,
    `isGauntCategory_functor`.
  - `not_univalence_type`, `not_isGauntCategory_type`, `not_isGauntCategory_of_faithful_zmod2`,
    `not_exists_gaunt_weakEquiv_zmod2`.
- **Path groupoids and univalence**:
  - `PathGroupoid`, `PathGroupoid.idToIso_inv`, `PathGroupoid.inv_id`, `PathGroupoid.inv_inv`,
    `PathGroupoid.discrete`, `PathGroupoid.types`, `PathGroupoid.PreshvPath`,
    `PathGroupoid.preshv`, `PathGroupoid.FunctorPath`, `PathGroupoid.functor`,
    `PathGroupoid.ofFullyFaithful`, `PathGroupoid.fullSubcategory`.
  - `PathGroupoid.IsUnivalent`, `PathGroupoid.isUnivalent_def`, `PathGroupoid.isUnivalent_iff`,
    `PathGroupoid.IsUnivalent.isoToPathEquiv`,
    `PathGroupoid.isUnivalent_discrete_iff_isGauntCategory`, `PathGroupoid.isUnivalent_types`,
    `PathGroupoid.isUnivalent_preshv`, `PathGroupoid.isUnivalent_functor`,
    `PathGroupoid.isUnivalent_ofFullyFaithful`, `PathGroupoid.isUnivalent_fullSubcategory`.
- **Functor properties**:
  - `IsWeakEquivalence`, `isWeakEquivalence_def`, `isWeakEquivalence_iff`,
    `isWeakEquivalence_iff_isEquivalence`, `isEquivalence_of_isWeakEquivalence`,
    `isWeakEquivalence_of_isEquivalence`, `equivalenceOfIsWeakEquivalence`,
    `isWeakEquivalence_id`, `isWeakEquivalence_comp`.
  - `SplitEssSurj`, `SplitEssSurj.essSurj`, `SplitEssSurj.ofEquivalence`,
    `SplitEssSurj.ofEssSurj`, `SplitEssSurj.ofIsEquivalence`, `SplitEssSurj.id`,
    `SplitEssSurj.comp`.
  - `SplitFull`, `SplitFull.full`, `SplitFull.ofFullyFaithful`, `SplitFull.ofEquivalence`,
    `SplitFull.ofFull`, `SplitFull.ofIsEquivalence`, `SplitFull.id`, `SplitFull.comp`,
    `SplitFull.yoneda`, `SplitFull.objectPropertyι`.
- **Rezk completion and universal property**:
  - `RezkCompletion`, `rezkEta`, `rezkInclusion`, `rezkPathGroupoid`, `rezkPathGroupoid_def`,
    `isUnivalent_rezkPathGroupoid`, `isWeakEquivalence_rezkEta`, `SplitEssSurj.rezkEta`,
    `rezkEtaCompInclusionIso`.
  - `rezkUniversalEquiv`, `rezkUniversalEquiv_functor`, `rezkUniversalCoreEquiv`,
    `rezkUniversalCoreEquiv_functor`, `rezkExtend`, `rezkExtend_def`,
    `rezkEtaCompRezkExtendIso`, `rezkUniversal_existsUnique_iso`, `rezkExtend_unique_iso`,
    `rezkUniversal_existsUnique_path`, `rezkUniversal_existsUnique_of_isGauntCategory`.
  - `SplitFull.rezkEta`, `not_isGauntCategory_rezkCompletion_zmod2`,
    `rezkCompletion_zmod2_nongaunt_witness`.

## Source correspondence

- `ALV1-lmcs.tex` (`arXiv:1705.04310v2`, 2018-09-08):
  - Section 2.4 (*Categories in the univalent setting*, lines 334–395): `idToIso`,
    `IsGauntCategory`, `PathGroupoid`, `PathGroupoid.IsUnivalent`, `IsWeakEquivalence`,
    `SplitEssSurj`, `RezkCompletion`, `rezkEta`, `rezkUniversalEquiv`, and the UIP separation
    results.
  - Section 4.2 (*Transfer constructions*, Problem 4.5–Construction 4.12, lines 806–964):
    `SplitEssSurj`, `SplitFull`, `IsWeakEquivalence`.
-/

public section

namespace Papers.arxiv_1705_04310

open CategoryTheory

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

section IdToIsoAndGaunt

/-- Canonical isomorphism induced by an equality between two objects in a category (`\idtoiso`). -/
@[expose] def idToIso {C : Type u} [Category.{v} C] {a b : C} (h : a = b) : a ≅ b :=
  eqToIso h

lemma idToIso_def {C : Type u} [Category.{v} C] {a b : C} (h : a = b) :
    idToIso h = eqToIso h :=
  rfl

@[simp, grind =]
lemma idToIso_refl {C : Type u} [Category.{v} C] (a : C) (h : a = a) :
    idToIso h = Iso.refl a :=
  rfl

@[simp, grind =]
lemma idToIso_trans {C : Type u} [Category.{v} C] {a b c : C} (h₁ : a = b) (h₂ : b = c) :
    idToIso h₁ ≪≫ idToIso h₂ = idToIso (h₁.trans h₂) :=
  eqToIso_trans h₁ h₂

@[simp, grind =]
lemma idToIso_hom {C : Type u} [Category.{v} C] {a b : C} (h : a = b) :
    (idToIso h).hom = eqToHom h :=
  rfl

@[simp, grind =]
lemma idToIso_inv {C : Type u} [Category.{v} C] {a b : C} (h : a = b) :
    (idToIso h).inv = eqToHom h.symm :=
  rfl

@[simp, grind =]
lemma idToIso_symm {C : Type u} [Category.{v} C] {a b : C} (h : a = b) :
    (idToIso h).symm = idToIso h.symm := by
  subst h
  rfl

/-- Functorial action on `idToIso` recovers `idToIso` along `congrArg F.obj`. -/
lemma idToIso_map {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) {a b : C} (h : a = b) :
    F.mapIso (idToIso h) = idToIso (congrArg F.obj h) :=
  eqToIso_map F h

/-- A category is gaunt when the canonical map from `PLift (a = b)` to `a ≅ b` is bijective for
all objects `a` and `b`. Under `Prop`-valued equality, this is the strict univalence condition. -/
@[expose] def IsGauntCategory (C : Type u) [Category.{v} C] : Prop :=
  ∀ a b : C, Function.Bijective (fun h : PLift (a = b) ↦ eqToIso h.down)

lemma isGauntCategory_def (C : Type u) [Category.{v} C] :
    IsGauntCategory C ↔ ∀ a b : C, Function.Bijective (fun h : PLift (a = b) ↦ eqToIso h.down) :=
  Iff.rfl

/-- A category is gaunt if and only if it is skeletal and every object has at most one
automorphism. -/
@[simp, grind =]
theorem isGauntCategory_iff (C : Type u) [Category.{v} C] :
    IsGauntCategory C ↔
      (∀ a b : C, Nonempty (a ≅ b) → a = b) ∧ ∀ a : C, Subsingleton (a ≅ a) := by
  constructor
  · intro h
    refine ⟨fun a b ⟨e⟩ ↦ ?_, fun a ↦ ⟨fun e₁ e₂ ↦ ?_⟩⟩
    · obtain ⟨⟨hab⟩, _⟩ := (h a b).2 e
      exact hab
    · obtain ⟨h₁, he₁⟩ := (h a a).2 e₁
      obtain ⟨h₂, he₂⟩ := (h a a).2 e₂
      rw [← he₁, ← he₂]
  · rintro ⟨hSkel, hRigid⟩ a b
    refine ⟨fun ⟨_⟩ ⟨_⟩ _ ↦ rfl, fun e ↦ ?_⟩
    obtain rfl : a = b := hSkel a b ⟨e⟩
    have : Subsingleton (a ≅ a) := hRigid a
    exact ⟨⟨rfl⟩, Subsingleton.elim _ _⟩

/-- Equivalent characterization of `IsGauntCategory` using `idToIso`. -/
theorem isGauntCategory_iff_bijective_idToIso (C : Type u) [Category.{v} C] :
    IsGauntCategory C ↔
      ∀ a b : C, Function.Bijective (fun h : PLift (a = b) ↦ idToIso h.down) :=
  Iff.rfl

/-- Any discrete category is gaunt. -/
theorem isGauntCategory_discrete (α : Type u) : IsGauntCategory (Discrete α) := by
  rw [isGauntCategory_iff]
  refine ⟨fun a b ⟨e⟩ ↦ Discrete.ext (Discrete.eq_of_hom e.hom), fun a ↦ ⟨fun e₁ e₂ ↦ ?_⟩⟩
  ext
  exact Subsingleton.elim _ _

/-- Any functor category `C ⥤ D` into a gaunt category `D` is gaunt. -/
theorem isGauntCategory_functor (C : Type u₁) [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (hD : IsGauntCategory D) :
    IsGauntCategory (C ⥤ D) := by
  rw [isGauntCategory_iff]
  have hSkelD := ((isGauntCategory_iff D).mp hD).1
  have hRigidD := ((isGauntCategory_iff D).mp hD).2
  refine ⟨fun F G ⟨α⟩ ↦ ?_, fun F ↦ ⟨fun α β ↦ ?_⟩⟩
  · have hobj : ∀ c : C, F.obj c = G.obj c := fun c ↦ hSkelD _ _ ⟨α.app c⟩
    refine CategoryTheory.Functor.ext hobj fun {c₁ c₂} f ↦ ?_
    have aux : ∀ {x y : D} (h : x = y) (e : x ≅ y), e.hom = eqToHom h := by
      rintro x _ rfl e
      exact congrArg Iso.hom ((hRigidD x).allEq e (eqToIso rfl))
    have happ : ∀ c : C, (α.app c).hom = eqToHom (hobj c) := fun c ↦ aux (hobj c) (α.app c)
    have hnat := α.hom.naturality f
    change F.map f ≫ (α.app c₂).hom = (α.app c₁).hom ≫ G.map f at hnat
    rw [happ c₁, happ c₂] at hnat
    have hnat' := congrArg (· ≫ eqToHom (hobj c₂).symm) hnat
    rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hnat'
    exact hnat'.trans (Category.assoc _ _ _)
  · ext c
    exact congrArg Iso.hom ((hRigidD (F.obj c)).allEq (α.app c) (β.app c))

/-- In Lean 4's type theory with `Prop`-valued equality, `Type 0` cannot satisfy universe
univalence because `Bool ≃ Bool` has two distinct equivalences while `Bool = Bool` has at most one
proof. -/
theorem not_univalence_type :
    ¬ (∀ (α β : Type 0), Nonempty ((α ≃ β) ≃ (α = β))) := by
  intro h
  obtain ⟨e⟩ := h Bool Bool
  let swap : Bool ≃ Bool :=
    { toFun := Bool.not
      invFun := Bool.not
      left_inv := Bool.not_not
      right_inv := Bool.not_not }
  have hEq : e (Equiv.refl Bool) = e swap := Subsingleton.elim _ _
  have hSwap : Equiv.refl Bool = swap := e.injective hEq
  have hFun : (Equiv.refl Bool) true = swap true := DFunLike.congr_fun hSwap true
  simp [swap] at hFun

/-- `Type 0` is not a gaunt category because `Bool` has a nontrivial automorphism. -/
theorem not_isGauntCategory_type : ¬ IsGauntCategory (Type 0) := by
  intro h
  have hSub : Subsingleton (Bool ≅ Bool) := (isGauntCategory_iff (Type 0)).mp h |>.2 Bool
  let swapEquiv : Bool ≃ Bool :=
    { toFun := Bool.not
      invFun := Bool.not
      left_inv := Bool.not_not
      right_inv := Bool.not_not }
  let swapIso : Bool ≅ Bool := swapEquiv.toIso
  have hIso : (Iso.refl Bool : Bool ≅ Bool) = swapIso := Subsingleton.elim _ _
  have hApp : (Iso.refl Bool : Bool ≅ Bool).hom true = swapIso.hom true :=
    congrArg (fun e : Bool ≅ Bool ↦ e.hom true) hIso
  simp [swapIso, swapEquiv] at hApp

/-- No category receiving a faithful functor from the one-object groupoid of `ZMod 2` can be
gaunt. -/
theorem not_isGauntCategory_of_faithful_zmod2 {D : Type u} [Category.{v} D]
    (F : SingleObj (Multiplicative (ZMod 2)) ⥤ D) [F.Faithful] :
    ¬ IsGauntCategory D := by
  intro hGaunt
  let x : SingleObj (Multiplicative (ZMod 2)) := SingleObj.star (Multiplicative (ZMod 2))
  let g₀ : x ⟶ x := (1 : Multiplicative (ZMod 2))
  let g₁ : x ⟶ x := Multiplicative.ofAdd (1 : ZMod 2)
  have hSub : Subsingleton (F.obj x ≅ F.obj x) := (isGauntCategory_iff D).mp hGaunt |>.2 (F.obj x)
  have hIso : F.mapIso (asIso g₀) = F.mapIso (asIso g₁) := Subsingleton.elim _ _
  have hHom : F.map g₀ = F.map g₁ := congrArg Iso.hom hIso
  have hEq : g₀ = g₁ := F.map_injective hHom
  have hZ : (0 : ZMod 2) = (1 : ZMod 2) := congrArg Multiplicative.toAdd hEq
  exact absurd hZ (by decide)

/-- There is no gaunt category weakly equivalent to the one-object groupoid of `ZMod 2` in any
universe. -/
theorem not_exists_gaunt_weakEquiv_zmod2 :
    ¬ ∃ (D : Type u) (hCat : Category.{v} D)
      (F : SingleObj (Multiplicative (ZMod 2)) ⥤ D),
      F.Full ∧ F.Faithful ∧ F.EssSurj ∧ @IsGauntCategory D hCat := by
  rintro ⟨D, hCat, F, _, hFaith, _, hGaunt⟩
  exact not_isGauntCategory_of_faithful_zmod2 F hGaunt

end IdToIsoAndGaunt

section PathGroupoidSection

/-- A 1-groupoid of object paths on a category `C` together with a functorial comparison map
`idToIso : Hom a b → (a ≅ b)`, modeling the object-level path groupoid of a category in univalent
foundations. -/
structure PathGroupoid (C : Type u) [Category.{v} C] : Type (max u (w + 1) v) where
  /-- Type of paths between objects `a` and `b`. -/
  Hom : C → C → Type w
  /-- Identity path on an object. -/
  id : ∀ a : C, Hom a a
  /-- Composition of paths. -/
  comp : ∀ {a b c : C}, Hom a b → Hom b c → Hom a c
  /-- Inverse of a path. -/
  inv : ∀ {a b : C}, Hom a b → Hom b a
  /-- Left identity law for path composition. -/
  id_comp : ∀ {a b : C} (p : Hom a b), comp (id a) p = p
  /-- Right identity law for path composition. -/
  comp_id : ∀ {a b : C} (p : Hom a b), comp p (id b) = p
  /-- Associativity of path composition. -/
  assoc : ∀ {a b c d : C} (p : Hom a b) (q : Hom b c) (r : Hom c d),
    comp (comp p q) r = comp p (comp q r)
  /-- Left inverse law for path composition. -/
  inv_comp : ∀ {a b : C} (p : Hom a b), comp (inv p) p = id b
  /-- Right inverse law for path composition. -/
  comp_inv : ∀ {a b : C} (p : Hom a b), comp p (inv p) = id a
  /-- Canonical isomorphism induced by a path between objects. -/
  idToIso : ∀ {a b : C}, Hom a b → (a ≅ b)
  /-- `idToIso` sends the identity path to `Iso.refl`. -/
  idToIso_id : ∀ a : C, idToIso (id a) = Iso.refl a
  /-- `idToIso` sends path composition to isomorphism composition. -/
  idToIso_comp : ∀ {a b c : C} (p : Hom a b) (q : Hom b c),
    idToIso (comp p q) = idToIso p ≪≫ idToIso q

attribute [scoped simp, scoped grind =]
  PathGroupoid.id_comp PathGroupoid.comp_id PathGroupoid.inv_comp PathGroupoid.comp_inv
  PathGroupoid.idToIso_id PathGroupoid.idToIso_comp

namespace PathGroupoid

@[simp, grind =]
theorem idToIso_inv {C : Type u} [Category.{v} C] (G : PathGroupoid.{w} C)
    {a b : C} (p : G.Hom a b) :
    G.idToIso (G.inv p) = (G.idToIso p).symm := by
  have h : G.idToIso (G.inv p) ≪≫ G.idToIso p = Iso.refl b := by
    rw [← G.idToIso_comp, G.inv_comp, G.idToIso_id]
  calc
    G.idToIso (G.inv p) = G.idToIso (G.inv p) ≪≫ Iso.refl a := (Iso.trans_refl _).symm
    _ = G.idToIso (G.inv p) ≪≫ (G.idToIso p ≪≫ (G.idToIso p).symm) := by
      rw [Iso.self_symm_id]
    _ = (G.idToIso (G.inv p) ≪≫ G.idToIso p) ≪≫ (G.idToIso p).symm := (Iso.trans_assoc _ _ _).symm
    _ = Iso.refl b ≪≫ (G.idToIso p).symm := by rw [h]
    _ = (G.idToIso p).symm := Iso.refl_trans _

@[simp, grind =]
theorem inv_id {C : Type u} [Category.{v} C] (G : PathGroupoid.{w} C) (a : C) :
    G.inv (G.id a) = G.id a := by
  calc
    G.inv (G.id a) = G.comp (G.inv (G.id a)) (G.id a) := (G.comp_id _).symm
    _ = G.id a := G.inv_comp _

@[simp, grind =]
theorem inv_inv {C : Type u} [Category.{v} C] (G : PathGroupoid.{w} C) {a b : C}
    (p : G.Hom a b) :
    G.inv (G.inv p) = p := by
  calc
    G.inv (G.inv p) = G.comp (G.inv (G.inv p)) (G.id b) := (G.comp_id _).symm
    _ = G.comp (G.inv (G.inv p)) (G.comp (G.inv p) p) := by rw [G.inv_comp]
    _ = G.comp (G.comp (G.inv (G.inv p)) (G.inv p)) p := (G.assoc _ _ _).symm
    _ = G.comp (G.id a) p := by rw [G.inv_comp]
    _ = p := G.id_comp p

/-- The discrete path groupoid on `C`, taking `PLift (a = b)` as paths and `eqToIso` as
`idToIso`. -/
@[expose, simps]
def discrete (C : Type u) [Category.{v} C] : PathGroupoid.{0} C where
  Hom a b := PLift (a = b)
  id _ := ⟨rfl⟩
  comp p q := ⟨p.down.trans q.down⟩
  inv p := ⟨p.down.symm⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl
  idToIso p := eqToIso p.down
  idToIso_id _ := rfl
  idToIso_comp p q := (eqToIso_trans p.down q.down).symm

/-- The path groupoid on `Type u` whose paths are equivalences `α ≃ β`, corresponding to
univalence for the universe of sets. -/
@[expose, simps]
def types : PathGroupoid.{u} (Type u) where
  Hom α β := α ≃ β
  id := Equiv.refl
  comp := Equiv.trans
  inv := Equiv.symm
  id_comp := Equiv.refl_trans
  comp_id := Equiv.trans_refl
  assoc := Equiv.trans_assoc
  inv_comp := Equiv.symm_trans_self
  comp_inv := Equiv.self_trans_symm
  idToIso := Equiv.toIso
  idToIso_id _ := rfl
  idToIso_comp _ _ := rfl

/-- Path between two presheaves `F, G : Cᵒᵖ ⥤ Type v`: a natural family of type-level
equivalences `F.obj X ≃ G.obj X` (`PathGroupoid.types.Hom`). -/
@[ext]
structure PreshvPath {C : Type u} [Category.{v} C] (F G : Cᵒᵖ ⥤ Type v) : Type (max u v) where
  /-- Componentwise equivalence `F.obj X ≃ G.obj X`. -/
  equiv : ∀ X : Cᵒᵖ, F.obj X ≃ G.obj X
  /-- Naturality with respect to morphisms in `Cᵒᵖ`. -/
  naturality : ∀ {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : F.obj X),
    equiv Y (F.map f x) = G.map f (equiv X x)

/-- The canonical path groupoid on `Cᵒᵖ ⥤ Type v`, whose paths are `PreshvPath` families of
type-level equivalences, built directly over `PathGroupoid.types`. -/
@[expose]
def preshv (C : Type u) [Category.{v} C] : PathGroupoid.{max u v} (Cᵒᵖ ⥤ Type v) where
  Hom := PreshvPath
  id F := ⟨fun X ↦ PathGroupoid.types.id (F.obj X), fun _ _ ↦ rfl⟩
  comp p q := ⟨fun X ↦ PathGroupoid.types.comp (p.equiv X) (q.equiv X), fun f x ↦ by
    dsimp [types, Equiv.trans]
    rw [p.naturality f x, q.naturality f]⟩
  inv := fun {F G} p ↦ ⟨fun X ↦ (p.equiv X).symm, fun {X Y} f y ↦ by
    apply (p.equiv Y).injective
    have hy : (p.equiv Y) ((p.equiv Y).symm (G.map f y)) = G.map f y :=
      (p.equiv Y).apply_symm_apply (G.map f y)
    have hx : (p.equiv Y) (F.map f ((p.equiv X).symm y)) = G.map f y := by
      rw [p.naturality f ((p.equiv X).symm y), (p.equiv X).apply_symm_apply y]
    exact hy.trans hx.symm⟩
  id_comp p := PreshvPath.ext (funext fun X ↦ PathGroupoid.types.id_comp (p.equiv X))
  comp_id p := PreshvPath.ext (funext fun X ↦ PathGroupoid.types.comp_id (p.equiv X))
  assoc p q r := PreshvPath.ext (funext fun X ↦ PathGroupoid.types.assoc (p.equiv X) (q.equiv X)
    (r.equiv X))
  inv_comp p := PreshvPath.ext (funext fun X ↦ PathGroupoid.types.inv_comp (p.equiv X))
  comp_inv p := PreshvPath.ext (funext fun X ↦ PathGroupoid.types.comp_inv (p.equiv X))
  idToIso := fun {F G} p ↦
    NatIso.ofComponents (fun X ↦ PathGroupoid.types.idToIso (p.equiv X)) fun {X Y} f ↦ by
      ext1
      apply TypeCat.Fun.ext
      funext x
      change (p.equiv Y) (F.map f x) = G.map f ((p.equiv X) x)
      exact p.naturality f x
  idToIso_id F := by
    ext X
    rfl
  idToIso_comp p q := by
    ext X
    rfl

/-- Path between two functors `F, G : C ⥤ D` relative to a path groupoid `GD` on `D`: a
natural family of object paths `GD.Hom (F.obj c) (G.obj c)`. -/
@[ext]
structure FunctorPath {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (GD : PathGroupoid.{w} D) (F G : C ⥤ D) : Type (max u₁ w) where
  /-- Componentwise object path in `GD` from `F.obj c` to `G.obj c`. -/
  objPath : ∀ c : C, GD.Hom (F.obj c) (G.obj c)
  /-- Naturality of the induced isomorphisms `GD.idToIso (objPath c)`. -/
  naturality : ∀ {c₁ c₂ : C} (f : c₁ ⟶ c₂),
    F.map f ≫ (GD.idToIso (objPath c₂)).hom = (GD.idToIso (objPath c₁)).hom ≫ G.map f

/-- The canonical path groupoid on a functor category `C ⥤ D` induced by a path groupoid
`GD` on the target category `D`. -/
@[expose]
def functor (C : Type u₁) [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (GD : PathGroupoid.{w} D) : PathGroupoid.{max u₁ w} (C ⥤ D) where
  Hom := FunctorPath GD
  id F :=
    { objPath := fun c ↦ GD.id (F.obj c)
      naturality := fun f ↦ by simp [GD.idToIso_id] }
  comp p q :=
    { objPath := fun c ↦ GD.comp (p.objPath c) (q.objPath c)
      naturality := fun {c₁ c₂} f ↦ by
        simp only [GD.idToIso_comp, Iso.trans_hom, ← Category.assoc, p.naturality f]
        rw [Category.assoc, q.naturality f, Category.assoc] }
  inv p :=
    { objPath := fun c ↦ GD.inv (p.objPath c)
      naturality := fun {c₁ c₂} f ↦ by
        simp only [GD.idToIso_inv, Iso.symm_hom]
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, p.naturality f] }
  id_comp p := FunctorPath.ext (funext fun c ↦ GD.id_comp (p.objPath c))
  comp_id p := FunctorPath.ext (funext fun c ↦ GD.comp_id (p.objPath c))
  assoc p q r := FunctorPath.ext (funext fun c ↦ GD.assoc (p.objPath c) (q.objPath c) (r.objPath c))
  inv_comp p := FunctorPath.ext (funext fun c ↦ GD.inv_comp (p.objPath c))
  comp_inv p := FunctorPath.ext (funext fun c ↦ GD.comp_inv (p.objPath c))
  idToIso {F G} p :=
    NatIso.ofComponents (fun c ↦ GD.idToIso (p.objPath c)) (fun f ↦ p.naturality f)
  idToIso_id F := by
    ext c
    simp [GD.idToIso_id]
  idToIso_comp p q := by
    ext c
    simp [GD.idToIso_comp]

/-- Transport a path groupoid along a fully faithful functor `F : D ⥤ C`. -/
@[expose]
def ofFullyFaithful {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C]
    (G : PathGroupoid.{w} C) (F : D ⥤ C) (hF : F.FullyFaithful) : PathGroupoid.{w} D where
  Hom a b := G.Hom (F.obj a) (F.obj b)
  id a := G.id (F.obj a)
  comp p q := G.comp p q
  inv p := G.inv p
  id_comp := G.id_comp
  comp_id := G.comp_id
  assoc := G.assoc
  inv_comp := G.inv_comp
  comp_inv := G.comp_inv
  idToIso p := hF.preimageIso (G.idToIso p)
  idToIso_id a := by
    ext
    simp [G.idToIso_id]
  idToIso_comp p q := by
    ext
    simp [G.idToIso_comp]

/-- Path groupoid induced on a full subcategory `P.FullSubcategory` from an ambient path groupoid
on `C`. -/
@[expose, simps]
def fullSubcategory {C : Type u} [Category.{v} C] (G : PathGroupoid.{w} C)
    (P : ObjectProperty C) : PathGroupoid.{w} P.FullSubcategory where
  Hom a b := G.Hom a.obj b.obj
  id a := G.id a.obj
  comp p q := G.comp p q
  inv p := G.inv p
  id_comp := G.id_comp
  comp_id := G.comp_id
  assoc := G.assoc
  inv_comp := G.inv_comp
  comp_inv := G.comp_inv
  idToIso p := P.isoMk (G.idToIso p)
  idToIso_id a := by
    ext
    simp [G.idToIso_id]
  idToIso_comp p q := by
    ext
    simp [G.idToIso_comp]

/-- A path groupoid `G` on `C` is univalent when `G.idToIso : G.Hom a b → (a ≅ b)` is bijective
for all objects `a` and `b`. -/
@[expose] def IsUnivalent {C : Type u} [Category.{v} C] (G : PathGroupoid.{w} C) : Prop :=
  ∀ a b : C, Function.Bijective (G.idToIso (a := a) (b := b))

lemma isUnivalent_def {C : Type u} [Category.{v} C] (G : PathGroupoid.{w} C) :
    G.IsUnivalent ↔ ∀ a b : C, Function.Bijective (G.idToIso (a := a) (b := b)) := by
  let _ := @PathGroupoid.idToIso _ _ G
  exact Iff.rfl

@[simp, grind =]
theorem isUnivalent_iff {C : Type u} [Category.{v} C] (G : PathGroupoid.{w} C) :
    G.IsUnivalent ↔
      (∀ {a b : C} (p q : G.Hom a b), G.idToIso p = G.idToIso q → p = q) ∧
        (∀ {a b : C} (e : a ≅ b), ∃ p : G.Hom a b, G.idToIso p = e) := by
  constructor
  · intro h
    exact ⟨fun {_ _} _ _ hpq ↦ (h _ _).1 hpq, fun {_ _} e ↦ (h _ _).2 e⟩
  · intro h a b
    exact ⟨fun _ _ hpq ↦ h.1 _ _ hpq, fun e ↦ h.2 e⟩

/-- A univalent path groupoid identifies paths between objects with categorical isomorphisms. -/
@[expose] noncomputable def IsUnivalent.isoToPathEquiv {C : Type u} [Category.{v} C]
    {G : PathGroupoid.{w} C} (hG : G.IsUnivalent) (a b : C) :
    G.Hom a b ≃ (a ≅ b) :=
  Equiv.ofBijective (G.idToIso (a := a) (b := b)) (hG a b)

@[simp]
theorem IsUnivalent.isoToPathEquiv_apply {C : Type u} [Category.{v} C]
    {G : PathGroupoid.{w} C} (hG : G.IsUnivalent) {a b : C} (p : G.Hom a b) :
    hG.isoToPathEquiv a b p = G.idToIso p :=
  rfl

@[simp]
theorem IsUnivalent.idToIso_isoToPathEquiv_symm {C : Type u} [Category.{v} C]
    {G : PathGroupoid.{w} C} (hG : G.IsUnivalent) {a b : C} (e : a ≅ b) :
    G.idToIso ((hG.isoToPathEquiv a b).symm e) = e :=
  (hG.isoToPathEquiv a b).apply_symm_apply e

@[simp]
theorem IsUnivalent.isoToPathEquiv_symm_idToIso {C : Type u} [Category.{v} C]
    {G : PathGroupoid.{w} C} (hG : G.IsUnivalent) {a b : C} (p : G.Hom a b) :
    (hG.isoToPathEquiv a b).symm (G.idToIso p) = p :=
  (hG.isoToPathEquiv a b).symm_apply_apply p

/-- Univalence of the discrete path groupoid is equivalent to gauntness. -/
theorem isUnivalent_discrete_iff_isGauntCategory (C : Type u) [Category.{v} C] :
    (PathGroupoid.discrete C).IsUnivalent ↔ IsGauntCategory C :=
  Iff.rfl

/-- The equivalence path groupoid on `Type u` is univalent (`Equiv.toIso` is bijective). -/
theorem isUnivalent_types :
    (PathGroupoid.types.{u}).IsUnivalent :=
  fun _ _ ↦ equivEquivIso.bijective

/-- The presheaf path groupoid `PathGroupoid.preshv C` on `Cᵒᵖ ⥤ Type v` is univalent, proved
from pointwise type univalence `isUnivalent_types`. -/
theorem isUnivalent_preshv (C : Type u) [Category.{v} C] :
    (PathGroupoid.preshv C).IsUnivalent := by
  intro F G
  refine ⟨fun p q h ↦ ?_, fun φ ↦ ?_⟩
  · change (p : PreshvPath F G) = q
    refine PreshvPath.ext (funext fun X ↦ ?_)
    apply (isUnivalent_types (F.obj X) (G.obj X)).1
    exact congrArg (fun (i : F ≅ G) ↦ i.app X) h
  · have hx : ∀ X : Cᵒᵖ, ∃ e : F.obj X ≃ G.obj X,
        PathGroupoid.types.idToIso e = φ.app X :=
      fun X ↦ (isUnivalent_types (F.obj X) (G.obj X)).2 (φ.app X)
    choose e he using hx
    refine ⟨⟨e, fun {X Y} f x ↦ ?_⟩, ?_⟩
    · have happ : ∀ Z (z : F.obj Z), (e Z) z = ConcreteCategory.hom (φ.hom.app Z) z := fun Z z ↦
        congrArg (fun (i : F.obj Z ≅ G.obj Z) ↦ ConcreteCategory.hom i.hom z) (he Z)
      rw [happ, happ]
      simp
    · refine Iso.ext (NatTrans.ext (funext fun X ↦ ?_))
      exact congrArg Iso.hom (he X)

/-- If `GD : PathGroupoid D` is univalent, then `PathGroupoid.functor C GD` on `C ⥤ D` is also
univalent. -/
theorem isUnivalent_functor (C : Type u₁) [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {GD : PathGroupoid.{w} D} (hGD : GD.IsUnivalent) :
    (PathGroupoid.functor C GD).IsUnivalent := by
  intro F G
  refine ⟨fun p q h ↦ ?_, fun α ↦ ?_⟩
  · change (p : FunctorPath GD F G) = q
    refine FunctorPath.ext (funext fun c ↦ ?_)
    apply (hGD (F.obj c) (G.obj c)).1
    exact congrArg (fun (i : F ≅ G) ↦ i.app c) h
  · have hx : ∀ c : C, ∃ p : GD.Hom (F.obj c) (G.obj c), GD.idToIso p = α.app c :=
      fun c ↦ (hGD (F.obj c) (G.obj c)).2 (α.app c)
    choose p hp using hx
    refine ⟨(⟨p, fun {c₁ c₂} f ↦ ?_⟩ : FunctorPath GD F G), ?_⟩
    · rw [hp c₁, hp c₂]
      exact α.hom.naturality f
    · refine Iso.ext (NatTrans.ext (funext fun c ↦ ?_))
      exact congrArg Iso.hom (hp c)

/-- Any category inherits univalence along a fully faithful functor into a category equipped with
a univalent path groupoid. -/
theorem isUnivalent_ofFullyFaithful {D : Type u₁} [Category.{v₁} D] {C : Type u₂}
    [Category.{v₂} C] {G : PathGroupoid.{w} C} (hG : G.IsUnivalent) (F : D ⥤ C)
    (hF : F.FullyFaithful) :
    (G.ofFullyFaithful F hF).IsUnivalent := by
  intro a b
  refine ⟨fun p q h ↦ ?_, fun e ↦ ?_⟩
  · have hHom : (G.idToIso p).hom = (G.idToIso q).hom := by
      have h' := congrArg (fun (i : a ≅ b) ↦ F.map i.hom) h
      change F.map (hF.preimageIso (G.idToIso p)).hom =
        F.map (hF.preimageIso (G.idToIso q)).hom at h'
      rwa [Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.preimageIso_hom,
        hF.map_preimage, hF.map_preimage] at h'
    exact (hG (F.obj a) (F.obj b)).1 (Iso.ext hHom)
  · obtain ⟨p, hp⟩ := (hG (F.obj a) (F.obj b)).2 (F.mapIso e)
    refine ⟨p, ?_⟩
    ext1
    apply hF.map_injective
    change F.map (hF.preimageIso (G.idToIso p)).hom = F.map e.hom
    rw [Functor.FullyFaithful.preimageIso_hom, hF.map_preimage, hp]
    rfl

/-- Any full subcategory inherits univalence from a univalent ambient path groupoid. -/
theorem isUnivalent_fullSubcategory {C : Type u} [Category.{v} C]
    {G : PathGroupoid.{w} C} (hG : G.IsUnivalent) (P : ObjectProperty C) :
    (G.fullSubcategory P).IsUnivalent := by
  intro a b
  refine ⟨fun p q h ↦ ?_, fun e ↦ ?_⟩
  · have hIso : G.idToIso p = G.idToIso q := Iso.ext (congrArg (fun f : a ≅ b ↦ f.hom.hom) h)
    exact (hG a.obj b.obj).1 hIso
  · obtain ⟨p, hp⟩ := (hG a.obj b.obj).2 (P.ι.mapIso e)
    refine ⟨p, ?_⟩
    ext
    exact congrArg Iso.hom hp

end PathGroupoid

end PathGroupoidSection

section FunctorProperties

/-- A functor is a weak equivalence if it is full, faithful, and essentially surjective. -/
@[expose] def IsWeakEquivalence {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) : Prop :=
  F.Full ∧ F.Faithful ∧ F.EssSurj

lemma isWeakEquivalence_def {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) :
    IsWeakEquivalence F ↔ F.Full ∧ F.Faithful ∧ F.EssSurj :=
  Iff.rfl

@[simp, grind =]
theorem isWeakEquivalence_iff {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) :
    IsWeakEquivalence F ↔ F.Full ∧ F.Faithful ∧ F.EssSurj :=
  Iff.rfl

/-- Promote a weak equivalence to `Functor.IsEquivalence` using choice. -/
theorem isEquivalence_of_isWeakEquivalence {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) (hF : IsWeakEquivalence F) :
    F.IsEquivalence :=
  ⟨hF.2.1, hF.1, hF.2.2⟩

/-- Every equivalence functor is a weak equivalence. -/
theorem isWeakEquivalence_of_isEquivalence {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) [F.IsEquivalence] :
    IsWeakEquivalence F :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- A functor is a weak equivalence if and only if it is a `Functor.IsEquivalence`. -/
theorem isWeakEquivalence_iff_isEquivalence {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    IsWeakEquivalence F ↔ F.IsEquivalence :=
  ⟨fun hF ↦ isEquivalence_of_isWeakEquivalence F hF,
    fun _ ↦ isWeakEquivalence_of_isEquivalence F⟩

/-- Promote a weak equivalence to a bundled equivalence of categories `C ≌ D`. -/
@[expose]
noncomputable def equivalenceOfIsWeakEquivalence {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) (hF : IsWeakEquivalence F) :
    C ≌ D :=
  have : F.IsEquivalence := isEquivalence_of_isWeakEquivalence F hF
  F.asEquivalence

/-- The identity functor is a weak equivalence. -/
theorem isWeakEquivalence_id (C : Type u₁) [Category.{v₁} C] :
    IsWeakEquivalence (𝟭 C) :=
  isWeakEquivalence_of_isEquivalence (𝟭 C)

/-- The composition of two weak equivalences is a weak equivalence. -/
theorem isWeakEquivalence_comp {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {E : Type u₃} [Category.{v₃} E]
    {F : C ⥤ D} {G : D ⥤ E} (hF : IsWeakEquivalence F) (hG : IsWeakEquivalence G) :
    IsWeakEquivalence (F ⋙ G) := by
  have : F.IsEquivalence := isEquivalence_of_isWeakEquivalence F hF
  have : G.IsEquivalence := isEquivalence_of_isWeakEquivalence G hG
  exact isWeakEquivalence_of_isEquivalence (F ⋙ G)

/-- Data witnessing that a functor `F : C ⥤ D` is split essentially surjective: an explicit map
choosing a preimage object and an isomorphism `F.obj (objPreimage d) ≅ d` for each `d : D`. -/
structure SplitEssSurj {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) : Type (max u₁ u₂ v₂) where
  /-- Explicit object preimage in `C` for each object of `D`. -/
  objPreimage : D → C
  /-- Explicit isomorphism between `F.obj (objPreimage d)` and `d`. -/
  iso : ∀ d : D, F.obj (objPreimage d) ≅ d

namespace SplitEssSurj

/-- Forget the chosen preimage data to obtain `Functor.EssSurj`. -/
theorem essSurj {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F : C ⥤ D} (S : SplitEssSurj F) :
    F.EssSurj :=
  ⟨fun d ↦ ⟨S.objPreimage d, ⟨S.iso d⟩⟩⟩

/-- Construct `SplitEssSurj` computably from an equivalence of categories. -/
@[expose, simps]
def ofEquivalence {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (e : C ≌ D) : SplitEssSurj e.functor where
  objPreimage := e.inverse.obj
  iso := e.counitIso.app

/-- Construct `SplitEssSurj` noncomputably from `Functor.EssSurj`. -/
@[expose, simps]
noncomputable def ofEssSurj {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) [F.EssSurj] : SplitEssSurj F where
  objPreimage := F.objPreimage
  iso := F.objObjPreimageIso

/-- Construct `SplitEssSurj` noncomputably from `Functor.IsEquivalence`. -/
@[expose, simps!]
noncomputable def ofIsEquivalence {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) [F.IsEquivalence] : SplitEssSurj F :=
  ofEssSurj F

/-- The identity functor is split essentially surjective. -/
@[expose, simps]
def id (C : Type u₁) [Category.{v₁} C] : SplitEssSurj (𝟭 C) where
  objPreimage d := d
  iso := Iso.refl

/-- Composition of split essentially surjective functors is split essentially surjective. -/
@[expose, simps]
def comp {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] {F : C ⥤ D} {G : D ⥤ E}
    (hF : SplitEssSurj F) (hG : SplitEssSurj G) : SplitEssSurj (F ⋙ G) where
  objPreimage e := hF.objPreimage (hG.objPreimage e)
  iso e := G.mapIso (hF.iso (hG.objPreimage e)) ≪≫ hG.iso e

end SplitEssSurj

/-- Data witnessing that a functor `F : C ⥤ D` is split full: an explicit lifting function
sending each `f : F.obj a ⟶ F.obj b` to a preimage `a ⟶ b` whose image under `F` is `f`. -/
@[ext]
structure SplitFull {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) : Type (max u₁ v₁ v₂) where
  /-- Explicit morphism preimage in `C` for each morphism between image objects. -/
  preimage : ∀ {a b : C}, (F.obj a ⟶ F.obj b) → (a ⟶ b)
  /-- Applying `F.map` to `preimage f` recovers `f`. -/
  map_preimage : ∀ {a b : C} (f : F.obj a ⟶ F.obj b), F.map (preimage f) = f

attribute [scoped simp, scoped grind =] SplitFull.map_preimage

namespace SplitFull

/-- Forget the chosen lifting function to obtain `Functor.Full`. -/
theorem full {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F : C ⥤ D} (S : SplitFull F) :
    F.Full :=
  ⟨fun f ↦ ⟨S.preimage f, S.map_preimage f⟩⟩

/-- Construct `SplitFull` from `Functor.FullyFaithful`. -/
@[expose, simps]
def ofFullyFaithful {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F : C ⥤ D} (hF : F.FullyFaithful) : SplitFull F where
  preimage := hF.preimage
  map_preimage := hF.map_preimage

/-- Construct `SplitFull` computably from an equivalence of categories. -/
@[expose, simps!]
def ofEquivalence {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (e : C ≌ D) : SplitFull e.functor :=
  ofFullyFaithful e.fullyFaithfulFunctor

/-- Construct `SplitFull` noncomputably from `Functor.Full`. -/
@[expose, simps]
noncomputable def ofFull {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) [F.Full] : SplitFull F where
  preimage := F.preimage
  map_preimage := F.map_preimage

/-- Construct `SplitFull` noncomputably from `Functor.IsEquivalence`. -/
@[expose, simps!]
noncomputable def ofIsEquivalence {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) [F.IsEquivalence] : SplitFull F :=
  ofFull F

/-- The identity functor is split full. -/
@[expose, simps]
def id (C : Type u₁) [Category.{v₁} C] : SplitFull (𝟭 C) where
  preimage f := f
  map_preimage _ := rfl

/-- Composition of split full functors is split full. -/
@[expose, simps]
def comp {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] {F : C ⥤ D} {G : D ⥤ E}
    (hF : SplitFull F) (hG : SplitFull G) : SplitFull (F ⋙ G) where
  preimage f := hF.preimage (hG.preimage f)
  map_preimage f := by
    dsimp
    rw [hF.map_preimage, hG.map_preimage]

/-- The Yoneda embedding `yoneda : C ⥤ Cᵒᵖ ⥤ Type v` is computably split full. -/
@[expose]
def yoneda (C : Type u) [Category.{v} C] : SplitFull (CategoryTheory.yoneda (C := C)) :=
  ofFullyFaithful Yoneda.fullyFaithful

/-- The inclusion of any full subcategory is computably split full. -/
@[expose]
def objectPropertyι {C : Type u} [Category.{v} C] (P : ObjectProperty C) :
    SplitFull P.ι :=
  ofFullyFaithful P.fullyFaithfulι

end SplitFull

end FunctorProperties

section RezkCompletionSection

/-- The essential image of `yoneda (C := C)` in `Cᵒᵖ ⥤ Type v` is locally `v`-small, since
`yoneda.toEssImage` is an equivalence from `C`. -/
noncomputable instance instLocallySmallYonedaEssImage (C : Type u) [Category.{v} C] :
    LocallySmall.{v} (yoneda (C := C)).EssImageSubcategory := by
  let e : C ≌ (yoneda (C := C)).EssImageSubcategory := (yoneda (C := C)).toEssImage.asEquivalence
  exact ⟨fun X Y ↦ ⟨⟨e.inverse.obj X ⟶ e.inverse.obj Y, ⟨e.fullyFaithfulInverse.homEquiv⟩⟩⟩⟩

/-- The Rezk completion of a category `C`, constructed as the essential image of the Yoneda
embedding `C ⥤ Cᵒᵖ ⥤ Type v` with hom-types shrunk back to `Type v`. -/
abbrev RezkCompletion (C : Type u) [Category.{v} C] :=
  ShrinkHoms ((yoneda (C := C)).EssImageSubcategory)

/-- The canonical weak equivalence from `C` into its Rezk completion `RezkCompletion C`. -/
noncomputable abbrev rezkEta (C : Type u) [Category.{v} C] : C ⥤ RezkCompletion C :=
  (yoneda (C := C)).toEssImage ⋙
    (ShrinkHoms.equivalence.{v} ((yoneda (C := C)).EssImageSubcategory)).functor

/-- Full faithful inclusion of `RezkCompletion C` into the presheaf category `Cᵒᵖ ⥤ Type v`. -/
@[expose]
noncomputable def rezkInclusion (C : Type u) [Category.{v} C] :
    RezkCompletion C ⥤ (Cᵒᵖ ⥤ Type v) :=
  (ShrinkHoms.equivalence.{v} ((yoneda (C := C)).EssImageSubcategory)).inverse ⋙
    (yoneda (C := C)).essImage.ι

/-- `rezkInclusion C` is fully faithful. -/
@[expose]
noncomputable def rezkInclusionFullyFaithful (C : Type u) [Category.{v} C] :
    (rezkInclusion C).FullyFaithful :=
  (ShrinkHoms.equivalence.{v} _).fullyFaithfulInverse.comp
    (yoneda (C := C)).essImage.fullyFaithfulι

/-- The canonical path groupoid on `RezkCompletion C`, induced from the presheaf path groupoid
`PathGroupoid.preshv C` along the fully faithful inclusion `rezkInclusion C`. -/
@[expose]
noncomputable def rezkPathGroupoid (C : Type u) [Category.{v} C] :
    PathGroupoid.{max u v} (RezkCompletion C) :=
  (PathGroupoid.preshv C).ofFullyFaithful (rezkInclusion C) (rezkInclusionFullyFaithful C)

/-- Unfolding lemma for `rezkPathGroupoid`. -/
lemma rezkPathGroupoid_def (C : Type u) [Category.{v} C] :
    rezkPathGroupoid C =
      (PathGroupoid.preshv C).ofFullyFaithful (rezkInclusion C) (rezkInclusionFullyFaithful C) :=
  rfl

/-- The Rezk completion `RezkCompletion C` is univalent under `rezkPathGroupoid C`. -/
theorem isUnivalent_rezkPathGroupoid (C : Type u) [Category.{v} C] :
    (rezkPathGroupoid C).IsUnivalent :=
  PathGroupoid.isUnivalent_ofFullyFaithful (PathGroupoid.isUnivalent_preshv C)
    (rezkInclusion C) (rezkInclusionFullyFaithful C)

/-- The canonical functor `rezkEta C : C ⥤ RezkCompletion C` is a weak equivalence. -/
theorem isWeakEquivalence_rezkEta (C : Type u) [Category.{v} C] :
    IsWeakEquivalence (rezkEta C) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- `rezkEta C` is split essentially surjective (noncomputably in Lean with choice). -/
@[expose]
noncomputable def SplitEssSurj.rezkEta (C : Type u) [Category.{v} C] :
    SplitEssSurj (rezkEta C) :=
  SplitEssSurj.ofEssSurj _

/-- `rezkEta C` is noncomputably split full via Yoneda preimage and hom-shrinking. -/
@[expose]
noncomputable def SplitFull.rezkEta (C : Type u) [Category.{v} C] :
    SplitFull (rezkEta C) :=
  SplitFull.ofFullyFaithful
    ((Functor.FullyFaithful.ofFullyFaithful (CategoryTheory.yoneda (C := C)).toEssImage).comp
      (ShrinkHoms.equivalence.{v} _).fullyFaithfulFunctor)

/-- Composing `rezkEta C` with `rezkInclusion C` recovers `yoneda` up to natural isomorphism. -/
@[expose]
noncomputable def rezkEtaCompInclusionIso (C : Type u) [Category.{v} C] :
    rezkEta C ⋙ rezkInclusion C ≅ yoneda :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft (yoneda (C := C)).toEssImage
        (ShrinkHoms.equivalence.{v} ((yoneda (C := C)).EssImageSubcategory)).unitIso.symm) _ ≪≫
    (yoneda (C := C)).toEssImageCompι

/-- Precomposition with `rezkEta C` induces an equivalence of functor categories
`(RezkCompletion C ⥤ D) ≌ (C ⥤ D)` for any target category `D`. -/
@[expose]
noncomputable def rezkUniversalEquiv (C : Type u₁) [Category.{v₁} C]
    (D : Type u₂) [Category.{v₂} D] :
    (RezkCompletion C ⥤ D) ≌ (C ⥤ D) :=
  let : (rezkEta C).IsEquivalence := isEquivalence_of_isWeakEquivalence (rezkEta C)
    (isWeakEquivalence_rezkEta C)
  (Equivalence.congrLeft (rezkEta C).asEquivalence).symm

@[simp, grind =]
theorem rezkUniversalEquiv_functor (C : Type u₁) [Category.{v₁} C]
    (D : Type u₂) [Category.{v₂} D] :
    (rezkUniversalEquiv C D).functor =
      (Functor.whiskeringLeft C (RezkCompletion C) D).obj (rezkEta C) :=
  rfl

/-- Precomposition with `rezkEta C` induces an equivalence on core groupoids of functors
`Core (RezkCompletion C ⥤ D) ≌ Core (C ⥤ D)`. -/
@[expose]
noncomputable def rezkUniversalCoreEquiv (C : Type u₁) [Category.{v₁} C]
    (D : Type u₂) [Category.{v₂} D] :
    Core (RezkCompletion C ⥤ D) ≌ Core (C ⥤ D) :=
  (rezkUniversalEquiv C D).core

@[simp, grind =]
theorem rezkUniversalCoreEquiv_functor (C : Type u₁) [Category.{v₁} C]
    (D : Type u₂) [Category.{v₂} D] :
    (rezkUniversalCoreEquiv C D).functor =
      ((Functor.whiskeringLeft C (RezkCompletion C) D).obj (rezkEta C)).core :=
  rfl

/-- Extension of a functor `F : C ⥤ D` along `rezkEta C` to `RezkCompletion C ⥤ D`. -/
@[expose]
noncomputable def rezkExtend {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) : RezkCompletion C ⥤ D :=
  (rezkUniversalEquiv C D).inverse.obj F

lemma rezkExtend_def {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) :
    rezkExtend F = (rezkUniversalEquiv C D).inverse.obj F :=
  rfl

/-- The canonical natural isomorphism witnessing that `rezkExtend F` extends `F` along
`rezkEta C`. -/
@[expose]
noncomputable def rezkEtaCompRezkExtendIso {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    rezkEta C ⋙ rezkExtend F ≅ F :=
  (rezkUniversalEquiv C D).counitIso.app F

/-- Universal property of the Rezk completion up to unique natural isomorphism: any two
factorizations `F₁, F₂ : RezkCompletion C ⥤ D` of `F : C ⥤ D` along `rezkEta C` admit a unique
natural isomorphism `F₁ ≅ F₂` compatible with the factorization isomorphisms. -/
theorem rezkUniversal_existsUnique_iso {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) (F₁ F₂ : RezkCompletion C ⥤ D)
    (e₁ : rezkEta C ⋙ F₁ ≅ F) (e₂ : rezkEta C ⋙ F₂ ≅ F) :
    ∃! α : F₁ ≅ F₂, Functor.isoWhiskerLeft (rezkEta C) α ≪≫ e₂ = e₁ := by
  let W := (Functor.whiskeringLeft C (RezkCompletion C) D).obj (rezkEta C)
  let hW : W.FullyFaithful := (rezkUniversalEquiv C D).fullyFaithfulFunctor
  refine ⟨hW.preimageIso (e₁ ≪≫ e₂.symm), ?_, ?_⟩
  · have h1 : W.mapIso (hW.preimageIso (e₁ ≪≫ e₂.symm)) = e₁ ≪≫ e₂.symm :=
      hW.isoEquiv.apply_symm_apply (e₁ ≪≫ e₂.symm)
    change W.mapIso (hW.preimageIso (e₁ ≪≫ e₂.symm)) ≪≫ e₂ = e₁
    rw [h1, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  · intro α hα
    apply hW.isoEquiv.injective
    have h1 : W.mapIso (hW.preimageIso (e₁ ≪≫ e₂.symm)) = e₁ ≪≫ e₂.symm :=
      hW.isoEquiv.apply_symm_apply (e₁ ≪≫ e₂.symm)
    change Functor.isoWhiskerLeft (rezkEta C) α = W.mapIso (hW.preimageIso (e₁ ≪≫ e₂.symm))
    rw [h1, ← hα, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- Any factorization `F' : RezkCompletion C ⥤ D` of `F : C ⥤ D` along `rezkEta C` is uniquely
naturally isomorphic to the canonical extension `rezkExtend F`. -/
theorem rezkExtend_unique_iso {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) (F' : RezkCompletion C ⥤ D)
    (e : rezkEta C ⋙ F' ≅ F) :
    ∃! α : F' ≅ rezkExtend F,
      Functor.isoWhiskerLeft (rezkEta C) α ≪≫ rezkEtaCompRezkExtendIso F = e :=
  rezkUniversal_existsUnique_iso F F' (rezkExtend F) e (rezkEtaCompRezkExtendIso F)

/-- Universal property of the Rezk completion for a target category equipped with a univalent
path groupoid `GD`: any two factorizations `F₁, F₂ : RezkCompletion C ⥤ D` of `F : C ⥤ D`
along `rezkEta C` admit a unique functor path in `PathGroupoid.functor (RezkCompletion C) GD`
compatible with the factorization isomorphisms. -/
theorem rezkUniversal_existsUnique_path {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {GD : PathGroupoid.{w} D} (hGD : GD.IsUnivalent)
    (F : C ⥤ D) (F₁ F₂ : RezkCompletion C ⥤ D)
    (e₁ : rezkEta C ⋙ F₁ ≅ F) (e₂ : rezkEta C ⋙ F₂ ≅ F) :
    ∃! α : (PathGroupoid.functor (RezkCompletion C) GD).Hom F₁ F₂,
      Functor.isoWhiskerLeft (rezkEta C)
        ((PathGroupoid.functor (RezkCompletion C) GD).idToIso α) ≪≫ e₂ = e₁ := by
  have hFunUniv := PathGroupoid.isUnivalent_functor (RezkCompletion C) hGD
  obtain ⟨β, hβ, huniq⟩ := rezkUniversal_existsUnique_iso F F₁ F₂ e₁ e₂
  let α := (hFunUniv.isoToPathEquiv F₁ F₂).symm β
  refine ⟨α, ?_, fun α' hα' ↦ ?_⟩
  · simpa [α] using hβ
  · apply (hFunUniv.isoToPathEquiv F₁ F₂).injective
    simpa [α] using huniq _ hα'

/-- Universal property of the Rezk completion into a gaunt category `D`: there exists a unique
functor `F' : RezkCompletion C ⥤ D` such that `rezkEta C ⋙ F'` is naturally isomorphic to `F`.
-/
theorem rezkUniversal_existsUnique_of_isGauntCategory {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (hD : IsGauntCategory D) (F : C ⥤ D) :
    ∃! F' : RezkCompletion C ⥤ D, Nonempty (rezkEta C ⋙ F' ≅ F) := by
  refine ⟨rezkExtend F, ⟨rezkEtaCompRezkExtendIso F⟩, fun F' ⟨e⟩ ↦ ?_⟩
  obtain ⟨α, _, _⟩ := rezkExtend_unique_iso F F' e
  have hSkel := ((isGauntCategory_iff (RezkCompletion C ⥤ D)).mp
    (isGauntCategory_functor (RezkCompletion C) hD)).1
  exact hSkel F' (rezkExtend F) ⟨α⟩

/-- The Rezk completion of the one-object groupoid of `ZMod 2` is not gaunt. -/
theorem not_isGauntCategory_rezkCompletion_zmod2 :
    ¬ IsGauntCategory (RezkCompletion (SingleObj (Multiplicative (ZMod 2)))) :=
  not_isGauntCategory_of_faithful_zmod2 (rezkEta (SingleObj (Multiplicative (ZMod 2))))

/-- Concrete non-gaunt witness for `SingleObj (Multiplicative (ZMod 2))`: `rezkEta` is a weak
equivalence into a univalent `PathGroupoid`, while `RezkCompletion` itself is not gaunt. -/
theorem rezkCompletion_zmod2_nongaunt_witness :
    IsWeakEquivalence (rezkEta (SingleObj (Multiplicative (ZMod 2)))) ∧
      (rezkPathGroupoid (SingleObj (Multiplicative (ZMod 2)))).IsUnivalent ∧
        ¬ IsGauntCategory (RezkCompletion (SingleObj (Multiplicative (ZMod 2)))) :=
  ⟨isWeakEquivalence_rezkEta _, isUnivalent_rezkPathGroupoid _,
    not_isGauntCategory_rezkCompletion_zmod2⟩

end RezkCompletionSection

end Papers.arxiv_1705_04310
