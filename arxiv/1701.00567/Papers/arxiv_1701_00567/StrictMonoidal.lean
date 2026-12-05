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

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
public import PaperLib.CategoryTheory.Monoidal.Parameterized

/-!
# Strict Monoidal Categories and Mac Lane Strictification

Reuses `CategoryTheory.IsStrictMonoidal` (`PaperLib.CategoryTheory.Monoidal.Parameterized`) for
monoidal categories whose unitors and associators are equal to `eqToIso`, together with the
`StrictDuals` mixin and Mac Lane's strictification `Strictify C` of an arbitrary monoidal (or
braided, or rigid) category `C`, and lifts of braided and rigid structures plus the strong monoidal
equivalence `Strictify C ≌ C`.

## Main declarations

- `Papers.arxiv_1701_00567.StrictDuals`: strict-duality mixin (`(X ⊗ Y)ᘁ = Yᘁ ⊗ Xᘁ`,
  `ᘁ(X ⊗ Y) = ᘁY ⊗ ᘁX`, and unit preservation on the nose).
- `Papers.arxiv_1701_00567.Strictify`: strictification of a monoidal category `C` via lists of
  objects, equipped with `IsStrictMonoidal`, `BraidedCategory` (when `[BraidedCategory C]`),
  `RigidCategory` (when `[RigidCategory C]`), and `StrictDuals`.
- `Papers.arxiv_1701_00567.Strictify.toC` and `Papers.arxiv_1701_00567.Strictify.equiv`:
  the strong monoidal equivalence `Strictify C ≌ C` (braided when `C` is braided).

## Source correspondence

- `enriched.tex`, Sections 1, 2, 2.3, and 2.7 (`arXiv:1701.00567v1`):
  strict-on-objects convention for monoidal categories and strictification bridge for general
  monoidal categories `V` and `T`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory BraidedCategory

namespace Papers.arxiv_1701_00567

universe v u

/-- A monoidal category with strict duals satisfies `ᘁ(𝟙_ C) = 𝟙_ C`, `ᘁ(X ⊗ Y) = ᘁY ⊗ ᘁX`,
`(𝟙_ C)ᘁ = 𝟙_ C`, and `(X ⊗ Y)ᘁ = Yᘁ ⊗ Xᘁ`. -/
class StrictDuals (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] : Prop where
  /-- Left dual of tensor unit is the tensor unit. -/
  leftDual_one : (LeftRigidCategory.leftDual (𝟙_ C)).leftDual = 𝟙_ C
  /-- Left dual reverses tensor products on the nose. -/
  leftDual_tensor : ∀ X Y : C, (ᘁ(X ⊗ Y) : C) = (ᘁY : C) ⊗ (ᘁX : C)
  /-- Right dual of tensor unit is the tensor unit. -/
  rightDual_one : (RightRigidCategory.rightDual (𝟙_ C)).rightDual = 𝟙_ C
  /-- Right dual reverses tensor products on the nose. -/
  rightDual_tensor : ∀ X Y : C, ((X ⊗ Y)ᘁ : C) = (Yᘁ : C) ⊗ (Xᘁ : C)

/-- Mac Lane strictification of a monoidal category `C`: objects are finite lists of objects
of `C`, interpreted by iterated right-associated tensor product `eval`. -/
@[ext]
structure Strictify (C : Type u) : Type u where
  /-- The underlying list of objects of `C`. -/
  as : List C

namespace Strictify

/-- Construct a `Strictify C` object from a list of objects of `C`. -/
def of {C : Type u} (l : List C) : Strictify C := ⟨l⟩

/-- Singleton object in `Strictify C` corresponding to an object `x : C`. -/
def singleton {C : Type u} (x : C) : Strictify C := ⟨[x]⟩

@[simp]
theorem of_as {C : Type u} (X : Strictify C) : of X.as = X := rfl

@[simp]
theorem as_of {C : Type u} (l : List C) : (of l).as = l := rfl

@[simp]
theorem as_singleton {C : Type u} (x : C) : (singleton x).as = [x] := rfl

section Eval

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Evaluate a list of objects of `C` as a right-nested tensor product. -/
def eval : List C → C
  | [] => 𝟙_ C
  | x :: xs => x ⊗ eval xs

@[simp]
theorem eval_nil : eval ([] : List C) = 𝟙_ C := rfl

@[simp]
theorem eval_cons (x : C) (xs : List C) : eval (x :: xs) = x ⊗ eval xs := rfl

/-- Canonical isomorphism `eval (l₁ ++ l₂) ≅ eval l₁ ⊗ eval l₂` in `C`. -/
def tensorIso : (l₁ l₂ : List C) → eval (l₁ ++ l₂) ≅ eval l₁ ⊗ eval l₂
  | [], l₂ => (λ_ (eval l₂)).symm
  | x :: xs, l₂ => whiskerLeftIso x (tensorIso xs l₂) ≪≫ (α_ x (eval xs) (eval l₂)).symm

@[simp]
theorem tensorIso_nil_left (l₂ : List C) :
    tensorIso [] l₂ = (λ_ (eval l₂)).symm := rfl

@[simp]
theorem tensorIso_cons (x : C) (xs l₂ : List C) :
    tensorIso (x :: xs) l₂ =
      whiskerLeftIso x (tensorIso xs l₂) ≪≫ (α_ x (eval xs) (eval l₂)).symm := rfl

/-- Left-unit coherence for `tensorIso`: `tensorIso [] l` cancels `λ_ (eval l)`. -/
theorem tensorIso_hom_leftUnitor (l : List C) :
    (tensorIso [] l).hom ≫ (λ_ (eval l)).hom = 𝟙 (eval l) := by
  simp

private lemma whiskerLeft_eqToHom {x y y' : C} (h : y = y') :
    x ◁ eqToHom h = eqToHom (congrArg (x ⊗ ·) h) := by
  cases h
  simp

/-- Right-unit coherence for `tensorIso`: `tensorIso l []` combined with `ρ_ (eval l)` equals
`eqToHom` along `List.append_nil l`. -/
theorem tensorIso_hom_rightUnitor (l : List C) :
    (tensorIso l []).hom ≫ (ρ_ (eval l)).hom =
      eqToHom (congrArg eval (List.append_nil l)) := by
  induction l with
  | nil =>
    change (λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C)
    monoidal_coherence
  | cons x xs ih =>
    have hru : (α_ x (eval xs) (eval ([] : List C))).inv ≫ (ρ_ (x ⊗ eval xs)).hom =
        x ◁ (ρ_ (eval xs)).hom := by
      change (α_ x (eval xs) (𝟙_ C)).inv ≫ (ρ_ (x ⊗ eval xs)).hom = x ◁ (ρ_ (eval xs)).hom
      rw [rightUnitor_tensor_hom, Iso.inv_hom_id_assoc]
    have hstep : (tensorIso (x :: xs) []).hom ≫ (ρ_ (eval (x :: xs))).hom =
        x ◁ ((tensorIso xs []).hom ≫ (ρ_ (eval xs)).hom) := by
      change ((x ◁ (tensorIso xs []).hom) ≫ (α_ x (eval xs) (eval ([] : List C))).inv) ≫
          (ρ_ (x ⊗ eval xs)).hom = _
      exact (Category.assoc _ _ _).trans
        ((congrArg ((x ◁ (tensorIso xs []).hom) ≫ ·) hru).trans
          (MonoidalCategory.whiskerLeft_comp _ _ _).symm)
    rw [hstep, ih]
    exact (whiskerLeft_eqToHom (congrArg eval (List.append_nil xs))).trans (by simp)

private lemma cons_eqToHom_comp {x : C} {l₁ l₂ : List C} (h : l₁ = l₂)
    {y : C} (f : x ⊗ eval l₂ ⟶ y) :
    (x ◁ eqToHom (congrArg eval h)) ≫ f =
      eqToHom (congrArg eval (congrArg (x :: ·) h)) ≫ f := by
  cases h
  change (x ◁ 𝟙 (eval l₁)) ≫ f = 𝟙 (x ⊗ eval l₁) ≫ f
  simp

/-- Associativity coherence for `tensorIso` matching `List.append_assoc`. -/
theorem tensorIso_hom_assoc (l₁ l₂ l₃ : List C) :
    (tensorIso (l₁ ++ l₂) l₃).hom ≫ ((tensorIso l₁ l₂).hom ▷ eval l₃) ≫
        (α_ (eval l₁) (eval l₂) (eval l₃)).hom =
      eqToHom (congrArg eval (List.append_assoc l₁ l₂ l₃)) ≫
        (tensorIso l₁ (l₂ ++ l₃)).hom ≫ (eval l₁ ◁ (tensorIso l₂ l₃).hom) := by
  induction l₁ with
  | nil =>
    change (tensorIso l₂ l₃).hom ≫ ((λ_ (eval l₂)).inv ▷ eval l₃) ≫
        (α_ (𝟙_ C) (eval l₂) (eval l₃)).hom =
      𝟙 (eval (l₂ ++ l₃)) ≫ (λ_ (eval (l₂ ++ l₃))).inv ≫ (𝟙_ C ◁ (tensorIso l₂ l₃).hom)
    rw [Category.id_comp, ← leftUnitor_inv_naturality (tensorIso l₂ l₃).hom]
    congr 1
    monoidal_coherence
  | cons x xs ih =>
    have hpent :
        (α_ x (eval xs ⊗ eval l₂) (eval l₃)).inv ≫
          ((α_ x (eval xs) (eval l₂)).inv ▷ eval l₃) ≫
          (α_ (x ⊗ eval xs) (eval l₂) (eval l₃)).hom =
          (x ◁ (α_ (eval xs) (eval l₂) (eval l₃)).hom) ≫
            (α_ x (eval xs) (eval l₂ ⊗ eval l₃)).inv := by
      monoidal_coherence
    have hcalc :
        (x ◁ (tensorIso (xs ++ l₂) l₃).hom ≫ (α_ x (eval (xs ++ l₂)) (eval l₃)).inv) ≫
            ((x ◁ (tensorIso xs l₂).hom ≫ (α_ x (eval xs) (eval l₂)).inv) ▷ eval l₃) ≫
            (α_ (x ⊗ eval xs) (eval l₂) (eval l₃)).hom =
          (x ◁ eqToHom (congrArg eval (List.append_assoc xs l₂ l₃))) ≫
            (x ◁ (tensorIso xs (l₂ ++ l₃)).hom ≫ (α_ x (eval xs) (eval (l₂ ++ l₃))).inv) ≫
            ((x ⊗ eval xs) ◁ (tensorIso l₂ l₃).hom) := by
      calc
        (x ◁ (tensorIso (xs ++ l₂) l₃).hom ≫ (α_ x (eval (xs ++ l₂)) (eval l₃)).inv) ≫
            ((x ◁ (tensorIso xs l₂).hom ≫ (α_ x (eval xs) (eval l₂)).inv) ▷ eval l₃) ≫
            (α_ (x ⊗ eval xs) (eval l₂) (eval l₃)).hom
          = x ◁ (tensorIso (xs ++ l₂) l₃).hom ≫
              ((α_ x (eval (xs ++ l₂)) (eval l₃)).inv ≫
                ((x ◁ (tensorIso xs l₂).hom) ▷ eval l₃)) ≫
              ((α_ x (eval xs) (eval l₂)).inv ▷ eval l₃) ≫
              (α_ (x ⊗ eval xs) (eval l₂) (eval l₃)).hom := by
              simp only [comp_whiskerRight, Category.assoc]
        _ = x ◁ (tensorIso (xs ++ l₂) l₃).hom ≫
              (x ◁ ((tensorIso xs l₂).hom ▷ eval l₃)) ≫
              ((α_ x (eval xs ⊗ eval l₂) (eval l₃)).inv ≫
                ((α_ x (eval xs) (eval l₂)).inv ▷ eval l₃) ≫
                (α_ (x ⊗ eval xs) (eval l₂) (eval l₃)).hom) := by
              rw [← associator_inv_naturality_middle]
              simp only [Category.assoc]
        _ = x ◁ ((tensorIso (xs ++ l₂) l₃).hom ≫ ((tensorIso xs l₂).hom ▷ eval l₃) ≫
                (α_ (eval xs) (eval l₂) (eval l₃)).hom) ≫
              (α_ x (eval xs) (eval l₂ ⊗ eval l₃)).inv := by
              rw [hpent, ← MonoidalCategory.whiskerLeft_comp_assoc,
                ← MonoidalCategory.whiskerLeft_comp_assoc]
              simp only [Category.assoc]
        _ = x ◁ (eqToHom (congrArg eval (List.append_assoc xs l₂ l₃)) ≫
                (tensorIso xs (l₂ ++ l₃)).hom ≫ (eval xs ◁ (tensorIso l₂ l₃).hom)) ≫
              (α_ x (eval xs) (eval l₂ ⊗ eval l₃)).inv := by
              rw [ih]
        _ = (x ◁ eqToHom (congrArg eval (List.append_assoc xs l₂ l₃))) ≫
              (x ◁ (tensorIso xs (l₂ ++ l₃)).hom ≫ (α_ x (eval xs) (eval (l₂ ++ l₃))).inv) ≫
              ((x ⊗ eval xs) ◁ (tensorIso l₂ l₃).hom) := by
              simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
              rw [associator_inv_naturality_right]
    exact hcalc.trans (cons_eqToHom_comp (List.append_assoc xs l₂ l₃) _)

private theorem eqToHom_append_assoc (l₁ l₂ l₃ : List C) :
    eqToHom (congrArg eval (List.append_assoc l₁ l₂ l₃)) =
      (tensorIso (l₁ ++ l₂) l₃).hom ≫ ((tensorIso l₁ l₂).hom ▷ eval l₃) ≫
        (α_ (eval l₁) (eval l₂) (eval l₃)).hom ≫
        (eval l₁ ◁ (tensorIso l₂ l₃).inv) ≫ (tensorIso l₁ (l₂ ++ l₃)).inv := by
  have h := (tensorIso_hom_assoc l₁ l₂ l₃).symm
  calc
    eqToHom (congrArg eval (List.append_assoc l₁ l₂ l₃))
      = eqToHom (congrArg eval (List.append_assoc l₁ l₂ l₃)) ≫
          ((tensorIso l₁ (l₂ ++ l₃)).hom ≫ (eval l₁ ◁ (tensorIso l₂ l₃).hom)) ≫
          ((eval l₁ ◁ (tensorIso l₂ l₃).inv) ≫ (tensorIso l₁ (l₂ ++ l₃)).inv) := by
          simp only [Category.assoc]
          rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
            MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
    _ = (tensorIso (l₁ ++ l₂) l₃).hom ≫ ((tensorIso l₁ l₂).hom ▷ eval l₃) ≫
          (α_ (eval l₁) (eval l₂) (eval l₃)).hom ≫
          (eval l₁ ◁ (tensorIso l₂ l₃).inv) ≫ (tensorIso l₁ (l₂ ++ l₃)).inv := by
          rw [← Category.assoc (eqToHom _), h]
          simp only [Category.assoc]

private theorem tensorIso_inv_comp_eqToHom_assoc (l₁ l₂ l₃ : List C) :
    (tensorIso (l₁ ++ l₂) l₃).inv ≫ eqToHom (congrArg eval (List.append_assoc l₁ l₂ l₃)) =
      ((tensorIso l₁ l₂).hom ▷ eval l₃) ≫
        (α_ (eval l₁) (eval l₂) (eval l₃)).hom ≫
        (eval l₁ ◁ (tensorIso l₂ l₃).inv) ≫ (tensorIso l₁ (l₂ ++ l₃)).inv := by
  rw [eqToHom_append_assoc]
  simp only [Iso.inv_hom_id_assoc]

/-- Tensor product of objects in `Strictify C`, given by list concatenation. -/
@[reducible]
def tensorObj (X Y : Strictify C) : Strictify C := ⟨X.as ++ Y.as⟩

/-- Tensor product of morphisms in `Strictify C`, transported along `tensorIso`. -/
def tensorHom {X₁ Y₁ X₂ Y₂ : Strictify C}
    (f : eval X₁.as ⟶ eval Y₁.as) (g : eval X₂.as ⟶ eval Y₂.as) :
    eval (X₁.as ++ X₂.as) ⟶ eval (Y₁.as ++ Y₂.as) :=
  (tensorIso X₁.as X₂.as).hom ≫
    MonoidalCategoryStruct.tensorHom (C := C) f g ≫ (tensorIso Y₁.as Y₂.as).inv

/-- Left whiskering in `Strictify C`, transported along `tensorIso`. -/
def whiskerLeft (X : Strictify C) {Y₁ Y₂ : Strictify C}
    (g : eval Y₁.as ⟶ eval Y₂.as) :
    eval (X.as ++ Y₁.as) ⟶ eval (X.as ++ Y₂.as) :=
  (tensorIso X.as Y₁.as).hom ≫
    MonoidalCategoryStruct.whiskerLeft (C := C) (eval X.as) g ≫ (tensorIso X.as Y₂.as).inv

/-- Right whiskering in `Strictify C`, transported along `tensorIso`. -/
def whiskerRight {X₁ X₂ : Strictify C} (f : eval X₁.as ⟶ eval X₂.as)
    (Y : Strictify C) :
    eval (X₁.as ++ Y.as) ⟶ eval (X₂.as ++ Y.as) :=
  (tensorIso X₁.as Y.as).hom ≫
    MonoidalCategoryStruct.whiskerRight (C := C) f (eval Y.as) ≫ (tensorIso X₂.as Y.as).inv

/-- Functoriality of `Strictify.tensorHom` with respect to composition in `C`. -/
theorem tensorHom_comp_tensorHom_aux {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Strictify C}
    (f₁ : eval X₁.as ⟶ eval Y₁.as) (f₂ : eval X₂.as ⟶ eval Y₂.as)
    (g₁ : eval Y₁.as ⟶ eval Z₁.as) (g₂ : eval Y₂.as ⟶ eval Z₂.as) :
    Strictify.tensorHom f₁ f₂ ≫ Strictify.tensorHom g₁ g₂ =
      Strictify.tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  simp [Strictify.tensorHom, tensorHom_comp_tensorHom_assoc]

/-- Naturality of the list-associator with respect to `Strictify.tensorHom`. -/
theorem associator_naturality_aux {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Strictify C}
    (f₁ : eval X₁.as ⟶ eval Y₁.as) (f₂ : eval X₂.as ⟶ eval Y₂.as)
    (f₃ : eval X₃.as ⟶ eval Y₃.as) :
    Strictify.tensorHom (Strictify.tensorHom f₁ f₂) f₃ ≫
        eqToHom (congrArg eval (List.append_assoc Y₁.as Y₂.as Y₃.as)) =
      eqToHom (congrArg eval (List.append_assoc X₁.as X₂.as X₃.as)) ≫
        Strictify.tensorHom f₁ (Strictify.tensorHom f₂ f₃) := by
  dsimp only [Strictify.tensorHom]
  have hL :
      (((tensorIso X₁.as X₂.as).hom ≫ (f₁ ⊗ₘ f₂) ≫ (tensorIso Y₁.as Y₂.as).inv) ⊗ₘ f₃) =
        ((tensorIso X₁.as X₂.as).hom ▷ eval X₃.as) ≫ ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫
          ((tensorIso Y₁.as Y₂.as).inv ▷ eval Y₃.as) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
  have hR :
      (f₁ ⊗ₘ ((tensorIso X₂.as X₃.as).hom ≫ (f₂ ⊗ₘ f₃) ≫ (tensorIso Y₂.as Y₃.as).inv)) =
        (eval X₁.as ◁ (tensorIso X₂.as X₃.as).hom) ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) ≫
          (eval Y₁.as ◁ (tensorIso Y₂.as Y₃.as).inv) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
  rw [hL, hR]
  simp only [Category.assoc]
  rw [tensorIso_inv_comp_eqToHom_assoc Y₁.as Y₂.as Y₃.as]
  rw [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  rw [eqToHom_append_assoc X₁.as X₂.as X₃.as]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]
  congr 2
  exact associator_naturality_assoc f₁ f₂ f₃ _

/-- Left-unitor naturality for `Strictify.tensorHom`. -/
theorem leftUnitor_naturality_aux {X Y : Strictify C}
    (f : eval X.as ⟶ eval Y.as) :
    Strictify.tensorHom (𝟙 (eval ([] : List C))) f ≫ 𝟙 (eval Y.as) = 𝟙 (eval X.as) ≫ f := by
  dsimp only [Strictify.tensorHom, eval]
  rw [tensorIso_nil_left]
  simp

/-- Right-unitor naturality for `Strictify.tensorHom`. -/
theorem rightUnitor_naturality_aux {X Y : Strictify C}
    (f : eval X.as ⟶ eval Y.as) :
    Strictify.tensorHom f (𝟙 (eval ([] : List C))) ≫
        eqToHom (congrArg eval (List.append_nil Y.as)) =
      eqToHom (congrArg eval (List.append_nil X.as)) ≫ f := by
  have hru : (tensorIso Y.as []).inv ≫ eqToHom (congrArg eval (List.append_nil Y.as)) =
      (ρ_ (eval Y.as)).hom :=
    (Iso.inv_comp_eq (tensorIso Y.as [])).mpr (tensorIso_hom_rightUnitor Y.as).symm
  have hL : (f ⊗ₘ 𝟙 (eval ([] : List C))) ≫
      ((tensorIso Y.as []).inv ≫ eqToHom (congrArg eval (List.append_nil Y.as))) =
      (ρ_ (eval X.as)).hom ≫ f := by
    refine (congrArg ((f ⊗ₘ 𝟙 (eval ([] : List C))) ≫ ·) hru).trans ?_
    change (f ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ (eval Y.as)).hom = (ρ_ (eval X.as)).hom ≫ f
    simp
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg ((tensorIso X.as []).hom ≫ ·) ((Category.assoc _ _ _).trans hL)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ f) (tensorIso_hom_rightUnitor X.as))

/-- Pentagon coherence for `Strictify C` stated directly in `C`. -/
theorem pentagon_aux (W X Y Z : Strictify C) :
    Strictify.tensorHom (eqToHom (congrArg eval (List.append_assoc W.as X.as Y.as)))
          (𝟙 (eval Z.as)) ≫
        eqToHom (congrArg eval (List.append_assoc W.as (X.as ++ Y.as) Z.as)) ≫
        Strictify.tensorHom (𝟙 (eval W.as))
          (eqToHom (congrArg eval (List.append_assoc X.as Y.as Z.as))) =
      eqToHom (congrArg eval (List.append_assoc (W.as ++ X.as) Y.as Z.as)) ≫
        eqToHom (congrArg eval (List.append_assoc W.as X.as (Y.as ++ Z.as))) := by
  dsimp only [Strictify.tensorHom]
  rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
  rw [eqToHom_append_assoc W.as X.as Y.as, eqToHom_append_assoc X.as Y.as Z.as,
    eqToHom_append_assoc (W.as ++ X.as) Y.as Z.as,
    eqToHom_append_assoc W.as (X.as ++ Y.as) Z.as,
    eqToHom_append_assoc W.as X.as (Y.as ++ Z.as)]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [← comp_whiskerRight_assoc (tensorIso W.as (X.as ++ Y.as)).inv
      (tensorIso W.as (X.as ++ Y.as)).hom,
    Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc (eval W.as)
      (tensorIso (X.as ++ Y.as) Z.as).inv (tensorIso (X.as ++ Y.as) Z.as).hom,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  slice_lhs 4 6 =>
    rw [associator_naturality_middle]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc (eval W.as)
      ((tensorIso X.as Y.as).inv ▷ eval Z.as) ((tensorIso X.as Y.as).hom ▷ eval Z.as),
    ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]
  slice_rhs 4 5 =>
    rw [whisker_exchange]
  slice_rhs 3 4 =>
    rw [← associator_naturality_left]
  slice_rhs 5 6 =>
    rw [associator_naturality_right]
  simp only [Category.assoc]
  congr 3
  simp only [← Category.assoc]
  congr 3
  simp only [Category.assoc]
  monoidal_coherence

private lemma triangle_eval_nil (l₁ l₂ : List C) :
    ((tensorIso l₁ []).hom ▷ eval l₂) ≫
        (α_ (eval l₁) (eval ([] : List C)) (eval l₂)).hom ≫
        (eval l₁ ◁ (tensorIso [] l₂).inv) =
      eqToHom (congrArg eval (List.append_nil l₁)) ▷ eval l₂ := by
  have htri : (α_ (eval l₁) (eval ([] : List C)) (eval l₂)).hom ≫
      (eval l₁ ◁ (tensorIso [] l₂).inv) = (ρ_ (eval l₁)).hom ▷ eval l₂ := by
    change (α_ (eval l₁) (𝟙_ C) (eval l₂)).hom ≫ (eval l₁ ◁ (λ_ (eval l₂)).hom) =
      (ρ_ (eval l₁)).hom ▷ eval l₂
    exact MonoidalCategory.triangle (eval l₁) (eval l₂)
  refine (congrArg (((tensorIso l₁ []).hom ▷ eval l₂) ≫ ·) htri).trans ?_
  refine (comp_whiskerRight _ _ _).symm.trans ?_
  exact congrArg (· ▷ eval l₂) (tensorIso_hom_rightUnitor l₁)

/-- Triangle coherence for `Strictify C` stated directly in `C`. -/
theorem triangle_aux (X Y : Strictify C) :
    (eqToHom (congrArg eval (List.append_assoc X.as [] Y.as)) :
        eval ((X.as ++ []) ++ Y.as) ⟶ eval (X.as ++ ([] ++ Y.as))) ≫
      Strictify.tensorHom (𝟙 (eval X.as)) (𝟙 (eval Y.as)) =
      Strictify.tensorHom (eqToHom (congrArg eval (List.append_nil X.as))) (𝟙 (eval Y.as)) := by
  dsimp only [Strictify.tensorHom, List.nil_append]
  rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id,
    MonoidalCategory.tensorHom_id, eqToHom_append_assoc X.as [] Y.as]
  simp only [List.nil_append]
  congr 1
  rw [← Category.assoc ((α_ _ _ _).hom) _ (tensorIso X.as Y.as).inv,
    ← Category.assoc ((tensorIso X.as []).hom ▷ eval Y.as) _ (tensorIso X.as Y.as).inv,
    triangle_eval_nil]

/-- Category structure on `Strictify C`, induced by `eval`. -/
instance instCategory : Category.{v} (Strictify C) where
  Hom X Y := eval X.as ⟶ eval Y.as
  id X := 𝟙 (eval X.as)
  comp f g := f ≫ g

@[simp]
theorem id_def (X : Strictify C) : (𝟙 X : X ⟶ X) = 𝟙 (eval X.as) := rfl

@[simp]
theorem comp_def {X Y Z : Strictify C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : X ⟶ Z) = CategoryStruct.comp (obj := C) f g := rfl

/-- Monoidal structure data on `Strictify C`, strict on objects (`[]` and `++`). -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct (Strictify C) where
  tensorObj := tensorObj
  whiskerLeft := fun X _ _ g ↦ Strictify.whiskerLeft X g
  whiskerRight := fun f Y ↦ Strictify.whiskerRight f Y
  tensorHom := fun f g ↦ Strictify.tensorHom f g
  tensorUnit := ⟨[]⟩
  associator X Y Z :=
    ⟨(eqToHom (congrArg eval (List.append_assoc X.as Y.as Z.as)) :
        eval (X.as ++ Y.as ++ Z.as) ⟶ eval (X.as ++ (Y.as ++ Z.as))),
      (eqToHom (congrArg eval (List.append_assoc X.as Y.as Z.as)).symm :
        eval (X.as ++ (Y.as ++ Z.as)) ⟶ eval (X.as ++ Y.as ++ Z.as)),
      by change CategoryStruct.comp (obj := C) _ _ = 𝟙 (eval _); simp,
      by change CategoryStruct.comp (obj := C) _ _ = 𝟙 (eval _); simp⟩
  leftUnitor X :=
    ⟨(𝟙 (eval X.as) : eval ([] ++ X.as) ⟶ eval X.as),
      (𝟙 (eval X.as) : eval X.as ⟶ eval ([] ++ X.as)),
      by change CategoryStruct.comp (obj := C) _ _ = 𝟙 (eval _); simp,
      by change CategoryStruct.comp (obj := C) _ _ = 𝟙 (eval _); simp⟩
  rightUnitor X :=
    ⟨(eqToHom (congrArg eval (List.append_nil X.as)) : eval (X.as ++ []) ⟶ eval X.as),
      (eqToHom (congrArg eval (List.append_nil X.as)).symm : eval X.as ⟶ eval (X.as ++ [])),
      by change CategoryStruct.comp (obj := C) _ _ = 𝟙 (eval _); simp,
      by change CategoryStruct.comp (obj := C) _ _ = 𝟙 (eval _); simp⟩

/-- Monoidal category axioms for `Strictify C`, transported from `C` along `tensorIso`. -/
instance instMonoidalCategory : MonoidalCategory (Strictify C) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y ↦ by
      change Strictify.tensorHom (𝟙 (eval X.as)) (𝟙 (eval Y.as)) = 𝟙 (eval (X.as ++ Y.as))
      dsimp only [Strictify.tensorHom]
      rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Iso.hom_inv_id])
    (id_tensorHom := fun X _ _ f ↦ by
      change Strictify.tensorHom (𝟙 (eval X.as)) f = Strictify.whiskerLeft X f
      simp [Strictify.tensorHom, Strictify.whiskerLeft])
    (tensorHom_id := fun f Y ↦ by
      change Strictify.tensorHom f (𝟙 (eval Y.as)) = Strictify.whiskerRight f Y
      simp [Strictify.tensorHom, Strictify.whiskerRight])
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦
      tensorHom_comp_tensorHom_aux f₁ f₂ g₁ g₂)
    (associator_naturality := fun f₁ f₂ f₃ ↦
      associator_naturality_aux f₁ f₂ f₃)
    (leftUnitor_naturality := fun f ↦
      leftUnitor_naturality_aux f)
    (rightUnitor_naturality := fun f ↦
      rightUnitor_naturality_aux f)
    (pentagon := fun W X Y Z ↦ pentagon_aux W X Y Z)
    (triangle := fun X Y ↦ triangle_aux X Y)

@[simp]
theorem tensorUnit_as : (𝟙_ (Strictify C)).as = [] := rfl

@[simp]
theorem tensorObj_as (X Y : Strictify C) : (X ⊗ Y).as = X.as ++ Y.as := rfl

@[simp]
theorem leftUnitor_hom_eq (X : Strictify C) : (λ_ X).hom = 𝟙 (eval X.as) := rfl

@[simp]
theorem rightUnitor_hom_eq (X : Strictify C) :
    (ρ_ X).hom = eqToHom (congrArg eval (List.append_nil X.as)) := rfl

@[simp]
theorem associator_hom_eq (X Y Z : Strictify C) :
    (α_ X Y Z).hom = eqToHom (congrArg eval (List.append_assoc X.as Y.as Z.as)) := rfl

private lemma eqToHom_strictify {a b : Strictify C} (h : a = b) :
    @eqToHom (Strictify C) _ a b h =
      @eqToHom C _ (eval a.as) (eval b.as) (congrArg eval (congrArg Strictify.as h)) := by
  cases h
  rfl

/-- `Strictify C` satisfies `IsStrictMonoidal`. -/
instance instIsStrictMonoidal : IsStrictMonoidal (Strictify C) where
  tensorUnit_tensorObj _ := rfl
  tensorObj_tensorUnit X := Strictify.ext (List.append_nil X.as)
  tensorObj_assoc X Y Z := Strictify.ext (List.append_assoc X.as Y.as Z.as)
  leftUnitor_eq_eqToIso X := by ext; rfl
  rightUnitor_eq_eqToIso X := by ext; simp [eqToHom_strictify]
  associator_eq_eqToIso X Y Z := by ext; simp [eqToHom_strictify]

/-- The canonical evaluation functor `Strictify C ⥤ C`. -/
@[simps]
def toC : Strictify C ⥤ C where
  obj X := eval X.as
  map f := f

instance : (toC (C := C)).Full where
  map_surjective f := ⟨f, rfl⟩

instance : (toC (C := C)).Faithful where
  map_injective h := h

instance : (toC (C := C)).EssSurj where
  mem_essImage x := ⟨singleton x, ⟨ρ_ x⟩⟩

instance : (toC (C := C)).IsEquivalence where

/-- Strong monoidal structure on `Strictify.toC : Strictify C ⥤ C`. -/
instance instMonoidalToC : (toC (C := C)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ C)
      μIso := fun X Y ↦ (tensorIso X.as Y.as).symm
      μIso_hom_natural_left := fun f Z ↦ by
        dsimp only [toC_obj, toC_map, Iso.symm_hom]
        change (MonoidalCategoryStruct.whiskerRight (C := C) f (eval Z.as)) ≫
            (tensorIso _ Z.as).inv =
          (tensorIso _ Z.as).inv ≫ Strictify.whiskerRight f Z
        simp [Strictify.whiskerRight]
      μIso_hom_natural_right := fun Z g ↦ by
        dsimp only [toC_obj, toC_map, Iso.symm_hom]
        change (MonoidalCategoryStruct.whiskerLeft (C := C) (eval Z.as) g) ≫
            (tensorIso Z.as _).inv =
          (tensorIso Z.as _).inv ≫ Strictify.whiskerLeft Z g
        simp [Strictify.whiskerLeft]
      associativity := fun X Y Z ↦ by
        change ((tensorIso X.as Y.as).inv ▷ eval Z.as) ≫
            (tensorIso (X.as ++ Y.as) Z.as).inv ≫
            eqToHom (congrArg eval (List.append_assoc X.as Y.as Z.as)) =
          (α_ (eval X.as) (eval Y.as) (eval Z.as)).hom ≫
            (eval X.as ◁ (tensorIso Y.as Z.as).inv) ≫
            (tensorIso X.as (Y.as ++ Z.as)).inv
        rw [tensorIso_inv_comp_eqToHom_assoc X.as Y.as Z.as,
          ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
      left_unitality := fun X ↦ by
        change (λ_ (eval X.as)).hom =
          (𝟙 (𝟙_ C) ▷ eval X.as) ≫ (tensorIso [] X.as).inv ≫ 𝟙 (eval X.as)
        simp
      right_unitality := fun X ↦ by
        change (ρ_ (eval X.as)).hom =
          (eval X.as ◁ 𝟙 (𝟙_ C)) ≫ (tensorIso X.as []).inv ≫
            eqToHom (congrArg eval (List.append_nil X.as))
        rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
        exact (Iso.eq_inv_comp (tensorIso X.as [])).mpr (tensorIso_hom_rightUnitor X.as) }

@[simp]
theorem toC_ε : Functor.LaxMonoidal.ε (toC (C := C)) = 𝟙 (𝟙_ C) := rfl

@[simp]
theorem toC_η : Functor.OplaxMonoidal.η (toC (C := C)) = 𝟙 (𝟙_ C) := rfl

@[simp]
theorem toC_μ (X Y : Strictify C) :
    Functor.LaxMonoidal.μ (toC (C := C)) X Y = (tensorIso X.as Y.as).inv := rfl

@[simp]
theorem toC_δ (X Y : Strictify C) :
    Functor.OplaxMonoidal.δ (toC (C := C)) X Y = (tensorIso X.as Y.as).hom := rfl

/-- The canonical equivalence `Strictify C ≌ C` induced by `toC`. -/
noncomputable def equiv : Strictify C ≌ C := (toC (C := C)).asEquivalence

/-- The forward functor `equiv.functor` is strong monoidal. -/
noncomputable instance instMonoidalEquivFunctor : (equiv (C := C)).functor.Monoidal :=
  instMonoidalToC

/-- The inverse functor `equiv.inverse : C ⥤ Strictify C` is strong monoidal. -/
noncomputable instance instMonoidalEquivInverse : (equiv (C := C)).inverse.Monoidal :=
  Equivalence.inverseMonoidal equiv

section Braided

variable [BraidedCategory C]

/-- Braiding on `Strictify C` induced along the faithful strong monoidal functor `toC`. -/
instance instBraidedCategory : BraidedCategory (Strictify C) :=
  BraidedCategory.ofFaithful (toC (C := C))
    (fun X Y ↦
      let homC : eval (X.as ++ Y.as) ⟶ eval (Y.as ++ X.as) :=
        (tensorIso X.as Y.as).hom ≫ (β_ (eval X.as) (eval Y.as)).hom ≫
          (tensorIso Y.as X.as).inv
      let invC : eval (Y.as ++ X.as) ⟶ eval (X.as ++ Y.as) :=
        (tensorIso Y.as X.as).hom ≫ (β_ (eval X.as) (eval Y.as)).inv ≫
          (tensorIso X.as Y.as).inv
      { hom := homC
        inv := invC
        hom_inv_id := by
          change homC ≫ invC = 𝟙 (eval (X.as ++ Y.as))
          simp [homC, invC]
        inv_hom_id := by
          change invC ≫ homC = 𝟙 (eval (Y.as ++ X.as))
          simp [homC, invC] })
    (fun X Y ↦ by
      change (tensorIso X.as Y.as).inv ≫
          ((tensorIso X.as Y.as).hom ≫ (β_ (eval X.as) (eval Y.as)).hom ≫
            (tensorIso Y.as X.as).inv) =
        (β_ (eval X.as) (eval Y.as)).hom ≫ (tensorIso Y.as X.as).inv
      simp)

@[simp]
theorem braiding_hom_eq (X Y : Strictify C) :
    (β_ X Y).hom =
      (tensorIso X.as Y.as).hom ≫ (β_ (eval X.as) (eval Y.as)).hom ≫
        (tensorIso Y.as X.as).inv := rfl

@[simp]
theorem braiding_inv_eq (X Y : Strictify C) :
    (β_ X Y).inv =
      (tensorIso Y.as X.as).hom ≫ (β_ (eval X.as) (eval Y.as)).inv ≫
        (tensorIso X.as Y.as).inv := rfl

/-- `toC : Strictify C ⥤ C` is a braided strong monoidal functor. -/
instance instBraidedToC : (toC (C := C)).Braided where
  braided X Y := by
    change (tensorIso X.as Y.as).inv ≫ (β_ X Y).hom =
      (β_ (eval X.as) (eval Y.as)).hom ≫ (tensorIso Y.as X.as).inv
    simp

end Braided

section Rigid

/-- Exact pairing of singleton objects in `Strictify C` lifted from an exact pairing in `C`. -/
@[instance_reducible]
noncomputable def exactPairingSingleton (x y : C) [ExactPairing x y] :
    ExactPairing (singleton x) (singleton y) :=
  let inst : ExactPairing ((toC (C := C)).obj (singleton x))
      ((toC (C := C)).obj (singleton y)) :=
    exactPairingCongr (ρ_ x) (ρ_ y)
  let ev : eval ([y] ++ [x]) ⟶ eval ([] : List C) :=
    (tensorIso [y] [x]).hom ≫ @ExactPairing.evaluation C _ _ _ _ inst
  let coev : eval ([] : List C) ⟶ eval ([x] ++ [y]) :=
    @ExactPairing.coevaluation C _ _ _ _ inst ≫ (tensorIso [x] [y]).inv
  @ExactPairing.ofFaithful (Strictify C) C _ _ _ _ (toC (C := C)) _ _
    (singleton x) (singleton y) ev coev inst
    (by
      change ev = (tensorIso [y] [x]).hom ≫ @ExactPairing.evaluation C _ _ _ _ inst ≫ 𝟙 (𝟙_ C)
      simp [ev])
    (by
      change coev = 𝟙 (𝟙_ C) ≫ @ExactPairing.coevaluation C _ _ _ _ inst ≫ (tensorIso [x] [y]).inv
      simp [coev])

/-- Left dual list in `C`, reversing order and dualizing each element. -/
def leftDualList [LeftRigidCategory C] (l : List C) : List C :=
  l.reverse.map (fun x ↦ (ᘁx : C))

@[simp]
theorem leftDualList_def [LeftRigidCategory C] (l : List C) :
    leftDualList l = l.reverse.map (fun x ↦ (ᘁx : C)) := rfl

/-- Right dual list in `C`, reversing order and dualizing each element. -/
def rightDualList [RightRigidCategory C] (l : List C) : List C :=
  l.reverse.map (fun x ↦ (xᘁ : C))

@[simp]
theorem rightDualList_def [RightRigidCategory C] (l : List C) :
    rightDualList l = l.reverse.map (fun x ↦ (xᘁ : C)) := rfl

/-- Exact pairing between `of (leftDualList l)` and `of l` in `Strictify C`. -/
@[instance_reducible]
noncomputable def exactPairingLeftDualList [LeftRigidCategory C] :
    (l : List C) → ExactPairing (of (leftDualList l)) (of l)
  | [] => exactPairingUnit
  | x :: xs =>
    let p₁ : ExactPairing (of (leftDualList xs)) (of xs) := exactPairingLeftDualList xs
    let p₂ : ExactPairing (singleton (ᘁx : C)) (singleton x) := exactPairingSingleton _ x
    let pT : ExactPairing (of (leftDualList xs) ⊗ singleton (ᘁx : C))
        (singleton x ⊗ of xs) := @ExactPairing.tensor _ _ _ _ _ _ _ p₁ p₂
    have hL : of (leftDualList (x :: xs)) = of (leftDualList xs) ⊗ singleton (ᘁx : C) := by
      apply Strictify.ext
      simp [leftDualList, tensorObj_as]
    have hR : of (x :: xs) = singleton x ⊗ of xs := rfl
    @exactPairingCongr (Strictify C) _ _ _ _ _ _ pT (eqToIso hL) (eqToIso hR)

/-- Exact pairing between `of l` and `of (rightDualList l)` in `Strictify C`. -/
@[instance_reducible]
noncomputable def exactPairingRightDualList [RightRigidCategory C] :
    (l : List C) → ExactPairing (of l) (of (rightDualList l))
  | [] => exactPairingUnit
  | x :: xs =>
    let p₁ : ExactPairing (singleton x) (singleton (xᘁ : C)) := exactPairingSingleton x _
    let p₂ : ExactPairing (of xs) (of (rightDualList xs)) := exactPairingRightDualList xs
    let pT : ExactPairing (singleton x ⊗ of xs)
        (of (rightDualList xs) ⊗ singleton (xᘁ : C)) := @ExactPairing.tensor _ _ _ _ _ _ _ p₁ p₂
    have hL : of (x :: xs) = singleton x ⊗ of xs := rfl
    have hR : of (rightDualList (x :: xs)) = of (rightDualList xs) ⊗ singleton (xᘁ : C) := by
      apply Strictify.ext
      simp [rightDualList, tensorObj_as]
    @exactPairingCongr (Strictify C) _ _ _ _ _ _ pT (eqToIso hL) (eqToIso hR)

/-- Left-rigid structure on `Strictify C` with strict left duals. -/
noncomputable instance instLeftRigidCategory [LeftRigidCategory C] :
    LeftRigidCategory (Strictify C) where
  leftDual X :=
    { leftDual := of (leftDualList X.as)
      exact := exactPairingLeftDualList X.as }

/-- Right-rigid structure on `Strictify C` with strict right duals. -/
noncomputable instance instRightRigidCategory [RightRigidCategory C] :
    RightRigidCategory (Strictify C) where
  rightDual X :=
    { rightDual := of (rightDualList X.as)
      exact := exactPairingRightDualList X.as }

/-- Rigid structure on `Strictify C`. -/
noncomputable instance instRigidCategory [RigidCategory C] : RigidCategory (Strictify C) where

@[simp]
theorem leftDual_as [LeftRigidCategory C] (X : Strictify C) :
    (ᘁX : Strictify C).as = leftDualList X.as := rfl

@[simp]
theorem rightDual_as [RightRigidCategory C] (X : Strictify C) :
    (Xᘁ : Strictify C).as = rightDualList X.as := rfl

/-- `Strictify C` has strict duals: dualizing reverses tensor products and fixes the unit on
the nose. -/
instance instStrictDuals [RigidCategory C] : StrictDuals (Strictify C) where
  leftDual_one := rfl
  leftDual_tensor X Y := by
    apply Strictify.ext
    simp [leftDualList]
  rightDual_one := rfl
  rightDual_tensor X Y := by
    apply Strictify.ext
    simp [rightDualList]

end Rigid

end Eval

end Strictify

end Papers.arxiv_1701_00567
