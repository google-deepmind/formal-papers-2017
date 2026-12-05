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

/-!
# Basic Notions: $\mathcal{V}$-Monoidal Categories, Graded Morphisms, and Base Change

Formalizes Section 2 (including Section 2.1) and Appendix A.1 of Morrison and Penneys
(`arXiv:1701.00567v1`):

## Main declarations

- `Papers.arxiv_1701_00567.VMonoidalCategory`: strict-on-objects $\mathcal{V}$-monoidal
  categories extending `CategoryTheory.EnrichedCategory V C`, equipped with `tensorUnit`,
  `tensorObj`, `tensorHom`, strict object unit/associativity equalities, unitality,
  associativity, and the braided interchange relation.
- `Papers.arxiv_1701_00567.gradedTensor`, `Papers.arxiv_1701_00567.gradedComp`,
  `Papers.arxiv_1701_00567.IsInverseOf`, `Papers.arxiv_1701_00567.UnitGradedIso`, and
  `Papers.arxiv_1701_00567.IsInverseOf.unique`: $v$-graded morphisms and uniqueness of
  inverses for invertible $1_{\mathcal{V}}$-graded morphisms.
- `Papers.arxiv_1701_00567.instCoyonedaTensorUnitLaxBraided` and
  `Papers.arxiv_1701_00567.instVMonoidalTransportEnrichment`: braided lax monoidal structure
  on `coyoneda.obj (op (𝟙_ V))` and base change of $\mathcal{V}$-monoidal categories along a
  braided lax monoidal functor.

## Source correspondence

- `enriched.tex`, Section 2 (including Section 2.1) and Appendix A.1
  (`arXiv:1701.00567v1`).
-/

@[expose] public section

open CategoryTheory MonoidalCategory BraidedCategory Opposite

namespace Papers.arxiv_1701_00567

universe w w' v v' u₁

section VMonoidalCategory

/-- A (strict-on-objects) `V`-monoidal category `C` enriched in a braided monoidal category `V`.
Hom-objects, identities, and left-to-right composition come from `EnrichedCategory V C`, while the
tensor product of objects and hom-objects satisfies strict object unit/associativity equalities,
unitality, associativity, and the braided interchange law. -/
class VMonoidalCategory (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    (C : Type u₁) extends EnrichedCategory V C where
  /-- The tensor unit object of `C`. -/
  tensorUnit : C
  /-- The tensor product of objects in `C`. -/
  tensorObj : C → C → C
  /-- The tensor product morphism on hom-objects in `V`. -/
  tensorHom : ∀ a b c d : C, (a ⟶[V] c) ⊗ (b ⟶[V] d) ⟶ (tensorObj a b ⟶[V] tensorObj c d)
  /-- Strict left unitality on objects: `1_C ⊗ a = a`. -/
  one_tensor : ∀ a : C, tensorObj tensorUnit a = a
  /-- Strict right unitality on objects: `a ⊗ 1_C = a`. -/
  tensor_one : ∀ a : C, tensorObj a tensorUnit = a
  /-- Strict associativity on objects: `(a ⊗ b) ⊗ c = a ⊗ (b ⊗ c)`. -/
  tensor_assoc : ∀ a b c : C, tensorObj (tensorObj a b) c = tensorObj a (tensorObj b c)
  /-- Left unit law for `- ⊗_C -`: `(j_{1_C} ⊗ id) ≫ (- ⊗_C -) = id` (modulo strict unit). -/
  left_unitality : ∀ a b : C,
    (λ_ (a ⟶[V] b)).inv ≫ (eId V tensorUnit ▷ (a ⟶[V] b)) ≫
      tensorHom tensorUnit a tensorUnit b =
      eqToHom (by rw [one_tensor, one_tensor]) := by cat_disch
  /-- Right unit law for `- ⊗_C -`: `(id ⊗ j_{1_C}) ≫ (- ⊗_C -) = id` (modulo strict unit). -/
  right_unitality : ∀ a b : C,
    (ρ_ (a ⟶[V] b)).inv ≫ ((a ⟶[V] b) ◁ eId V tensorUnit) ≫
      tensorHom a tensorUnit b tensorUnit =
      eqToHom (by rw [tensor_one, tensor_one]) := by cat_disch
  /-- Unitality on identities: `(j_a ⊗ j_b) ≫ (- ⊗_C -) = j_{ab}`. -/
  tensor_id : ∀ a b : C,
    (λ_ (𝟙_ V)).inv ≫ (eId V a ⊗ₘ eId V b) ≫ tensorHom a b a b = eId V (tensorObj a b) := by
    cat_disch
  /-- Associativity of `- ⊗_C -`. -/
  tensor_assoc_hom : ∀ a b c d e f : C,
    (tensorHom a b d e ▷ (c ⟶[V] f)) ≫ tensorHom (tensorObj a b) c (tensorObj d e) f ≫
      eqToHom (by rw [tensor_assoc, tensor_assoc]) =
      (α_ (a ⟶[V] d) (b ⟶[V] e) (c ⟶[V] f)).hom ≫
        ((a ⟶[V] d) ◁ tensorHom b c e f) ≫ tensorHom a (tensorObj b c) d (tensorObj e f) := by
    cat_disch
  /-- Braided interchange law between `- ⊗_C -` and `- ∘_C -`. -/
  braided_interchange : ∀ a b c d e f : C,
    (tensorHom a d b e ⊗ₘ tensorHom b e c f) ≫
      eComp V (tensorObj a d) (tensorObj b e) (tensorObj c f) =
      tensorμ (a ⟶[V] b) (d ⟶[V] e) (b ⟶[V] c) (e ⟶[V] f) ≫
        (eComp V a b c ⊗ₘ eComp V d e f) ≫ tensorHom a d c f := by
    cat_disch

section BasicAPI

variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]

/-- The tensor unit object of a `V`-monoidal category `C`. -/
def vUnit (C : Type u₁) [VMonoidalCategory V C] : C := VMonoidalCategory.tensorUnit (V := V)

variable {C : Type u₁} [VMonoidalCategory V C]

/-- The tensor product of objects in a `V`-monoidal category `C`. -/
def vTensor (a b : C) : C := VMonoidalCategory.tensorObj (V := V) a b

/-- The `V`-morphism giving tensor product of morphisms in a `V`-monoidal category `C`. -/
def eTensorHom (a b c d : C) :
    (a ⟶[V] c) ⊗ (b ⟶[V] d) ⟶ (vTensor V a b ⟶[V] vTensor V c d) :=
  VMonoidalCategory.tensorHom a b c d

/-- Strict left unitality on objects in `C`. -/
@[simp]
theorem vUnit_tensor (a : C) : vTensor V (vUnit V C) a = a :=
  VMonoidalCategory.one_tensor a

/-- Strict right unitality on objects in `C`. -/
@[simp]
theorem tensor_vUnit (a : C) : vTensor V a (vUnit V C) = a :=
  VMonoidalCategory.tensor_one a

/-- Strict associativity on objects in `C`. -/
@[simp]
theorem vTensor_assoc (a b c : C) :
    vTensor V (vTensor V a b) c = vTensor V a (vTensor V b c) :=
  VMonoidalCategory.tensor_assoc a b c

/-- Transport a `V`-hom-object along propositional equalities of its endpoints. -/
def eHomCast {a a' b b' : C} (ha : a = a') (hb : b = b') :
    (a ⟶[V] b) ⟶ (a' ⟶[V] b') :=
  eqToHom (by subst ha; subst hb; rfl)

@[simp]
theorem eHomCast_rfl (a b : C) : eHomCast V (rfl : a = a) (rfl : b = b) = 𝟙 (a ⟶[V] b) := rfl

@[reassoc (attr := simp)]
theorem eHomCast_trans {a a' a'' b b' b'' : C}
    (ha₁ : a = a') (ha₂ : a' = a'') (hb₁ : b = b') (hb₂ : b' = b'') :
    eHomCast V ha₁ hb₁ ≫ eHomCast V ha₂ hb₂ =
      eHomCast V (ha₁.trans ha₂) (hb₁.trans hb₂) := by
  subst ha₁; subst ha₂; subst hb₁; subst hb₂; simp

@[reassoc]
theorem eHomCast_symm {a a' b b' : C} (ha : a = a') (hb : b = b') :
    eHomCast V ha hb ≫ eHomCast V ha.symm hb.symm = 𝟙 (a ⟶[V] b) := by
  subst ha; subst hb; simp

/-- `eHomCast` transports identities `eId`. -/
@[reassoc (attr := simp)]
theorem eId_comp_eHomCast {a a' : C} (ha : a = a') :
    eId V a ≫ eHomCast V ha ha = eId V a' := by
  subst ha; simp

/-- `eHomCast` commutes with enriched composition `eComp`. -/
@[reassoc]
theorem eComp_comp_eHomCast {a a' b b' c c' : C}
    (ha : a = a') (hb : b = b') (hc : c = c') :
    eComp V a b c ≫ eHomCast V ha hc =
      (eHomCast V ha hb ⊗ₘ eHomCast V hb hc) ≫ eComp V a' b' c' := by
  subst ha; subst hb; subst hc; simp

/-- `eHomCast` commutes with `eTensorHom`. -/
@[reassoc]
theorem eTensorHom_comp_eHomCast {a a' b b' c c' d d' : C}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') :
    eTensorHom V a b c d ≫
        eHomCast V (congrArg₂ (vTensor V) ha hb) (congrArg₂ (vTensor V) hc hd) =
      (eHomCast V ha hc ⊗ₘ eHomCast V hb hd) ≫ eTensorHom V a' b' c' d' := by
  subst ha; subst hb; subst hc; subst hd; simp

@[reassoc (attr := simp)]
theorem e_left_unitality (a b : C) :
    (λ_ (a ⟶[V] b)).inv ≫ (eId V (vUnit V C) ▷ (a ⟶[V] b)) ≫
      eTensorHom V (vUnit V C) a (vUnit V C) b =
      eHomCast V (vUnit_tensor V a).symm (vUnit_tensor V b).symm :=
  VMonoidalCategory.left_unitality a b

@[reassoc]
theorem e_left_unitality' (a b : C) :
    (eId V (vUnit V C) ▷ (a ⟶[V] b)) ≫ eTensorHom V (vUnit V C) a (vUnit V C) b =
      (λ_ (a ⟶[V] b)).hom ≫ eHomCast V (vUnit_tensor V a).symm (vUnit_tensor V b).symm := by
  rw [← Iso.inv_comp_eq]
  exact e_left_unitality V a b

@[reassoc (attr := simp)]
theorem e_right_unitality (a b : C) :
    (ρ_ (a ⟶[V] b)).inv ≫ ((a ⟶[V] b) ◁ eId V (vUnit V C)) ≫
      eTensorHom V a (vUnit V C) b (vUnit V C) =
      eHomCast V (tensor_vUnit V a).symm (tensor_vUnit V b).symm :=
  VMonoidalCategory.right_unitality a b

@[reassoc]
theorem e_right_unitality' (a b : C) :
    ((a ⟶[V] b) ◁ eId V (vUnit V C)) ≫ eTensorHom V a (vUnit V C) b (vUnit V C) =
      (ρ_ (a ⟶[V] b)).hom ≫ eHomCast V (tensor_vUnit V a).symm (tensor_vUnit V b).symm := by
  rw [← Iso.inv_comp_eq]
  exact e_right_unitality V a b

@[reassoc (attr := simp)]
theorem e_tensor_id (a b : C) :
    (λ_ (𝟙_ V)).inv ≫ (eId V a ⊗ₘ eId V b) ≫ eTensorHom V a b a b = eId V (vTensor V a b) :=
  VMonoidalCategory.tensor_id a b

@[reassoc]
theorem e_tensor_assoc_hom (a b c d e f : C) :
    (eTensorHom V a b d e ▷ (c ⟶[V] f)) ≫
      eTensorHom V (vTensor V a b) c (vTensor V d e) f ≫
      eHomCast V (vTensor_assoc V a b c) (vTensor_assoc V d e f) =
      (α_ (a ⟶[V] d) (b ⟶[V] e) (c ⟶[V] f)).hom ≫
        ((a ⟶[V] d) ◁ eTensorHom V b c e f) ≫
        eTensorHom V a (vTensor V b c) d (vTensor V e f) :=
  VMonoidalCategory.tensor_assoc_hom a b c d e f

@[reassoc]
theorem e_braided_interchange (a b c d e f : C) :
    (eTensorHom V a d b e ⊗ₘ eTensorHom V b e c f) ≫
      eComp V (vTensor V a d) (vTensor V b e) (vTensor V c f) =
      tensorμ (a ⟶[V] b) (d ⟶[V] e) (b ⟶[V] c) (e ⟶[V] f) ≫
        (eComp V a b c ⊗ₘ eComp V d e f) ≫ eTensorHom V a d c f :=
  VMonoidalCategory.braided_interchange a b c d e f

@[reassoc]
theorem e_braided_interchange_symm (a b c d e f : C) :
    (eComp V a b c ⊗ₘ eComp V d e f) ≫ eTensorHom V a d c f =
      tensorδ (a ⟶[V] b) (d ⟶[V] e) (b ⟶[V] c) (e ⟶[V] f) ≫
        (eTensorHom V a d b e ⊗ₘ eTensorHom V b e c f) ≫
        eComp V (vTensor V a d) (vTensor V b e) (vTensor V c f) := by
  rw [e_braided_interchange V a b c d e f, tensorδ_tensorμ_assoc]

end BasicAPI

end VMonoidalCategory

section GradedMorphisms

variable (V : Type v) [Category.{w} V] [MonoidalCategory V]

/-- Tensor a `u`-graded morphism `f : u ⟶ (a ⟶[V] c)` with a `v`-graded morphism
`g : v ⟶ (b ⟶[V] d)` to obtain a `u ⊗ v`-graded morphism `ab → cd`. -/
def gradedTensor [BraidedCategory V] {C : Type u₁} [VMonoidalCategory V C]
    {u v : V} {a b c d : C} (f : u ⟶ (a ⟶[V] c)) (g : v ⟶ (b ⟶[V] d)) :
    u ⊗ v ⟶ (vTensor V a b ⟶[V] vTensor V c d) :=
  (f ⊗ₘ g) ≫ eTensorHom V a b c d

variable {C : Type u₁} [EnrichedCategory V C]

/-- Compose a `u`-graded morphism `f : u ⟶ (a ⟶[V] b)` with a `v`-graded morphism
`g : v ⟶ (b ⟶[V] c)` to obtain a `u ⊗ v`-graded morphism `a → c`. -/
def gradedComp {u v : V} {a b c : C} (f : u ⟶ (a ⟶[V] b)) (g : v ⟶ (b ⟶[V] c)) :
    u ⊗ v ⟶ (a ⟶[V] c) :=
  (f ⊗ₘ g) ≫ eComp V a b c

/-- `g : 1_V ⟶ (b ⟶[V] a)` is a two-sided inverse of `f : 1_V ⟶ (a ⟶[V] b)`. -/
def IsInverseOf {a b : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (b ⟶[V] a)) : Prop :=
  (λ_ (𝟙_ V)).inv ≫ gradedComp V f g = eId V a ∧
  (λ_ (𝟙_ V)).inv ≫ gradedComp V g f = eId V b

/-- A `1_V`-graded morphism `f : 1_V ⟶ (a ⟶[V] b)` is invertible if it admits an inverse. -/
def IsInvertibleUnitHom {a b : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) : Prop :=
  ∃ g : 𝟙_ V ⟶ (b ⟶[V] a), IsInverseOf V f g

@[simp]
theorem isInverseOf_iff {a b : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (b ⟶[V] a)) :
    IsInverseOf V f g ↔
      ((λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ g) ≫ eComp V a b a = eId V a ∧
       (λ_ (𝟙_ V)).inv ≫ (g ⊗ₘ f) ≫ eComp V b a b = eId V b) :=
  Iff.rfl

@[simp]
theorem isInvertibleUnitHom_iff {a b : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    IsInvertibleUnitHom V f ↔ ∃ g, IsInverseOf V f g :=
  Iff.rfl

/-- Uniqueness of the inverse of an invertible `1_V`-graded morphism (Section 2.1). -/
theorem IsInverseOf.unique {a b : C} {f : 𝟙_ V ⟶ (a ⟶[V] b)} {g h : 𝟙_ V ⟶ (b ⟶[V] a)}
    (hg : IsInverseOf V f g) (hh : IsInverseOf V f h) : h = g := by
  let f' : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b := ForgetEnrichment.homOf V f
  let g' : ForgetEnrichment.of V b ⟶ ForgetEnrichment.of V a := ForgetEnrichment.homOf V g
  let h' : ForgetEnrichment.of V b ⟶ ForgetEnrichment.of V a := ForgetEnrichment.homOf V h
  have hfg : f' ≫ g' = 𝟙 (ForgetEnrichment.of V a) := by
    rw [← ForgetEnrichment.homOf_comp, ← ForgetEnrichment.homOf_eId]
    exact congrArg (ForgetEnrichment.homOf V) hg.1
  have hhf : h' ≫ f' = 𝟙 (ForgetEnrichment.of V b) := by
    rw [← ForgetEnrichment.homOf_comp, ← ForgetEnrichment.homOf_eId]
    exact congrArg (ForgetEnrichment.homOf V) hh.2
  have heq : h' = g' := by
    calc
      h' = h' ≫ 𝟙 (ForgetEnrichment.of V a) := (Category.comp_id h').symm
      _ = h' ≫ (f' ≫ g') := by rw [hfg]
      _ = (h' ≫ f') ≫ g' := (Category.assoc h' f' g').symm
      _ = 𝟙 (ForgetEnrichment.of V b) ≫ g' := by rw [hhf]
      _ = g' := Category.id_comp g'
  exact congrArg (ForgetEnrichment.homTo V) heq

/-- Existence and uniqueness of the inverse of an invertible `1_V`-graded morphism. -/
theorem IsInvertibleUnitHom.existsUnique {a b : C} {f : 𝟙_ V ⟶ (a ⟶[V] b)}
    (hf : IsInvertibleUnitHom V f) : ∃! g : 𝟙_ V ⟶ (b ⟶[V] a), IsInverseOf V f g :=
  let ⟨g, hg⟩ := hf
  ⟨g, hg, fun _ hh ↦ IsInverseOf.unique V hg hh⟩

/-- Bundled invertible `1_V`-graded morphism between objects `a` and `b` of a `V`-enriched
category `C`. -/
@[ext]
structure UnitGradedIso (a b : C) where
  /-- Forward `1_V`-graded morphism `a → b`. -/
  hom : 𝟙_ V ⟶ (a ⟶[V] b)
  /-- Inverse `1_V`-graded morphism `b → a`. -/
  inv : 𝟙_ V ⟶ (b ⟶[V] a)
  /-- Left-to-right composition equals `eId V a`. -/
  hom_inv_id : (λ_ (𝟙_ V)).inv ≫ (hom ⊗ₘ inv) ≫ eComp V a b a = eId V a
  /-- Right-to-left composition equals `eId V b`. -/
  inv_hom_id : (λ_ (𝟙_ V)).inv ≫ (inv ⊗ₘ hom) ≫ eComp V b a b = eId V b

namespace UnitGradedIso

variable {V}

/-- Convert a `UnitGradedIso` to an isomorphism in `ForgetEnrichment V C`. -/
@[simps]
def toForgetIso {a b : C} (e : UnitGradedIso V a b) :
    ForgetEnrichment.of V a ≅ ForgetEnrichment.of V b where
  hom := ForgetEnrichment.homOf V e.hom
  inv := ForgetEnrichment.homOf V e.inv
  hom_inv_id := by
    rw [← ForgetEnrichment.homOf_comp, ← ForgetEnrichment.homOf_eId, e.hom_inv_id]
  inv_hom_id := by
    rw [← ForgetEnrichment.homOf_comp, ← ForgetEnrichment.homOf_eId, e.inv_hom_id]

/-- Convert an isomorphism in `ForgetEnrichment V C` to a `UnitGradedIso`. -/
@[simps]
def ofForgetIso {a b : C} (e : ForgetEnrichment.of V a ≅ ForgetEnrichment.of V b) :
    UnitGradedIso V a b where
  hom := ForgetEnrichment.homTo V e.hom
  inv := ForgetEnrichment.homTo V e.inv
  hom_inv_id := by
    simpa [← Category.assoc] using
      (ForgetEnrichment.homTo_comp V e.hom e.inv).symm.trans
        ((congrArg (ForgetEnrichment.homTo V) e.hom_inv_id).trans
          (ForgetEnrichment.homTo_id V (ForgetEnrichment.of V a)))
  inv_hom_id := by
    simpa [← Category.assoc] using
      (ForgetEnrichment.homTo_comp V e.inv e.hom).symm.trans
        ((congrArg (ForgetEnrichment.homTo V) e.inv_hom_id).trans
          (ForgetEnrichment.homTo_id V (ForgetEnrichment.of V b)))

/-- Reflexive `UnitGradedIso`. -/
@[simps!]
def refl (a : C) : UnitGradedIso V a a :=
  ofForgetIso (Iso.refl (ForgetEnrichment.of V a))

/-- Symmetric `UnitGradedIso`. -/
@[simps]
def symm {a b : C} (e : UnitGradedIso V a b) : UnitGradedIso V b a where
  hom := e.inv
  inv := e.hom
  hom_inv_id := e.inv_hom_id
  inv_hom_id := e.hom_inv_id

/-- Transitive composition of `UnitGradedIso`s. -/
@[simps!]
def trans {a b c : C} (e₁ : UnitGradedIso V a b) (e₂ : UnitGradedIso V b c) :
    UnitGradedIso V a c :=
  ofForgetIso (e₁.toForgetIso ≪≫ e₂.toForgetIso)

theorem hom_isInverseOf_inv {a b : C} (e : UnitGradedIso V a b) :
    IsInverseOf V e.hom e.inv :=
  ⟨e.hom_inv_id, e.inv_hom_id⟩

theorem toForgetIso_ofForgetIso {a b : C}
    (e : ForgetEnrichment.of V a ≅ ForgetEnrichment.of V b) :
    (ofForgetIso e).toForgetIso = e := by
  ext; rfl

theorem ofForgetIso_toForgetIso {a b : C} (e : UnitGradedIso V a b) :
    ofForgetIso e.toForgetIso = e := by
  ext <;> rfl

end UnitGradedIso

end GradedMorphisms

section TransportEnrichment

section Coyoneda

open Functor.LaxMonoidal

attribute [local simp] types_tensorObj_def types_tensorUnit_def in
/-- For any braided monoidal category `V`, the functor `coyoneda.obj (op (𝟙_ V))` is
braided lax monoidal into `Type w`. -/
scoped instance instCoyonedaTensorUnitLaxBraided
    (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V] :
    (coyoneda.obj (op (𝟙_ V))).LaxBraided where
  braided X Y := by
    ext ⟨f, g⟩
    dsimp [Functor.LaxMonoidal.μ] at f g ⊢
    rw [Category.assoc, braiding_naturality, ← Category.assoc]
    congr 1
    rw [braiding_tensorUnit_left, ← unitors_inv_equal, Iso.inv_hom_id_assoc]

end Coyoneda

section VMonoidalTransport

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {W : Type v'} [Category.{w'} W] [MonoidalCategory W] [BraidedCategory W]
variable (F : V ⥤ W) [F.LaxBraided]
variable {C : Type u₁} [VMonoidalCategory V C]

open Functor.LaxMonoidal

/-- Transporting a `V`-monoidal category along a braided lax monoidal functor `F : V ⥤ W`
yields a `W`-monoidal category `TransportEnrichment F C` (Appendix A.1). -/
instance instVMonoidalTransportEnrichment :
    VMonoidalCategory W (TransportEnrichment F C) where
  tensorUnit := vUnit V C
  tensorObj (a b : C) := vTensor V (C := C) a b
  tensorHom (a b c d : C) :=
    μ F (a ⟶[V] c) (b ⟶[V] d) ≫ F.map (eTensorHom V (C := C) a b c d)
  one_tensor (a : C) := vUnit_tensor V (C := C) a
  tensor_one (a : C) := tensor_vUnit V (C := C) a
  tensor_assoc (a b c : C) := vTensor_assoc V (C := C) a b c
  left_unitality (a b : C) := by
    change (λ_ (F.obj (a ⟶[V] b))).inv ≫
        ((ε F ≫ F.map (eId V (vUnit V C))) ▷ F.obj (a ⟶[V] b)) ≫
        μ F (vUnit V C ⟶[V] vUnit V C) (a ⟶[V] b) ≫
        F.map (eTensorHom V (C := C) (vUnit V C) a (vUnit V C) b) =
      eqToHom (congrArg F.obj (congrArg₂ (EnrichedCategory.Hom (V := V))
        (vUnit_tensor V (C := C) a).symm (vUnit_tensor V (C := C) b).symm))
    have hcast : ∀ {x x' y y' : C} (hx : x = x') (hy : y = y'),
        F.map (eHomCast V (C := C) hx hy) =
          eqToHom (congrArg F.obj (congrArg₂ (EnrichedCategory.Hom (V := V)) hx hy)) :=
      fun hx hy ↦ by cases hx; cases hy; simp [eHomCast]
    rw [comp_whiskerRight_assoc, μ_natural_left_assoc, left_unitality_inv_assoc,
      ← F.map_comp, ← F.map_comp, e_left_unitality' V (C := C) a b,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp, hcast]
  right_unitality (a b : C) := by
    change (ρ_ (F.obj (a ⟶[V] b))).inv ≫
        (F.obj (a ⟶[V] b) ◁ (ε F ≫ F.map (eId V (vUnit V C)))) ≫
        μ F (a ⟶[V] b) (vUnit V C ⟶[V] vUnit V C) ≫
        F.map (eTensorHom V (C := C) a (vUnit V C) b (vUnit V C)) =
      eqToHom (congrArg F.obj (congrArg₂ (EnrichedCategory.Hom (V := V))
        (tensor_vUnit V (C := C) a).symm (tensor_vUnit V (C := C) b).symm))
    have hcast : ∀ {x x' y y' : C} (hx : x = x') (hy : y = y'),
        F.map (eHomCast V (C := C) hx hy) =
          eqToHom (congrArg F.obj (congrArg₂ (EnrichedCategory.Hom (V := V)) hx hy)) :=
      fun hx hy ↦ by cases hx; cases hy; simp [eHomCast]
    rw [MonoidalCategory.whiskerLeft_comp_assoc, μ_natural_right_assoc,
      right_unitality_inv_assoc, ← F.map_comp, ← F.map_comp,
      e_right_unitality' V (C := C) a b, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp, hcast]
  tensor_id (a b : C) := by
    change (λ_ (𝟙_ W)).inv ≫
        ((ε F ≫ F.map (eId V a)) ⊗ₘ (ε F ≫ F.map (eId V b))) ≫
        μ F (a ⟶[V] a) (b ⟶[V] b) ≫ F.map (eTensorHom V (C := C) a b a b) =
      ε F ≫ F.map (eId V (vTensor V (C := C) a b))
    have hid : (eId V a ⊗ₘ eId V b) ≫ eTensorHom V (C := C) a b a b =
        (λ_ (𝟙_ V)).hom ≫ eId V (vTensor V (C := C) a b) := by
      rw [← Iso.inv_comp_eq]
      exact e_tensor_id V (C := C) a b
    rw [← tensorHom_comp_tensorHom (ε F) (ε F) (F.map (eId V a)) (F.map (eId V b)),
      Category.assoc, μ_natural_assoc, ← F.map_comp, hid, F.map_comp]
    simp only [← Category.assoc]
    congr 1
    simp only [Category.assoc]
    rw [tensorHom_def' (ε F) (ε F), Category.assoc, ← leftUnitor_inv_naturality_assoc,
      left_unitality_inv_assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id]
  tensor_assoc_hom (a b c d e f : C) := by
    change ((μ F (a ⟶[V] d) (b ⟶[V] e) ≫ F.map (eTensorHom V (C := C) a b d e)) ▷
          F.obj (c ⟶[V] f)) ≫
        (μ F (vTensor V (C := C) a b ⟶[V] vTensor V (C := C) d e) (c ⟶[V] f) ≫
          F.map (eTensorHom V (C := C) (vTensor V (C := C) a b) c
            (vTensor V (C := C) d e) f)) ≫
        eqToHom (congrArg F.obj (congrArg₂ (EnrichedCategory.Hom (V := V))
          (vTensor_assoc V (C := C) a b c) (vTensor_assoc V (C := C) d e f))) =
      (α_ (F.obj (a ⟶[V] d)) (F.obj (b ⟶[V] e)) (F.obj (c ⟶[V] f))).hom ≫
        (F.obj (a ⟶[V] d) ◁
          (μ F (b ⟶[V] e) (c ⟶[V] f) ≫ F.map (eTensorHom V (C := C) b c e f))) ≫
        μ F (a ⟶[V] d) (vTensor V (C := C) b c ⟶[V] vTensor V (C := C) e f) ≫
        F.map (eTensorHom V (C := C) a (vTensor V (C := C) b c) d
          (vTensor V (C := C) e f))
    simp only [comp_whiskerRight, Category.assoc]
    rw [μ_natural_left_assoc, MonoidalCategory.whiskerLeft_comp_assoc, μ_natural_right_assoc]
    slice_rhs 1 3 => rw [← associativity]
    simp only [Category.assoc]
    congr 2
    rw [← F.map_comp, ← F.map_comp]
    have hcast : ∀ {x x' y y' : C} (hx : x = x') (hy : y = y'),
        eqToHom (congrArg F.obj (congrArg₂ (EnrichedCategory.Hom (V := V)) hx hy)) =
          F.map (eHomCast V (C := C) hx hy) :=
      fun hx hy ↦ by cases hx; cases hy; simp [eHomCast]
    rw [hcast (vTensor_assoc V (C := C) a b c) (vTensor_assoc V (C := C) d e f),
      ← F.map_comp, ← F.map_comp, e_tensor_assoc_hom V (C := C) a b c d e f]
  braided_interchange (a b c d e f : C) := by
    change ((μ F (a ⟶[V] b) (d ⟶[V] e) ≫ F.map (eTensorHom V (C := C) a d b e)) ⊗ₘ
          (μ F (b ⟶[V] c) (e ⟶[V] f) ≫ F.map (eTensorHom V (C := C) b e c f))) ≫
        μ F (vTensor V (C := C) a d ⟶[V] vTensor V (C := C) b e)
          (vTensor V (C := C) b e ⟶[V] vTensor V (C := C) c f) ≫
        F.map (eComp V (vTensor V (C := C) a d) (vTensor V (C := C) b e)
          (vTensor V (C := C) c f)) =
      tensorμ (F.obj (a ⟶[V] b)) (F.obj (d ⟶[V] e))
          (F.obj (b ⟶[V] c)) (F.obj (e ⟶[V] f)) ≫
        ((μ F (a ⟶[V] b) (b ⟶[V] c) ≫ F.map (eComp V a b c)) ⊗ₘ
          (μ F (d ⟶[V] e) (e ⟶[V] f) ≫ F.map (eComp V d e f))) ≫
        μ F (a ⟶[V] c) (d ⟶[V] f) ≫ F.map (eTensorHom V (C := C) a d c f)
    rw [← tensorHom_comp_tensorHom_assoc, μ_natural_assoc,
      ← tensorHom_comp_tensorHom_assoc, μ_natural_assoc]
    slice_rhs 1 3 => rw [tensorμ_comp_μ_tensorHom_μ_comp_μ]
    simp only [Category.assoc, ← F.map_comp]
    rw [e_braided_interchange]

@[simp]
theorem TransportEnrichment.vUnit_eq :
    (vUnit W (TransportEnrichment F C) : C) = vUnit V C := rfl

@[simp]
theorem TransportEnrichment.vTensor_eq (a b : C) :
    (vTensor W (C := TransportEnrichment F C) a b : C) = vTensor V (C := C) a b := rfl

theorem TransportEnrichment.eTensorHom_eq (a b c d : C) :
    eTensorHom W (C := TransportEnrichment F C) a b c d =
      μ F (a ⟶[V] c) (b ⟶[V] d) ≫ F.map (eTensorHom V (C := C) a b c d) := rfl

end VMonoidalTransport

end TransportEnrichment

end Papers.arxiv_1701_00567
