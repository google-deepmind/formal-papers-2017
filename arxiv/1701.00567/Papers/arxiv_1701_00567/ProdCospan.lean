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
public import Papers.arxiv_1701_00567.ProdCospanDefs

import Mathlib.Tactic.Group

/-!
# The Braided Monoidal Category `ProdCospan`

Constructs the universe-polymorphic braided monoidal category `ProdCospan.{v, w}` of
boundary-preserving cospans of finitely generated free-group quotients.

## Main declarations

- `Papers.arxiv_1701_00567.ProdCospan`: universe-lifted object type `ULift.{v} ℕ`
  (`m ⊗ n = m + n`, `𝟙_ = 0`) with morphisms `ULift.{w} (CospanHom X.down Y.down)`.
- `Papers.arxiv_1701_00567.instCategoryProdCospan`,
  `Papers.arxiv_1701_00567.instMonoidalCategoryProdCospan`,
  `Papers.arxiv_1701_00567.instBraidedCategoryProdCospan`: category, monoidal, and braided
  monoidal structures on `ProdCospan.{v, w}`.
- `Papers.arxiv_1701_00567.braidInvRep`, `Papers.arxiv_1701_00567.braidRep`: positive and
  inverse braiding cospan representatives via free-group conjugation by `orderedGenProd`.

## Source correspondence

- `enriched.tex`, Section 2.3 (`arXiv:1701.00567v1`), supporting
  the braided rigid tangle-like model for Lemma 2.6.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory
open Monoid (Coprod)
open scoped Monoid.Coprod
open TauCeti.BraidGroup (orderedGenProd)

namespace Papers.arxiv_1701_00567

/-! ### 1. Auxiliary `FreeGroup` and `Fin` Coherence Lemmas -/

section AuxHelpers

@[elab_as_elim] private theorem cospanInd {m n : ℕ} {p : CospanHom m n → Prop}
    (h : ∀ c, p (CospanHom.mk c)) (q : CospanHom m n) : p q := Quotient.ind h q

private lemma subsingleton_freeGroup_zero : Subsingleton (FreeGroup (Fin 0)) :=
  have h1 : ∀ z : FreeGroup (Fin 0), z = 1 :=
    DFunLike.congr_fun (FreeGroup.ext_hom (f := MonoidHom.id _) (g := 1) fun i ↦ i.elim0)
  ⟨fun x y ↦ (h1 x).trans (h1 y).symm⟩

private lemma freeGroup_map_comp {α β γ : Type*} (g : β → γ) (f : α → β) (w : FreeGroup α) :
    FreeGroup.map g (FreeGroup.map f w) = FreeGroup.map (g ∘ f) w :=
  DFunLike.congr_fun (FreeGroup.ext_hom (f := (FreeGroup.map g).comp (FreeGroup.map f))
    (g := FreeGroup.map (g ∘ f)) fun _ ↦ rfl) w

private lemma freeGroup_map_ext {α β : Type*} {f g : α → β} (h : ∀ x, f x = g x)
    (w : FreeGroup α) : FreeGroup.map f w = FreeGroup.map g w :=
  congrArg (fun φ ↦ FreeGroup.map φ w) (funext h)

private lemma finCongr_eq_cast {a b : ℕ} (h : a = b) (i : Fin a) :
    finCongr h i = Fin.cast h i := rfl

private lemma freeGroup_map_finCongr12 {a b c' d : ℕ} (h : a = b) (f : Fin d → Fin a)
    (g₁ : Fin c' → Fin b) (g₂ : Fin d → Fin c') (hfg : ∀ i, Fin.cast h (f i) = g₁ (g₂ i))
    (w : FreeGroup (Fin d)) :
    FreeGroup.map (finCongr h) (FreeGroup.map f w) = FreeGroup.map g₁ (FreeGroup.map g₂ w) := by
  rw [freeGroup_map_comp, freeGroup_map_comp]; exact freeGroup_map_ext hfg w

private lemma freeGroup_map_finCongr22 {a b c c' d : ℕ} (h : a = b) (f₁ : Fin c → Fin a)
    (f₂ : Fin d → Fin c) (g₁ : Fin c' → Fin b) (g₂ : Fin d → Fin c')
    (hfg : ∀ i, Fin.cast h (f₁ (f₂ i)) = g₁ (g₂ i)) (w : FreeGroup (Fin d)) :
    FreeGroup.map (finCongr h) (FreeGroup.map f₁ (FreeGroup.map f₂ w)) =
      FreeGroup.map g₁ (FreeGroup.map g₂ w) := by
  rw [freeGroup_map_comp, freeGroup_map_comp, freeGroup_map_comp]; exact freeGroup_map_ext hfg w

private lemma freeGroup_map_finCongr21 {a b c d : ℕ} (h : a = b) (f₁ : Fin c → Fin a)
    (f₂ : Fin d → Fin c) (g : Fin d → Fin b) (hfg : ∀ i, Fin.cast h (f₁ (f₂ i)) = g i)
    (w : FreeGroup (Fin d)) :
    FreeGroup.map (finCongr h) (FreeGroup.map f₁ (FreeGroup.map f₂ w)) = FreeGroup.map g w := by
  rw [freeGroup_map_comp, freeGroup_map_comp]; exact freeGroup_map_ext hfg w

end AuxHelpers

/-! ### 2. `ProdCospan` Category and Monoidal Structure -/

section ProdCospanMonoidal

/-- Universe-polymorphic category of boundary-preserving cospans of finitely generated free-group
quotients, with objects `ULift.{v} ℕ` (`m ⊗ n = m + n`, `𝟙_ = 0`) and morphisms in `Type w`. -/
@[expose] def ProdCospan.{v, w} : Type v := let _ := ULift.{w} ℕ; ULift.{v} ℕ

section
universe v w

namespace ProdCospan

/-- Embed a natural number `n : ℕ` as an object of `ProdCospan.{v, w}`. -/
@[expose] def of (n : ℕ) : ProdCospan.{v, w} := ULift.up n

/-- Extract the underlying natural number from an object of `ProdCospan.{v, w}`. -/
@[expose] def down (X : ProdCospan.{v, w}) : ℕ := ULift.down X

@[simp] theorem down_of (n : ℕ) : (of.{v, w} n).down = n := rfl
@[simp] theorem of_down (X : ProdCospan.{v, w}) : of X.down = X := rfl
@[ext] theorem ext {X Y : ProdCospan.{v, w}} (h : X.down = Y.down) : X = Y := ULift.ext h

/-- Morphism type `ULift.{w} (CospanHom X.down Y.down)` in `ProdCospan.{v, w}`. -/
abbrev Hom (X Y : ProdCospan.{v, w}) : Type w := ULift.{w} (CospanHom X.down Y.down)

end ProdCospan

/-- Category instance on `ProdCospan.{v, w}`. -/
noncomputable instance instCategoryProdCospan : Category.{w} ProdCospan.{v, w} where
  Hom X Y := ProdCospan.Hom X Y
  id X := ULift.up (CospanHom.mk (idRep X.down))
  comp f g := ULift.up (cospanComp f.down g.down)
  id_comp f := ULift.ext (id_cospanComp f.down)
  comp_id f := ULift.ext (cospanComp_id f.down)
  assoc f g h := ULift.ext (cospanComp_assoc f.down g.down h.down)

namespace ProdCospan

/-- Lift a `CospanHom` to a morphism in `ProdCospan.{v, w}`. -/
@[expose] def homMk {X Y : ProdCospan.{v, w}} (f : CospanHom X.down Y.down) : X ⟶ Y := ULift.up f

/-- Lift a `CospanRep` to a morphism in `ProdCospan.{v, w}`. -/
@[expose] def repHom {X Y : ProdCospan.{v, w}} (c : CospanRep X.down Y.down) : X ⟶ Y :=
  ULift.up (CospanHom.mk c)

@[simp] theorem homMk_down {X Y : ProdCospan.{v, w}} (f : CospanHom X.down Y.down) :
    (homMk f).down = f := rfl

@[simp] theorem repHom_down {X Y : ProdCospan.{v, w}} (c : CospanRep X.down Y.down) :
    (repHom c).down = CospanHom.mk c := rfl

@[simp] theorem id_down (X : ProdCospan.{v, w}) :
    (𝟙 X : X ⟶ X).down = CospanHom.mk (idRep X.down) := rfl

@[simp] theorem comp_down {X Y Z : ProdCospan.{v, w}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).down = cospanComp f.down g.down := rfl

@[ext] theorem hom_ext {X Y : ProdCospan.{v, w}} {f g : X ⟶ Y} (h : f.down = g.down) : f = g :=
  ULift.ext h

end ProdCospan

/-- Boundary-preserving cospan isomorphism from a natural-number equality `m = n`. -/
abbrev castIsoRep {m n : ℕ} (h : m = n) : CospanRep m n :=
  isoRep (FreeGroup.freeGroupCongr (finCongr h)) (freeGroupCongr_finCongr_orderedGenProd h)

private lemma castIsoRep_rfl {m : ℕ} :
    CospanHom.mk (idRep m) = CospanHom.mk (castIsoRep (rfl : m = m)) :=
  (cospanHom_isoRep_eq_iff _ _ _ _).mpr
    (MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun _ ↦ by simp))

/-- Downward projection of `eqToHom (congrArg ProdCospan.of h)` equals
`CospanHom.mk (castIsoRep h)`. -/
theorem eqToHom_down_eq_castIsoRep {m n : ℕ} (h : m = n) :
    (eqToHom (congrArg ProdCospan.of.{v, w} h)).down = CospanHom.mk (castIsoRep h) := by
  cases h; exact castIsoRep_rfl

private lemma eqToHom_down {X Y : ProdCospan.{v, w}} (h : X = Y) :
    (eqToHom h).down = CospanHom.mk (castIsoRep (congrArg ProdCospan.down h)) := by
  cases h; exact castIsoRep_rfl

private noncomputable def assocCoprodEquiv {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ} (c₁ : CospanRep m₁ n₁)
    (c₂ : CospanRep m₂ n₂) (c₃ : CospanRep m₃ n₃) :
    (tensorRep c₁ (tensorRep c₂ c₃)).Quot ≃* (tensorRep (tensorRep c₁ c₂) c₃).Quot :=
  (tensorRepCoprodIso c₁ (tensorRep c₂ c₃)).trans
    ((MulEquiv.coprodCongr (.refl _) (tensorRepCoprodIso c₂ c₃)).trans
      ((MulEquiv.coprodAssoc _ _ _).symm.trans
        ((MulEquiv.coprodCongr (tensorRepCoprodIso c₁ c₂).symm (.refl _)).trans
          (tensorRepCoprodIso (tensorRep c₁ c₂) c₃).symm)))

@[simp] private lemma finCongr_assoc_ll {a b c : ℕ} (i : Fin a) :
    Fin.cast (Nat.add_assoc a b c) (Fin.castAdd c (Fin.castAdd b i)) =
      Fin.castAdd (b + c) i := rfl

@[simp] private lemma finCongr_assoc_lr {a b c : ℕ} (i : Fin b) :
    Fin.cast (Nat.add_assoc a b c) (Fin.castAdd c (Fin.natAdd a i)) =
      Fin.natAdd a (Fin.castAdd c i) := rfl

@[simp] private lemma finCongr_assoc_r {a b c : ℕ} (i : Fin c) :
    Fin.cast (Nat.add_assoc a b c) (Fin.natAdd (a + b) i) =
      Fin.natAdd a (Fin.natAdd b i) := Fin.ext (Nat.add_assoc a b i.1)

@[simp] private lemma finCongr_assoc_symm_l {a b c : ℕ} (i : Fin a) :
    Fin.cast (Nat.add_assoc a b c).symm (Fin.castAdd (b + c) i) =
      Fin.castAdd c (Fin.castAdd b i) := rfl

@[simp] private lemma finCongr_assoc_symm_rl {a b c : ℕ} (i : Fin b) :
    Fin.cast (Nat.add_assoc a b c).symm (Fin.natAdd a (Fin.castAdd c i)) =
      Fin.castAdd c (Fin.natAdd a i) := rfl

@[simp] private lemma finCongr_assoc_symm_rr {a b c : ℕ} (i : Fin c) :
    Fin.cast (Nat.add_assoc a b c).symm (Fin.natAdd a (Fin.natAdd b i)) =
      Fin.natAdd (a + b) i := Fin.ext (Nat.add_assoc a b i.1).symm

/-- Naturality of the associator on `CospanHom`. -/
theorem cospanTensor_assoc_naturality {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
    (f₁ : CospanHom m₁ n₁) (f₂ : CospanHom m₂ n₂) (f₃ : CospanHom m₃ n₃) :
    cospanComp (cospanTensor (cospanTensor f₁ f₂) f₃)
        (CospanHom.mk (castIsoRep (Nat.add_assoc n₁ n₂ n₃))) =
      cospanComp (CospanHom.mk (castIsoRep (Nat.add_assoc m₁ m₂ m₃)))
        (cospanTensor f₁ (cospanTensor f₂ f₃)) := by
  refine cospanInd (fun c₁ ↦ cospanInd (fun c₂ ↦ cospanInd (fun c₃ ↦ ?_) f₃) f₂) f₁
  refine cospanComp_iso_comm (assocCoprodEquiv c₁ c₂ c₃)
    (freeGroupAddElim_ext (freeGroupAddElim_ext ?_ ?_) ?_)
    (freeGroupAddElim_ext ?_ (freeGroupAddElim_ext ?_ ?_))
  all_goals exact FreeGroup.ext_hom _ _ fun _ ↦ by simp [assocCoprodEquiv]

private lemma subsingleton_quot_zero : Subsingleton (idRep 0).Quot :=
  ⟨fun a b ↦ Quotient.inductionOn₂' a b fun x y ↦ by
    rw [@Subsingleton.elim _ subsingleton_freeGroup_zero x y]⟩

/-- Naturality of the left unitor on `CospanHom`. -/
theorem cospanTensor_leftUnitor_naturality {m n : ℕ} (f : CospanHom m n) :
    cospanComp (cospanTensor (CospanHom.mk (idRep 0)) f)
        (CospanHom.mk (castIsoRep (Nat.zero_add n))) =
      cospanComp (CospanHom.mk (castIsoRep (Nat.zero_add m))) f := by
  induction f using cospanInd with | _ c =>
  let e := (MonoidHom.toMulEquiv Coprod.inr Coprod.snd (by ext _; simp) (Coprod.hom_ext
    (MonoidHom.ext fun x ↦ by rw [@Subsingleton.elim _ subsingleton_quot_zero x 1]; simp)
    rfl)).trans (tensorRepCoprodIso (idRep 0) c).symm
  refine cospanComp_iso_comm e (FreeGroup.ext_hom _ _ fun i ↦ ?_) (FreeGroup.ext_hom _ _ fun j ↦ ?_)
  · have hi : Fin.natAdd 0 (finCongr (Nat.zero_add m) i) = i := Fin.ext (Nat.zero_add i.1)
    simpa [e, hi] using (tensorRep_left_of_natAdd (idRep 0) c (finCongr (Nat.zero_add m) i)).symm
  · have hj : (finCongr (Nat.zero_add n)).symm j = Fin.natAdd 0 j :=
      Fin.ext (Nat.zero_add j.1).symm
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, FreeGroup.freeGroupCongr_symm,
      FreeGroup.freeGroupCongr_apply, FreeGroup.map.of, hj, tensorRep_right_of_natAdd]; simp [e]

/-- Naturality of the right unitor on `CospanHom`. -/
theorem cospanTensor_rightUnitor_naturality {m n : ℕ} (f : CospanHom m n) :
    cospanComp (cospanTensor f (CospanHom.mk (idRep 0)))
        (CospanHom.mk (castIsoRep (Nat.add_zero n))) =
      cospanComp (CospanHom.mk (castIsoRep (Nat.add_zero m))) f := by
  induction f using cospanInd with | _ c =>
  let e := (MonoidHom.toMulEquiv Coprod.inl Coprod.fst (by ext _; simp) (Coprod.hom_ext rfl
    (MonoidHom.ext fun x ↦ by rw [@Subsingleton.elim _ subsingleton_quot_zero x 1]; simp))).trans
    (tensorRepCoprodIso c (idRep 0)).symm
  refine cospanComp_iso_comm e (FreeGroup.ext_hom _ _ fun i ↦ ?_) (FreeGroup.ext_hom _ _ fun j ↦ ?_)
  · simpa [e] using (tensorRep_left_of_castAdd c (idRep 0) (finCongr (Nat.add_zero m) i)).symm
  · have hj : (finCongr (Nat.add_zero n)).symm j = Fin.castAdd 0 j := rfl
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, FreeGroup.freeGroupCongr_symm,
      FreeGroup.freeGroupCongr_apply, FreeGroup.map.of, hj, tensorRep_right_of_castAdd]; simp [e]

/-- Underlying monoidal category structure on `ProdCospan.{v, w}`. -/
@[expose, instance_reducible]
noncomputable def prodCospanStruct : MonoidalCategoryStruct ProdCospan.{v, w} where
  tensorObj X Y := ProdCospan.of (X.down + Y.down)
  tensorHom f g := ProdCospan.homMk (cospanTensor f.down g.down)
  whiskerLeft X _ _ g := ProdCospan.homMk (cospanTensor (CospanHom.mk (idRep X.down)) g.down)
  whiskerRight f Y := ProdCospan.homMk (cospanTensor f.down (CospanHom.mk (idRep Y.down)))
  tensorUnit := ProdCospan.of 0
  associator X Y Z := eqToIso (congrArg ProdCospan.of (Nat.add_assoc X.down Y.down Z.down))
  leftUnitor X := eqToIso (congrArg ProdCospan.of (Nat.zero_add X.down))
  rightUnitor X := eqToIso (congrArg ProdCospan.of (Nat.add_zero X.down))

private noncomputable abbrev pcObj :=
  @MonoidalCategoryStruct.tensorObj ProdCospan.{v, w} _ prodCospanStruct

private noncomputable abbrev pcUnit :=
  @MonoidalCategoryStruct.tensorUnit ProdCospan.{v, w} _ prodCospanStruct

private lemma prodCospanStruct_tensorHom_id_left (X : ProdCospan.{v, w})
    {Y Z : ProdCospan.{v, w}} (h : Y = Z) :
    @MonoidalCategoryStruct.tensorHom ProdCospan _ prodCospanStruct X X Y Z (𝟙 X) (eqToHom h) =
      eqToHom (congrArg (pcObj X) h) := by
  cases h; exact ProdCospan.hom_ext (id_tensorHom_id_cospan X.down Y.down)

private lemma prodCospanStruct_tensorHom_id_right {X Y : ProdCospan.{v, w}} (h : X = Y)
    (Z : ProdCospan.{v, w}) :
    @MonoidalCategoryStruct.tensorHom ProdCospan _ prodCospanStruct X Y Z Z (eqToHom h) (𝟙 Z) =
      eqToHom (congrArg (fun T ↦ pcObj T Z) h) := by
  cases h; exact ProdCospan.hom_ext (id_tensorHom_id_cospan X.down Z.down)

private lemma prodCospanStruct_assoc_hom (X Y Z : ProdCospan.{v, w}) :
    (@MonoidalCategoryStruct.associator ProdCospan _ prodCospanStruct X Y Z).hom = eqToHom
      (show pcObj (pcObj X Y) Z = pcObj X (pcObj Y Z) from
        congrArg ProdCospan.of (Nat.add_assoc X.down Y.down Z.down)) := rfl

private lemma prodCospanStruct_leftUnitor_hom (X : ProdCospan.{v, w}) :
    (@MonoidalCategoryStruct.leftUnitor ProdCospan _ prodCospanStruct X).hom =
      eqToHom (show pcObj pcUnit X = X from congrArg ProdCospan.of (Nat.zero_add X.down)) := rfl

private lemma prodCospanStruct_rightUnitor_hom (X : ProdCospan.{v, w}) :
    (@MonoidalCategoryStruct.rightUnitor ProdCospan _ prodCospanStruct X).hom =
      eqToHom (show pcObj X pcUnit = X from congrArg ProdCospan.of (Nat.add_zero X.down)) := rfl

private lemma prodCospanStruct_tensorHom_down {X₁ Y₁ X₂ Y₂ : ProdCospan.{v, w}}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (@MonoidalCategoryStruct.tensorHom _ _ prodCospanStruct _ _ _ _ f g).down =
      cospanTensor f.down g.down := rfl

/-- `ProdCospan.{v, w}` is a monoidal category with `m ⊗ n = m + n` and `𝟙_ = 0`. -/
noncomputable instance instMonoidalCategoryProdCospan : MonoidalCategory ProdCospan.{v, w} :=
  @MonoidalCategory.ofTensorHom ProdCospan.{v, w} _ prodCospanStruct
    (fun X₁ X₂ ↦ ProdCospan.hom_ext (id_tensorHom_id_cospan X₁.down X₂.down))
    (fun _ {_ _} _ ↦ rfl) (fun {_ _} _ _ ↦ rfl)
    (fun f₁ f₂ g₁ g₂ ↦ ProdCospan.hom_ext (cospanTensor_comp f₁.down f₂.down g₁.down g₂.down))
    (fun f₁ f₂ f₃ ↦ ProdCospan.hom_ext (by
      rw [ProdCospan.comp_down, ProdCospan.comp_down, prodCospanStruct_assoc_hom,
        prodCospanStruct_assoc_hom, prodCospanStruct_tensorHom_down,
        prodCospanStruct_tensorHom_down, prodCospanStruct_tensorHom_down,
        prodCospanStruct_tensorHom_down, eqToHom_down, eqToHom_down]
      exact cospanTensor_assoc_naturality f₁.down f₂.down f₃.down))
    (fun f ↦ ProdCospan.hom_ext (by
      rw [ProdCospan.comp_down, ProdCospan.comp_down, prodCospanStruct_leftUnitor_hom,
        prodCospanStruct_leftUnitor_hom, prodCospanStruct_tensorHom_down, ProdCospan.id_down,
        eqToHom_down, eqToHom_down]; exact cospanTensor_leftUnitor_naturality f.down))
    (fun f ↦ ProdCospan.hom_ext (by
      rw [ProdCospan.comp_down, ProdCospan.comp_down, prodCospanStruct_rightUnitor_hom,
        prodCospanStruct_rightUnitor_hom, prodCospanStruct_tensorHom_down, ProdCospan.id_down,
        eqToHom_down, eqToHom_down]; exact cospanTensor_rightUnitor_naturality f.down))
    (fun _ _ _ _ ↦ by
      rw [prodCospanStruct_assoc_hom, prodCospanStruct_assoc_hom, prodCospanStruct_assoc_hom,
        prodCospanStruct_assoc_hom, prodCospanStruct_assoc_hom,
        prodCospanStruct_tensorHom_id_right, prodCospanStruct_tensorHom_id_left, eqToHom_trans,
        eqToHom_trans, eqToHom_trans])
    (fun _ _ ↦ by
      rw [prodCospanStruct_assoc_hom, prodCospanStruct_leftUnitor_hom,
        prodCospanStruct_rightUnitor_hom, prodCospanStruct_tensorHom_id_left,
        prodCospanStruct_tensorHom_id_right, eqToHom_trans])

namespace ProdCospan

@[simp] theorem tensorObj_eq (X Y : ProdCospan.{v, w}) :
    X ⊗ Y = ProdCospan.of (X.down + Y.down) := rfl

@[simp] theorem tensorUnit_eq : (𝟙_ ProdCospan.{v, w}) = ProdCospan.of 0 := rfl

theorem of_add (m n : ℕ) :
    ProdCospan.of.{v, w} m ⊗ ProdCospan.of.{v, w} n = ProdCospan.of.{v, w} (m + n) := rfl

@[simp] theorem tensorHom_down {X₁ Y₁ X₂ Y₂ : ProdCospan.{v, w}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).down = cospanTensor f.down g.down := rfl

@[simp] theorem whiskerLeft_down (X : ProdCospan.{v, w}) {Y Z : ProdCospan.{v, w}} (f : Y ⟶ Z) :
    (X ◁ f).down = cospanTensor (CospanHom.mk (idRep X.down)) f.down := rfl

@[simp] theorem whiskerRight_down {X Y : ProdCospan.{v, w}} (f : X ⟶ Y) (Z : ProdCospan.{v, w}) :
    (f ▷ Z).down = cospanTensor f.down (CospanHom.mk (idRep Z.down)) := rfl

@[simp] theorem associator_hom_eq (X Y Z : ProdCospan.{v, w}) :
    (α_ X Y Z).hom = eqToHom (congrArg ProdCospan.of (Nat.add_assoc X.down Y.down Z.down)) := rfl

@[simp] theorem associator_inv_eq (X Y Z : ProdCospan.{v, w}) :
    (α_ X Y Z).inv =
      eqToHom (congrArg ProdCospan.of (Nat.add_assoc X.down Y.down Z.down).symm) := rfl

@[simp] theorem leftUnitor_hom_eq (X : ProdCospan.{v, w}) :
    (λ_ X).hom = eqToHom (congrArg ProdCospan.of (Nat.zero_add X.down)) := rfl

@[simp] theorem leftUnitor_inv_eq (X : ProdCospan.{v, w}) :
    (λ_ X).inv = eqToHom (congrArg ProdCospan.of (Nat.zero_add X.down).symm) := rfl

@[simp] theorem rightUnitor_hom_eq (X : ProdCospan.{v, w}) :
    (ρ_ X).hom = eqToHom (congrArg ProdCospan.of (Nat.add_zero X.down)) := rfl

@[simp] theorem rightUnitor_inv_eq (X : ProdCospan.{v, w}) :
    (ρ_ X).inv = eqToHom (congrArg ProdCospan.of (Nat.add_zero X.down).symm) := rfl

end ProdCospan

end

end ProdCospanMonoidal

/-! ### 3. Braided Monoidal Structure -/

section ProdCospanBraided

private def braidFwdHom (m n : ℕ) : FreeGroup (Fin (m + n)) →* FreeGroup (Fin (n + m)) :=
  freeGroupAddElim
    ((MulAut.conj (leftGenProd n m)).toMonoidHom.comp (FreeGroup.map (Fin.natAdd n)))
    (FreeGroup.map (Fin.castAdd m))

private def braidBwdHom (m n : ℕ) : FreeGroup (Fin (m + n)) →* FreeGroup (Fin (n + m)) :=
  freeGroupAddElim (FreeGroup.map (Fin.natAdd n))
    ((MulAut.conj (rightGenProd n m)⁻¹).toMonoidHom.comp (FreeGroup.map (Fin.castAdd m)))

private lemma braidFwdHom_map_castAdd (m n : ℕ) (w : FreeGroup (Fin m)) :
    braidFwdHom m n (FreeGroup.map (Fin.castAdd n) w) =
      leftGenProd n m * FreeGroup.map (Fin.natAdd n) w * (leftGenProd n m)⁻¹ :=
  DFunLike.congr_fun (freeGroupAddElim_comp_castAdd _ _) w

private lemma braidFwdHom_map_natAdd (m n : ℕ) (w : FreeGroup (Fin n)) :
    braidFwdHom m n (FreeGroup.map (Fin.natAdd m) w) = FreeGroup.map (Fin.castAdd m) w :=
  DFunLike.congr_fun (freeGroupAddElim_comp_natAdd _ _) w

private lemma braidBwdHom_map_castAdd (m n : ℕ) (w : FreeGroup (Fin m)) :
    braidBwdHom m n (FreeGroup.map (Fin.castAdd n) w) = FreeGroup.map (Fin.natAdd n) w :=
  DFunLike.congr_fun (freeGroupAddElim_comp_castAdd _ _) w

private lemma braidBwdHom_map_natAdd (m n : ℕ) (w : FreeGroup (Fin n)) :
    braidBwdHom m n (FreeGroup.map (Fin.natAdd m) w) =
      (rightGenProd n m)⁻¹ * FreeGroup.map (Fin.castAdd m) w * rightGenProd n m := by
  rw [braidBwdHom, ← MonoidHom.comp_apply, freeGroupAddElim_comp_natAdd]; simp

private lemma braidBwdHom_comp_braidFwdHom (m n : ℕ) :
    (braidBwdHom n m).comp (braidFwdHom m n) = MonoidHom.id _ :=
  freeGroupAddElim_ext (MonoidHom.ext fun _ ↦ by
    simp [braidFwdHom_map_castAdd, leftGenProd_def, braidBwdHom_map_castAdd,
      braidBwdHom_map_natAdd, rightGenProd_def]; group)
    (MonoidHom.ext fun _ ↦ by simp [braidFwdHom_map_natAdd, braidBwdHom_map_castAdd])

private lemma braidFwdHom_comp_braidBwdHom (m n : ℕ) :
    (braidFwdHom n m).comp (braidBwdHom m n) = MonoidHom.id _ :=
  freeGroupAddElim_ext
    (MonoidHom.ext fun _ ↦ by simp [braidBwdHom_map_castAdd, braidFwdHom_map_natAdd])
    (MonoidHom.ext fun _ ↦ by simp [braidBwdHom_map_natAdd, rightGenProd_def,
      braidFwdHom_map_natAdd, braidFwdHom_map_castAdd, leftGenProd_def]; group)

/-- Free-group isomorphism implementing the inverse braiding `FreeGroup (Fin (m + n)) ≃* ...`. -/
def braidHom (m n : ℕ) : FreeGroup (Fin (m + n)) ≃* FreeGroup (Fin (n + m)) :=
  MonoidHom.toMulEquiv (braidFwdHom m n) (braidBwdHom n m)
    (braidBwdHom_comp_braidFwdHom m n) (braidFwdHom_comp_braidBwdHom n m)

@[simp] private lemma braidHom_apply (m n : ℕ) (w) : braidHom m n w = braidFwdHom m n w := rfl

@[simp] private lemma braidHom_symm_apply (m n : ℕ) (w) :
    (braidHom n m).symm w = braidBwdHom m n w := rfl

private lemma braidFwdHom_orderedGenProd (m n : ℕ) :
    braidFwdHom m n (orderedGenProd (m + n)) = orderedGenProd (n + m) := by
  rw [orderedGenProd_add, leftGenProd_def, rightGenProd_def, map_mul, braidFwdHom_map_castAdd,
    braidFwdHom_map_natAdd, orderedGenProd_add, leftGenProd_def, rightGenProd_def]; group

/-- Preservation of `orderedGenProd` under `(braidHom n m).symm`. -/
theorem braidBwdHom_orderedGenProd (m n : ℕ) :
    (braidHom n m).symm (orderedGenProd (m + n)) = orderedGenProd (n + m) := by
  change braidBwdHom m n (orderedGenProd (m + n)) = orderedGenProd (n + m)
  rw [orderedGenProd_add, leftGenProd_def, rightGenProd_def, map_mul, braidBwdHom_map_castAdd,
    braidBwdHom_map_natAdd, orderedGenProd_add, leftGenProd_def, rightGenProd_def]; group

/-- Preservation of `orderedGenProd` under `braidHom m n`. -/
theorem braidHom_orderedGenProd (m n : ℕ) :
    braidHom m n (orderedGenProd (m + n)) = orderedGenProd (n + m) :=
  braidFwdHom_orderedGenProd m n

/-- Boundary-preserving cospan representative of the positive braiding `m ⊗ n ⟶ n ⊗ m`. -/
@[expose] def braidInvRep (m n : ℕ) : CospanRep (m + n) (n + m) :=
  isoRep (braidHom n m).symm (braidBwdHom_orderedGenProd m n)

/-- Definitional equation for `braidInvRep`. -/
theorem braidInvRep_def (m n : ℕ) :
    braidInvRep m n = isoRep (braidHom n m).symm (braidBwdHom_orderedGenProd m n) := rfl

/-- Boundary-preserving cospan representative of the inverse braiding `m ⊗ n ⟶ n ⊗ m`. -/
@[expose] def braidRep (m n : ℕ) : CospanRep (m + n) (n + m) :=
  isoRep (braidHom m n) (braidHom_orderedGenProd m n)

/-- Definitional equation for `braidRep`. -/
theorem braidRep_def (m n : ℕ) :
    braidRep m n = isoRep (braidHom m n) (braidHom_orderedGenProd m n) := rfl

private noncomputable def swapConjEquiv {A B : Type} [Group A] [Group B] (a₀ : A) :
    (A ∗ B) ≃* (B ∗ A) :=
  MonoidHom.toMulEquiv
    (Coprod.lift Coprod.inr ((MulAut.conj (Coprod.inr a₀)⁻¹).toMonoidHom.comp Coprod.inl))
    (Coprod.lift ((MulAut.conj (Coprod.inl a₀)).toMonoidHom.comp Coprod.inr) Coprod.inl)
    (Coprod.hom_ext (by ext _; simp) (by ext _; simp; group))
    (Coprod.hom_ext (by ext _; simp; group) (by ext _; simp))

/-- Right naturality of the braiding cospan on `CospanHom`. -/
theorem cospanBraiding_naturality_right (m : ℕ) {n₁ n₂ : ℕ} (f : CospanHom n₁ n₂) :
    cospanComp (cospanTensor (CospanHom.mk (idRep m)) f) (CospanHom.mk (braidInvRep m n₂)) =
      cospanComp (CospanHom.mk (braidInvRep m n₁)) (cospanTensor f (CospanHom.mk (idRep m))) := by
  induction f using cospanInd with | _ c =>
  refine cospanComp_iso_comm (h₁ := braidBwdHom_orderedGenProd m n₁)
    (h₂ := braidBwdHom_orderedGenProd m n₂) ((tensorRepCoprodIso c (idRep m)).trans
      ((swapConjEquiv (mkBot (orderedGenProd m))).symm.trans (tensorRepCoprodIso (idRep m) c).symm))
    (freeGroupAddElim_ext (MonoidHom.ext fun _ ↦ ?_) (MonoidHom.ext fun _ ↦ ?_))
    (freeGroupAddElim_ext (MonoidHom.ext fun _ ↦ ?_) (MonoidHom.ext fun _ ↦ ?_))
  all_goals simp [swapConjEquiv, tensorRep_left_castAdd, tensorRep_left_natAdd,
    tensorRep_right_castAdd, tensorRep_right_natAdd, braidBwdHom_map_castAdd,
    braidBwdHom_map_natAdd, braidFwdHom_map_castAdd, braidFwdHom_map_natAdd,
    rightGenProd_def, leftGenProd_def]
  group

/-- Left naturality of the braiding cospan on `CospanHom`. -/
theorem cospanBraiding_naturality_left {m₁ m₂ : ℕ} (f : CospanHom m₁ m₂) (n : ℕ) :
    cospanComp (cospanTensor f (CospanHom.mk (idRep n))) (CospanHom.mk (braidInvRep m₂ n)) =
      cospanComp (CospanHom.mk (braidInvRep m₁ n)) (cospanTensor (CospanHom.mk (idRep n)) f) := by
  induction f using cospanInd with | _ c =>
  refine cospanComp_iso_comm (h₁ := braidBwdHom_orderedGenProd m₁ n)
    (h₂ := braidBwdHom_orderedGenProd m₂ n) ((tensorRepCoprodIso (idRep n) c).trans
      ((swapConjEquiv (c.left (orderedGenProd m₁))).symm.trans
        (tensorRepCoprodIso c (idRep n)).symm))
    (freeGroupAddElim_ext (MonoidHom.ext fun _ ↦ ?_) (MonoidHom.ext fun _ ↦ ?_))
    (freeGroupAddElim_ext (MonoidHom.ext fun _ ↦ ?_) (MonoidHom.ext fun _ ↦ ?_))
  all_goals simp [swapConjEquiv, tensorRep_left_castAdd, tensorRep_left_natAdd,
    tensorRep_right_castAdd, tensorRep_right_natAdd, braidBwdHom_map_castAdd,
    braidBwdHom_map_natAdd, braidFwdHom_map_castAdd, braidFwdHom_map_natAdd,
    rightGenProd_def, leftGenProd_def, c.boundary]
  group

private lemma braidHom_symm_map_castAdd (m n : ℕ) (w : FreeGroup (Fin m)) :
    (braidHom n m).symm (FreeGroup.map (Fin.castAdd n) w) = FreeGroup.map (Fin.natAdd n) w :=
  braidBwdHom_map_castAdd m n w

/-- Action of `(braidHom n m).symm` on a left-block generator `Fin.castAdd n i`. -/
theorem braidHom_symm_of_castAdd (m n : ℕ) (i : Fin m) :
    (braidHom n m).symm (FreeGroup.of (Fin.castAdd n i)) = FreeGroup.of (Fin.natAdd n i) :=
  braidHom_symm_map_castAdd m n (FreeGroup.of i)

/-- Action of `(braidHom n m).symm` on a right-block generator `Fin.natAdd m j`. -/
theorem braidHom_symm_of_natAdd (m n : ℕ) (j : Fin n) :
    (braidHom n m).symm (FreeGroup.of (Fin.natAdd m j)) =
      (rightGenProd n m)⁻¹ * FreeGroup.of (Fin.castAdd m j) * rightGenProd n m :=
  braidBwdHom_map_natAdd m n (FreeGroup.of j)

private lemma cospan_hexagon_forward (m n p : ℕ) :
    cospanComp (CospanHom.mk (castIsoRep (Nat.add_assoc m n p)))
        (cospanComp (CospanHom.mk (braidInvRep m (n + p)))
          (CospanHom.mk (castIsoRep (Nat.add_assoc n p m)))) =
      cospanComp (cospanTensor (CospanHom.mk (braidInvRep m n)) (CospanHom.mk (idRep p)))
        (cospanComp (CospanHom.mk (castIsoRep (Nat.add_assoc n m p)))
          (cospanTensor (CospanHom.mk (idRep n)) (CospanHom.mk (braidInvRep m p)))) := by
  dsimp only [braidInvRep]
  rw [cospanTensor_isoRep_isoRep _ _ _ rfl, cospanTensor_isoRep_isoRep _ rfl _ _,
    cospanComp_isoRep_isoRep, cospanComp_isoRep_isoRep, cospanComp_isoRep_isoRep,
    cospanComp_isoRep_isoRep]
  · rw [cospanHom_isoRep_eq_iff]
    refine MulEquiv.toMonoidHom_injective (freeGroupAddElim_ext
      (freeGroupAddElim_ext (FreeGroup.ext_hom _ _ fun _ ↦ ?_) (FreeGroup.ext_hom _ _ fun _ ↦ ?_))
      (FreeGroup.ext_hom _ _ fun _ ↦ ?_))
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply,
        FreeGroup.freeGroupCongr_apply, FreeGroup.map.of, finCongr_eq_cast, finCongr_assoc_ll,
        braidHom_symm_of_castAdd, finCongr_assoc_r, tensorMulEquiv_of_castAdd,
        tensorMulEquiv_of_natAdd, finCongr_assoc_lr]
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply,
        FreeGroup.freeGroupCongr_apply, FreeGroup.map.of, finCongr_eq_cast, finCongr_assoc_lr,
        braidHom_symm_of_natAdd, map_mul, map_inv, rightGenProd_def,
        freeGroup_map_finCongr12 (Nat.add_assoc n p m) (Fin.natAdd (n + p)) (Fin.natAdd n)
          (Fin.natAdd p) finCongr_assoc_r, finCongr_assoc_ll, tensorMulEquiv_of_castAdd,
        freeGroup_map_finCongr22 (Nat.add_assoc n m p) (Fin.castAdd p) (Fin.natAdd n)
          (Fin.natAdd n) (Fin.castAdd p) (fun _ ↦ rfl),
        tensorMulEquiv_natAdd, MulEquiv.refl_apply, braidHom_symm_map_castAdd]
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply,
        FreeGroup.freeGroupCongr_apply, FreeGroup.map.of, finCongr_eq_cast, finCongr_assoc_r,
        braidHom_symm_of_natAdd, map_mul, map_inv, rightGenProd_def,
        freeGroup_map_finCongr12 (Nat.add_assoc n p m) (Fin.natAdd (n + p)) (Fin.natAdd n)
          (Fin.natAdd p) finCongr_assoc_r,
        finCongr_assoc_lr, tensorMulEquiv_of_natAdd, MulEquiv.refl_apply]

private lemma cospan_hexagon_reverse (m n p : ℕ) :
    cospanComp (CospanHom.mk (castIsoRep (Nat.add_assoc m n p).symm))
        (cospanComp (CospanHom.mk (braidInvRep (m + n) p))
          (CospanHom.mk (castIsoRep (Nat.add_assoc p m n).symm))) =
      cospanComp (cospanTensor (CospanHom.mk (idRep m)) (CospanHom.mk (braidInvRep n p)))
        (cospanComp (CospanHom.mk (castIsoRep (Nat.add_assoc m p n).symm))
          (cospanTensor (CospanHom.mk (braidInvRep m p)) (CospanHom.mk (idRep n)))) := by
  dsimp only [braidInvRep]
  rw [cospanTensor_isoRep_isoRep _ rfl _ _, cospanTensor_isoRep_isoRep _ _ _ rfl,
    cospanComp_isoRep_isoRep, cospanComp_isoRep_isoRep, cospanComp_isoRep_isoRep,
    cospanComp_isoRep_isoRep]
  · rw [cospanHom_isoRep_eq_iff]
    refine MulEquiv.toMonoidHom_injective (freeGroupAddElim_ext (FreeGroup.ext_hom _ _ fun _ ↦ ?_)
      (freeGroupAddElim_ext (FreeGroup.ext_hom _ _ fun _ ↦ ?_) (FreeGroup.ext_hom _ _ fun _ ↦ ?_)))
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply,
        FreeGroup.freeGroupCongr_apply, FreeGroup.map.of, finCongr_eq_cast, finCongr_assoc_symm_l,
        braidHom_symm_of_castAdd, finCongr_assoc_symm_rl, tensorMulEquiv_of_castAdd,
        MulEquiv.refl_apply]
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply,
        FreeGroup.freeGroupCongr_apply, FreeGroup.map.of, finCongr_eq_cast, finCongr_assoc_symm_rl,
        braidHom_symm_of_castAdd, finCongr_assoc_symm_rr, tensorMulEquiv_of_natAdd,
        MulEquiv.refl_apply]
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply,
        FreeGroup.freeGroupCongr_apply, FreeGroup.map.of, finCongr_eq_cast,
        finCongr_assoc_symm_rr, braidHom_symm_of_natAdd, map_mul, map_inv, rightGenProd_def,
        orderedGenProd_add, leftGenProd_def,
        freeGroup_map_finCongr22 (Nat.add_assoc p m n).symm (Fin.natAdd p) (Fin.castAdd n)
          (Fin.castAdd n) (Fin.natAdd p) (fun _ ↦ rfl),
        freeGroup_map_finCongr21 (Nat.add_assoc p m n).symm (Fin.natAdd p) (Fin.natAdd m)
          (Fin.natAdd (p + m)) finCongr_assoc_symm_rr,
        finCongr_assoc_symm_l, tensorMulEquiv_of_natAdd,
        freeGroup_map_finCongr21 (Nat.add_assoc m p n).symm (Fin.natAdd m) (Fin.natAdd p)
          (Fin.natAdd (m + p)) finCongr_assoc_symm_rr,
        tensorMulEquiv_natAdd, MulEquiv.refl_apply, finCongr_assoc_symm_rl,
        tensorMulEquiv_of_castAdd]; group

section
universe v w

/-- `ProdCospan.{v, w}` is a braided monoidal category. -/
noncomputable instance instBraidedCategoryProdCospan : BraidedCategory ProdCospan.{v, w} where
  braiding X Y :=
    { hom := ProdCospan.repHom (braidInvRep X.down Y.down)
      inv := ProdCospan.repHom (braidRep Y.down X.down)
      hom_inv_id := ProdCospan.hom_ext (by
        change cospanComp (CospanHom.mk (braidInvRep _ _)) (CospanHom.mk (braidRep _ _)) =
          CospanHom.mk (idRep _)
        rw [braidInvRep, braidRep, cospanComp_isoRep_isoRep _ (braidBwdHom_orderedGenProd _ _) _
          (braidHom_orderedGenProd _ _), cospanHom_isoRep_eq_iff _ _ _ rfl]
        exact MulEquiv.symm_trans_self _)
      inv_hom_id := ProdCospan.hom_ext (by
        change cospanComp (CospanHom.mk (braidRep _ _)) (CospanHom.mk (braidInvRep _ _)) =
          CospanHom.mk (idRep _)
        rw [braidInvRep, braidRep, cospanComp_isoRep_isoRep _ (braidHom_orderedGenProd _ _) _
          (braidBwdHom_orderedGenProd _ _), cospanHom_isoRep_eq_iff _ _ _ rfl]
        exact MulEquiv.self_trans_symm _) }
  braiding_naturality_right X _ _ f := ProdCospan.hom_ext
    (cospanBraiding_naturality_right X.down f.down)
  braiding_naturality_left f Z := ProdCospan.hom_ext
    (cospanBraiding_naturality_left f.down Z.down)
  hexagon_forward X Y Z := ProdCospan.hom_ext (by
    rw [ProdCospan.comp_down, ProdCospan.comp_down, ProdCospan.comp_down, ProdCospan.comp_down,
      ProdCospan.whiskerRight_down, ProdCospan.whiskerLeft_down, ProdCospan.associator_hom_eq,
      ProdCospan.associator_hom_eq, ProdCospan.associator_hom_eq, eqToHom_down, eqToHom_down,
      eqToHom_down]; exact cospan_hexagon_forward X.down Y.down Z.down)
  hexagon_reverse X Y Z := ProdCospan.hom_ext (by
    rw [ProdCospan.comp_down, ProdCospan.comp_down, ProdCospan.comp_down, ProdCospan.comp_down,
      ProdCospan.whiskerRight_down, ProdCospan.whiskerLeft_down, ProdCospan.associator_inv_eq,
      ProdCospan.associator_inv_eq, ProdCospan.associator_inv_eq, eqToHom_down, eqToHom_down,
      eqToHom_down]; exact cospan_hexagon_reverse X.down Y.down Z.down)

namespace ProdCospan

@[simp] theorem braiding_hom_eq (X Y : ProdCospan.{v, w}) :
    (β_ X Y).hom = repHom (braidInvRep X.down Y.down) := rfl

@[simp] theorem braiding_inv_eq (X Y : ProdCospan.{v, w}) :
    (β_ X Y).inv = repHom (braidRep Y.down X.down) := rfl

end ProdCospan

end

end ProdCospanBraided

end Papers.arxiv_1701_00567
