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

public import Papers.arxiv_1701_00567.BraidingPowers
public import Papers.arxiv_1701_00567.EquationsInBraids
public import Papers.arxiv_1701_00567.RigidVMonoidal
public import Papers.arxiv_1701_00567.RotationBraidAction
public import TauCeti.KnotTheory.Burau.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Integer Rotations of $\mathcal{V}$-Monoidal Categories ($\mathcal{C}^{\mathrm{rot}}$)

Formalizes Section 2.4 of Morrison and Penneys (`arXiv:1701.00567v1`) under
standard Lean axioms. Section 2.7 duality ($\ast : \mathcal{C} \simeq \mathcal{C}^{\mathrm{rot}}$)
is formalized in `RotationDuality.lean`.

## Main declarations

- `Papers.arxiv_1701_00567.Rotate`, `Papers.arxiv_1701_00567.CRot`: integer rotation
  $\mathcal{V}$-categories (`EnrichedCategory V (Rotate V k l C)` for all `k, l : ℤ`, and
  `VMonoidalCategory V (Rotate V k k C)` for all `k : ℤ`), plus off-diagonal tensor
  associativity and unitality (`rotTensorHom_assoc`).
- `Papers.arxiv_1701_00567.RotateBraidedInterchange`,
  `Papers.arxiv_1701_00567.rotate_braidedInterchange_iff`: universal characterization of the
  braided interchange axiom for `Rotate V k l C` (`↔ k = l`) via `equationsInBraids` and
  `TauCeti.KnotTheory.burau`.

## Source correspondence

- `enriched.tex`, Section 2.4 (Rotation, lines 915–1071,
  `arXiv:1701.00567v1`).
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory
open TauCeti (BraidGroup)

namespace Papers.arxiv_1701_00567

universe w v u₁

section RotateEnriched

/-- The `(k, l)`-rotated enrichment type over `C` (Rotation, `enriched.tex:923-965`),
modifying `- ∘_C -` by $\beta^k$ and `- ⊗_C -` by $\beta^l$. -/
@[ext]
structure Rotate (_V : Type v) (k l : ℤ) (C : Type u₁) : Type u₁ where
  /-- Underlying object of `C`. -/
  «to» : C

/-- The canonical $\pi$-rotation $\mathcal{C}^{\mathrm{rot}}$ (`k = l = 1`,
`enriched.tex:1062-1065`). -/
abbrev CRot (V : Type v) (C : Type u₁) : Type u₁ := Rotate V 1 1 C

namespace Rotate

/-- Construct an object of `Rotate V k l C` from an object of `C`. -/
@[expose] def of (V : Type v) (k l : ℤ) {C : Type u₁} (x : C) : Rotate V k l C := ⟨x⟩

@[simp] theorem to_of (V : Type v) {k l : ℤ} {C : Type u₁} (x : C) :
    (Rotate.of V k l x).to = x := rfl
@[simp] theorem of_to (V : Type v) {k l : ℤ} {C : Type u₁} (x : Rotate V k l C) :
    Rotate.of V k l x.to = x := rfl

end Rotate

variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} [VMonoidalCategory V C]

private lemma even_of_decide_eq_true {k : ℤ} (h : decide (k % 2 = 0) = true) : Even k :=
  Int.even_iff.mpr (of_decide_eq_true h)

private lemma odd_of_decide_eq_false {k : ℤ} (h : decide (k % 2 = 0) = false) : Odd k :=
  Int.not_even_iff_odd.mp fun he ↦ by
    have ht : decide (k % 2 = 0) = true := decide_eq_true (Int.even_iff.mp he)
    rw [ht] at h; cases h

private def rotHomObjB (isEven : Bool) (a b : C) : V :=
  match isEven with
  | true => (a ⟶[V] b)
  | false => (b ⟶[V] a)

private def rotTensorObjB (isEven : Bool) (a b : C) : C :=
  match isEven with
  | true => vTensor V a b
  | false => vTensor V b a

/-- Hom-object in `Rotate V k l C`: `(a ⟶[V] b)` if `k` is even, `(b ⟶[V] a)` if `k` is odd. -/
def rotHomObj (k : ℤ) (a b : C) : V :=
  rotHomObjB V (decide (k % 2 = 0)) a b

/-- Tensor product of objects in `Rotate V k l C`: `vTensor V a b` if `l` is even,
`vTensor V b a` if `l` is odd. -/
def rotTensorObj (l : ℤ) (a b : C) : C :=
  rotTensorObjB V (decide (l % 2 = 0)) a b

theorem rotHomObj_even {k : ℤ} (hk : Even k) (a b : C) :
    rotHomObj V k a b = (a ⟶[V] b) := by
  dsimp only [rotHomObj]
  rw [decide_eq_true (Int.even_iff.mp hk)]; rfl

theorem rotHomObj_odd {k : ℤ} (hk : Odd k) (a b : C) :
    rotHomObj V k a b = (b ⟶[V] a) := by
  have hne : k % 2 ≠ 0 := by rw [Int.odd_iff.mp hk]; decide
  dsimp only [rotHomObj]
  rw [decide_eq_false hne]; rfl

theorem rotTensorObj_even {l : ℤ} (hl : Even l) (a b : C) :
    rotTensorObj V l a b = vTensor V a b := by
  dsimp only [rotTensorObj]
  rw [decide_eq_true (Int.even_iff.mp hl)]; rfl

theorem rotTensorObj_odd {l : ℤ} (hl : Odd l) (a b : C) :
    rotTensorObj V l a b = vTensor V b a := by
  have hne : l % 2 ≠ 0 := by rw [Int.odd_iff.mp hl]; decide
  dsimp only [rotTensorObj]
  rw [decide_eq_false hne]; rfl

private def rotIdB (bk : Bool) (a : C) : 𝟙_ V ⟶ rotHomObjB V bk a a :=
  match bk with
  | true => eId V a
  | false => eId V a

/-- Identity morphism `1_V ⟶ rotHomObj V k a a` in `Rotate V k l C`. -/
def rotId (k : ℤ) (a : C) : 𝟙_ V ⟶ rotHomObj V k a a :=
  rotIdB V (decide (k % 2 = 0)) a

theorem rotId_even {k : ℤ} (hk : Even k) (a : C) :
    rotId V k a = eId V a ≫ eqToHom (rotHomObj_even V hk a a).symm := by
  have aux : ∀ (b : Bool) (hb : b = true),
      rotIdB V b a = eId V a ≫
        eqToHom (congrArg (fun x ↦ rotHomObjB V x a a) hb.symm) :=
    fun b hb ↦ by subst hb; dsimp only [rotIdB, rotHomObjB]; simp
  refine (aux (decide (k % 2 = 0)) (decide_eq_true (Int.even_iff.mp hk))).trans ?_
  congr 2

theorem rotId_odd {k : ℤ} (hk : Odd k) (a : C) :
    rotId V k a = eId V a ≫ eqToHom (rotHomObj_odd V hk a a).symm := by
  have hne : k % 2 ≠ 0 := by rw [Int.odd_iff.mp hk]; decide
  have aux : ∀ (b : Bool) (hb : b = false),
      rotIdB V b a = eId V a ≫
        eqToHom (congrArg (fun x ↦ rotHomObjB V x a a) hb.symm) :=
    fun b hb ↦ by subst hb; dsimp only [rotIdB, rotHomObjB]; simp
  refine (aux (decide (k % 2 = 0)) (decide_eq_false hne)).trans ?_
  congr 2

private noncomputable def rotCompB (k : ℤ) :
    ∀ (bk : Bool) (_ : bk = decide (k % 2 = 0)) (a b c : C),
      rotHomObjB V bk a b ⊗ rotHomObjB V bk b c ⟶ rotHomObjB V bk a c
  | true, hk, a, b, c =>
      braidPow k (a ⟶[V] b) (b ⟶[V] c) ≫
        eqToHom (swapObj_even (even_of_decide_eq_true hk.symm) _ _) ≫ eComp V a b c
  | false, hk, a, b, c =>
      braidPow k (b ⟶[V] a) (c ⟶[V] b) ≫
        eqToHom (swapObj_odd (odd_of_decide_eq_false hk.symm) _ _) ≫ eComp V c b a

/-- Composition morphism in `Rotate V k l C`, precomposing `eComp` with `braidPow k`. -/
noncomputable def rotComp (k : ℤ) (a b c : C) :
    rotHomObj V k a b ⊗ rotHomObj V k b c ⟶ rotHomObj V k a c :=
  rotCompB V k (decide (k % 2 = 0)) rfl a b c

theorem rotComp_even {k : ℤ} (hk : Even k) (a b c : C) :
    rotComp V k a b c =
      eqToHom (congrArg₂ (· ⊗ ·) (rotHomObj_even V hk a b) (rotHomObj_even V hk b c)) ≫
        braidPow k (a ⟶[V] b) (b ⟶[V] c) ≫ eqToHom (swapObj_even hk _ _) ≫ eComp V a b c ≫
        eqToHom (rotHomObj_even V hk a c).symm := by
  have aux : ∀ (bk : Bool) (hk' : bk = decide (k % 2 = 0)), bk = true →
      ∀ (hL : rotHomObjB V bk a b ⊗ rotHomObjB V bk b c = (a ⟶[V] b) ⊗ (b ⟶[V] c))
        (hR : (a ⟶[V] c) = rotHomObjB V bk a c),
      rotCompB V k bk hk' a b c =
        eqToHom hL ≫ braidPow k (a ⟶[V] b) (b ⟶[V] c) ≫ eqToHom (swapObj_even hk _ _) ≫
          eComp V a b c ≫ eqToHom hR := by
    rintro bk hk' rfl hL hR
    dsimp only [rotCompB, rotHomObjB] at hL hR ⊢
    rw [Subsingleton.elim hL rfl, Subsingleton.elim hR rfl, eqToHom_refl, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  exact aux (decide (k % 2 = 0)) rfl (decide_eq_true (Int.even_iff.mp hk)) _ _

theorem rotComp_odd {k : ℤ} (hk : Odd k) (a b c : C) :
    rotComp V k a b c =
      eqToHom (congrArg₂ (· ⊗ ·) (rotHomObj_odd V hk a b) (rotHomObj_odd V hk b c)) ≫
        braidPow k (b ⟶[V] a) (c ⟶[V] b) ≫ eqToHom (swapObj_odd hk _ _) ≫ eComp V c b a ≫
        eqToHom (rotHomObj_odd V hk a c).symm := by
  have hne : k % 2 ≠ 0 := by rw [Int.odd_iff.mp hk]; decide
  have aux : ∀ (bk : Bool) (hk' : bk = decide (k % 2 = 0)), bk = false →
      ∀ (hL : rotHomObjB V bk a b ⊗ rotHomObjB V bk b c = (b ⟶[V] a) ⊗ (c ⟶[V] b))
        (hR : (c ⟶[V] a) = rotHomObjB V bk a c),
      rotCompB V k bk hk' a b c =
        eqToHom hL ≫ braidPow k (b ⟶[V] a) (c ⟶[V] b) ≫ eqToHom (swapObj_odd hk _ _) ≫
          eComp V c b a ≫ eqToHom hR := by
    rintro bk hk' rfl hL hR
    dsimp only [rotCompB, rotHomObjB] at hL hR ⊢
    rw [Subsingleton.elim hL rfl, Subsingleton.elim hR rfl, eqToHom_refl, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  exact aux (decide (k % 2 = 0)) rfl (decide_eq_false hne) _ _

private noncomputable def rotTensorHomB (k l : ℤ) :
    ∀ (bk bl : Bool) (_ : bk = decide (k % 2 = 0)) (_ : bl = decide (l % 2 = 0)) (a b c d : C),
      rotHomObjB V bk a c ⊗ rotHomObjB V bk b d ⟶
        rotHomObjB V bk (rotTensorObjB V bl a b) (rotTensorObjB V bl c d)
  | true, true, _, hl, a, b, c, d =>
      braidPow l (a ⟶[V] c) (b ⟶[V] d) ≫
        eqToHom (swapObj_even (even_of_decide_eq_true hl.symm) _ _) ≫ eTensorHom V a b c d
  | true, false, _, hl, a, b, c, d =>
      braidPow l (a ⟶[V] c) (b ⟶[V] d) ≫
        eqToHom (swapObj_odd (odd_of_decide_eq_false hl.symm) _ _) ≫ eTensorHom V b a d c
  | false, true, _, hl, a, b, c, d =>
      braidPow l (c ⟶[V] a) (d ⟶[V] b) ≫
        eqToHom (swapObj_even (even_of_decide_eq_true hl.symm) _ _) ≫ eTensorHom V c d a b
  | false, false, _, hl, a, b, c, d =>
      braidPow l (c ⟶[V] a) (d ⟶[V] b) ≫
        eqToHom (swapObj_odd (odd_of_decide_eq_false hl.symm) _ _) ≫ eTensorHom V d c b a

/-- Tensor product morphism on hom-objects in `Rotate V k l C`, precomposing `eTensorHom` with
`braidPow l`. -/
noncomputable def rotTensorHom (k l : ℤ) (a b c d : C) :
    rotHomObj V k a c ⊗ rotHomObj V k b d ⟶
      rotHomObj V k (rotTensorObj V l a b) (rotTensorObj V l c d) :=
  rotTensorHomB V k l (decide (k % 2 = 0)) (decide (l % 2 = 0)) rfl rfl a b c d

theorem rotTensorHom_even_even {k l : ℤ} (hk : Even k) (hl : Even l) (a b c d : C) :
    rotTensorHom V k l a b c d =
      eqToHom (congrArg₂ (· ⊗ ·) (rotHomObj_even V hk a c) (rotHomObj_even V hk b d)) ≫
        braidPow l (a ⟶[V] c) (b ⟶[V] d) ≫ eqToHom (swapObj_even hl _ _) ≫
        eTensorHom V a b c d ≫
        eqToHom ((rotHomObj_even V hk _ _).trans
          (congrArg₂ (EnrichedCategory.Hom) (rotTensorObj_even V hl a b)
            (rotTensorObj_even V hl c d))).symm := by
  have aux : ∀ (bk bl : Bool) (hk' : bk = decide (k % 2 = 0)) (hl' : bl = decide (l % 2 = 0)),
      bk = true → bl = true →
      ∀ (hL : rotHomObjB V bk a c ⊗ rotHomObjB V bk b d = (a ⟶[V] c) ⊗ (b ⟶[V] d))
        (hR : (vTensor V a b ⟶[V] vTensor V c d) =
          rotHomObjB V bk (rotTensorObjB V bl a b) (rotTensorObjB V bl c d)),
      rotTensorHomB V k l bk bl hk' hl' a b c d =
        eqToHom hL ≫ braidPow l (a ⟶[V] c) (b ⟶[V] d) ≫ eqToHom (swapObj_even hl _ _) ≫
          eTensorHom V a b c d ≫ eqToHom hR := by
    rintro bk bl hk' hl' rfl rfl hL hR
    dsimp only [rotTensorHomB, rotHomObjB, rotTensorObjB] at hL hR ⊢
    rw [Subsingleton.elim hL rfl, Subsingleton.elim hR rfl, eqToHom_refl, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  exact aux _ _ rfl rfl (decide_eq_true (Int.even_iff.mp hk))
    (decide_eq_true (Int.even_iff.mp hl)) _ _

theorem rotTensorHom_odd_odd {k l : ℤ} (hk : Odd k) (hl : Odd l) (a b c d : C) :
    rotTensorHom V k l a b c d =
      eqToHom (congrArg₂ (· ⊗ ·) (rotHomObj_odd V hk a c) (rotHomObj_odd V hk b d)) ≫
        braidPow l (c ⟶[V] a) (d ⟶[V] b) ≫ eqToHom (swapObj_odd hl _ _) ≫
        eTensorHom V d c b a ≫
        eqToHom ((rotHomObj_odd V hk _ _).trans
          (congrArg₂ (EnrichedCategory.Hom) (rotTensorObj_odd V hl c d)
            (rotTensorObj_odd V hl a b))).symm := by
  have hneK : k % 2 ≠ 0 := by rw [Int.odd_iff.mp hk]; decide
  have hneL : l % 2 ≠ 0 := by rw [Int.odd_iff.mp hl]; decide
  have aux : ∀ (bk bl : Bool) (hk' : bk = decide (k % 2 = 0)) (hl' : bl = decide (l % 2 = 0)),
      bk = false → bl = false →
      ∀ (hL : rotHomObjB V bk a c ⊗ rotHomObjB V bk b d = (c ⟶[V] a) ⊗ (d ⟶[V] b))
        (hR : (vTensor V d c ⟶[V] vTensor V b a) =
          rotHomObjB V bk (rotTensorObjB V bl a b) (rotTensorObjB V bl c d)),
      rotTensorHomB V k l bk bl hk' hl' a b c d =
        eqToHom hL ≫ braidPow l (c ⟶[V] a) (d ⟶[V] b) ≫ eqToHom (swapObj_odd hl _ _) ≫
          eTensorHom V d c b a ≫ eqToHom hR := by
    rintro bk bl hk' hl' rfl rfl hL hR
    dsimp only [rotTensorHomB, rotHomObjB, rotTensorObjB] at hL hR ⊢
    rw [Subsingleton.elim hL rfl, Subsingleton.elim hR rfl, eqToHom_refl, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  exact aux _ _ rfl rfl (decide_eq_false hneK) (decide_eq_false hneL) _ _

private lemma rotCompB_id_left (k : ℤ) (bk : Bool) (hk : bk = decide (k % 2 = 0)) (a b : C) :
    (λ_ (rotHomObjB V bk a b)).inv ≫ (rotIdB V bk a ▷ rotHomObjB V bk a b) ≫
      rotCompB V k bk hk a a b = 𝟙 (rotHomObjB V bk a b) := by
  cases bk
  · have hko := odd_of_decide_eq_false hk.symm
    dsimp only [rotHomObjB, rotIdB, rotCompB]
    slice_lhs 2 4 =>
      rw [← tensorHom_id, braidPow_natural_odd hko (eId V a) (𝟙 (b ⟶[V] a))]
    rw [id_tensorHom]
    slice_lhs 1 3 => rw [braidPow_tensorUnit_left_odd hko (b ⟶[V] a)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact e_comp_id V b a
  · have hke := even_of_decide_eq_true hk.symm
    dsimp only [rotHomObjB, rotIdB, rotCompB]
    slice_lhs 2 4 =>
      rw [← tensorHom_id, braidPow_natural_even hke (eId V a) (𝟙 (a ⟶[V] b))]
    rw [tensorHom_id]
    slice_lhs 1 3 => rw [braidPow_tensorUnit_left_even hke (a ⟶[V] b)]
    rw [Category.comp_id, Category.assoc]
    exact e_id_comp V a b

private lemma rotCompB_id_right (k : ℤ) (bk : Bool) (hk : bk = decide (k % 2 = 0)) (a b : C) :
    (ρ_ (rotHomObjB V bk a b)).inv ≫ (rotHomObjB V bk a b ◁ rotIdB V bk b) ≫
      rotCompB V k bk hk a b b = 𝟙 (rotHomObjB V bk a b) := by
  cases bk
  · have hko := odd_of_decide_eq_false hk.symm
    dsimp only [rotHomObjB, rotIdB, rotCompB]
    slice_lhs 2 4 =>
      rw [← id_tensorHom, braidPow_natural_odd hko (𝟙 (b ⟶[V] a)) (eId V b)]
    rw [tensorHom_id]
    slice_lhs 1 3 => rw [braidPow_tensorUnit_right_odd hko (b ⟶[V] a)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact e_id_comp V b a
  · have hke := even_of_decide_eq_true hk.symm
    dsimp only [rotHomObjB, rotIdB, rotCompB]
    slice_lhs 2 4 =>
      rw [← id_tensorHom, braidPow_natural_even hke (𝟙 (a ⟶[V] b)) (eId V b)]
    rw [id_tensorHom]
    slice_lhs 1 3 => rw [braidPow_tensorUnit_right_even hke (a ⟶[V] b)]
    rw [Category.comp_id, Category.assoc]
    exact e_comp_id V a b

private lemma rotCompB_assoc (k : ℤ) (bk : Bool) (hk : bk = decide (k % 2 = 0)) (a b c d : C) :
    (α_ (rotHomObjB V bk a b) (rotHomObjB V bk b c) (rotHomObjB V bk c d)).inv ≫
        (rotCompB V k bk hk a b c ▷ rotHomObjB V bk c d) ≫ rotCompB V k bk hk a c d =
      (rotHomObjB V bk a b ◁ rotCompB V k bk hk b c d) ≫ rotCompB V k bk hk a b d := by
  rw [Iso.inv_comp_eq]
  cases bk
  · have hko := odd_of_decide_eq_false hk.symm
    dsimp only [rotHomObjB, rotCompB]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    slice_lhs 3 5 =>
      rw [← tensorHom_id, braidPow_natural_odd hko (eComp V c b a) (𝟙 (d ⟶[V] c))]
    rw [id_tensorHom]
    slice_lhs 1 4 =>
      rw [← Category.assoc, ← comp_whiskerRight _ _ (d ⟶[V] c),
        braidPow_assoc_odd hko (b ⟶[V] a) (c ⟶[V] b) (d ⟶[V] c)]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    slice_rhs 4 6 =>
      rw [← id_tensorHom, braidPow_natural_odd hko (𝟙 (b ⟶[V] a)) (eComp V d c b)]
    rw [tensorHom_id]
    simp only [Category.assoc]
    congr 5
    exact (Iso.eq_inv_comp _).mp (e_assoc V d c b a).symm
  · have hke := even_of_decide_eq_true hk.symm
    dsimp only [rotHomObjB, rotCompB]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    slice_lhs 3 5 =>
      rw [← tensorHom_id, braidPow_natural_even hke (eComp V a b c) (𝟙 (c ⟶[V] d))]
    rw [tensorHom_id]
    slice_lhs 1 4 =>
      rw [← Category.assoc, ← comp_whiskerRight _ _ (c ⟶[V] d),
        braidPow_assoc_even hke (a ⟶[V] b) (b ⟶[V] c) (c ⟶[V] d)]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    slice_rhs 4 6 =>
      rw [← id_tensorHom, braidPow_natural_even hke (𝟙 (a ⟶[V] b)) (eComp V b c d)]
    rw [id_tensorHom]
    simp only [Category.assoc]
    congr 5
    exact e_assoc V a b c d

/-- The `V`-enriched category structure on `Rotate V k l C` for arbitrary `k, l : ℤ`. -/
noncomputable instance instEnrichedCategoryRotate (k l : ℤ) :
    EnrichedCategory V (Rotate V k l C) where
  Hom a b := rotHomObj V k a.to b.to
  id a := rotId V k a.to
  comp a b c := rotComp V k a.to b.to c.to
  id_comp a b := by exact rotCompB_id_left V k _ rfl a.to b.to
  comp_id a b := by exact rotCompB_id_right V k _ rfl a.to b.to
  assoc a b c d := by exact rotCompB_assoc V k _ rfl a.to b.to c.to d.to

namespace Rotate

theorem hom_def (k l : ℤ) (a b : Rotate V k l C) :
    (a ⟶[V] b) = rotHomObj V k a.to b.to := rfl

theorem eId_def (k l : ℤ) (a : Rotate V k l C) : eId V a = rotId V k a.to := rfl

theorem eComp_def (k l : ℤ) (a b c : Rotate V k l C) :
    eComp V a b c = rotComp V k a.to b.to c.to := rfl

end Rotate

private lemma rotTensorObjB_one_tensor (bl : Bool) (a : C) :
    rotTensorObjB V bl (vUnit V C) a = a := by
  cases bl <;> [exact tensor_vUnit V a; exact vUnit_tensor V a]

private lemma rotTensorObjB_tensor_one (bl : Bool) (a : C) :
    rotTensorObjB V bl a (vUnit V C) = a := by
  cases bl <;> [exact vUnit_tensor V a; exact tensor_vUnit V a]

private lemma rotTensorObjB_assoc (bl : Bool) (a b c : C) :
    rotTensorObjB V bl (rotTensorObjB V bl a b) c =
      rotTensorObjB V bl a (rotTensorObjB V bl b c) := by
  cases bl <;> dsimp only [rotTensorObjB] <;> simp [vTensor_assoc]

private lemma rotTensorObj_one_tensor (l : ℤ) (a : C) :
    rotTensorObj V l (vUnit V C) a = a :=
  rotTensorObjB_one_tensor V (decide (l % 2 = 0)) a

private lemma rotTensorObj_tensor_one (l : ℤ) (a : C) :
    rotTensorObj V l a (vUnit V C) = a :=
  rotTensorObjB_tensor_one V (decide (l % 2 = 0)) a

private lemma rotTensorObj_assoc (l : ℤ) (a b c : C) :
    rotTensorObj V l (rotTensorObj V l a b) c = rotTensorObj V l a (rotTensorObj V l b c) :=
  rotTensorObjB_assoc V (decide (l % 2 = 0)) a b c

private lemma rot_left_unitalityB (k l : ℤ) (bk bl : Bool)
    (_ : bk = decide (k % 2 = 0)) (hl : bl = decide (l % 2 = 0)) (a b : C) :
    (λ_ (rotHomObjB V bk a b)).inv ≫ (rotIdB V bk (vUnit V C) ▷ rotHomObjB V bk a b) ≫
      rotTensorHomB V k l bk bl ‹_› hl (vUnit V C) a (vUnit V C) b =
      eqToHom (by rw [rotTensorObjB_one_tensor, rotTensorObjB_one_tensor]) := by
  cases bk <;> cases bl
  · have hlo := odd_of_decide_eq_false hl.symm
    dsimp only [rotHomObjB, rotTensorObjB, rotIdB, rotTensorHomB]
    slice_lhs 2 4 =>
      rw [← tensorHom_id, braidPow_natural_odd hlo (eId V (vUnit V C)) (𝟙 (b ⟶[V] a))]
    rw [id_tensorHom]
    slice_lhs 1 3 => rw [braidPow_tensorUnit_left_odd hlo (b ⟶[V] a)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [e_right_unitality V b a]; rfl
  · have hle := even_of_decide_eq_true hl.symm
    dsimp only [rotHomObjB, rotTensorObjB, rotIdB, rotTensorHomB]
    slice_lhs 2 4 =>
      rw [← tensorHom_id, braidPow_natural_even hle (eId V (vUnit V C)) (𝟙 (b ⟶[V] a))]
    rw [tensorHom_id]
    slice_lhs 1 3 => rw [braidPow_tensorUnit_left_even hle (b ⟶[V] a)]
    rw [Category.comp_id, Category.assoc, e_left_unitality V b a]; rfl
  · have hlo := odd_of_decide_eq_false hl.symm
    dsimp only [rotHomObjB, rotTensorObjB, rotIdB, rotTensorHomB]
    slice_lhs 2 4 =>
      rw [← tensorHom_id, braidPow_natural_odd hlo (eId V (vUnit V C)) (𝟙 (a ⟶[V] b))]
    rw [id_tensorHom]
    slice_lhs 1 3 => rw [braidPow_tensorUnit_left_odd hlo (a ⟶[V] b)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [e_right_unitality V a b]; rfl
  · have hle := even_of_decide_eq_true hl.symm
    dsimp only [rotHomObjB, rotTensorObjB, rotIdB, rotTensorHomB]
    slice_lhs 2 4 =>
      rw [← tensorHom_id, braidPow_natural_even hle (eId V (vUnit V C)) (𝟙 (a ⟶[V] b))]
    rw [tensorHom_id]
    slice_lhs 1 3 => rw [braidPow_tensorUnit_left_even hle (a ⟶[V] b)]
    rw [Category.comp_id, Category.assoc, e_left_unitality V a b]; rfl

private lemma rot_right_unitalityB (k l : ℤ) (bk bl : Bool)
    (_ : bk = decide (k % 2 = 0)) (hl : bl = decide (l % 2 = 0)) (a b : C) :
    (ρ_ (rotHomObjB V bk a b)).inv ≫ (rotHomObjB V bk a b ◁ rotIdB V bk (vUnit V C)) ≫
      rotTensorHomB V k l bk bl ‹_› hl a (vUnit V C) b (vUnit V C) =
      eqToHom (by rw [rotTensorObjB_tensor_one, rotTensorObjB_tensor_one]) := by
  cases bk <;> cases bl
  · have hlo := odd_of_decide_eq_false hl.symm
    dsimp only [rotHomObjB, rotTensorObjB, rotIdB, rotTensorHomB]
    slice_lhs 2 4 =>
      rw [← id_tensorHom, braidPow_natural_odd hlo (𝟙 (b ⟶[V] a)) (eId V (vUnit V C))]
    rw [tensorHom_id]
    slice_lhs 1 3 => rw [braidPow_tensorUnit_right_odd hlo (b ⟶[V] a)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [e_left_unitality V b a]; rfl
  · have hle := even_of_decide_eq_true hl.symm
    dsimp only [rotHomObjB, rotTensorObjB, rotIdB, rotTensorHomB]
    slice_lhs 2 4 =>
      rw [← id_tensorHom, braidPow_natural_even hle (𝟙 (b ⟶[V] a)) (eId V (vUnit V C))]
    rw [id_tensorHom]
    slice_lhs 1 3 => rw [braidPow_tensorUnit_right_even hle (b ⟶[V] a)]
    rw [Category.comp_id, Category.assoc, e_right_unitality V b a]; rfl
  · have hlo := odd_of_decide_eq_false hl.symm
    dsimp only [rotHomObjB, rotTensorObjB, rotIdB, rotTensorHomB]
    slice_lhs 2 4 =>
      rw [← id_tensorHom, braidPow_natural_odd hlo (𝟙 (a ⟶[V] b)) (eId V (vUnit V C))]
    rw [tensorHom_id]
    slice_lhs 1 3 => rw [braidPow_tensorUnit_right_odd hlo (a ⟶[V] b)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [e_left_unitality V a b]; rfl
  · have hle := even_of_decide_eq_true hl.symm
    dsimp only [rotHomObjB, rotTensorObjB, rotIdB, rotTensorHomB]
    slice_lhs 2 4 =>
      rw [← id_tensorHom, braidPow_natural_even hle (𝟙 (a ⟶[V] b)) (eId V (vUnit V C))]
    rw [id_tensorHom]
    slice_lhs 1 3 => rw [braidPow_tensorUnit_right_even hle (a ⟶[V] b)]
    rw [Category.comp_id, Category.assoc, e_right_unitality V a b]; rfl

private lemma rot_tensor_idB (k l : ℤ) (bk bl : Bool)
    (_ : bk = decide (k % 2 = 0)) (hl : bl = decide (l % 2 = 0)) (a b : C) :
    (λ_ (𝟙_ V)).inv ≫ (rotIdB V bk a ⊗ₘ rotIdB V bk b) ≫
      rotTensorHomB V k l bk bl ‹_› hl a b a b =
      rotIdB V bk (rotTensorObjB V bl a b) := by
  cases bk <;> cases bl
  · have hlo := odd_of_decide_eq_false hl.symm
    dsimp only [rotHomObjB, rotTensorObjB, rotIdB, rotTensorHomB]
    slice_lhs 2 4 => rw [braidPow_natural_odd hlo (eId V a) (eId V b)]
    slice_lhs 1 3 => rw [braidPow_tensorUnit_left_odd hlo (𝟙_ V)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← unitors_inv_equal]
    exact e_tensor_id V b a
  · have hle := even_of_decide_eq_true hl.symm
    dsimp only [rotHomObjB, rotTensorObjB, rotIdB, rotTensorHomB]
    slice_lhs 2 4 => rw [braidPow_natural_even hle (eId V a) (eId V b)]
    slice_lhs 1 3 => rw [braidPow_tensorUnit_left_even hle (𝟙_ V)]
    rw [Category.comp_id, Category.assoc]; exact e_tensor_id V a b
  · have hlo := odd_of_decide_eq_false hl.symm
    dsimp only [rotHomObjB, rotTensorObjB, rotIdB, rotTensorHomB]
    slice_lhs 2 4 => rw [braidPow_natural_odd hlo (eId V a) (eId V b)]
    slice_lhs 1 3 => rw [braidPow_tensorUnit_left_odd hlo (𝟙_ V)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← unitors_inv_equal]
    exact e_tensor_id V b a
  · have hle := even_of_decide_eq_true hl.symm
    dsimp only [rotHomObjB, rotTensorObjB, rotIdB, rotTensorHomB]
    slice_lhs 2 4 => rw [braidPow_natural_even hle (eId V a) (eId V b)]
    slice_lhs 1 3 => rw [braidPow_tensorUnit_left_even hle (𝟙_ V)]
    rw [Category.comp_id, Category.assoc]; exact e_tensor_id V a b

private lemma rot_tensor_assoc_even_core (l : ℤ) (hl : Even l) (a b c d e f : C) :
    ((braidPow l (a ⟶[V] d) (b ⟶[V] e) ≫ eqToHom (swapObj_even hl _ _) ≫
        eTensorHom V a b d e) ▷ (c ⟶[V] f)) ≫
      braidPow l (vTensor V a b ⟶[V] vTensor V d e) (c ⟶[V] f) ≫
      eqToHom (swapObj_even hl _ _) ≫
      eTensorHom V (vTensor V a b) c (vTensor V d e) f ≫
      eHomCast V (vTensor_assoc V a b c) (vTensor_assoc V d e f) =
    (α_ (a ⟶[V] d) (b ⟶[V] e) (c ⟶[V] f)).hom ≫
      ((a ⟶[V] d) ◁ (braidPow l (b ⟶[V] e) (c ⟶[V] f) ≫ eqToHom (swapObj_even hl _ _) ≫
        eTensorHom V b c e f)) ≫
      braidPow l (a ⟶[V] d) (vTensor V b c ⟶[V] vTensor V e f) ≫
      eqToHom (swapObj_even hl _ _) ≫
      eTensorHom V a (vTensor V b c) d (vTensor V e f) := by
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  slice_lhs 3 5 =>
    rw [← tensorHom_id, braidPow_natural_even hl (eTensorHom V a b d e) (𝟙 (c ⟶[V] f))]
  rw [tensorHom_id]
  slice_lhs 1 4 =>
    rw [← Category.assoc, ← comp_whiskerRight _ _ (c ⟶[V] f),
      braidPow_assoc_even hl (a ⟶[V] d) (b ⟶[V] e) (c ⟶[V] f)]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  slice_rhs 4 6 =>
    rw [← id_tensorHom, braidPow_natural_even hl (𝟙 (a ⟶[V] d)) (eTensorHom V b c e f)]
  rw [id_tensorHom]
  simp only [Category.assoc]
  congr 5
  rw [Iso.inv_comp_eq]
  exact e_tensor_assoc_hom V a b c d e f

private lemma rot_tensor_assoc_odd_core (l : ℤ) (hl : Odd l) (a b c d e f : C) :
    ((braidPow l (a ⟶[V] d) (b ⟶[V] e) ≫ eqToHom (swapObj_odd hl _ _) ≫
        eTensorHom V b a e d) ▷ (c ⟶[V] f)) ≫
      braidPow l (vTensor V b a ⟶[V] vTensor V e d) (c ⟶[V] f) ≫
      eqToHom (swapObj_odd hl _ _) ≫
      eTensorHom V c (vTensor V b a) f (vTensor V e d) ≫
      eHomCast V (vTensor_assoc V c b a).symm (vTensor_assoc V f e d).symm =
    (α_ (a ⟶[V] d) (b ⟶[V] e) (c ⟶[V] f)).hom ≫
      ((a ⟶[V] d) ◁ (braidPow l (b ⟶[V] e) (c ⟶[V] f) ≫ eqToHom (swapObj_odd hl _ _) ≫
        eTensorHom V c b f e)) ≫
      braidPow l (a ⟶[V] d) (vTensor V c b ⟶[V] vTensor V f e) ≫
      eqToHom (swapObj_odd hl _ _) ≫
      eTensorHom V (vTensor V c b) a (vTensor V f e) d := by
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  slice_lhs 3 5 =>
    rw [← tensorHom_id, braidPow_natural_odd hl (eTensorHom V b a e d) (𝟙 (c ⟶[V] f))]
  rw [id_tensorHom]
  slice_lhs 1 4 =>
    rw [← Category.assoc, ← comp_whiskerRight _ _ (c ⟶[V] f),
      braidPow_assoc_odd hl (a ⟶[V] d) (b ⟶[V] e) (c ⟶[V] f)]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  slice_rhs 4 6 =>
    rw [← id_tensorHom, braidPow_natural_odd hl (𝟙 (a ⟶[V] d)) (eTensorHom V c b f e)]
  rw [tensorHom_id]
  simp only [Category.assoc]
  congr 5
  have hass := congrArg (· ≫ eHomCast V (vTensor_assoc V c b a).symm
    (vTensor_assoc V f e d).symm) (e_tensor_assoc_hom V c b a f e d)
  simp only [Category.assoc, eHomCast_trans, eHomCast_rfl, Category.comp_id] at hass
  exact hass.symm

private lemma rot_tensor_assocB (k l : ℤ) (bk bl : Bool)
    (_ : bk = decide (k % 2 = 0)) (hl : bl = decide (l % 2 = 0)) (a b c d e f : C) :
    (rotTensorHomB V k l bk bl ‹_› hl a b d e ▷ rotHomObjB V bk c f) ≫
        rotTensorHomB V k l bk bl ‹_› hl (rotTensorObjB V bl a b) c (rotTensorObjB V bl d e) f ≫
        eqToHom (by rw [rotTensorObjB_assoc, rotTensorObjB_assoc]) =
      (α_ (rotHomObjB V bk a d) (rotHomObjB V bk b e) (rotHomObjB V bk c f)).hom ≫
        (rotHomObjB V bk a d ◁ rotTensorHomB V k l bk bl ‹_› hl b c e f) ≫
        rotTensorHomB V k l bk bl ‹_› hl a (rotTensorObjB V bl b c) d (rotTensorObjB V bl e f) := by
  cases bk <;> cases bl <;> dsimp only [rotHomObjB, rotTensorObjB, rotTensorHomB] <;>
    simp only [Category.assoc]
  · exact rot_tensor_assoc_odd_core V l (odd_of_decide_eq_false hl.symm) d e f a b c
  · exact rot_tensor_assoc_even_core V l (even_of_decide_eq_true hl.symm) d e f a b c
  · exact rot_tensor_assoc_odd_core V l (odd_of_decide_eq_false hl.symm) a b c d e f
  · exact rot_tensor_assoc_even_core V l (even_of_decide_eq_true hl.symm) a b c d e f

private noncomputable def rotSlotX (a b c d e f : C) : Bool → Bool → (Fin 4 → V)
  | true, true => braidSlotObj V a b c d e f
  | true, false => braidSlotObj V d e f a b c
  | false, true => braidSlotObj V c b a f e d
  | false, false => braidSlotObj V f e d c b a

private lemma rotSlotVec_eq {k l : ℤ} {bk bl : Bool}
    (hk : bk = decide (k % 2 = 0)) (hl : bl = decide (l % 2 = 0)) (a b c d e f : C) :
    let X := rotSlotX V a b c d e f bk bl
    (fun i ↦ X ((BraidGroup.permHom 4 (rotLHS k l))⁻¹ i)) =
      ![rotHomObjB V bk a b, rotHomObjB V bk d e, rotHomObjB V bk b c, rotHomObjB V bk e f] := by
  have hp := permHom_rotLHS_eq k l
  cases bk <;> cases bl <;> dsimp only [rotSlotX]
  · have hko : k % 2 ≠ 0 := fun h ↦ by simp [h] at hk
    have hlo : l % 2 ≠ 0 := fun h ↦ by simp [h] at hl
    rw [hp, ite_eq_right hlo, ite_eq_right hko]
    ext i
    simp only [braidSlotObj_def, rotHomObjB, mul_inv_rev, Equiv.Perm.mul_apply,
      inv_eq_of_mul_eq_one_left permDelta2_sq,
      inv_eq_of_mul_eq_one_left (BraidGroup.transposition_mul_self 0),
      inv_eq_of_mul_eq_one_left (BraidGroup.transposition_mul_self 2),
      permDelta2_eval, trans0_eval, trans2_eval]
    fin_cases i <;> rfl
  · have hko : k % 2 ≠ 0 := fun h ↦ by simp [h] at hk
    have hle : l % 2 = 0 := of_decide_eq_true hl.symm
    rw [hp, ite_eq_left hle, ite_eq_right hko, one_mul]
    ext i
    simp only [braidSlotObj_def, rotHomObjB, inv_eq_of_mul_eq_one_left permDelta2_sq,
      permDelta2_eval]
    fin_cases i <;> rfl
  · have hke : k % 2 = 0 := of_decide_eq_true hk.symm
    have hlo : l % 2 ≠ 0 := fun h ↦ by simp [h] at hl
    rw [hp, ite_eq_right hlo, ite_eq_left hke, mul_one]
    ext i
    simp only [braidSlotObj_def, rotHomObjB, mul_inv_rev, Equiv.Perm.mul_apply,
      inv_eq_of_mul_eq_one_left (BraidGroup.transposition_mul_self 0),
      inv_eq_of_mul_eq_one_left (BraidGroup.transposition_mul_self 2),
      trans0_eval, trans2_eval]
    fin_cases i <;> rfl
  · have hke : k % 2 = 0 := of_decide_eq_true hk.symm
    have hle : l % 2 = 0 := of_decide_eq_true hl.symm
    rw [hp, ite_eq_left hle, ite_eq_left hke, mul_one, inv_one]
    ext i; simp only [braidSlotObj_def, rotHomObjB, Equiv.Perm.one_apply]

private noncomputable def rotSlotMid (a b c d e f : C) :
    ∀ (bk bl : Bool),
      obj4 (rotSlotX V a b c d e f bk bl) ⟶
        rotHomObjB V bk (rotTensorObjB V bl a d) (rotTensorObjB V bl c f)
  | true, true =>
      (eTensorHom V a d b e ⊗ₘ eTensorHom V b e c f) ≫
        eComp V (vTensor V a d) (vTensor V b e) (vTensor V c f)
  | true, false =>
      (eTensorHom V d a e b ⊗ₘ eTensorHom V e b f c) ≫
        eComp V (vTensor V d a) (vTensor V e b) (vTensor V f c)
  | false, true =>
      (eTensorHom V c f b e ⊗ₘ eTensorHom V b e a d) ≫
        eComp V (vTensor V c f) (vTensor V b e) (vTensor V a d)
  | false, false =>
      (eTensorHom V f c e b ⊗ₘ eTensorHom V e b d a) ≫
        eComp V (vTensor V f c) (vTensor V e b) (vTensor V d a)

private lemma braidLHS_rhs_congr' {k l : ℤ} {A B C' D Z U : V}
    {AB₀ CD₀ AB' CD' : V} (hAB : AB₀ = AB') (hCD : CD₀ = CD')
    (h1 h1' : U = (A ⊗ B) ⊗ (C' ⊗ D))
    (sAB : swapObj l A B = AB₀) (sAB' : swapObj l A B = AB')
    (sCD : swapObj l C' D = CD₀) (sCD' : swapObj l C' D = CD')
    (sK : swapObj k AB₀ CD₀ = Z) (sK' : swapObj k AB' CD' = Z) :
    eqToHom h1' ≫
        ((braidPow l A B ≫ eqToHom sAB') ⊗ₘ (braidPow l C' D ≫ eqToHom sCD')) ≫
        braidPow k AB' CD' ≫ eqToHom sK' =
      eqToHom h1 ≫
        ((braidPow l A B ≫ eqToHom sAB) ⊗ₘ (braidPow l C' D ≫ eqToHom sCD)) ≫
        braidPow k AB₀ CD₀ ≫ eqToHom sK := by
  subst hAB hCD
  rw [Subsingleton.elim h1' h1, Subsingleton.elim sAB' sAB, Subsingleton.elim sCD' sCD,
    Subsingleton.elim sK' sK]

private lemma braidRHS_rhs_congr' {k l : ℤ} {A B C' D Z U : V}
    {AC₀ BD₀ AC' BD' : V} (hAC : AC₀ = AC') (hBD : BD₀ = BD')
    (h1 h1' : U = (A ⊗ B) ⊗ (C' ⊗ D))
    (sAC : swapObj k A C' = AC₀) (sAC' : swapObj k A C' = AC')
    (sBD : swapObj k B D = BD₀) (sBD' : swapObj k B D = BD')
    (sL : swapObj l AC₀ BD₀ = Z) (sL' : swapObj l AC' BD' = Z) :
    eqToHom h1' ≫ tensorμ A B C' D ≫
        ((braidPow k A C' ≫ eqToHom sAC') ⊗ₘ (braidPow k B D ≫ eqToHom sBD')) ≫
        braidPow l AC' BD' ≫ eqToHom sL' =
      eqToHom h1 ≫ tensorμ A B C' D ≫
        ((braidPow k A C' ≫ eqToHom sAC) ⊗ₘ (braidPow k B D ≫ eqToHom sBD)) ≫
        braidPow l AC₀ BD₀ ≫ eqToHom sL := by
  subst hAC hBD
  rw [Subsingleton.elim h1' h1, Subsingleton.elim sAC' sAC, Subsingleton.elim sBD' sBD,
    Subsingleton.elim sL' sL]

omit [BraidedCategory V] in
private lemma obj4_vec' (A B C' D : V) :
    obj4 ![A, B, C', D] = (A ⊗ B) ⊗ (C' ⊗ D) := rfl

private lemma braidInputHom_rotLHS_eval_bool {k l : ℤ}
    (X : Fin 4 → V) (A B C' D : V)
    (hY : (fun i ↦ X ((BraidGroup.permHom 4 (rotLHS k l))⁻¹ i)) = ![A, B, C', D])
    {AB CD Z : V}
    (hAB : (if l % 2 = 0 then A ⊗ B else B ⊗ A) = AB)
    (hCD : (if l % 2 = 0 then C' ⊗ D else D ⊗ C') = CD)
    (hZ : obj4 X = Z)
    (sAB : swapObj l A B = AB) (sCD : swapObj l C' D = CD) (sK : swapObj k AB CD = Z) :
    braidInputHom V (rotLHS k l) X =
      eqToHom (by rw [hY, obj4_vec']) ≫
        (braidPow l A B ⊗ₘ braidPow l C' D) ≫ (eqToHom sAB ⊗ₘ eqToHom sCD) ≫
        braidPow k AB CD ≫ eqToHom sK ≫ eqToHom hZ.symm := by
  have hL := braidInputHom_rotLHS_eval V k l X A B C' D hY
  dsimp only at hL
  rw [hL]
  subst hZ
  simp only [eqToHom_refl, Category.comp_id, eqToHom_trans]
  rw [← (braidLHS_rhs_congr' V hAB hCD _ _ _ sAB _ sCD _ sK),
    ← tensorHom_comp_tensorHom_assoc]

private lemma braidInputHom_rotRHS_comp_tensorμ_bool {k l : ℤ}
    (X : Fin 4 → V) (A B C' D : V)
    (hY' : (fun i ↦ X ((BraidGroup.permHom 4 (rotRHS k l))⁻¹ i)) = ![A, B, C', D])
    {AC BD Z : V}
    (hAC : (if k % 2 = 0 then A ⊗ C' else C' ⊗ A) = AC)
    (hBD : (if k % 2 = 0 then B ⊗ D else D ⊗ B) = BD)
    (hZ : ((X 0 ⊗ X 2) ⊗ (X 1 ⊗ X 3)) = Z)
    (sAC : swapObj k A C' = AC) (sBD : swapObj k B D = BD) (sL : swapObj l AC BD = Z) :
    braidInputHom V (rotRHS k l) X ≫ eqToHom (obj4_apply X) ≫ tensorμ (X 0) (X 1) (X 2) (X 3) =
      eqToHom (by rw [hY', obj4_vec']) ≫
        tensorμ A B C' D ≫ (braidPow k A C' ⊗ₘ braidPow k B D) ≫
        (eqToHom sAC ⊗ₘ eqToHom sBD) ≫
        braidPow l AC BD ≫ eqToHom sL ≫ eqToHom hZ.symm := by
  have hR := braidInputHom_rotRHS_comp_tensorμ V k l X A B C' D hY'
  dsimp only at hR
  rw [hR]
  subst hZ
  simp only [eqToHom_refl, Category.comp_id, eqToHom_trans]
  rw [← (braidRHS_rhs_congr' V hAC hBD _ _ _ sAC _ sBD _ sL),
    ← tensorHom_comp_tensorHom_assoc]

private lemma comp_eqToHom_rfl_drop {V : Type v} [Category.{w} V]
    {A B : V} (f : A ⟶ B) {C' : V} (g : B ⟶ C') (h : B = B) :
    f ≫ eqToHom h ≫ g = f ≫ g := by
  rw [Subsingleton.elim h rfl, eqToHom_refl, Category.id_comp]

private lemma braidInputHom_rotRHS_eval_slot {k l : ℤ}
    (p q r s t u : C) (A B C' D : V)
    (hY' : (fun i ↦ braidSlotObj V p q r s t u
      ((BraidGroup.permHom 4 (rotRHS k l))⁻¹ i)) = ![A, B, C', D])
    {AC BD : V}
    (hAC : (if k % 2 = 0 then A ⊗ C' else C' ⊗ A) = AC)
    (hBD : (if k % 2 = 0 then B ⊗ D else D ⊗ B) = BD)
    (sAC : swapObj k A C' = AC) (sBD : swapObj k B D = BD)
    (sL : swapObj l AC BD = ((p ⟶[V] q) ⊗ (q ⟶[V] r)) ⊗ ((s ⟶[V] t) ⊗ (t ⟶[V] u))) :
    braidInputHom V (rotRHS k l) (braidSlotObj V p q r s t u) ≫
        ((eTensorHom V p s q t ⊗ₘ eTensorHom V q t r u) ≫
          eComp V (vTensor V p s) (vTensor V q t) (vTensor V r u)) =
      eqToHom (by rw [hY', obj4_vec']) ≫
        tensorμ A B C' D ≫ (braidPow k A C' ⊗ₘ braidPow k B D) ≫
        (eqToHom sAC ⊗ₘ eqToHom sBD) ≫
        braidPow l AC BD ≫ eqToHom sL ≫
        (eComp V p q r ⊗ₘ eComp V s t u) ≫ eTensorHom V p s r u := by
  let X := braidSlotObj V p q r s t u
  have hx0 : (p ⟶[V] q) = X 0 := by simp [X, braidSlotObj_def]
  have hx1 : (s ⟶[V] t) = X 1 := by simp [X, braidSlotObj_def]
  have hx2 : (q ⟶[V] r) = X 2 := by simp [X, braidSlotObj_def]
  have hx3 : (t ⟶[V] u) = X 3 := by simp [X, braidSlotObj_def]
  have hZ : ((X 0 ⊗ X 2) ⊗ (X 1 ⊗ X 3)) =
      ((p ⟶[V] q) ⊗ (q ⟶[V] r)) ⊗ ((s ⟶[V] t) ⊗ (t ⟶[V] u)) := by
    rw [← hx0, ← hx1, ← hx2, ← hx3]
  have hox : obj4 X = ((p ⟶[V] q) ⊗ (s ⟶[V] t)) ⊗ ((q ⟶[V] r) ⊗ (t ⟶[V] u)) := by
    dsimp only [X]; rw [braidSlotObj_def, obj4_vec']
  have hswap : ∀ {W : V} {x0 x1 x2 x3 : V} (h0 : (p ⟶[V] q) = x0) (h1 : (s ⟶[V] t) = x1)
      (h2 : (q ⟶[V] r) = x2) (h3 : (t ⟶[V] u) = x3)
      (ho' : obj4 X = (x0 ⊗ x1) ⊗ (x2 ⊗ x3))
      (hz : ((x0 ⊗ x2) ⊗ (x1 ⊗ x3)) =
        ((p ⟶[V] q) ⊗ (q ⟶[V] r)) ⊗ ((s ⟶[V] t) ⊗ (t ⟶[V] u)))
      (g : ((p ⟶[V] q) ⊗ (q ⟶[V] r)) ⊗ ((s ⟶[V] t) ⊗ (t ⟶[V] u)) ⟶ W),
      eqToHom ho' ≫ tensorμ x0 x1 x2 x3 ≫ eqToHom hz ≫ g =
        eqToHom hox ≫ tensorμ (p ⟶[V] q) (s ⟶[V] t) (q ⟶[V] r) (t ⟶[V] u) ≫ g := by
    rintro W x0 x1 x2 x3 rfl rfl rfl rfl ho' hz g
    rw [Subsingleton.elim ho' hox, Subsingleton.elim hz rfl, eqToHom_refl, Category.id_comp]
  have hR := braidInputHom_rotRHS_comp_tensorμ_bool V X A B C' D hY' hAC hBD hZ sAC sBD sL
  have h1 := congrArg (· ≫ eqToHom hZ ≫ (eComp V p q r ⊗ₘ eComp V s t u) ≫
    eTensorHom V p s r u) hR
  simp only [Category.assoc] at h1
  rw [eqToHom_trans_assoc hZ.symm hZ, eqToHom_refl, Category.id_comp] at h1
  have hL_eq := hswap hx0 hx1 hx2 hx3 (obj4_apply X) hZ
    ((eComp V p q r ⊗ₘ eComp V s t u) ≫ eTensorHom V p s r u)
  rw [hL_eq, ← e_braided_interchange V p q r s t u] at h1
  exact (comp_eqToHom_rfl_drop (braidInputHom V (rotRHS k l) (braidSlotObj V p q r s t u))
    ((eTensorHom V p s q t ⊗ₘ eTensorHom V q t r u) ≫
      eComp V (vTensor V p s) (vTensor V q t) (vTensor V r u)) hox).symm.trans h1

/-- Universal reduction of the `(k, l)`-rotation braided interchange equation to `rotLHS k l` and
`rotRHS k l` acting on `braidSlotObj`. -/
private theorem rot_interchange_word (k l : ℤ) (bk bl : Bool)
    (hk : bk = decide (k % 2 = 0)) (hl : bl = decide (l % 2 = 0)) (a b c d e f : C) :
    let X := rotSlotX V a b c d e f bk bl
    let mid := rotSlotMid V a b c d e f bk bl
    ((rotTensorHomB V k l bk bl hk hl a d b e ⊗ₘ rotTensorHomB V k l bk bl hk hl b e c f) ≫
        rotCompB V k bk hk (rotTensorObjB V bl a d) (rotTensorObjB V bl b e)
          (rotTensorObjB V bl c f) =
      tensorμ (rotHomObjB V bk a b) (rotHomObjB V bk d e)
          (rotHomObjB V bk b c) (rotHomObjB V bk e f) ≫
        (rotCompB V k bk hk a b c ⊗ₘ rotCompB V k bk hk d e f) ≫
        rotTensorHomB V k l bk bl hk hl a d c f) ↔
    (braidInputHom V (rotLHS k l) X ≫ mid =
      eqToHom (congrArg (fun p : Equiv.Perm (Fin 4) ↦ obj4 (fun i ↦ X (p⁻¹ i)))
          (permHom_rotLHS_eq_rotRHS k l)) ≫
        braidInputHom V (rotRHS k l) X ≫ mid) := by
  have eq_of_left_cast {U U' W : V} (hU : U' = U) {lhs rhs : U ⟶ W} {lhs' rhs' : U' ⟶ W}
      (h1 : eqToHom hU ≫ lhs = lhs') (h2 : eqToHom hU ≫ rhs = rhs') :
      (lhs = rhs) ↔ (lhs' = rhs') := by
    subst hU; simp only [eqToHom_refl, Category.id_comp] at h1 h2; rw [h1, h2]
  cases bk <;> cases bl
  · intro X mid
    dsimp only [X, mid, rotSlotX, rotSlotMid]
    let pEq := congrArg (fun p : Equiv.Perm (Fin 4) ↦
      obj4 (fun i ↦ braidSlotObj V f e d c b a (p⁻¹ i))) (permHom_rotLHS_eq_rotRHS k l)
    change _ ↔ (_ = eqToHom pEq ≫ _)
    have hY : (fun i ↦ braidSlotObj V f e d c b a ((BraidGroup.permHom 4 (rotLHS k l))⁻¹ i)) =
        ![b ⟶[V] a, e ⟶[V] d, c ⟶[V] b, f ⟶[V] e] := by
      simpa only [rotSlotX, rotHomObjB] using rotSlotVec_eq V hk hl a b c d e f
    have hY' : (fun i ↦ braidSlotObj V f e d c b a
        ((BraidGroup.permHom 4 (rotRHS k l))⁻¹ i)) =
        ![b ⟶[V] a, e ⟶[V] d, c ⟶[V] b, f ⟶[V] e] := by
      rw [← permHom_rotLHS_eq_rotRHS k l]; exact hY
    have hDom : obj4 (fun i ↦ braidSlotObj V f e d c b a
        ((BraidGroup.permHom 4 (rotLHS k l))⁻¹ i)) =
        ((b ⟶[V] a) ⊗ (e ⟶[V] d)) ⊗ ((c ⟶[V] b) ⊗ (f ⟶[V] e)) := by
      rw [hY, obj4_vec']
    have hko := odd_of_decide_eq_false hk.symm
    have hlo := odd_of_decide_eq_false hl.symm
    have hkm : k % 2 ≠ 0 := by rw [Int.odd_iff.mp hko]; decide
    have hlm : l % 2 ≠ 0 := by rw [Int.odd_iff.mp hlo]; decide
    refine eq_of_left_cast hDom ?_ ?_
    · have hL := braidInputHom_rotLHS_eval_bool V (braidSlotObj V f e d c b a)
        (b ⟶[V] a) (e ⟶[V] d) (c ⟶[V] b) (f ⟶[V] e) hY
        (ite_eq_right hlm) (ite_eq_right hlm) rfl
        (swapObj_odd hlo _ _) (swapObj_odd hlo _ _)
        (swapObj_odd hko ((e ⟶[V] d) ⊗ (b ⟶[V] a)) ((f ⟶[V] e) ⊗ (c ⟶[V] b)))
      have hLHS :
          (rotTensorHomB V k l false false hk hl a d b e ⊗ₘ
            rotTensorHomB V k l false false hk hl b e c f) ≫
            rotCompB V k false hk (rotTensorObjB V false a d) (rotTensorObjB V false b e)
              (rotTensorObjB V false c f) =
          (braidPow l (b ⟶[V] a) (e ⟶[V] d) ⊗ₘ braidPow l (c ⟶[V] b) (f ⟶[V] e)) ≫
            (eqToHom (swapObj_odd hlo _ _) ⊗ₘ eqToHom (swapObj_odd hlo _ _)) ≫
            braidPow k ((e ⟶[V] d) ⊗ (b ⟶[V] a)) ((f ⟶[V] e) ⊗ (c ⟶[V] b)) ≫
            eqToHom (swapObj_odd hko _ _) ≫
            (eTensorHom V f c e b ⊗ₘ eTensorHom V e b d a) ≫
            eComp V (vTensor V f c) (vTensor V e b) (vTensor V d a) := by
        dsimp only [rotTensorHomB, rotTensorObjB, rotCompB, rotHomObjB]
        rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc]
        slice_lhs 3 5 =>
          rw [braidPow_natural_odd hko (eTensorHom V e b d a) (eTensorHom V f c e b)]
        simp only [Category.assoc]
      rw [hLHS, hL]
      simp only [Category.assoc, eqToHom_refl, Category.comp_id]
      congr 2
    · have hm0 := braidInputHom_rotRHS_eval_slot V f e d c b a
        (b ⟶[V] a) (e ⟶[V] d) (c ⟶[V] b) (f ⟶[V] e) hY'
        (ite_eq_right hkm) (ite_eq_right hkm)
        (swapObj_odd hko _ _) (swapObj_odd hko _ _)
        (swapObj_odd hlo ((c ⟶[V] b) ⊗ (b ⟶[V] a)) ((f ⟶[V] e) ⊗ (e ⟶[V] d)))
      have hm := congrArg (eqToHom pEq ≫ ·) hm0
      have hLHS2 :
          tensorμ (rotHomObjB V false a b) (rotHomObjB V false d e)
              (rotHomObjB V false b c) (rotHomObjB V false e f) ≫
            (rotCompB V k false hk a b c ⊗ₘ rotCompB V k false hk d e f) ≫
            rotTensorHomB V k l false false hk hl a d c f =
          tensorμ (b ⟶[V] a) (e ⟶[V] d) (c ⟶[V] b) (f ⟶[V] e) ≫
            (braidPow k (b ⟶[V] a) (c ⟶[V] b) ⊗ₘ braidPow k (e ⟶[V] d) (f ⟶[V] e)) ≫
            (eqToHom (swapObj_odd hko _ _) ⊗ₘ eqToHom (swapObj_odd hko _ _)) ≫
            braidPow l ((c ⟶[V] b) ⊗ (b ⟶[V] a)) ((f ⟶[V] e) ⊗ (e ⟶[V] d)) ≫
            eqToHom (swapObj_odd hlo _ _) ≫
            (eComp V f e d ⊗ₘ eComp V c b a) ≫ eTensorHom V f c d a := by
        dsimp only [rotTensorHomB, rotTensorObjB, rotCompB, rotHomObjB]
        rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc]
        slice_lhs 4 6 => rw [braidPow_natural_odd hlo (eComp V c b a) (eComp V f e d)]
        simp only [Category.assoc]
      rw [hLHS2]
      dsimp only [rotHomObjB, rotTensorObjB]
      refine Eq.trans ?_ hm.symm
      rw [← Category.assoc (eqToHom pEq), eqToHom_trans]
  · intro X mid
    dsimp only [X, mid, rotSlotX, rotSlotMid]
    let pEq := congrArg (fun p : Equiv.Perm (Fin 4) ↦
      obj4 (fun i ↦ braidSlotObj V c b a f e d (p⁻¹ i))) (permHom_rotLHS_eq_rotRHS k l)
    change _ ↔ (_ = eqToHom pEq ≫ _)
    have hY : (fun i ↦ braidSlotObj V c b a f e d ((BraidGroup.permHom 4 (rotLHS k l))⁻¹ i)) =
        ![b ⟶[V] a, e ⟶[V] d, c ⟶[V] b, f ⟶[V] e] := by
      simpa only [rotSlotX, rotHomObjB] using rotSlotVec_eq V hk hl a b c d e f
    have hY' : (fun i ↦ braidSlotObj V c b a f e d
        ((BraidGroup.permHom 4 (rotRHS k l))⁻¹ i)) =
        ![b ⟶[V] a, e ⟶[V] d, c ⟶[V] b, f ⟶[V] e] := by
      rw [← permHom_rotLHS_eq_rotRHS k l]; exact hY
    have hDom : obj4 (fun i ↦ braidSlotObj V c b a f e d
        ((BraidGroup.permHom 4 (rotLHS k l))⁻¹ i)) =
        ((b ⟶[V] a) ⊗ (e ⟶[V] d)) ⊗ ((c ⟶[V] b) ⊗ (f ⟶[V] e)) := by
      rw [hY, obj4_vec']
    have hko := odd_of_decide_eq_false hk.symm
    have hle := even_of_decide_eq_true hl.symm
    have hkm : k % 2 ≠ 0 := by rw [Int.odd_iff.mp hko]; decide
    have hlm : l % 2 = 0 := Int.even_iff.mp hle
    refine eq_of_left_cast hDom ?_ ?_
    · have hL := braidInputHom_rotLHS_eval_bool V (braidSlotObj V c b a f e d)
        (b ⟶[V] a) (e ⟶[V] d) (c ⟶[V] b) (f ⟶[V] e) hY
        (ite_eq_left hlm) (ite_eq_left hlm) rfl
        (swapObj_even hle _ _) (swapObj_even hle _ _)
        (swapObj_odd hko ((b ⟶[V] a) ⊗ (e ⟶[V] d)) ((c ⟶[V] b) ⊗ (f ⟶[V] e)))
      have hLHS :
          (rotTensorHomB V k l false true hk hl a d b e ⊗ₘ
            rotTensorHomB V k l false true hk hl b e c f) ≫
            rotCompB V k false hk (rotTensorObjB V true a d) (rotTensorObjB V true b e)
              (rotTensorObjB V true c f) =
          (braidPow l (b ⟶[V] a) (e ⟶[V] d) ⊗ₘ braidPow l (c ⟶[V] b) (f ⟶[V] e)) ≫
            (eqToHom (swapObj_even hle _ _) ⊗ₘ eqToHom (swapObj_even hle _ _)) ≫
            braidPow k ((b ⟶[V] a) ⊗ (e ⟶[V] d)) ((c ⟶[V] b) ⊗ (f ⟶[V] e)) ≫
            eqToHom (swapObj_odd hko _ _) ≫
            (eTensorHom V c f b e ⊗ₘ eTensorHom V b e a d) ≫
            eComp V (vTensor V c f) (vTensor V b e) (vTensor V a d) := by
        dsimp only [rotTensorHomB, rotTensorObjB, rotCompB, rotHomObjB]
        rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc]
        slice_lhs 3 5 =>
          rw [braidPow_natural_odd hko (eTensorHom V b e a d) (eTensorHom V c f b e)]
        simp only [Category.assoc]
      rw [hLHS, hL]
      simp only [Category.assoc, eqToHom_refl, Category.comp_id]
      congr 2
    · have hm0 := braidInputHom_rotRHS_eval_slot V c b a f e d
        (b ⟶[V] a) (e ⟶[V] d) (c ⟶[V] b) (f ⟶[V] e) hY'
        (ite_eq_right hkm) (ite_eq_right hkm)
        (swapObj_odd hko _ _) (swapObj_odd hko _ _)
        (swapObj_even hle ((c ⟶[V] b) ⊗ (b ⟶[V] a)) ((f ⟶[V] e) ⊗ (e ⟶[V] d)))
      have hm := congrArg (eqToHom pEq ≫ ·) hm0
      have hLHS2 :
          tensorμ (rotHomObjB V false a b) (rotHomObjB V false d e)
              (rotHomObjB V false b c) (rotHomObjB V false e f) ≫
            (rotCompB V k false hk a b c ⊗ₘ rotCompB V k false hk d e f) ≫
            rotTensorHomB V k l false true hk hl a d c f =
          tensorμ (b ⟶[V] a) (e ⟶[V] d) (c ⟶[V] b) (f ⟶[V] e) ≫
            (braidPow k (b ⟶[V] a) (c ⟶[V] b) ⊗ₘ braidPow k (e ⟶[V] d) (f ⟶[V] e)) ≫
            (eqToHom (swapObj_odd hko _ _) ⊗ₘ eqToHom (swapObj_odd hko _ _)) ≫
            braidPow l ((c ⟶[V] b) ⊗ (b ⟶[V] a)) ((f ⟶[V] e) ⊗ (e ⟶[V] d)) ≫
            eqToHom (swapObj_even hle _ _) ≫
            (eComp V c b a ⊗ₘ eComp V f e d) ≫ eTensorHom V c f a d := by
        dsimp only [rotTensorHomB, rotTensorObjB, rotCompB, rotHomObjB]
        rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc]
        slice_lhs 4 6 => rw [braidPow_natural_even hle (eComp V c b a) (eComp V f e d)]
        simp only [Category.assoc]
      rw [hLHS2]
      dsimp only [rotHomObjB, rotTensorObjB]
      refine Eq.trans ?_ hm.symm
      rw [← Category.assoc (eqToHom pEq), eqToHom_trans]
  · intro X mid
    dsimp only [X, mid, rotSlotX, rotSlotMid]
    let pEq := congrArg (fun p : Equiv.Perm (Fin 4) ↦
      obj4 (fun i ↦ braidSlotObj V d e f a b c (p⁻¹ i))) (permHom_rotLHS_eq_rotRHS k l)
    change _ ↔ (_ = eqToHom pEq ≫ _)
    have hY : (fun i ↦ braidSlotObj V d e f a b c ((BraidGroup.permHom 4 (rotLHS k l))⁻¹ i)) =
        ![a ⟶[V] b, d ⟶[V] e, b ⟶[V] c, e ⟶[V] f] := by
      simpa only [rotSlotX, rotHomObjB] using rotSlotVec_eq V hk hl a b c d e f
    have hY' : (fun i ↦ braidSlotObj V d e f a b c
        ((BraidGroup.permHom 4 (rotRHS k l))⁻¹ i)) =
        ![a ⟶[V] b, d ⟶[V] e, b ⟶[V] c, e ⟶[V] f] := by
      rw [← permHom_rotLHS_eq_rotRHS k l]; exact hY
    have hDom : obj4 (fun i ↦ braidSlotObj V d e f a b c
        ((BraidGroup.permHom 4 (rotLHS k l))⁻¹ i)) =
        ((a ⟶[V] b) ⊗ (d ⟶[V] e)) ⊗ ((b ⟶[V] c) ⊗ (e ⟶[V] f)) := by
      rw [hY, obj4_vec']
    have hke := even_of_decide_eq_true hk.symm
    have hlo := odd_of_decide_eq_false hl.symm
    have hkm : k % 2 = 0 := Int.even_iff.mp hke
    have hlm : l % 2 ≠ 0 := by rw [Int.odd_iff.mp hlo]; decide
    refine eq_of_left_cast hDom ?_ ?_
    · have hL := braidInputHom_rotLHS_eval_bool V (braidSlotObj V d e f a b c)
        (a ⟶[V] b) (d ⟶[V] e) (b ⟶[V] c) (e ⟶[V] f) hY
        (ite_eq_right hlm) (ite_eq_right hlm) rfl
        (swapObj_odd hlo _ _) (swapObj_odd hlo _ _)
        (swapObj_even hke ((d ⟶[V] e) ⊗ (a ⟶[V] b)) ((e ⟶[V] f) ⊗ (b ⟶[V] c)))
      have hLHS :
          (rotTensorHomB V k l true false hk hl a d b e ⊗ₘ
            rotTensorHomB V k l true false hk hl b e c f) ≫
            rotCompB V k true hk (rotTensorObjB V false a d) (rotTensorObjB V false b e)
              (rotTensorObjB V false c f) =
          (braidPow l (a ⟶[V] b) (d ⟶[V] e) ⊗ₘ braidPow l (b ⟶[V] c) (e ⟶[V] f)) ≫
            (eqToHom (swapObj_odd hlo _ _) ⊗ₘ eqToHom (swapObj_odd hlo _ _)) ≫
            braidPow k ((d ⟶[V] e) ⊗ (a ⟶[V] b)) ((e ⟶[V] f) ⊗ (b ⟶[V] c)) ≫
            eqToHom (swapObj_even hke _ _) ≫
            (eTensorHom V d a e b ⊗ₘ eTensorHom V e b f c) ≫
            eComp V (vTensor V d a) (vTensor V e b) (vTensor V f c) := by
        dsimp only [rotTensorHomB, rotTensorObjB, rotCompB, rotHomObjB]
        rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc]
        slice_lhs 3 5 =>
          rw [braidPow_natural_even hke (eTensorHom V d a e b) (eTensorHom V e b f c)]
        simp only [Category.assoc]
      rw [hLHS, hL]
      simp only [Category.assoc, eqToHom_refl, Category.comp_id]
      congr 2
    · have hm0 := braidInputHom_rotRHS_eval_slot V d e f a b c
        (a ⟶[V] b) (d ⟶[V] e) (b ⟶[V] c) (e ⟶[V] f) hY'
        (ite_eq_left hkm) (ite_eq_left hkm)
        (swapObj_even hke _ _) (swapObj_even hke _ _)
        (swapObj_odd hlo ((a ⟶[V] b) ⊗ (b ⟶[V] c)) ((d ⟶[V] e) ⊗ (e ⟶[V] f)))
      have hm := congrArg (eqToHom pEq ≫ ·) hm0
      have hLHS2 :
          tensorμ (rotHomObjB V true a b) (rotHomObjB V true d e)
              (rotHomObjB V true b c) (rotHomObjB V true e f) ≫
            (rotCompB V k true hk a b c ⊗ₘ rotCompB V k true hk d e f) ≫
            rotTensorHomB V k l true false hk hl a d c f =
          tensorμ (a ⟶[V] b) (d ⟶[V] e) (b ⟶[V] c) (e ⟶[V] f) ≫
            (braidPow k (a ⟶[V] b) (b ⟶[V] c) ⊗ₘ braidPow k (d ⟶[V] e) (e ⟶[V] f)) ≫
            (eqToHom (swapObj_even hke _ _) ⊗ₘ eqToHom (swapObj_even hke _ _)) ≫
            braidPow l ((a ⟶[V] b) ⊗ (b ⟶[V] c)) ((d ⟶[V] e) ⊗ (e ⟶[V] f)) ≫
            eqToHom (swapObj_odd hlo _ _) ≫
            (eComp V d e f ⊗ₘ eComp V a b c) ≫ eTensorHom V d a f c := by
        dsimp only [rotTensorHomB, rotTensorObjB, rotCompB, rotHomObjB]
        rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc]
        slice_lhs 4 6 => rw [braidPow_natural_odd hlo (eComp V a b c) (eComp V d e f)]
        simp only [Category.assoc]
      rw [hLHS2]
      dsimp only [rotHomObjB, rotTensorObjB]
      refine Eq.trans ?_ hm.symm
      rw [← Category.assoc (eqToHom pEq), eqToHom_trans]
  · intro X mid
    dsimp only [X, mid, rotSlotX, rotSlotMid]
    let pEq := congrArg (fun p : Equiv.Perm (Fin 4) ↦
      obj4 (fun i ↦ braidSlotObj V a b c d e f (p⁻¹ i))) (permHom_rotLHS_eq_rotRHS k l)
    change _ ↔ (_ = eqToHom pEq ≫ _)
    have hY : (fun i ↦ braidSlotObj V a b c d e f ((BraidGroup.permHom 4 (rotLHS k l))⁻¹ i)) =
        ![a ⟶[V] b, d ⟶[V] e, b ⟶[V] c, e ⟶[V] f] := by
      simpa only [rotSlotX, rotHomObjB] using rotSlotVec_eq V hk hl a b c d e f
    have hY' : (fun i ↦ braidSlotObj V a b c d e f
        ((BraidGroup.permHom 4 (rotRHS k l))⁻¹ i)) =
        ![a ⟶[V] b, d ⟶[V] e, b ⟶[V] c, e ⟶[V] f] := by
      rw [← permHom_rotLHS_eq_rotRHS k l]; exact hY
    have hDom : obj4 (fun i ↦ braidSlotObj V a b c d e f
        ((BraidGroup.permHom 4 (rotLHS k l))⁻¹ i)) =
        ((a ⟶[V] b) ⊗ (d ⟶[V] e)) ⊗ ((b ⟶[V] c) ⊗ (e ⟶[V] f)) := by
      rw [hY, obj4_vec']
    have hke := even_of_decide_eq_true hk.symm
    have hle := even_of_decide_eq_true hl.symm
    have hkm : k % 2 = 0 := Int.even_iff.mp hke
    have hlm : l % 2 = 0 := Int.even_iff.mp hle
    refine eq_of_left_cast hDom ?_ ?_
    · have hL := braidInputHom_rotLHS_eval_bool V (braidSlotObj V a b c d e f)
        (a ⟶[V] b) (d ⟶[V] e) (b ⟶[V] c) (e ⟶[V] f) hY
        (ite_eq_left hlm) (ite_eq_left hlm) rfl
        (swapObj_even hle _ _) (swapObj_even hle _ _)
        (swapObj_even hke ((a ⟶[V] b) ⊗ (d ⟶[V] e)) ((b ⟶[V] c) ⊗ (e ⟶[V] f)))
      have hLHS :
          (rotTensorHomB V k l true true hk hl a d b e ⊗ₘ
            rotTensorHomB V k l true true hk hl b e c f) ≫
            rotCompB V k true hk (rotTensorObjB V true a d) (rotTensorObjB V true b e)
              (rotTensorObjB V true c f) =
          (braidPow l (a ⟶[V] b) (d ⟶[V] e) ⊗ₘ braidPow l (b ⟶[V] c) (e ⟶[V] f)) ≫
            (eqToHom (swapObj_even hle _ _) ⊗ₘ eqToHom (swapObj_even hle _ _)) ≫
            braidPow k ((a ⟶[V] b) ⊗ (d ⟶[V] e)) ((b ⟶[V] c) ⊗ (e ⟶[V] f)) ≫
            eqToHom (swapObj_even hke _ _) ≫
            (eTensorHom V a d b e ⊗ₘ eTensorHom V b e c f) ≫
            eComp V (vTensor V a d) (vTensor V b e) (vTensor V c f) := by
        dsimp only [rotTensorHomB, rotTensorObjB, rotCompB, rotHomObjB]
        rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc]
        slice_lhs 3 5 =>
          rw [braidPow_natural_even hke (eTensorHom V a d b e) (eTensorHom V b e c f)]
        simp only [Category.assoc]
      rw [hLHS, hL]
      simp only [Category.assoc, eqToHom_refl, Category.comp_id]
      congr 2
    · have hm0 := braidInputHom_rotRHS_eval_slot V a b c d e f
        (a ⟶[V] b) (d ⟶[V] e) (b ⟶[V] c) (e ⟶[V] f) hY'
        (ite_eq_left hkm) (ite_eq_left hkm)
        (swapObj_even hke _ _) (swapObj_even hke _ _)
        (swapObj_even hle ((a ⟶[V] b) ⊗ (b ⟶[V] c)) ((d ⟶[V] e) ⊗ (e ⟶[V] f)))
      have hm := congrArg (eqToHom pEq ≫ ·) hm0
      have hLHS2 :
          tensorμ (rotHomObjB V true a b) (rotHomObjB V true d e)
              (rotHomObjB V true b c) (rotHomObjB V true e f) ≫
            (rotCompB V k true hk a b c ⊗ₘ rotCompB V k true hk d e f) ≫
            rotTensorHomB V k l true true hk hl a d c f =
          tensorμ (a ⟶[V] b) (d ⟶[V] e) (b ⟶[V] c) (e ⟶[V] f) ≫
            (braidPow k (a ⟶[V] b) (b ⟶[V] c) ⊗ₘ braidPow k (d ⟶[V] e) (e ⟶[V] f)) ≫
            (eqToHom (swapObj_even hke _ _) ⊗ₘ eqToHom (swapObj_even hke _ _)) ≫
            braidPow l ((a ⟶[V] b) ⊗ (b ⟶[V] c)) ((d ⟶[V] e) ⊗ (e ⟶[V] f)) ≫
            eqToHom (swapObj_even hle _ _) ≫
            (eComp V a b c ⊗ₘ eComp V d e f) ≫ eTensorHom V a d c f := by
        dsimp only [rotTensorHomB, rotTensorObjB, rotCompB, rotHomObjB]
        rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc]
        slice_lhs 4 6 => rw [braidPow_natural_even hle (eComp V a b c) (eComp V d e f)]
        simp only [Category.assoc]
      rw [hLHS2]
      dsimp only [rotHomObjB, rotTensorObjB]
      refine Eq.trans ?_ hm.symm
      rw [← Category.assoc (eqToHom pEq), eqToHom_trans]

private lemma rot_interchange_diag (k : ℤ) (bk : Bool) (hk : bk = decide (k % 2 = 0))
    (a b c d e f : C) :
    (rotTensorHomB V k k bk bk hk hk a d b e ⊗ₘ rotTensorHomB V k k bk bk hk hk b e c f) ≫
        rotCompB V k bk hk (rotTensorObjB V bk a d) (rotTensorObjB V bk b e)
          (rotTensorObjB V bk c f) =
      tensorμ (rotHomObjB V bk a b) (rotHomObjB V bk d e)
          (rotHomObjB V bk b c) (rotHomObjB V bk e f) ≫
        (rotCompB V k bk hk a b c ⊗ₘ rotCompB V k bk hk d e f) ≫
        rotTensorHomB V k k bk bk hk hk a d c f := by
  refine (rot_interchange_word V k k bk bk hk hk a b c d e f).mpr ?_
  have hw := rotLHS_diag_eq_rotRHS_diag k
  have hp := permHom_rotLHS_eq_rotRHS k k
  have hb : ∀ (γ : BraidGroup 4) (hγ : rotLHS k k = γ)
      (hp' : BraidGroup.permHom 4 (rotLHS k k) = BraidGroup.permHom 4 γ),
      braidInputHom V (rotLHS k k) (rotSlotX V a b c d e f bk bk) =
        eqToHom (congrArg (fun p : Equiv.Perm (Fin 4) ↦
            obj4 (fun i ↦ rotSlotX V a b c d e f bk bk (p⁻¹ i))) hp') ≫
          braidInputHom V γ (rotSlotX V a b c d e f bk bk) := by
    intro γ hγ hp'; subst hγ; simp only [eqToHom_refl, Category.id_comp]
  rw [hb (rotRHS k k) hw hp, Category.assoc]

/-- For `k = l`, `Rotate V k k C` is a `V`-monoidal category . -/
noncomputable instance instVMonoidalCategoryRotate (k : ℤ) :
    VMonoidalCategory V (Rotate V k k C) where
  tensorUnit := Rotate.of V k k (vUnit V C)
  tensorObj a b := Rotate.of V k k (rotTensorObj V k a.to b.to)
  tensorHom a b c d := rotTensorHom V k k a.to b.to c.to d.to
  one_tensor a := by exact congrArg (Rotate.of V k k) (rotTensorObj_one_tensor V k a.to)
  tensor_one a := by exact congrArg (Rotate.of V k k) (rotTensorObj_tensor_one V k a.to)
  tensor_assoc a b c := by exact congrArg (Rotate.of V k k) (rotTensorObj_assoc V k a.to b.to c.to)
  left_unitality a b := by exact rot_left_unitalityB V k k _ _ rfl rfl a.to b.to
  right_unitality a b := by exact rot_right_unitalityB V k k _ _ rfl rfl a.to b.to
  tensor_id a b := by exact rot_tensor_idB V k k _ _ rfl rfl a.to b.to
  tensor_assoc_hom a b c d e f := by
    exact rot_tensor_assocB V k k _ _ rfl rfl a.to b.to c.to d.to e.to f.to
  braided_interchange a b c d e f := by
    exact rot_interchange_diag V k _ rfl a.to b.to c.to d.to e.to f.to

namespace Rotate

theorem vUnit_def (k : ℤ) :
    vUnit V (Rotate V k k C) = Rotate.of V k k (vUnit V C) := rfl

theorem vTensor_def (k : ℤ) (a b : Rotate V k k C) :
    vTensor V a b = Rotate.of V k k (rotTensorObj V k a.to b.to) := rfl

theorem eTensorHom_def (k : ℤ) (a b c d : Rotate V k k C) :
    eTensorHom V a b c d = rotTensorHom V k k a.to b.to c.to d.to := rfl

end Rotate

/-- Off-diagonal tensor left unitality on objects for `Rotate V k l C` (`l : ℤ`). -/
theorem rotTensorObj_vUnit_left (l : ℤ) (a : C) :
    rotTensorObj V l (vUnit V C) a = a :=
  rotTensorObj_one_tensor V l a

/-- Off-diagonal tensor right unitality on objects for `Rotate V k l C` (`l : ℤ`). -/
theorem rotTensorObj_vUnit_right (l : ℤ) (a : C) :
    rotTensorObj V l a (vUnit V C) = a :=
  rotTensorObj_tensor_one V l a

/-- Off-diagonal tensor associativity on objects for `Rotate V k l C` (`l : ℤ`). -/
theorem rotTensorObj_vAssoc (l : ℤ) (a b c : C) :
    rotTensorObj V l (rotTensorObj V l a b) c = rotTensorObj V l a (rotTensorObj V l b c) :=
  rotTensorObj_assoc V l a b c

/-- Off-diagonal tensor left unitality for arbitrary `k, l : ℤ` (`enriched.tex:963`). -/
theorem rotTensorHom_left_unitality (k l : ℤ) (a b : C) :
    (λ_ (rotHomObj V k a b)).inv ≫ (rotId V k (vUnit V C) ▷ rotHomObj V k a b) ≫
        rotTensorHom V k l (vUnit V C) a (vUnit V C) b =
      eqToHom (by rw [rotTensorObj_one_tensor, rotTensorObj_one_tensor]) :=
  rot_left_unitalityB V k l _ _ rfl rfl a b

/-- Off-diagonal tensor right unitality for arbitrary `k, l : ℤ` (`enriched.tex:963`). -/
theorem rotTensorHom_right_unitality (k l : ℤ) (a b : C) :
    (ρ_ (rotHomObj V k a b)).inv ≫ (rotHomObj V k a b ◁ rotId V k (vUnit V C)) ≫
        rotTensorHom V k l a (vUnit V C) b (vUnit V C) =
      eqToHom (by rw [rotTensorObj_tensor_one, rotTensorObj_tensor_one]) :=
  rot_right_unitalityB V k l _ _ rfl rfl a b

/-- Off-diagonal tensor identity preservation for arbitrary `k, l : ℤ` (`enriched.tex:963`). -/
theorem rotTensorHom_tensor_id (k l : ℤ) (a b : C) :
    (λ_ (𝟙_ V)).inv ≫ (rotId V k a ⊗ₘ rotId V k b) ≫ rotTensorHom V k l a b a b =
      rotId V k (rotTensorObj V l a b) :=
  rot_tensor_idB V k l _ _ rfl rfl a b

/-- Off-diagonal tensor associativity for arbitrary `k, l : ℤ` (Lemma 2.7 first clause,
`enriched.tex:963`): `- ⊗_l -` is associative for all pairs `(k, l)`. -/
theorem rotTensorHom_assoc (k l : ℤ) (a b c d e f : C) :
    (rotTensorHom V k l a b d e ▷ rotHomObj V k c f) ≫
        rotTensorHom V k l (rotTensorObj V l a b) c (rotTensorObj V l d e) f ≫
        eqToHom (by rw [rotTensorObj_assoc, rotTensorObj_assoc]) =
      (α_ (rotHomObj V k a d) (rotHomObj V k b e) (rotHomObj V k c f)).hom ≫
        (rotHomObj V k a d ◁ rotTensorHom V k l b c e f) ≫
        rotTensorHom V k l a (rotTensorObj V l b c) d (rotTensorObj V l e f) :=
  rot_tensor_assocB V k l _ _ rfl rfl a b c d e f

end RotateEnriched

section BraidedInterchangeCharacterization

/-- The braided interchange axiom for the `(k, l)`-rotated enrichment (Rotation,
`enriched.tex:963-1056`). -/
def RotateBraidedInterchange (V : Type v) [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] (k l : ℤ) (C : Type u₁) [VMonoidalCategory V C] : Prop :=
  ∀ a b c d e f : C,
    (rotTensorHom V k l a d b e ⊗ₘ rotTensorHom V k l b e c f) ≫
        rotComp V k (rotTensorObj V l a d) (rotTensorObj V l b e) (rotTensorObj V l c f) =
      tensorμ (rotHomObj V k a b) (rotHomObj V k d e)
          (rotHomObj V k b c) (rotHomObj V k e f) ≫
        (rotComp V k a b c ⊗ₘ rotComp V k d e f) ≫
        rotTensorHom V k l a d c f

private lemma exponentSum_rotDelta2 :
    Multiplicative.toAdd
      (TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 3) rotDelta2) = 4 := by
  have he : ∀ i : Fin 3,
      TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 3) (BraidGroup.sigma (n := 4) i) =
        Multiplicative.ofAdd (1 : ℤ) :=
    fun i ↦ BraidGroup.exponentSum_sigma (n := 4) i
  simp only [rotDelta2_def, map_mul, he, toAdd_mul, toAdd_ofAdd]
  rfl

private lemma exponentSum_rotLHS (k l : ℤ) :
    Multiplicative.toAdd (TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 3) (rotLHS k l)) =
      l + l + 4 * k := by
  have he : ∀ i : Fin 3,
      TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 3) (BraidGroup.sigma (n := 4) i) =
        Multiplicative.ofAdd (1 : ℤ) :=
    fun i ↦ BraidGroup.exponentSum_sigma (n := 4) i
  simp only [rotLHS_def, map_mul, map_zpow, he, toAdd_mul, toAdd_zpow, toAdd_ofAdd,
    exponentSum_rotDelta2, zsmul_eq_mul, Int.cast_id, mul_one]
  ring

private lemma exponentSum_rotRHS (k l : ℤ) :
    Multiplicative.toAdd (TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 3) (rotRHS k l)) =
      k + k + 4 * l := by
  have he : ∀ i : Fin 3,
      TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 3) (BraidGroup.sigma (n := 4) i) =
        Multiplicative.ofAdd (1 : ℤ) :=
    fun i ↦ BraidGroup.exponentSum_sigma (n := 4) i
  simp only [rotRHS_def, map_mul, map_zpow, map_inv, he, toAdd_mul, toAdd_zpow, toAdd_inv,
    toAdd_ofAdd, exponentSum_rotDelta2, zsmul_eq_mul, Int.cast_id, mul_one]
  ring

private lemma rot_interchange_apply
    (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    {C : Type u₁} [VMonoidalCategory V C] {k l : ℤ} {bk bl : Bool}
    (hk : decide (k % 2 = 0) = bk) (hl : decide (l % 2 = 0) = bl)
    (h : RotateBraidedInterchange V k l C) (a b c d e f : C) :
    braidInputHom V (rotLHS k l) (rotSlotX V a b c d e f bk bl) ≫
        rotSlotMid V a b c d e f bk bl =
      eqToHom (congrArg (fun p : Equiv.Perm (Fin 4) ↦
          obj4 (fun i ↦ rotSlotX V a b c d e f bk bl (p⁻¹ i)))
          (permHom_rotLHS_eq_rotRHS k l)) ≫
        braidInputHom V (rotRHS k l) (rotSlotX V a b c d e f bk bl) ≫
        rotSlotMid V a b c d e f bk bl := by
  refine (rot_interchange_word V k l bk bl hk.symm hl.symm a b c d e f).mp ?_
  have aux : ∀ (bk₀ bl₀ : Bool) (hk₀ : bk₀ = decide (k % 2 = 0))
      (hl₀ : bl₀ = decide (l % 2 = 0)), bk₀ = bk → bl₀ = bl →
      (rotTensorHomB V k l bk₀ bl₀ hk₀ hl₀ a d b e ⊗ₘ
          rotTensorHomB V k l bk₀ bl₀ hk₀ hl₀ b e c f) ≫
        rotCompB V k bk₀ hk₀ (rotTensorObjB V bl₀ a d) (rotTensorObjB V bl₀ b e)
          (rotTensorObjB V bl₀ c f) =
      tensorμ (rotHomObjB V bk₀ a b) (rotHomObjB V bk₀ d e)
          (rotHomObjB V bk₀ b c) (rotHomObjB V bk₀ e f) ≫
        (rotCompB V k bk₀ hk₀ a b c ⊗ₘ rotCompB V k bk₀ hk₀ d e f) ≫
        rotTensorHomB V k l bk₀ bl₀ hk₀ hl₀ a d c f →
      (rotTensorHomB V k l bk bl hk.symm hl.symm a d b e ⊗ₘ
          rotTensorHomB V k l bk bl hk.symm hl.symm b e c f) ≫
        rotCompB V k bk hk.symm (rotTensorObjB V bl a d) (rotTensorObjB V bl b e)
          (rotTensorObjB V bl c f) =
      tensorμ (rotHomObjB V bk a b) (rotHomObjB V bk d e)
          (rotHomObjB V bk b c) (rotHomObjB V bk e f) ≫
        (rotCompB V k bk hk.symm a b c ⊗ₘ rotCompB V k bk hk.symm d e f) ≫
        rotTensorHomB V k l bk bl hk.symm hl.symm a d c f := by
    rintro bk₀ bl₀ hk₀ hl₀ rfl rfl heq; exact heq
  exact aux _ _ rfl rfl hk hl (h a b c d e f)

/-- Universal characterization of `(k, l)`-rotations (`enriched.tex:923-1056`): the braided
interchange axiom holds universally across all braided `V` and `V`-monoidal `C` if and only
if `k = l`, proved via `equationsInBraids` and `TauCeti.KnotTheory.burau 4`. -/
theorem rotate_braidedInterchange_iff (k l : ℤ) :
    (∀ (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
      (C : Type u₁) [VMonoidalCategory V C], RotateBraidedInterchange V k l C) ↔ k = l := by
  constructor
  · intro h
    have hbraid : rotLHS k l = rotRHS k l := by
      refine equationsInBraids (rotLHS k l) (rotRHS k l) (permHom_rotLHS_eq_rotRHS k l) ?_
      intro V _ _ _ C _ a' b' c' d' e' f'
      cases hk : decide (k % 2 = 0) <;> cases hl : decide (l % 2 = 0)
      · have hw := rot_interchange_apply V hk hl (h V C) f' e' d' c' b' a'
        dsimp only [rotSlotX, rotSlotMid] at hw; exact hw
      · have hw := rot_interchange_apply V hk hl (h V C) c' b' a' f' e' d'
        dsimp only [rotSlotX, rotSlotMid] at hw; exact hw
      · have hw := rot_interchange_apply V hk hl (h V C) d' e' f' a' b' c'
        dsimp only [rotSlotX, rotSlotMid] at hw; exact hw
      · have hw := rot_interchange_apply V hk hl (h V C) a' b' c' d' e' f'
        dsimp only [rotSlotX, rotSlotMid] at hw; exact hw
    let t : ℚˣ := Units.mk0 (2 : ℚ) two_ne_zero
    have hdet := congrArg
      (fun γ ↦ Matrix.GeneralLinearGroup.det (TauCeti.KnotTheory.burau 4 t γ)) hbraid
    rw [TauCeti.KnotTheory.det_burau, TauCeti.KnotTheory.det_burau,
      exponentSum_rotLHS, exponentSum_rotRHS] at hdet
    have habs := congrArg (fun x : ℚˣ ↦ |((x : ℚ))|) hdet
    have hneg2 : |((-t : ℚˣ) : ℚ)| = (2 : ℚ) := by
      change |-(2 : ℚ)| = 2
      norm_num
    rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
      abs_zpow, abs_zpow, hneg2] at habs
    have hexp := (zpow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective habs
    omega
  · rintro rfl
    intro V _ _ _ C _ a b c d e f
    exact rot_interchange_diag V k _ rfl a b c d e f

end BraidedInterchangeCharacterization

end Papers.arxiv_1701_00567

