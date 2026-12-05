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
public import Papers.arxiv_1701_00567.RotationDualFunctors

/-!
# Section 2.7: $\mathcal{V}$-Monoidal Duality Equivalences

Formalizes the strict $\mathcal{V}$-monoidal duality functors and equivalences from Section 2.7
(Rigidity, `enriched.tex:1538-1614`) of Morrison and Penneys (`arXiv:1701.00567v1`) under
standard Lean axioms:

- `Papers.arxiv_1701_00567.rightDualFunctor`,
  `Papers.arxiv_1701_00567.rightDualInvFunctor`,
  `Papers.arxiv_1701_00567.rightDualEquiv`: the right-predual equivalence
  $*_{\mathrm{R}} : \mathcal{C} \simeq \mathcal{C}^{\mathrm{rot}}$ (`CRot V C = Rotate V 1 1 C`)
  for any braided `V` and rigid `V`-monoidal `C` with `[StrictVDualPairings V C]`.
- `Papers.arxiv_1701_00567.leftDualIso_tensor_compat`,
  `Papers.arxiv_1701_00567.rightDualIso_tensor_compat`: tensor compatibility of the double-dual
  comparison isomorphisms under `StrictVDuals`.

The left-dual equivalence $*_{\mathrm{L}} : \mathcal{C} \simeq \mathrm{Rotate}\ \mathcal{V}\ (-1)\
(-1)\ \mathcal{C}$ and its symmetric specialization to `CRot V C` follow in
`RotationLeftDualEquiv.lean`.

## Source correspondence

- `enriched.tex`, Section 2.7 (Rigidity, lines 1538–1614,
  `arXiv:1701.00567v1`).

## Formalization notes

- In `enriched.tex:1545-1565`, the left-dual star functor `c ↦ leftDual V c` matches
  `Rotate V (-1) (-1) C` (braiding `β⁻¹`) rather than `CRot V C` (braiding `β`) for general
  non-symmetric braided `V`, whereas `rightDualFunctor` maps to `CRot V C` for every braided `V`.
- `StrictVDualPairings` makes precise Remark 2.11 so that the duality functors are
  strictly unital (`tensorator_unit`) as well as strict on tensors (`IsStrict`).
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory

namespace Papers.arxiv_1701_00567

universe w v u₁ u₂

section OddRotationHelpers

variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} [VMonoidalCategory V C]

lemma odd_one : Odd (1 : ℤ) := ⟨0, rfl⟩
lemma odd_neg_one : Odd (-1 : ℤ) := ⟨-1, rfl⟩

lemma eqToHom_rotHom_odd_of_cancel {k : ℤ} (hk : Odd k) (X Y : C) :
    eqToHom (rotHom_odd_of V hk X Y).symm ≫
        eqToHom (rotHom_odd V hk (Rotate.of V k k X) (Rotate.of V k k Y)) =
      𝟙 (Y ⟶[V] X) := by
  rw [eqToHom_trans]; exact eqToHom_refl _ _

lemma postCompHom_eq_braid_eComp {a b c : C} (f : 𝟙_ V ⟶ (b ⟶[V] c)) :
    (λ_ (a ⟶[V] b)).inv ≫ (β_ (𝟙_ V) (a ⟶[V] b)).hom ≫
        (𝟙 (a ⟶[V] b) ⊗ₘ f) ≫ eComp V a b c =
      postCompHom V a f := by
  rw [braiding_tensorUnit_left_assoc, Iso.inv_hom_id_assoc, id_tensorHom]; rfl

lemma preCompHom_eq_leftUnitor_eComp {a b c : C} {X : V} (f : 𝟙_ V ⟶ (a ⟶[V] b))
    (k : X ⟶ (b ⟶[V] c)) :
    (λ_ X).inv ≫ (f ⊗ₘ k) ≫ eComp V a b c = k ≫ preCompHom V c f := by
  conv_lhs =>
    rw [← Category.id_comp f, ← Category.comp_id k, ← tensorHom_comp_tensorHom_assoc,
      id_tensorHom, tensorHom_id, ← leftUnitor_inv_naturality_assoc]
  rfl

private lemma whiskerLeft_eqToHom_tensor {V' : Type v} [Category.{w} V'] [MonoidalCategory V']
    {X₁ X₂ Y₁ Y₂ : V'} (hX : X₁ = X₂) (hY : Y₁ = Y₂) (g : 𝟙_ V' ⟶ Y₁) :
    (ρ_ X₁).inv ≫ (X₁ ◁ g) ≫ eqToHom (congrArg₂ (· ⊗ ·) hX hY) =
      eqToHom hX ≫ (ρ_ X₂).inv ≫ (X₂ ◁ (g ≫ eqToHom hY)) := by
  subst hX hY; simp

private lemma whiskerRight_eqToHom_tensor {V' : Type v} [Category.{w} V'] [MonoidalCategory V']
    {X₁ X₂ Y₁ Y₂ : V'} (hX : X₁ = X₂) (hY : Y₁ = Y₂) (f : 𝟙_ V' ⟶ X₁) :
    (λ_ Y₁).inv ≫ (f ▷ Y₁) ≫ eqToHom (congrArg₂ (· ⊗ ·) hX hY) =
      eqToHom hY ≫ (λ_ Y₂).inv ≫ ((f ≫ eqToHom hX) ▷ Y₂) := by
  subst hX hY; simp

private lemma braidPow_one_comp_swapObj (X Y : V) :
    braidPow 1 X Y ≫ eqToHom (swapObj_odd odd_one X Y) = (β_ X Y).hom := by
  rw [braidPow_one]
  exact (congrArg _ (eqToHom_refl _ _)).trans (Category.comp_id _)

private lemma braidPow_neg_one_comp_swapObj (X Y : V) :
    braidPow (-1) X Y ≫ eqToHom (swapObj_odd odd_neg_one X Y) = (β_ Y X).inv := by
  rw [braidPow_neg_one]
  exact (congrArg _ (eqToHom_refl _ _)).trans (Category.comp_id _)

private lemma eqToHom_rotHom_odd_symm_eHomCast' {k : ℤ} (hk : Odd k)
    {x x' y y' : Rotate V k k C} (hx : x = x') (hy : y = y') :
    eqToHom (rotHom_odd V hk x y).symm ≫ eHomCast V hx hy =
      eHomCast V (congrArg Rotate.to hy) (congrArg Rotate.to hx) ≫
        eqToHom (rotHom_odd V hk x' y').symm := by
  subst hx hy; simp

lemma ePostComp_rotate_odd {k : ℤ} (hk : Odd k) (a b c : Rotate V k k C)
    (g : 𝟙_ V ⟶ (b ⟶[V] c)) :
    ePostComp V a b g =
      eqToHom (rotHom_odd V hk a b) ≫
        preCompHom V a.to (g ≫ eqToHom (rotHom_odd V hk b c)) ≫
        eqToHom (rotHom_odd V hk a c).symm := by
  have hepc : ePostComp V a b g = (ρ_ (a ⟶[V] b)).inv ≫ ((a ⟶[V] b) ◁ g) ≫ eComp V a b c := rfl
  rw [hepc, preCompHom_def]
  have hec : eComp V a b c =
      eqToHom (congrArg₂ (· ⊗ ·) (rotHom_odd V hk a b) (rotHom_odd V hk b c)) ≫
        braidPow k (b.to ⟶[V] a.to) (c.to ⟶[V] b.to) ≫ eqToHom (swapObj_odd hk _ _) ≫
        eComp V c.to b.to a.to ≫ eqToHom (rotHom_odd V hk a c).symm := by
    rw [Rotate.eComp_def, rotComp_odd V hk]
  rw [hec]
  slice_lhs 1 3 =>
    rw [whiskerLeft_eqToHom_tensor (rotHom_odd V hk a b) (rotHom_odd V hk b c) g]
  simp only [Category.assoc]
  slice_lhs 3 5 =>
    rw [← id_tensorHom, braidPow_natural_odd hk (𝟙 (b.to ⟶[V] a.to))
      (g ≫ eqToHom (rotHom_odd V hk b c)), tensorHom_id]
  slice_lhs 2 4 => rw [braidPow_tensorUnit_right_odd hk (b.to ⟶[V] a.to)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

lemma ePreComp_rotate_odd {k : ℤ} (hk : Odd k) {a b : Rotate V k k C}
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) (c : Rotate V k k C) :
    ePreComp V f c =
      eqToHom (rotHom_odd V hk b c) ≫
        postCompHom V c.to (f ≫ eqToHom (rotHom_odd V hk a b)) ≫
        eqToHom (rotHom_odd V hk a c).symm := by
  have hepr : ePreComp V f c = (λ_ (b ⟶[V] c)).inv ≫ (f ▷ (b ⟶[V] c)) ≫ eComp V a b c := rfl
  rw [hepr, postCompHom_def]
  have hec : eComp V a b c =
      eqToHom (congrArg₂ (· ⊗ ·) (rotHom_odd V hk a b) (rotHom_odd V hk b c)) ≫
        braidPow k (b.to ⟶[V] a.to) (c.to ⟶[V] b.to) ≫ eqToHom (swapObj_odd hk _ _) ≫
        eComp V c.to b.to a.to ≫ eqToHom (rotHom_odd V hk a c).symm := by
    rw [Rotate.eComp_def, rotComp_odd V hk]
  rw [hec]
  slice_lhs 1 3 =>
    rw [whiskerRight_eqToHom_tensor (rotHom_odd V hk a b) (rotHom_odd V hk b c) f]
  simp only [Category.assoc]
  slice_lhs 3 5 =>
    rw [← tensorHom_id, braidPow_natural_odd hk (f ≫ eqToHom (rotHom_odd V hk a b))
      (𝟙 (c.to ⟶[V] b.to)), id_tensorHom]
  slice_lhs 2 4 => rw [braidPow_tensorUnit_left_odd hk (c.to ⟶[V] b.to)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

lemma eComp_rotate_odd_one (a b c : CRot V C) :
    eComp V a b c =
      eqToHom (congrArg₂ (· ⊗ ·) (rotHom_odd V odd_one a b) (rotHom_odd V odd_one b c)) ≫
        (β_ (b.to ⟶[V] a.to) (c.to ⟶[V] b.to)).hom ≫ eComp V c.to b.to a.to ≫
        eqToHom (rotHom_odd V odd_one a c).symm := by
  have hec : eComp V a b c =
      eqToHom (congrArg₂ (· ⊗ ·) (rotHom_odd V odd_one a b) (rotHom_odd V odd_one b c)) ≫
        braidPow 1 (b.to ⟶[V] a.to) (c.to ⟶[V] b.to) ≫ eqToHom (swapObj_odd odd_one _ _) ≫
        eComp V c.to b.to a.to ≫ eqToHom (rotHom_odd V odd_one a c).symm := by
    rw [Rotate.eComp_def, rotComp_odd V odd_one]
  rw [hec]
  slice_lhs 2 3 => rw [braidPow_one_comp_swapObj]
  simp only [Category.assoc]

lemma eComp_rotate_odd_neg_one (a b c : Rotate V (-1) (-1) C) :
    eComp V a b c =
      eqToHom (congrArg₂ (· ⊗ ·) (rotHom_odd V odd_neg_one a b)
          (rotHom_odd V odd_neg_one b c)) ≫
        (β_ (c.to ⟶[V] b.to) (b.to ⟶[V] a.to)).inv ≫ eComp V c.to b.to a.to ≫
        eqToHom (rotHom_odd V odd_neg_one a c).symm := by
  have hec : eComp V a b c =
      eqToHom (congrArg₂ (· ⊗ ·) (rotHom_odd V odd_neg_one a b)
          (rotHom_odd V odd_neg_one b c)) ≫
        braidPow (-1) (b.to ⟶[V] a.to) (c.to ⟶[V] b.to) ≫
        eqToHom (swapObj_odd odd_neg_one _ _) ≫
        eComp V c.to b.to a.to ≫ eqToHom (rotHom_odd V odd_neg_one a c).symm := by
    rw [Rotate.eComp_def, rotComp_odd V odd_neg_one]
  rw [hec]
  slice_lhs 2 3 => rw [braidPow_neg_one_comp_swapObj]
  simp only [Category.assoc]

private lemma eqToHom_eq_eHomCast_comp_eqToHom_local {x x' y y' : C} {Z : V} (hx : x = x')
    (hy : y = y') (h1 : (x ⟶[V] y) = Z) (h2 : (x' ⟶[V] y') = Z) :
    eqToHom h1 = eHomCast V hx hy ≫ eqToHom h2 := by
  subst hx hy; rw [eHomCast_rfl, Category.id_comp]

lemma tensorRightHom_rotate_odd {k : ℤ} (hk : Odd k) (a b c : Rotate V k k C) :
    (ρ_ (a ⟶[V] b)).inv ≫ ((a ⟶[V] b) ◁ eId V c) ≫ eTensorHom V a c b c =
      eqToHom (rotHom_odd V hk a b) ≫ tensorLeftHom V b.to a.to (eId V c.to) ≫
        eHomCast V (rotTensor_odd_to V hk b c).symm (rotTensor_odd_to V hk a c).symm ≫
        eqToHom (rotHom_odd V hk (vTensor V a c) (vTensor V b c)).symm := by
  have heth : eTensorHom V a c b c =
      eqToHom (congrArg₂ (· ⊗ ·) (rotHom_odd V hk a b) (rotHom_odd V hk c c)) ≫
        braidPow k (b.to ⟶[V] a.to) (c.to ⟶[V] c.to) ≫ eqToHom (swapObj_odd hk _ _) ≫
        eTensorHom V c.to b.to c.to a.to ≫
        eHomCast V (rotTensor_odd_to V hk b c).symm (rotTensor_odd_to V hk a c).symm ≫
        eqToHom (rotHom_odd V hk (vTensor V a c) (vTensor V b c)).symm := by
    rw [Rotate.eTensorHom_def, rotTensorHom_odd_odd V hk hk]; congr 4
    exact eqToHom_eq_eHomCast_comp_eqToHom_local V (rotTensor_odd_to V hk b c).symm
      (rotTensor_odd_to V hk a c).symm _ _
  have hec : ∀ {Z : V} (rest : (b.to ⟶[V] a.to) ⊗ (c.to ⟶[V] c.to) ⟶ Z),
      (ρ_ (a ⟶[V] b)).inv ≫ ((a ⟶[V] b) ◁ eId V c) ≫
        eqToHom (congrArg₂ (· ⊗ ·) (rotHom_odd V hk a b) (rotHom_odd V hk c c)) ≫ rest =
      eqToHom (rotHom_odd V hk a b) ≫ (ρ_ (b.to ⟶[V] a.to)).inv ≫
        ((b.to ⟶[V] a.to) ◁ eId V c.to) ≫ rest := by
    intro Z rest
    rw [rotate_eId_odd V hk c, ← Category.assoc ((a ⟶[V] b) ◁ _),
      ← Category.assoc (ρ_ (a ⟶[V] b)).inv,
      whiskerLeft_eqToHom_tensor (rotHom_odd V hk a b) (rotHom_odd V hk c c)]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [heth, hec]
  slice_lhs 3 5 =>
    rw [← id_tensorHom, braidPow_natural_odd hk (𝟙 (b.to ⟶[V] a.to)) (eId V c.to), tensorHom_id]
  slice_lhs 2 4 => rw [braidPow_tensorUnit_right_odd hk (b.to ⟶[V] a.to)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  slice_lhs 2 4 => rw [← tensorLeftHom_def]
  simp only [Category.assoc]

lemma tensorLeftHom_rotate_odd {k : ℤ} (hk : Odd k) (a b c : Rotate V k k C) :
    (λ_ (b ⟶[V] c)).inv ≫ (eId V a ▷ (b ⟶[V] c)) ≫ eTensorHom V a b a c =
      eqToHom (rotHom_odd V hk b c) ≫ tensorRightHom V c.to b.to (eId V a.to) ≫
        eHomCast V (rotTensor_odd_to V hk a c).symm (rotTensor_odd_to V hk a b).symm ≫
        eqToHom (rotHom_odd V hk (vTensor V a b) (vTensor V a c)).symm := by
  have heth : eTensorHom V a b a c =
      eqToHom (congrArg₂ (· ⊗ ·) (rotHom_odd V hk a a) (rotHom_odd V hk b c)) ≫
        braidPow k (a.to ⟶[V] a.to) (c.to ⟶[V] b.to) ≫ eqToHom (swapObj_odd hk _ _) ≫
        eTensorHom V c.to a.to b.to a.to ≫
        eHomCast V (rotTensor_odd_to V hk a c).symm (rotTensor_odd_to V hk a b).symm ≫
        eqToHom (rotHom_odd V hk (vTensor V a b) (vTensor V a c)).symm := by
    rw [Rotate.eTensorHom_def, rotTensorHom_odd_odd V hk hk]; congr 4
    exact eqToHom_eq_eHomCast_comp_eqToHom_local V (rotTensor_odd_to V hk a c).symm
      (rotTensor_odd_to V hk a b).symm _ _
  have hec : ∀ {Z : V} (rest : (a.to ⟶[V] a.to) ⊗ (c.to ⟶[V] b.to) ⟶ Z),
      (λ_ (b ⟶[V] c)).inv ≫ (eId V a ▷ (b ⟶[V] c)) ≫
        eqToHom (congrArg₂ (· ⊗ ·) (rotHom_odd V hk a a) (rotHom_odd V hk b c)) ≫ rest =
      eqToHom (rotHom_odd V hk b c) ≫ (λ_ (c.to ⟶[V] b.to)).inv ≫
        (eId V a.to ▷ (c.to ⟶[V] b.to)) ≫ rest := by
    intro Z rest
    rw [rotate_eId_odd V hk a, ← Category.assoc (_ ▷ (b ⟶[V] c)),
      ← Category.assoc (λ_ (b ⟶[V] c)).inv,
      whiskerRight_eqToHom_tensor (rotHom_odd V hk a a) (rotHom_odd V hk b c)]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [heth, hec]
  slice_lhs 3 5 =>
    rw [← tensorHom_id, braidPow_natural_odd hk (eId V a.to) (𝟙 (c.to ⟶[V] b.to)), id_tensorHom]
  slice_lhs 2 4 => rw [braidPow_tensorUnit_left_odd hk (c.to ⟶[V] b.to)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  slice_lhs 2 4 => rw [← tensorRightHom_def]
  simp only [Category.assoc]

lemma rotate_eId_odd_of_eq {k : ℤ} (hk : Odd k) (a : C) :
    eId V (Rotate.of V k k a) = eId V a ≫ eqToHom (rotHom_odd_of V hk a a).symm :=
  rotate_eId_odd V hk _

lemma eComp_rotate_odd_one_of (a b c : C) :
    eComp V (Rotate.of V 1 1 a) (Rotate.of V 1 1 b) (Rotate.of V 1 1 c) =
      eqToHom (congrArg₂ (· ⊗ ·) (rotHom_odd_of V odd_one a b)
          (rotHom_odd_of V odd_one b c)) ≫
        (β_ (b ⟶[V] a) (c ⟶[V] b)).hom ≫ eComp V c b a ≫
        eqToHom (rotHom_odd_of V odd_one a c).symm :=
  eComp_rotate_odd_one V (Rotate.of V 1 1 a) (Rotate.of V 1 1 b) (Rotate.of V 1 1 c)

lemma eComp_rotate_odd_neg_one_of (a b c : C) :
    eComp V (Rotate.of V (-1) (-1) a) (Rotate.of V (-1) (-1) b) (Rotate.of V (-1) (-1) c) =
      eqToHom (congrArg₂ (· ⊗ ·) (rotHom_odd_of V odd_neg_one a b)
          (rotHom_odd_of V odd_neg_one b c)) ≫
        (β_ (c ⟶[V] b) (b ⟶[V] a)).inv ≫ eComp V c b a ≫
        eqToHom (rotHom_odd_of V odd_neg_one a c).symm :=
  eComp_rotate_odd_neg_one V (Rotate.of V (-1) (-1) a) (Rotate.of V (-1) (-1) b)
    (Rotate.of V (-1) (-1) c)

lemma rotTensor_odd_of_to {k : ℤ} (hk : Odd k) (a b : C) :
    (vTensor V (Rotate.of V k k a) (Rotate.of V k k b)).to = vTensor V b a :=
  rotTensor_odd_to V hk _ _

lemma tensorRightHom_rotate_odd_of {k : ℤ} (hk : Odd k) (a b c : C) :
    (ρ_ (Rotate.of V k k a ⟶[V] Rotate.of V k k b)).inv ≫
        ((Rotate.of V k k a ⟶[V] Rotate.of V k k b) ◁ eId V (Rotate.of V k k c)) ≫
        eTensorHom V (Rotate.of V k k a) (Rotate.of V k k c)
          (Rotate.of V k k b) (Rotate.of V k k c) =
      eqToHom (rotHom_odd_of V hk a b) ≫ tensorLeftHom V b a (eId V c) ≫
        eHomCast V (rotTensor_odd_of_to V hk b c).symm (rotTensor_odd_of_to V hk a c).symm ≫
        eqToHom (rotHom_odd V hk (vTensor V (Rotate.of V k k a) (Rotate.of V k k c))
          (vTensor V (Rotate.of V k k b) (Rotate.of V k k c))).symm :=
  tensorRightHom_rotate_odd V hk (Rotate.of V k k a) (Rotate.of V k k b) (Rotate.of V k k c)

lemma tensorLeftHom_rotate_odd_of {k : ℤ} (hk : Odd k) (a b c : C) :
    (λ_ (Rotate.of V k k b ⟶[V] Rotate.of V k k c)).inv ≫
        (eId V (Rotate.of V k k a) ▷ (Rotate.of V k k b ⟶[V] Rotate.of V k k c)) ≫
        eTensorHom V (Rotate.of V k k a) (Rotate.of V k k b)
          (Rotate.of V k k a) (Rotate.of V k k c) =
      eqToHom (rotHom_odd_of V hk b c) ≫ tensorRightHom V c b (eId V a) ≫
        eHomCast V (rotTensor_odd_of_to V hk a c).symm (rotTensor_odd_of_to V hk a b).symm ≫
        eqToHom (rotHom_odd V hk (vTensor V (Rotate.of V k k a) (Rotate.of V k k b))
          (vTensor V (Rotate.of V k k a) (Rotate.of V k k c))).symm :=
  tensorLeftHom_rotate_odd V hk (Rotate.of V k k a) (Rotate.of V k k b) (Rotate.of V k k c)

end OddRotationHelpers

section DualIsoNaturality

variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} [VMonoidalCategory V C]

private def exactRightStarIso {a a' b b' : C}
    (pa : VExactPairing V a a') (pb : VExactPairing V b b') :
    (a ⟶[V] b) ≅ (b' ⟶[V] a') :=
  @eHomCastIso V _ _ _ C _ _ _ _ _ (vUnit_tensor V a).symm rfl ≪≫
    @vTensorRightHomIso V _ _ _ C _ (vUnit V C) b a a' pa ≪≫
    (@vTensorLeftHomIso V _ _ _ C _ b b' (vUnit V C) a' pb).symm ≪≫
    @eHomCastIso V _ _ _ C _ _ _ _ _ (tensor_vUnit V b') rfl

private def exactLeftStarIso {a a' b b' : C}
    (pa : VExactPairing V a' a) (pb : VExactPairing V b' b) :
    (a ⟶[V] b) ≅ (b' ⟶[V] a') :=
  @eHomCastIso V _ _ _ C _ _ _ _ _ (tensor_vUnit V a).symm rfl ≪≫
    @vTensorLeftHomIso V _ _ _ C _ a' a (vUnit V C) b pa ≪≫
    (@vTensorRightHomIso V _ _ _ C _ (vUnit V C) a' b' b pb).symm ≪≫
    @eHomCastIso V _ _ _ C _ _ _ _ _ (vUnit_tensor V b') rfl

private lemma vCoev_eq_coev {a b : C} (p : VExactPairing V a b) :
    @vCoev V _ _ _ C _ a b p = p.coev := rfl
private lemma vEv_eq_ev {a b : C} (p : VExactPairing V a b) :
    @vEv V _ _ _ C _ a b p = p.ev := rfl

private lemma exactRightStarIso_hom {a a' b b' : C}
    (pa : VExactPairing V a a') (pb : VExactPairing V b b') :
    (exactRightStarIso V pa pb).hom = exactRightStarMap V pa pb := by
  dsimp only [exactRightStarIso, Iso.trans_hom, Iso.symm_hom]
  rw [eHomCastIso_hom, eHomCastIso_hom, vTensorRightHomIso_hom, vTensorLeftHomIso_inv,
    vCoev_eq_coev, vEv_eq_ev]
  simp only [Category.assoc]
  rw [eHomCast_tensorRightHom'_assoc, eHomCast_trans_assoc, eHomCast_preCompHom'_assoc,
    eHomCast_rfl, Category.id_comp]
  have hcoev : (unitTensor V (eId V (vUnit V C)) pa.coev ≫
      eHomCast V (tensor_vUnit V (vUnit V C)) rfl) ≫
      eHomCast V rfl ((congrArg (vTensor V · a') (vUnit_tensor V a).symm).trans
        (vTensor_assoc V (vUnit V C) a a')).symm = pa.coev := by
    rw [Category.assoc, eHomCast_trans]; convert unitTensor_eId_vUnit_left V pa.coev
  rw [hcoev, ← eHomCast_dom_postCompHom', eHomCast_trans_assoc,
    ← exactRightStarMap_eq_formula]

private lemma exactLeftStarIso_hom {a a' b b' : C}
    (pa : VExactPairing V a' a) (pb : VExactPairing V b' b) :
    (exactLeftStarIso V pa pb).hom = exactLeftStarMap V pa pb := by
  dsimp only [exactLeftStarIso, Iso.trans_hom, Iso.symm_hom]
  rw [eHomCastIso_hom, eHomCastIso_hom, vTensorLeftHomIso_hom, vTensorRightHomIso_inv,
    vCoev_eq_coev, vEv_eq_ev]
  simp only [Category.assoc]
  rw [eHomCast_tensorLeftHom'_assoc, eHomCast_trans_assoc, eHomCast_preCompHom'_assoc,
    eHomCast_rfl, Category.id_comp]
  have hcoev : (unitTensor V pa.coev (eId V (vUnit V C)) ≫
      eHomCast V (vUnit_tensor V (vUnit V C)) rfl) ≫
      eHomCast V rfl ((congrArg (vTensor V a') (tensor_vUnit V a).symm).trans
        (vTensor_assoc V a' a (vUnit V C)).symm).symm = pa.coev := by
    rw [Category.assoc, eHomCast_trans]; convert unitTensor_eId_vUnit_right V pa.coev
  rw [hcoev, ← eHomCast_dom_postCompHom', eHomCast_trans_assoc,
    ← exactLeftStarMap_eq_formula]

lemma exactLeftStarMap_comp_postComp_leftDualIso {a₁ a₂ x b₁ y : C}
    (pa₁ : VExactPairing V a₁ x) (pa₂ : VExactPairing V a₂ x) (pb : VExactPairing V b₁ y) :
    exactLeftStarMap V pa₁ pb ≫ postCompHom V b₁ (leftDualIso V pa₁ pa₂).hom =
      exactLeftStarMap V pa₂ pb := by
  rw [← exactLeftStarIso_hom, ← exactLeftStarIso_hom]
  dsimp only [exactLeftStarIso, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, eHomCastIso_hom]
  rw [eHomCast_dom_postCompHom']
  have h1 : (@vTensorRightHomIso V _ _ _ C _ (vUnit V C) a₁ b₁ y pb).inv ≫
      postCompHom V (vTensor V (vUnit V C) b₁) (leftDualIso V pa₁ pa₂).hom =
      postCompHom V (vUnit V C) (unitTensor V (leftDualIso V pa₁ pa₂).hom (eId V y)) ≫
        (@vTensorRightHomIso V _ _ _ C _ (vUnit V C) a₂ b₁ y pb).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact vTensorRightHomIso_natural_right V (vUnit V C) b₁ y (leftDualIso V pa₁ pa₂).hom
  have h2 : (@vTensorLeftHomIso V _ _ _ C _ a₁ x (vUnit V C) y pa₁).hom ≫
      postCompHom V (vUnit V C) (unitTensor V (leftDualIso V pa₁ pa₂).hom (eId V y)) =
      (@vTensorLeftHomIso V _ _ _ C _ a₂ x (vUnit V C) y pa₂).hom := by
    have hm := @vTensorLeftHomIso_natural_mid V _ _ _ C _ a₂ a₁ x x (vUnit V C) y pa₁ pa₂ (eId V x)
    have hpre : preCompHom V y (unitTensor V (eId V x) (eId V (vUnit V C))) = 𝟙 _ := by
      rw [unitTensor_eId, preCompHom_eId]
    have hmate : @vLeftMate V _ _ _ C _ x a₂ x a₁ pa₂ pa₁ (eId V x) =
        (leftDualIso V pa₁ pa₂).hom := rfl
    rw [hpre, Category.id_comp, hmate] at hm; exact hm.symm
  slice_lhs 3 4 => rw [h1]
  slice_lhs 2 3 => rw [h2]
  simp only [Category.assoc]

lemma exactLeftStarMap_comp_preComp_leftDualIso {a₁ x b₁ b₂ y : C}
    (pa : VExactPairing V a₁ x) (pb₁ : VExactPairing V b₁ y) (pb₂ : VExactPairing V b₂ y) :
    exactLeftStarMap V pa pb₂ ≫ preCompHom V a₁ (leftDualIso V pb₁ pb₂).hom =
      exactLeftStarMap V pa pb₁ := by
  let v := (leftDualIso V pb₁ pb₂).hom
  let vi := (leftDualIso V pb₁ pb₂).inv
  have hcoev : unitComp V pb₂.coev (unitTensor V vi (eId V y)) = pb₁.coev := by
    change unitComp V pb₂.coev (unitTensor V (leftDualIso V pb₂ pb₁).hom (eId V y)) = pb₁.coev
    exact leftDualIso_hom_coev V pb₂ pb₁
  have hw : @vRightMate V _ _ _ C _ b₂ y b₁ y pb₂ pb₁ vi = eId V y := by
    have h1 : @vRightMate V _ _ _ C _ b₂ y b₁ y pb₂ pb₁ vi = (rightDualIso V pb₁ pb₁).hom := by
      apply rightDualIso_unique_of_coev V pb₁ pb₁
      exact (vCoev_comp_vRightMate V (pa := pb₂) (pb := pb₁) vi).trans hcoev
    have h2 : eId V y = (rightDualIso V pb₁ pb₁).hom := by
      apply rightDualIso_unique_of_coev V pb₁ pb₁
      rw [unitTensor_eId, unitComp_eId_right]
    exact h1.trans h2.symm
  have hm := @vTensorRightHomIso_natural_mid V _ _ _ C _ (vUnit V C) a₁ b₂ b₁ y y pb₁ pb₂ vi
  have hrhs : postCompHom V (vUnit V C) (unitTensor V (eId V a₁)
      (@vRightMate V _ _ _ C _ b₂ y b₁ y pb₂ pb₁ vi)) = 𝟙 _ := by
    rw [hw, unitTensor_eId, postCompHom_eId]
  rw [hrhs, Category.comp_id] at hm
  have hinv : (@vTensorRightHomIso V _ _ _ C _ (vUnit V C) a₁ b₁ y pb₁).inv ≫
      preCompHom V a₁ (unitTensor V (eId V (vUnit V C)) vi) =
      (@vTensorRightHomIso V _ _ _ C _ (vUnit V C) a₁ b₂ y pb₂).inv := by
    rw [Iso.inv_comp_eq, Iso.eq_comp_inv]; exact hm
  have hcomp : preCompHom V a₁ (unitTensor V (eId V (vUnit V C)) vi) ≫
      eHomCast V (vUnit_tensor V b₂) rfl ≫ preCompHom V a₁ v ≫
      eHomCast V (vUnit_tensor V b₁).symm rfl = 𝟙 _ := by
    rw [eHomCast_preCompHom'_assoc, eHomCast_rfl, Category.id_comp, ← preCompHom_eHomCast_dom',
      Category.assoc, eHomCast_trans, preCompHom_comp]
    have hunit : unitComp V (v ≫ eHomCast V (vUnit_tensor V b₁).symm (vUnit_tensor V b₂).symm)
        (unitTensor V (eId V (vUnit V C)) vi) = eId V (vTensor V (vUnit V C) b₁) := by
      have hvi : unitTensor V (eId V (vUnit V C)) vi ≫
          eHomCast V (vUnit_tensor V b₂) rfl = vi ≫ eHomCast V rfl (vUnit_tensor V b₁).symm := by
        conv_rhs => rw [← unitTensor_eId_vUnit_left V vi]
        simp only [Category.assoc, eHomCast_trans]
      rw [unitComp_eHomCast_left', hvi, unitComp_eHomCast_right']
      have hid : unitComp V v vi = eId V b₁ := by
        rw [unitComp_def]; exact (leftDualIso V pb₁ pb₂).hom_inv_id
      rw [hid, Category.assoc, eHomCast_trans, eId_comp_eHomCast]
    rw [hunit, preCompHom_eId]
  have hinv2 : (@vTensorRightHomIso V _ _ _ C _ (vUnit V C) a₁ b₂ y pb₂).inv ≫
      eHomCast V (vUnit_tensor V b₂) rfl ≫ preCompHom V a₁ v =
      (@vTensorRightHomIso V _ _ _ C _ (vUnit V C) a₁ b₁ y pb₁).inv ≫
        eHomCast V (vUnit_tensor V b₁) rfl := by
    have hc : preCompHom V a₁ (unitTensor V (eId V (vUnit V C)) vi) ≫
        eHomCast V (vUnit_tensor V b₂) rfl ≫ preCompHom V a₁ v =
        eHomCast V (vUnit_tensor V b₁) rfl := by
      have h0 := congrArg (· ≫ eHomCast V (vUnit_tensor V b₁) rfl) hcomp
      simpa only [Category.assoc, eHomCast_trans, eHomCast_rfl, Category.comp_id,
        Category.id_comp] using h0
    rw [← hinv]; simp only [Category.assoc] at hc ⊢; rw [hc]
  rw [← exactLeftStarIso_hom, ← exactLeftStarIso_hom]
  dsimp only [exactLeftStarIso, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, eHomCastIso_hom]
  slice_lhs 3 5 => rw [hinv2]

lemma exactRightStarMap_comp_postComp_rightDualIso {a a₁' a₂' b b' : C}
    (pa₁ : VExactPairing V a a₁') (pa₂ : VExactPairing V a a₂') (pb : VExactPairing V b b') :
    exactRightStarMap V pa₁ pb ≫ postCompHom V b' (rightDualIso V pa₁ pa₂).hom =
      exactRightStarMap V pa₂ pb := by
  rw [← exactRightStarIso_hom, ← exactRightStarIso_hom]
  dsimp only [exactRightStarIso, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, eHomCastIso_hom]
  rw [eHomCast_dom_postCompHom']
  have h1 : (@vTensorLeftHomIso V _ _ _ C _ b b' (vUnit V C) a₁' pb).inv ≫
      postCompHom V (vTensor V b' (vUnit V C)) (rightDualIso V pa₁ pa₂).hom =
      postCompHom V (vUnit V C) (unitTensor V (eId V b) (rightDualIso V pa₁ pa₂).hom) ≫
        (@vTensorLeftHomIso V _ _ _ C _ b b' (vUnit V C) a₂' pb).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact vTensorLeftHomIso_natural_cod V b b' (vUnit V C) (rightDualIso V pa₁ pa₂).hom
  have h2 : (@vTensorRightHomIso V _ _ _ C _ (vUnit V C) b a a₁' pa₁).hom ≫
      postCompHom V (vUnit V C) (unitTensor V (eId V b) (rightDualIso V pa₁ pa₂).hom) =
      (@vTensorRightHomIso V _ _ _ C _ (vUnit V C) b a a₂' pa₂).hom := by
    have hm := @vTensorRightHomIso_natural_mid V _ _ _ C _ (vUnit V C) b a a a₂' a₁' pa₁ pa₂
      (eId V a)
    have hpre : preCompHom V b (unitTensor V (eId V (vUnit V C)) (eId V a)) = 𝟙 _ := by
      rw [unitTensor_eId, preCompHom_eId]
    have hmate : @vRightMate V _ _ _ C _ a a₂' a a₁' pa₂ pa₁ (eId V a) =
        (rightDualIso V pa₁ pa₂).hom := rfl
    rw [hpre, Category.id_comp, hmate] at hm; exact hm.symm
  slice_lhs 3 4 => rw [h1]
  slice_lhs 2 3 => rw [h2]
  simp only [Category.assoc]

lemma exactRightStarMap_comp_preComp_rightDualIso {a a' b b₁' b₂' : C}
    (pa : VExactPairing V a a') (pb₁ : VExactPairing V b b₁') (pb₂ : VExactPairing V b b₂') :
    exactRightStarMap V pa pb₂ ≫ preCompHom V a' (rightDualIso V pb₁ pb₂).hom =
      exactRightStarMap V pa pb₁ := by
  let v := (rightDualIso V pb₁ pb₂).hom
  let vi := (rightDualIso V pb₁ pb₂).inv
  have hcoev : unitComp V pb₂.coev (unitTensor V (eId V b) vi) = pb₁.coev := by
    change unitComp V pb₂.coev (unitTensor V (eId V b) (rightDualIso V pb₂ pb₁).hom) = pb₁.coev
    exact rightDualIso_hom_coev V pb₂ pb₁
  have hw : @vLeftMate V _ _ _ C _ b₂' b b₁' b pb₂ pb₁ vi = eId V b := by
    have h1 : @vLeftMate V _ _ _ C _ b₂' b b₁' b pb₂ pb₁ vi = (leftDualIso V pb₁ pb₁).hom := by
      apply leftDualIso_unique_of_coev V pb₁ pb₁
      exact (vCoev_comp_vLeftMate V (pa := pb₂) (pb := pb₁) vi).trans hcoev
    have h2 : eId V b = (leftDualIso V pb₁ pb₁).hom := by
      apply leftDualIso_unique_of_coev V pb₁ pb₁
      rw [unitTensor_eId, unitComp_eId_right]
    exact h1.trans h2.symm
  have hm := @vTensorLeftHomIso_natural_mid V _ _ _ C _ b b b₂' b₁' (vUnit V C) a' pb₁ pb₂ vi
  have hrhs : postCompHom V (vUnit V C) (unitTensor V
      (@vLeftMate V _ _ _ C _ b₂' b b₁' b pb₂ pb₁ vi) (eId V a')) = 𝟙 _ := by
    rw [hw, unitTensor_eId, postCompHom_eId]
  rw [hrhs, Category.comp_id] at hm
  have hinv : (@vTensorLeftHomIso V _ _ _ C _ b b₁' (vUnit V C) a' pb₁).inv ≫
      preCompHom V a' (unitTensor V vi (eId V (vUnit V C))) =
      (@vTensorLeftHomIso V _ _ _ C _ b b₂' (vUnit V C) a' pb₂).inv := by
    rw [Iso.inv_comp_eq, Iso.eq_comp_inv]; exact hm
  have hcomp : preCompHom V a' (unitTensor V vi (eId V (vUnit V C))) ≫
      eHomCast V (tensor_vUnit V b₂') rfl ≫ preCompHom V a' v ≫
      eHomCast V (tensor_vUnit V b₁').symm rfl = 𝟙 _ := by
    rw [eHomCast_preCompHom'_assoc, eHomCast_rfl, Category.id_comp, ← preCompHom_eHomCast_dom',
      Category.assoc, eHomCast_trans, preCompHom_comp]
    have hunit : unitComp V (v ≫ eHomCast V (tensor_vUnit V b₁').symm (tensor_vUnit V b₂').symm)
        (unitTensor V vi (eId V (vUnit V C))) = eId V (vTensor V b₁' (vUnit V C)) := by
      have hvi : unitTensor V vi (eId V (vUnit V C)) ≫
          eHomCast V (tensor_vUnit V b₂') rfl = vi ≫ eHomCast V rfl (tensor_vUnit V b₁').symm := by
        conv_rhs => rw [← unitTensor_eId_vUnit_right V vi]
        simp only [Category.assoc, eHomCast_trans]
      rw [unitComp_eHomCast_left', hvi, unitComp_eHomCast_right']
      have hid : unitComp V v vi = eId V b₁' := by
        rw [unitComp_def]; exact (rightDualIso V pb₁ pb₂).hom_inv_id
      rw [hid, Category.assoc, eHomCast_trans, eId_comp_eHomCast]
    rw [hunit, preCompHom_eId]
  have hinv2 : (@vTensorLeftHomIso V _ _ _ C _ b b₂' (vUnit V C) a' pb₂).inv ≫
      eHomCast V (tensor_vUnit V b₂') rfl ≫ preCompHom V a' v =
      (@vTensorLeftHomIso V _ _ _ C _ b b₁' (vUnit V C) a' pb₁).inv ≫
        eHomCast V (tensor_vUnit V b₁') rfl := by
    have hc : preCompHom V a' (unitTensor V vi (eId V (vUnit V C))) ≫
        eHomCast V (tensor_vUnit V b₂') rfl ≫ preCompHom V a' v =
        eHomCast V (tensor_vUnit V b₁') rfl := by
      have h0 := congrArg (· ≫ eHomCast V (tensor_vUnit V b₁') rfl) hcomp
      simpa only [Category.assoc, eHomCast_trans, eHomCast_rfl, Category.comp_id,
        Category.id_comp] using h0
    rw [← hinv]; simp only [Category.assoc] at hc ⊢; rw [hc]
  rw [← exactRightStarIso_hom, ← exactRightStarIso_hom]
  dsimp only [exactRightStarIso, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, eHomCastIso_hom]
  slice_lhs 3 5 => rw [hinv2]

end DualIsoNaturality

section DualIsoCompat

variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} [VMonoidalCategory V C]

private lemma leftDualIso_tensor_aux {a a' a'' b b' b'' : C}
    (pa : VExactPairing V a a') (qa : VExactPairing V a'' a')
    (pb : VExactPairing V b b') (qb : VExactPairing V b'' b') :
    unitTensor V (leftDualIso V pa qa).hom (leftDualIso V pb qb).hom =
      (leftDualIso V (VExactPairing.tensor V pa pb) (VExactPairing.tensor V qa qb)).hom := by
  let ua := (leftDualIso V pa qa).hom
  let ub := (leftDualIso V pb qb).hom
  have hca : unitComp V pa.coev (unitTensor V ua (eId V a')) = qa.coev :=
    leftDualIso_hom_coev V pa qa
  have hcb : unitComp V pb.coev (unitTensor V ub (eId V b')) = qb.coev :=
    leftDualIso_hom_coev V pb qb
  apply leftDualIso_unique_of_coev
  change unitComp V (unitComp V pa.coev (unitTensor V (unitTensor V (eId V a) pb.coev)
      (eId V a') ≫ eHomCast V _ _))
      (unitTensor V (unitTensor V ua ub) (eId V (vTensor V b' a'))) =
    unitComp V qa.coev (unitTensor V (unitTensor V (eId V a'') qb.coev) (eId V a') ≫
      eHomCast V _ _)
  rw [← unitTensor_eId V b' a', ← unitTensor_assoc]
  have hsplit : unitTensor V (unitTensor V (unitTensor V ua ub) (eId V b')) (eId V a') =
      unitTensor V (unitTensor V ua (unitTensor V ub (eId V b')) ≫
        eHomCast V (vTensor_assoc V a b b').symm (vTensor_assoc V a'' b'' b').symm) (eId V a') := by
    rw [← unitTensor_assoc]
    simp only [Category.assoc, eHomCast_trans, eHomCast_rfl, Category.comp_id]
  have hleft_u : unitComp V pa.coev
      (unitTensor V (unitTensor V ua (eId V (vUnit V C))) (eId V a') ≫
        eHomCast V (congrArg (vTensor V · a') (tensor_vUnit V a))
          (congrArg (vTensor V · a') (tensor_vUnit V a''))) = qa.coev := by
    have hu : unitTensor V (unitTensor V ua (eId V (vUnit V C))) (eId V a') ≫
        eHomCast V (congrArg (vTensor V · a') (tensor_vUnit V a))
          (congrArg (vTensor V · a') (tensor_vUnit V a'')) =
        unitTensor V ua (eId V a') := by
      rw [← unitTensor_eHomCast_left' (V := V) (ha := tensor_vUnit V a) (hc := tensor_vUnit V a''),
        unitTensor_eId_vUnit_right]
    rw [hu]; exact hca
  have heq : unitComp V
      (unitTensor V (unitTensor V (eId V a) pb.coev) (eId V a') ≫
        eHomCast V (congrArg (vTensor V · a') (tensor_vUnit V a))
          ((congrArg (vTensor V · a') (vTensor_assoc V a b b').symm).trans
            (vTensor_assoc V (vTensor V a b) b' a')))
      (unitTensor V (unitTensor V ua (unitTensor V ub (eId V b'))) (eId V a') ≫
        eHomCast V ((congrArg (vTensor V · a') (vTensor_assoc V a b b').symm).trans
            (vTensor_assoc V (vTensor V a b) b' a'))
          ((congrArg (vTensor V · a') (vTensor_assoc V a'' b'' b').symm).trans
            (vTensor_assoc V (vTensor V a'' b'') b' a'))) =
      unitComp V
        (unitTensor V (unitTensor V ua (eId V (vUnit V C))) (eId V a') ≫
          eHomCast V (congrArg (vTensor V · a') (tensor_vUnit V a))
            (congrArg (vTensor V · a') (tensor_vUnit V a'')))
        (unitTensor V (unitTensor V (eId V a'') qb.coev) (eId V a') ≫
          eHomCast V (congrArg (vTensor V · a') (tensor_vUnit V a''))
            ((congrArg (vTensor V · a') (vTensor_assoc V a'' b'' b').symm).trans
              (vTensor_assoc V (vTensor V a'' b'') b' a'))) := by
    conv_lhs => rw [unitComp_eHomCast_mid', unitComp_eHomCast_right', unitComp_eHomCast_left',
      eHomCast_rfl, Category.comp_id]
    conv_rhs => rw [unitComp_eHomCast_mid', unitComp_eHomCast_right', unitComp_eHomCast_left',
      eHomCast_rfl, Category.comp_id]
    congr 1; congr 1
    simp only [unitTensor_unitComp_interchange, unitComp_eId_left, unitComp_eId_right, hcb]
  rw [hsplit, unitTensor_eHomCast_left', Category.assoc, eHomCast_trans, unitComp_assoc, heq,
    ← unitComp_assoc, hleft_u]

private lemma rightDualIso_tensor_aux {a a' a'' b b' b'' : C}
    (pa : VExactPairing V a a') (qa : VExactPairing V a a'')
    (pb : VExactPairing V b b') (qb : VExactPairing V b b'') :
    unitTensor V (rightDualIso V pb qb).hom (rightDualIso V pa qa).hom =
      (rightDualIso V (VExactPairing.tensor V pa pb) (VExactPairing.tensor V qa qb)).hom := by
  let ua := (rightDualIso V pa qa).hom
  let ub := (rightDualIso V pb qb).hom
  have hca : unitComp V pa.coev (unitTensor V (eId V a) ua) = qa.coev :=
    rightDualIso_hom_coev V pa qa
  have hcb : unitComp V pb.coev (unitTensor V (eId V b) ub) = qb.coev :=
    rightDualIso_hom_coev V pb qb
  apply rightDualIso_unique_of_coev
  change unitComp V (unitComp V pa.coev (unitTensor V (unitTensor V (eId V a) pb.coev)
      (eId V a') ≫ eHomCast V _ _))
      (unitTensor V (eId V (vTensor V a b)) (unitTensor V ub ua)) =
    unitComp V qa.coev (unitTensor V (unitTensor V (eId V a) qb.coev) (eId V a'') ≫
      eHomCast V _ _)
  rw [← unitTensor_eId V a b, unitTensor_assoc' V (eId V a) (eId V b) (unitTensor V ub ua),
    ← unitTensor_assoc V (eId V b) ub ua, unitTensor_eHomCast_right',
    ← unitTensor_assoc V (eId V a) (unitTensor V (eId V b) ub) ua,
    Category.assoc, Category.assoc, eHomCast_trans, eHomCast_trans]
  have hmid : unitComp V (unitTensor V (unitTensor V (eId V a) pb.coev) (eId V a'))
      (unitTensor V (unitTensor V (eId V a) (unitTensor V (eId V b) ub)) ua) =
      unitComp V (unitTensor V (unitTensor V (eId V a) (eId V (vUnit V C))) ua)
        (unitTensor V (unitTensor V (eId V a) qb.coev) (eId V a'')) := by
    simp only [unitTensor_unitComp_interchange, unitComp_eId_left, unitComp_eId_right, hcb]
  have hcast : unitComp V
      (unitTensor V (unitTensor V (eId V a) pb.coev) (eId V a') ≫
        eHomCast V (congrArg (vTensor V · a') (tensor_vUnit V a))
          ((congrArg (vTensor V · a') (vTensor_assoc V a b b').symm).trans
            (vTensor_assoc V (vTensor V a b) b' a')))
      (unitTensor V (unitTensor V (eId V a) (unitTensor V (eId V b) ub)) ua ≫
        eHomCast V ((congrArg (vTensor V · a') (vTensor_assoc V a b b').symm).trans
            (vTensor_assoc V (vTensor V a b) b' a'))
          ((congrArg (vTensor V · a'') (vTensor_assoc V a b b'').symm).trans
            (vTensor_assoc V (vTensor V a b) b'' a''))) =
      unitComp V
        (unitTensor V (unitTensor V (eId V a) (eId V (vUnit V C))) ua ≫
          eHomCast V (congrArg (vTensor V · a') (tensor_vUnit V a))
            (congrArg (vTensor V · a'') (tensor_vUnit V a)))
        (unitTensor V (unitTensor V (eId V a) qb.coev) (eId V a'') ≫
          eHomCast V (congrArg (vTensor V · a'') (tensor_vUnit V a))
            ((congrArg (vTensor V · a'') (vTensor_assoc V a b b'').symm).trans
              (vTensor_assoc V (vTensor V a b) b'' a''))) := by
    conv_lhs => rw [unitComp_eHomCast_mid', unitComp_eHomCast_right', unitComp_eHomCast_left',
      eHomCast_rfl, Category.comp_id]
    conv_rhs => rw [unitComp_eHomCast_mid', unitComp_eHomCast_right', unitComp_eHomCast_left',
      eHomCast_rfl, Category.comp_id]
    congr 1; congr 1
  have hleft_u : unitComp V pa.coev
      (unitTensor V (unitTensor V (eId V a) (eId V (vUnit V C))) ua ≫
        eHomCast V (congrArg (vTensor V · a') (tensor_vUnit V a))
          (congrArg (vTensor V · a'') (tensor_vUnit V a))) = qa.coev := by
    have hu : unitTensor V (unitTensor V (eId V a) (eId V (vUnit V C))) ua ≫
        eHomCast V (congrArg (vTensor V · a') (tensor_vUnit V a))
          (congrArg (vTensor V · a'') (tensor_vUnit V a)) =
        unitTensor V (eId V a) ua := by
      rw [unitTensor_eId,
        ← unitTensor_eHomCast_left' (V := V) (ha := tensor_vUnit V a) (hc := tensor_vUnit V a),
        eId_comp_eHomCast]
    rw [hu]; exact hca
  rw [unitComp_assoc, hcast, ← unitComp_assoc, hleft_u]

private lemma leftDualIso_tensor_compat_core {a b ra rb lra lrb xr xlr : C}
    (pa : VExactPairing V a ra) (pb : VExactPairing V b rb)
    (qa : VExactPairing V lra ra) (qb : VExactPairing V lrb rb)
    (p1 : VExactPairing V (vTensor V a b) xr) (p2 : VExactPairing V xlr xr)
    (hr : xr = vTensor V rb ra) (hl : xlr = vTensor V lra lrb)
    (h1 : p1.coev = (VExactPairing.tensor V pa pb).coev ≫
      eHomCast V rfl (congrArg (vTensor V (vTensor V a b)) hr.symm))
    (h2 : p2.coev = (VExactPairing.tensor V qa qb).coev ≫
      eHomCast V rfl (congrArg₂ (vTensor V) hl.symm hr.symm)) :
    unitTensor V (leftDualIso V pa qa).hom (leftDualIso V pb qb).hom ≫
        eHomCast V rfl hl.symm =
      (leftDualIso V p1 p2).hom := by
  subst hr hl
  simp only [eHomCast_rfl, Category.comp_id] at h1 h2 ⊢
  apply leftDualIso_unique_of_coev V p1 p2
  rw [h1, h2, leftDualIso_tensor_aux V pa qa pb qb]
  exact leftDualIso_hom_coev V _ _

private lemma left_coev_vTensor_of_eq [RigidVMonoidal V C] [StrictVDualPairings V C]
    {x a b : C} (hx : x = vTensor V a b) :
    (instVExactPairingLeftDual V x).coev =
      (VExactPairing.tensor V (instVExactPairingLeftDual V b)
          (instVExactPairingLeftDual V a)).coev ≫
        eHomCast V rfl (congrArg₂ (vTensor V)
          ((congrArg (leftDual V) hx).trans (StrictVDuals.leftDual_vTensor (V := V) a b)).symm
          hx.symm) := by
  subst hx
  exact (StrictVDualPairings.left_coev_vTensor (V := V) a b).trans rfl

lemma leftDualIso_tensor_compat [RigidVMonoidal V C] [StrictVDualPairings V C]
    (a b : C) :
    let u (x : C) := (leftDualIso V (instVExactPairingRightDual V x)
      (instVExactPairingLeftDual V (rightDual V x))).hom
    unitTensor V (u a) (u b) ≫
        eHomCast V rfl ((congrArg (leftDual V) (StrictVDuals.rightDual_vTensor (V := V) a b)).trans
          (StrictVDuals.leftDual_vTensor (V := V) (rightDual V b) (rightDual V a))).symm =
      u (vTensor V a b) :=
  leftDualIso_tensor_compat_core V
    (instVExactPairingRightDual V a) (instVExactPairingRightDual V b)
    (instVExactPairingLeftDual V (rightDual V a)) (instVExactPairingLeftDual V (rightDual V b))
    (instVExactPairingRightDual V (vTensor V a b))
    (instVExactPairingLeftDual V (rightDual V (vTensor V a b)))
    (StrictVDuals.rightDual_vTensor (V := V) a b)
    ((congrArg (leftDual V) (StrictVDuals.rightDual_vTensor (V := V) a b)).trans
      (StrictVDuals.leftDual_vTensor (V := V) (rightDual V b) (rightDual V a)))
    (StrictVDualPairings.right_coev_vTensor (V := V) a b)
    (left_coev_vTensor_of_eq V (StrictVDuals.rightDual_vTensor (V := V) a b))

private lemma rightDualIso_tensor_compat_core {a b la lb rla rlb xl xrl : C}
    (pa : VExactPairing V la a) (pb : VExactPairing V lb b)
    (qa : VExactPairing V la rla) (qb : VExactPairing V lb rlb)
    (p1 : VExactPairing V xl (vTensor V a b)) (p2 : VExactPairing V xl xrl)
    (hl : xl = vTensor V lb la) (hr : xrl = vTensor V rla rlb)
    (h1 : p1.coev = (VExactPairing.tensor V pb pa).coev ≫
      eHomCast V rfl (congrArg (vTensor V · (vTensor V a b)) hl.symm))
    (h2 : p2.coev = (VExactPairing.tensor V qb qa).coev ≫
      eHomCast V rfl (congrArg₂ (vTensor V) hl.symm hr.symm)) :
    unitTensor V (rightDualIso V pa qa).hom (rightDualIso V pb qb).hom ≫
        eHomCast V rfl hr.symm =
      (rightDualIso V p1 p2).hom := by
  subst hl hr
  simp only [eHomCast_rfl, Category.comp_id] at h1 h2 ⊢
  apply rightDualIso_unique_of_coev V p1 p2
  rw [h1, h2, rightDualIso_tensor_aux V pb qb pa qa]
  exact rightDualIso_hom_coev V _ _

private lemma right_coev_vTensor_of_eq [RigidVMonoidal V C] [StrictVDualPairings V C]
    {x a b : C} (hx : x = vTensor V a b) :
    (instVExactPairingRightDual V x).coev =
      (VExactPairing.tensor V (instVExactPairingRightDual V a)
          (instVExactPairingRightDual V b)).coev ≫
        eHomCast V rfl (congrArg₂ (vTensor V) hx.symm
          ((congrArg (rightDual V) hx).trans
            (StrictVDuals.rightDual_vTensor (V := V) a b)).symm) := by
  subst hx
  exact (StrictVDualPairings.right_coev_vTensor (V := V) a b).trans rfl

lemma rightDualIso_tensor_compat [RigidVMonoidal V C] [StrictVDualPairings V C]
    (a b : C) :
    let u (x : C) := (rightDualIso V (instVExactPairingLeftDual V x)
      (instVExactPairingRightDual V (leftDual V x))).hom
    unitTensor V (u a) (u b) ≫
        eHomCast V rfl ((congrArg (rightDual V) (StrictVDuals.leftDual_vTensor (V := V) a b)).trans
          (StrictVDuals.rightDual_vTensor (V := V) (leftDual V b) (leftDual V a))).symm =
      u (vTensor V a b) :=
  rightDualIso_tensor_compat_core V
    (instVExactPairingLeftDual V a) (instVExactPairingLeftDual V b)
    (instVExactPairingRightDual V (leftDual V a)) (instVExactPairingRightDual V (leftDual V b))
    (instVExactPairingLeftDual V (vTensor V a b))
    (instVExactPairingRightDual V (leftDual V (vTensor V a b)))
    (StrictVDuals.leftDual_vTensor (V := V) a b)
    ((congrArg (rightDual V) (StrictVDuals.leftDual_vTensor (V := V) a b)).trans
      (StrictVDuals.rightDual_vTensor (V := V) (leftDual V b) (leftDual V a)))
    (StrictVDualPairings.left_coev_vTensor (V := V) a b)
    (right_coev_vTensor_of_eq V (StrictVDuals.leftDual_vTensor (V := V) a b))

private lemma eqToHom_rotHom_odd_of_symm_eHomCast {k : ℤ} (hk : Odd k) {x₁ y₁ : C}
    {X₂ Y₂ : Rotate V k k C} (hx : Rotate.of V k k x₁ = X₂) (hy : Rotate.of V k k y₁ = Y₂)
    (hxt : x₁ = X₂.to) (hyt : y₁ = Y₂.to) :
    eqToHom (rotHom_odd_of V hk x₁ y₁).symm ≫ eHomCast V hx hy =
      eHomCast V hyt hxt ≫ eqToHom (rotHom_odd V hk X₂ Y₂).symm := by
  subst hx hy
  change eqToHom (rotHom_odd_of V hk x₁ y₁).symm ≫ eHomCast V rfl rfl =
    eHomCast V (rfl : y₁ = y₁) (rfl : x₁ = x₁) ≫ eqToHom (rotHom_odd_of V hk x₁ y₁).symm
  rw [eHomCast_rfl, eHomCast_rfl, Category.comp_id, Category.id_comp]

lemma strict_comp_tensorator_hom {X : Type u₁} {Y : Type u₂}
    [VMonoidalCategory V X] [VMonoidalCategory V Y]
    (F : VMonoidalFunctor V X Y) (G : VMonoidalFunctor V Y X)
    (hF : F.IsStrict) (hG : G.IsStrict) (a b : X) :
    (λ_ (𝟙_ V)).inv ≫ gradedComp V ((F.tensorator a b).hom ≫ G.map _ _)
        (G.tensorator (F.obj a) (F.obj b)).hom =
      eId V (G.obj (F.obj (vTensor V a b))) ≫
        eHomCast V rfl ((congrArg G.obj (hF.1 a b)).trans (hG.1 (F.obj a) (F.obj b))) := by
  apply homOf_injective
  have hmap : ∀ {c d : Y} (f : 𝟙_ V ⟶ (c ⟶[V] d)),
      ForgetEnrichment.homOf V (f ≫ G.map c d) =
        G.toEnrichedFunctor.forget.map (ForgetEnrichment.homOf V f) := fun _ ↦ rfl
  simp only [homOf_gradedComp, hmap, hF.2 a b, hG.2 (F.obj a) (F.obj b),
    homOf_eId_eHomCast, eqToHom_map, EnrichedFunctor.forget_obj, eqToHom_trans]

lemma leftDualStarMap_eq_exact [LeftRigidVMonoidal V C] (a b : C) :
    leftDualStarMap V a b =
      exactLeftStarMap V (instVExactPairingLeftDual V a) (instVExactPairingLeftDual V b) :=
  (leftDualStarMap_eq_formula V a b).trans (exactLeftStarMap_eq_formula V _ _).symm

lemma rightDualStarMap_eq_exact [RightRigidVMonoidal V C] (a b : C) :
    rightDualStarMap V a b =
      exactRightStarMap V (instVExactPairingRightDual V a) (instVExactPairingRightDual V b) :=
  (rightDualStarMap_eq_formula V a b).trans (exactRightStarMap_eq_formula V _ _).symm

lemma eHomCast_comp_leftDualStarMap [LeftRigidVMonoidal V C] {a₁ a₂ b₁ b₂ : C}
    (ha : a₁ = a₂) (hb : b₁ = b₂) :
    eHomCast V ha hb ≫ leftDualStarMap V a₂ b₂ =
      leftDualStarMap V a₁ b₁ ≫
        eHomCast V (congrArg (leftDual V) hb) (congrArg (leftDual V) ha) := by
  subst ha hb; simp

lemma eqToHom_rotHom_odd_of_symm_eHomCast_pub {k : ℤ} (hk : Odd k) {x₁ y₁ : C}
    {X₂ Y₂ : Rotate V k k C} (hx : Rotate.of V k k x₁ = X₂) (hy : Rotate.of V k k y₁ = Y₂)
    (hxt : x₁ = X₂.to) (hyt : y₁ = Y₂.to) :
    eqToHom (rotHom_odd_of V hk x₁ y₁).symm ≫ eHomCast V hx hy =
      eHomCast V hyt hxt ≫ eqToHom (rotHom_odd V hk X₂ Y₂).symm :=
  eqToHom_rotHom_odd_of_symm_eHomCast V (k := k) hk hx hy hxt hyt

lemma eHomCast_comp_rightDualStarMap [RightRigidVMonoidal V C] {a₁ a₂ b₁ b₂ : C}
    (ha : a₁ = a₂) (hb : b₁ = b₂) :
    eHomCast V ha hb ≫ rightDualStarMap V a₂ b₂ =
      rightDualStarMap V a₁ b₁ ≫
        eHomCast V (congrArg (rightDual V) hb) (congrArg (rightDual V) ha) := by
  subst ha hb; simp

end DualIsoCompat

section DualFunctorsAndEquivs

variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable (C : Type u₁) [VMonoidalCategory V C] [RigidVMonoidal V C] [StrictVDualPairings V C]

lemma rightDualStarMap_tensor_vUnit_compat (a b c d : C)
    (hx : rightDual V (vTensor V a b) = vTensor V (rightDual V b) (rightDual V a))
    (hy : rightDual V (vTensor V c d) = vTensor V (rightDual V d) (rightDual V c)) :
    rightDualStarMap V (vTensor V a b) (vTensor V c d) ≫ eHomCast V hy hx =
      exactRightStarMap V
        (VExactPairing.tensor V (instVExactPairingRightDual V a) (instVExactPairingRightDual V b))
        (VExactPairing.tensor V (instVExactPairingRightDual V c)
          (instVExactPairingRightDual V d)) := by
  have h := exactRightStarMap_congr V
    (VExactPairing.tensor V (instVExactPairingRightDual V a) (instVExactPairingRightDual V b))
    (instVExactPairingRightDual V (vTensor V a b))
    (VExactPairing.tensor V (instVExactPairingRightDual V c) (instVExactPairingRightDual V d))
    (instVExactPairingRightDual V (vTensor V c d))
    hx.symm hy.symm
    (StrictVDualPairings.right_coev_vTensor a b)
    (StrictVDualPairings.right_ev_vTensor c d)
  rw [← rightDualStarMap_eq_exact] at h
  rw [h, Category.assoc, eHomCast_trans, eHomCast_rfl, Category.comp_id]

lemma leftDualStarMap_tensor_vUnit_compat (a b c d : C)
    (hx : leftDual V (vTensor V a b) = vTensor V (leftDual V b) (leftDual V a))
    (hy : leftDual V (vTensor V c d) = vTensor V (leftDual V d) (leftDual V c)) :
    leftDualStarMap V (vTensor V a b) (vTensor V c d) ≫ eHomCast V hy hx =
      exactLeftStarMap V
        (VExactPairing.tensor V (instVExactPairingLeftDual V b) (instVExactPairingLeftDual V a))
        (VExactPairing.tensor V (instVExactPairingLeftDual V d)
          (instVExactPairingLeftDual V c)) := by
  have h := exactLeftStarMap_congr V
    (VExactPairing.tensor V (instVExactPairingLeftDual V b) (instVExactPairingLeftDual V a))
    (instVExactPairingLeftDual V (vTensor V a b))
    (VExactPairing.tensor V (instVExactPairingLeftDual V d) (instVExactPairingLeftDual V c))
    (instVExactPairingLeftDual V (vTensor V c d))
    hx.symm hy.symm
    (StrictVDualPairings.left_coev_vTensor a b)
    (StrictVDualPairings.left_ev_vTensor c d)
  rw [← leftDualStarMap_eq_exact] at h
  rw [h, Category.assoc, eHomCast_trans, eHomCast_rfl, Category.comp_id]

lemma rightDual_vTensor_eq (a b : C) :
    Rotate.of V 1 1 (rightDual V (vTensor V a b)) =
      vTensor V (Rotate.of V 1 1 (rightDual V a)) (Rotate.of V 1 1 (rightDual V b)) :=
  Rotate.ext ((StrictVDuals.rightDual_vTensor (V := V) a b).trans
    (rotTensor_odd_of_to V odd_one (rightDual V a) (rightDual V b)).symm)

/-- The strict $\mathcal{V}$-monoidal right-predual functor
$*_{\mathrm{R}} : \mathcal{C} \to \mathcal{C}^{\mathrm{rot}}$ (Rigidity,
`enriched.tex:1545-1565`) sending $c \mapsto c_*$ and $f \mapsto \text{rightDualStarMap}$. -/
@[expose] noncomputable def rightDualFunctor : VMonoidalFunctor V C (CRot V C) :=
  VMonoidalFunctor.mkStrictOfSeparate
    { obj := fun c ↦ Rotate.of V 1 1 (rightDual V c)
      map := fun a b ↦ rightDualStarMap V a b ≫
        eqToHom (rotHom_odd_of V odd_one (rightDual V a) (rightDual V b)).symm
      map_id := fun a ↦ by
        rw [rotate_eId_odd_of_eq V odd_one, ← Category.assoc, eId_comp_rightDualStarMap]
      map_comp := fun a b c ↦ by
        have hten : ∀ {A₁ A₂ B₁ B₂ : V} (ha : A₁ = A₂) (hb : B₁ = B₂),
            eqToHom (congrArg₂ (· ⊗ ·) ha hb) = eqToHom ha ⊗ₘ eqToHom hb := fun ha hb ↦ by
          subst ha hb; simp
        rw [eComp_rotate_odd_one_of, eComp_comp_rightDualStarMap_assoc V a b c]
        symm
        rw [← Category.assoc _ (eqToHom _),
          hten (rotHom_odd_of V odd_one (rightDual V a) (rightDual V b))
            (rotHom_odd_of V odd_one (rightDual V b) (rightDual V c)),
          tensorHom_comp_tensorHom]
        simp only [Category.assoc]
        rw [eqToHom_trans, eqToHom_refl, Category.comp_id,
          eqToHom_trans, eqToHom_refl, Category.comp_id] }
    (Rotate.ext (StrictVDuals.rightDual_vUnit (V := V) (C := C)))
    (rightDual_vTensor_eq V C)
    (fun a b c ↦ by
      dsimp only [EnrichedFunctor.map, EnrichedFunctor.obj]
      rw [Category.assoc, tensorRightHom_rotate_odd_of V odd_one]
      rw [Category.assoc (rightDualStarMap V a c), ← Category.assoc (eqToHom _),
        eqToHom_trans, eqToHom_refl, Category.id_comp]
      have hcast := eqToHom_rotHom_odd_of_symm_eHomCast_pub V odd_one
        (rightDual_vTensor_eq V C a b) (rightDual_vTensor_eq V C c b)
        ((StrictVDuals.rightDual_vTensor (V := V) a b).trans
          (rotTensor_odd_of_to V odd_one (rightDual V a) (rightDual V b)).symm)
        ((StrictVDuals.rightDual_vTensor (V := V) c b).trans
          (rotTensor_odd_of_to V odd_one (rightDual V c) (rightDual V b)).symm)
      rw [hcast, ← eHomCast_trans V
        (StrictVDuals.rightDual_vTensor (V := V) c b)
        (rotTensor_odd_of_to V odd_one (rightDual V c) (rightDual V b)).symm
        (StrictVDuals.rightDual_vTensor (V := V) a b)
        (rotTensor_odd_of_to V odd_one (rightDual V a) (rightDual V b)).symm]
      simp only [Category.assoc]
      slice_lhs 4 5 =>
        rw [rightDualStarMap_tensor_vUnit_compat V C a b c b
          (StrictVDuals.rightDual_vTensor a b) (StrictVDuals.rightDual_vTensor c b)]
      slice_lhs 1 3 => rw [← tensorRightHom_def]
      slice_lhs 1 2 =>
        exact exactRightStarMap_tensorRight V (instVExactPairingRightDual V a)
          (instVExactPairingRightDual V b) (instVExactPairingRightDual V c)
      rw [← rightDualStarMap_eq_exact]; simp only [Category.assoc])
    (fun a b d ↦ by
      dsimp only [EnrichedFunctor.map, EnrichedFunctor.obj]
      rw [Category.assoc, tensorLeftHom_rotate_odd_of V odd_one]
      rw [Category.assoc (rightDualStarMap V b d), ← Category.assoc (eqToHom _),
        eqToHom_trans, eqToHom_refl, Category.id_comp]
      have hcast := eqToHom_rotHom_odd_of_symm_eHomCast_pub V odd_one
        (rightDual_vTensor_eq V C a b) (rightDual_vTensor_eq V C a d)
        ((StrictVDuals.rightDual_vTensor (V := V) a b).trans
          (rotTensor_odd_of_to V odd_one (rightDual V a) (rightDual V b)).symm)
        ((StrictVDuals.rightDual_vTensor (V := V) a d).trans
          (rotTensor_odd_of_to V odd_one (rightDual V a) (rightDual V d)).symm)
      rw [hcast, ← eHomCast_trans V
        (StrictVDuals.rightDual_vTensor (V := V) a d)
        (rotTensor_odd_of_to V odd_one (rightDual V a) (rightDual V d)).symm
        (StrictVDuals.rightDual_vTensor (V := V) a b)
        (rotTensor_odd_of_to V odd_one (rightDual V a) (rightDual V b)).symm]
      simp only [Category.assoc]
      slice_lhs 4 5 =>
        rw [rightDualStarMap_tensor_vUnit_compat V C a b a d
          (StrictVDuals.rightDual_vTensor a b) (StrictVDuals.rightDual_vTensor a d)]
      slice_lhs 1 3 => rw [← tensorLeftHom_def]
      slice_lhs 1 2 =>
        exact exactRightStarMap_tensorLeft V (instVExactPairingRightDual V b)
          (instVExactPairingRightDual V a) (instVExactPairingRightDual V d)
      rw [← rightDualStarMap_eq_exact]; simp only [Category.assoc])

@[simp]
lemma rightDualFunctor_obj (c : C) :
    (rightDualFunctor V C).obj c = Rotate.of V 1 1 (rightDual V c) := rfl

@[simp]
lemma rightDualFunctor_map (a b : C) :
    (rightDualFunctor V C).map a b = rightDualStarMap V a b ≫
      eqToHom (rotHom_odd_of V odd_one (rightDual V a) (rightDual V b)).symm := rfl

lemma rightDualFunctor_isStrict : (rightDualFunctor V C).IsStrict :=
  ⟨rightDual_vTensor_eq V C, fun _ _ ↦ rfl⟩

/-- The strict $\mathcal{V}$-monoidal inverse functor
$\mathcal{C}^{\mathrm{rot}} \to \mathcal{C}$ sending $x \mapsto x^*$ and reversing morphisms
with `leftDualStarMap` (`enriched.tex:1558-1565`). -/
@[expose] noncomputable def rightDualInvFunctor : VMonoidalFunctor V (CRot V C) C :=
  VMonoidalFunctor.mkStrictOfSeparate
    { obj := fun x ↦ leftDual V x.to
      map := fun x y ↦ eqToHom (rotHom_odd V odd_one x y) ≫ leftDualStarMap V y.to x.to
      map_id := fun x ↦ by
        rw [rotate_eId_odd V odd_one x, Category.assoc, ← Category.assoc (eqToHom _),
          eqToHom_trans, eqToHom_refl, Category.id_comp, eId_comp_leftDualStarMap]
      map_comp := fun x y z ↦ by
        have hten : ∀ {A₁ A₂ B₁ B₂ : V} (ha : A₁ = A₂) (hb : B₁ = B₂),
            eqToHom (congrArg₂ (· ⊗ ·) ha hb) = eqToHom ha ⊗ₘ eqToHom hb := fun ha hb ↦ by
          subst ha hb; simp
        rw [eComp_rotate_odd_one]
        simp only [Category.assoc]
        slice_lhs 4 5 => rw [eqToHom_trans, eqToHom_refl]
        simp only [Category.id_comp]
        slice_lhs 3 4 => rw [eComp_comp_leftDualStarMap V z.to y.to x.to]
        slice_lhs 2 3 => rw [← braiding_naturality]
        slice_lhs 3 4 => rw [Iso.hom_inv_id]
        simp only [Category.id_comp, ← tensorHom_comp_tensorHom_assoc]
        rw [hten] }
    ((congrArg (leftDual V) (rotUnit_to V 1)).trans (StrictVDuals.leftDual_vUnit (V := V) (C := C)))
    (fun x y ↦ (congrArg (leftDual V) (rotTensor_odd_to V odd_one x y)).trans
      (StrictVDuals.leftDual_vTensor y.to x.to))
    (fun x y z ↦ by
      dsimp only [EnrichedFunctor.map, EnrichedFunctor.obj]
      simp only [Category.assoc]
      slice_lhs 1 3 => rw [tensorRightHom_rotate_odd V odd_one x z y]
      simp only [Category.assoc]
      slice_lhs 4 5 => rw [eqToHom_trans, eqToHom_refl]
      simp only [Category.id_comp]
      slice_lhs 3 4 => rw [eHomCast_comp_leftDualStarMap V]
      slice_lhs 4 5 => rw [eHomCast_trans]
      slice_lhs 3 4 =>
        rw [leftDualStarMap_tensor_vUnit_compat V C y.to z.to y.to x.to
          (StrictVDuals.leftDual_vTensor y.to z.to) (StrictVDuals.leftDual_vTensor y.to x.to)]
      slice_lhs 2 3 =>
        exact exactLeftStarMap_tensorLeft V (instVExactPairingLeftDual V z.to)
          (instVExactPairingLeftDual V y.to) (instVExactPairingLeftDual V x.to)
      rw [← leftDualStarMap_eq_exact, ← tensorRightHom_def])
    (fun x y w ↦ by
      dsimp only [EnrichedFunctor.map, EnrichedFunctor.obj]
      simp only [Category.assoc]
      slice_lhs 1 3 => rw [tensorLeftHom_rotate_odd V odd_one x y w]
      simp only [Category.assoc]
      slice_lhs 4 5 => rw [eqToHom_trans, eqToHom_refl]
      simp only [Category.id_comp]
      slice_lhs 3 4 => rw [eHomCast_comp_leftDualStarMap V]
      slice_lhs 4 5 => rw [eHomCast_trans]
      slice_lhs 3 4 =>
        rw [leftDualStarMap_tensor_vUnit_compat V C w.to x.to y.to x.to
          (StrictVDuals.leftDual_vTensor w.to x.to) (StrictVDuals.leftDual_vTensor y.to x.to)]
      slice_lhs 2 3 =>
        exact exactLeftStarMap_tensorRight V (instVExactPairingLeftDual V w.to)
          (instVExactPairingLeftDual V x.to) (instVExactPairingLeftDual V y.to)
      rw [← leftDualStarMap_eq_exact, ← tensorLeftHom_def])

@[simp]
lemma rightDualInvFunctor_obj (x : CRot V C) :
    (rightDualInvFunctor V C).obj x = leftDual V x.to := rfl

@[simp]
lemma rightDualInvFunctor_map (x y : CRot V C) :
    (rightDualInvFunctor V C).map x y =
      eqToHom (rotHom_odd V odd_one x y) ≫ leftDualStarMap V y.to x.to := rfl

lemma rightDualInvFunctor_isStrict : (rightDualInvFunctor V C).IsStrict :=
  ⟨fun x y ↦ (congrArg (leftDual V) (rotTensor_odd_to V odd_one x y)).trans
    (StrictVDuals.leftDual_vTensor y.to x.to), fun _ _ ↦ rfl⟩

private lemma rl_obj_to (x : CRot V C) :
    ((rightDualFunctor V C).obj ((rightDualInvFunctor V C).obj x)).to =
      rightDual V (leftDual V x.to) := rfl

private lemma gf_obj_eq (z : C) :
    (rightDualInvFunctor V C).obj ((rightDualFunctor V C).obj z) =
      leftDual V (rightDual V z) := rfl

private lemma rotHom_rl_inv (x : CRot V C) :
    ((rightDualFunctor V C).obj ((rightDualInvFunctor V C).obj x) ⟶[V] x) =
      (x.to ⟶[V] rightDual V (leftDual V x.to)) :=
  (rotHom_odd V odd_one _ x).trans (congrArg (x.to ⟶[V] ·) (rl_obj_to V C x))

private lemma rotHom_rl_hom (x : CRot V C) :
    (x ⟶[V] (rightDualFunctor V C).obj ((rightDualInvFunctor V C).obj x)) =
      (rightDual V (leftDual V x.to) ⟶[V] x.to) :=
  (rotHom_odd V odd_one x _).trans (congrArg (· ⟶[V] x.to) (rl_obj_to V C x))

private lemma eqToHom_rl_inv_cancel (x : CRot V C) :
    eqToHom (rotHom_rl_inv V C x).symm ≫
      eqToHom (rotHom_odd V odd_one
        ((rightDualFunctor V C).obj ((rightDualInvFunctor V C).obj x)) x) =
      eHomCast V rfl (rl_obj_to V C x).symm := by
  rw [eqToHom_trans]; rfl

private lemma eqToHom_rl_hom_cancel (x : CRot V C) :
    eqToHom (rotHom_rl_hom V C x).symm ≫
      eqToHom (rotHom_odd V odd_one x
        ((rightDualFunctor V C).obj ((rightDualInvFunctor V C).obj x))) =
      eHomCast V (rl_obj_to V C x).symm rfl := by
  rw [eqToHom_trans]; rfl

private lemma eqToHom_rl_inv_eq (x : CRot V C) :
    eqToHom (rotHom_odd V odd_one
        ((rightDualFunctor V C).obj ((rightDualInvFunctor V C).obj x)) x).symm =
      eHomCast V rfl (rl_obj_to V C x) ≫ eqToHom (rotHom_rl_inv V C x).symm := by
  have h0 : ∀ {a b b' : C} (hb : b = b') {Z : V} (p : (a ⟶[V] b) = Z)
      (q : (a ⟶[V] b') = Z), eqToHom p = eHomCast V rfl hb ≫ eqToHom q := by
    intro a b b' hb Z p q; subst hb; rw [eHomCast_rfl, Category.id_comp]
  exact h0 (rl_obj_to V C x) _ _

private lemma unitComp_eHomCast_outer {C' : Type u₁} [VMonoidalCategory V C'] {a a' b c c' : C'}
    (ha : a = a') (hc : c = c') (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (b ⟶[V] c)) :
    unitComp V (f ≫ eHomCast V ha rfl) (g ≫ eHomCast V rfl hc) =
      unitComp V f g ≫ eHomCast V ha hc := by
  subst ha hc; simp

private lemma unitComp_eHomCast_inner {C' : Type u₁} [VMonoidalCategory V C'] {a b b' c : C'}
    (hb : b = b') (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (b ⟶[V] c)) :
    unitComp V (f ≫ eHomCast V rfl hb) (g ≫ eHomCast V hb rfl) = unitComp V f g := by
  subst hb; simp

private lemma unitComp_eId_cast_right' {C' : Type u₁} [VMonoidalCategory V C'] {a b b₀ b' : C'}
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) (h0 : b₀ = b) (hb : b₀ = b') :
    unitComp V f (eId V b₀ ≫ eHomCast V h0 hb) = f ≫ eHomCast V rfl (h0.symm.trans hb) := by
  cases h0; cases hb; simp

private lemma eComp_braid_tensor_eq_postComp {C' : Type u₁} [VMonoidalCategory V C']
    {X Y Z : C'} {A : V} (f : A ⟶ (X ⟶[V] Y)) (g : 𝟙_ V ⟶ (Y ⟶[V] Z)) :
    (λ_ A).inv ≫ (β_ (𝟙_ V) A).hom ≫ (f ⊗ₘ g) ≫ eComp V X Y Z =
      f ≫ ePostComp V X Y g := by
  rw [braiding_tensorUnit_left_assoc, Iso.inv_hom_id_assoc, tensorHom_def_assoc,
    rightUnitor_inv_naturality_assoc]

omit [RigidVMonoidal V C] [StrictVDualPairings V C] in
private lemma preCompHom_eHomCast_cod {a b b' c : C} (hb : b = b') (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    preCompHom V c (f ≫ eHomCast V rfl hb) = eHomCast V hb.symm rfl ≫ preCompHom V c f := by
  subst hb; simp

omit [RigidVMonoidal V C] [StrictVDualPairings V C] in
private lemma postCompHom_eHomCast_cod {a b b' c : C} (hb : b = b') (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    postCompHom V c (f ≫ eHomCast V rfl hb) = postCompHom V c f ≫ eHomCast V rfl hb := by
  subst hb; simp

omit [RigidVMonoidal V C] [StrictVDualPairings V C] in
private lemma eHomCast_cod_preCompHom {a b c c' : C} (hc : c = c') (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    eHomCast V rfl hc ≫ preCompHom V c' f = preCompHom V c f ≫ eHomCast V rfl hc := by
  subst hc; simp

omit [RigidVMonoidal V C] [StrictVDualPairings V C] in
private lemma eHomCast_eq_eqToHom' {a a' b b' : C} (ha : a = a') (hb : b = b') :
    eHomCast V ha hb = eqToHom (congrArg₂ (· ⟶[V] ·) ha hb) := by
  subst ha hb; rfl

private lemma rightDualFunctor_map_comp_inv (a b : C) :
    (rightDualFunctor V C).map a b ≫
        (rightDualInvFunctor V C).map ((rightDualFunctor V C).obj a)
          ((rightDualFunctor V C).obj b) =
      rightDualStarMap V a b ≫ leftDualStarMap V (rightDual V b) (rightDual V a) := by
  change (rightDualStarMap V a b ≫
        eqToHom (rotHom_odd_of V odd_one (rightDual V a) (rightDual V b)).symm) ≫
      (eqToHom (rotHom_odd_of V odd_one (rightDual V a) (rightDual V b)) ≫
        leftDualStarMap V (rightDual V b) (rightDual V a)) =
      rightDualStarMap V a b ≫ leftDualStarMap V (rightDual V b) (rightDual V a)
  rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private lemma rightDualInvFunctor_map_comp_hom (x y : CRot V C) :
    (rightDualInvFunctor V C).map x y ≫
        (rightDualFunctor V C).map ((rightDualInvFunctor V C).obj x)
          ((rightDualInvFunctor V C).obj y) ≫
        eqToHom (rotHom_odd V odd_one
          ((rightDualFunctor V C).obj ((rightDualInvFunctor V C).obj x))
          ((rightDualFunctor V C).obj ((rightDualInvFunctor V C).obj y))) =
      eqToHom (rotHom_odd V odd_one x y) ≫ leftDualStarMap V y.to x.to ≫
        rightDualStarMap V (leftDual V x.to) (leftDual V y.to) ≫
        eHomCast V (rl_obj_to V C y).symm (rl_obj_to V C x).symm := by
  change (eqToHom (rotHom_odd V odd_one x y) ≫ leftDualStarMap V y.to x.to) ≫
      (rightDualStarMap V (leftDual V x.to) (leftDual V y.to) ≫
        eqToHom (rotHom_odd_of V odd_one (rightDual V (leftDual V x.to))
          (rightDual V (leftDual V y.to))).symm) ≫
      eqToHom ((rotHom_odd_of V odd_one (rightDual V (leftDual V x.to))
          (rightDual V (leftDual V y.to))).trans
        (congrArg₂ (· ⟶[V] ·) (rl_obj_to V C y).symm (rl_obj_to V C x).symm)) =
      eqToHom (rotHom_odd V odd_one x y) ≫ leftDualStarMap V y.to x.to ≫
        rightDualStarMap V (leftDual V x.to) (leftDual V y.to) ≫
        eHomCast V (rl_obj_to V C y).symm (rl_obj_to V C x).symm
  rw [eHomCast_eq_eqToHom']
  simp only [Category.assoc, eqToHom_trans]

omit [StrictVDualPairings V C] in
private lemma rightDualIso_hom_congr {x y : C} (h : x = y) :
    (rightDualIso V (instVExactPairingLeftDual V x)
        (instVExactPairingRightDual V (leftDual V x))).hom ≫
      eHomCast V h (congrArg (fun z ↦ rightDual V (leftDual V z)) h) =
      (rightDualIso V (instVExactPairingLeftDual V y)
        (instVExactPairingRightDual V (leftDual V y))).hom := by
  subst h; simp

/-- The $\mathcal{V}$-monoidal right-predual equivalence $\mathcal{C} \simeq
\mathcal{C}^{\mathrm{rot}}$ (Rigidity, `enriched.tex:1545-1565`) for any braided
`V` and rigid `V`-monoidal `C` with `[StrictVDualPairings V C]`. -/
noncomputable def rightDualEquiv : VMonoidalEquivalence V C (CRot V C) :=
  VMonoidalEquivalence.ofIsoInverse (rightDualFunctor V C) (rightDualInvFunctor V C)
    (fun a ↦ leftDualIso V (instVExactPairingRightDual V a)
      (instVExactPairingLeftDual V (rightDual V a)))
    (fun a b ↦ by
      let F := rightDualFunctor V C; let G := rightDualInvFunctor V C
      let u (x : C) := leftDualIso V (instVExactPairingRightDual V x)
        (instVExactPairingLeftDual V (rightDual V x))
      rw [← Iso.cancel_iso_inv_left (λ_ (a ⟶[V] b)), postCompHom_eq_braid_eComp,
        preCompHom_eq_leftUnitor_eComp, rightDualFunctor_map_comp_inv]
      have hL : rightDualStarInv V a b ≫ postCompHom V a (u b).hom =
          exactLeftStarMap V (instVExactPairingLeftDual V (rightDual V b))
            (instVExactPairingRightDual V a) := by
        rw [rightDualStarInv_eq_exactLeftStarMap]
        exact exactLeftStarMap_comp_postComp_leftDualIso V (instVExactPairingRightDual V b)
          (instVExactPairingLeftDual V (rightDual V b)) (instVExactPairingRightDual V a)
      have hR : leftDualStarMap V (rightDual V b) (rightDual V a) ≫
            preCompHom V (leftDual V (rightDual V b)) (u a).hom =
          exactLeftStarMap V (instVExactPairingLeftDual V (rightDual V b))
            (instVExactPairingRightDual V a) := by
        rw [leftDualStarMap_eq_exact]
        exact exactLeftStarMap_comp_preComp_leftDualIso V
          (instVExactPairingLeftDual V (rightDual V b)) (instVExactPairingRightDual V a)
          (instVExactPairingLeftDual V (rightDual V a))
      change _ = (rightDualStarMap V a b ≫ leftDualStarMap V (rightDual V b) (rightDual V a)) ≫
        preCompHom V (leftDual V (rightDual V b)) (u a).hom
      calc postCompHom V a (u b).hom
          = (rightDualStarMap V a b ≫ rightDualStarInv V a b) ≫ postCompHom V a (u b).hom := by
            rw [rightDualStarMap_comp_inv, Category.id_comp]
        _ = rightDualStarMap V a b ≫
              (leftDualStarMap V (rightDual V b) (rightDual V a) ≫
                preCompHom V (leftDual V (rightDual V b)) (u a).hom) := by
            rw [Category.assoc, hL, ← hR]
        _ = (rightDualStarMap V a b ≫ leftDualStarMap V (rightDual V b) (rightDual V a)) ≫
              preCompHom V (leftDual V (rightDual V b)) (u a).hom := by
            rw [Category.assoc])
    (fun a b ↦ by
      let F := rightDualFunctor V C; let G := rightDualInvFunctor V C
      let u (x : C) := leftDualIso V (instVExactPairingRightDual V x)
        (instVExactPairingLeftDual V (rightDual V x))
      rw [strict_comp_tensorator_hom V F G (rightDualFunctor_isStrict V C)
        (rightDualInvFunctor_isStrict V C) a b]
      change unitComp V (eId V (vTensor V a b)) (unitTensor V (u a).hom (u b).hom) =
        unitComp V (u (vTensor V a b)).hom
          (eId V (G.obj (F.obj (vTensor V a b))) ≫
            eHomCast V rfl ((congrArg G.obj ((rightDualFunctor_isStrict V C).1 a b)).trans
              ((rightDualInvFunctor_isStrict V C).1 (F.obj a) (F.obj b))))
      rw [unitComp_eId_left, unitComp_eId_cast_right' V _ (gf_obj_eq V C (vTensor V a b))]
      have hc := leftDualIso_tensor_compat V a b
      dsimp only at hc
      rw [← hc, Category.assoc, eHomCast_trans]
      change unitTensor V (u a).hom (u b).hom = unitTensor V (u a).hom (u b).hom ≫ 𝟙 _
      rw [Category.comp_id])
    (fun x ↦
      let i := rightDualIso V (instVExactPairingLeftDual V x.to)
        (instVExactPairingRightDual V (leftDual V x.to))
      { hom := i.hom ≫ eqToHom (rotHom_rl_inv V C x).symm
        inv := i.inv ≫ eqToHom (rotHom_rl_hom V C x).symm
        hom_inv_id := by
          change unitComp V (i.hom ≫ eqToHom (rotHom_rl_inv V C x).symm)
            (i.inv ≫ eqToHom (rotHom_rl_hom V C x).symm) = eId V _
          rw [unitComp_rotate_odd V odd_one, Category.assoc, eqToHom_rl_hom_cancel,
            Category.assoc, eqToHom_rl_inv_cancel, unitComp_eHomCast_outer, unitComp_def,
            i.inv_hom_id, eId_comp_eHomCast, ← rotate_eId_odd V odd_one]
        inv_hom_id := by
          change unitComp V (i.inv ≫ eqToHom (rotHom_rl_hom V C x).symm)
            (i.hom ≫ eqToHom (rotHom_rl_inv V C x).symm) = eId V x
          rw [unitComp_rotate_odd V odd_one, Category.assoc, eqToHom_rl_inv_cancel,
            Category.assoc, eqToHom_rl_hom_cancel, unitComp_eHomCast_inner, unitComp_def,
            i.hom_inv_id, rotate_eId_odd V odd_one x] })
    (fun x y ↦ by
      let F := rightDualFunctor V C; let G := rightDualInvFunctor V C
      let i (z : C) := rightDualIso V (instVExactPairingLeftDual V z)
        (instVExactPairingRightDual V (leftDual V z))
      let ca (z : CRot V C) : 𝟙_ V ⟶ (F.obj (G.obj z) ⟶[V] z) :=
        (i z.to).hom ≫ eqToHom (rotHom_rl_inv V C z).symm
      change (β_ (𝟙_ V) (x ⟶[V] y)).hom ≫
          ((G.map x y ≫ F.map (G.obj x) (G.obj y)) ⊗ₘ ca y) ≫
            eComp V (F.obj (G.obj x)) (F.obj (G.obj y)) y =
        (ca x ⊗ₘ 𝟙 (x ⟶[V] y)) ≫ eComp V (F.obj (G.obj x)) x y
      rw [← Iso.cancel_iso_inv_left (λ_ (x ⟶[V] y)), preCompHom_eq_leftUnitor_eComp,
        Category.id_comp, eComp_braid_tensor_eq_postComp]
      change _ = ePreComp V (ca x) y
      rw [ePostComp_rotate_odd V odd_one, ePreComp_rotate_odd V odd_one]
      have hca : ∀ z : CRot V C,
          ca z ≫ eqToHom (rotHom_odd V odd_one (F.obj (G.obj z)) z) =
            (i z.to).hom ≫ eHomCast V rfl (rl_obj_to V C z).symm := fun z ↦ by
        dsimp only [ca]; rw [Category.assoc, eqToHom_rl_inv_cancel]
      rw [hca x, hca y, preCompHom_eHomCast_cod, postCompHom_eHomCast_cod]
      simp only [Category.assoc]
      slice_lhs 1 3 => rw [rightDualInvFunctor_map_comp_hom V C x y]
      simp only [Category.assoc]
      slice_lhs 4 5 => rw [eHomCast_trans]
      slice_lhs 4 5 => rw [eHomCast_cod_preCompHom]
      simp only [Category.assoc]
      congr 1
      simp only [← Category.assoc]
      congr 2
      simp only [Category.assoc]
      have h1 := exactRightStarMap_comp_preComp_rightDualIso V
        (instVExactPairingRightDual V (leftDual V x.to))
        (instVExactPairingLeftDual V y.to)
        (instVExactPairingRightDual V (leftDual V y.to))
      have h2 := exactRightStarMap_comp_postComp_rightDualIso V
        (instVExactPairingLeftDual V x.to)
        (instVExactPairingRightDual V (leftDual V x.to))
        (instVExactPairingLeftDual V y.to)
      rw [← rightDualStarMap_eq_exact] at h1
      rw [← leftDualStarInv_eq_exactRightStarMap] at h2
      calc leftDualStarMap V y.to x.to ≫
            rightDualStarMap V (leftDual V x.to) (leftDual V y.to) ≫
              preCompHom V (rightDual V (leftDual V x.to)) (i y.to).hom
          = leftDualStarMap V y.to x.to ≫ leftDualStarInv V y.to x.to ≫
              postCompHom V y.to (i x.to).hom := by rw [h1, ← h2]
        _ = postCompHom V y.to (i x.to).hom := by
            rw [← Category.assoc, leftDualStarMap_comp_inv, Category.id_comp])
    (fun x y ↦ by
      let F := rightDualFunctor V C; let G := rightDualInvFunctor V C
      let i (z : C) := rightDualIso V (instVExactPairingLeftDual V z)
        (instVExactPairingRightDual V (leftDual V z))
      let ca (z : CRot V C) : 𝟙_ V ⟶ (F.obj (G.obj z) ⟶[V] z) :=
        (i z.to).hom ≫ eqToHom (rotHom_rl_inv V C z).symm
      rw [strict_comp_tensorator_hom V G F (rightDualInvFunctor_isStrict V C)
        (rightDualFunctor_isStrict V C) x y]
      change unitComp V (eId V (F.obj (G.obj (vTensor V x y))) ≫
          eHomCast V rfl ((congrArg F.obj ((rightDualInvFunctor_isStrict V C).1 x y)).trans
            ((rightDualFunctor_isStrict V C).1 (G.obj x) (G.obj y))))
          (unitTensor V (ca x) (ca y)) =
        unitComp V (ca (vTensor V x y)) (eId V (vTensor V x y))
      have hcast_id : ∀ {A B C' : CRot V C} (h : A = B) (g : 𝟙_ V ⟶ (B ⟶[V] C')),
          unitComp V (eId V A ≫ eHomCast V rfl h) g = g ≫ eHomCast V h.symm rfl := by
        intro A B C' h g; subst h; simp
      rw [hcast_id, unitComp_eId_right, unitTensor_rotate_odd V odd_one]
      have hca : ∀ z : CRot V C,
          ca z ≫ eqToHom (rotHom_odd V odd_one (F.obj (G.obj z)) z) =
            (i z.to).hom ≫ eHomCast V rfl (rl_obj_to V C z).symm := fun z ↦ by
        dsimp only [ca]; rw [Category.assoc, eqToHom_rl_inv_cancel]
      rw [hca x, hca y, unitTensor_eHomCast_left', unitTensor_eHomCast_right']
      simp only [Category.assoc]
      rw [eqToHom_rotHom_odd_symm_eHomCast' V odd_one _ rfl, eqToHom_rl_inv_eq V C (vTensor V x y)]
      repeat rw [← Category.assoc (eHomCast V _ _), eHomCast_trans]
      rw [← Category.assoc (unitTensor V (i y.to).hom (i x.to).hom)]
      dsimp only [ca]; congr 1
      have hcomp := rightDualIso_tensor_compat V y.to x.to
      dsimp only at hcomp
      rw [← rightDualIso_hom_congr V C (rotTensor_odd_to V odd_one x y).symm, ← hcomp,
        Category.assoc, eHomCast_trans])

end DualFunctorsAndEquivs

end Papers.arxiv_1701_00567
