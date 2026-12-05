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
public import Papers.arxiv_1701_00567.RigidVMonoidal
public import Papers.arxiv_1701_00567.VMonoidalFunctor
public import Papers.arxiv_1701_00567.Rotation

/-!
# Rotation Duality for Rigid $\mathcal{V}$-Monoidal Categories

Formalizes the duality equivalences and full $\mathcal{V}$-morphism dualization from Section 2.7
of Morrison and Penneys (`arXiv:1701.00567v1`) under standard Lean axioms:

## Main declarations

- `Papers.arxiv_1701_00567.VExactPairing.rotateEven`,
  `Papers.arxiv_1701_00567.VExactPairing.rotateOdd`,
  `Papers.arxiv_1701_00567.VExactPairing.rotate`,
  `Papers.arxiv_1701_00567.instLeftRigidVMonoidalRotate`,
  `Papers.arxiv_1701_00567.instRightRigidVMonoidalRotate`,
  `Papers.arxiv_1701_00567.instRigidVMonoidalRotate`,
  `Papers.arxiv_1701_00567.instStrictVDualsRotate`: rigidity and strict duals on the
  diagonal rotations `Rotate V k k C`.
- `Papers.arxiv_1701_00567.rightDualStarIso`, `Papers.arxiv_1701_00567.rightDualStarMap`,
  `Papers.arxiv_1701_00567.rightDualStarInv`,
  `Papers.arxiv_1701_00567.leftDualStarIso`, `Papers.arxiv_1701_00567.leftDualStarMap`,
  `Papers.arxiv_1701_00567.leftDualStarInv`: full $\mathcal{V}$-morphism dualization
  isomorphisms and explicit tensor/composition formulas (`comp_rightDualStarMap`,
  `comp_leftDualStarMap`). The $\mathcal{V}$-monoidal duality functors and equivalences follow in
  `RotationDualFunctors.lean`.

## Source correspondence

- `enriched.tex`, Section 2.7 (Rigidity, lines 1517–1614,
  `arXiv:1701.00567v1`). Strictly unital $\mathcal{V}$-monoidal functors (`enriched.tex:1372-1375`)
  require strict unit pairings (`StrictVDualPairings`), capturing Remark 2.11.

## Formalization notes

- In `enriched.tex:1560`, the displayed formula for `*^{-1}_{b^* \to a^*}` prints `\ev_b` where
  `\ev_a : \cC(a a^* \to \id_\cC)` is required (as confirmed by the commented draft at
  `enriched.tex:1585`, which already writes `\cC(a a^* \to \id_\cC)`). Here `leftDualStarInv`
  formalizes the mathematically sound formula using `vEv V (leftDual V a) a`.
- In `enriched.tex:1545-1565`, the left-dual star map `c ↦ leftDual V c` satisfies the `Rotate`
  composition law with `braidPow (-1) = β⁻¹` (`Rotate V (-1) (-1) C`), matching `CRot V C`
  (`k = l = 1`) when `V` is symmetric, whereas the right-predual map `c ↦ rightDual V c`
  matches `CRot V C` for general braided `V` (see `RotationDualFunctors.lean`).
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory

namespace Papers.arxiv_1701_00567

universe w v u₁

section RotateRigidity

variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} [VMonoidalCategory V C]

private lemma tensorHom_comp_eqToHom_tensor {V' : Type v} [Category.{w} V'] [MonoidalCategory V']
    {A B X₁ Y₁ X₂ Y₂ : V'} (f : A ⟶ X₁) (g : B ⟶ Y₁) (hX : X₁ = X₂) (hY : Y₁ = Y₂) :
    (f ⊗ₘ g) ≫ eqToHom (congrArg₂ (· ⊗ ·) hX hY) = (f ≫ eqToHom hX) ⊗ₘ (g ≫ eqToHom hY) := by
  subst hX hY; simp

lemma rotHom_even {k : ℤ} (hk : Even k) (a b : Rotate V k k C) :
    (a ⟶[V] b) = (a.to ⟶[V] b.to) := (Rotate.hom_def V k k a b).trans (rotHomObj_even V hk _ _)
lemma rotHom_odd {k : ℤ} (hk : Odd k) (a b : Rotate V k k C) :
    (a ⟶[V] b) = (b.to ⟶[V] a.to) := (Rotate.hom_def V k k a b).trans (rotHomObj_odd V hk _ _)
lemma rotUnit_to (k : ℤ) : (vUnit V (Rotate V k k C)).to = vUnit V C :=
  (congrArg Rotate.to (Rotate.vUnit_def V k)).trans (Rotate.to_of V _)
lemma rotTensor_even_to {k : ℤ} (hk : Even k) (a b : Rotate V k k C) :
    (vTensor V a b).to = vTensor V a.to b.to := by
  rw [Rotate.vTensor_def, Rotate.to_of, rotTensorObj_even V hk]
lemma rotTensor_odd_to {k : ℤ} (hk : Odd k) (a b : Rotate V k k C) :
    (vTensor V a b).to = vTensor V b.to a.to := by
  rw [Rotate.vTensor_def, Rotate.to_of, rotTensorObj_odd V hk]
lemma rotHom_even_of {k : ℤ} (hk : Even k) (a b : C) :
    (Rotate.of V k k a ⟶[V] Rotate.of V k k b) = (a ⟶[V] b) := rotHom_even V hk _ _
lemma rotHom_odd_of {k : ℤ} (hk : Odd k) (a b : C) :
    (Rotate.of V k k a ⟶[V] Rotate.of V k k b) = (b ⟶[V] a) := rotHom_odd V hk _ _

lemma rotate_eId_even {k : ℤ} (hk : Even k) (a : Rotate V k k C) :
    eId V a = eId V a.to ≫ eqToHom (rotHom_even V hk a a).symm :=
  (Rotate.eId_def V k k a).trans ((rotId_even V hk a.to).trans
    (congrArg (eId V a.to ≫ ·) (congrArg eqToHom (Subsingleton.elim _ _))))
lemma rotate_eId_odd {k : ℤ} (hk : Odd k) (a : Rotate V k k C) :
    eId V a = eId V a.to ≫ eqToHom (rotHom_odd V hk a a).symm :=
  (Rotate.eId_def V k k a).trans ((rotId_odd V hk a.to).trans
    (congrArg (eId V a.to ≫ ·) (congrArg eqToHom (Subsingleton.elim _ _))))
private lemma rotate_eId_even_of {k : ℤ} (hk : Even k) (a : C) :
    eId V (Rotate.of V k k a) = eId V a ≫ eqToHom (rotHom_even_of V hk a a).symm :=
  rotate_eId_even V hk _
private lemma rotate_eId_odd_of {k : ℤ} (hk : Odd k) (a : C) :
    eId V (Rotate.of V k k a) = eId V a ≫ eqToHom (rotHom_odd_of V hk a a).symm :=
  rotate_eId_odd V hk _

private lemma eHomCast_eq_eqToHom {x x' y y' : C} (hx : x = x') (hy : y = y')
    (p : (x ⟶[V] y) = (x' ⟶[V] y')) : eqToHom p = eHomCast V hx hy := by subst hx hy; rfl
private lemma eqToHom_eq_eHomCast_comp_eqToHom {x x' y y' : C} {Z : V} (hx : x = x')
    (hy : y = y') (h1 : (x ⟶[V] y) = Z) (h2 : (x' ⟶[V] y') = Z) :
    eqToHom h1 = eHomCast V hx hy ≫ eqToHom h2 := by
  subst hx hy; rw [eHomCast_rfl, Category.id_comp]

lemma unitComp_rotate_even {k : ℤ} (hk : Even k) {a b c : Rotate V k k C}
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (b ⟶[V] c)) :
    unitComp V f g = unitComp V (f ≫ eqToHom (rotHom_even V hk a b))
      (g ≫ eqToHom (rotHom_even V hk b c)) ≫ eqToHom (rotHom_even V hk a c).symm := by
  rw [unitComp_def, unitComp_def]
  have hcast : rotComp V k a.to b.to c.to =
      eqToHom (congrArg₂ (· ⊗ ·) (rotHom_even V hk a b) (rotHom_even V hk b c)) ≫
        braidPow k (a.to ⟶[V] b.to) (b.to ⟶[V] c.to) ≫ eqToHom (swapObj_even hk _ _) ≫
        eComp V a.to b.to c.to ≫ eqToHom (rotHom_even V hk a c).symm :=
    rotComp_even V hk a.to b.to c.to
  rw [Rotate.eComp_def, hcast, ← Category.assoc (f ⊗ₘ g),
    tensorHom_comp_eqToHom_tensor (f := f) (g := g) (rotHom_even V hk a b) (rotHom_even V hk b c)]
  simp only [Category.assoc]
  slice_lhs 2 4 => rw [braidPow_natural_even hk (f ≫ eqToHom _) (g ≫ eqToHom _)]
  slice_lhs 1 3 => rw [braidPow_tensorUnit_left_even hk (𝟙_ V)]
  simp only [Category.comp_id, Category.assoc]

lemma unitComp_rotate_odd {k : ℤ} (hk : Odd k) {a b c : Rotate V k k C}
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (b ⟶[V] c)) :
    unitComp V f g = unitComp V (g ≫ eqToHom (rotHom_odd V hk b c))
      (f ≫ eqToHom (rotHom_odd V hk a b)) ≫ eqToHom (rotHom_odd V hk a c).symm := by
  rw [unitComp_def, unitComp_def]
  have hcast : rotComp V k a.to b.to c.to =
      eqToHom (congrArg₂ (· ⊗ ·) (rotHom_odd V hk a b) (rotHom_odd V hk b c)) ≫
        braidPow k (b.to ⟶[V] a.to) (c.to ⟶[V] b.to) ≫ eqToHom (swapObj_odd hk _ _) ≫
        eComp V c.to b.to a.to ≫ eqToHom (rotHom_odd V hk a c).symm :=
    rotComp_odd V hk a.to b.to c.to
  rw [Rotate.eComp_def, hcast, ← Category.assoc (f ⊗ₘ g),
    tensorHom_comp_eqToHom_tensor (f := f) (g := g) (rotHom_odd V hk a b) (rotHom_odd V hk b c)]
  simp only [Category.assoc]
  slice_lhs 2 4 => rw [braidPow_natural_odd hk (f ≫ eqToHom _) (g ≫ eqToHom _)]
  slice_lhs 1 3 => rw [braidPow_tensorUnit_left_odd hk (𝟙_ V)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← unitors_inv_equal]

lemma unitTensor_rotate_even {k : ℤ} (hk : Even k) {a b c d : Rotate V k k C}
    (f : 𝟙_ V ⟶ (a ⟶[V] c)) (g : 𝟙_ V ⟶ (b ⟶[V] d)) :
    unitTensor V f g = unitTensor V (f ≫ eqToHom (rotHom_even V hk a c))
        (g ≫ eqToHom (rotHom_even V hk b d)) ≫
      eHomCast V (rotTensor_even_to V hk a b).symm (rotTensor_even_to V hk c d).symm ≫
      eqToHom (rotHom_even V hk (vTensor V a b) (vTensor V c d)).symm := by
  rw [unitTensor_def, unitTensor_def]
  have hcast : eTensorHom V a b c d =
      eqToHom (congrArg₂ (· ⊗ ·) (rotHom_even V hk a c) (rotHom_even V hk b d)) ≫
        braidPow k (a.to ⟶[V] c.to) (b.to ⟶[V] d.to) ≫ eqToHom (swapObj_even hk _ _) ≫
        eTensorHom V a.to b.to c.to d.to ≫
        eHomCast V (rotTensor_even_to V hk a b).symm (rotTensor_even_to V hk c d).symm ≫
        eqToHom (rotHom_even V hk (vTensor V a b) (vTensor V c d)).symm := by
    rw [Rotate.eTensorHom_def, rotTensorHom_even_even V hk hk]; congr 4
    exact eqToHom_eq_eHomCast_comp_eqToHom V (rotTensor_even_to V hk a b).symm
      (rotTensor_even_to V hk c d).symm _ _
  rw [hcast, ← Category.assoc (f ⊗ₘ g),
    tensorHom_comp_eqToHom_tensor (f := f) (g := g) (rotHom_even V hk a c) (rotHom_even V hk b d)]
  simp only [Category.assoc]
  slice_lhs 2 4 => rw [braidPow_natural_even hk (f ≫ eqToHom _) (g ≫ eqToHom _)]
  slice_lhs 1 3 => rw [braidPow_tensorUnit_left_even hk (𝟙_ V)]
  simp only [Category.comp_id, Category.assoc]

lemma unitTensor_rotate_odd {k : ℤ} (hk : Odd k) {a b c d : Rotate V k k C}
    (f : 𝟙_ V ⟶ (a ⟶[V] c)) (g : 𝟙_ V ⟶ (b ⟶[V] d)) :
    unitTensor V f g = unitTensor V (g ≫ eqToHom (rotHom_odd V hk b d))
        (f ≫ eqToHom (rotHom_odd V hk a c)) ≫
      eHomCast V (rotTensor_odd_to V hk c d).symm (rotTensor_odd_to V hk a b).symm ≫
      eqToHom (rotHom_odd V hk (vTensor V a b) (vTensor V c d)).symm := by
  rw [unitTensor_def, unitTensor_def]
  have hcast : eTensorHom V a b c d =
      eqToHom (congrArg₂ (· ⊗ ·) (rotHom_odd V hk a c) (rotHom_odd V hk b d)) ≫
        braidPow k (c.to ⟶[V] a.to) (d.to ⟶[V] b.to) ≫ eqToHom (swapObj_odd hk _ _) ≫
        eTensorHom V d.to c.to b.to a.to ≫
        eHomCast V (rotTensor_odd_to V hk c d).symm (rotTensor_odd_to V hk a b).symm ≫
        eqToHom (rotHom_odd V hk (vTensor V a b) (vTensor V c d)).symm := by
    rw [Rotate.eTensorHom_def, rotTensorHom_odd_odd V hk hk]; congr 4
    exact eqToHom_eq_eHomCast_comp_eqToHom V (rotTensor_odd_to V hk c d).symm
      (rotTensor_odd_to V hk a b).symm _ _
  rw [hcast, ← Category.assoc (f ⊗ₘ g),
    tensorHom_comp_eqToHom_tensor (f := f) (g := g) (rotHom_odd V hk a c) (rotHom_odd V hk b d)]
  simp only [Category.assoc]
  slice_lhs 2 4 => rw [braidPow_natural_odd hk (f ≫ eqToHom _) (g ≫ eqToHom _)]
  slice_lhs 1 3 => rw [braidPow_tensorUnit_left_odd hk (𝟙_ V)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← unitors_inv_equal]

lemma unitTensor_eHomCast_left' {a a' b c c' d : C} (ha : a = a') (hc : c = c')
    (f : 𝟙_ V ⟶ (a ⟶[V] c)) (g : 𝟙_ V ⟶ (b ⟶[V] d)) : unitTensor V (f ≫ eHomCast V ha hc) g =
      unitTensor V f g ≫
        eHomCast V (congrArg (vTensor V · b) ha) (congrArg (vTensor V · d) hc) := by
  subst ha hc; simp
lemma unitTensor_eHomCast_right' {a b b' c d d' : C} (hb : b = b') (hd : d = d')
    (f : 𝟙_ V ⟶ (a ⟶[V] c)) (g : 𝟙_ V ⟶ (b ⟶[V] d)) : unitTensor V f (g ≫ eHomCast V hb hd) =
      unitTensor V f g ≫ eHomCast V (congrArg (vTensor V a) hb) (congrArg (vTensor V c) hd) := by
  subst hb hd; simp
private lemma rotHom_even_vUnit_vTensor {k : ℤ} (hk : Even k) (a b : C) :
    (vUnit V (Rotate V k k C) ⟶[V] vTensor V (Rotate.of V k k a) (Rotate.of V k k b)) =
      (vUnit V C ⟶[V] vTensor V a b) := by
  rw [Rotate.vUnit_def, Rotate.vTensor_def, Rotate.to_of, Rotate.to_of, rotTensorObj_even V hk,
    rotHom_even_of V hk]
private lemma rotHom_even_vTensor_vUnit {k : ℤ} (hk : Even k) (a b : C) :
    (vTensor V (Rotate.of V k k b) (Rotate.of V k k a) ⟶[V] vUnit V (Rotate V k k C)) =
      (vTensor V b a ⟶[V] vUnit V C) := by
  rw [Rotate.vUnit_def, Rotate.vTensor_def, Rotate.to_of, Rotate.to_of, rotTensorObj_even V hk,
    rotHom_even_of V hk]
private lemma rotHom_odd_vUnit_vTensor {k : ℤ} (hk : Odd k) (a b : C) :
    (vUnit V (Rotate V k k C) ⟶[V] vTensor V (Rotate.of V k k a) (Rotate.of V k k b)) =
      (vTensor V b a ⟶[V] vUnit V C) := by
  rw [Rotate.vUnit_def, Rotate.vTensor_def, Rotate.to_of, Rotate.to_of, rotTensorObj_odd V hk,
    rotHom_odd_of V hk]
private lemma rotHom_odd_vTensor_vUnit {k : ℤ} (hk : Odd k) (a b : C) :
    (vTensor V (Rotate.of V k k b) (Rotate.of V k k a) ⟶[V] vUnit V (Rotate V k k C)) =
      (vUnit V C ⟶[V] vTensor V a b) := by
  rw [Rotate.vUnit_def, Rotate.vTensor_def, Rotate.to_of, Rotate.to_of, rotTensorObj_odd V hk,
    rotHom_odd_of V hk]
private lemma eqToHom_rotHom_even_symm_eHomCast {k : ℤ} (hk : Even k)
    {x x' y y' : Rotate V k k C} (hx : x = x') (hy : y = y') :
    eqToHom (rotHom_even V hk x y).symm ≫ eHomCast V hx hy =
      eHomCast V (congrArg Rotate.to hx) (congrArg Rotate.to hy) ≫
        eqToHom (rotHom_even V hk x' y').symm := by subst hx hy; simp
private lemma eqToHom_rotHom_odd_symm_eHomCast {k : ℤ} (hk : Odd k)
    {x x' y y' : Rotate V k k C} (hx : x = x') (hy : y = y') :
    eqToHom (rotHom_odd V hk x y).symm ≫ eHomCast V hx hy =
      eHomCast V (congrArg Rotate.to hy) (congrArg Rotate.to hx) ≫
        eqToHom (rotHom_odd V hk x' y').symm := by subst hx hy; simp
private lemma unitComp_eHomCast_middle {a₁ b₁ a₁' a₁'' m₁ m c₂ c₂' c₂'' : C}
    (ha₀ : a₁'' = a₁') (hc₀ : c₂'' = c₂') (ha : a₁ = a₁') (hb₁ : b₁ = m) (hm : m₁ = m)
    (hc : c₂ = c₂') (ha' : a₁ = a₁'') (hb₁' : b₁ = m₁) (hc' : c₂ = c₂'')
    (f : 𝟙_ V ⟶ (a₁ ⟶[V] b₁)) (g : 𝟙_ V ⟶ (m₁ ⟶[V] c₂)) :
    unitComp V (f ≫ eHomCast V ha hb₁) (g ≫ eHomCast V hm hc) =
      unitComp V (f ≫ eHomCast V ha' hb₁') (g ≫ eHomCast V rfl hc') ≫
        eHomCast V ha₀ hc₀ := by subst ha₀ hc₀ ha hb₁' hm hc; simp
private lemma eqToHom_rotHom_even_symm {k : ℤ} (hk : Even k) {x y : Rotate V k k C} {a b : C}
    (ha : a = x.to) (hb : b = y.to) (h : (x ⟶[V] y) = (a ⟶[V] b)) :
    eqToHom h.symm = eHomCast V ha hb ≫ eqToHom (rotHom_even V hk x y).symm := by
  subst ha hb; exact eqToHom_eq_eHomCast_comp_eqToHom V rfl rfl _ _
private lemma eqToHom_rotHom_odd_symm {k : ℤ} (hk : Odd k) {x y : Rotate V k k C} {a b : C}
    (ha : a = y.to) (hb : b = x.to) (h : (x ⟶[V] y) = (a ⟶[V] b)) :
    eqToHom h.symm = eHomCast V ha hb ≫ eqToHom (rotHom_odd V hk x y).symm := by
  subst ha hb; exact eqToHom_eq_eHomCast_comp_eqToHom V rfl rfl _ _
private lemma unitTensor_rotate_even_wrap {k : ℤ} (hk : Even k) {x y z w : Rotate V k k C}
    (f : 𝟙_ V ⟶ (x.to ⟶[V] z.to)) (g : 𝟙_ V ⟶ (y.to ⟶[V] w.to)) :
    unitTensor V (f ≫ eqToHom (rotHom_even V hk x z).symm)
        (g ≫ eqToHom (rotHom_even V hk y w).symm) =
      (unitTensor V f g ≫
        eHomCast V (rotTensor_even_to V hk x y).symm (rotTensor_even_to V hk z w).symm) ≫
        eqToHom (rotHom_even V hk (vTensor V x y) (vTensor V z w)).symm := by
  rw [unitTensor_rotate_even V hk]; simp only [Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]
private lemma unitTensor_rotate_odd_wrap {k : ℤ} (hk : Odd k) {x y z w : Rotate V k k C}
    (f : 𝟙_ V ⟶ (z.to ⟶[V] x.to)) (g : 𝟙_ V ⟶ (w.to ⟶[V] y.to)) :
    unitTensor V (f ≫ eqToHom (rotHom_odd V hk x z).symm)
        (g ≫ eqToHom (rotHom_odd V hk y w).symm) =
      (unitTensor V g f ≫
        eHomCast V (rotTensor_odd_to V hk z w).symm (rotTensor_odd_to V hk x y).symm) ≫
        eqToHom (rotHom_odd V hk (vTensor V x y) (vTensor V z w)).symm := by
  rw [unitTensor_rotate_odd V hk]; simp only [Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]
private lemma unitComp_rotate_even_wrap {k : ℤ} (hk : Even k) {x y z : Rotate V k k C}
    (f : 𝟙_ V ⟶ (x.to ⟶[V] y.to)) (g : 𝟙_ V ⟶ (y.to ⟶[V] z.to)) :
    unitComp V (f ≫ eqToHom (rotHom_even V hk x y).symm)
        (g ≫ eqToHom (rotHom_even V hk y z).symm) =
      unitComp V f g ≫ eqToHom (rotHom_even V hk x z).symm := by
  rw [unitComp_rotate_even V hk]; simp only [Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]
private lemma unitComp_rotate_odd_wrap {k : ℤ} (hk : Odd k) {x y z : Rotate V k k C}
    (f : 𝟙_ V ⟶ (y.to ⟶[V] x.to)) (g : 𝟙_ V ⟶ (z.to ⟶[V] y.to)) :
    unitComp V (f ≫ eqToHom (rotHom_odd V hk x y).symm)
        (g ≫ eqToHom (rotHom_odd V hk y z).symm) =
      unitComp V g f ≫ eqToHom (rotHom_odd V hk x z).symm := by
  rw [unitComp_rotate_odd V hk]; simp only [Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]
private lemma eHomCast_comp_rotHom_even_of {k : ℤ} (hk : Even k) (a : C) :
    eHomCast V (Rotate.to_of V a).symm (Rotate.to_of V a).symm ≫
        eqToHom (rotHom_even V hk (Rotate.of V k k a) (Rotate.of V k k a)).symm =
      eqToHom (rotHom_even_of V hk a a).symm :=
  (eqToHom_eq_eHomCast_comp_eqToHom V (Rotate.to_of V a).symm (Rotate.to_of V a).symm _ _).symm
private lemma eHomCast_comp_rotHom_odd_of {k : ℤ} (hk : Odd k) (a : C) :
    eHomCast V (Rotate.to_of V a).symm (Rotate.to_of V a).symm ≫
        eqToHom (rotHom_odd V hk (Rotate.of V k k a) (Rotate.of V k k a)).symm =
      eqToHom (rotHom_odd_of V hk a a).symm :=
  (eqToHom_eq_eHomCast_comp_eqToHom V (Rotate.to_of V a).symm (Rotate.to_of V a).symm _ _).symm
private lemma rotateEven_eId {k : ℤ} (hk : Even k) (a : C) :
    eId V (Rotate.of V k k a) =
      (eId V a ≫ eHomCast V (Rotate.to_of V a).symm (Rotate.to_of V a).symm) ≫
        eqToHom (rotHom_even V hk (Rotate.of V k k a) (Rotate.of V k k a)).symm := by
  rw [rotate_eId_even V hk, eId_comp_eHomCast]
private lemma rotateOdd_eId {k : ℤ} (hk : Odd k) (a : C) :
    eId V (Rotate.of V k k a) =
      (eId V a ≫ eHomCast V (Rotate.to_of V a).symm (Rotate.to_of V a).symm) ≫
        eqToHom (rotHom_odd V hk (Rotate.of V k k a) (Rotate.of V k k a)).symm := by
  rw [rotate_eId_odd V hk, eId_comp_eHomCast]
private lemma rotateEven_coev {k : ℤ} (hk : Even k) {a b : C} (p : VExactPairing V a b) :
    p.coev ≫ eqToHom (rotHom_even_vUnit_vTensor V hk a b).symm =
      (p.coev ≫ eHomCast V (rotUnit_to V k).symm
        ((congrArg₂ (vTensor V) (Rotate.to_of V a) (Rotate.to_of V b)).symm.trans
          (rotTensor_even_to V hk (Rotate.of V k k a) (Rotate.of V k k b)).symm)) ≫
      eqToHom (rotHom_even V hk (vUnit V (Rotate V k k C))
        (vTensor V (Rotate.of V k k a) (Rotate.of V k k b))).symm := by
  rw [Category.assoc]; congr 1
  exact eqToHom_rotHom_even_symm V hk (rotUnit_to V k).symm
    ((congrArg₂ (vTensor V) (Rotate.to_of V a) (Rotate.to_of V b)).symm.trans
      (rotTensor_even_to V hk (Rotate.of V k k a) (Rotate.of V k k b)).symm)
    (rotHom_even_vUnit_vTensor V hk a b)
private lemma rotateEven_ev {k : ℤ} (hk : Even k) {a b : C} (p : VExactPairing V a b) :
    p.ev ≫ eqToHom (rotHom_even_vTensor_vUnit V hk a b).symm =
      (p.ev ≫ eHomCast V
        ((congrArg₂ (vTensor V) (Rotate.to_of V b) (Rotate.to_of V a)).symm.trans
          (rotTensor_even_to V hk (Rotate.of V k k b) (Rotate.of V k k a)).symm)
        (rotUnit_to V k).symm) ≫
      eqToHom (rotHom_even V hk (vTensor V (Rotate.of V k k b) (Rotate.of V k k a))
        (vUnit V (Rotate V k k C))).symm := by
  rw [Category.assoc]; congr 1
  exact eqToHom_rotHom_even_symm V hk
    ((congrArg₂ (vTensor V) (Rotate.to_of V b) (Rotate.to_of V a)).symm.trans
      (rotTensor_even_to V hk (Rotate.of V k k b) (Rotate.of V k k a)).symm)
    (rotUnit_to V k).symm (rotHom_even_vTensor_vUnit V hk a b)
private lemma rotateOdd_coev {k : ℤ} (hk : Odd k) {a b : C} (p : VExactPairing V a b) :
    p.ev ≫ eqToHom (rotHom_odd_vUnit_vTensor V hk a b).symm =
      (p.ev ≫ eHomCast V
        ((congrArg₂ (vTensor V) (Rotate.to_of V b) (Rotate.to_of V a)).symm.trans
          (rotTensor_odd_to V hk (Rotate.of V k k a) (Rotate.of V k k b)).symm)
        (rotUnit_to V k).symm) ≫
      eqToHom (rotHom_odd V hk (vUnit V (Rotate V k k C))
        (vTensor V (Rotate.of V k k a) (Rotate.of V k k b))).symm := by
  rw [Category.assoc]; congr 1
  exact eqToHom_rotHom_odd_symm V hk
    ((congrArg₂ (vTensor V) (Rotate.to_of V b) (Rotate.to_of V a)).symm.trans
      (rotTensor_odd_to V hk (Rotate.of V k k a) (Rotate.of V k k b)).symm)
    (rotUnit_to V k).symm (rotHom_odd_vUnit_vTensor V hk a b)
private lemma rotateOdd_ev {k : ℤ} (hk : Odd k) {a b : C} (p : VExactPairing V a b) :
    p.coev ≫ eqToHom (rotHom_odd_vTensor_vUnit V hk a b).symm =
      (p.coev ≫ eHomCast V (rotUnit_to V k).symm
        ((congrArg₂ (vTensor V) (Rotate.to_of V a) (Rotate.to_of V b)).symm.trans
          (rotTensor_odd_to V hk (Rotate.of V k k b) (Rotate.of V k k a)).symm)) ≫
      eqToHom (rotHom_odd V hk (vTensor V (Rotate.of V k k b) (Rotate.of V k k a))
        (vUnit V (Rotate V k k C))).symm := by
  rw [Category.assoc]; congr 1
  exact eqToHom_rotHom_odd_symm V hk (rotUnit_to V k).symm
    ((congrArg₂ (vTensor V) (Rotate.to_of V a) (Rotate.to_of V b)).symm.trans
      (rotTensor_odd_to V hk (Rotate.of V k k b) (Rotate.of V k k a)).symm)
    (rotHom_odd_vTensor_vUnit V hk a b)

/-- Transport a `VExactPairing V a b` to an even diagonal rotation `Rotate V k k C`. -/
@[instance_reducible]
noncomputable def VExactPairing.rotateEven {k : ℤ} (hk : Even k) {a b : C}
    (p : VExactPairing V a b) : VExactPairing V (Rotate.of V k k a) (Rotate.of V k k b) where
  coev := p.coev ≫ eqToHom (rotHom_even_vUnit_vTensor V hk a b).symm
  ev := p.ev ≫ eqToHom (rotHom_even_vTensor_vUnit V hk a b).symm
  coev_ev := by
    conv_rhs => rw [rotate_eId_even_of V hk]
    rw [rotateEven_eId V hk, rotateEven_coev V hk, rotateEven_ev V hk,
      unitTensor_rotate_even_wrap V hk, unitTensor_rotate_even_wrap V hk]
    simp only [unitTensor_eHomCast_left', unitTensor_eHomCast_right', Category.assoc]
    rw [eqToHom_rotHom_even_symm_eHomCast V hk, eqToHom_rotHom_even_symm_eHomCast V hk]
    simp only [← Category.assoc, eHomCast_trans]
    rw [unitComp_rotate_even_wrap V hk,
      unitComp_eHomCast_middle V (Rotate.to_of V b).symm (Rotate.to_of V b).symm _ _ _ _
        (tensor_vUnit V b) (vTensor_assoc V b a b).symm (vUnit_tensor V b),
      p.coev_ev, Category.assoc, eHomCast_comp_rotHom_even_of V hk]
  ev_coev := by
    conv_rhs => rw [rotate_eId_even_of V hk]
    rw [rotateEven_eId V hk, rotateEven_coev V hk, rotateEven_ev V hk,
      unitTensor_rotate_even_wrap V hk, unitTensor_rotate_even_wrap V hk]
    simp only [unitTensor_eHomCast_left', unitTensor_eHomCast_right', Category.assoc]
    rw [eqToHom_rotHom_even_symm_eHomCast V hk, eqToHom_rotHom_even_symm_eHomCast V hk]
    simp only [← Category.assoc, eHomCast_trans]
    rw [unitComp_rotate_even_wrap V hk,
      unitComp_eHomCast_middle V (Rotate.to_of V a).symm (Rotate.to_of V a).symm _ _ _ _
        (vUnit_tensor V a) (vTensor_assoc V a b a) (tensor_vUnit V a),
      p.ev_coev, Category.assoc, eHomCast_comp_rotHom_even_of V hk]

/-- Transport a `VExactPairing V a b` to an odd diagonal rotation `Rotate V k k C` by swapping
`coev` and `ev`. -/
@[instance_reducible]
noncomputable def VExactPairing.rotateOdd {k : ℤ} (hk : Odd k) {a b : C}
    (p : VExactPairing V a b) : VExactPairing V (Rotate.of V k k a) (Rotate.of V k k b) where
  coev := p.ev ≫ eqToHom (rotHom_odd_vUnit_vTensor V hk a b).symm
  ev := p.coev ≫ eqToHom (rotHom_odd_vTensor_vUnit V hk a b).symm
  coev_ev := by
    conv_rhs => rw [rotate_eId_odd_of V hk]
    rw [rotateOdd_eId V hk, rotateOdd_coev V hk, rotateOdd_ev V hk,
      unitTensor_rotate_odd_wrap V hk, unitTensor_rotate_odd_wrap V hk]
    simp only [unitTensor_eHomCast_left', unitTensor_eHomCast_right', Category.assoc]
    rw [eqToHom_rotHom_odd_symm_eHomCast V hk, eqToHom_rotHom_odd_symm_eHomCast V hk]
    simp only [← Category.assoc, eHomCast_trans]
    rw [unitComp_rotate_odd_wrap V hk,
      unitComp_eHomCast_middle V (Rotate.to_of V b).symm (Rotate.to_of V b).symm _ _ _ _
        (tensor_vUnit V b) (vTensor_assoc V b a b).symm (vUnit_tensor V b),
      p.coev_ev, Category.assoc, eHomCast_comp_rotHom_odd_of V hk]
  ev_coev := by
    conv_rhs => rw [rotate_eId_odd_of V hk]
    rw [rotateOdd_eId V hk, rotateOdd_coev V hk, rotateOdd_ev V hk,
      unitTensor_rotate_odd_wrap V hk, unitTensor_rotate_odd_wrap V hk]
    simp only [unitTensor_eHomCast_left', unitTensor_eHomCast_right', Category.assoc]
    rw [eqToHom_rotHom_odd_symm_eHomCast V hk, eqToHom_rotHom_odd_symm_eHomCast V hk]
    simp only [← Category.assoc, eHomCast_trans]
    rw [unitComp_rotate_odd_wrap V hk,
      unitComp_eHomCast_middle V (Rotate.to_of V a).symm (Rotate.to_of V a).symm _ _ _ _
        (vUnit_tensor V a) (vTensor_assoc V a b a) (tensor_vUnit V a),
      p.ev_coev, Category.assoc, eHomCast_comp_rotHom_odd_of V hk]

/-- Transport a `VExactPairing V a b` to `Rotate V k k C` for any integer `k : ℤ`. -/
@[instance_reducible]
noncomputable def VExactPairing.rotate (k : ℤ) {a b : C} (p : VExactPairing V a b) :
    VExactPairing V (Rotate.of V k k a) (Rotate.of V k k b) :=
  if hk : k % 2 = 0 then VExactPairing.rotateEven V (Int.even_iff.mpr hk) p
  else VExactPairing.rotateOdd V (Int.not_even_iff_odd.mp fun he ↦ hk (Int.even_iff.mp he)) p

noncomputable instance instLeftRigidVMonoidalRotate [LeftRigidVMonoidal V C] (k : ℤ) :
    LeftRigidVMonoidal V (Rotate V k k C) where
  leftDual x := Rotate.of V k k (leftDual V x.to)
  leftExact x := VExactPairing.rotate V k (instVExactPairingLeftDual V x.to)
noncomputable instance instRightRigidVMonoidalRotate [RightRigidVMonoidal V C] (k : ℤ) :
    RightRigidVMonoidal V (Rotate V k k C) where
  rightDual x := Rotate.of V k k (rightDual V x.to)
  rightExact x := VExactPairing.rotate V k (instVExactPairingRightDual V x.to)
noncomputable instance instRigidVMonoidalRotate [RigidVMonoidal V C] (k : ℤ) :
    RigidVMonoidal V (Rotate V k k C) where
theorem rotate_leftDual [LeftRigidVMonoidal V C] (k : ℤ) (x : Rotate V k k C) :
    leftDual V x = Rotate.of V k k (leftDual V x.to) := rfl
theorem rotate_rightDual [RightRigidVMonoidal V C] (k : ℤ) (x : Rotate V k k C) :
    rightDual V x = Rotate.of V k k (rightDual V x.to) := rfl

instance instStrictVDualsRotate [RigidVMonoidal V C] [StrictVDuals V C] (k : ℤ) :
    StrictVDuals V (Rotate V k k C) where
  leftDual_vUnit := congrArg (Rotate.of V k k) (StrictVDuals.leftDual_vUnit (V := V) (C := C))
  leftDual_vTensor a b := by
    change Rotate.of V k k (leftDual V (rotTensorObj V k a.to b.to)) =
      Rotate.of V k k (rotTensorObj V k (leftDual V b.to) (leftDual V a.to))
    rcases Int.even_or_odd k with hk | hk <;>
      [rw [rotTensorObj_even V hk, rotTensorObj_even V hk];
       rw [rotTensorObj_odd V hk, rotTensorObj_odd V hk]] <;> rw [StrictVDuals.leftDual_vTensor]
  rightDual_vUnit := congrArg (Rotate.of V k k) (StrictVDuals.rightDual_vUnit (V := V) (C := C))
  rightDual_vTensor a b := by
    change Rotate.of V k k (rightDual V (rotTensorObj V k a.to b.to)) =
      Rotate.of V k k (rotTensorObj V k (rightDual V b.to) (rightDual V a.to))
    rcases Int.even_or_odd k with hk | hk <;>
      [rw [rotTensorObj_even V hk, rotTensorObj_even V hk];
       rw [rotTensorObj_odd V hk, rotTensorObj_odd V hk]] <;> rw [StrictVDuals.rightDual_vTensor]

end RotateRigidity

section DualStarMaps

variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} [VMonoidalCategory V C]

/-- Hom-object transport isomorphism induced by object equalities `ha` and `hb`. -/
def eHomCastIso {a a' b b' : C} (ha : a = a') (hb : b = b') : (a ⟶[V] b) ≅ (a' ⟶[V] b') :=
  eqToIso (by subst ha hb; rfl)
lemma eHomCastIso_hom {a a' b b' : C} (ha : a = a') (hb : b = b') :
    (eHomCastIso V ha hb).hom = eHomCast V ha hb := by subst ha hb; rfl
lemma eHomCastIso_inv {a a' b b' : C} (ha : a = a') (hb : b = b') :
    (eHomCastIso V ha hb).inv = eHomCast V ha.symm hb.symm := by subst ha hb; rfl
@[reassoc] lemma preCompHom_eHomCast' {a a' b b' y y' : C} (ha : a = a') (hb : b = b')
    (hy : y = y') (f : 𝟙_ V ⟶ (a ⟶[V] b)) : eHomCast V hb hy ≫
      preCompHom V y' (f ≫ eHomCast V ha hb) = preCompHom V y f ≫ eHomCast V ha hy := by
  subst ha hb hy; simp
@[reassoc] lemma postCompHom_eHomCast' {x x' a a' b b' : C} (hx : x = x') (ha : a = a')
    (hb : b = b') (f : 𝟙_ V ⟶ (a ⟶[V] b)) : eHomCast V hx ha ≫
      postCompHom V x' (f ≫ eHomCast V ha hb) = postCompHom V x f ≫ eHomCast V hx hb := by
  subst hx ha hb; simp
@[reassoc] lemma eHomCast_preCompHom' {a a' b y y' : C} (ha : a = a') (hy : y = y')
    (f : 𝟙_ V ⟶ (b ⟶[V] a')) : eHomCast V ha hy ≫ preCompHom V y' f =
      preCompHom V y (f ≫ eHomCast V rfl ha.symm) ≫ eHomCast V rfl hy := by subst ha hy; simp
@[reassoc] lemma eHomCast_postCompHom' {x x' a b b' : C} (hx : x = x') (hb : b = b')
    (f : 𝟙_ V ⟶ (b' ⟶[V] a)) : eHomCast V hx hb ≫ postCompHom V x' f =
      postCompHom V x (f ≫ eHomCast V hb.symm rfl) ≫ eHomCast V hx rfl := by subst hx hb; simp
@[reassoc] lemma postCompHom_eHomCast_cod' (x : C) {a b b' : C} (hb : b = b')
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    postCompHom V x (f ≫ eHomCast V rfl hb) = postCompHom V x f ≫ eHomCast V rfl hb := by
  subst hb; simp
@[reassoc] lemma preCompHom_eHomCast_dom' (y : C) {a a' b : C} (ha : a = a')
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    preCompHom V y (f ≫ eHomCast V ha rfl) = preCompHom V y f ≫ eHomCast V ha rfl := by
  subst ha; simp
@[reassoc] lemma eHomCast_dom_postCompHom' {x x' a b : C} (hx : x = x')
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    eHomCast V hx rfl ≫ postCompHom V x' f = postCompHom V x f ≫ eHomCast V hx rfl := by
  subst hx; simp
@[reassoc] lemma eHomCast_cod_preCompHom' {a b y y' : C} (hy : y = y')
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    eHomCast V rfl hy ≫ preCompHom V y' f = preCompHom V y f ≫ eHomCast V rfl hy := by
  subst hy; simp
@[reassoc] lemma eHomCast_tensorRightHom' {a a' d d' z : C} (ha : a = a') (hd : d = d') :
    eHomCast V ha hd ≫ tensorRightHom V a' d' (eId V z) = tensorRightHom V a d (eId V z) ≫
      eHomCast V (congrArg (vTensor V · z) ha) (congrArg (vTensor V · z) hd) := by subst ha hd; simp
@[reassoc] lemma eHomCast_tensorLeftHom' {a a' d d' z : C} (ha : a = a') (hd : d = d') :
    eHomCast V ha hd ≫ tensorLeftHom V a' d' (eId V z) = tensorLeftHom V a d (eId V z) ≫
      eHomCast V (congrArg (vTensor V z) ha) (congrArg (vTensor V z) hd) := by subst ha hd; simp
lemma tensorLeftHom_eId_vUnit' (c d : C) : tensorLeftHom V c d (eId V (vUnit V C)) =
    eHomCast V (vUnit_tensor V c).symm (vUnit_tensor V d).symm := e_left_unitality V c d
lemma tensorRightHom_eId_vUnit' (c d : C) : tensorRightHom V c d (eId V (vUnit V C)) =
    eHomCast V (tensor_vUnit V c).symm (tensor_vUnit V d).symm := e_right_unitality V c d
lemma tensorRightHom_eq_postComp' (a b : C) {u w : C} (g : 𝟙_ V ⟶ (u ⟶[V] w)) :
    tensorRightHom V a b g = tensorRightHom V a b (eId V u) ≫
      postCompHom V (vTensor V a u) (unitTensor V (eId V b) g) := by
  simpa using postCompHom_tensorRightHom V a (eId V b) g
lemma tensorRightHom_eq_preComp' (a b : C) {u w : C} (g : 𝟙_ V ⟶ (u ⟶[V] w)) :
    tensorRightHom V a b g = tensorRightHom V a b (eId V w) ≫
      preCompHom V (vTensor V b w) (unitTensor V (eId V a) g) := by
  simpa using preCompHom_tensorRightHom V b (eId V a) g
lemma tensorLeftHom_eq_postComp' (a b : C) {u w : C} (g : 𝟙_ V ⟶ (u ⟶[V] w)) :
    tensorLeftHom V a b g = tensorLeftHom V a b (eId V u) ≫
      postCompHom V (vTensor V u a) (unitTensor V g (eId V b)) := by
  simpa using postCompHom_tensorLeftHom V a (eId V b) g
lemma tensorLeftHom_eq_preComp' (a b : C) {u w : C} (g : 𝟙_ V ⟶ (u ⟶[V] w)) :
    tensorLeftHom V a b g = tensorLeftHom V a b (eId V w) ≫
      preCompHom V (vTensor V w b) (unitTensor V g (eId V a)) := by
  simpa using preCompHom_tensorLeftHom V b (eId V a) g
@[reassoc] lemma tensorLeftHom_eId_comp' (a b c d : C) :
    tensorLeftHom V c d (eId V b) ≫ tensorLeftHom V (vTensor V b c) (vTensor V b d) (eId V a) ≫
        eHomCast V (vTensor_assoc V a b c).symm (vTensor_assoc V a b d).symm =
      tensorLeftHom V c d (eId V (vTensor V a b)) := by
  have h : tensorLeftHom V c d (eId V b) ≫
      tensorLeftHom V (vTensor V b c) (vTensor V b d) (eId V a) =
      tensorLeftHom V c d (eId V (vTensor V a b)) ≫
        eHomCast V (vTensor_assoc V a b c) (vTensor_assoc V a b d) := by
    rw [tensorLeftHom_def, tensorLeftHom_def, tensorLeftHom_def]; simp only [Category.assoc]
    slice_lhs 3 5 => rw [leftUnitor_inv_naturality_assoc, whisker_exchange]
    slice_lhs 5 5 => rw [← Category.id_comp ((a ⟶[V] a) ◁ eTensorHom V b c b d),
      ← Iso.inv_hom_id (α_ (a ⟶[V] a) (b ⟶[V] b) (c ⟶[V] d))]
    simp only [Category.assoc]; slice_lhs 6 8 => rw [← e_tensor_assoc_hom]
    rw [← e_tensor_id V a b]; simp only [comp_whiskerRight, ← Category.assoc]
    congr 1; simp only [Category.assoc]; rw [tensorHom_def', comp_whiskerRight_assoc]; monoidal
  rw [← Category.assoc, h, Category.assoc, eHomCast_symm, Category.comp_id]
@[reassoc] lemma tensorRightHom_eId_comp' (a b c d : C) :
    tensorRightHom V c d (eId V a) ≫ tensorRightHom V (vTensor V c a) (vTensor V d a) (eId V b) ≫
        eHomCast V (vTensor_assoc V c a b) (vTensor_assoc V d a b) =
      tensorRightHom V c d (eId V (vTensor V a b)) := by
  rw [tensorRightHom_def, tensorRightHom_def, tensorRightHom_def]; simp only [Category.assoc]
  slice_lhs 3 7 =>
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, e_tensor_assoc_hom]
  rw [← e_tensor_id V a b]; simp only [MonoidalCategory.whiskerLeft_comp, ← Category.assoc]
  congr 1; simp only [Category.assoc]
  rw [tensorHom_def, MonoidalCategory.whiskerLeft_comp_assoc]; monoidal
@[reassoc] lemma tensorLeftHom_eId_comp_tensorRightHom_eId (x y a b : C) :
    tensorLeftHom V a b (eId V x) ≫
        tensorRightHom V (vTensor V x a) (vTensor V x b) (eId V y) ≫
        eHomCast V (vTensor_assoc V x a y) (vTensor_assoc V x b y) =
      tensorRightHom V a b (eId V y) ≫
        tensorLeftHom V (vTensor V a y) (vTensor V b y) (eId V x) := by
  rw [tensorLeftHom_def, tensorRightHom_def, tensorRightHom_def, tensorLeftHom_def]
  simp only [Category.assoc]
  slice_lhs 3 5 => rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange]
  slice_lhs 5 7 => rw [e_tensor_assoc_hom]
  slice_rhs 3 5 => rw [leftUnitor_inv_naturality_assoc, whisker_exchange]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_naturality_left_assoc, associator_naturality_right_assoc, Category.assoc,
    leftUnitor_inv_naturality_assoc]
  simp only [← Category.assoc]; congr 3; monoidal
lemma comp_tensorRightHom {c d u w : C} (f : 𝟙_ V ⟶ (c ⟶[V] d))
    (g : 𝟙_ V ⟶ (u ⟶[V] w)) : f ≫ tensorRightHom V c d g = unitTensor V f g := by
  rw [tensorRightHom_def, unitTensor_def]
  rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc, unitors_inv_equal]
lemma comp_tensorLeftHom {c d u w : C} (f : 𝟙_ V ⟶ (c ⟶[V] d))
    (g : 𝟙_ V ⟶ (u ⟶[V] w)) : f ≫ tensorLeftHom V c d g = unitTensor V g f := by
  rw [tensorLeftHom_def, unitTensor_def]
  rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]
@[reassoc] lemma eComp_comp_tensorLeftHom_eId (x y z w : C) :
    eComp V y z w ≫ tensorLeftHom V y w (eId V x) =
      (tensorLeftHom V y z (eId V x) ⊗ₘ tensorLeftHom V z w (eId V x)) ≫
        eComp V (vTensor V x y) (vTensor V x z) (vTensor V x w) :=
  (VMonoidalFunctor.leftTensorFunctor V C x).map_comp y z w
@[reassoc] lemma eComp_comp_tensorRightHom_eId (x y w z : C) :
    eComp V x y w ≫ tensorRightHom V x w (eId V z) =
      (tensorRightHom V x y (eId V z) ⊗ₘ tensorRightHom V y w (eId V z)) ≫
        eComp V (vTensor V x z) (vTensor V y z) (vTensor V w z) :=
  (VMonoidalFunctor.rightTensorFunctor V C z).map_comp x y w
@[reassoc] lemma eComp_comp_postCompHom {x y z w : C} (g : 𝟙_ V ⟶ (z ⟶[V] w)) :
    eComp V x y z ≫ postCompHom V x g =
      ((x ⟶[V] y) ◁ postCompHom V y g) ≫ eComp V x y w := by
  have hm : (ρ_ ((x ⟶[V] y) ⊗ (y ⟶[V] z))).inv ≫ (((x ⟶[V] y) ⊗ (y ⟶[V] z)) ◁ g) ≫
      (α_ (x ⟶[V] y) (y ⟶[V] z) (z ⟶[V] w)).hom =
      (x ⟶[V] y) ◁ ((ρ_ (y ⟶[V] z)).inv ≫ ((y ⟶[V] z) ◁ g)) := by monoidal
  rw [postCompHom_def, postCompHom_def, rightUnitor_inv_naturality_assoc,
    ← whisker_exchange_assoc, ← e_assoc', reassoc_of% hm]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
@[reassoc] lemma eComp_comp_preCompHom {w x y z : C} (f : 𝟙_ V ⟶ (w ⟶[V] x)) :
    eComp V x y z ≫ preCompHom V z f =
      (preCompHom V y f ▷ (y ⟶[V] z)) ≫ eComp V w y z := by
  have hm : (λ_ ((x ⟶[V] y) ⊗ (y ⟶[V] z))).inv ≫ (f ▷ ((x ⟶[V] y) ⊗ (y ⟶[V] z))) ≫
      (α_ (w ⟶[V] x) (x ⟶[V] y) (y ⟶[V] z)).inv =
      ((λ_ (x ⟶[V] y)).inv ≫ (f ▷ (x ⟶[V] y))) ▷ (y ⟶[V] z) := by monoidal
  rw [preCompHom_def, preCompHom_def, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    ← e_assoc, reassoc_of% hm]
  simp only [comp_whiskerRight, Category.assoc]
@[reassoc] lemma eComp_mid_eHomCast {x y y' z : C} (hy : y = y') :
    (eHomCast V rfl hy ▷ (y' ⟶[V] z)) ≫ eComp V x y' z =
      ((x ⟶[V] y) ◁ eHomCast V hy.symm rfl) ≫ eComp V x y z := by subst hy; simp
@[reassoc] lemma eTensorHom_eq_right_comp_left (a b c d : C) :
    (tensorRightHom V a c (eId V b) ⊗ₘ tensorLeftHom V b d (eId V c)) ≫
        eComp V (vTensor V a b) (vTensor V c b) (vTensor V c d) = eTensorHom V a b c d := by
  have hb : (β_ (𝟙_ V) (𝟙_ V)).hom = 𝟙 (𝟙_ V ⊗ 𝟙_ V) := by
    rw [braiding_tensorUnit_left, unitors_equal]; simp
  have hμ : tensorμ (a ⟶[V] c) (𝟙_ V) (𝟙_ V) (b ⟶[V] d) =
      𝟙 (((a ⟶[V] c) ⊗ 𝟙_ V) ⊗ (𝟙_ V ⊗ (b ⟶[V] d))) := by
    dsimp only [tensorμ]; simp only [hb]; monoidal_coherence
  have hnat : (((a ⟶[V] c) ◁ eId V b) ⊗ₘ (eId V c ▷ (b ⟶[V] d))) ≫
      tensorμ (a ⟶[V] c) (b ⟶[V] b) (c ⟶[V] c) (b ⟶[V] d) =
      tensorμ (a ⟶[V] c) (𝟙_ V) (𝟙_ V) (b ⟶[V] d) ≫
        (((a ⟶[V] c) ◁ eId V c) ⊗ₘ (eId V b ▷ (b ⟶[V] d))) := by
    simpa [id_tensorHom, tensorHom_id] using
      tensorμ_natural (𝟙 (a ⟶[V] c)) (eId V b) (eId V c) (𝟙 (b ⟶[V] d))
  rw [tensorRightHom_def, tensorLeftHom_def]
  rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
    e_braided_interchange V a c c b b d, reassoc_of% hnat, hμ, Category.id_comp]
  slice_lhs 1 2 => rw [tensorHom_comp_tensorHom]
  slice_lhs 1 2 =>
    rw [tensorHom_comp_tensorHom, Category.assoc, Category.assoc, e_comp_id V a c, e_id_comp V b d]
  rw [id_tensorHom_id, Category.id_comp]
@[reassoc] lemma eTensorHom_eq_braid_comp_left_comp_right (a b c d : C) :
    (β_ (b ⟶[V] d) (a ⟶[V] c)).inv ≫
        (tensorLeftHom V b d (eId V a) ⊗ₘ tensorRightHom V a c (eId V d)) ≫
        eComp V (vTensor V a b) (vTensor V a d) (vTensor V c d) = eTensorHom V a b c d := by
  let X := (a ⟶[V] c); let Y := (b ⟶[V] d)
  have hc1 : ((λ_ Y).inv ⊗ₘ (ρ_ X).inv) ≫ (α_ (𝟙_ V) Y (X ⊗ 𝟙_ V)).hom ≫
      𝟙_ V ◁ (α_ Y X (𝟙_ V)).inv = (λ_ (Y ⊗ X)).inv ≫ 𝟙_ V ◁ (ρ_ (Y ⊗ X)).inv := by monoidal
  have hc2 : 𝟙_ V ◁ (α_ X Y (𝟙_ V)).hom ≫ (α_ (𝟙_ V) X (Y ⊗ 𝟙_ V)).inv ≫
      ((λ_ X).hom ⊗ₘ (ρ_ Y).hom) = 𝟙_ V ◁ (ρ_ (X ⊗ Y)).hom ≫ (λ_ (X ⊗ Y)).hom := by monoidal
  have hmid : ((λ_ Y).inv ⊗ₘ (ρ_ X).inv) ≫ tensorμ (𝟙_ V) Y X (𝟙_ V) ≫
      ((λ_ X).hom ⊗ₘ (ρ_ Y).hom) = (β_ Y X).hom := by
    dsimp only [tensorμ]; simp only [Category.assoc]; rw [reassoc_of% hc1]
    slice_lhs 4 6 => rw [hc2]
    slice_lhs 2 4 => rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  have hm : ((λ_ Y).inv ⊗ₘ (ρ_ X).inv) ≫ tensorμ (𝟙_ V) Y X (𝟙_ V) =
      (β_ Y X).hom ≫ ((λ_ X).inv ⊗ₘ (ρ_ Y).inv) := by
    rw [← hmid, Category.assoc, Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id,
      Iso.hom_inv_id, id_tensorHom_id, Category.comp_id]
  rw [tensorLeftHom_def, tensorRightHom_def]
  rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
    e_braided_interchange V a a c b d d]
  have hnat : ((eId V a ▷ Y) ⊗ₘ (X ◁ eId V d)) ≫ tensorμ (a ⟶[V] a) Y X (d ⟶[V] d) =
      tensorμ (𝟙_ V) Y X (𝟙_ V) ≫ ((eId V a ⊗ₘ 𝟙 X) ⊗ₘ (𝟙 Y ⊗ₘ eId V d)) := by
    simpa [id_tensorHom, tensorHom_id] using tensorμ_natural (eId V a) (𝟙 Y) (𝟙 X) (eId V d)
  rw [reassoc_of% hnat, reassoc_of% hm, Iso.inv_hom_id_assoc]
  slice_lhs 1 3 =>
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, tensorHom_id, id_tensorHom]
  rw [e_id_comp, e_comp_id, id_tensorHom_id, Category.id_comp]
@[reassoc] lemma postCompHom_eHomCast_dom' (x : C) {a a' b : C} (ha : a = a')
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    postCompHom V x (f ≫ eHomCast V ha rfl) = eHomCast V rfl ha.symm ≫ postCompHom V x f := by
  subst ha; simp
@[reassoc] lemma eComp_comp_eHomCast_ends' {x x' y z z' : C} (hx : x = x') (hz : z = z') :
    eComp V x y z ≫ eHomCast V hx hz =
      (eHomCast V hx rfl ⊗ₘ eHomCast V rfl hz) ≫ eComp V x' y z' := by subst hx hz; simp
@[reassoc] lemma tensorLeftHom_eId_comp_tensorRightHom_eId' (x y a b : C) :
    tensorLeftHom V a b (eId V x) ≫
        tensorRightHom V (vTensor V x a) (vTensor V x b) (eId V y) =
      tensorRightHom V a b (eId V y) ≫
        tensorLeftHom V (vTensor V a y) (vTensor V b y) (eId V x) ≫
        eHomCast V (vTensor_assoc V x a y).symm (vTensor_assoc V x b y).symm := by
  rw [← Category.assoc, ← tensorLeftHom_eId_comp_tensorRightHom_eId V x y a b]
  simp only [Category.assoc, eHomCast_trans, eHomCast_rfl, Category.comp_id]
lemma unitTensor_assoc' {a b c d e f' : C} (f : 𝟙_ V ⟶ (a ⟶[V] d))
    (g : 𝟙_ V ⟶ (b ⟶[V] e)) (h : 𝟙_ V ⟶ (c ⟶[V] f')) : unitTensor V (unitTensor V f g) h =
      unitTensor V f (unitTensor V g h) ≫
        eHomCast V (vTensor_assoc V a b c).symm (vTensor_assoc V d e f').symm := by
  rw [← unitTensor_assoc, Category.assoc, eHomCast_trans, eHomCast_rfl, Category.comp_id]
lemma unitComp_eHomCast_left' {a a' b b' c : C} (ha : a = a') (hb : b = b')
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (b' ⟶[V] c)) : unitComp V (f ≫ eHomCast V ha hb) g =
      unitComp V f (g ≫ eHomCast V hb.symm rfl) ≫ eHomCast V ha rfl := by subst ha hb; simp
lemma unitComp_eHomCast_right' {a b c c' : C} (hc : c = c')
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (b ⟶[V] c)) :
    unitComp V f (g ≫ eHomCast V rfl hc) = unitComp V f g ≫ eHomCast V rfl hc := by subst hc; simp
lemma unitComp_eHomCast_mid' {a a' b b' b'' c c' : C} (ha : a = a') (hb : b = b')
    (hb'' : b'' = b') (hc : c = c') (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (b'' ⟶[V] c)) :
    unitComp V (f ≫ eHomCast V ha hb) (g ≫ eHomCast V hb'' hc) = unitComp V
      (f ≫ eHomCast V ha (hb.trans hb''.symm)) (g ≫ eHomCast V rfl hc) := by
  cases ha; cases hb; cases hb''; cases hc; simp

private lemma vCoev_eq {a b : C} (p : VExactPairing V a b) :
    @vCoev V _ _ _ C _ a b p = p.coev := rfl
private lemma vEv_eq {a b : C} (p : VExactPairing V a b) :
    @vEv V _ _ _ C _ a b p = p.ev := rfl

/-- Dualization morphism `(a ⟶[V] b) ⟶ (b' ⟶[V] a')` induced by right exact pairings. -/
def exactRightStarMap {a a' b b' : C}
    (pa : VExactPairing V a a') (pb : VExactPairing V b b') : (a ⟶[V] b) ⟶ (b' ⟶[V] a') :=
  (@eHomCastIso V _ _ _ C _ _ _ _ _ (vUnit_tensor V a).symm rfl ≪≫
    @vTensorRightHomIso V _ _ _ C _ (vUnit V C) b a a' pa ≪≫
    (@vTensorLeftHomIso V _ _ _ C _ b b' (vUnit V C) a' pb).symm ≪≫
    @eHomCastIso V _ _ _ C _ _ _ _ _ (tensor_vUnit V b') rfl).hom

/-- Dualization morphism `(a ⟶[V] b) ⟶ (b' ⟶[V] a')` induced by left exact pairings. -/
def exactLeftStarMap {a a' b b' : C}
    (pa : VExactPairing V a' a) (pb : VExactPairing V b' b) : (a ⟶[V] b) ⟶ (b' ⟶[V] a') :=
  (@eHomCastIso V _ _ _ C _ _ _ _ _ (tensor_vUnit V a).symm rfl ≪≫
    @vTensorLeftHomIso V _ _ _ C _ a' a (vUnit V C) b pa ≪≫
    (@vTensorRightHomIso V _ _ _ C _ (vUnit V C) a' b' b pb).symm ≪≫
    @eHomCastIso V _ _ _ C _ _ _ _ _ (vUnit_tensor V b') rfl).hom

lemma exactRightStarMap_eq_formula {a a' b b' : C}
    (pa : VExactPairing V a a') (pb : VExactPairing V b b') :
    exactRightStarMap V pa pb =
      tensorRightHom V a b (eId V a') ≫
      preCompHom V (vTensor V b a') pa.coev ≫
      tensorLeftHom V (vUnit V C) (vTensor V b a') (eId V b') ≫
      eHomCast V (tensor_vUnit V b') (vTensor_assoc V b' b a').symm ≫
      postCompHom V b' (unitTensor V pb.ev (eId V a') ≫ eHomCast V rfl (vUnit_tensor V a')) := by
  dsimp only [exactRightStarMap, Iso.trans_hom, Iso.symm_hom]
  rw [eHomCastIso_hom, eHomCastIso_hom, vTensorRightHomIso_hom, vTensorLeftHomIso_inv,
    vCoev_eq, vEv_eq]
  simp only [Category.assoc]
  rw [eHomCast_tensorRightHom'_assoc, eHomCast_trans_assoc, eHomCast_preCompHom'_assoc,
    eHomCast_rfl, Category.id_comp]
  have hcoev : (unitTensor V (eId V (vUnit V C)) pa.coev ≫
      eHomCast V (tensor_vUnit V (vUnit V C)) rfl) ≫
      eHomCast V rfl ((congrArg (vTensor V · a') (vUnit_tensor V a).symm).trans
        (vTensor_assoc V (vUnit V C) a a')).symm = pa.coev := by
    rw [Category.assoc, eHomCast_trans]; convert unitTensor_eId_vUnit_left V pa.coev
  rw [hcoev, ← eHomCast_dom_postCompHom', eHomCast_trans_assoc]

lemma exactLeftStarMap_eq_formula {a a' b b' : C}
    (pa : VExactPairing V a' a) (pb : VExactPairing V b' b) :
    exactLeftStarMap V pa pb =
      tensorLeftHom V a b (eId V a') ≫
      preCompHom V (vTensor V a' b) pa.coev ≫
      tensorRightHom V (vUnit V C) (vTensor V a' b) (eId V b') ≫
      eHomCast V (vUnit_tensor V b') (vTensor_assoc V a' b b') ≫
      postCompHom V b' (unitTensor V (eId V a') pb.ev ≫ eHomCast V rfl (tensor_vUnit V a')) := by
  dsimp only [exactLeftStarMap, Iso.trans_hom, Iso.symm_hom]
  rw [eHomCastIso_hom, eHomCastIso_hom, vTensorLeftHomIso_hom, vTensorRightHomIso_inv,
    vCoev_eq, vEv_eq]
  simp only [Category.assoc]
  rw [eHomCast_tensorLeftHom'_assoc, eHomCast_trans_assoc, eHomCast_preCompHom'_assoc,
    eHomCast_rfl, Category.id_comp]
  have hcoev : (unitTensor V pa.coev (eId V (vUnit V C)) ≫
      eHomCast V (vUnit_tensor V (vUnit V C)) rfl) ≫
      eHomCast V rfl ((congrArg (vTensor V a') (tensor_vUnit V a).symm).trans
        (vTensor_assoc V a' a (vUnit V C)).symm).symm = pa.coev := by
    rw [Category.assoc, eHomCast_trans]; convert unitTensor_eId_vUnit_right V pa.coev
  rw [hcoev, ← eHomCast_dom_postCompHom', eHomCast_trans_assoc]

lemma exactRightStarMap_congr {a a' a'' b b' b'' : C}
    (pa : VExactPairing V a a') (pa' : VExactPairing V a a'')
    (pb : VExactPairing V b b') (pb' : VExactPairing V b b'')
    (ha : a' = a'') (hb : b' = b'')
    (hca : pa'.coev = pa.coev ≫ eHomCast V rfl (congrArg (vTensor V a) ha))
    (heb : pb'.ev = pb.ev ≫ eHomCast V (congrArg (vTensor V · b) hb) rfl) :
    exactRightStarMap V pa' pb' = exactRightStarMap V pa pb ≫ eHomCast V hb ha := by
  subst ha hb; simp only [eHomCast_rfl, Category.comp_id] at hca heb ⊢
  rw [exactRightStarMap_eq_formula, exactRightStarMap_eq_formula, hca, heb]

lemma exactLeftStarMap_congr {a a' a'' b b' b'' : C}
    (pa : VExactPairing V a' a) (pa' : VExactPairing V a'' a)
    (pb : VExactPairing V b' b) (pb' : VExactPairing V b'' b)
    (ha : a' = a'') (hb : b' = b'')
    (hca : pa'.coev = pa.coev ≫ eHomCast V rfl (congrArg (vTensor V · a) ha))
    (heb : pb'.ev = pb.ev ≫ eHomCast V (congrArg (vTensor V b) hb) rfl) :
    exactLeftStarMap V pa' pb' = exactLeftStarMap V pa pb ≫ eHomCast V hb ha := by
  subst ha hb; simp only [eHomCast_rfl, Category.comp_id] at hca heb ⊢
  rw [exactLeftStarMap_eq_formula, exactLeftStarMap_eq_formula, hca, heb]

/-- Full $\mathcal{V}$-morphism right-predual transposition isomorphism
`(a ⟶[V] b) ≅ (rightDual V b ⟶[V] rightDual V a)` . -/
def rightDualStarIso [RightRigidVMonoidal V C] (a b : C) :
    (a ⟶[V] b) ≅ (rightDual V b ⟶[V] rightDual V a) :=
  eHomCastIso V (vUnit_tensor V a).symm rfl ≪≫
    vTensorRightHomIso V (vUnit V C) b a (rightDual V a) ≪≫
    (vTensorLeftHomIso V b (rightDual V b) (vUnit V C) (rightDual V a)).symm ≪≫
    eHomCastIso V (tensor_vUnit V (rightDual V b)) rfl

/-- Full $\mathcal{V}$-morphism right-predual transposition map
`(a ⟶[V] b) ⟶ (rightDual V b ⟶[V] rightDual V a)` . -/
@[expose] def rightDualStarMap [RightRigidVMonoidal V C] (a b : C) :
    (a ⟶[V] b) ⟶ (rightDual V b ⟶[V] rightDual V a) :=
  (rightDualStarIso V a b).hom

/-- Inverse of `rightDualStarMap V a b`. -/
@[expose] def rightDualStarInv [RightRigidVMonoidal V C] (a b : C) :
    (rightDual V b ⟶[V] rightDual V a) ⟶ (a ⟶[V] b) :=
  (rightDualStarIso V a b).inv

/-- Full $\mathcal{V}$-morphism left-dual transposition isomorphism
`(a ⟶[V] b) ≅ (leftDual V b ⟶[V] leftDual V a)` . -/
def leftDualStarIso [LeftRigidVMonoidal V C] (a b : C) :
    (a ⟶[V] b) ≅ (leftDual V b ⟶[V] leftDual V a) :=
  eHomCastIso V (tensor_vUnit V a).symm rfl ≪≫
    vTensorLeftHomIso V (leftDual V a) a (vUnit V C) b ≪≫
    (vTensorRightHomIso V (vUnit V C) (leftDual V a) (leftDual V b) b).symm ≪≫
    eHomCastIso V (vUnit_tensor V (leftDual V b)) rfl

/-- Full $\mathcal{V}$-morphism left-dual transposition map
`(a ⟶[V] b) ⟶ (leftDual V b ⟶[V] leftDual V a)` . -/
@[expose] def leftDualStarMap [LeftRigidVMonoidal V C] (a b : C) :
    (a ⟶[V] b) ⟶ (leftDual V b ⟶[V] leftDual V a) :=
  (leftDualStarIso V a b).hom

/-- Inverse of `leftDualStarMap V a b`. -/
@[expose] def leftDualStarInv [LeftRigidVMonoidal V C] (a b : C) :
    (leftDual V b ⟶[V] leftDual V a) ⟶ (a ⟶[V] b) :=
  (leftDualStarIso V a b).inv

@[simp] theorem rightDualStarIso_hom [RightRigidVMonoidal V C] (a b : C) :
    (rightDualStarIso V a b).hom = rightDualStarMap V a b := rfl

@[simp] theorem rightDualStarIso_inv [RightRigidVMonoidal V C] (a b : C) :
    (rightDualStarIso V a b).inv = rightDualStarInv V a b := rfl

@[reassoc (attr := simp)] theorem rightDualStarMap_comp_inv [RightRigidVMonoidal V C]
    (a b : C) :
    rightDualStarMap V a b ≫ rightDualStarInv V a b = 𝟙 (a ⟶[V] b) :=
  (rightDualStarIso V a b).hom_inv_id

@[reassoc (attr := simp)] theorem rightDualStarInv_comp_map [RightRigidVMonoidal V C]
    (a b : C) :
    rightDualStarInv V a b ≫ rightDualStarMap V a b =
      𝟙 (rightDual V b ⟶[V] rightDual V a) :=
  (rightDualStarIso V a b).inv_hom_id

@[simp] theorem leftDualStarIso_hom [LeftRigidVMonoidal V C] (a b : C) :
    (leftDualStarIso V a b).hom = leftDualStarMap V a b := rfl

@[simp] theorem leftDualStarIso_inv [LeftRigidVMonoidal V C] (a b : C) :
    (leftDualStarIso V a b).inv = leftDualStarInv V a b := rfl

@[reassoc (attr := simp)] theorem leftDualStarMap_comp_inv [LeftRigidVMonoidal V C] (a b : C) :
    leftDualStarMap V a b ≫ leftDualStarInv V a b = 𝟙 (a ⟶[V] b) :=
  (leftDualStarIso V a b).hom_inv_id

@[reassoc (attr := simp)] theorem leftDualStarInv_comp_map [LeftRigidVMonoidal V C] (a b : C) :
    leftDualStarInv V a b ≫ leftDualStarMap V a b = 𝟙 (leftDual V b ⟶[V] leftDual V a) :=
  (leftDualStarIso V a b).inv_hom_id

theorem rightDualStarMap_eq_formula [RightRigidVMonoidal V C] (a b : C) :
    rightDualStarMap V a b =
      tensorRightHom V a b (eId V (rightDual V a)) ≫
      preCompHom V (vTensor V b (rightDual V a)) (vCoev V a (rightDual V a)) ≫
      tensorLeftHom V (vUnit V C) (vTensor V b (rightDual V a)) (eId V (rightDual V b)) ≫
      eHomCast V (tensor_vUnit V (rightDual V b))
        (vTensor_assoc V (rightDual V b) b (rightDual V a)).symm ≫
      postCompHom V (rightDual V b)
        (unitTensor V (vEv V b (rightDual V b)) (eId V (rightDual V a)) ≫
          eHomCast V rfl (vUnit_tensor V (rightDual V a))) :=
  exactRightStarMap_eq_formula V (instVExactPairingRightDual V a) (instVExactPairingRightDual V b)

theorem rightDualStarInv_eq_formula [RightRigidVMonoidal V C] (a b : C) :
    rightDualStarInv V a b =
      tensorLeftHom V (rightDual V b) (rightDual V a) (eId V b) ≫
      preCompHom V (vTensor V b (rightDual V a)) (vCoev V b (rightDual V b)) ≫
      tensorRightHom V (vUnit V C) (vTensor V b (rightDual V a)) (eId V a) ≫
      eHomCast V (vUnit_tensor V a) (vTensor_assoc V b (rightDual V a) a) ≫
      postCompHom V a
        (unitTensor V (eId V b) (vEv V a (rightDual V a)) ≫
          eHomCast V rfl (tensor_vUnit V b)) := by
  dsimp only [rightDualStarInv, rightDualStarIso, Iso.trans_inv, Iso.symm_inv]
  rw [eHomCastIso_inv, eHomCastIso_inv, vTensorLeftHomIso_hom, vTensorRightHomIso_inv]
  simp only [Category.assoc]
  rw [eHomCast_tensorLeftHom'_assoc, eHomCast_trans_assoc, eHomCast_preCompHom'_assoc,
    eHomCast_rfl, Category.id_comp]
  have hcoev : (unitTensor V (vCoev V b (rightDual V b)) (eId V (vUnit V C)) ≫
      eHomCast V (vUnit_tensor V (vUnit V C)) rfl) ≫
      eHomCast V rfl ((congrArg (vTensor V b) (tensor_vUnit V (rightDual V b)).symm).trans
        (vTensor_assoc V b (rightDual V b) (vUnit V C)).symm).symm =
      vCoev V b (rightDual V b) := by
    rw [Category.assoc, eHomCast_trans]
    convert unitTensor_eId_vUnit_right V (vCoev V b (rightDual V b))
  rw [hcoev, ← eHomCast_dom_postCompHom', eHomCast_trans_assoc]

theorem leftDualStarMap_eq_formula [LeftRigidVMonoidal V C] (a b : C) :
    leftDualStarMap V a b =
      tensorLeftHom V a b (eId V (leftDual V a)) ≫
      preCompHom V (vTensor V (leftDual V a) b) (vCoev V (leftDual V a) a) ≫
      tensorRightHom V (vUnit V C) (vTensor V (leftDual V a) b) (eId V (leftDual V b)) ≫
      eHomCast V (vUnit_tensor V (leftDual V b))
        (vTensor_assoc V (leftDual V a) b (leftDual V b)) ≫
      postCompHom V (leftDual V b)
        (unitTensor V (eId V (leftDual V a)) (vEv V (leftDual V b) b) ≫
          eHomCast V rfl (tensor_vUnit V (leftDual V a))) :=
  exactLeftStarMap_eq_formula V (instVExactPairingLeftDual V a) (instVExactPairingLeftDual V b)

theorem leftDualStarInv_eq_formula [LeftRigidVMonoidal V C] (a b : C) :
    leftDualStarInv V a b =
      tensorRightHom V (leftDual V b) (leftDual V a) (eId V b) ≫
      preCompHom V (vTensor V (leftDual V a) b) (vCoev V (leftDual V b) b) ≫
      tensorLeftHom V (vUnit V C) (vTensor V (leftDual V a) b) (eId V a) ≫
      eHomCast V (tensor_vUnit V a) (vTensor_assoc V a (leftDual V a) b).symm ≫
      postCompHom V a
        (unitTensor V (vEv V (leftDual V a) a) (eId V b) ≫
          eHomCast V rfl (vUnit_tensor V b)) := by
  dsimp only [leftDualStarInv, leftDualStarIso, Iso.trans_inv, Iso.symm_inv]
  rw [eHomCastIso_inv, eHomCastIso_inv, vTensorRightHomIso_hom, vTensorLeftHomIso_inv]
  simp only [Category.assoc]
  rw [eHomCast_tensorRightHom'_assoc, eHomCast_trans_assoc, eHomCast_preCompHom'_assoc,
    eHomCast_rfl, Category.id_comp]
  have hcoev : (unitTensor V (eId V (vUnit V C)) (vCoev V (leftDual V b) b) ≫
      eHomCast V (tensor_vUnit V (vUnit V C)) rfl) ≫
      eHomCast V rfl ((congrArg (vTensor V · b) (vUnit_tensor V (leftDual V b)).symm).trans
        (vTensor_assoc V (vUnit V C) (leftDual V b) b)).symm =
      vCoev V (leftDual V b) b := by
    rw [Category.assoc, eHomCast_trans]
    convert unitTensor_eId_vUnit_left V (vCoev V (leftDual V b) b)
  rw [hcoev, ← eHomCast_dom_postCompHom', eHomCast_trans_assoc]

@[simp] theorem comp_rightDualStarMap [RightRigidVMonoidal V C] {a b : C}
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    f ≫ rightDualStarMap V a b = vRightMate V f := by
  rw [rightDualStarMap_eq_formula, ← Category.assoc, ← Category.assoc, ← Category.assoc,
    ← Category.assoc, comp_tensorRightHom, comp_preCompHom, comp_tensorLeftHom]
  have h1 : unitTensor V (eId V (rightDual V b))
      (unitComp V (vCoev V a (rightDual V a)) (unitTensor V f (eId V (rightDual V a)))) =
      unitComp V (unitTensor V (eId V (rightDual V b)) (vCoev V a (rightDual V a)))
        (unitTensor V (eId V (rightDual V b)) (unitTensor V f (eId V (rightDual V a)))) := by
    rw [unitTensor_unitComp_interchange, unitComp_eId_left]
  rw [h1, comp_postCompHom, vRightMate_def, unitComp_eHomCast_left', unitComp_assoc,
    unitComp_eHomCast_left', Category.assoc, eHomCast_trans, unitComp_eHomCast_right']
  simp only [eHomCast_rfl, Category.comp_id]

theorem eId_comp_rightDualStarMap [RightRigidVMonoidal V C] (a : C) :
    eId V a ≫ rightDualStarMap V a a = eId V (rightDual V a) :=
  (comp_rightDualStarMap V (eId V a)).trans (vRightMate_id V)

@[simp] theorem comp_leftDualStarMap [LeftRigidVMonoidal V C] {a b : C}
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    f ≫ leftDualStarMap V a b = vLeftMate V f := by
  rw [leftDualStarMap_eq_formula, ← Category.assoc, ← Category.assoc, ← Category.assoc,
    ← Category.assoc, comp_tensorLeftHom, comp_preCompHom, comp_tensorRightHom]
  have h1 : unitTensor V (unitComp V (vCoev V (leftDual V a) a)
      (unitTensor V (eId V (leftDual V a)) f)) (eId V (leftDual V b)) =
      unitComp V (unitTensor V (vCoev V (leftDual V a) a) (eId V (leftDual V b)))
        (unitTensor V (unitTensor V (eId V (leftDual V a)) f) (eId V (leftDual V b))) := by
    rw [unitTensor_unitComp_interchange, unitComp_eId_left]
  rw [h1, comp_postCompHom, vLeftMate_def, unitComp_eHomCast_left', unitComp_assoc,
    unitComp_eHomCast_left', Category.assoc, eHomCast_trans, unitComp_eHomCast_right']
  simp only [eHomCast_rfl, Category.comp_id]

theorem eId_comp_leftDualStarMap [LeftRigidVMonoidal V C] (a : C) :
    eId V a ≫ leftDualStarMap V a a = eId V (leftDual V a) :=
  (comp_leftDualStarMap V (eId V a)).trans (vLeftMate_id V)

theorem rightDualStarInv_eq_exactLeftStarMap [RightRigidVMonoidal V C] (a b : C) :
    rightDualStarInv V a b =
      exactLeftStarMap V (instVExactPairingRightDual V b) (instVExactPairingRightDual V a) :=
  (rightDualStarInv_eq_formula V a b).trans (exactLeftStarMap_eq_formula V _ _).symm

theorem leftDualStarInv_eq_exactRightStarMap [LeftRigidVMonoidal V C] (a b : C) :
    leftDualStarInv V a b =
      exactRightStarMap V (instVExactPairingLeftDual V b) (instVExactPairingLeftDual V a) :=
  (leftDualStarInv_eq_formula V a b).trans (exactRightStarMap_eq_formula V _ _).symm

end DualStarMaps

end Papers.arxiv_1701_00567
