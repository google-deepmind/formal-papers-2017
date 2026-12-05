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
public import Papers.arxiv_1701_00567.RotationDualEquiv

/-!
# Section 2.7: Left-Dual Rotation Equivalence and Symmetric Specialization

Formalizes the strict $\mathcal{V}$-monoidal left-dual functor and equivalence from Section 2.7
(Rigidity, `enriched.tex:1538-1614`) of Morrison and Penneys (`arXiv:1701.00567v1`) under
standard Lean axioms:

- `Papers.arxiv_1701_00567.leftDualFunctor`,
  `Papers.arxiv_1701_00567.leftDualInvFunctor`,
  `Papers.arxiv_1701_00567.leftDualEquiv`: the left-dual equivalence
  $*_{\mathrm{L}} : \mathcal{C} \simeq \mathrm{Rotate}\ \mathcal{V}\ (-1)\ (-1)\ \mathcal{C}$
  for any braided `V` and rigid `V`-monoidal `C` with `[StrictVDualPairings V C]`.
- `Papers.arxiv_1701_00567.rotateNegOneEquivCRot` and
  `Papers.arxiv_1701_00567.leftDualCRotEquivOfSymmetric`: when `V` is symmetric braided
  (`[SymmetricCategory V]`), `Rotate V (-1) (-1) C` identifies with `CRot V C = Rotate V 1 1 C`,
  yielding the equivalence $\mathcal{C} \simeq \mathcal{C}^{\mathrm{rot}}$ for left duals.

## Source correspondence

- `enriched.tex`, Section 2.7 (Rigidity, lines 1538–1614,
  `arXiv:1701.00567v1`).

## Formalization notes

- For non-symmetric braided `V`, the left-dual star map `leftDualStarMap` reverses composition
  via the inverse braiding `β⁻¹`, so `leftDualFunctor` lands in `Rotate V (-1) (-1) C` rather
  than `CRot V C` (explicitly separated by the `Vec_{ℤ/3ℤ}^χ` counterexample in
  `RotationSignErratum.lean`); under `[SymmetricCategory V]` the two agree.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory

namespace Papers.arxiv_1701_00567

universe w v u₁

section LeftDualEquivalence

variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable (C : Type u₁) [VMonoidalCategory V C] [RigidVMonoidal V C] [StrictVDualPairings V C]

lemma leftDual_vTensor_neg_one_eq (a b : C) :
    Rotate.of V (-1) (-1) (leftDual V (vTensor V a b)) =
      vTensor V (Rotate.of V (-1) (-1) (leftDual V a))
        (Rotate.of V (-1) (-1) (leftDual V b)) :=
  Rotate.ext ((StrictVDuals.leftDual_vTensor (V := V) a b).trans
    (rotTensor_odd_of_to V odd_neg_one (leftDual V a) (leftDual V b)).symm)

/-- The strict $\mathcal{V}$-monoidal left-dual functor
$*_{\mathrm{L}} : \mathcal{C} \to \mathrm{Rotate}\ \mathcal{V}\ (-1)\ (-1)\ \mathcal{C}$
(Rigidity, `enriched.tex:1545-1565`) sending $c \mapsto c^*$ and $f \mapsto
\text{leftDualStarMap}$. -/
@[expose] noncomputable def leftDualFunctor : VMonoidalFunctor V C (Rotate V (-1) (-1) C) :=
  VMonoidalFunctor.mkStrictOfSeparate
    { obj := fun c ↦ Rotate.of V (-1) (-1) (leftDual V c)
      map := fun a b ↦ leftDualStarMap V a b ≫
        eqToHom (rotHom_odd_of V odd_neg_one (leftDual V a) (leftDual V b)).symm
      map_id := fun a ↦ by
        rw [rotate_eId_odd_of_eq V odd_neg_one, ← Category.assoc, eId_comp_leftDualStarMap]
      map_comp := fun a b c ↦ by
        have hten : ∀ {A₁ A₂ B₁ B₂ : V} (ha : A₁ = A₂) (hb : B₁ = B₂),
            eqToHom (congrArg₂ (· ⊗ ·) ha hb) = eqToHom ha ⊗ₘ eqToHom hb := fun ha hb ↦ by
          subst ha hb; simp
        rw [eComp_rotate_odd_neg_one_of, eComp_comp_leftDualStarMap_assoc V a b c]
        symm
        rw [← Category.assoc _ (eqToHom _),
          hten (rotHom_odd_of V odd_neg_one (leftDual V a) (leftDual V b))
            (rotHom_odd_of V odd_neg_one (leftDual V b) (leftDual V c)),
          tensorHom_comp_tensorHom]
        simp only [Category.assoc]
        rw [eqToHom_trans, eqToHom_refl, Category.comp_id,
          eqToHom_trans, eqToHom_refl, Category.comp_id] }
    (Rotate.ext (StrictVDuals.leftDual_vUnit (V := V) (C := C)))
    (leftDual_vTensor_neg_one_eq V C)
    (fun a b c ↦ by
      dsimp only [EnrichedFunctor.map, EnrichedFunctor.obj]
      rw [Category.assoc, tensorRightHom_rotate_odd_of V odd_neg_one]
      rw [Category.assoc (leftDualStarMap V a c), ← Category.assoc (eqToHom _),
        eqToHom_trans, eqToHom_refl, Category.id_comp]
      have hcast := eqToHom_rotHom_odd_of_symm_eHomCast_pub V odd_neg_one
        (leftDual_vTensor_neg_one_eq V C a b) (leftDual_vTensor_neg_one_eq V C c b)
        ((StrictVDuals.leftDual_vTensor (V := V) a b).trans
          (rotTensor_odd_of_to V odd_neg_one (leftDual V a) (leftDual V b)).symm)
        ((StrictVDuals.leftDual_vTensor (V := V) c b).trans
          (rotTensor_odd_of_to V odd_neg_one (leftDual V c) (leftDual V b)).symm)
      rw [hcast, ← eHomCast_trans V
        (StrictVDuals.leftDual_vTensor (V := V) c b)
        (rotTensor_odd_of_to V odd_neg_one (leftDual V c) (leftDual V b)).symm
        (StrictVDuals.leftDual_vTensor (V := V) a b)
        (rotTensor_odd_of_to V odd_neg_one (leftDual V a) (leftDual V b)).symm]
      simp only [Category.assoc]
      slice_lhs 4 5 =>
        rw [leftDualStarMap_tensor_vUnit_compat V C a b c b
          (StrictVDuals.leftDual_vTensor a b) (StrictVDuals.leftDual_vTensor c b)]
      slice_lhs 1 3 => rw [← tensorRightHom_def]
      slice_lhs 1 2 =>
        exact exactLeftStarMap_tensorRight V (instVExactPairingLeftDual V a)
          (instVExactPairingLeftDual V b) (instVExactPairingLeftDual V c)
      rw [← leftDualStarMap_eq_exact]; simp only [Category.assoc])
    (fun a b d ↦ by
      dsimp only [EnrichedFunctor.map, EnrichedFunctor.obj]
      rw [Category.assoc, tensorLeftHom_rotate_odd_of V odd_neg_one]
      rw [Category.assoc (leftDualStarMap V b d), ← Category.assoc (eqToHom _),
        eqToHom_trans, eqToHom_refl, Category.id_comp]
      have hcast := eqToHom_rotHom_odd_of_symm_eHomCast_pub V odd_neg_one
        (leftDual_vTensor_neg_one_eq V C a b) (leftDual_vTensor_neg_one_eq V C a d)
        ((StrictVDuals.leftDual_vTensor (V := V) a b).trans
          (rotTensor_odd_of_to V odd_neg_one (leftDual V a) (leftDual V b)).symm)
        ((StrictVDuals.leftDual_vTensor (V := V) a d).trans
          (rotTensor_odd_of_to V odd_neg_one (leftDual V a) (leftDual V d)).symm)
      rw [hcast, ← eHomCast_trans V
        (StrictVDuals.leftDual_vTensor (V := V) a d)
        (rotTensor_odd_of_to V odd_neg_one (leftDual V a) (leftDual V d)).symm
        (StrictVDuals.leftDual_vTensor (V := V) a b)
        (rotTensor_odd_of_to V odd_neg_one (leftDual V a) (leftDual V b)).symm]
      simp only [Category.assoc]
      slice_lhs 4 5 =>
        rw [leftDualStarMap_tensor_vUnit_compat V C a b a d
          (StrictVDuals.leftDual_vTensor a b) (StrictVDuals.leftDual_vTensor a d)]
      slice_lhs 1 3 => rw [← tensorLeftHom_def]
      slice_lhs 1 2 =>
        exact exactLeftStarMap_tensorLeft V (instVExactPairingLeftDual V b)
          (instVExactPairingLeftDual V a) (instVExactPairingLeftDual V d)
      rw [← leftDualStarMap_eq_exact]; simp only [Category.assoc])

@[simp]
lemma leftDualFunctor_obj (c : C) :
    (leftDualFunctor V C).obj c = Rotate.of V (-1) (-1) (leftDual V c) := rfl

@[simp]
lemma leftDualFunctor_map (a b : C) :
    (leftDualFunctor V C).map a b = leftDualStarMap V a b ≫
      eqToHom (rotHom_odd_of V odd_neg_one (leftDual V a) (leftDual V b)).symm := rfl

lemma leftDualFunctor_isStrict : (leftDualFunctor V C).IsStrict :=
  ⟨leftDual_vTensor_neg_one_eq V C, fun _ _ ↦ rfl⟩

/-- The strict $\mathcal{V}$-monoidal inverse functor
$\mathrm{Rotate}\ \mathcal{V}\ (-1)\ (-1)\ \mathcal{C} \to \mathcal{C}$ sending
$x \mapsto x_*$ and reversing morphisms with `rightDualStarMap`. -/
@[expose] noncomputable def leftDualInvFunctor :
    VMonoidalFunctor V (Rotate V (-1) (-1) C) C :=
  VMonoidalFunctor.mkStrictOfSeparate
    { obj := fun x ↦ rightDual V x.to
      map := fun x y ↦ eqToHom (rotHom_odd V odd_neg_one x y) ≫ rightDualStarMap V y.to x.to
      map_id := fun x ↦ by
        rw [rotate_eId_odd V odd_neg_one x, Category.assoc, ← Category.assoc (eqToHom _),
          eqToHom_trans, eqToHom_refl, Category.id_comp, eId_comp_rightDualStarMap]
      map_comp := fun x y z ↦ by
        have hten : ∀ {A₁ A₂ B₁ B₂ : V} (ha : A₁ = A₂) (hb : B₁ = B₂),
            eqToHom (congrArg₂ (· ⊗ ·) ha hb) = eqToHom ha ⊗ₘ eqToHom hb := fun ha hb ↦ by
          subst ha hb; simp
        rw [eComp_rotate_odd_neg_one]
        simp only [Category.assoc]
        slice_lhs 4 5 => rw [eqToHom_trans, eqToHom_refl]
        simp only [Category.id_comp]
        slice_lhs 3 4 => rw [eComp_comp_rightDualStarMap V z.to y.to x.to]
        slice_lhs 2 3 => rw [← braiding_inv_naturality]
        slice_lhs 3 4 => rw [Iso.inv_hom_id]
        simp only [Category.id_comp, ← tensorHom_comp_tensorHom_assoc]
        rw [hten] }
    ((congrArg (rightDual V) (rotUnit_to V (-1))).trans
      (StrictVDuals.rightDual_vUnit (V := V) (C := C)))
    (fun x y ↦ (congrArg (rightDual V) (rotTensor_odd_to V odd_neg_one x y)).trans
      (StrictVDuals.rightDual_vTensor y.to x.to))
    (fun x y z ↦ by
      dsimp only [EnrichedFunctor.map, EnrichedFunctor.obj]
      simp only [Category.assoc]
      slice_lhs 1 3 => rw [tensorRightHom_rotate_odd V odd_neg_one x z y]
      simp only [Category.assoc]
      slice_lhs 4 5 => rw [eqToHom_trans, eqToHom_refl]
      simp only [Category.id_comp]
      slice_lhs 3 4 => rw [eHomCast_comp_rightDualStarMap V]
      slice_lhs 4 5 => rw [eHomCast_trans]
      slice_lhs 3 4 =>
        rw [rightDualStarMap_tensor_vUnit_compat V C y.to z.to y.to x.to
          (StrictVDuals.rightDual_vTensor y.to z.to) (StrictVDuals.rightDual_vTensor y.to x.to)]
      slice_lhs 2 3 =>
        exact exactRightStarMap_tensorLeft V (instVExactPairingRightDual V z.to)
          (instVExactPairingRightDual V y.to) (instVExactPairingRightDual V x.to)
      rw [← rightDualStarMap_eq_exact, ← tensorRightHom_def])
    (fun x y w ↦ by
      dsimp only [EnrichedFunctor.map, EnrichedFunctor.obj]
      simp only [Category.assoc]
      slice_lhs 1 3 => rw [tensorLeftHom_rotate_odd V odd_neg_one x y w]
      simp only [Category.assoc]
      slice_lhs 4 5 => rw [eqToHom_trans, eqToHom_refl]
      simp only [Category.id_comp]
      slice_lhs 3 4 => rw [eHomCast_comp_rightDualStarMap V]
      slice_lhs 4 5 => rw [eHomCast_trans]
      slice_lhs 3 4 =>
        rw [rightDualStarMap_tensor_vUnit_compat V C w.to x.to y.to x.to
          (StrictVDuals.rightDual_vTensor w.to x.to) (StrictVDuals.rightDual_vTensor y.to x.to)]
      slice_lhs 2 3 =>
        exact exactRightStarMap_tensorRight V (instVExactPairingRightDual V w.to)
          (instVExactPairingRightDual V x.to) (instVExactPairingRightDual V y.to)
      rw [← rightDualStarMap_eq_exact, ← tensorLeftHom_def])

@[simp]
lemma leftDualInvFunctor_obj (x : Rotate V (-1) (-1) C) :
    (leftDualInvFunctor V C).obj x = rightDual V x.to := rfl

@[simp]
lemma leftDualInvFunctor_map (x y : Rotate V (-1) (-1) C) :
    (leftDualInvFunctor V C).map x y =
      eqToHom (rotHom_odd V odd_neg_one x y) ≫ rightDualStarMap V y.to x.to := rfl

lemma leftDualInvFunctor_isStrict : (leftDualInvFunctor V C).IsStrict :=
  ⟨fun x y ↦ (congrArg (rightDual V) (rotTensor_odd_to V odd_neg_one x y)).trans
    (StrictVDuals.rightDual_vTensor y.to x.to), fun _ _ ↦ rfl⟩

private lemma lr_obj_to (x : Rotate V (-1) (-1) C) :
    ((leftDualFunctor V C).obj ((leftDualInvFunctor V C).obj x)).to =
      leftDual V (rightDual V x.to) := rfl

private lemma rl_obj_eq_l (a : C) :
    (leftDualInvFunctor V C).obj ((leftDualFunctor V C).obj a) =
      rightDual V (leftDual V a) := rfl

private lemma rotHom_lr_inv (x : Rotate V (-1) (-1) C) :
    ((leftDualFunctor V C).obj ((leftDualInvFunctor V C).obj x) ⟶[V] x) =
      (x.to ⟶[V] leftDual V (rightDual V x.to)) :=
  (rotHom_odd V odd_neg_one _ x).trans (congrArg (x.to ⟶[V] ·) (lr_obj_to V C x))

private lemma rotHom_lr_hom (x : Rotate V (-1) (-1) C) :
    (x ⟶[V] (leftDualFunctor V C).obj ((leftDualInvFunctor V C).obj x)) =
      (leftDual V (rightDual V x.to) ⟶[V] x.to) :=
  (rotHom_odd V odd_neg_one x _).trans (congrArg (· ⟶[V] x.to) (lr_obj_to V C x))

private lemma eqToHom_lr_inv_cancel (x : Rotate V (-1) (-1) C) :
    eqToHom (rotHom_lr_inv V C x).symm ≫
      eqToHom (rotHom_odd V odd_neg_one
        ((leftDualFunctor V C).obj ((leftDualInvFunctor V C).obj x)) x) =
      eHomCast V rfl (lr_obj_to V C x).symm := by
  rw [eqToHom_trans]; rfl

private lemma eqToHom_lr_hom_cancel (x : Rotate V (-1) (-1) C) :
    eqToHom (rotHom_lr_hom V C x).symm ≫
      eqToHom (rotHom_odd V odd_neg_one x
        ((leftDualFunctor V C).obj ((leftDualInvFunctor V C).obj x))) =
      eHomCast V (lr_obj_to V C x).symm rfl := by
  rw [eqToHom_trans]; rfl

private lemma eqToHom_lr_inv_eq (x : Rotate V (-1) (-1) C) :
    eqToHom (rotHom_odd V odd_neg_one
        ((leftDualFunctor V C).obj ((leftDualInvFunctor V C).obj x)) x).symm =
      eHomCast V rfl (lr_obj_to V C x) ≫ eqToHom (rotHom_lr_inv V C x).symm := by
  have h0 : ∀ {a b b' : C} (hb : b = b') {Z : V} (p : (a ⟶[V] b) = Z)
      (q : (a ⟶[V] b') = Z), eqToHom p = eHomCast V rfl hb ≫ eqToHom q := by
    intro a b b' hb Z p q; subst hb; rw [eHomCast_rfl, Category.id_comp]
  exact h0 (lr_obj_to V C x) _ _

omit [RigidVMonoidal V C] [StrictVDualPairings V C] in
private lemma eHomCast_eq_eqToHom_l {a a' b b' : C} (ha : a = a') (hb : b = b') :
    eHomCast V ha hb = eqToHom (congrArg₂ (· ⟶[V] ·) ha hb) := by
  subst ha hb; rfl

omit [RigidVMonoidal V C] [StrictVDualPairings V C] in
private lemma eHomCast_rot_trans {a a' b b' c' : Rotate V (-1) (-1) C}
    (ha : a = a') (hb : b = b') (hc : b' = c') :
    eHomCast V ha hb ≫ eHomCast V rfl hc = eHomCast V ha (hb.trans hc) := by
  subst ha hb hc; simp

omit [RigidVMonoidal V C] [StrictVDualPairings V C] in
private lemma eqToHom_rotHom_lr_symm {k : ℤ} (hk : Odd k) {x₁ x₂ y₁ y₂ : Rotate V k k C}
    (hx : x₁ = x₂) (hy : y₁ = y₂) :
    eqToHom (rotHom_odd V hk x₁ y₁).symm ≫ eHomCast V hx hy =
      eHomCast V (congrArg Rotate.to hy) (congrArg Rotate.to hx) ≫
        eqToHom (rotHom_odd V hk x₂ y₂).symm := by
  subst hx hy; simp

omit [RigidVMonoidal V C] [StrictVDualPairings V C] in
private lemma unitTensor_eHomCast_l {a a' b b' c c' d d' : C}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (f : 𝟙_ V ⟶ (a ⟶[V] c)) (g : 𝟙_ V ⟶ (b ⟶[V] d)) :
    unitTensor V (f ≫ eHomCast V ha hc) (g ≫ eHomCast V hb hd) =
      unitTensor V f g ≫
        eHomCast V (congrArg₂ (vTensor V) ha hb) (congrArg₂ (vTensor V) hc hd) := by
  subst ha hb hc hd; simp

omit [RigidVMonoidal V C] [StrictVDualPairings V C] in
private lemma unitComp_eHomCast_outer_l {a a' b c c' : C}
    (ha : a = a') (hc : c = c') (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (b ⟶[V] c)) :
    unitComp V (f ≫ eHomCast V ha rfl) (g ≫ eHomCast V rfl hc) =
      unitComp V f g ≫ eHomCast V ha hc := by
  subst ha hc; simp

omit [RigidVMonoidal V C] [StrictVDualPairings V C] in
private lemma unitComp_eHomCast_inner_l {a b b' c : C} (hb : b = b')
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (b ⟶[V] c)) :
    unitComp V (f ≫ eHomCast V rfl hb) (g ≫ eHomCast V hb rfl) = unitComp V f g := by
  subst hb; simp

omit [RigidVMonoidal V C] [StrictVDualPairings V C] in
private lemma unitComp_eId_cast_right_l {a b b₀ b' : C} (f : 𝟙_ V ⟶ (a ⟶[V] b))
    (h0 : b₀ = b) (hb : b₀ = b') :
    unitComp V f (eId V b₀ ≫ eHomCast V h0 hb) = f ≫ eHomCast V rfl (h0.symm.trans hb) := by
  cases h0; cases hb; simp

omit [RigidVMonoidal V C] [StrictVDualPairings V C] in
private lemma preCompHom_eHomCast_cod_l {a b b' c : C} (hb : b = b') (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    preCompHom V c (f ≫ eHomCast V rfl hb) = eHomCast V hb.symm rfl ≫ preCompHom V c f := by
  subst hb; simp

omit [RigidVMonoidal V C] [StrictVDualPairings V C] in
private lemma postCompHom_eHomCast_cod_l {a b b' c : C} (hb : b = b') (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    postCompHom V c (f ≫ eHomCast V rfl hb) = postCompHom V c f ≫ eHomCast V rfl hb := by
  subst hb; simp

omit [RigidVMonoidal V C] [StrictVDualPairings V C] in
private lemma eHomCast_cod_preCompHom_l {a b c c' : C} (hc : c = c') (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    eHomCast V rfl hc ≫ preCompHom V c' f = preCompHom V c f ≫ eHomCast V rfl hc := by
  subst hc; simp

omit [RigidVMonoidal V C] [StrictVDualPairings V C] in
private lemma eComp_braid_tensor_eq_postComp_l {C' : Type u₁} [VMonoidalCategory V C']
    {X Y Z : C'} {A : V} (f : A ⟶ (X ⟶[V] Y)) (g : 𝟙_ V ⟶ (Y ⟶[V] Z)) :
    (λ_ A).inv ≫ (β_ (𝟙_ V) A).hom ≫ (f ⊗ₘ g) ≫ eComp V X Y Z = f ≫ ePostComp V X Y g := by
  rw [braiding_tensorUnit_left_assoc, Iso.inv_hom_id_assoc, tensorHom_def_assoc,
    rightUnitor_inv_naturality_assoc]

private lemma leftDualFunctor_map_comp_inv (a b : C) :
    (leftDualFunctor V C).map a b ≫
        (leftDualInvFunctor V C).map ((leftDualFunctor V C).obj a)
          ((leftDualFunctor V C).obj b) =
      leftDualStarMap V a b ≫ rightDualStarMap V (leftDual V b) (leftDual V a) := by
  change (leftDualStarMap V a b ≫
        eqToHom (rotHom_odd_of V odd_neg_one (leftDual V a) (leftDual V b)).symm) ≫
      (eqToHom (rotHom_odd_of V odd_neg_one (leftDual V a) (leftDual V b)) ≫
        rightDualStarMap V (leftDual V b) (leftDual V a)) =
      leftDualStarMap V a b ≫ rightDualStarMap V (leftDual V b) (leftDual V a)
  rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private lemma leftDualInvFunctor_map_comp_hom (x y : Rotate V (-1) (-1) C) :
    (leftDualInvFunctor V C).map x y ≫
        (leftDualFunctor V C).map ((leftDualInvFunctor V C).obj x)
          ((leftDualInvFunctor V C).obj y) ≫
        eqToHom (rotHom_odd V odd_neg_one
          ((leftDualFunctor V C).obj ((leftDualInvFunctor V C).obj x))
          ((leftDualFunctor V C).obj ((leftDualInvFunctor V C).obj y))) =
      eqToHom (rotHom_odd V odd_neg_one x y) ≫ rightDualStarMap V y.to x.to ≫
        leftDualStarMap V (rightDual V x.to) (rightDual V y.to) ≫
        eHomCast V (lr_obj_to V C y).symm (lr_obj_to V C x).symm := by
  change (eqToHom (rotHom_odd V odd_neg_one x y) ≫ rightDualStarMap V y.to x.to) ≫
      (leftDualStarMap V (rightDual V x.to) (rightDual V y.to) ≫
        eqToHom (rotHom_odd_of V odd_neg_one (leftDual V (rightDual V x.to))
          (leftDual V (rightDual V y.to))).symm) ≫
      eqToHom ((rotHom_odd_of V odd_neg_one (leftDual V (rightDual V x.to))
          (leftDual V (rightDual V y.to))).trans
        (congrArg₂ (· ⟶[V] ·) (lr_obj_to V C y).symm (lr_obj_to V C x).symm)) =
      eqToHom (rotHom_odd V odd_neg_one x y) ≫ rightDualStarMap V y.to x.to ≫
        leftDualStarMap V (rightDual V x.to) (rightDual V y.to) ≫
        eHomCast V (lr_obj_to V C y).symm (lr_obj_to V C x).symm
  rw [eHomCast_eq_eqToHom_l]
  simp only [Category.assoc, eqToHom_trans]

omit [StrictVDualPairings V C] in
private lemma leftDualIso_hom_congr {x y : C} (h : x = y) :
    (leftDualIso V (instVExactPairingRightDual V x)
        (instVExactPairingLeftDual V (rightDual V x))).hom ≫
      eHomCast V h (congrArg (fun z ↦ leftDual V (rightDual V z)) h) =
      (leftDualIso V (instVExactPairingRightDual V y)
        (instVExactPairingLeftDual V (rightDual V y))).hom := by
  subst h; simp

/-- The $\mathcal{V}$-monoidal left-dual equivalence
$\mathcal{C} \simeq \mathrm{Rotate}\ \mathcal{V}\ (-1)\ (-1)\ \mathcal{C}$ (Rigidity,
`enriched.tex:1545-1565`) for any braided `V` and rigid `V`-monoidal `C` with
`[StrictVDualPairings V C]`. -/
noncomputable def leftDualEquiv : VMonoidalEquivalence V C (Rotate V (-1) (-1) C) :=
  VMonoidalEquivalence.ofIsoInverse (leftDualFunctor V C) (leftDualInvFunctor V C)
    (fun a ↦ rightDualIso V (instVExactPairingLeftDual V a)
      (instVExactPairingRightDual V (leftDual V a)))
    (fun a b ↦ by
      let u (x : C) := rightDualIso V (instVExactPairingLeftDual V x)
        (instVExactPairingRightDual V (leftDual V x))
      rw [← Iso.cancel_iso_inv_left (λ_ (a ⟶[V] b)), postCompHom_eq_braid_eComp,
        preCompHom_eq_leftUnitor_eComp, leftDualFunctor_map_comp_inv]
      have hL : leftDualStarInv V a b ≫ postCompHom V a (u b).hom =
          exactRightStarMap V (instVExactPairingRightDual V (leftDual V b))
            (instVExactPairingLeftDual V a) := by
        rw [leftDualStarInv_eq_exactRightStarMap]
        exact exactRightStarMap_comp_postComp_rightDualIso V (instVExactPairingLeftDual V b)
          (instVExactPairingRightDual V (leftDual V b)) (instVExactPairingLeftDual V a)
      have hR : rightDualStarMap V (leftDual V b) (leftDual V a) ≫
            preCompHom V (rightDual V (leftDual V b)) (u a).hom =
          exactRightStarMap V (instVExactPairingRightDual V (leftDual V b))
            (instVExactPairingLeftDual V a) := by
        rw [rightDualStarMap_eq_exact]
        exact exactRightStarMap_comp_preComp_rightDualIso V
          (instVExactPairingRightDual V (leftDual V b)) (instVExactPairingLeftDual V a)
          (instVExactPairingRightDual V (leftDual V a))
      change _ = (leftDualStarMap V a b ≫ rightDualStarMap V (leftDual V b) (leftDual V a)) ≫
        preCompHom V (rightDual V (leftDual V b)) (u a).hom
      calc postCompHom V a (u b).hom
          = (leftDualStarMap V a b ≫ leftDualStarInv V a b) ≫ postCompHom V a (u b).hom := by
            rw [leftDualStarMap_comp_inv, Category.id_comp]
        _ = leftDualStarMap V a b ≫
              (rightDualStarMap V (leftDual V b) (leftDual V a) ≫
                preCompHom V (rightDual V (leftDual V b)) (u a).hom) := by
            rw [Category.assoc, hL, ← hR]
        _ = (leftDualStarMap V a b ≫ rightDualStarMap V (leftDual V b) (leftDual V a)) ≫
              preCompHom V (rightDual V (leftDual V b)) (u a).hom := by
            rw [Category.assoc])
    (fun a b ↦ by
      let F := leftDualFunctor V C; let G := leftDualInvFunctor V C
      let u (x : C) := rightDualIso V (instVExactPairingLeftDual V x)
        (instVExactPairingRightDual V (leftDual V x))
      rw [strict_comp_tensorator_hom V F G (leftDualFunctor_isStrict V C)
        (leftDualInvFunctor_isStrict V C) a b]
      change unitComp V (eId V (vTensor V a b)) (unitTensor V (u a).hom (u b).hom) =
        unitComp V (u (vTensor V a b)).hom
          (eId V (G.obj (F.obj (vTensor V a b))) ≫
            eHomCast V rfl ((congrArg G.obj ((leftDualFunctor_isStrict V C).1 a b)).trans
              ((leftDualInvFunctor_isStrict V C).1 (F.obj a) (F.obj b))))
      rw [unitComp_eId_left]
      have hrl_eq : rightDual V (leftDual V (vTensor V a b)) =
          vTensor V (rightDual V (leftDual V a)) (rightDual V (leftDual V b)) :=
        (congrArg (rightDual V) (StrictVDuals.leftDual_vTensor (V := V) a b)).trans
          (StrictVDuals.rightDual_vTensor (V := V) (leftDual V b) (leftDual V a))
      have hid : unitComp V (u (vTensor V a b)).hom (eId V (G.obj (F.obj (vTensor V a b))) ≫
          eHomCast V rfl ((congrArg G.obj ((leftDualFunctor_isStrict V C).1 a b)).trans
            ((leftDualInvFunctor_isStrict V C).1 (F.obj a) (F.obj b)))) =
          unitComp V (u (vTensor V a b)).hom
            (eId V (rightDual V (leftDual V (vTensor V a b))) ≫ eHomCast V rfl hrl_eq) := rfl
      refine Eq.trans ?_ hid.symm
      rw [unitComp_eId_cast_right_l V C (u (vTensor V a b)).hom rfl]
      have hc := rightDualIso_tensor_compat V a b
      dsimp only at hc
      rw [← hc, Category.assoc, eHomCast_trans]
      change unitTensor V (u a).hom (u b).hom = unitTensor V (u a).hom (u b).hom ≫ 𝟙 _
      rw [Category.comp_id])
    (fun x ↦
      let i := leftDualIso V (instVExactPairingRightDual V x.to)
        (instVExactPairingLeftDual V (rightDual V x.to))
      { hom := i.hom ≫ eqToHom (rotHom_lr_inv V C x).symm
        inv := i.inv ≫ eqToHom (rotHom_lr_hom V C x).symm
        hom_inv_id := by
          change unitComp V (i.hom ≫ eqToHom (rotHom_lr_inv V C x).symm)
            (i.inv ≫ eqToHom (rotHom_lr_hom V C x).symm) = eId V _
          rw [unitComp_rotate_odd V odd_neg_one, Category.assoc, eqToHom_lr_hom_cancel,
            Category.assoc, eqToHom_lr_inv_cancel, unitComp_eHomCast_outer_l, unitComp_def,
            i.inv_hom_id, eId_comp_eHomCast, ← rotate_eId_odd V odd_neg_one]
        inv_hom_id := by
          change unitComp V (i.inv ≫ eqToHom (rotHom_lr_hom V C x).symm)
            (i.hom ≫ eqToHom (rotHom_lr_inv V C x).symm) = eId V x
          rw [unitComp_rotate_odd V odd_neg_one, Category.assoc, eqToHom_lr_inv_cancel,
            Category.assoc, eqToHom_lr_hom_cancel, unitComp_eHomCast_inner_l, unitComp_def,
            i.hom_inv_id, rotate_eId_odd V odd_neg_one x] })
    (fun x y ↦ by
      let F := leftDualFunctor V C; let G := leftDualInvFunctor V C
      let i (z : C) := leftDualIso V (instVExactPairingRightDual V z)
        (instVExactPairingLeftDual V (rightDual V z))
      let ca (z : Rotate V (-1) (-1) C) : 𝟙_ V ⟶ (F.obj (G.obj z) ⟶[V] z) :=
        (i z.to).hom ≫ eqToHom (rotHom_lr_inv V C z).symm
      change (β_ (𝟙_ V) (x ⟶[V] y)).hom ≫
          ((G.map x y ≫ F.map (G.obj x) (G.obj y)) ⊗ₘ ca y) ≫
            eComp V (F.obj (G.obj x)) (F.obj (G.obj y)) y =
        (ca x ⊗ₘ 𝟙 (x ⟶[V] y)) ≫ eComp V (F.obj (G.obj x)) x y
      rw [← Iso.cancel_iso_inv_left (λ_ (x ⟶[V] y)), preCompHom_eq_leftUnitor_eComp,
        Category.id_comp, eComp_braid_tensor_eq_postComp_l]
      change _ = ePreComp V (ca x) y
      rw [ePostComp_rotate_odd V odd_neg_one, ePreComp_rotate_odd V odd_neg_one]
      have hca : ∀ z : Rotate V (-1) (-1) C,
          ca z ≫ eqToHom (rotHom_odd V odd_neg_one (F.obj (G.obj z)) z) =
            (i z.to).hom ≫ eHomCast V rfl (lr_obj_to V C z).symm := fun z ↦ by
        dsimp only [ca]; rw [Category.assoc, eqToHom_lr_inv_cancel]
      rw [hca x, hca y, preCompHom_eHomCast_cod_l, postCompHom_eHomCast_cod_l]
      simp only [Category.assoc]
      slice_lhs 1 3 => rw [leftDualInvFunctor_map_comp_hom V C x y]
      simp only [Category.assoc]
      slice_lhs 4 5 => rw [eHomCast_trans]
      slice_lhs 4 5 => rw [eHomCast_cod_preCompHom_l]
      simp only [Category.assoc]
      congr 1
      simp only [← Category.assoc]
      congr 2
      simp only [Category.assoc]
      have h1 := exactLeftStarMap_comp_preComp_leftDualIso V
        (instVExactPairingLeftDual V (rightDual V x.to))
        (instVExactPairingRightDual V y.to)
        (instVExactPairingLeftDual V (rightDual V y.to))
      have h2 := exactLeftStarMap_comp_postComp_leftDualIso V
        (instVExactPairingRightDual V x.to)
        (instVExactPairingLeftDual V (rightDual V x.to))
        (instVExactPairingRightDual V y.to)
      rw [← leftDualStarMap_eq_exact] at h1
      rw [← rightDualStarInv_eq_exactLeftStarMap] at h2
      calc rightDualStarMap V y.to x.to ≫
            leftDualStarMap V (rightDual V x.to) (rightDual V y.to) ≫
              preCompHom V (leftDual V (rightDual V x.to)) (i y.to).hom
          = rightDualStarMap V y.to x.to ≫ rightDualStarInv V y.to x.to ≫
              postCompHom V y.to (i x.to).hom := by rw [h1, ← h2]
        _ = postCompHom V y.to (i x.to).hom := by
            rw [← Category.assoc, rightDualStarMap_comp_inv, Category.id_comp])
    (fun x y ↦ by
      let F := leftDualFunctor V C; let G := leftDualInvFunctor V C
      let i (z : C) := leftDualIso V (instVExactPairingRightDual V z)
        (instVExactPairingLeftDual V (rightDual V z))
      let ca (z : Rotate V (-1) (-1) C) : 𝟙_ V ⟶ (F.obj (G.obj z) ⟶[V] z) :=
        (i z.to).hom ≫ eqToHom (rotHom_lr_inv V C z).symm
      rw [strict_comp_tensorator_hom V G F (leftDualInvFunctor_isStrict V C)
        (leftDualFunctor_isStrict V C) x y]
      change unitComp V (eId V (F.obj (G.obj (vTensor V x y))) ≫
          eHomCast V rfl ((congrArg F.obj ((leftDualInvFunctor_isStrict V C).1 x y)).trans
            ((leftDualFunctor_isStrict V C).1 (G.obj x) (G.obj y))))
          (unitTensor V (ca x) (ca y)) =
        unitComp V (ca (vTensor V x y)) (eId V (vTensor V x y))
      have hcast_id : ∀ {A B C' : Rotate V (-1) (-1) C} (h : A = B) (g : 𝟙_ V ⟶ (B ⟶[V] C')),
          unitComp V (eId V A ≫ eHomCast V rfl h) g = g ≫ eHomCast V h.symm rfl := by
        intro A B C' h g; subst h; simp
      rw [hcast_id, unitComp_eId_right, unitTensor_rotate_odd V odd_neg_one]
      have hca : ∀ z : Rotate V (-1) (-1) C,
          ca z ≫ eqToHom (rotHom_odd V odd_neg_one (F.obj (G.obj z)) z) =
            (i z.to).hom ≫ eHomCast V rfl (lr_obj_to V C z).symm := fun z ↦ by
        dsimp only [ca]; rw [Category.assoc, eqToHom_lr_inv_cancel]
      rw [hca x, hca y, unitTensor_eHomCast_l]
      simp only [Category.assoc]
      rw [eqToHom_rotHom_lr_symm V C odd_neg_one _ rfl, eqToHom_lr_inv_eq V C (vTensor V x y)]
      repeat rw [← Category.assoc (eHomCast V _ _), eHomCast_trans]
      rw [← Category.assoc (unitTensor V (i y.to).hom (i x.to).hom)]
      dsimp only [ca]; congr 1
      have hcomp := leftDualIso_tensor_compat V y.to x.to
      dsimp only at hcomp
      rw [← leftDualIso_hom_congr V C (rotTensor_odd_to V odd_neg_one x y).symm, ← hcomp,
        Category.assoc, eHomCast_trans])

end LeftDualEquivalence

section SymmetricLeftDual

variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
variable (C : Type u₁) [VMonoidalCategory V C]

lemma rotateNegOneToCRot_map_comp (x y z : Rotate V (-1) (-1) C) :
    eComp V x y z ≫ eqToHom (rotHom_odd V odd_neg_one x z) ≫
        eqToHom (rotHom_odd_of V odd_one x.to z.to).symm =
      ((eqToHom (rotHom_odd V odd_neg_one x y) ≫
          eqToHom (rotHom_odd_of V odd_one x.to y.to).symm) ⊗ₘ
        (eqToHom (rotHom_odd V odd_neg_one y z) ≫
          eqToHom (rotHom_odd_of V odd_one y.to z.to).symm)) ≫
        eComp V (Rotate.of V 1 1 x.to) (Rotate.of V 1 1 y.to) (Rotate.of V 1 1 z.to) := by
  have hten : ∀ {A₁ A₂ B₁ B₂ : V} (ha : A₁ = A₂) (hb : B₁ = B₂),
      eqToHom (congrArg₂ (· ⊗ ·) ha hb) = eqToHom ha ⊗ₘ eqToHom hb := fun ha hb ↦ by
    subst ha hb; simp
  rw [eComp_rotate_odd_neg_one, eComp_rotate_odd_one_of]
  simp only [Category.assoc]
  slice_lhs 4 5 => rw [eqToHom_trans, eqToHom_refl]
  simp only [Category.id_comp]
  symm
  rw [← tensorHom_comp_tensorHom,
    ← hten (rotHom_odd_of V odd_one x.to y.to).symm (rotHom_odd_of V odd_one y.to z.to).symm,
    ← hten (rotHom_odd V odd_neg_one x y) (rotHom_odd V odd_neg_one y z),
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans_assoc]
  congr 1
  rw [SymmetricCategory.braiding_swap_eq_inv_braiding (z.to ⟶[V] y.to) (y.to ⟶[V] x.to)]

lemma rot_of_odd_tensor_eq {k₁ k₂ : ℤ} (hk₁ : Odd k₁) (hk₂ : Odd k₂)
    (x y : Rotate V k₁ k₁ C) :
    Rotate.of V k₂ k₂ (vTensor V x y).to =
      vTensor V (Rotate.of V k₂ k₂ x.to) (Rotate.of V k₂ k₂ y.to) :=
  Rotate.ext ((rotTensor_odd_to V hk₁ x y).trans (rotTensor_odd_of_to V hk₂ x.to y.to).symm)

lemma symm_rot_map_tensorRight {k₁ k₂ : ℤ} (hk₁ : Odd k₁) (hk₂ : Odd k₂)
    (a b c : Rotate V k₁ k₁ C) :
    (ρ_ (a ⟶[V] c)).inv ≫ ((a ⟶[V] c) ◁ eId V b) ≫ eTensorHom V a b c b ≫
        (eqToHom (rotHom_odd V hk₁ (vTensor V a b) (vTensor V c b)) ≫
          eqToHom (rotHom_odd_of V hk₂ (vTensor V a b).to (vTensor V c b).to).symm) ≫
        eHomCast V (rot_of_odd_tensor_eq V C hk₁ hk₂ a b)
          (rot_of_odd_tensor_eq V C hk₁ hk₂ c b) =
      (eqToHom (rotHom_odd V hk₁ a c) ≫ eqToHom (rotHom_odd_of V hk₂ a.to c.to).symm) ≫
        (ρ_ (Rotate.of V k₂ k₂ a.to ⟶[V] Rotate.of V k₂ k₂ c.to)).inv ≫
        ((Rotate.of V k₂ k₂ a.to ⟶[V] Rotate.of V k₂ k₂ c.to) ◁ eId V (Rotate.of V k₂ k₂ b.to)) ≫
        eTensorHom V (Rotate.of V k₂ k₂ a.to) (Rotate.of V k₂ k₂ b.to) (Rotate.of V k₂ k₂ c.to)
          (Rotate.of V k₂ k₂ b.to) := by
  slice_lhs 1 3 => rw [tensorRightHom_rotate_odd V hk₁ a c b]
  slice_rhs 3 5 => rw [tensorRightHom_rotate_odd_of V hk₂ a.to c.to b.to]
  simp only [Category.assoc]
  slice_lhs 4 5 => rw [eqToHom_trans, eqToHom_refl]
  simp only [Category.id_comp]
  rw [eqToHom_rotHom_odd_of_symm_eHomCast_pub V hk₂
    (rot_of_odd_tensor_eq V C hk₁ hk₂ a b) (rot_of_odd_tensor_eq V C hk₁ hk₂ c b)
    ((rotTensor_odd_to V hk₁ a b).trans (rotTensor_odd_of_to V hk₂ a.to b.to).symm)
    ((rotTensor_odd_to V hk₁ c b).trans (rotTensor_odd_of_to V hk₂ c.to b.to).symm)]
  simp only [← Category.assoc, eHomCast_trans]
  simp only [Category.assoc, eqToHom_trans_assoc]

lemma symm_rot_map_tensorLeft {k₁ k₂ : ℤ} (hk₁ : Odd k₁) (hk₂ : Odd k₂)
    (a b d : Rotate V k₁ k₁ C) :
    (λ_ (b ⟶[V] d)).inv ≫ (eId V a ▷ (b ⟶[V] d)) ≫ eTensorHom V a b a d ≫
        (eqToHom (rotHom_odd V hk₁ (vTensor V a b) (vTensor V a d)) ≫
          eqToHom (rotHom_odd_of V hk₂ (vTensor V a b).to (vTensor V a d).to).symm) ≫
        eHomCast V (rot_of_odd_tensor_eq V C hk₁ hk₂ a b)
          (rot_of_odd_tensor_eq V C hk₁ hk₂ a d) =
      (eqToHom (rotHom_odd V hk₁ b d) ≫ eqToHom (rotHom_odd_of V hk₂ b.to d.to).symm) ≫
        (λ_ (Rotate.of V k₂ k₂ b.to ⟶[V] Rotate.of V k₂ k₂ d.to)).inv ≫
        (eId V (Rotate.of V k₂ k₂ a.to) ▷ (Rotate.of V k₂ k₂ b.to ⟶[V] Rotate.of V k₂ k₂ d.to)) ≫
        eTensorHom V (Rotate.of V k₂ k₂ a.to) (Rotate.of V k₂ k₂ b.to) (Rotate.of V k₂ k₂ a.to)
          (Rotate.of V k₂ k₂ d.to) := by
  slice_lhs 1 3 => rw [tensorLeftHom_rotate_odd V hk₁ a b d]
  slice_rhs 3 5 => rw [tensorLeftHom_rotate_odd_of V hk₂ a.to b.to d.to]
  simp only [Category.assoc]
  slice_lhs 4 5 => rw [eqToHom_trans, eqToHom_refl]
  simp only [Category.id_comp]
  rw [eqToHom_rotHom_odd_of_symm_eHomCast_pub V hk₂
    (rot_of_odd_tensor_eq V C hk₁ hk₂ a b) (rot_of_odd_tensor_eq V C hk₁ hk₂ a d)
    ((rotTensor_odd_to V hk₁ a b).trans (rotTensor_odd_of_to V hk₂ a.to b.to).symm)
    ((rotTensor_odd_to V hk₁ a d).trans (rotTensor_odd_of_to V hk₂ a.to d.to).symm)]
  simp only [← Category.assoc, eHomCast_trans]
  simp only [Category.assoc, eqToHom_trans_assoc]

/-- Under `[SymmetricCategory V]`, the identity-on-underlying-objects strict
$\mathcal{V}$-monoidal functor `Rotate V (-1) (-1) C → CRot V C`. -/
@[expose] noncomputable def rotateNegOneToCRot :
    VMonoidalFunctor V (Rotate V (-1) (-1) C) (CRot V C) :=
  VMonoidalFunctor.mkStrictOfSeparate
    { obj := fun x ↦ Rotate.of V 1 1 x.to
      map := fun x y ↦
        eqToHom (rotHom_odd V odd_neg_one x y) ≫ eqToHom (rotHom_odd_of V odd_one x.to y.to).symm
      map_id := fun x ↦ by
        rw [rotate_eId_odd V odd_neg_one x, rotate_eId_odd_of_eq V odd_one x.to,
          Category.assoc, ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl,
          Category.id_comp]
      map_comp := fun x y z ↦ rotateNegOneToCRot_map_comp V C x y z }
    rfl
    (rot_of_odd_tensor_eq V C odd_neg_one odd_one)
    (symm_rot_map_tensorRight V C odd_neg_one odd_one)
    (symm_rot_map_tensorLeft V C odd_neg_one odd_one)

@[simp]
lemma rotateNegOneToCRot_obj (x : Rotate V (-1) (-1) C) :
    (rotateNegOneToCRot V C).obj x = Rotate.of V 1 1 x.to := rfl

@[simp]
lemma rotateNegOneToCRot_map (x y : Rotate V (-1) (-1) C) :
    (rotateNegOneToCRot V C).map x y =
      eqToHom (rotHom_odd V odd_neg_one x y) ≫ eqToHom (rotHom_odd_of V odd_one x.to y.to).symm :=
  rfl

lemma cRotToRotateNegOne_map_comp (x y z : CRot V C) :
    eComp V x y z ≫ eqToHom (rotHom_odd V odd_one x z) ≫
        eqToHom (rotHom_odd_of V odd_neg_one x.to z.to).symm =
      ((eqToHom (rotHom_odd V odd_one x y) ≫
          eqToHom (rotHom_odd_of V odd_neg_one x.to y.to).symm) ⊗ₘ
        (eqToHom (rotHom_odd V odd_one y z) ≫
          eqToHom (rotHom_odd_of V odd_neg_one y.to z.to).symm)) ≫
        eComp V (Rotate.of V (-1) (-1) x.to) (Rotate.of V (-1) (-1) y.to)
          (Rotate.of V (-1) (-1) z.to) := by
  have hten : ∀ {A₁ A₂ B₁ B₂ : V} (ha : A₁ = A₂) (hb : B₁ = B₂),
      eqToHom (congrArg₂ (· ⊗ ·) ha hb) = eqToHom ha ⊗ₘ eqToHom hb := fun ha hb ↦ by
    subst ha hb; simp
  rw [eComp_rotate_odd_one, eComp_rotate_odd_neg_one_of]
  simp only [Category.assoc]
  slice_lhs 4 5 => rw [eqToHom_trans, eqToHom_refl]
  simp only [Category.id_comp]
  symm
  rw [← tensorHom_comp_tensorHom,
    ← hten (rotHom_odd_of V odd_neg_one x.to y.to).symm
      (rotHom_odd_of V odd_neg_one y.to z.to).symm,
    ← hten (rotHom_odd V odd_one x y) (rotHom_odd V odd_one y z),
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans_assoc]
  congr 1
  rw [SymmetricCategory.braiding_swap_eq_inv_braiding (z.to ⟶[V] y.to) (y.to ⟶[V] x.to)]

/-- Under `[SymmetricCategory V]`, the inverse strict $\mathcal{V}$-monoidal functor
`CRot V C → Rotate V (-1) (-1) C`. -/
@[expose] noncomputable def cRotToRotateNegOne :
    VMonoidalFunctor V (CRot V C) (Rotate V (-1) (-1) C) :=
  VMonoidalFunctor.mkStrictOfSeparate
    { obj := fun x ↦ Rotate.of V (-1) (-1) x.to
      map := fun x y ↦
        eqToHom (rotHom_odd V odd_one x y) ≫ eqToHom (rotHom_odd_of V odd_neg_one x.to y.to).symm
      map_id := fun x ↦ by
        rw [rotate_eId_odd V odd_one x, rotate_eId_odd_of_eq V odd_neg_one x.to,
          Category.assoc, ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl,
          Category.id_comp]
      map_comp := fun x y z ↦ cRotToRotateNegOne_map_comp V C x y z }
    rfl
    (rot_of_odd_tensor_eq V C odd_one odd_neg_one)
    (symm_rot_map_tensorRight V C odd_one odd_neg_one)
    (symm_rot_map_tensorLeft V C odd_one odd_neg_one)

@[simp]
lemma cRotToRotateNegOne_obj (x : CRot V C) :
    (cRotToRotateNegOne V C).obj x = Rotate.of V (-1) (-1) x.to := rfl

@[simp]
lemma cRotToRotateNegOne_map (x y : CRot V C) :
    (cRotToRotateNegOne V C).map x y =
      eqToHom (rotHom_odd V odd_one x y) ≫ eqToHom (rotHom_odd_of V odd_neg_one x.to y.to).symm :=
  rfl

omit [Category.{w, v} V] [MonoidalCategory V] [SymmetricCategory V] [VMonoidalCategory V C] in
lemma rot_of_rot_eq {k₁ k₂ : ℤ} (x : Rotate V k₁ k₁ C) :
    Rotate.of V k₁ k₁ (Rotate.of V k₂ k₂ x.to).to = x :=
  Rotate.ext (by simp)

private lemma rotateNegOne_cRot_map_inv {k₁ k₂ : ℤ} (hk₁ : Odd k₁) (hk₂ : Odd k₂)
    (x y : Rotate V k₁ k₁ C)
    (h_obj : ∀ z : Rotate V k₁ k₁ C, Rotate.of V k₁ k₁ (Rotate.of V k₂ k₂ z.to).to = z) :
    (eqToHom (rotHom_odd V hk₁ x y) ≫ eqToHom (rotHom_odd_of V hk₂ x.to y.to).symm) ≫
      (eqToHom (rotHom_odd V hk₂ (Rotate.of V k₂ k₂ x.to) (Rotate.of V k₂ k₂ y.to)) ≫
        eqToHom (rotHom_odd_of V hk₁ (Rotate.of V k₂ k₂ x.to).to
          (Rotate.of V k₂ k₂ y.to).to).symm) ≫
      eHomCast V (h_obj x) (h_obj y) = 𝟙 (x ⟶[V] y) := by
  have h0 : (Rotate.of V k₂ k₂ x.to).to = x.to ∧ (Rotate.of V k₂ k₂ y.to).to = y.to :=
    ⟨rfl, rfl⟩
  have hmid : eqToHom (rotHom_odd_of V hk₂ x.to y.to).symm ≫
      eqToHom (rotHom_odd V hk₂ (Rotate.of V k₂ k₂ x.to) (Rotate.of V k₂ k₂ y.to)) =
      eqToHom (by rw [h0.1, h0.2]) := eqToHom_trans _ _
  have h3 : eqToHom (rotHom_odd_of V hk₁ (Rotate.of V k₂ k₂ x.to).to
        (Rotate.of V k₂ k₂ y.to).to).symm ≫ eHomCast V (h_obj x) (h_obj y) =
      eqToHom (by rw [h0.1, h0.2]; exact (rotHom_odd V hk₁ x y).symm) := by
    rw [eHomCast_eq_eqToHom_l, eqToHom_trans]
  rw [Category.assoc, Category.assoc, h3,
    ← Category.assoc (eqToHom (rotHom_odd_of V hk₂ x.to y.to).symm),
    hmid, eqToHom_trans, eqToHom_trans, eqToHom_refl]

/-- Equivalence `Rotate V (-1) (-1) C ≃ CRot V C` when `[SymmetricCategory V]`. -/
noncomputable def rotateNegOneEquivCRot :
    VMonoidalEquivalence V (Rotate V (-1) (-1) C) (CRot V C) :=
  VMonoidalEquivalence.ofStrictObjMapInverse
    (rotateNegOneToCRot V C) (cRotToRotateNegOne V C)
    ⟨fun x y ↦ Rotate.ext (by
      simp only [rotateNegOneToCRot_obj]
      exact (rotTensor_odd_to V odd_neg_one x y).trans
        (rotTensor_odd_of_to V odd_one x.to y.to).symm), fun _ _ ↦ rfl⟩
    ⟨fun x y ↦ Rotate.ext (by
      simp only [cRotToRotateNegOne_obj]
      exact (rotTensor_odd_to V odd_one x y).trans
        (rotTensor_odd_of_to V odd_neg_one x.to y.to).symm), fun _ _ ↦ rfl⟩
    (fun x ↦ Rotate.ext (by simp)) (fun y ↦ Rotate.ext (by simp))
    (fun x y ↦ rotateNegOne_cRot_map_inv V C odd_neg_one odd_one x y
      (fun z ↦ Rotate.ext (by simp)))
    (fun x y ↦ rotateNegOne_cRot_map_inv V C odd_one odd_neg_one x y
      (fun z ↦ Rotate.ext (by simp)))

/-- Under `[SymmetricCategory V]`, left duality induces a $\mathcal{V}$-monoidal equivalence
$*_{\mathrm{L}} : \mathcal{C} \simeq \mathcal{C}^{\mathrm{rot}}$ (`enriched.tex:1545-1565`). -/
noncomputable def leftDualCRotEquivOfSymmetric
    [RigidVMonoidal V C] [StrictVDualPairings V C] :
    VMonoidalEquivalence V C (CRot V C) :=
  (leftDualEquiv V C).trans (rotateNegOneEquivCRot V C)

end SymmetricLeftDual

end Papers.arxiv_1701_00567
