/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengwei Liu, Kim Morrison, David
   Penneys, "Lifting shadings on symmetrically self-dual subfactor planar algebras",
   arXiv:1709.05023 (v1), https://arxiv.org/abs/1709.05023. Original paper copyright (c) 2017
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
module

public import Papers.arxiv_1709_05023.Bicharacter
public import Papers.arxiv_1709_05023.TwoBox

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Theorems 3.1 and 3.2 on 2-boxes: self-dualities and bicharacters

Let `A` be a finite abelian group. Thm. 3.1 of Liu, Morrison and Penneys, *Lifting shadings on
symmetrically self-dual subfactor planar algebras* (`arXiv:1709.05023v1`), identifies the
`∗`-isomorphisms from the group subfactor planar algebra `P^A_•` to its dual with the
non-degenerate bicharacters on `A`, and Thm. 3.2 shows that such an isomorphism `Φ` satisfies
`Φ² = id` exactly when the bicharacter is symmetric.

The proofs in the paper take place in the 2-box spaces `P^A_{2,±}`, and this module formalizes
that part of the argument unconditionally, in the model of `TwoBox.lean`. The passage from 2-boxes
to the whole planar algebra, which in the paper is an application of a theorem of Liu on exchange
relation planar algebras, is in `GroupSubfactor.lean`.

## Main definitions

* `GroupSubfactorTwoBoxIso A`: a pair `Φ_± : P^A_{2,±} → P^A_{2,∓}` of linear isomorphisms
  compatible with the adjoint, the trace, the contragredient, the multiplication, the coproduct
  and the string Fourier transform. These are the five properties checked in the proof of
  Thm. 3.1.
* `twoBoxIsoOfBicharacter χ hnd`: the isomorphism `Φ_-(ℱ(P_g)) = ∑_h d⁻¹ χ(g, h) P_h` attached
  to a non-degenerate bicharacter `χ`.
* `bicharacterOfTwoBoxIso Φ`: the bicharacter `χ(g, h) = d Tr(Φ_-(ℱ(P_g)) P_h)`.

## Main results

* `twoBoxBicharacterEquiv`: **Thm. 3.1** on 2-boxes: the two constructions are mutually
  inverse bijections.
* `theorem_3_2_twoBox`: **Thm. 3.2** on 2-boxes: `χ` is symmetric if and only if
  `Φ_+ ∘ Φ_- = id` and `Φ_- ∘ Φ_+ = id`.
-/

namespace Papers.arxiv_1709_05023

public section

variable {A : Type*} [CommGroup A] [Fintype A] [DecidableEq A]

/-- A 2-box `∗`-isomorphism `(Φ_+, Φ_-) : (P_{2, +}^A, P_{2, -}^A) ≃ (P_{2, -}^A, P_{2, +}^A)`
of the group subfactor planar algebra, preserving the 2-box structure of [Liu16, Thm. 2.26]:
adjoint, trace, contragredient, multiplication, coproduct, and intertwining the string Fourier
transform `Φ_+ = ℱ_-⁻¹ ∘ Φ_- ∘ ℱ_+`. -/
@[ext]
structure GroupSubfactorTwoBoxIso (A : Type*) [CommGroup A] [Fintype A] [DecidableEq A] :
    Type _ where
  /-- The `-`-to-`+` linear equivalence `Φ_- : P_{2, -}^A ≃ₗ[ℂ] P_{2, +}^A`. -/
  phiMinus : TwoBoxMinus A ≃ₗ[ℂ] TwoBoxPlus A
  /-- The `+`-to-`-` linear equivalence `Φ_+ : P_{2, +}^A ≃ₗ[ℂ] P_{2, -}^A`. -/
  phiPlus : TwoBoxPlus A ≃ₗ[ℂ] TwoBoxMinus A
  /-- Intertwining with the 1-click rotation: `Φ_+ = ℱ_-⁻¹ ∘ Φ_- ∘ ℱ_+`. -/
  phiPlus_eq : ∀ x : TwoBoxPlus A,
    phiPlus x = stringFourierMinus.symm (phiMinus (stringFourierPlus x))
  /-- Step 1: `Φ_-` preserves the adjoint operator. -/
  map_star_minus : ∀ u : TwoBoxMinus A, phiMinus (star u) = star (phiMinus u)
  /-- Step 2: `Φ_-` preserves the trace. -/
  map_trace_minus : ∀ u : TwoBoxMinus A, TwoBoxPlus.trace (phiMinus u) = TwoBoxMinus.trace u
  /-- Step 3: `Φ_-` preserves the contragredient (rotation by `π`). -/
  map_contragredient_minus : ∀ u : TwoBoxMinus A,
    phiMinus (TwoBoxMinus.contragredient u) = TwoBoxPlus.contragredient (phiMinus u)
  /-- Step 4: `Φ_-` preserves multiplication (stacking). -/
  map_mul_minus : ∀ u v : TwoBoxMinus A, phiMinus (u * v) = phiMinus u * phiMinus v
  /-- Step 5: `Φ_-` preserves the coproduct `*`. -/
  map_coprod_minus : ∀ u v : TwoBoxMinus A,
    phiMinus (TwoBoxMinus.coprod u v) = TwoBoxPlus.coprod (phiMinus u) (phiMinus v)

namespace GroupSubfactorTwoBoxIso

/-- A 2-box `∗`-isomorphism is determined by `Φ_-`. -/
lemma ext_phiMinus {Φ₁ Φ₂ : GroupSubfactorTwoBoxIso A}
    (h : ∀ u, Φ₁.phiMinus u = Φ₂.phiMinus u) : Φ₁ = Φ₂ :=
  GroupSubfactorTwoBoxIso.ext (LinearEquiv.ext h)
    (LinearEquiv.ext fun x => by rw [Φ₁.phiPlus_eq, Φ₂.phiPlus_eq, h])

/-- `Φ_-⁻¹` preserves multiplication. -/
lemma map_mul_symm (Φ : GroupSubfactorTwoBoxIso A) (x y : TwoBoxPlus A) :
    Φ.phiMinus.symm (x * y) = Φ.phiMinus.symm x * Φ.phiMinus.symm y := by
  apply Φ.phiMinus.injective
  rw [LinearEquiv.apply_symm_apply, Φ.map_mul_minus, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- `Φ_-⁻¹` preserves the coproduct. -/
lemma map_coprod_symm (Φ : GroupSubfactorTwoBoxIso A) (x y : TwoBoxPlus A) :
    Φ.phiMinus.symm (TwoBoxPlus.coprod x y) =
      TwoBoxMinus.coprod (Φ.phiMinus.symm x) (Φ.phiMinus.symm y) := by
  apply Φ.phiMinus.injective
  rw [LinearEquiv.apply_symm_apply, Φ.map_coprod_minus, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- `Φ_-⁻¹` preserves the trace. -/
lemma map_trace_symm (Φ : GroupSubfactorTwoBoxIso A) (x : TwoBoxPlus A) :
    TwoBoxMinus.trace (Φ.phiMinus.symm x) = TwoBoxPlus.trace x := by
  rw [← Φ.map_trace_minus, LinearEquiv.apply_symm_apply]

/-- Trace pairing identity `Tr_+(Φ_-(u) x) = Tr_-(u Φ_-⁻¹(x))`. -/
lemma tracePlus_phiMinus_mul (Φ : GroupSubfactorTwoBoxIso A) (u : TwoBoxMinus A)
    (x : TwoBoxPlus A) :
    TwoBoxPlus.trace (Φ.phiMinus u * x) = TwoBoxMinus.trace (u * Φ.phiMinus.symm x) := by
  rw [← Φ.map_trace_minus, Φ.map_mul_minus, LinearEquiv.apply_symm_apply]

/-- `Φ_+` automatically intertwines `ℱ_-` with `ℱ_+`: `Φ_+(ℱ_-(u)) = ℱ_+(Φ_-(u))`. -/
lemma phiPlus_stringFourierMinus (Φ : GroupSubfactorTwoBoxIso A) (u : TwoBoxMinus A) :
    Φ.phiPlus (stringFourierMinus u) = stringFourierPlus (Φ.phiMinus u) := by
  rw [Φ.phiPlus_eq, stringFourierPlus_stringFourierMinus, Φ.map_contragredient_minus]
  apply stringFourierMinus.injective
  rw [LinearEquiv.apply_symm_apply, stringFourierMinus_stringFourierPlus]

/-- `Φ_+` automatically preserves the adjoint operator. -/
lemma map_star_plus (Φ : GroupSubfactorTwoBoxIso A) (x : TwoBoxPlus A) :
    Φ.phiPlus (star x) = star (Φ.phiPlus x) := by
  rw [Φ.phiPlus_eq, Φ.phiPlus_eq]
  have h1 : stringFourierPlus (star x) =
      star (TwoBoxMinus.contragredient (stringFourierPlus x)) := by
    ext g; simp
  rw [h1, Φ.map_star_minus, Φ.map_contragredient_minus]
  ext g
  simp

/-- `Φ_+` automatically preserves the contragredient. -/
lemma map_contragredient_plus (Φ : GroupSubfactorTwoBoxIso A) (x : TwoBoxPlus A) :
    Φ.phiPlus (TwoBoxPlus.contragredient x) = TwoBoxMinus.contragredient (Φ.phiPlus x) := by
  rw [Φ.phiPlus_eq, Φ.phiPlus_eq]
  have h1 : stringFourierPlus (TwoBoxPlus.contragredient x) =
      TwoBoxMinus.contragredient (stringFourierPlus x) := by
    ext g; simp
  rw [h1, Φ.map_contragredient_minus]
  ext g
  simp

/-- `Φ_+` automatically preserves multiplication. -/
lemma map_mul_plus (Φ : GroupSubfactorTwoBoxIso A) (x y : TwoBoxPlus A) :
    Φ.phiPlus (x * y) = Φ.phiPlus x * Φ.phiPlus y := by
  rw [Φ.phiPlus_eq, Φ.phiPlus_eq, Φ.phiPlus_eq, stringFourierPlus_mul, Φ.map_coprod_minus,
    stringFourierMinus_symm_coprod]

/-- `Φ_+` automatically preserves the coproduct. -/
lemma map_coprod_plus (Φ : GroupSubfactorTwoBoxIso A) (x y : TwoBoxPlus A) :
    Φ.phiPlus (TwoBoxPlus.coprod x y) = TwoBoxMinus.coprod (Φ.phiPlus x) (Φ.phiPlus y) := by
  rw [Φ.phiPlus_eq, Φ.phiPlus_eq, Φ.phiPlus_eq, stringFourierPlus_coprod, Φ.map_mul_minus,
    stringFourierMinus_symm_mul]

/-- `Φ_+ ∘ Φ_- = id` if and only if `(Φ_- ∘ ℱ_+)^2 = ℱ_- ∘ ℱ_+` (as in Thm. 3.2's proof). -/
lemma phiPlus_phiMinus_eq_id_iff (Φ : GroupSubfactorTwoBoxIso A) :
    (∀ u : TwoBoxMinus A, Φ.phiPlus (Φ.phiMinus u) = u) ↔
    (∀ x : TwoBoxPlus A,
      Φ.phiMinus (stringFourierPlus (Φ.phiMinus (stringFourierPlus x))) =
        stringFourierMinus (stringFourierPlus x)) := by
  constructor
  · intro h x
    have h1 := h (stringFourierPlus x)
    rw [Φ.phiPlus_eq] at h1
    exact congrArg stringFourierMinus h1 |>.symm.trans (by simp) |>.symm
  · intro h u
    obtain ⟨x, rfl⟩ := stringFourierPlus.surjective u
    rw [Φ.phiPlus_eq]
    apply stringFourierMinus.injective
    rw [LinearEquiv.apply_symm_apply]
    exact h x

/-- `Φ_+ ∘ Φ_- = id` if and only if `Φ_- ∘ Φ_+ = id`. -/
lemma phiPlus_phiMinus_iff_phiMinus_phiPlus (Φ : GroupSubfactorTwoBoxIso A) :
    (∀ u : TwoBoxMinus A, Φ.phiPlus (Φ.phiMinus u) = u) ↔
    (∀ x : TwoBoxPlus A, Φ.phiMinus (Φ.phiPlus x) = x) := by
  constructor
  · intro h x
    obtain ⟨u, rfl⟩ := Φ.phiMinus.surjective x
    rw [h u]
  · intro h u
    obtain ⟨x, rfl⟩ := Φ.phiPlus.surjective u
    rw [h x]

/-- The matrix coefficients of `Φ_-` and of `Φ_-⁻¹` are transposes of one another:
`Tr(Φ_-(ℱ(P_g)) P_h)` is the coefficient of `ℱ(P_{g⁻¹})` in `Φ_-⁻¹(P_h)`. -/
lemma trace_phiMinus_dualProj_mul_proj (Φ : GroupSubfactorTwoBoxIso A) (g h : A) :
    TwoBoxPlus.trace (Φ.phiMinus (TwoBoxMinus.dualProj g) * TwoBoxPlus.proj h) =
      (Φ.phiMinus.symm (TwoBoxPlus.proj h)).val g⁻¹ := by
  rw [← stringFourierPlus_proj, Φ.tracePlus_phiMinus_mul, traceMinus_stringFourierPlus_mul,
    TwoBoxPlus.trace_proj_mul, stringFourierMinus_val]

end GroupSubfactorTwoBoxIso

section BicharacterForward

variable {B : Type*} [CommGroup B] [Fintype B]

/-- The map `Φ_- : ℱ(P_g) ↦ ∑_h d⁻¹ χ(g, h) P_h` attached to a bicharacter `χ`. -/
private noncomputable def bicharacterPhiMinusMap (χ : Bicharacter B) :
    TwoBoxMinus B →ₗ[ℂ] TwoBoxPlus B where
  toFun u := ⟨fun h => (groupLoopParam B)⁻¹ * ∑ g : B, u.val g * χ g h⟩
  map_add' u v := by
    ext h
    simp only [TwoBoxMinus.add_val, TwoBoxPlus.add_val, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c u := by
    ext h
    simp only [TwoBoxMinus.smul_val, TwoBoxPlus.smul_val, RingHom.id_apply, mul_assoc,
      ← Finset.mul_sum]
    ring

/-- The inverse `P_h ↦ ∑_g d⁻¹ conj(χ(g, h)) ℱ(P_g)` of `bicharacterPhiMinusMap χ`. -/
private noncomputable def bicharacterPhiMinusInvMap (χ : Bicharacter B) :
    TwoBoxPlus B →ₗ[ℂ] TwoBoxMinus B where
  toFun x := ⟨fun g => (groupLoopParam B)⁻¹ * ∑ h : B, x.val h * star (χ g h)⟩
  map_add' x y := by
    ext g
    simp only [TwoBoxPlus.add_val, TwoBoxMinus.add_val, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c x := by
    ext g
    simp only [TwoBoxPlus.smul_val, TwoBoxMinus.smul_val, RingHom.id_apply, mul_assoc,
      ← Finset.mul_sum]
    ring

private lemma bicharacterPhiMinusMap_val (χ : Bicharacter B) (u : TwoBoxMinus B) (h : B) :
    (bicharacterPhiMinusMap χ u).val h = (groupLoopParam B)⁻¹ * ∑ g : B, u.val g * χ g h := rfl

private lemma bicharacterPhiMinusInvMap_val (χ : Bicharacter B) (x : TwoBoxPlus B) (g : B) :
    (bicharacterPhiMinusInvMap χ x).val g =
      (groupLoopParam B)⁻¹ * ∑ h : B, x.val h * star (χ g h) := rfl

/-- Fourier inversion: `Φ_-⁻¹ ∘ Φ_- = id`, by unitarity of `χ` in the second argument. -/
private lemma bicharacterPhiMinus_left_inv (χ : Bicharacter B) (hnd : χ.IsNonDegenerate) :
    Function.LeftInverse (bicharacterPhiMinusInvMap χ) (bicharacterPhiMinusMap χ) := by
  classical
  intro u
  ext g
  calc (bicharacterPhiMinusInvMap χ (bicharacterPhiMinusMap χ u)).val g
      = (groupLoopParam B)⁻¹ * (groupLoopParam B)⁻¹ *
          ∑ g' : B, u.val g' * ∑ h : B, χ g' h * star (χ g h) := by
        simp only [bicharacterPhiMinusInvMap_val, bicharacterPhiMinusMap_val, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = (groupLoopParam B)⁻¹ * (groupLoopParam B)⁻¹ * (u.val g * Fintype.card B) := by
        simp only [χ.unitarity_right hnd, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
    _ = u.val g := by
        rw [mul_comm (u.val g), ← mul_assoc, groupLoopParam_inv_mul_inv_mul_card, one_mul]

/-- Fourier inversion: `Φ_- ∘ Φ_-⁻¹ = id`, by unitarity of `χ` in the first argument. -/
private lemma bicharacterPhiMinus_right_inv (χ : Bicharacter B) (hnd : χ.IsNonDegenerate) :
    Function.RightInverse (bicharacterPhiMinusInvMap χ) (bicharacterPhiMinusMap χ) := by
  classical
  intro x
  ext h
  calc (bicharacterPhiMinusMap χ (bicharacterPhiMinusInvMap χ x)).val h
      = (groupLoopParam B)⁻¹ * (groupLoopParam B)⁻¹ *
          ∑ h' : B, x.val h' * ∑ g : B, χ g h * star (χ g h') := by
        simp only [bicharacterPhiMinusInvMap_val, bicharacterPhiMinusMap_val, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = (groupLoopParam B)⁻¹ * (groupLoopParam B)⁻¹ * (x.val h * Fintype.card B) := by
        simp only [χ.unitarity_left hnd, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
    _ = x.val h := by
        rw [mul_comm (x.val h), ← mul_assoc, groupLoopParam_inv_mul_inv_mul_card, one_mul]

/-- Step 1 of Thm. 3.1: `bicharacterPhiMinusMap χ` preserves the adjoint operator. -/
private lemma bicharacterPhiMinus_map_star (χ : Bicharacter B) (u : TwoBoxMinus B) :
    bicharacterPhiMinusMap χ (star u) = star (bicharacterPhiMinusMap χ u) := by
  ext h
  simp only [bicharacterPhiMinusMap_val, TwoBoxMinus.star_val, TwoBoxPlus.star_val]
  rw [star_mul', star_inv₀, star_groupLoopParam, star_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv B) _ _ fun g => ?_
  simp only [Equiv.inv_apply, inv_inv, star_mul', χ.star_eq_inv_left]

/-- Step 2 of Thm. 3.1: `bicharacterPhiMinusMap χ` preserves the trace, by orthogonality of
`χ`. -/
private lemma bicharacterPhiMinus_map_trace (χ : Bicharacter B) (hnd : χ.IsNonDegenerate)
    (u : TwoBoxMinus B) :
    TwoBoxPlus.trace (bicharacterPhiMinusMap χ u) = TwoBoxMinus.trace u := by
  classical
  calc TwoBoxPlus.trace (bicharacterPhiMinusMap χ u)
      = (groupLoopParam B)⁻¹ * ∑ g : B, u.val g * ∑ h : B, χ g h := by
        simp only [TwoBoxPlus.trace_apply, bicharacterPhiMinusMap_val, Finset.mul_sum]
        rw [Finset.sum_comm]
    _ = (groupLoopParam B)⁻¹ * (u.val 1 * Fintype.card B) := by
        simp only [χ.sum_right_eq hnd, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
    _ = TwoBoxMinus.trace u := by
        rw [TwoBoxMinus.trace_apply, ← groupLoopParam_sq B]
        field_simp [groupLoopParam_ne_zero B]

/-- Step 3 of Thm. 3.1: `bicharacterPhiMinusMap χ` preserves the contragredient. -/
private lemma bicharacterPhiMinus_map_contragredient (χ : Bicharacter B) (u : TwoBoxMinus B) :
    bicharacterPhiMinusMap χ (TwoBoxMinus.contragredient u) =
      TwoBoxPlus.contragredient (bicharacterPhiMinusMap χ u) := by
  ext h
  simp only [bicharacterPhiMinusMap_val, TwoBoxMinus.contragredient_val,
    TwoBoxPlus.contragredient_val]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv B) _ _ fun g => ?_
  simp only [Equiv.inv_apply, inv_inv, χ.map_inv_left_eq_right]

/-- Step 4 of Thm. 3.1: `bicharacterPhiMinusMap χ` preserves multiplication. -/
private lemma bicharacterPhiMinus_map_mul (χ : Bicharacter B) (u v : TwoBoxMinus B) :
    bicharacterPhiMinusMap χ (u * v) =
      bicharacterPhiMinusMap χ u * bicharacterPhiMinusMap χ v := by
  ext h
  simp only [bicharacterPhiMinusMap, LinearMap.coe_mk, AddHom.coe_mk, TwoBoxMinus.mul_val,
    TwoBoxPlus.mul_val]
  have hL : (∑ g : B, ((groupLoopParam B)⁻¹ * ∑ g₁ : B, u.val g₁ * v.val (g₁⁻¹ * g)) * χ g h) =
      (groupLoopParam B)⁻¹ *
        ∑ g₁ : B, ∑ g : B, u.val g₁ * v.val (g₁⁻¹ * g) * χ g h := by
    calc ∑ g : B, ((groupLoopParam B)⁻¹ * ∑ g₁ : B, u.val g₁ * v.val (g₁⁻¹ * g)) * χ g h
        = ∑ g : B, (groupLoopParam B)⁻¹ *
            ∑ g₁ : B, u.val g₁ * v.val (g₁⁻¹ * g) * χ g h := by
          refine Finset.sum_congr rfl fun g _ => by rw [mul_assoc, Finset.sum_mul]
      _ = (groupLoopParam B)⁻¹ *
            ∑ g : B, ∑ g₁ : B, u.val g₁ * v.val (g₁⁻¹ * g) * χ g h := by
          rw [← Finset.mul_sum]
      _ = (groupLoopParam B)⁻¹ *
            ∑ g₁ : B, ∑ g : B, u.val g₁ * v.val (g₁⁻¹ * g) * χ g h := by
          rw [Finset.sum_comm]
  rw [hL]
  have hinner : ∀ g₁ : B,
      (∑ g : B, u.val g₁ * v.val (g₁⁻¹ * g) * χ g h) =
        (u.val g₁ * χ g₁ h) * ∑ g₂ : B, v.val g₂ * χ g₂ h := fun g₁ => by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g₁⁻¹) _ _ fun g => ?_
    -- Rewrite the summand after shifting `g ↦ g₁⁻¹ * g`.
    change u.val g₁ * v.val (g₁⁻¹ * g) * χ g h =
      u.val g₁ * χ g₁ h * (v.val (g₁⁻¹ * g) * χ (g₁⁻¹ * g) h)
    have hχ : χ g h = χ g₁ h * χ (g₁⁻¹ * g) h := by
      rw [← χ.map_mul_left, mul_inv_cancel_left]
    rw [hχ]
    ring
  simp_rw [hinner, ← Finset.sum_mul]
  ring

/-- Step 5 of Thm. 3.1: `bicharacterPhiMinusMap χ` preserves the coproduct. -/
private lemma bicharacterPhiMinus_map_coprod (χ : Bicharacter B) (hnd : χ.IsNonDegenerate)
    (u v : TwoBoxMinus B) :
    bicharacterPhiMinusMap χ (TwoBoxMinus.coprod u v) =
      TwoBoxPlus.coprod (bicharacterPhiMinusMap χ u) (bicharacterPhiMinusMap χ v) := by
  classical
  ext h
  simp only [bicharacterPhiMinusMap, LinearMap.coe_mk, AddHom.coe_mk, TwoBoxMinus.coprod_val,
    TwoBoxPlus.coprod_val]
  congr 1
  have hR : (∑ h₁ : B, ((groupLoopParam B)⁻¹ * ∑ g₁ : B, u.val g₁ * χ g₁ h₁) *
        ((groupLoopParam B)⁻¹ * ∑ g₂ : B, v.val g₂ * χ g₂ (h₁⁻¹ * h))) =
      (groupLoopParam B)⁻¹ * (groupLoopParam B)⁻¹ *
        ∑ g₁ : B, ∑ g₂ : B, (u.val g₁ * v.val g₂ * χ g₂ h) *
          ∑ h₁ : B, χ (g₁ * g₂⁻¹) h₁ := by
    have hterm : ∀ h₁ : B,
        ((groupLoopParam B)⁻¹ * ∑ g₁ : B, u.val g₁ * χ g₁ h₁) *
          ((groupLoopParam B)⁻¹ * ∑ g₂ : B, v.val g₂ * χ g₂ (h₁⁻¹ * h)) =
        (groupLoopParam B)⁻¹ * (groupLoopParam B)⁻¹ *
          ∑ g₁ : B, ∑ g₂ : B, (u.val g₁ * v.val g₂ * χ g₂ h) * χ (g₁ * g₂⁻¹) h₁ := fun h₁ => by
      have hprod : (∑ g₁ : B, u.val g₁ * χ g₁ h₁) * (∑ g₂ : B, v.val g₂ * χ g₂ (h₁⁻¹ * h)) =
          ∑ g₁ : B, ∑ g₂ : B, (u.val g₁ * v.val g₂ * χ g₂ h) * χ (g₁ * g₂⁻¹) h₁ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun g₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g₂ _ => ?_
        rw [χ.map_mul_right g₂ h₁⁻¹ h, χ.map_mul_left g₁ g₂⁻¹ h₁, χ.map_inv_left_eq_right]
        ring
      rw [← hprod]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    congr 1
    calc ∑ h₁ : B, ∑ g₁ : B, ∑ g₂ : B, (u.val g₁ * v.val g₂ * χ g₂ h) * χ (g₁ * g₂⁻¹) h₁
        = ∑ g₁ : B, ∑ h₁ : B, ∑ g₂ : B, (u.val g₁ * v.val g₂ * χ g₂ h) * χ (g₁ * g₂⁻¹) h₁ :=
          Finset.sum_comm
      _ = ∑ g₁ : B, ∑ g₂ : B, ∑ h₁ : B, (u.val g₁ * v.val g₂ * χ g₂ h) * χ (g₁ * g₂⁻¹) h₁ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ g₁ : B, ∑ g₂ : B, (u.val g₁ * v.val g₂ * χ g₂ h) *
            ∑ h₁ : B, χ (g₁ * g₂⁻¹) h₁ :=
          Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  rw [hR]
  have hdiag : (∑ g₁ : B, ∑ g₂ : B, (u.val g₁ * v.val g₂ * χ g₂ h) *
        ∑ h₁ : B, χ (g₁ * g₂⁻¹) h₁) =
      (Fintype.card B : ℂ) * ∑ g : B, u.val g * v.val g * χ g h := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g₁ _ => ?_
    rw [Finset.sum_eq_single g₁]
    · rw [mul_inv_cancel, χ.sum_right_eq hnd 1]
      simp [mul_comm]
    · intro g₂ _ hne
      have hne' : g₁ * g₂⁻¹ ≠ 1 := fun h1 => hne (mul_inv_eq_one.mp h1).symm
      simp only [χ.sum_right_eq hnd (g₁ * g₂⁻¹), hne', ↓reduceIte, mul_zero]
    · intro h'; exact absurd (Finset.mem_univ g₁) h'
  rw [hdiag, ← mul_assoc, groupLoopParam_inv_mul_inv_mul_card, one_mul]

end BicharacterForward

/-- **Thm. 3.1, from bicharacters to isomorphisms.** For a non-degenerate bicharacter `χ` on
`A`, the maps `Φ_-(ℱ(P_g)) = ∑_h d⁻¹ χ(g, h) P_h` and `Φ_+ = ℱ_-⁻¹ ∘ Φ_- ∘ ℱ_+` form a 2-box
`∗`-isomorphism: `Φ_-` preserves the adjoint (Step 1), the trace (Step 2), the contragredient
(Step 3), the multiplication (Step 4) and the coproduct (Step 5). -/
noncomputable def twoBoxIsoOfBicharacter (χ : Bicharacter A) (hnd : χ.IsNonDegenerate) :
    GroupSubfactorTwoBoxIso A :=
  let phiM : TwoBoxMinus A ≃ₗ[ℂ] TwoBoxPlus A :=
    LinearEquiv.ofLinearMap (bicharacterPhiMinusMap χ) (bicharacterPhiMinusInvMap χ)
      (LinearMap.ext (bicharacterPhiMinus_right_inv χ hnd))
      (LinearMap.ext (bicharacterPhiMinus_left_inv χ hnd))
  { phiMinus := phiM
    phiPlus := (stringFourierPlus.trans phiM).trans stringFourierMinus.symm
    phiPlus_eq := fun _ => rfl
    map_star_minus := bicharacterPhiMinus_map_star χ
    map_trace_minus := bicharacterPhiMinus_map_trace χ hnd
    map_contragredient_minus := bicharacterPhiMinus_map_contragredient χ
    map_mul_minus := bicharacterPhiMinus_map_mul χ
    map_coprod_minus := bicharacterPhiMinus_map_coprod χ hnd }

/-- The coordinates of `Φ_-(u)`: the coefficient of `P_h` is `d⁻¹ ∑_g u_g χ(g, h)`. -/
lemma twoBoxIsoOfBicharacter_phiMinus_val (χ : Bicharacter A) (hnd : χ.IsNonDegenerate)
    (u : TwoBoxMinus A) (h : A) :
    ((twoBoxIsoOfBicharacter χ hnd).phiMinus u).val h =
      (groupLoopParam A)⁻¹ * ∑ g : A, u.val g * χ g h := by
  rfl

/-- The coefficient of `P_h` in `Φ_-(ℱ(P_g))` is `d⁻¹ χ(g, h)`. -/
lemma twoBoxIsoOfBicharacter_phiMinus_dualProj_val (χ : Bicharacter A) (hnd : χ.IsNonDegenerate)
    (g h : A) :
    ((twoBoxIsoOfBicharacter χ hnd).phiMinus (TwoBoxMinus.dualProj g)).val h =
      (groupLoopParam A)⁻¹ * χ g h := by
  simp [twoBoxIsoOfBicharacter_phiMinus_val]

/-- **Thm. 3.1**, the defining formula: `Φ_-(ℱ(P_g)) = ∑_{h ∈ A} d⁻¹ χ(g, h) P_h`. -/
theorem twoBoxIsoOfBicharacter_phiMinus_apply (χ : Bicharacter A) (hnd : χ.IsNonDegenerate)
    (g : A) :
    (twoBoxIsoOfBicharacter χ hnd).phiMinus (stringFourierPlus (TwoBoxPlus.proj g)) =
      ∑ h : A, ((groupLoopParam A)⁻¹ * χ g h) • TwoBoxPlus.proj h := by
  ext h
  rw [TwoBoxPlus.sum_val]
  simp [twoBoxIsoOfBicharacter_phiMinus_dualProj_val]

/-- **Thm. 3.1, from isomorphisms to bicharacters.** For a 2-box `∗`-isomorphism `Φ`, the
coefficients `χ(g, h) = d Tr(Φ_-(ℱ(P_g)) P_h)` form a bicharacter on `A`. -/
noncomputable def bicharacterOfTwoBoxIso (Φ : GroupSubfactorTwoBoxIso A) : Bicharacter A where
  toFun g h := groupLoopParam A *
    TwoBoxPlus.trace (Φ.phiMinus (stringFourierPlus (TwoBoxPlus.proj g)) * TwoBoxPlus.proj h)
  map_mul_left' g₁ g₂ h := by
    -- `Φ_-` is multiplicative, and `ℱ(P_{g₁}) ℱ(P_{g₂}) = d⁻¹ ℱ(P_{g₁ g₂})`
    have hmul := congrArg (fun x : TwoBoxPlus A => x.val h)
      (Φ.map_mul_minus (TwoBoxMinus.dualProj g₁) (TwoBoxMinus.dualProj g₂))
    rw [TwoBoxMinus.dualProj_mul_dualProj, map_smul] at hmul
    simp only [TwoBoxPlus.smul_val, TwoBoxPlus.mul_val] at hmul
    simp only [stringFourierPlus_proj, TwoBoxPlus.trace_mul_proj]
    rw [(inv_mul_eq_iff_eq_mul₀ (groupLoopParam_ne_zero A)).mp hmul]
    ring
  map_mul_right' g h₁ h₂ := by
    -- `Φ_-⁻¹` preserves the coproduct, and `P_{h₁ h₂} = d (P_{h₁} * P_{h₂})`
    simp only [stringFourierPlus_proj, Φ.trace_phiMinus_dualProj_mul_proj]
    rw [← TwoBoxPlus.d_smul_coprod_proj h₁ h₂, map_smul, Φ.map_coprod_symm]
    simp only [TwoBoxMinus.smul_val, TwoBoxMinus.coprod_val]
    ring
  map_one_left' h := by
    -- `d ℱ(P_1)` is the unit of `P_{2,-}`, so `Φ_-(d ℱ(P_1))` is the unit `∑_h P_h` of `P_{2,+}`
    have hid := congrArg (fun x : TwoBoxPlus A => x.val h)
      ((Φ.map_mul_minus _ _).symm.trans (congrArg Φ.phiMinus
        (TwoBoxMinus.d_smul_dualProj_one_mul (Φ.phiMinus.symm (TwoBoxPlus.proj h)))))
    simpa [TwoBoxPlus.trace_mul_proj] using hid
  map_one_right' g := by
    -- `d P_1` is the unit for the coproduct of `P_{2,+}`, so `Φ_-⁻¹(d P_1) = ∑_g ℱ(P_g)`
    have hid := congrArg (fun u : TwoBoxMinus A => u.val g⁻¹)
      ((Φ.map_coprod_symm _ _).symm.trans (congrArg Φ.phiMinus.symm
        (TwoBoxPlus.coprod_d_smul_proj_one (Φ.phiMinus (TwoBoxMinus.dualProj g⁻¹)))))
    simp only [stringFourierPlus_proj, Φ.trace_phiMinus_dualProj_mul_proj]
    simpa using hid

/-- The defining formula `χ(g, h) = d Tr(Φ_-(ℱ(P_g)) P_h)`. -/
lemma bicharacterOfTwoBoxIso_apply_eq_trace (Φ : GroupSubfactorTwoBoxIso A) (g h : A) :
    bicharacterOfTwoBoxIso Φ g h = groupLoopParam A * TwoBoxPlus.trace
      (Φ.phiMinus (stringFourierPlus (TwoBoxPlus.proj g)) * TwoBoxPlus.proj h) := by
  rfl

/-- `χ(g, h)` is `d` times the coefficient of `P_h` in `Φ_-(ℱ(P_g))`. -/
lemma bicharacterOfTwoBoxIso_apply (Φ : GroupSubfactorTwoBoxIso A) (g h : A) :
    bicharacterOfTwoBoxIso Φ g h =
      groupLoopParam A * (Φ.phiMinus (TwoBoxMinus.dualProj g)).val h := by
  rw [bicharacterOfTwoBoxIso_apply_eq_trace, TwoBoxPlus.trace_mul_proj, stringFourierPlus_proj]

/-- `χ(g, h)` is `d` times the coefficient of `ℱ(P_{g⁻¹})` in `Φ_-⁻¹(P_h)`. -/
lemma bicharacterOfTwoBoxIso_apply' (Φ : GroupSubfactorTwoBoxIso A) (g h : A) :
    bicharacterOfTwoBoxIso Φ g h =
      groupLoopParam A * (Φ.phiMinus.symm (TwoBoxPlus.proj h)).val g⁻¹ := by
  rw [bicharacterOfTwoBoxIso_apply, ← TwoBoxPlus.trace_mul_proj,
    Φ.trace_phiMinus_dualProj_mul_proj]

/-- `Φ_+` preserves the trace: `Tr_-(Φ_+(x)) = Tr_+(x)`. -/
lemma GroupSubfactorTwoBoxIso.map_trace_plus (Φ : GroupSubfactorTwoBoxIso A) (x : TwoBoxPlus A) :
    TwoBoxMinus.trace (Φ.phiPlus x) = TwoBoxPlus.trace x := by
  conv_lhs => rw [x.eq_sum_proj]
  conv_rhs => rw [x.eq_sum_proj]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smul, map_smul, map_smul, TwoBoxPlus.trace_proj]
  congr 1
  rw [Φ.phiPlus_eq, TwoBoxMinus.trace_apply, stringFourierMinus_symm_val, inv_one,
    stringFourierPlus_proj, ← bicharacterOfTwoBoxIso_apply]
  exact (bicharacterOfTwoBoxIso Φ).map_one_right g

/-- The bicharacter of a 2-box `∗`-isomorphism is non-degenerate, since `Φ_-` and `Φ_-⁻¹` are
injective. -/
theorem bicharacterOfTwoBoxIso_isNonDegenerate (Φ : GroupSubfactorTwoBoxIso A) :
    (bicharacterOfTwoBoxIso Φ).IsNonDegenerate := by
  have hd := groupLoopParam_ne_zero A
  have hproj : ∀ {g : A}, TwoBoxPlus.proj g = TwoBoxPlus.proj 1 → g = 1 := fun {g} h => by
    have hg := congrArg (fun x : TwoBoxPlus A => x.val g) h
    by_contra hne
    simp [hne] at hg
  constructor
  · -- if `χ(g, h) = 1 = χ(1, h)` for all `h`, then `Φ_-(ℱ(P_g)) = Φ_-(ℱ(P_1))`
    intro g hg
    refine hproj (stringFourierPlus.injective (Φ.phiMinus.injective (TwoBoxPlus.ext ?_)))
    funext h
    rw [stringFourierPlus_proj, stringFourierPlus_proj]
    have h1 := (bicharacterOfTwoBoxIso_apply Φ g h).symm.trans (hg h)
    have h2 := (bicharacterOfTwoBoxIso_apply Φ 1 h).symm.trans
      ((bicharacterOfTwoBoxIso Φ).map_one_left h)
    exact mul_left_cancel₀ hd (h1.trans h2.symm)
  · -- if `χ(g, h) = 1 = χ(g, 1)` for all `g`, then `Φ_-⁻¹(P_h) = Φ_-⁻¹(P_1)`
    intro h hh
    refine hproj (Φ.phiMinus.symm.injective (TwoBoxMinus.ext ?_))
    funext g
    have h1 := (bicharacterOfTwoBoxIso_apply' Φ g⁻¹ h).symm.trans (hh g⁻¹)
    have h2 := (bicharacterOfTwoBoxIso_apply' Φ g⁻¹ 1).symm.trans
      ((bicharacterOfTwoBoxIso Φ).map_one_right g⁻¹)
    rw [inv_inv] at h1 h2
    exact mul_left_cancel₀ hd (h1.trans h2.symm)

/-- **Thm. 3.1 on 2-boxes.** For a finite abelian group `A`, the non-degenerate bicharacters
on `A` are in bijection with the 2-box `∗`-isomorphisms of the group subfactor planar algebra:
`χ` corresponds to `Φ_-(ℱ(P_g)) = ∑_h d⁻¹ χ(g, h) P_h`, and `Φ` to
`χ(g, h) = d Tr(Φ_-(ℱ(P_g)) P_h)`. -/
noncomputable def twoBoxBicharacterEquiv :
    { χ : Bicharacter A // χ.IsNonDegenerate } ≃ GroupSubfactorTwoBoxIso A where
  toFun χ := twoBoxIsoOfBicharacter χ.val χ.property
  invFun Φ := ⟨bicharacterOfTwoBoxIso Φ, bicharacterOfTwoBoxIso_isNonDegenerate Φ⟩
  left_inv χ := by
    apply Subtype.ext
    ext g h
    exact (bicharacterOfTwoBoxIso_apply _ g h).trans <| by
      rw [twoBoxIsoOfBicharacter_phiMinus_dualProj_val,
        mul_inv_cancel_left₀ (groupLoopParam_ne_zero A)]
  right_inv Φ := by
    apply GroupSubfactorTwoBoxIso.ext_phiMinus
    intro u
    rw [u.eq_sum_dualProj, map_sum, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul, map_smul]
    congr 1
    ext h
    rw [twoBoxIsoOfBicharacter_phiMinus_dualProj_val]
    exact (congrArg ((groupLoopParam A)⁻¹ * ·) (bicharacterOfTwoBoxIso_apply Φ g h)).trans
      (inv_mul_cancel_left₀ (groupLoopParam_ne_zero A) _)

@[simp]
lemma twoBoxBicharacterEquiv_apply (χ : Bicharacter A) (hnd : χ.IsNonDegenerate) :
    twoBoxBicharacterEquiv ⟨χ, hnd⟩ = twoBoxIsoOfBicharacter χ hnd := by
  rfl

@[simp]
lemma twoBoxBicharacterEquiv_symm_apply (Φ : GroupSubfactorTwoBoxIso A) :
    (twoBoxBicharacterEquiv.symm Φ).val = bicharacterOfTwoBoxIso Φ := by
  rfl

/-- **Thm. 3.2 on 2-boxes.** Let `Φ` be the 2-box `∗`-isomorphism of a non-degenerate
bicharacter `χ`. Then `χ` is symmetric if and only if `Φ² = id`, that is, `Φ_+ ∘ Φ_- = id` and
`Φ_- ∘ Φ_+ = id`. -/
theorem theorem_3_2_twoBox (χ : Bicharacter A) (hnd : χ.IsNonDegenerate) :
    χ.IsSymmetric ↔
      (∀ u : TwoBoxMinus A,
        (twoBoxIsoOfBicharacter χ hnd).phiPlus ((twoBoxIsoOfBicharacter χ hnd).phiMinus u) = u) ∧
      (∀ x : TwoBoxPlus A,
        (twoBoxIsoOfBicharacter χ hnd).phiMinus
          ((twoBoxIsoOfBicharacter χ hnd).phiPlus x) = x) := by
  set Φ := twoBoxIsoOfBicharacter χ hnd with hΦ
  rw [← Φ.phiPlus_phiMinus_iff_phiMinus_phiPlus, and_self]
  constructor
  · -- If `χ` is symmetric then `(Φ_- ∘ ℱ)² = ℱ²`, which is equivalent to `Φ_+ ∘ Φ_- = id`:
    -- the coefficient of `P_k` in `(Φ_- ∘ ℱ)²(x)` is `d⁻² ∑_g x_g ∑_h χ(g, h) χ(h, k)`,
    -- which is `x_{k⁻¹}` when `χ(h, k) = χ(k, h)`.
    intro hsym
    rw [Φ.phiPlus_phiMinus_eq_id_iff]
    intro x
    ext k
    calc (Φ.phiMinus (stringFourierPlus (Φ.phiMinus (stringFourierPlus x)))).val k
        = (groupLoopParam A)⁻¹ * (groupLoopParam A)⁻¹ *
            ∑ g : A, x.val g * ∑ h : A, χ (g * k) h := by
          simp only [hΦ, twoBoxIsoOfBicharacter_phiMinus_val, stringFourierPlus_val,
            Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
          rw [χ.map_mul_left, hsym k h]
          ring
      _ = (groupLoopParam A)⁻¹ * (groupLoopParam A)⁻¹ * (x.val k⁻¹ * Fintype.card A) := by
          simp only [χ.sum_right_eq hnd, mul_eq_one_iff_eq_inv, mul_ite, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      _ = (stringFourierMinus (stringFourierPlus x)).val k := by
          rw [mul_comm (x.val k⁻¹), ← mul_assoc, groupLoopParam_inv_mul_inv_mul_card, one_mul,
            stringFourierMinus_val, stringFourierPlus_val]
  · -- Conversely, if `Φ_+ ∘ Φ_- = id` then `Φ_+ = Φ_-⁻¹`, and so
    -- `Tr(Φ_-(ℱ(P_g)) P_h) = Tr(Φ_-(ℱ(P_h)) P_g)`.
    intro hinv g h
    have hsymm : Φ.phiPlus (TwoBoxPlus.proj g) = Φ.phiMinus.symm (TwoBoxPlus.proj g) :=
      Φ.phiMinus.injective <| by
        rw [LinearEquiv.apply_symm_apply]
        exact Φ.phiPlus_phiMinus_iff_phiMinus_phiPlus.mp hinv (TwoBoxPlus.proj g)
    have key :
        TwoBoxPlus.trace (Φ.phiMinus (TwoBoxMinus.dualProj g) * TwoBoxPlus.proj h) =
          TwoBoxPlus.trace (Φ.phiMinus (TwoBoxMinus.dualProj h) * TwoBoxPlus.proj g) :=
      calc TwoBoxPlus.trace (Φ.phiMinus (TwoBoxMinus.dualProj g) * TwoBoxPlus.proj h)
          = TwoBoxMinus.trace
              (Φ.phiPlus (TwoBoxPlus.proj g) * stringFourierPlus (TwoBoxPlus.proj h)) := by
            rw [Φ.phiPlus_eq, ← tracePlus_mul_eq_traceMinus, stringFourierPlus_proj]
        _ = TwoBoxPlus.trace (TwoBoxPlus.proj g * Φ.phiMinus (TwoBoxMinus.dualProj h)) := by
            rw [hsymm, ← Φ.map_trace_minus, Φ.map_mul_minus, LinearEquiv.apply_symm_apply,
              stringFourierPlus_proj]
        _ = TwoBoxPlus.trace (Φ.phiMinus (TwoBoxMinus.dualProj h) * TwoBoxPlus.proj g) :=
            TwoBoxPlus.trace_mul_comm _ _
    rw [TwoBoxPlus.trace_mul_proj, TwoBoxPlus.trace_mul_proj, hΦ,
      twoBoxIsoOfBicharacter_phiMinus_dualProj_val,
      twoBoxIsoOfBicharacter_phiMinus_dualProj_val] at key
    exact mul_left_cancel₀ (inv_ne_zero (groupLoopParam_ne_zero A)) key

end

end Papers.arxiv_1709_05023
