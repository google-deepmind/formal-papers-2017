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

public import PaperLib.RepresentationTheory.Character.GroupFourier
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The 2-box spaces of a group subfactor planar algebra

Let `A` be a finite abelian group and `P^A_•` the subfactor planar algebra of the group subfactor
`R ⊂ R ⋊ A`, with loop parameter `d = √|A|`. This module gives a concrete model of its 2-box
spaces `P^A_{2,±}` with all the structure used in Section 3 of Liu, Morrison and Penneys,
*Lifting shadings on symmetrically self-dual subfactor planar algebras* (`arXiv:1709.05023v1`).

* `TwoBoxPlus A` models `P^A_{2,+}`, which has a basis of minimal projections `P_g`, `g ∈ A`
  (`TwoBoxPlus.proj`), with `P_g P_h = δ_{g,h} P_g` and `d (P_g * P_h) = P_{gh}` for the coproduct
  `*` (`TwoBoxPlus.coprod`).
* `TwoBoxMinus A` models `P^A_{2,-}`, with the basis `ℱ(P_g)` (`TwoBoxMinus.dualProj`) obtained
  from the string Fourier transform (one-click rotation) `ℱ`. Here multiplication and coproduct
  are exchanged.
* `stringFourierPlus` and `stringFourierMinus` are the string Fourier transforms
  `P^A_{2,+} → P^A_{2,-}` and `P^A_{2,-} → P^A_{2,+}`; their composite is the contragredient
  (rotation by `π`), which sends `P_g` to `P_{g⁻¹}`.
* `TwoBoxPlus.trace` and `TwoBoxMinus.trace` are the (unnormalised) traces, with
  `Tr(P_g) = 1`.

Elements are stored by their coordinates `A → ℂ` in the bases above. The convolution products
reuse `TauCeti.groupConv`.
-/

namespace Papers.arxiv_1709_05023

public section

/-- The loop parameter `d = √|A|` (as a complex number) of the group subfactor planar algebra
for a finite abelian group `A`. -/
noncomputable def groupLoopParam (A : Type*) [Fintype A] : ℂ :=
  ((Real.sqrt (Fintype.card A) : ℝ) : ℂ)

lemma groupLoopParam_sq (A : Type*) [Fintype A] :
    groupLoopParam A * groupLoopParam A = (Fintype.card A : ℂ) := by
  unfold groupLoopParam
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

lemma groupLoopParam_ne_zero (A : Type*) [CommGroup A] [Fintype A] :
    groupLoopParam A ≠ 0 := by
  unfold groupLoopParam
  have hpos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'

lemma star_groupLoopParam (A : Type*) [Fintype A] :
    star (groupLoopParam A) = groupLoopParam A := by
  unfold groupLoopParam
  exact Complex.conj_ofReal _

/-- `d⁻¹ d⁻¹ |A| = 1`. -/
lemma groupLoopParam_inv_mul_inv_mul_card (A : Type*) [CommGroup A] [Fintype A] :
    (groupLoopParam A)⁻¹ * (groupLoopParam A)⁻¹ * (Fintype.card A : ℂ) = 1 := by
  have hd := groupLoopParam_ne_zero A
  rw [← groupLoopParam_sq A]
  field_simp

/-- The `+`-shaded 2-box space `P_{2, +}^A` of the group subfactor planar algebra, represented
by its coordinates in the basis `{P_g : g ∈ A}` of minimal projections. -/
@[ext]
structure TwoBoxPlus (A : Type*) : Type _ where
  /-- Coordinate function `g ↦ coeff of P_g`. -/
  val : A → ℂ

/-- The `-`-shaded 2-box space `P_{2, -}^A` of the group subfactor planar algebra, represented
by its coordinates in the basis `{ℱ(P_g) : g ∈ A}`. -/
@[ext]
structure TwoBoxMinus (A : Type*) : Type _ where
  /-- Coordinate function `g ↦ coeff of ℱ(P_g)`. -/
  val : A → ℂ

namespace TwoBoxPlus

section Basic

variable {A : Type*}

lemma val_injective : Function.Injective (val (A := A)) :=
  fun _ _ h => TwoBoxPlus.ext h

instance : Zero (TwoBoxPlus A) := ⟨⟨0⟩⟩
instance : Add (TwoBoxPlus A) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (TwoBoxPlus A) := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub (TwoBoxPlus A) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : SMul ℕ (TwoBoxPlus A) := ⟨fun n x => ⟨n • x.val⟩⟩
instance : SMul ℤ (TwoBoxPlus A) := ⟨fun n x => ⟨n • x.val⟩⟩
instance : SMul ℂ (TwoBoxPlus A) := ⟨fun c x => ⟨c • x.val⟩⟩

@[simp] lemma zero_val (g : A) : (0 : TwoBoxPlus A).val g = 0 := rfl
@[simp] lemma add_val (x y : TwoBoxPlus A) (g : A) : (x + y).val g = x.val g + y.val g := rfl
@[simp] lemma neg_val (x : TwoBoxPlus A) (g : A) : (-x).val g = -x.val g := rfl
@[simp] lemma sub_val (x y : TwoBoxPlus A) (g : A) : (x - y).val g = x.val g - y.val g := rfl
@[simp] lemma smul_val (c : ℂ) (x : TwoBoxPlus A) (g : A) : (c • x).val g = c * x.val g := rfl

instance : AddCommGroup (TwoBoxPlus A) :=
  val_injective.addCommGroup val rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℂ (TwoBoxPlus A) :=
  val_injective.module ℂ { toFun := val, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun _ _ => rfl)

lemma sum_val {ι : Type*} (s : Finset ι) (f : ι → TwoBoxPlus A) (g : A) :
    (∑ i ∈ s, f i).val g = ∑ i ∈ s, (f i).val g := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

/-- Stacking multiplication on `P_{2, +}^A`: `P_{g₁} P_{g₂} = δ_{g₁, g₂} P_{g₂}` (pointwise). -/
instance : Mul (TwoBoxPlus A) := ⟨fun x y => ⟨fun g => x.val g * y.val g⟩⟩

@[simp]
lemma mul_val (x y : TwoBoxPlus A) (g : A) : (x * y).val g = x.val g * y.val g := rfl

/-- Adjoint `x ↦ x^*` on `P_{2, +}^A`: pointwise complex conjugation (`P_g^* = P_g`). -/
instance : Star (TwoBoxPlus A) := ⟨fun x => ⟨fun g => star (x.val g)⟩⟩

@[simp]
lemma star_val (x : TwoBoxPlus A) (g : A) : (star x).val g = star (x.val g) := rfl

end Basic

section GroupOps

variable {A : Type*}

/-- The minimal projection `P_g ∈ P_{2, +}^A` indexed by `g ∈ A`. -/
def proj [DecidableEq A] (g : A) : TwoBoxPlus A :=
  ⟨fun h => if h = g then 1 else 0⟩

@[simp] lemma proj_val [DecidableEq A] (g h : A) :
    (proj g).val h = if h = g then 1 else 0 := by rfl

/-- Basis expansion of any element of `P_{2, +}^A` in the minimal projections `{P_g}`. -/
lemma eq_sum_proj [Fintype A] [DecidableEq A] (x : TwoBoxPlus A) :
    x = ∑ g : A, x.val g • proj g := by
  ext h; rw [sum_val]; simp

lemma proj_mul_proj [DecidableEq A] (g₁ g₂ : A) :
    proj g₁ * proj g₂ = if g₁ = g₂ then proj g₂ else 0 := by
  ext h; by_cases h1 : g₁ = g₂
  · subst h1; by_cases h2 : h = g₁ <;> simp [h2]
  · by_cases h2 : h = g₁ <;> simp_all

/-- Coproduct (convolution) `*` on `P_{2, +}^A`, satisfying `d (P_{g₁} * P_{g₂}) = P_{g₁ g₂}`
(reusing `TauCeti.groupConv`). -/
noncomputable def coprod [CommGroup A] [Fintype A] (x y : TwoBoxPlus A) : TwoBoxPlus A :=
  ⟨fun g => (groupLoopParam A)⁻¹ * TauCeti.groupConv x.val y.val g⟩

@[simp] lemma coprod_val [CommGroup A] [Fintype A] (x y : TwoBoxPlus A) (g : A) :
    (coprod x y).val g = (groupLoopParam A)⁻¹ * ∑ h : A, x.val h * y.val (h⁻¹ * g) := by
  simp only [coprod, TauCeti.groupConv_apply]

lemma coprod_proj [CommGroup A] [Fintype A] [DecidableEq A] (g₁ g₂ : A) :
    coprod (proj g₁) (proj g₂) = (groupLoopParam A)⁻¹ • proj (g₁ * g₂) := by
  ext g
  simp only [coprod_val, proj_val, smul_val]
  rw [Finset.sum_eq_single g₁ (fun _ _ hne => by simp [hne])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, one_mul, inv_mul_eq_iff_eq_mul]

lemma d_smul_coprod_proj [CommGroup A] [Fintype A] [DecidableEq A] (g₁ g₂ : A) :
    groupLoopParam A • coprod (proj g₁) (proj g₂) = proj (g₁ * g₂) := by
  rw [coprod_proj, smul_smul, mul_inv_cancel₀ (groupLoopParam_ne_zero A), one_smul]

/-- `d P_1` is the unit for the coproduct on `P_{2, +}^A`. -/
lemma coprod_d_smul_proj_one [CommGroup A] [Fintype A] [DecidableEq A] (x : TwoBoxPlus A) :
    coprod (groupLoopParam A • proj 1) x = x := by
  ext k
  simp only [coprod_val, smul_val, proj_val, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, inv_one, one_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (groupLoopParam_ne_zero A), one_mul]

@[simp] lemma star_proj [DecidableEq A] (g : A) : star (proj g) = proj g := by
  ext h; by_cases hh : h = g <;> simp [hh]

/-- Unnormalized trace `Tr : P_{2, +}^A → ℂ` with `Tr(P_g) = 1`. -/
def trace [Fintype A] : TwoBoxPlus A →ₗ[ℂ] ℂ where
  toFun x := ∑ g : A, x.val g
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' c x := by
    -- Unfold `smul_val` inside the sum and factor out `c`.
    change ∑ g : A, c * x.val g = c * ∑ g : A, x.val g
    rw [Finset.mul_sum]

@[simp] lemma trace_apply [Fintype A] (x : TwoBoxPlus A) : trace x = ∑ g : A, x.val g := by rfl
lemma trace_proj [Fintype A] [DecidableEq A] (g : A) : trace (proj g) = 1 := by simp [trace_apply]
lemma trace_mul_proj [Fintype A] [DecidableEq A] (x : TwoBoxPlus A) (h : A) :
    trace (x * proj h) = x.val h := by simp [trace_apply]
lemma trace_proj_mul [Fintype A] [DecidableEq A] (g : A) (x : TwoBoxPlus A) :
    trace (proj g * x) = x.val g := by simp [trace_apply]

lemma trace_mul_comm [Fintype A] (x y : TwoBoxPlus A) : trace (x * y) = trace (y * x) := by
  simp only [trace_apply, mul_val, mul_comm]

/-- For a minimal projection `P_g`, `Tr(P_g x y) = Tr(P_g x) Tr(P_g y)`. -/
lemma trace_proj_mul_mul [Fintype A] [DecidableEq A] (g : A) (x y : TwoBoxPlus A) :
    trace (proj g * (x * y)) = trace (proj g * x) * trace (proj g * y) := by
  rw [trace_proj_mul, trace_proj_mul, trace_proj_mul, mul_val]

/-- Contragredient (rotation by `π`) on `P_{2, +}^A`: `P_g ↦ P_{g⁻¹}`. -/
def contragredient [CommGroup A] : TwoBoxPlus A ≃ₗ[ℂ] TwoBoxPlus A where
  toFun x := ⟨fun g => x.val g⁻¹⟩
  invFun x := ⟨fun g => x.val g⁻¹⟩
  left_inv x := by ext g; simp
  right_inv x := by ext g; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma contragredient_val [CommGroup A] (x : TwoBoxPlus A) (g : A) :
    (contragredient x).val g = x.val g⁻¹ := by rfl

@[simp] lemma contragredient_proj [CommGroup A] [DecidableEq A] (g : A) :
    contragredient (proj g) = proj g⁻¹ := by
  ext h; simp only [contragredient_val, proj_val, inv_eq_iff_eq_inv]

end GroupOps

end TwoBoxPlus

namespace TwoBoxMinus

section Basic

variable {A : Type*}

lemma val_injective : Function.Injective (val (A := A)) :=
  fun _ _ h => TwoBoxMinus.ext h

instance : Zero (TwoBoxMinus A) := ⟨⟨0⟩⟩
instance : Add (TwoBoxMinus A) := ⟨fun u v => ⟨u.val + v.val⟩⟩
instance : Neg (TwoBoxMinus A) := ⟨fun u => ⟨-u.val⟩⟩
instance : Sub (TwoBoxMinus A) := ⟨fun u v => ⟨u.val - v.val⟩⟩
instance : SMul ℕ (TwoBoxMinus A) := ⟨fun n u => ⟨n • u.val⟩⟩
instance : SMul ℤ (TwoBoxMinus A) := ⟨fun n u => ⟨n • u.val⟩⟩
instance : SMul ℂ (TwoBoxMinus A) := ⟨fun c u => ⟨c • u.val⟩⟩

@[simp] lemma zero_val (g : A) : (0 : TwoBoxMinus A).val g = 0 := rfl
@[simp] lemma add_val (u v : TwoBoxMinus A) (g : A) : (u + v).val g = u.val g + v.val g := rfl
@[simp] lemma neg_val (u : TwoBoxMinus A) (g : A) : (-u).val g = -u.val g := rfl
@[simp] lemma sub_val (u v : TwoBoxMinus A) (g : A) : (u - v).val g = u.val g - v.val g := rfl
@[simp] lemma smul_val (c : ℂ) (u : TwoBoxMinus A) (g : A) : (c • u).val g = c * u.val g := rfl

instance : AddCommGroup (TwoBoxMinus A) :=
  val_injective.addCommGroup val rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℂ (TwoBoxMinus A) :=
  val_injective.module ℂ { toFun := val, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun _ _ => rfl)

lemma sum_val {ι : Type*} (s : Finset ι) (f : ι → TwoBoxMinus A) (g : A) :
    (∑ i ∈ s, f i).val g = ∑ i ∈ s, (f i).val g := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

/-- Coproduct `*` on `P_{2, -}^A`: `ℱ(P_{g₁}) * ℱ(P_{g₂}) = δ_{g₁, g₂} ℱ(P_{g₂})`. -/
def coprod (u v : TwoBoxMinus A) : TwoBoxMinus A :=
  ⟨fun g => u.val g * v.val g⟩

@[simp]
lemma coprod_val (u v : TwoBoxMinus A) (g : A) : (coprod u v).val g = u.val g * v.val g := by
  rfl

end Basic

section GroupOps

variable {A : Type*}

/-- The Fourier basis element `ℱ(P_g) ∈ P_{2, -}^A` indexed by `g ∈ A`. -/
def dualProj [DecidableEq A] (g : A) : TwoBoxMinus A :=
  ⟨fun h => if h = g then 1 else 0⟩

@[simp] lemma dualProj_val [DecidableEq A] (g h : A) :
    (dualProj g).val h = if h = g then 1 else 0 := by rfl

/-- Basis expansion of any element of `P_{2, -}^A` in `{ℱ(P_g)}`. -/
lemma eq_sum_dualProj [Fintype A] [DecidableEq A] (u : TwoBoxMinus A) :
    u = ∑ g : A, u.val g • dualProj g := by
  ext h; rw [sum_val]; simp

/-- Stacking multiplication on `P_{2, -}^A`: `ℱ(P_{g₁}) ℱ(P_{g₂}) = d⁻¹ ℱ(P_{g₁ g₂})`
(reusing `TauCeti.groupConv`). -/
noncomputable instance [CommGroup A] [Fintype A] : Mul (TwoBoxMinus A) :=
  ⟨fun u v => ⟨fun g => (groupLoopParam A)⁻¹ * TauCeti.groupConv u.val v.val g⟩⟩

@[simp] lemma mul_val [CommGroup A] [Fintype A] (u v : TwoBoxMinus A) (g : A) :
    (u * v).val g = (groupLoopParam A)⁻¹ * ∑ h : A, u.val h * v.val (h⁻¹ * g) := by
  -- Unfold the `Mul` instance on `TwoBoxMinus A` to `TauCeti.groupConv`.
  change (groupLoopParam A)⁻¹ * TauCeti.groupConv u.val v.val g = _
  rw [TauCeti.groupConv_apply]

lemma dualProj_mul_dualProj [CommGroup A] [Fintype A] [DecidableEq A] (g₁ g₂ : A) :
    dualProj g₁ * dualProj g₂ = (groupLoopParam A)⁻¹ • dualProj (g₁ * g₂) := by
  ext g
  simp only [mul_val, dualProj_val, smul_val]
  rw [Finset.sum_eq_single g₁ (fun _ _ hne => by simp [hne])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, one_mul, inv_mul_eq_iff_eq_mul]

/-- `d ℱ(P_1)` is the unit for the multiplication on `P_{2, -}^A`. -/
lemma d_smul_dualProj_one_mul [CommGroup A] [Fintype A] [DecidableEq A] (u : TwoBoxMinus A) :
    (groupLoopParam A • dualProj 1) * u = u := by
  ext k
  simp only [mul_val, smul_val, dualProj_val, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, inv_one, one_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (groupLoopParam_ne_zero A), one_mul]

lemma coprod_dualProj [DecidableEq A] (g₁ g₂ : A) :
    coprod (dualProj g₁) (dualProj g₂) = if g₁ = g₂ then dualProj g₂ else 0 := by
  ext h; by_cases h1 : g₁ = g₂
  · subst h1; by_cases h2 : h = g₁ <;> simp [h2]
  · by_cases h2 : h = g₁ <;> simp_all

/-- Adjoint `u ↦ u^*` on `P_{2, -}^A`: `(c ℱ(P_g))^* = conj(c) ℱ(P_{g⁻¹})`. -/
instance [CommGroup A] : Star (TwoBoxMinus A) :=
  ⟨fun u => ⟨fun g => star (u.val g⁻¹)⟩⟩

@[simp] lemma star_val [CommGroup A] (u : TwoBoxMinus A) (g : A) :
    (star u).val g = star (u.val g⁻¹) := rfl

@[simp] lemma star_dualProj [CommGroup A] [DecidableEq A] (g : A) :
    star (dualProj g) = dualProj g⁻¹ := by
  ext h; simp only [star_val, dualProj_val, inv_eq_iff_eq_inv]; split_ifs <;> simp

/-- Unnormalized trace `Tr : P_{2, -}^A → ℂ` with `Tr(ℱ(P_g)) = d δ_{g = 1}`. -/
noncomputable def trace [CommGroup A] [Fintype A] : TwoBoxMinus A →ₗ[ℂ] ℂ where
  toFun u := groupLoopParam A * u.val 1
  map_add' _ _ := by simp [mul_add]
  map_smul' c u := by
    -- Unfold `smul_val` at `1` and commute scalar factors.
    change groupLoopParam A * (c * u.val 1) = c * (groupLoopParam A * u.val 1)
    ring

@[simp] lemma trace_apply [CommGroup A] [Fintype A] (u : TwoBoxMinus A) :
    trace u = groupLoopParam A * u.val 1 := by rfl

lemma trace_dualProj [CommGroup A] [Fintype A] [DecidableEq A] (g : A) :
    trace (dualProj g) = if g = 1 then groupLoopParam A else 0 := by
  by_cases hg : g = 1
  · subst hg; simp
  · simp [hg, Ne.symm hg]

/-- Contragredient (rotation by `π`) on `P_{2, -}^A`: `ℱ(P_g) ↦ ℱ(P_{g⁻¹})`. -/
def contragredient [CommGroup A] : TwoBoxMinus A ≃ₗ[ℂ] TwoBoxMinus A where
  toFun u := ⟨fun g => u.val g⁻¹⟩
  invFun u := ⟨fun g => u.val g⁻¹⟩
  left_inv u := by ext g; simp
  right_inv u := by ext g; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma contragredient_val [CommGroup A] (u : TwoBoxMinus A) (g : A) :
    (contragredient u).val g = u.val g⁻¹ := by rfl

@[simp] lemma contragredient_dualProj [CommGroup A] [DecidableEq A] (g : A) :
    contragredient (dualProj g) = dualProj g⁻¹ := by
  ext h; simp only [contragredient_val, dualProj_val, inv_eq_iff_eq_inv]

end GroupOps

end TwoBoxMinus

/-- String Fourier transform (1-click rotation) `ℱ_+ : P_{2, +}^A ≃ₗ[ℂ] P_{2, -}^A`
sending `P_g ↦ ℱ(P_g)`. -/
def stringFourierPlus {A : Type*} : TwoBoxPlus A ≃ₗ[ℂ] TwoBoxMinus A where
  toFun x := ⟨x.val⟩
  invFun u := ⟨u.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- String Fourier transform (1-click rotation) `ℱ_- : P_{2, -}^A ≃ₗ[ℂ] P_{2, +}^A`
sending `ℱ(P_g) ↦ P_{g⁻¹}`. -/
def stringFourierMinus {A : Type*} [CommGroup A] :
    TwoBoxMinus A ≃ₗ[ℂ] TwoBoxPlus A where
  toFun u := ⟨fun g => u.val g⁻¹⟩
  invFun x := ⟨fun g => x.val g⁻¹⟩
  left_inv u := by ext g; simp
  right_inv x := by ext g; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma stringFourierPlus_val {A : Type*} (x : TwoBoxPlus A) (g : A) :
    (stringFourierPlus x).val g = x.val g := by rfl
@[simp] lemma stringFourierMinus_val {A : Type*} [CommGroup A] (u : TwoBoxMinus A) (g : A) :
    (stringFourierMinus u).val g = u.val g⁻¹ := by rfl
@[simp] lemma stringFourierMinus_symm_val {A : Type*} [CommGroup A] (x : TwoBoxPlus A) (g : A) :
    (stringFourierMinus.symm x).val g = x.val g⁻¹ := by rfl
@[simp] lemma stringFourierPlus_proj {A : Type*} [DecidableEq A] (g : A) :
    stringFourierPlus (TwoBoxPlus.proj g) = TwoBoxMinus.dualProj g := by rfl

@[simp] lemma stringFourierMinus_dualProj {A : Type*} [CommGroup A] [DecidableEq A] (g : A) :
    stringFourierMinus (TwoBoxMinus.dualProj g) = TwoBoxPlus.proj g⁻¹ := by
  ext h; simp only [stringFourierMinus_val, TwoBoxMinus.dualProj_val, TwoBoxPlus.proj_val,
    inv_eq_iff_eq_inv]

@[simp] lemma stringFourierMinus_symm_proj {A : Type*} [CommGroup A] [DecidableEq A] (g : A) :
    stringFourierMinus.symm (TwoBoxPlus.proj g) = TwoBoxMinus.dualProj g⁻¹ := by
  ext h; simp only [stringFourierMinus_symm_val, TwoBoxPlus.proj_val, TwoBoxMinus.dualProj_val,
    inv_eq_iff_eq_inv]

lemma stringFourierMinus_stringFourierPlus {A : Type*} [CommGroup A] (x : TwoBoxPlus A) :
    stringFourierMinus (stringFourierPlus x) = TwoBoxPlus.contragredient x := by rfl
lemma stringFourierPlus_stringFourierMinus {A : Type*} [CommGroup A] (u : TwoBoxMinus A) :
    stringFourierPlus (stringFourierMinus u) = TwoBoxMinus.contragredient u := by rfl
lemma stringFourierPlus_coprod {A : Type*} [CommGroup A] [Fintype A] (x y : TwoBoxPlus A) :
    stringFourierPlus (TwoBoxPlus.coprod x y) = stringFourierPlus x * stringFourierPlus y := by rfl
lemma stringFourierPlus_mul {A : Type*} (x y : TwoBoxPlus A) :
    stringFourierPlus (x * y) = TwoBoxMinus.coprod (stringFourierPlus x) (stringFourierPlus y) := by
  rfl
lemma stringFourierMinus_coprod {A : Type*} [CommGroup A] (u v : TwoBoxMinus A) :
    stringFourierMinus (TwoBoxMinus.coprod u v) = stringFourierMinus u * stringFourierMinus v := by
  rfl

lemma stringFourierMinus_mul {A : Type*} [CommGroup A] [Fintype A] (u v : TwoBoxMinus A) :
    stringFourierMinus (u * v) =
      TwoBoxPlus.coprod (stringFourierMinus u) (stringFourierMinus v) := by
  ext g
  simp only [stringFourierMinus_val, TwoBoxMinus.mul_val, TwoBoxPlus.coprod_val]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv A) _ _ fun h => ?_
  simp only [Equiv.inv_apply, inv_inv, mul_inv_rev, mul_comm]

lemma stringFourierMinus_symm_mul {A : Type*} [CommGroup A] (x y : TwoBoxPlus A) :
    stringFourierMinus.symm (x * y) =
      TwoBoxMinus.coprod (stringFourierMinus.symm x) (stringFourierMinus.symm y) := by
  apply stringFourierMinus.injective
  rw [LinearEquiv.apply_symm_apply, stringFourierMinus_coprod, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

lemma stringFourierMinus_symm_coprod {A : Type*} [CommGroup A] [Fintype A]
    (x y : TwoBoxPlus A) :
    stringFourierMinus.symm (TwoBoxPlus.coprod x y) =
      stringFourierMinus.symm x * stringFourierMinus.symm y := by
  apply stringFourierMinus.injective
  rw [LinearEquiv.apply_symm_apply, stringFourierMinus_mul, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- Trace-Fourier adjunction: `Tr_-(ℱ_+(x) u) = Tr_+(x ℱ_-(u))`. -/
lemma traceMinus_stringFourierPlus_mul {A : Type*} [CommGroup A] [Fintype A]
    (x : TwoBoxPlus A) (u : TwoBoxMinus A) :
    TwoBoxMinus.trace (stringFourierPlus x * u) = TwoBoxPlus.trace (x * stringFourierMinus u) := by
  simp only [TwoBoxMinus.trace_apply, TwoBoxMinus.mul_val, TwoBoxPlus.trace_apply,
    TwoBoxPlus.mul_val, stringFourierPlus_val, stringFourierMinus_val]
  rw [← mul_assoc, mul_inv_cancel₀ (groupLoopParam_ne_zero A), one_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [mul_one]

/-- Trace-Fourier symmetry: `Tr_+(x y) = Tr_-(ℱ_-⁻¹(x) ℱ_+(y))`. -/
lemma tracePlus_mul_eq_traceMinus {A : Type*} [CommGroup A] [Fintype A]
    (x y : TwoBoxPlus A) :
    TwoBoxPlus.trace (x * y) =
      TwoBoxMinus.trace (stringFourierMinus.symm x * stringFourierPlus y) := by
  have h := traceMinus_stringFourierPlus_mul y (stringFourierMinus.symm x)
  rw [LinearEquiv.apply_symm_apply] at h
  have hcomm1 : TwoBoxPlus.trace (y * x) = TwoBoxPlus.trace (x * y) :=
    TwoBoxPlus.trace_mul_comm y x
  have hcomm2 : TwoBoxMinus.trace (stringFourierPlus y * stringFourierMinus.symm x) =
      TwoBoxMinus.trace (stringFourierMinus.symm x * stringFourierPlus y) := by
    simp only [TwoBoxMinus.trace_apply, TwoBoxMinus.mul_val]
    congr 2
    refine Fintype.sum_equiv (Equiv.inv A) _ _ fun h => ?_
    simp only [Equiv.inv_apply, mul_one, inv_inv, mul_comm]
  rw [← hcomm1, ← h, hcomm2]

end

end Papers.arxiv_1709_05023
