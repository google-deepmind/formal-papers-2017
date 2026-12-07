module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J J H Bashingwa, A H Kara, "A basis of
   hierarchy of generalized symmetries and their conservation laws for the (3+1)-dimensional
   diffusion equation", arXiv:1712.02117v1, https://arxiv.org/abs/1712.02117. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.VectorField
public import Papers.arxiv_1712_02117.WeylCalculus

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Smooth and Polynomial Point Vector Fields on `(Fin 4 → ℝ) × ℝ`

This module formalizes smooth point symmetry vector fields `PointVectorField` on `(t, x, y, z, u)`
and polynomial affine-linear point vector fields `AffinePointVF` with coefficients in
`ℝ[t, x, y, z]`, equipped with `LieRing`, `LieAlgebra ℝ`, and the canonical Lie embedding
`AffinePointVF.toLieHom` into `PointVectorField`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `tIdx`, `xIdx`, `yIdx`, `zIdx`: coordinate indices `0..3` for `(t, x, y, z)`.
* `PointVectorField`: smooth point vector fields on `(Fin 4 → ℝ) × ℝ` with Lie bracket via
  `VectorField.lieBracket ℝ`.
* `AffinePointVF`: polynomial affine-linear point vector fields
  `∑ i, ξ^i(t, x, y, z) ∂_{x_i} + f(t, x, y, z) u ∂_u`, with Lie algebra structure and embedding
  `AffinePointVF.toLieHom`.

## Source correspondence

* `main.tex`, Section 1 (line 188) and Section 2.1 (lines
  244–264): point symmetry vector fields `ξ^i ∂_{x_i} + η ∂_u` on `(t, x, y, z, u)`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1712_02117

noncomputable section

open scoped ContDiff

/-! ### Coordinate Indices and Smooth Point Vector Fields -/

/-- Spacetime coordinate index `0` for time `t`. -/
abbrev tIdx : Fin 4 := 0

/-- Spacetime coordinate index `1` for space variable `x`. -/
abbrev xIdx : Fin 4 := 1

/-- Spacetime coordinate index `2` for space variable `y`. -/
abbrev yIdx : Fin 4 := 2

/-- Spacetime coordinate index `3` for space variable `z`. -/
abbrev zIdx : Fin 4 := 3

/-- Smooth point vector field `∑ i, ξ^i(x, u) ∂_{x_i} + η(x, u) ∂_u` on `(Fin 4 → ℝ) × ℝ`. -/
@[ext]
structure PointVectorField where
  /-- Component `ξ^i(x, u)` along base coordinate `x_i`. -/
  ξ : Fin 4 → (Fin 4 → ℝ) → ℝ → ℝ
  /-- Component `η(x, u)` along dependent variable `u`. -/
  η : (Fin 4 → ℝ) → ℝ → ℝ
  /-- Smoothness of each base component `ξ^i`. -/
  contDiff_ξ : ∀ i, ContDiff ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ ↦ ξ i p.1 p.2)
  /-- Smoothness of the dependent component `η`. -/
  contDiff_η : ContDiff ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ ↦ η p.1 p.2)

namespace PointVectorField

/-- View a `PointVectorField` as a smooth map `(Fin 4 → ℝ) × ℝ → (Fin 4 → ℝ) × ℝ`. -/
def toFun (X : PointVectorField) (p : (Fin 4 → ℝ) × ℝ) : (Fin 4 → ℝ) × ℝ :=
  (fun i ↦ X.ξ i p.1 p.2, X.η p.1 p.2)

theorem toFun_def (X : PointVectorField) (p : (Fin 4 → ℝ) × ℝ) :
    X.toFun p = (fun i ↦ X.ξ i p.1 p.2, X.η p.1 p.2) := by rfl

@[simp]
theorem toFun_fst (X : PointVectorField) (p : (Fin 4 → ℝ) × ℝ) (i : Fin 4) :
    (X.toFun p).1 i = X.ξ i p.1 p.2 := by rfl

@[simp]
theorem toFun_snd (X : PointVectorField) (p : (Fin 4 → ℝ) × ℝ) :
    (X.toFun p).2 = X.η p.1 p.2 := by rfl

/-- Smoothness of `PointVectorField.toFun`. -/
theorem contDiff_toFun (X : PointVectorField) : ContDiff ℝ ∞ X.toFun :=
  (contDiff_pi.mpr X.contDiff_ξ).prodMk X.contDiff_η

/-- Injectivity of `PointVectorField.toFun`. -/
theorem toFun_injective : Function.Injective PointVectorField.toFun := by
  intro X Y h
  refine PointVectorField.ext (funext fun i ↦ funext fun x ↦ funext fun u ↦ ?_)
    (funext fun x ↦ funext fun u ↦ ?_)
  · exact congrFun (congrArg Prod.fst (congrFun h (x, u))) i
  · exact congrArg Prod.snd (congrFun h (x, u))

instance : Zero PointVectorField :=
  ⟨⟨fun _ _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ contDiff_const, contDiff_const⟩⟩

instance : Add PointVectorField :=
  ⟨fun X Y ↦ ⟨fun i x u ↦ X.ξ i x u + Y.ξ i x u, fun x u ↦ X.η x u + Y.η x u,
    fun i ↦ (X.contDiff_ξ i).add (Y.contDiff_ξ i), X.contDiff_η.add Y.contDiff_η⟩⟩

instance : Neg PointVectorField :=
  ⟨fun X ↦ ⟨fun i x u ↦ -X.ξ i x u, fun x u ↦ -X.η x u,
    fun i ↦ (X.contDiff_ξ i).neg, X.contDiff_η.neg⟩⟩

instance : Sub PointVectorField :=
  ⟨fun X Y ↦ ⟨fun i x u ↦ X.ξ i x u - Y.ξ i x u, fun x u ↦ X.η x u - Y.η x u,
    fun i ↦ (X.contDiff_ξ i).sub (Y.contDiff_ξ i), X.contDiff_η.sub Y.contDiff_η⟩⟩

instance : SMul ℝ PointVectorField :=
  ⟨fun c X ↦ ⟨fun i x u ↦ c * X.ξ i x u, fun x u ↦ c * X.η x u,
    fun i ↦ contDiff_const.mul (X.contDiff_ξ i), contDiff_const.mul X.contDiff_η⟩⟩

@[simp]
theorem zero_ξ (i : Fin 4) (x : Fin 4 → ℝ) (u : ℝ) : (0 : PointVectorField).ξ i x u = 0 := by rfl

@[simp]
theorem zero_η (x : Fin 4 → ℝ) (u : ℝ) : (0 : PointVectorField).η x u = 0 := by rfl

@[simp]
theorem add_ξ (X Y : PointVectorField) (i : Fin 4) (x : Fin 4 → ℝ) (u : ℝ) :
    (X + Y).ξ i x u = X.ξ i x u + Y.ξ i x u := by rfl

@[simp]
theorem add_η (X Y : PointVectorField) (x : Fin 4 → ℝ) (u : ℝ) :
    (X + Y).η x u = X.η x u + Y.η x u := by rfl

@[simp]
theorem neg_ξ (X : PointVectorField) (i : Fin 4) (x : Fin 4 → ℝ) (u : ℝ) :
    (-X).ξ i x u = -X.ξ i x u := by rfl

@[simp]
theorem neg_η (X : PointVectorField) (x : Fin 4 → ℝ) (u : ℝ) : (-X).η x u = -X.η x u := by rfl

@[simp]
theorem sub_ξ (X Y : PointVectorField) (i : Fin 4) (x : Fin 4 → ℝ) (u : ℝ) :
    (X - Y).ξ i x u = X.ξ i x u - Y.ξ i x u := by rfl

@[simp]
theorem sub_η (X Y : PointVectorField) (x : Fin 4 → ℝ) (u : ℝ) :
    (X - Y).η x u = X.η x u - Y.η x u := by rfl

@[simp]
theorem smul_ξ (c : ℝ) (X : PointVectorField) (i : Fin 4) (x : Fin 4 → ℝ) (u : ℝ) :
    (c • X).ξ i x u = c * X.ξ i x u := by rfl

@[simp]
theorem smul_η (c : ℝ) (X : PointVectorField) (x : Fin 4 → ℝ) (u : ℝ) :
    (c • X).η x u = c * X.η x u := by rfl

instance : AddCommGroup PointVectorField where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℝ PointVectorField where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

@[simp]
theorem toFun_zero : (0 : PointVectorField).toFun = 0 := by rfl

@[simp]
theorem toFun_add (X Y : PointVectorField) : (X + Y).toFun = X.toFun + Y.toFun := by rfl

@[simp]
theorem toFun_neg (X : PointVectorField) : (-X).toFun = -X.toFun := by rfl

@[simp]
theorem toFun_sub (X Y : PointVectorField) : (X - Y).toFun = X.toFun - Y.toFun := by rfl

@[simp]
theorem toFun_smul (c : ℝ) (X : PointVectorField) : (c • X).toFun = c • X.toFun := by rfl

/-- The Lie bracket `[X, Y]` of smooth point vector fields via `VectorField.lieBracket ℝ`. -/
instance : Bracket PointVectorField PointVectorField where
  bracket X Y :=
    { ξ := fun i x u ↦ (VectorField.lieBracket ℝ X.toFun Y.toFun (x, u)).1 i
      η := fun x u ↦ (VectorField.lieBracket ℝ X.toFun Y.toFun (x, u)).2
      contDiff_ξ := fun i ↦ (contDiff_apply ℝ (fun _ ↦ ℝ) i).comp
        (X.contDiff_toFun.lieBracket_vectorField Y.contDiff_toFun (by simp)).fst
      contDiff_η := (X.contDiff_toFun.lieBracket_vectorField Y.contDiff_toFun (by simp)).snd }

@[simp]
theorem toFun_bracket (X Y : PointVectorField) :
    ⁅X, Y⁆.toFun = VectorField.lieBracket ℝ X.toFun Y.toFun := by ext p <;> rfl

/-- Explicit `fderiv` formula for the base component `⁅X, Y⁆.ξ i`. -/
theorem bracket_ξ_eq (X Y : PointVectorField) (i : Fin 4) (x : Fin 4 → ℝ) (u : ℝ) :
    ⁅X, Y⁆.ξ i x u =
      fderiv ℝ (fun p : (Fin 4 → ℝ) × ℝ ↦ Y.ξ i p.1 p.2) (x, u) (X.toFun (x, u)) -
        fderiv ℝ (fun p : (Fin 4 → ℝ) × ℝ ↦ X.ξ i p.1 p.2) (x, u) (Y.toFun (x, u)) := by
  have hY := (Y.contDiff_toFun.differentiable (by simp) (x, u)).hasFDerivAt
  have hX := (X.contDiff_toFun.differentiable (by simp) (x, u)).hasFDerivAt
  have hp (Z : PointVectorField) (hZ : HasFDerivAt Z.toFun (fderiv ℝ Z.toFun (x, u)) (x, u)) :
      HasFDerivAt (fun p : (Fin 4 → ℝ) × ℝ ↦ Z.ξ i p.1 p.2)
        ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ).comp
          (fderiv ℝ Z.toFun (x, u)))) (x, u) := by
    simpa [Function.comp_def] using (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4)
      (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp (x, u)
      ((ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ).hasFDerivAt.comp (x, u) hZ)
  rw [(hp Y hY).fderiv, (hp X hX).fderiv]
  change (VectorField.lieBracket ℝ X.toFun Y.toFun (x, u)).1 i = _
  rw [VectorField.lieBracket]; simp

/-- Explicit `fderiv` formula for the dependent component `⁅X, Y⁆.η`. -/
theorem bracket_η_eq (X Y : PointVectorField) (x : Fin 4 → ℝ) (u : ℝ) :
    ⁅X, Y⁆.η x u =
      fderiv ℝ (fun p : (Fin 4 → ℝ) × ℝ ↦ Y.η p.1 p.2) (x, u) (X.toFun (x, u)) -
        fderiv ℝ (fun p : (Fin 4 → ℝ) × ℝ ↦ X.η p.1 p.2) (x, u) (Y.toFun (x, u)) := by
  have hY := (Y.contDiff_toFun.differentiable (by simp) (x, u)).hasFDerivAt
  have hX := (X.contDiff_toFun.differentiable (by simp) (x, u)).hasFDerivAt
  have hp (Z : PointVectorField) (hZ : HasFDerivAt Z.toFun (fderiv ℝ Z.toFun (x, u)) (x, u)) :
      HasFDerivAt (fun p : (Fin 4 → ℝ) × ℝ ↦ Z.η p.1 p.2)
        ((ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) ℝ).comp (fderiv ℝ Z.toFun (x, u))) (x, u) := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) ℝ).hasFDerivAt.comp (x, u) hZ
  rw [(hp Y hY).fderiv, (hp X hX).fderiv]
  change (VectorField.lieBracket ℝ X.toFun Y.toFun (x, u)).2 = _
  rw [VectorField.lieBracket]; simp

instance : LieRing PointVectorField where
  lie_add X Y Z := toFun_injective <| funext fun p ↦ by
    simp only [toFun_bracket, toFun_add, Pi.add_apply]
    exact VectorField.lieBracket_add_right
      (Y.contDiff_toFun.differentiable (by simp) p) (Z.contDiff_toFun.differentiable (by simp) p)
  add_lie X Y Z := toFun_injective <| funext fun p ↦ by
    simp only [toFun_bracket, toFun_add, Pi.add_apply]
    exact VectorField.lieBracket_add_left
      (X.contDiff_toFun.differentiable (by simp) p) (Y.contDiff_toFun.differentiable (by simp) p)
  lie_self _ := toFun_injective <| by rw [toFun_bracket, toFun_zero, VectorField.lieBracket_self]
  leibniz_lie X Y Z := toFun_injective <| funext fun p ↦ by
    simp only [toFun_bracket, toFun_add, Pi.add_apply]
    exact VectorField.leibniz_identity_lieBracket (by simp)
      X.contDiff_toFun.contDiffAt Y.contDiff_toFun.contDiffAt Z.contDiff_toFun.contDiffAt

instance : LieAlgebra ℝ PointVectorField where
  lie_smul _ _ Y := toFun_injective <| funext fun p ↦ by
    simp only [toFun_bracket, toFun_smul, Pi.smul_apply]
    exact VectorField.lieBracket_const_smul_right (Y.contDiff_toFun.differentiable (by simp) p)

end PointVectorField

/-! ### Polynomial Affine-Linear Point Vector Fields -/

/-- Polynomial affine-linear point vector fields
`∑ i, ξ^i(t, x, y, z) ∂_{x_i} + f(t, x, y, z) u ∂_u`. -/
@[ext]
structure AffinePointVF where
  /-- Polynomial coefficient `ξ^i ∈ ℝ[t, x, y, z]` for `∂_{x_i}`. -/
  ξ : Fin 4 → MvPolynomial (Fin 4) ℝ
  /-- Polynomial coefficient `f ∈ ℝ[t, x, y, z]` for `u ∂_u`. -/
  f : MvPolynomial (Fin 4) ℝ

namespace AffinePointVF

/-- Pointwise evaluation extensionality for `AffinePointVF`. -/
theorem ext_eval {X Y : AffinePointVF}
    (hξ : ∀ i x, MvPolynomial.eval x (X.ξ i) = MvPolynomial.eval x (Y.ξ i))
    (hf : ∀ x, MvPolynomial.eval x X.f = MvPolynomial.eval x Y.f) : X = Y :=
  AffinePointVF.ext (funext fun i ↦ MvPolynomial.funext (hξ i)) (MvPolynomial.funext hf)

instance : Zero AffinePointVF := ⟨⟨0, 0⟩⟩
instance : Add AffinePointVF := ⟨fun X Y ↦ ⟨X.ξ + Y.ξ, X.f + Y.f⟩⟩
instance : Neg AffinePointVF := ⟨fun X ↦ ⟨-X.ξ, -X.f⟩⟩
instance : Sub AffinePointVF := ⟨fun X Y ↦ ⟨X.ξ - Y.ξ, X.f - Y.f⟩⟩
instance : SMul ℝ AffinePointVF := ⟨fun c X ↦ ⟨c • X.ξ, c • X.f⟩⟩

@[simp]
theorem zero_ξ (i : Fin 4) : (0 : AffinePointVF).ξ i = 0 := by rfl

@[simp]
theorem zero_f : (0 : AffinePointVF).f = 0 := by rfl

@[simp]
theorem add_ξ (X Y : AffinePointVF) (i : Fin 4) : (X + Y).ξ i = X.ξ i + Y.ξ i := by rfl

@[simp]
theorem add_f (X Y : AffinePointVF) : (X + Y).f = X.f + Y.f := by rfl

@[simp]
theorem neg_ξ (X : AffinePointVF) (i : Fin 4) : (-X).ξ i = -X.ξ i := by rfl

@[simp]
theorem neg_f (X : AffinePointVF) : (-X).f = -X.f := by rfl

@[simp]
theorem sub_ξ (X Y : AffinePointVF) (i : Fin 4) : (X - Y).ξ i = X.ξ i - Y.ξ i := by rfl

@[simp]
theorem sub_f (X Y : AffinePointVF) : (X - Y).f = X.f - Y.f := by rfl

@[simp]
theorem smul_ξ (c : ℝ) (X : AffinePointVF) (i : Fin 4) :
    (c • X).ξ i = MvPolynomial.C c * X.ξ i :=
  MvPolynomial.smul_eq_C_mul ..

@[simp]
theorem smul_f (c : ℝ) (X : AffinePointVF) : (c • X).f = MvPolynomial.C c * X.f :=
  MvPolynomial.smul_eq_C_mul ..

instance : AddCommGroup AffinePointVF where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℝ AffinePointVF where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

@[simp]
theorem sum_ξ {ι : Type*} (s : Finset ι) (g : ι → AffinePointVF) (i : Fin 4) :
    (∑ a ∈ s, g a).ξ i = ∑ a ∈ s, (g a).ξ i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp]
theorem sum_f {ι : Type*} (s : Finset ι) (g : ι → AffinePointVF) :
    (∑ a ∈ s, g a).f = ∑ a ∈ s, (g a).f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Algebraic Lie bracket on `AffinePointVF` computed from `MvPolynomial.pderiv`. -/
instance : Bracket AffinePointVF AffinePointVF where
  bracket X Y :=
    { ξ := fun i ↦ ∑ j : Fin 4,
        (X.ξ j * MvPolynomial.pderiv j (Y.ξ i) - Y.ξ j * MvPolynomial.pderiv j (X.ξ i))
      f := ∑ j : Fin 4,
        (X.ξ j * MvPolynomial.pderiv j Y.f - Y.ξ j * MvPolynomial.pderiv j X.f) }

@[simp]
theorem eval_bracket_ξ (X Y : AffinePointVF) (i : Fin 4) (x : Fin 4 → ℝ) :
    MvPolynomial.eval x (⁅X, Y⁆.ξ i) = ∑ j : Fin 4,
      (MvPolynomial.eval x (X.ξ j) * MvPolynomial.eval x (MvPolynomial.pderiv j (Y.ξ i)) -
        MvPolynomial.eval x (Y.ξ j) * MvPolynomial.eval x (MvPolynomial.pderiv j (X.ξ i))) := by
  change MvPolynomial.eval x (∑ j : Fin 4, _) = _; simp

@[simp]
theorem eval_bracket_f (X Y : AffinePointVF) (x : Fin 4 → ℝ) :
    MvPolynomial.eval x ⁅X, Y⁆.f = ∑ j : Fin 4,
      (MvPolynomial.eval x (X.ξ j) * MvPolynomial.eval x (MvPolynomial.pderiv j Y.f) -
        MvPolynomial.eval x (Y.ξ j) * MvPolynomial.eval x (MvPolynomial.pderiv j X.f)) := by
  change MvPolynomial.eval x (∑ j : Fin 4, _) = _; simp

/-- Coercion from `AffinePointVF` to `PointVectorField`. -/
def toPointVectorField (X : AffinePointVF) : PointVectorField where
  ξ i x _ := MvPolynomial.eval x (X.ξ i)
  η x u := MvPolynomial.eval x X.f * u
  contDiff_ξ i := (contDiff_mvPolynomial_eval (X.ξ i)).comp contDiff_fst
  contDiff_η := ((contDiff_mvPolynomial_eval X.f).comp contDiff_fst).mul contDiff_snd

theorem toPointVectorField_def (X : AffinePointVF) :
    toPointVectorField X =
      { ξ := fun i x _ ↦ MvPolynomial.eval x (X.ξ i)
        η := fun x u ↦ MvPolynomial.eval x X.f * u
        contDiff_ξ := fun i ↦ (contDiff_mvPolynomial_eval (X.ξ i)).comp contDiff_fst
        contDiff_η := ((contDiff_mvPolynomial_eval X.f).comp contDiff_fst).mul contDiff_snd } :=
  by rfl

instance : Coe AffinePointVF PointVectorField := ⟨toPointVectorField⟩

@[simp]
theorem toPointVectorField_ξ (X : AffinePointVF) (i : Fin 4) (x : Fin 4 → ℝ) (u : ℝ) :
    (X : PointVectorField).ξ i x u = MvPolynomial.eval x (X.ξ i) := by rfl

@[simp]
theorem toPointVectorField_η (X : AffinePointVF) (x : Fin 4 → ℝ) (u : ℝ) :
    (X : PointVectorField).η x u = MvPolynomial.eval x X.f * u := by rfl

/-- Injectivity of the coercion `AffinePointVF → PointVectorField`. -/
theorem toPointVectorField_injective : Function.Injective toPointVectorField := by
  intro X Y h
  refine ext_eval (fun i x ↦ ?_) (fun x ↦ ?_)
  · exact congrFun (congrArg (fun V : PointVectorField ↦ V.ξ i x) h) 0
  · simpa using congrFun (congrArg (fun V : PointVectorField ↦ V.η x) h) 1

@[simp]
theorem toPointVectorField_zero : ((0 : AffinePointVF) : PointVectorField) = 0 := by
  ext <;> simp

@[simp]
theorem toPointVectorField_add (X Y : AffinePointVF) :
    ((X + Y : AffinePointVF) : PointVectorField) = (X : PointVectorField) + Y := by
  ext <;> simp [add_mul]

@[simp]
theorem toPointVectorField_neg (X : AffinePointVF) :
    ((-X : AffinePointVF) : PointVectorField) = -(X : PointVectorField) := by ext <;> simp

@[simp]
theorem toPointVectorField_sub (X Y : AffinePointVF) :
    ((X - Y : AffinePointVF) : PointVectorField) = (X : PointVectorField) - Y := by
  ext <;> simp [sub_mul]

@[simp]
theorem toPointVectorField_smul (c : ℝ) (X : AffinePointVF) :
    ((c • X : AffinePointVF) : PointVectorField) = c • (X : PointVectorField) := by
  ext <;> simp [mul_assoc]

private theorem hasFDerivAt_eval_fst (p : MvPolynomial (Fin 4) ℝ) (x : Fin 4 → ℝ) (u : ℝ) :
    HasFDerivAt (fun q : (Fin 4 → ℝ) × ℝ ↦ MvPolynomial.eval q.1 p)
      ((∑ j : Fin 4, MvPolynomial.eval x (MvPolynomial.pderiv j p) •
        (ContinuousLinearMap.proj j : (Fin 4 → ℝ) →L[ℝ] ℝ)).comp
        (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ)) (x, u) := by
  simpa [Function.comp_def] using
    (p.hasFDerivAt_eval x).comp (x, u) (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ).hasFDerivAt

private theorem hasFDerivAt_eval_mul_snd (p : MvPolynomial (Fin 4) ℝ) (x : Fin 4 → ℝ) (u : ℝ) :
    HasFDerivAt (fun q : (Fin 4 → ℝ) × ℝ ↦ MvPolynomial.eval q.1 p * q.2)
      (MvPolynomial.eval x p • ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) ℝ +
        u • ((∑ j : Fin 4, MvPolynomial.eval x (MvPolynomial.pderiv j p) •
          (ContinuousLinearMap.proj j : (Fin 4 → ℝ) →L[ℝ] ℝ)).comp
          (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ))) (x, u) :=
  (hasFDerivAt_eval_fst p x u).fun_mul (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) ℝ).hasFDerivAt

/-- The algebraic Lie bracket on `AffinePointVF` agrees with the `fderiv`-based Lie bracket on
`PointVectorField`. -/
@[simp]
theorem toPointVectorField_bracket (X Y : AffinePointVF) :
    ((⁅X, Y⁆ : AffinePointVF) : PointVectorField) =
      ⁅(X : PointVectorField), (Y : PointVectorField)⁆ := by
  refine PointVectorField.ext (funext fun i ↦ funext fun x ↦ funext fun u ↦ ?_)
    (funext fun x ↦ funext fun u ↦ ?_)
  · rw [PointVectorField.bracket_ξ_eq]
    simp only [toPointVectorField_ξ]
    rw [(hasFDerivAt_eval_fst (Y.ξ i) x u).fderiv, (hasFDerivAt_eval_fst (X.ξ i) x u).fderiv]
    simp [mul_comm]
  · rw [PointVectorField.bracket_η_eq]
    simp only [toPointVectorField_η]
    rw [(hasFDerivAt_eval_mul_snd Y.f x u).fderiv, (hasFDerivAt_eval_mul_snd X.f x u).fderiv]
    simp only [add_apply, FunLike.coe_smul, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', FunLike.coe_sum,
      ContinuousLinearMap.proj_apply, Pi.smul_apply, Finset.sum_apply, Function.comp_apply,
      PointVectorField.toFun_fst, PointVectorField.toFun_snd, toPointVectorField_ξ,
      toPointVectorField_η, smul_eq_mul, eval_bracket_f, Finset.sum_sub_distrib, sub_mul,
      Finset.sum_mul, Finset.mul_sum]
    have hcancel : ∀ a b c d : ℝ, a = c → (a + b) - (c + d) = b - d := by
      rintro a b c d rfl; ring
    rw [hcancel _ _ _ _ (by ring), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

instance : LieRing AffinePointVF where
  lie_add X Y Z := toPointVectorField_injective <| by
    rw [toPointVectorField_bracket, toPointVectorField_add, lie_add, toPointVectorField_add,
      toPointVectorField_bracket, toPointVectorField_bracket]
  add_lie X Y Z := toPointVectorField_injective <| by
    rw [toPointVectorField_bracket, toPointVectorField_add, add_lie, toPointVectorField_add,
      toPointVectorField_bracket, toPointVectorField_bracket]
  lie_self X := toPointVectorField_injective <| by
    rw [toPointVectorField_bracket, lie_self, toPointVectorField_zero]
  leibniz_lie X Y Z := toPointVectorField_injective <| by
    simp only [toPointVectorField_bracket, toPointVectorField_add]
    exact leibniz_lie (X : PointVectorField) (Y : PointVectorField) (Z : PointVectorField)

instance : LieAlgebra ℝ AffinePointVF where
  lie_smul c X Y := toPointVectorField_injective <| by
    rw [toPointVectorField_bracket, toPointVectorField_smul, lie_smul,
      toPointVectorField_smul, toPointVectorField_bracket]

/-- Canonical Lie algebra embedding `AffinePointVF →ₗ⁅ℝ⁆ PointVectorField`. -/
@[expose]
def toLieHom : AffinePointVF →ₗ⁅ℝ⁆ PointVectorField where
  toFun := toPointVectorField
  map_add' := toPointVectorField_add
  map_smul' := toPointVectorField_smul
  map_lie' := @toPointVectorField_bracket

theorem toLieHom_def : (toLieHom : AffinePointVF → PointVectorField) = toPointVectorField := by rfl

/-- Injectivity of `AffinePointVF.toLieHom`. -/
theorem toLieHom_injective : Function.Injective toLieHom := fun _ _ h ↦
  toPointVectorField_injective h

end AffinePointVF

end

end Papers.arxiv_1712_02117
