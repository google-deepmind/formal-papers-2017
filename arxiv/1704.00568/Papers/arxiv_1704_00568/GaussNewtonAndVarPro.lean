module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Kadu, Tristan van Leeuwen, K. Joost
   Batenburg, "A parametric level-set method for partially discrete tomography",
   arXiv:1704.00568 (v1), https://arxiv.org/abs/1704.00568, DOI:
   https://doi.org/10.1007/978-3-319-66272-5_11. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_1704_00568.HeavisideAndLevelSet

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Gauss–Newton Shape Derivatives and Variable Projection Reduction

This module formalizes the discretized parametric level-set least-squares objective, its exact
Jacobian, gradient, and positive-semidefinite Gauss–Newton Hessian, as well as the bi-level
separable Tikhonov objective, normal equations for the background subproblem, and variable
projection envelope gradient and second-order Schur-complement Hessian of Kadu, van Leeuwen, and
Batenburg (`arXiv:1704.00568v1`).

## Main declarations

- `plsResidual`, `plsSensitivityDiag`, `plsJacobian`, `plsGradient`, `plsGaussNewtonHessian`:
  the residual vector $\mathbf{r}(\boldsymbol{\alpha})$, diagonal sensitivity matrix
  $D_{\boldsymbol{\alpha}} = \mathrm{diag}((u_1 - \mathbf{u}_0) \odot
  h_\epsilon'(A\boldsymbol{\alpha}))$, Jacobian $J_{\mathbf{r}}(\boldsymbol{\alpha}) =
  W D_{\boldsymbol{\alpha}} A$, gradient $\nabla f(\boldsymbol{\alpha}) =
  A^T D_{\boldsymbol{\alpha}}^T W^T \mathbf{r}(\boldsymbol{\alpha})$, and Gauss–Newton Hessian
  $H_{GN}(f(\boldsymbol{\alpha})) = A^T D_{\boldsymbol{\alpha}}^T W^T W D_{\boldsymbol{\alpha}} A$.
- `hasFDerivAt_plsResidual`, `hasFDerivAt_plsHalfShapeObjective`,
  `posSemidef_plsGaussNewtonHessian`: Fréchet differentiability of the residual and objective,
  exact gradient verification, and positive semidefiniteness of $H_{GN}$.
- `bilevelObjective`, `backgroundForwardMatrix`, `backgroundTargetVec`,
  `bilevelObjective_sub_normalEq_expansion`, `optimalBackground`, `optimalBackground_isUniqueMin`:
  the separable bi-level objective $f(\boldsymbol{\alpha}, \mathbf{u}_0)$, Tikhonov normal
  equations, and closed-form unique global minimizer $\overline{\mathbf{u}}_0(\boldsymbol{\alpha})$.
- `reducedObjective`, `hasFDerivAt_reducedObjective_envelope`, `coordGrad`, `coordHessian`,
  `partialGradFst`, `partialGradSnd`, `partialHessFstFst`, `partialHessFstSnd`,
  `partialHessSndSnd`, `reducedHessianSchur`, `hasFDerivAt_coordGrad_reduced_eq_schur`,
  `coordHessian_reduced_eq_schur`, `coordHessian_reducedObjective_eq_schur`: the variable
  projection reduced objective $\overline{f}(\boldsymbol{\alpha}) =
  f(\boldsymbol{\alpha}, \overline{\mathbf{u}}_0(\boldsymbol{\alpha}))$, envelope gradient
  identity $\nabla \overline{f}(\boldsymbol{\alpha}) =
  \nabla_{\boldsymbol{\alpha}} f(\boldsymbol{\alpha}, \overline{\mathbf{u}}_0)$, and
  second-order Schur-complement Hessian reduction.

## Source correspondence

- Section 2 (`main.tex` lines 161–185, Equations `(3)`–`(4)`): discretized shape optimization
  objective, residual $\mathbf{r}(\boldsymbol{\alpha})$, diagonal sensitivity
  $D_{\boldsymbol{\alpha}}$, gradient $\nabla f(\boldsymbol{\alpha})$, Gauss–Newton Hessian
  $H_{GN}(f(\boldsymbol{\alpha}))$, and Gauss–Newton update.
- Section 3 (`main.tex` lines 254–277, Equations `(7)`–`(11)`): bi-level separable optimization
  problem, reduced objective $\overline{f}(\boldsymbol{\alpha})$, envelope gradient,
  Schur-complement Hessian, and alternating Gauss–Newton update.

## Formalization notes

- Equation `(3)` (`main.tex` line 163) omits the $\frac{1}{2}$ factor present in Equation `(7)`
  (`main.tex` line 258), whereas Equation `(4)` (`main.tex` line 170) states
  $\nabla f(\boldsymbol{\alpha}) =
  A^T D_{\boldsymbol{\alpha}}^T W^T \mathbf{r}(\boldsymbol{\alpha})$,
  which is the exact gradient of $\frac{1}{2} \|\mathbf{r}(\boldsymbol{\alpha})\|_2^2$ (the
  unscaled squared norm has gradient
  $2 A^T D_{\boldsymbol{\alpha}}^T W^T \mathbf{r}(\boldsymbol{\alpha})$).
- Equation `(9)` (`main.tex` line 268) writes the rightmost block of the Schur complement as
  $\nabla^2_{\boldsymbol{\alpha},\mathbf{u}_0} f$ rather than its transpose
  $\nabla^2_{\mathbf{u}_0,\boldsymbol{\alpha}} f =
  (\nabla^2_{\boldsymbol{\alpha},\mathbf{u}_0} f)^T$.
-/

open Filter Matrix Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_1704_00568

public section

/-! ### 1. Discretized Shape Residual, Gradient, and Gauss–Newton Hessian -/

/-- Level-set residual vector
$\mathbf{r}(\boldsymbol{\alpha}) = W[(u_1 - \mathbf{u}_0) \odot h_\epsilon(A\boldsymbol{\alpha})] -
(\mathbf{p} - W\mathbf{u}_0)$ (`main.tex` line 178). -/
def plsResidual {m n n' : Type*} [Fintype n] [Fintype n']
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (h : ℝ → ℝ) (u₀ : n → ℝ) (u₁ : ℝ)
    (p : m → ℝ) (α : n' → ℝ) : m → ℝ :=
  W *ᵥ (fun i ↦ (u₁ - u₀ i) * h ((A *ᵥ α) i)) - (p - W *ᵥ u₀)

/-- Definitional unfolding of `plsResidual`. -/
theorem plsResidual_def {m n n' : Type*} [Fintype n] [Fintype n']
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (h : ℝ → ℝ) (u₀ : n → ℝ) (u₁ : ℝ)
    (p : m → ℝ) (α : n' → ℝ) :
    plsResidual W A h u₀ u₁ p α =
      W *ᵥ (fun i ↦ (u₁ - u₀ i) * h ((A *ᵥ α) i)) - (p - W *ᵥ u₀) := by rfl

/-- Entrywise algebraic splitting $(1 - h((A\boldsymbol{\alpha})_i)) u_{0,i} +
h((A\boldsymbol{\alpha})_i) u_1 = u_{0,i} + (u_1 - u_{0,i}) h((A\boldsymbol{\alpha})_i)$. -/
theorem discretizedPlsField_eq_add {n n' : Type*} [Fintype n'] (h : ℝ → ℝ)
    (A : Matrix n n' ℝ) (α : n' → ℝ) (u₀ : n → ℝ) (u₁ : ℝ) (i : n) :
    discretizedPlsField h A α u₀ u₁ i = u₀ i + (u₁ - u₀ i) * h ((A *ᵥ α) i) := by
  simp only [discretizedPlsField_apply]
  ring

/-- Equivalence between the full model residual $W \mathbf{u}(\boldsymbol{\alpha}, \mathbf{u}_0) -
\mathbf{p}$ and `plsResidual`. -/
theorem mulVec_discretizedPlsField_sub_eq_plsResidual {m n n' : Type*} [Fintype n] [Fintype n']
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (h : ℝ → ℝ) (u₀ : n → ℝ) (u₁ : ℝ)
    (p : m → ℝ) (α : n' → ℝ) :
    W *ᵥ discretizedPlsField h A α u₀ u₁ - p = plsResidual W A h u₀ u₁ p α := by
  have hfield : discretizedPlsField h A α u₀ u₁ =
      u₀ + fun i ↦ (u₁ - u₀ i) * h ((A *ᵥ α) i) := by
    ext i
    exact discretizedPlsField_eq_add h A α u₀ u₁ i
  rw [plsResidual_def, hfield, mulVec_add]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- Diagonal sensitivity matrix
$D_{\boldsymbol{\alpha}} = \mathrm{diag}((u_1 - \mathbf{u}_0) \odot
h_\epsilon'(A\boldsymbol{\alpha}))$ (`main.tex` line 177). -/
def plsSensitivityDiag {n n' : Type*} [Fintype n'] [DecidableEq n]
    (A : Matrix n n' ℝ) (h' : ℝ → ℝ) (u₀ : n → ℝ) (u₁ : ℝ) (α : n' → ℝ) : Matrix n n ℝ :=
  Matrix.diagonal (fun i ↦ (u₁ - u₀ i) * h' ((A *ᵥ α) i))

/-- Definitional unfolding of `plsSensitivityDiag`. -/
theorem plsSensitivityDiag_def {n n' : Type*} [Fintype n'] [DecidableEq n]
    (A : Matrix n n' ℝ) (h' : ℝ → ℝ) (u₀ : n → ℝ) (u₁ : ℝ) (α : n' → ℝ) :
    plsSensitivityDiag A h' u₀ u₁ α =
      Matrix.diagonal (fun i ↦ (u₁ - u₀ i) * h' ((A *ᵥ α) i)) := by rfl

/-- Jacobian matrix $J_{\mathbf{r}}(\boldsymbol{\alpha}) = W D_{\boldsymbol{\alpha}} A$
of the level-set residual $\mathbf{r}(\boldsymbol{\alpha})$. -/
def plsJacobian {m n n' : Type*} [Fintype n] [Fintype n'] [DecidableEq n]
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (h' : ℝ → ℝ) (u₀ : n → ℝ) (u₁ : ℝ)
    (α : n' → ℝ) : Matrix m n' ℝ :=
  W * plsSensitivityDiag A h' u₀ u₁ α * A

/-- Definitional unfolding of `plsJacobian`. -/
theorem plsJacobian_def {m n n' : Type*} [Fintype n] [Fintype n'] [DecidableEq n]
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (h' : ℝ → ℝ) (u₀ : n → ℝ) (u₁ : ℝ)
    (α : n' → ℝ) :
    plsJacobian W A h' u₀ u₁ α = W * plsSensitivityDiag A h' u₀ u₁ α * A := by rfl

/-- Gradient vector $\nabla f(\boldsymbol{\alpha}) = A^T D_{\boldsymbol{\alpha}}^T W^T
\mathbf{r}(\boldsymbol{\alpha})$ (Equation `(4)`). -/
def plsGradient {m n n' : Type*} [Fintype m] [Fintype n] [Fintype n'] [DecidableEq n]
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (h h' : ℝ → ℝ) (u₀ : n → ℝ) (u₁ : ℝ)
    (p : m → ℝ) (α : n' → ℝ) : n' → ℝ :=
  (Aᵀ * (plsSensitivityDiag A h' u₀ u₁ α)ᵀ * Wᵀ) *ᵥ plsResidual W A h u₀ u₁ p α

/-- Definitional unfolding of `plsGradient`. -/
theorem plsGradient_def {m n n' : Type*} [Fintype m] [Fintype n] [Fintype n'] [DecidableEq n]
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (h h' : ℝ → ℝ) (u₀ : n → ℝ) (u₁ : ℝ)
    (p : m → ℝ) (α : n' → ℝ) :
    plsGradient W A h h' u₀ u₁ p α =
      (Aᵀ * (plsSensitivityDiag A h' u₀ u₁ α)ᵀ * Wᵀ) *ᵥ plsResidual W A h u₀ u₁ p α := by rfl

/-- Gauss–Newton Hessian approximation
$H_{GN}(f(\boldsymbol{\alpha})) = A^T D_{\boldsymbol{\alpha}}^T W^T W D_{\boldsymbol{\alpha}} A$
(Equation `(4)`). -/
def plsGaussNewtonHessian {m n n' : Type*} [Fintype m] [Fintype n] [Fintype n']
    [DecidableEq n] (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (h' : ℝ → ℝ) (u₀ : n → ℝ)
    (u₁ : ℝ) (α : n' → ℝ) : Matrix n' n' ℝ :=
  Aᵀ * (plsSensitivityDiag A h' u₀ u₁ α)ᵀ * Wᵀ * W * plsSensitivityDiag A h' u₀ u₁ α * A

/-- Definitional unfolding of `plsGaussNewtonHessian`. -/
theorem plsGaussNewtonHessian_def {m n n' : Type*} [Fintype m] [Fintype n] [Fintype n']
    [DecidableEq n] (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (h' : ℝ → ℝ) (u₀ : n → ℝ)
    (u₁ : ℝ) (α : n' → ℝ) :
    plsGaussNewtonHessian W A h' u₀ u₁ α =
      Aᵀ * (plsSensitivityDiag A h' u₀ u₁ α)ᵀ * Wᵀ * W * plsSensitivityDiag A h' u₀ u₁ α * A := by
  rfl

/-- Factorization of `plsGaussNewtonHessian` as $J_{\mathbf{r}}(\boldsymbol{\alpha})^T
J_{\mathbf{r}}(\boldsymbol{\alpha})$. -/
theorem plsGaussNewtonHessian_eq_jacobian_transpose_mul {m n n' : Type*} [Fintype m]
    [Fintype n] [Fintype n'] [DecidableEq n]
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (h' : ℝ → ℝ) (u₀ : n → ℝ) (u₁ : ℝ)
    (α : n' → ℝ) :
    plsGaussNewtonHessian W A h' u₀ u₁ α =
      (plsJacobian W A h' u₀ u₁ α)ᵀ * plsJacobian W A h' u₀ u₁ α := by
  simp only [plsGaussNewtonHessian_def, plsJacobian_def, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Symmetry of the Gauss–Newton Hessian $H_{GN}(f(\boldsymbol{\alpha}))^T =
H_{GN}(f(\boldsymbol{\alpha}))$. -/
theorem transpose_plsGaussNewtonHessian {m n n' : Type*} [Fintype m] [Fintype n]
    [Fintype n'] [DecidableEq n]
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (h' : ℝ → ℝ) (u₀ : n → ℝ) (u₁ : ℝ)
    (α : n' → ℝ) :
    (plsGaussNewtonHessian W A h' u₀ u₁ α)ᵀ = plsGaussNewtonHessian W A h' u₀ u₁ α := by
  rw [plsGaussNewtonHessian_eq_jacobian_transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Positive semidefiniteness of the Gauss–Newton Hessian
$H_{GN}(f(\boldsymbol{\alpha})) \succeq 0$. -/
theorem posSemidef_plsGaussNewtonHessian {m n n' : Type*} [Fintype m] [Fintype n]
    [Fintype n'] [DecidableEq n]
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (h' : ℝ → ℝ) (u₀ : n → ℝ) (u₁ : ℝ)
    (α : n' → ℝ) :
    (plsGaussNewtonHessian W A h' u₀ u₁ α).PosSemidef := by
  rw [plsGaussNewtonHessian_eq_jacobian_transpose_mul]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self (plsJacobian W A h' u₀ u₁ α)

/-- Unscaled squared-residual shape objective $f_{\mathrm{sq}}(\boldsymbol{\alpha}) =
\|\mathbf{r}(\boldsymbol{\alpha})\|_2^2$ (Equation `(3)`). -/
def plsShapeObjective {m n n' : Type*} [Fintype m] [Fintype n] [Fintype n']
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (h : ℝ → ℝ) (u₀ : n → ℝ) (u₁ : ℝ)
    (p : m → ℝ) (α : n' → ℝ) : ℝ :=
  ∑ i : m, (plsResidual W A h u₀ u₁ p α i) ^ 2

/-- Definitional unfolding of `plsShapeObjective`. -/
theorem plsShapeObjective_def {m n n' : Type*} [Fintype m] [Fintype n] [Fintype n']
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (h : ℝ → ℝ) (u₀ : n → ℝ) (u₁ : ℝ)
    (p : m → ℝ) (α : n' → ℝ) :
    plsShapeObjective W A h u₀ u₁ p α = ∑ i : m, (plsResidual W A h u₀ u₁ p α i) ^ 2 := by rfl

/-- Half-scaled squared-residual shape objective $f_{\mathrm{half}}(\boldsymbol{\alpha}) =
\frac{1}{2} \|\mathbf{r}(\boldsymbol{\alpha})\|_2^2$. -/
noncomputable def plsHalfShapeObjective {m n n' : Type*} [Fintype m] [Fintype n] [Fintype n']
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (h : ℝ → ℝ) (u₀ : n → ℝ) (u₁ : ℝ)
    (p : m → ℝ) (α : n' → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : m, (plsResidual W A h u₀ u₁ p α i) ^ 2

/-- Definitional unfolding of `plsHalfShapeObjective`. -/
theorem plsHalfShapeObjective_def {m n n' : Type*} [Fintype m] [Fintype n] [Fintype n']
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (h : ℝ → ℝ) (u₀ : n → ℝ) (u₁ : ℝ)
    (p : m → ℝ) (α : n' → ℝ) :
    plsHalfShapeObjective W A h u₀ u₁ p α =
      (1 / 2 : ℝ) * ∑ i : m, (plsResidual W A h u₀ u₁ p α i) ^ 2 := by rfl

/-- Fréchet differentiability of the residual $\mathbf{r}(\boldsymbol{\alpha})$ with Jacobian
$J_{\mathbf{r}}(\boldsymbol{\alpha}) = W D_{\boldsymbol{\alpha}} A$. -/
theorem hasFDerivAt_plsResidual {m n n' : Type*} [Finite m] [Fintype n] [Fintype n']
    [DecidableEq n] (W : Matrix m n ℝ) (A : Matrix n n' ℝ) {h h' : ℝ → ℝ}
    (hh : ∀ t : ℝ, HasDerivAt h (h' t) t) (u₀ : n → ℝ) (u₁ : ℝ) (p : m → ℝ)
    (α : n' → ℝ) :
    HasFDerivAt (plsResidual W A h u₀ u₁ p)
      (Matrix.mulVecLin (plsJacobian W A h' u₀ u₁ α)).toContinuousLinearMap α := by
  let _ : Fintype m := Fintype.ofFinite m
  let linA : (n' → ℝ) →L[ℝ] (n → ℝ) := (Matrix.mulVecLin A).toContinuousLinearMap
  let linW : (n → ℝ) →L[ℝ] (m → ℝ) := (Matrix.mulVecLin W).toContinuousLinearMap
  have hlinA : HasFDerivAt (fun β : n' → ℝ ↦ A *ᵥ β) linA α := linA.hasFDerivAt
  have hcomp : HasFDerivAt (fun β : n' → ℝ ↦ fun i : n ↦ (u₁ - u₀ i) * h ((A *ᵥ β) i))
      (ContinuousLinearMap.pi fun i : n ↦
        ((u₁ - u₀ i) * h' ((A *ᵥ α) i)) •
          ((ContinuousLinearMap.proj i).comp linA)) α := by
    rw [hasFDerivAt_pi]
    intro i
    have hrow : HasFDerivAt (fun β : n' → ℝ ↦ (A *ᵥ β) i)
        ((ContinuousLinearMap.proj i).comp linA) α :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).hasFDerivAt.comp α hlinA
    refine (((hh ((A *ᵥ α) i)).comp_hasFDerivAt α hrow).const_mul (u₁ - u₀ i)).congr_fderiv ?_
    ext v
    simp [mul_assoc]
  have hfull : HasFDerivAt (plsResidual W A h u₀ u₁ p)
      (linW.comp (ContinuousLinearMap.pi fun i : n ↦
        ((u₁ - u₀ i) * h' ((A *ᵥ α) i)) •
          ((ContinuousLinearMap.proj i).comp linA))) α :=
    (linW.hasFDerivAt.comp α hcomp).sub_const (p - W *ᵥ u₀)
  refine hfull.congr_fderiv ?_
  ext v j
  simp only [linW, linA, plsJacobian_def, plsSensitivityDiag_def,
    LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ← mulVec_mulVec]
  congr 1
  ext i
  simp [Matrix.mulVec_diagonal]

/-- Exact Fréchet derivative of `plsHalfShapeObjective`:
$D f_{\mathrm{half}}(\boldsymbol{\alpha})(v) = \nabla f(\boldsymbol{\alpha}) \cdot v$
with $\nabla f(\boldsymbol{\alpha}) =
A^T D_{\boldsymbol{\alpha}}^T W^T \mathbf{r}(\boldsymbol{\alpha})$
(Equation `(4)`). -/
theorem hasFDerivAt_plsHalfShapeObjective {m n n' : Type*} [Fintype m] [Fintype n] [Fintype n']
    [DecidableEq n] (W : Matrix m n ℝ) (A : Matrix n n' ℝ) {h h' : ℝ → ℝ}
    (hh : ∀ t : ℝ, HasDerivAt h (h' t) t) (u₀ : n → ℝ) (u₁ : ℝ) (p : m → ℝ)
    (α : n' → ℝ) :
    HasFDerivAt (plsHalfShapeObjective W A h u₀ u₁ p)
      (∑ j : n', (plsGradient W A h h' u₀ u₁ p α j) •
        (ContinuousLinearMap.proj (R := ℝ) (ι := n') (φ := fun _ : n' ↦ ℝ) j)) α := by
  have hr := hasFDerivAt_plsResidual W A hh u₀ u₁ p α
  have hsum : HasFDerivAt (fun β : n' → ℝ ↦ ∑ i : m, (plsResidual W A h u₀ u₁ p β i) ^ 2)
      (∑ i : m, (2 * plsResidual W A h u₀ u₁ p α i) •
        ((ContinuousLinearMap.proj (R := ℝ) (ι := m) (φ := fun _ : m ↦ ℝ) i).comp
          (Matrix.mulVecLin (plsJacobian W A h' u₀ u₁ α)).toContinuousLinearMap)) α := by
    refine HasFDerivAt.fun_sum (𝕜 := ℝ) (E := n' → ℝ) (F := ℝ) (u := (Finset.univ : Finset m))
      (A := fun (i : m) (β : n' → ℝ) ↦ (plsResidual W A h u₀ u₁ p β i) ^ 2) fun i _ ↦ ?_
    have hproj := (ContinuousLinearMap.proj (R := ℝ) (ι := m) (φ := fun _ : m ↦ ℝ) i).hasFDerivAt
      (x := plsResidual W A h u₀ u₁ p α)
    have hri : HasFDerivAt (fun β : n' → ℝ ↦ plsResidual W A h u₀ u₁ p β i)
        ((ContinuousLinearMap.proj (R := ℝ) (ι := m) (φ := fun _ : m ↦ ℝ) i).comp
          (Matrix.mulVecLin (plsJacobian W A h' u₀ u₁ α)).toContinuousLinearMap) α :=
      hproj.comp α hr
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * plsResidual W A h u₀ u₁ p α i)
        (plsResidual W A h u₀ u₁ p α i) := by
      simpa using (hasDerivAt_pow 2 (plsResidual W A h u₀ u₁ p α i))
    exact hsq.comp_hasFDerivAt α hri
  have hhalf : HasFDerivAt (plsHalfShapeObjective W A h u₀ u₁ p)
      ((1 / 2 : ℝ) • ∑ i : m, (2 * plsResidual W A h u₀ u₁ p α i) •
        ((ContinuousLinearMap.proj (R := ℝ) (ι := m) (φ := fun _ : m ↦ ℝ) i).comp
          (Matrix.mulVecLin (plsJacobian W A h' u₀ u₁ α)).toContinuousLinearMap)) α :=
    hsum.const_smul (1 / 2 : ℝ)
  refine hhalf.congr_fderiv ?_
  ext v
  have hdot : (plsGradient W A h h' u₀ u₁ p α) ⬝ᵥ v =
      plsResidual W A h u₀ u₁ p α ⬝ᵥ
        ((plsJacobian W A h' u₀ u₁ α) *ᵥ v) := by
    rw [plsGradient_def, plsJacobian_def]
    symm
    rw [dotProduct_mulVec]
    congr 1
    rw [← Matrix.mulVec_transpose, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  simp only [FunLike.coe_smul, FunLike.coe_sum, ContinuousLinearMap.coe_comp,
    Pi.smul_apply, Finset.sum_apply, Function.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, smul_eq_mul]
  change (1 / 2 : ℝ) * ∑ i : m,
      (2 * plsResidual W A h u₀ u₁ p α i) * ((plsJacobian W A h' u₀ u₁ α) *ᵥ v) i =
    (plsGradient W A h h' u₀ u₁ p α) ⬝ᵥ v
  rw [hdot, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Gauss–Newton parameter update step (unnumbered display at `main.tex` line 182):
$\boldsymbol{\alpha}^{(k+1)} = \boldsymbol{\alpha}^{(k)} - \mu^{(k)}
(H_{GN}(\boldsymbol{\alpha}^{(k)}))^{-1} \nabla f(\boldsymbol{\alpha}^{(k)})$. -/
noncomputable def gaussNewtonAlphaUpdate {m n n' : Type*} [Fintype m] [Fintype n] [Fintype n']
    [DecidableEq n] [DecidableEq n']
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (h h' : ℝ → ℝ) (u₀ : n → ℝ) (u₁ : ℝ)
    (p : m → ℝ) (stepSize : ℝ) (α : n' → ℝ) : n' → ℝ :=
  α - stepSize •
    ((plsGaussNewtonHessian W A h' u₀ u₁ α)⁻¹ *ᵥ plsGradient W A h h' u₀ u₁ p α)

/-- Definitional unfolding of `gaussNewtonAlphaUpdate`. -/
theorem gaussNewtonAlphaUpdate_def {m n n' : Type*} [Fintype m] [Fintype n] [Fintype n']
    [DecidableEq n] [DecidableEq n']
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (h h' : ℝ → ℝ) (u₀ : n → ℝ) (u₁ : ℝ)
    (p : m → ℝ) (stepSize : ℝ) (α : n' → ℝ) :
    gaussNewtonAlphaUpdate W A h h' u₀ u₁ p stepSize α =
      α - stepSize •
        ((plsGaussNewtonHessian W A h' u₀ u₁ α)⁻¹ *ᵥ plsGradient W A h h' u₀ u₁ p α) := by rfl

/-! ### 2. Bi-Level Separable Objective, Tikhonov Normal Equations, and Variable Projection -/

/-- Bi-level separable objective functional (Equation `(7)`):
$f(\boldsymbol{\alpha}, \mathbf{u}_0) = \frac{1}{2} \|W[(1 - h(A\boldsymbol{\alpha})) \odot
\mathbf{u}_0 + h(A\boldsymbol{\alpha}) u_1] - \mathbf{p}\|_2^2 +
\frac{\lambda}{2} \|L \mathbf{u}_0\|_2^2$. -/
noncomputable def bilevelObjective {m n n' k : Type*} [Fintype m] [Fintype n] [Fintype n']
    [Fintype k] (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (L : Matrix k n ℝ) (h : ℝ → ℝ)
    (u₁ : ℝ) (p : m → ℝ) (lam : ℝ) (α : n' → ℝ) (u₀ : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : m, ((W *ᵥ discretizedPlsField h A α u₀ u₁ - p) i) ^ 2 +
    (lam / 2 : ℝ) * ∑ l : k, ((L *ᵥ u₀) l) ^ 2

/-- Definitional unfolding of `bilevelObjective`. -/
theorem bilevelObjective_def {m n n' k : Type*} [Fintype m] [Fintype n] [Fintype n'] [Fintype k]
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (L : Matrix k n ℝ) (h : ℝ → ℝ) (u₁ : ℝ)
    (p : m → ℝ) (lam : ℝ) (α : n' → ℝ) (u₀ : n → ℝ) :
    bilevelObjective W A L h u₁ p lam α u₀ =
      (1 / 2 : ℝ) * ∑ i : m, ((W *ᵥ discretizedPlsField h A α u₀ u₁ - p) i) ^ 2 +
        (lam / 2 : ℝ) * ∑ l : k, ((L *ᵥ u₀) l) ^ 2 := by rfl

/-- Background forward operator $M(\boldsymbol{\alpha}) = W \mathrm{diag}(1 -
h(A\boldsymbol{\alpha}))$ for fixed level-set weights $\boldsymbol{\alpha}$. -/
def backgroundForwardMatrix {m n n' : Type*} [Fintype n] [Fintype n'] [DecidableEq n]
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (h : ℝ → ℝ) (α : n' → ℝ) : Matrix m n ℝ :=
  W * Matrix.diagonal (fun i ↦ 1 - h ((A *ᵥ α) i))

/-- Definitional unfolding of `backgroundForwardMatrix`. -/
theorem backgroundForwardMatrix_def {m n n' : Type*} [Fintype n] [Fintype n'] [DecidableEq n]
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (h : ℝ → ℝ) (α : n' → ℝ) :
    backgroundForwardMatrix W A h α =
      W * Matrix.diagonal (fun i ↦ 1 - h ((A *ᵥ α) i)) := by rfl

/-- Shifted data target $\mathbf{b}(\boldsymbol{\alpha}) = \mathbf{p} -
u_1 W h(A\boldsymbol{\alpha})$ for the background subproblem. -/
def backgroundTargetVec {m n n' : Type*} [Fintype n] [Fintype n']
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (h : ℝ → ℝ) (u₁ : ℝ) (p : m → ℝ)
    (α : n' → ℝ) : m → ℝ :=
  p - u₁ • (W *ᵥ fun i ↦ h ((A *ᵥ α) i))

/-- Definitional unfolding of `backgroundTargetVec`. -/
theorem backgroundTargetVec_def {m n n' : Type*} [Fintype n] [Fintype n']
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (h : ℝ → ℝ) (u₁ : ℝ) (p : m → ℝ)
    (α : n' → ℝ) :
    backgroundTargetVec W A h u₁ p α = p - u₁ • (W *ᵥ fun i ↦ h ((A *ᵥ α) i)) := by rfl

/-- Reformulation of `bilevelObjective` as a standard Tikhonov least-squares problem in
$\mathbf{u}_0$:
$f(\boldsymbol{\alpha}, \mathbf{u}_0) = \frac{1}{2} \|M(\boldsymbol{\alpha}) \mathbf{u}_0 -
\mathbf{b}(\boldsymbol{\alpha})\|_2^2 + \frac{\lambda}{2} \|L \mathbf{u}_0\|_2^2$. -/
theorem bilevelObjective_eq_tikhonov {m n n' k : Type*} [Fintype m] [Fintype n] [Fintype n']
    [Fintype k] [DecidableEq n]
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (L : Matrix k n ℝ) (h : ℝ → ℝ) (u₁ : ℝ)
    (p : m → ℝ) (lam : ℝ) (α : n' → ℝ) (u₀ : n → ℝ) :
    bilevelObjective W A L h u₁ p lam α u₀ =
      (1 / 2 : ℝ) * ∑ i : m,
        ((backgroundForwardMatrix W A h α *ᵥ u₀ - backgroundTargetVec W A h u₁ p α) i) ^ 2 +
        (lam / 2 : ℝ) * ∑ l : k, ((L *ᵥ u₀) l) ^ 2 := by
  have hres : W *ᵥ discretizedPlsField h A α u₀ u₁ - p =
      backgroundForwardMatrix W A h α *ᵥ u₀ - backgroundTargetVec W A h u₁ p α := by
    have hsplit : discretizedPlsField h A α u₀ u₁ =
        (Matrix.diagonal (fun i ↦ 1 - h ((A *ᵥ α) i)) *ᵥ u₀) +
          u₁ • (fun i ↦ h ((A *ᵥ α) i)) := by
      ext i
      simp only [discretizedPlsField_apply, mulVec_diagonal, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    rw [hsplit, mulVec_add, mulVec_smul, backgroundForwardMatrix_def, backgroundTargetVec_def,
      ← mulVec_mulVec]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [bilevelObjective_def, hres]

/-- Exact quadratic expansion of $\mathbf{u}_0 \mapsto f(\boldsymbol{\alpha}, \mathbf{u}_0)$
around any solution $\overline{\mathbf{u}}_0$ of the Tikhonov normal equations
$(M(\boldsymbol{\alpha})^T M(\boldsymbol{\alpha}) + \lambda L^T L)\overline{\mathbf{u}}_0 =
M(\boldsymbol{\alpha})^T \mathbf{b}(\boldsymbol{\alpha})$. -/
theorem bilevelObjective_sub_normalEq_expansion {m n n' k : Type*} [Fintype m] [Fintype n]
    [Fintype n'] [Fintype k] [DecidableEq n]
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (L : Matrix k n ℝ) (h : ℝ → ℝ) (u₁ : ℝ)
    (p : m → ℝ) (lam : ℝ) (α : n' → ℝ) {u₀Bar : n → ℝ}
    (hnorm : ((backgroundForwardMatrix W A h α)ᵀ * backgroundForwardMatrix W A h α +
        lam • (Lᵀ * L)) *ᵥ u₀Bar =
      (backgroundForwardMatrix W A h α)ᵀ *ᵥ backgroundTargetVec W A h u₁ p α)
    (u₀ : n → ℝ) :
    bilevelObjective W A L h u₁ p lam α u₀ - bilevelObjective W A L h u₁ p lam α u₀Bar =
      (1 / 2 : ℝ) * ∑ i : m, ((backgroundForwardMatrix W A h α *ᵥ (u₀ - u₀Bar)) i) ^ 2 +
        (lam / 2 : ℝ) * ∑ l : k, ((L *ᵥ (u₀ - u₀Bar)) l) ^ 2 := by
  let M := backgroundForwardMatrix W A h α
  let b := backgroundTargetVec W A h u₁ p α
  let d := u₀ - u₀Bar
  have hu₀ : u₀ = u₀Bar + d := by
    ext j
    simp [d]
  have hcross : (M *ᵥ u₀Bar - b) ⬝ᵥ (M *ᵥ d) + lam * ((L *ᵥ u₀Bar) ⬝ᵥ (L *ᵥ d)) = 0 := by
    have h1 : (M *ᵥ u₀Bar - b) ⬝ᵥ (M *ᵥ d) = ((Mᵀ * M) *ᵥ u₀Bar - Mᵀ *ᵥ b) ⬝ᵥ d := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_sub, mulVec_mulVec]
    have h2 : lam * ((L *ᵥ u₀Bar) ⬝ᵥ (L *ᵥ d)) = ((lam • (Lᵀ * L)) *ᵥ u₀Bar) ⬝ᵥ d := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, smul_mulVec, smul_dotProduct,
        smul_eq_mul]
    rw [h1, h2, ← add_dotProduct]
    have hvec : (Mᵀ * M) *ᵥ u₀Bar - Mᵀ *ᵥ b + (lam • (Lᵀ * L)) *ᵥ u₀Bar = 0 := by
      have hsum : (Mᵀ * M) *ᵥ u₀Bar + (lam • (Lᵀ * L)) *ᵥ u₀Bar = Mᵀ *ᵥ b := by
        simpa only [add_mulVec] using hnorm
      ext j
      have hj := congrFun hsum j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hj ⊢
      linarith
    rw [hvec, zero_dotProduct]
  rw [bilevelObjective_eq_tikhonov, bilevelObjective_eq_tikhonov]
  have hM : M *ᵥ u₀ - b = (M *ᵥ u₀Bar - b) + M *ᵥ d := by
    rw [hu₀, mulVec_add]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hL : L *ᵥ u₀ = L *ᵥ u₀Bar + L *ᵥ d := by
    rw [hu₀, mulVec_add]
  change (1 / 2 : ℝ) * ∑ i : m, ((M *ᵥ u₀ - b) i) ^ 2 +
      (lam / 2 : ℝ) * ∑ l : k, ((L *ᵥ u₀) l) ^ 2 -
      ((1 / 2 : ℝ) * ∑ i : m, ((M *ᵥ u₀Bar - b) i) ^ 2 +
        (lam / 2 : ℝ) * ∑ l : k, ((L *ᵥ u₀Bar) l) ^ 2) =
    (1 / 2 : ℝ) * ∑ i : m, ((M *ᵥ d) i) ^ 2 +
      (lam / 2 : ℝ) * ∑ l : k, ((L *ᵥ d) l) ^ 2
  rw [hM, hL]
  have hsumM : ∑ i : m, (((M *ᵥ u₀Bar - b) + M *ᵥ d) i) ^ 2 -
      ∑ i : m, ((M *ᵥ u₀Bar - b) i) ^ 2 =
      ∑ i : m, ((M *ᵥ d) i) ^ 2 + 2 * ((M *ᵥ u₀Bar - b) ⬝ᵥ (M *ᵥ d)) := by
    rw [← Finset.sum_sub_distrib, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply]
    ring
  have hsumL : ∑ l : k, ((L *ᵥ u₀Bar + L *ᵥ d) l) ^ 2 -
      ∑ l : k, ((L *ᵥ u₀Bar) l) ^ 2 =
      ∑ l : k, ((L *ᵥ d) l) ^ 2 + 2 * ((L *ᵥ u₀Bar) ⬝ᵥ (L *ᵥ d)) := by
    rw [← Finset.sum_sub_distrib, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Pi.add_apply]
    ring
  linear_combination (1 / 2 : ℝ) * hsumM + (lam / 2 : ℝ) * hsumL + hcross

/-- Global optimality in $\mathbf{u}_0$ for any normal-equation solution when $\lambda \ge 0$. -/
theorem isGlobalMin_bilevelObjective_u0_of_normalEq {m n n' k : Type*} [Fintype m] [Fintype n]
    [Fintype n'] [Fintype k] [DecidableEq n]
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (L : Matrix k n ℝ) (h : ℝ → ℝ) (u₁ : ℝ)
    (p : m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (α : n' → ℝ) {u₀Bar : n → ℝ}
    (hnorm : ((backgroundForwardMatrix W A h α)ᵀ * backgroundForwardMatrix W A h α +
        lam • (Lᵀ * L)) *ᵥ u₀Bar =
      (backgroundForwardMatrix W A h α)ᵀ *ᵥ backgroundTargetVec W A h u₁ p α)
    (u₀ : n → ℝ) :
    bilevelObjective W A L h u₁ p lam α u₀Bar ≤ bilevelObjective W A L h u₁ p lam α u₀ := by
  have hexp := bilevelObjective_sub_normalEq_expansion W A L h u₁ p lam α hnorm u₀
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ∑ i : m,
      ((backgroundForwardMatrix W A h α *ᵥ (u₀ - u₀Bar)) i) ^ 2 +
      (lam / 2 : ℝ) * ∑ l : k, ((L *ᵥ (u₀ - u₀Bar)) l) ^ 2 := by
    refine add_nonneg ?_ ?_
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · exact mul_nonneg (div_nonneg hlam (by norm_num)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Closed-form background reconstruction operator
$\overline{\mathbf{u}}_0(\boldsymbol{\alpha}) =
(M(\boldsymbol{\alpha})^T M(\boldsymbol{\alpha}) + \lambda L^T L)^{-1}
M(\boldsymbol{\alpha})^T \mathbf{b}(\boldsymbol{\alpha})$
(Equation `(10)`). -/
noncomputable def optimalBackground {m n n' k : Type*} [Fintype m] [Fintype n] [Fintype n']
    [Fintype k] [DecidableEq n]
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (L : Matrix k n ℝ) (h : ℝ → ℝ) (u₁ : ℝ)
    (p : m → ℝ) (lam : ℝ) (α : n' → ℝ) : n → ℝ :=
  let M := backgroundForwardMatrix W A h α
  let b := backgroundTargetVec W A h u₁ p α
  ((Mᵀ * M + lam • (Lᵀ * L))⁻¹) *ᵥ (Mᵀ *ᵥ b)

/-- Definitional unfolding of `optimalBackground`. -/
theorem optimalBackground_def {m n n' k : Type*} [Fintype m] [Fintype n] [Fintype n']
    [Fintype k] [DecidableEq n]
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (L : Matrix k n ℝ) (h : ℝ → ℝ) (u₁ : ℝ)
    (p : m → ℝ) (lam : ℝ) (α : n' → ℝ) :
    optimalBackground W A L h u₁ p lam α =
      let M := backgroundForwardMatrix W A h α
      let b := backgroundTargetVec W A h u₁ p α
      ((Mᵀ * M + lam • (Lᵀ * L))⁻¹) *ᵥ (Mᵀ *ᵥ b) := by rfl

/-- When $M(\boldsymbol{\alpha})^T M(\boldsymbol{\alpha}) + \lambda L^T L$ is positive definite
and $\lambda \ge 0$, `optimalBackground` satisfies the normal equations and is the unique global
minimizer of $\mathbf{u}_0 \mapsto f(\boldsymbol{\alpha}, \mathbf{u}_0)$. -/
theorem optimalBackground_isUniqueMin {m n n' k : Type*} [Fintype m] [Fintype n] [Fintype n']
    [Fintype k] [DecidableEq n]
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (L : Matrix k n ℝ) (h : ℝ → ℝ) (u₁ : ℝ)
    (p : m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (α : n' → ℝ)
    (hpd : ((backgroundForwardMatrix W A h α)ᵀ * backgroundForwardMatrix W A h α +
      lam • (Lᵀ * L)).PosDef) :
    let u₀Bar := optimalBackground W A L h u₁ p lam α
    (∀ u₀ : n → ℝ,
      bilevelObjective W A L h u₁ p lam α u₀Bar ≤ bilevelObjective W A L h u₁ p lam α u₀) ∧
    (∀ u₀ : n → ℝ,
      bilevelObjective W A L h u₁ p lam α u₀ ≤ bilevelObjective W A L h u₁ p lam α u₀Bar →
        u₀ = u₀Bar) := by
  intro u₀Bar
  let H := (backgroundForwardMatrix W A h α)ᵀ * backgroundForwardMatrix W A h α +
    lam • (Lᵀ * L)
  have hunit : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hpd.isUnit
  have hnorm : H *ᵥ u₀Bar =
      (backgroundForwardMatrix W A h α)ᵀ *ᵥ backgroundTargetVec W A h u₁ p α := by
    dsimp only [u₀Bar, optimalBackground, H]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv H hunit, one_mulVec]
  refine ⟨fun u₀ ↦ isGlobalMin_bilevelObjective_u0_of_normalEq W A L h u₁ p hlam α hnorm u₀, ?_⟩
  intro u₀ hle
  have hexp := bilevelObjective_sub_normalEq_expansion W A L h u₁ p lam α hnorm u₀
  have hquad_le : (1 / 2 : ℝ) * ∑ i : m,
      ((backgroundForwardMatrix W A h α *ᵥ (u₀ - u₀Bar)) i) ^ 2 +
      (lam / 2 : ℝ) * ∑ l : k, ((L *ᵥ (u₀ - u₀Bar)) l) ^ 2 ≤ 0 := by linarith
  have hquad_eq : dotProduct (u₀ - u₀Bar) (H *ᵥ (u₀ - u₀Bar)) = 0 := by
    have h1 : 0 ≤ (1 / 2 : ℝ) * ∑ i : m,
        ((backgroundForwardMatrix W A h α *ᵥ (u₀ - u₀Bar)) i) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h2 : 0 ≤ (lam / 2 : ℝ) * ∑ l : k, ((L *ᵥ (u₀ - u₀Bar)) l) ^ 2 :=
      mul_nonneg (div_nonneg hlam (by norm_num)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsum0 : (1 / 2 : ℝ) * ∑ i : m,
        ((backgroundForwardMatrix W A h α *ᵥ (u₀ - u₀Bar)) i) ^ 2 +
        (lam / 2 : ℝ) * ∑ l : k, ((L *ᵥ (u₀ - u₀Bar)) l) ^ 2 = 0 :=
      le_antisymm hquad_le (add_nonneg h1 h2)
    have hdot_expand : dotProduct (u₀ - u₀Bar) (H *ᵥ (u₀ - u₀Bar)) =
        ∑ i : m, ((backgroundForwardMatrix W A h α *ᵥ (u₀ - u₀Bar)) i) ^ 2 +
        lam * ∑ l : k, ((L *ᵥ (u₀ - u₀Bar)) l) ^ 2 := by
      let M := backgroundForwardMatrix W A h α
      let d := u₀ - u₀Bar
      change d ⬝ᵥ ((Mᵀ * M + lam • (Lᵀ * L)) *ᵥ d) =
        ∑ i : m, ((M *ᵥ d) i) ^ 2 + lam * ∑ l : k, ((L *ᵥ d) l) ^ 2
      have hM : d ⬝ᵥ ((Mᵀ * M) *ᵥ d) = (M *ᵥ d) ⬝ᵥ (M *ᵥ d) := by
        rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      have hL : d ⬝ᵥ ((lam • (Lᵀ * L)) *ᵥ d) = lam * ((L *ᵥ d) ⬝ᵥ (L *ᵥ d)) := by
        rw [smul_mulVec, dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
          smul_eq_mul]
      rw [add_mulVec, dotProduct_add, hM, hL]
      simp only [dotProduct, sq]
    linarith
  have hzero : u₀ - u₀Bar = 0 := by
    by_contra hne
    have hpos := hpd.dotProduct_mulVec_pos (show u₀ - u₀Bar ≠ 0 from hne)
    simp only [star_trivial] at hpos
    linarith
  exact sub_eq_zero.mp hzero

/-- Variable projection reduced objective $\overline{f}(\boldsymbol{\alpha}) =
f(\boldsymbol{\alpha}, \overline{\mathbf{u}}_0(\boldsymbol{\alpha}))$
(`main.tex` line 263). -/
noncomputable def reducedObjective {m n n' k : Type*} [Fintype m] [Fintype n] [Fintype n']
    [Fintype k] [DecidableEq n]
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (L : Matrix k n ℝ) (h : ℝ → ℝ) (u₁ : ℝ)
    (p : m → ℝ) (lam : ℝ) (α : n' → ℝ) : ℝ :=
  bilevelObjective W A L h u₁ p lam α (optimalBackground W A L h u₁ p lam α)

/-- Definitional unfolding of `reducedObjective`. -/
theorem reducedObjective_def {m n n' k : Type*} [Fintype m] [Fintype n] [Fintype n']
    [Fintype k] [DecidableEq n]
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (L : Matrix k n ℝ) (h : ℝ → ℝ) (u₁ : ℝ)
    (p : m → ℝ) (lam : ℝ) (α : n' → ℝ) :
    reducedObjective W A L h u₁ p lam α =
      bilevelObjective W A L h u₁ p lam α (optimalBackground W A L h u₁ p lam α) := by rfl

/-- **Variable Projection Envelope Theorem (Equation `(8)`, `main.tex` line 267)**:
If $f : E \times F \to \mathbb{R}$ is jointly Fréchet differentiable at $(\boldsymbol{\alpha},
\overline{\mathbf{u}}_0(\boldsymbol{\alpha}))$, $\overline{\mathbf{u}}_0 : E \to F$ is
Fréchet differentiable at $\boldsymbol{\alpha}$, and the partial derivative with respect to
$\mathbf{u}_0$ vanishes at optimality ($D_{\mathbf{u}_0} f(\boldsymbol{\alpha},
\overline{\mathbf{u}}_0(\boldsymbol{\alpha})) = 0$), then the reduced objective
$\overline{f}(\boldsymbol{\alpha}) = f(\boldsymbol{\alpha},
\overline{\mathbf{u}}_0(\boldsymbol{\alpha}))$ has total Fréchet derivative equal to the
partial derivative with respect to $\boldsymbol{\alpha}$:
$D \overline{f}(\boldsymbol{\alpha}) = D_{\boldsymbol{\alpha}} f(\boldsymbol{\alpha},
\overline{\mathbf{u}}_0(\boldsymbol{\alpha}))$. -/
theorem hasFDerivAt_reducedObjective_envelope {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × F → ℝ} {uBar : E → F} {α : E}
    {dfα : E →L[ℝ] ℝ} {dfu : F →L[ℝ] ℝ} {du : E →L[ℝ] F}
    (hf : HasFDerivAt f (dfα.coprod dfu) (α, uBar α))
    (hu : HasFDerivAt uBar du α)
    (hstat : dfu = 0) :
    HasFDerivAt (fun x ↦ f (x, uBar x)) dfα α := by
  have hpair : HasFDerivAt (fun x ↦ (x, uBar x)) ((ContinuousLinearMap.id ℝ E).prod du) α :=
    (hasFDerivAt_id α).prodMk hu
  refine (hf.comp α hpair).congr_fderiv ?_
  ext v
  simp [hstat]

/-- Coordinate gradient vector $(\nabla g(\mathbf{x}))_i = D g(\mathbf{x})(e_i)$ of a scalar
function on a finite-dimensional coordinate space. -/
noncomputable def coordGrad {n' : Type*} [DecidableEq n'] (g : (n' → ℝ) → ℝ)
    (x : n' → ℝ) : n' → ℝ :=
  fun i ↦ fderiv ℝ g x (Pi.single i 1)

/-- Definitional unfolding of `coordGrad`. -/
theorem coordGrad_def {n' : Type*} [DecidableEq n'] (g : (n' → ℝ) → ℝ)
    (x : n' → ℝ) (i : n') :
    coordGrad g x i = fderiv ℝ g x (Pi.single i 1) := by rfl

/-- Coordinate Hessian matrix $(\nabla^2 g(\mathbf{x}))_{ij} = D(\nabla g)(\mathbf{x})(e_j)_i$
of a scalar function on a finite-dimensional coordinate space. -/
noncomputable def coordHessian {n' : Type*} [DecidableEq n'] (g : (n' → ℝ) → ℝ)
    (x : n' → ℝ) : Matrix n' n' ℝ :=
  fun i j ↦ fderiv ℝ (coordGrad g) x (Pi.single j 1) i

/-- Definitional unfolding of `coordHessian`. -/
theorem coordHessian_def {n' : Type*} [DecidableEq n'] (g : (n' → ℝ) → ℝ)
    (x : n' → ℝ) (i j : n') :
    coordHessian g x i j = fderiv ℝ (coordGrad g) x (Pi.single j 1) i := by rfl

/-- Partial gradient $\nabla_{\boldsymbol{\alpha}} f(\boldsymbol{\alpha}, \mathbf{u}_0)$ with
respect to the first block variable. -/
noncomputable def partialGradFst {n' n : Type*} [DecidableEq n']
    (f : (n' → ℝ) × (n → ℝ) → ℝ) (q : (n' → ℝ) × (n → ℝ)) : n' → ℝ :=
  fun i ↦ fderiv ℝ f q (Pi.single i 1, 0)

/-- Definitional unfolding of `partialGradFst`. -/
theorem partialGradFst_def {n' n : Type*} [DecidableEq n']
    (f : (n' → ℝ) × (n → ℝ) → ℝ) (q : (n' → ℝ) × (n → ℝ)) (i : n') :
    partialGradFst f q i = fderiv ℝ f q (Pi.single i 1, 0) := by rfl

/-- Partial gradient $\nabla_{\mathbf{u}_0} f(\boldsymbol{\alpha}, \mathbf{u}_0)$ with respect
to the second block variable. -/
noncomputable def partialGradSnd {n' n : Type*} [DecidableEq n]
    (f : (n' → ℝ) × (n → ℝ) → ℝ) (q : (n' → ℝ) × (n → ℝ)) : n → ℝ :=
  fun k ↦ fderiv ℝ f q (0, Pi.single k 1)

/-- Definitional unfolding of `partialGradSnd`. -/
theorem partialGradSnd_def {n' n : Type*} [DecidableEq n]
    (f : (n' → ℝ) × (n → ℝ) → ℝ) (q : (n' → ℝ) × (n → ℝ)) (k : n) :
    partialGradSnd f q k = fderiv ℝ f q (0, Pi.single k 1) := by rfl

/-- Pure first-block Hessian
$\nabla^2_{\boldsymbol{\alpha}} f(\boldsymbol{\alpha}, \mathbf{u}_0)$. -/
noncomputable def partialHessFstFst {n' n : Type*} [DecidableEq n']
    (f : (n' → ℝ) × (n → ℝ) → ℝ) (q : (n' → ℝ) × (n → ℝ)) : Matrix n' n' ℝ :=
  fun i j ↦ fderiv ℝ (partialGradFst f) q (Pi.single j 1, 0) i

/-- Definitional unfolding of `partialHessFstFst`. -/
theorem partialHessFstFst_def {n' n : Type*} [DecidableEq n']
    (f : (n' → ℝ) × (n → ℝ) → ℝ) (q : (n' → ℝ) × (n → ℝ)) (i j : n') :
    partialHessFstFst f q i j = fderiv ℝ (partialGradFst f) q (Pi.single j 1, 0) i := by rfl

/-- Mixed partial Hessian $\nabla^2_{\boldsymbol{\alpha},\mathbf{u}_0} f(\boldsymbol{\alpha},
\mathbf{u}_0)$. -/
noncomputable def partialHessFstSnd {n' n : Type*} [DecidableEq n'] [DecidableEq n]
    (f : (n' → ℝ) × (n → ℝ) → ℝ) (q : (n' → ℝ) × (n → ℝ)) : Matrix n' n ℝ :=
  fun i k ↦ fderiv ℝ (partialGradFst f) q (0, Pi.single k 1) i

/-- Definitional unfolding of `partialHessFstSnd`. -/
theorem partialHessFstSnd_def {n' n : Type*} [DecidableEq n'] [DecidableEq n]
    (f : (n' → ℝ) × (n → ℝ) → ℝ) (q : (n' → ℝ) × (n → ℝ)) (i : n') (k : n) :
    partialHessFstSnd f q i k = fderiv ℝ (partialGradFst f) q (0, Pi.single k 1) i := by rfl

/-- Pure second-block Hessian $\nabla^2_{\mathbf{u}_0} f(\boldsymbol{\alpha}, \mathbf{u}_0)$. -/
noncomputable def partialHessSndSnd {n' n : Type*} [DecidableEq n]
    (f : (n' → ℝ) × (n → ℝ) → ℝ) (q : (n' → ℝ) × (n → ℝ)) : Matrix n n ℝ :=
  fun k l ↦ fderiv ℝ (partialGradSnd f) q (0, Pi.single l 1) k

/-- Definitional unfolding of `partialHessSndSnd`. -/
theorem partialHessSndSnd_def {n' n : Type*} [DecidableEq n]
    (f : (n' → ℝ) × (n → ℝ) → ℝ) (q : (n' → ℝ) × (n → ℝ)) (k l : n) :
    partialHessSndSnd f q k l = fderiv ℝ (partialGradSnd f) q (0, Pi.single l 1) k := by rfl

/-- Schur-complement Hessian matrix of the reduced objective
$\nabla^2 \overline{f}(\boldsymbol{\alpha}) = \nabla^2_{\boldsymbol{\alpha}} f -
\nabla^2_{\boldsymbol{\alpha}, \mathbf{u}_0} f (\nabla^2_{\mathbf{u}_0} f)^{-1}
(\nabla^2_{\boldsymbol{\alpha}, \mathbf{u}_0} f)^T$
(Equation `(9)`, `main.tex` line 268). -/
noncomputable def reducedHessianSchur {n n' : Type*} [Fintype n]
    [DecidableEq n] (H_αα : Matrix n' n' ℝ) (H_αu : Matrix n' n ℝ) (H_uu : Matrix n n ℝ) :
    Matrix n' n' ℝ :=
  H_αα - H_αu * H_uu⁻¹ * H_αuᵀ

/-- Definitional unfolding of `reducedHessianSchur`. -/
theorem reducedHessianSchur_def {n n' : Type*} [Fintype n]
    [DecidableEq n] (H_αα : Matrix n' n' ℝ) (H_αu : Matrix n' n ℝ) (H_uu : Matrix n n ℝ) :
    reducedHessianSchur H_αα H_αu H_uu = H_αα - H_αu * H_uu⁻¹ * H_αuᵀ := by rfl

private lemma reducedHessianSchur_eq_of_implicit_aux {n n' : Type*} [Fintype n]
    [DecidableEq n] (H_αα : Matrix n' n' ℝ) (H_αu : Matrix n' n ℝ) (H_uu : Matrix n n ℝ)
    (J_u : Matrix n n' ℝ) (hunit : IsUnit H_uu.det)
    (himp : H_αuᵀ + H_uu * J_u = 0) :
    H_αα + H_αu * J_u = reducedHessianSchur H_αα H_αu H_uu := by
  have hJu : J_u = -(H_uu⁻¹ * H_αuᵀ) := by
    have h1 : H_uu * J_u = -H_αuᵀ := eq_neg_of_add_eq_zero_right himp
    calc J_u = (H_uu⁻¹ * H_uu) * J_u := by rw [Matrix.nonsing_inv_mul H_uu hunit, Matrix.one_mul]
      _ = H_uu⁻¹ * (H_uu * J_u) := by rw [Matrix.mul_assoc]
      _ = H_uu⁻¹ * (-H_αuᵀ) := by rw [h1]
      _ = -(H_uu⁻¹ * H_αuᵀ) := by rw [Matrix.mul_neg]
  rw [reducedHessianSchur_def, hJu, Matrix.mul_neg, sub_eq_add_neg, Matrix.mul_assoc]

private lemma pi_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    v = ∑ j : ι, v j • Pi.single j (1 : ℝ) := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

private lemma clm_apply_eq_mulVec {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℝ) →L[ℝ] (κ → ℝ)) (v : ι → ℝ) :
    L v = (Matrix.of fun k j ↦ L (Pi.single j 1) k) *ᵥ v := by
  conv_lhs => rw [pi_eq_sum_single v]
  rw [map_sum]
  ext k
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma fderiv_prod_apply_eq_add_mulVec {n n' κ : Type*} [Fintype n] [Fintype n']
    [DecidableEq n] [DecidableEq n']
    (L : ((n' → ℝ) × (n → ℝ)) →L[ℝ] (κ → ℝ)) (dx : n' → ℝ) (du : n → ℝ) :
    L (dx, du) =
      (Matrix.of fun i j ↦ L (Pi.single j 1, 0) i) *ᵥ dx +
      (Matrix.of fun i k ↦ L (0, Pi.single k 1) i) *ᵥ du := by
  have hsplit : (dx, du) = (dx, (0 : n → ℝ)) + ((0 : n' → ℝ), du) := by ext <;> simp
  rw [hsplit, map_add]
  have h1 : L (dx, 0) = (Matrix.of fun i j ↦ L (Pi.single j 1, 0) i) *ᵥ dx :=
    clm_apply_eq_mulVec (L.comp (ContinuousLinearMap.inl ℝ (n' → ℝ) (n → ℝ))) dx
  have h2 : L (0, du) = (Matrix.of fun i k ↦ L (0, Pi.single k 1) i) *ᵥ du :=
    clm_apply_eq_mulVec (L.comp (ContinuousLinearMap.inr ℝ (n' → ℝ) (n → ℝ))) du
  exact congrArg₂ (· + ·) h1 h2

/-- **Variable Projection Reduced Hessian Theorem (Equation `(9)`, `main.tex` line 268)**:
If $f : (n' \to \mathbb{R}) \times (n \to \mathbb{R}) \to \mathbb{R}$ is $C^2$ at
$(\boldsymbol{\alpha}, \overline{\mathbf{u}}_0(\boldsymbol{\alpha}))$,
$\overline{\mathbf{u}}_0$ is differentiable near $\boldsymbol{\alpha}$ and satisfies the inner
first-order optimality condition
$\nabla_{\mathbf{u}_0} f(\mathbf{x}, \overline{\mathbf{u}}_0(\mathbf{x})) = 0$ near
$\boldsymbol{\alpha}$, and the inner Hessian $\nabla^2_{\mathbf{u}_0} f(\boldsymbol{\alpha},
\overline{\mathbf{u}}_0(\boldsymbol{\alpha}))$ is nonsingular, then the reduced gradient
$\nabla \overline{f}$ of $\overline{f}(\mathbf{x}) =
f(\mathbf{x}, \overline{\mathbf{u}}_0(\mathbf{x}))$
is Fréchet differentiable at $\boldsymbol{\alpha}$ with derivative matrix equal to the Schur
complement
$\nabla^2 \overline{f}(\boldsymbol{\alpha}) = \nabla^2_{\boldsymbol{\alpha}} f -
\nabla^2_{\boldsymbol{\alpha}, \mathbf{u}_0} f (\nabla^2_{\mathbf{u}_0} f)^{-1}
(\nabla^2_{\boldsymbol{\alpha}, \mathbf{u}_0} f)^T$. -/
theorem hasFDerivAt_coordGrad_reduced_eq_schur {n n' : Type*} [Fintype n] [Fintype n']
    [DecidableEq n] [DecidableEq n']
    {f : (n' → ℝ) × (n → ℝ) → ℝ} {uBar : (n' → ℝ) → (n → ℝ)} {α : n' → ℝ}
    (hf : ContDiffAt ℝ 2 f (α, uBar α))
    (hu : ∀ᶠ x in 𝓝 α, DifferentiableAt ℝ uBar x)
    (hstat : ∀ᶠ x in 𝓝 α, partialGradSnd f (x, uBar x) = 0)
    (hunit : IsUnit (partialHessSndSnd f (α, uBar α)).det) :
    HasFDerivAt (coordGrad (fun x ↦ f (x, uBar x)))
      (Matrix.mulVecLin
        (reducedHessianSchur
          (partialHessFstFst f (α, uBar α))
          (partialHessFstSnd f (α, uBar α))
          (partialHessSndSnd f (α, uBar α)))).toContinuousLinearMap α := by
  set q₀ : (n' → ℝ) × (n → ℝ) := (α, uBar α)
  set H_αα : Matrix n' n' ℝ := partialHessFstFst f q₀
  set H_αu : Matrix n' n ℝ := partialHessFstSnd f q₀
  set H_uu : Matrix n n ℝ := partialHessSndSnd f q₀
  have hu_at : DifferentiableAt ℝ uBar α := hu.self_of_nhds
  have hpair_cont : ContinuousAt (fun x ↦ (x, uBar x)) α :=
    continuousAt_id.prodMk hu_at.continuousAt
  have hf_diff_ev : ∀ᶠ q in 𝓝 q₀, DifferentiableAt ℝ f q := by
    have h1 : ContDiffAt ℝ 1 f q₀ := hf.of_le (by norm_num)
    filter_upwards [h1.eventually (by simp)] with q hq
    exact hq.differentiableAt one_ne_zero
  have hfg_diff : ∀ᶠ x in 𝓝 α, DifferentiableAt ℝ f (x, uBar x) :=
    hpair_cont.eventually hf_diff_ev
  -- Step 1: Envelope theorem identifies `coordGrad fBar` with `partialGradFst f ∘ (id, uBar)`.
  have hgrad_ev : coordGrad (fun x ↦ f (x, uBar x)) =ᶠ[𝓝 α]
      fun x ↦ partialGradFst f (x, uBar x) := by
    filter_upwards [hfg_diff, hu, hstat] with x hfx hux hstx
    set dfα : (n' → ℝ) →L[ℝ] ℝ :=
      (fderiv ℝ f (x, uBar x)).comp (ContinuousLinearMap.inl ℝ (n' → ℝ) (n → ℝ))
    set dfu : (n → ℝ) →L[ℝ] ℝ :=
      (fderiv ℝ f (x, uBar x)).comp (ContinuousLinearMap.inr ℝ (n' → ℝ) (n → ℝ))
    have hcoprod : dfα.coprod dfu = fderiv ℝ f (x, uBar x) := by
      ext v
      · simp [dfα]
      · simp [dfu]
    have hhf : HasFDerivAt f (dfα.coprod dfu) (x, uBar x) := by
      rw [hcoprod]
      exact hfx.hasFDerivAt
    have hdfu0 : dfu = 0 := by
      ext v
      rw [pi_eq_sum_single v, map_sum]
      simp only [zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      have hk : dfu (Pi.single k 1) = partialGradSnd f (x, uBar x) k := rfl
      rw [hk, hstx, Pi.zero_apply, mul_zero]
    have henv : HasFDerivAt (fun y ↦ f (y, uBar y)) dfα x :=
      hasFDerivAt_reducedObjective_envelope hhf hux.hasFDerivAt hdfu0
    ext i
    rw [coordGrad_def, henv.fderiv, partialGradFst_def]
    rfl
  -- Step 2: Differentiability of `partialGradFst f` and `partialGradSnd f` at `q₀`.
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ f) q₀ :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hgradFst_diff : DifferentiableAt ℝ (partialGradFst f) q₀ := by
    rw [differentiableAt_pi]
    intro i
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ), (0 : n → ℝ))).differentiableAt.comp
      q₀ hfderiv_diff
  have hgradSnd_diff : DifferentiableAt ℝ (partialGradSnd f) q₀ := by
    rw [differentiableAt_pi]
    intro k
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : n' → ℝ), Pi.single k (1 : ℝ))).differentiableAt.comp
      q₀ hfderiv_diff
  -- Step 3: Schwarz symmetry of mixed second derivatives proves `H_uα = H_αuᵀ`.
  set H_uα : Matrix n n' ℝ :=
    Matrix.of fun k j ↦ fderiv ℝ (partialGradSnd f) q₀ (Pi.single j 1, 0) k
  have hschwarz : H_uα = H_αuᵀ := by
    ext k j
    have hcomp_snd : HasFDerivAt (fun q ↦ partialGradSnd f q k)
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : n' → ℝ), Pi.single k (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ f) q₀)) q₀ := by
      have hraw := (ContinuousLinearMap.apply ℝ ℝ
        ((0 : n' → ℝ), Pi.single k (1 : ℝ))).hasFDerivAt.comp q₀ hfderiv_diff.hasFDerivAt
      exact hraw
    have hcomp_fst : HasFDerivAt (fun q ↦ partialGradFst f q j)
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ), (0 : n → ℝ))).comp
          (fderiv ℝ (fderiv ℝ f) q₀)) q₀ := by
      have hraw := (ContinuousLinearMap.apply ℝ ℝ
        (Pi.single j (1 : ℝ), (0 : n → ℝ))).hasFDerivAt.comp q₀ hfderiv_diff.hasFDerivAt
      exact hraw
    have hproj_snd : HasFDerivAt (fun q ↦ partialGradSnd f q k)
        ((ContinuousLinearMap.proj (R := ℝ) (ι := n) (φ := fun _ : n ↦ ℝ) k).comp
          (fderiv ℝ (partialGradSnd f) q₀)) q₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := n) (φ := fun _ : n ↦ ℝ) k).hasFDerivAt.comp
        q₀ hgradSnd_diff.hasFDerivAt
    have hproj_fst : HasFDerivAt (fun q ↦ partialGradFst f q j)
        ((ContinuousLinearMap.proj (R := ℝ) (ι := n') (φ := fun _ : n' ↦ ℝ) j).comp
          (fderiv ℝ (partialGradFst f) q₀)) q₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := n') (φ := fun _ : n' ↦ ℝ) j).hasFDerivAt.comp
        q₀ hgradFst_diff.hasFDerivAt
    have hL : fderiv ℝ (partialGradSnd f) q₀ (Pi.single j 1, 0) k =
        fderiv ℝ (fderiv ℝ f) q₀ (Pi.single j 1, 0) (0, Pi.single k 1) := by
      have huniq := hproj_snd.unique hcomp_snd
      exact DFunLike.congr_fun huniq (Pi.single j 1, 0)
    have hR : fderiv ℝ (partialGradFst f) q₀ (0, Pi.single k 1) j =
        fderiv ℝ (fderiv ℝ f) q₀ (0, Pi.single k 1) (Pi.single j 1, 0) := by
      have huniq := hproj_fst.unique hcomp_fst
      exact DFunLike.congr_fun huniq (0, Pi.single k 1)
    rw [Matrix.transpose_apply]
    change fderiv ℝ (partialGradSnd f) q₀ (Pi.single j 1, 0) k =
      fderiv ℝ (partialGradFst f) q₀ (0, Pi.single k 1) j
    rw [hL, hR]
    exact (hf.isSymmSndFDerivAt (by simp)).eq (Pi.single j 1, 0) (0, Pi.single k 1)
  -- Step 4: Implicit differentiation of `partialGradSnd f (x, uBar x) = 0`.
  set J_u : Matrix n n' ℝ := Matrix.of fun k j ↦ fderiv ℝ uBar α (Pi.single j 1) k
  have hpair_deriv : HasFDerivAt (fun x ↦ (x, uBar x))
      ((ContinuousLinearMap.id ℝ (n' → ℝ)).prod (fderiv ℝ uBar α)) α :=
    (hasFDerivAt_id α).prodMk hu_at.hasFDerivAt
  have hstat_deriv : HasFDerivAt (fun x ↦ partialGradSnd f (x, uBar x))
      ((fderiv ℝ (partialGradSnd f) q₀).comp
        ((ContinuousLinearMap.id ℝ (n' → ℝ)).prod (fderiv ℝ uBar α))) α := by
    have hraw := hgradSnd_diff.hasFDerivAt.comp α hpair_deriv
    exact hraw
  have hstat_zero : HasFDerivAt (fun x ↦ partialGradSnd f (x, uBar x)) 0 α :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : n → ℝ) α).congr_of_eventuallyEq hstat
  have hstat_clm_eq := hstat_deriv.unique hstat_zero
  have himp : H_αuᵀ + H_uu * J_u = 0 := by
    rw [← hschwarz]
    ext k j
    have hval := congrFun (DFunLike.congr_fun hstat_clm_eq (Pi.single j 1)) k
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply, Pi.zero_apply] at hval
    have hexp := fderiv_prod_apply_eq_add_mulVec (fderiv ℝ (partialGradSnd f) q₀)
      (Pi.single j 1) (fderiv ℝ uBar α (Pi.single j 1))
    have hexp_k := congrFun hexp k
    rw [hval, clm_apply_eq_mulVec (fderiv ℝ uBar α) (Pi.single j 1)] at hexp_k
    have hcol : (H_uα *ᵥ Pi.single j 1 + H_uu *ᵥ (J_u *ᵥ Pi.single j 1)) k =
        (H_uα + H_uu * J_u) k j := by
      rw [Matrix.mulVec_mulVec, ← Matrix.add_mulVec, Matrix.mulVec_single]
      simp [Matrix.col_apply]
    have hexp_eq : H_uα *ᵥ Pi.single j 1 + H_uu *ᵥ (J_u *ᵥ Pi.single j 1) =
        (Matrix.of fun i j' ↦ fderiv ℝ (partialGradSnd f) q₀ (Pi.single j' 1, 0) i) *ᵥ
          Pi.single j 1 +
        (Matrix.of fun i k' ↦ fderiv ℝ (partialGradSnd f) q₀ (0, Pi.single k' 1) i) *ᵥ
          ((Matrix.of fun k' j' ↦ fderiv ℝ uBar α (Pi.single j' 1) k') *ᵥ Pi.single j 1) := rfl
    rw [← hexp_eq] at hexp_k
    rw [← hcol, ← hexp_k]
    rfl
  -- Step 5: Differentiate `coordGrad fBar` via `partialGradFst f ∘ (id, uBar)` and substitute.
  have hfst_deriv : HasFDerivAt (fun x ↦ partialGradFst f (x, uBar x))
      ((fderiv ℝ (partialGradFst f) q₀).comp
        ((ContinuousLinearMap.id ℝ (n' → ℝ)).prod (fderiv ℝ uBar α))) α := by
    have hraw := hgradFst_diff.hasFDerivAt.comp α hpair_deriv
    exact hraw
  have hreduced_deriv : HasFDerivAt (coordGrad (fun x ↦ f (x, uBar x)))
      ((fderiv ℝ (partialGradFst f) q₀).comp
        ((ContinuousLinearMap.id ℝ (n' → ℝ)).prod (fderiv ℝ uBar α))) α :=
    hfst_deriv.congr_of_eventuallyEq hgrad_ev
  refine hreduced_deriv.congr_fderiv ?_
  ext v i
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply]
  have hexp := congrFun (fderiv_prod_apply_eq_add_mulVec (fderiv ℝ (partialGradFst f) q₀)
    v (fderiv ℝ uBar α v)) i
  rw [hexp, clm_apply_eq_mulVec (fderiv ℝ uBar α) v]
  have hexp_eq : H_αα *ᵥ v + H_αu *ᵥ (J_u *ᵥ v) =
      (Matrix.of fun i' j' ↦ fderiv ℝ (partialGradFst f) q₀ (Pi.single j' 1, 0) i') *ᵥ v +
      (Matrix.of fun i' k' ↦ fderiv ℝ (partialGradFst f) q₀ (0, Pi.single k' 1) i') *ᵥ
        ((Matrix.of fun k' j' ↦ fderiv ℝ uBar α (Pi.single j' 1) k') *ᵥ v) := rfl
  rw [← hexp_eq, Matrix.mulVec_mulVec, ← Matrix.add_mulVec,
    reducedHessianSchur_eq_of_implicit_aux H_αα H_αu H_uu J_u hunit himp]

/-- Matrix equality form of the Variable Projection Reduced Hessian Theorem (Equation `(9)`):
$\nabla^2 \overline{f}(\boldsymbol{\alpha}) = \nabla^2_{\boldsymbol{\alpha}} f -
\nabla^2_{\boldsymbol{\alpha}, \mathbf{u}_0} f (\nabla^2_{\mathbf{u}_0} f)^{-1}
(\nabla^2_{\boldsymbol{\alpha}, \mathbf{u}_0} f)^T$. -/
theorem coordHessian_reduced_eq_schur {n n' : Type*} [Fintype n] [Fintype n']
    [DecidableEq n] [DecidableEq n']
    {f : (n' → ℝ) × (n → ℝ) → ℝ} {uBar : (n' → ℝ) → (n → ℝ)} {α : n' → ℝ}
    (hf : ContDiffAt ℝ 2 f (α, uBar α))
    (hu : ∀ᶠ x in 𝓝 α, DifferentiableAt ℝ uBar x)
    (hstat : ∀ᶠ x in 𝓝 α, partialGradSnd f (x, uBar x) = 0)
    (hunit : IsUnit (partialHessSndSnd f (α, uBar α)).det) :
    coordHessian (fun x ↦ f (x, uBar x)) α =
      reducedHessianSchur
        (partialHessFstFst f (α, uBar α))
        (partialHessFstSnd f (α, uBar α))
        (partialHessSndSnd f (α, uBar α)) := by
  have hfd := hasFDerivAt_coordGrad_reduced_eq_schur hf hu hstat hunit
  ext i j
  rw [coordHessian_def, hfd.fderiv]
  simp [LinearMap.coe_toContinuousLinearMap', Matrix.mulVec_single, Matrix.col_apply]

private lemma differentiableAt_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ι) {g : ι → E → ℝ} {x : E}
    (hg : ∀ i ∈ S, DifferentiableAt ℝ (g i) x) :
    DifferentiableAt ℝ (fun y ↦ ∏ i ∈ S, g i y) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hfun : (fun y ↦ ∏ i ∈ insert a S, g i y) = fun y ↦ g a y * ∏ i ∈ S, g i y := by
      ext y
      exact Finset.prod_insert ha
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a S)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma differentiableAt_matrix_det {n E : Type*} [Fintype n] [DecidableEq n]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {M : E → Matrix n n ℝ} {x : E}
    (hM : ∀ i j : n, DifferentiableAt ℝ (fun y ↦ M y i j) x) :
    DifferentiableAt ℝ (fun y ↦ (M y).det) x := by
  have hdet : (fun y ↦ (M y).det) =
      fun y ↦ ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : n, M y (σ i) i := by
    ext y
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine DifferentiableAt.fun_sum fun σ _ ↦ (differentiableAt_const _).mul ?_
  exact differentiableAt_finset_prod Finset.univ fun i _ ↦ hM (σ i) i

private lemma differentiableAt_matrix_adjugate {n E : Type*} [Fintype n] [DecidableEq n]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {M : E → Matrix n n ℝ} {x : E}
    (hM : ∀ i j : n, DifferentiableAt ℝ (fun y ↦ M y i j) x) (i j : n) :
    DifferentiableAt ℝ (fun y ↦ (M y).adjugate i j) x := by
  have hadj : (fun y ↦ (M y).adjugate i j) =
      fun y ↦ (Matrix.updateRow (M y) j (Pi.single i (1 : ℝ))).det := by
    ext y
    exact Matrix.adjugate_apply (M y) i j
  rw [hadj]
  refine differentiableAt_matrix_det fun r c ↦ ?_
  by_cases hr : r = j
  · subst hr
    simp [Matrix.updateRow_self]
  · simpa [Matrix.updateRow_ne hr] using hM r c

private lemma hasFDerivAt_bilevelObjective_u0 {m n n' k : Type*} [Fintype m] [Fintype n]
    [Fintype n'] [Fintype k] [DecidableEq n]
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (L : Matrix k n ℝ) (h : ℝ → ℝ) (u₁ : ℝ)
    (p : m → ℝ) (lam : ℝ) (α : n' → ℝ) (u₀ : n → ℝ) :
    let M := backgroundForwardMatrix W A h α
    let b := backgroundTargetVec W A h u₁ p α
    let g := (Mᵀ * M + lam • (Lᵀ * L)) *ᵥ u₀ - Mᵀ *ᵥ b
    HasFDerivAt (fun u ↦ bilevelObjective W A L h u₁ p lam α u)
      (∑ j : n, g j • ContinuousLinearMap.proj (R := ℝ) (ι := n) (φ := fun _ : n ↦ ℝ) j) u₀ := by
  intro M b g
  have heq : (fun u ↦ bilevelObjective W A L h u₁ p lam α u) =
      fun u ↦ (1 / 2 : ℝ) * ∑ i : m, ((M *ᵥ u - b) i) ^ 2 +
        (lam / 2 : ℝ) * ∑ l : k, ((L *ᵥ u) l) ^ 2 := by
    ext u
    exact bilevelObjective_eq_tikhonov W A L h u₁ p lam α u
  rw [heq]
  let linM : (n → ℝ) →L[ℝ] (m → ℝ) := (Matrix.mulVecLin M).toContinuousLinearMap
  let linL : (n → ℝ) →L[ℝ] (k → ℝ) := (Matrix.mulVecLin L).toContinuousLinearMap
  have h1 : HasFDerivAt (fun u : n → ℝ ↦ ∑ i : m, ((M *ᵥ u - b) i) ^ 2)
      (∑ i : m, (2 * (M *ᵥ u₀ - b) i) •
        ((ContinuousLinearMap.proj (R := ℝ) (ι := m) (φ := fun _ : m ↦ ℝ) i).comp linM)) u₀ := by
    refine HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ?_
    have hlin : HasFDerivAt (fun u : n → ℝ ↦ (M *ᵥ u) i)
        ((ContinuousLinearMap.proj (R := ℝ) (ι := m) (φ := fun _ : m ↦ ℝ) i).comp linM) u₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := m) (φ := fun _ : m ↦ ℝ) i).hasFDerivAt.comp
        u₀ linM.hasFDerivAt
    have hi : HasFDerivAt (fun u : n → ℝ ↦ (M *ᵥ u - b) i)
        ((ContinuousLinearMap.proj (R := ℝ) (ι := m) (φ := fun _ : m ↦ ℝ) i).comp linM) u₀ :=
      hlin.sub_const (b i)
    have hsq := hi.pow 2
    refine hsq.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    ring
  have h2 : HasFDerivAt (fun u : n → ℝ ↦ ∑ l : k, ((L *ᵥ u) l) ^ 2)
      (∑ l : k, (2 * (L *ᵥ u₀) l) •
        ((ContinuousLinearMap.proj (R := ℝ) (ι := k) (φ := fun _ : k ↦ ℝ) l).comp linL)) u₀ := by
    refine HasFDerivAt.fun_sum (u := Finset.univ) fun l _ ↦ ?_
    have hl : HasFDerivAt (fun u : n → ℝ ↦ (L *ᵥ u) l)
        ((ContinuousLinearMap.proj (R := ℝ) (ι := k) (φ := fun _ : k ↦ ℝ) l).comp linL) u₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := k) (φ := fun _ : k ↦ ℝ) l).hasFDerivAt.comp
        u₀ linL.hasFDerivAt
    have hsq := hl.pow 2
    refine hsq.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    ring
  refine ((h1.const_smul (1 / 2 : ℝ)).add (h2.const_smul (lam / 2 : ℝ))).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, smul_eq_mul, linM, linL]
  have hMdot : (M *ᵥ u₀ - b) ⬝ᵥ (M *ᵥ v) = ((Mᵀ * M) *ᵥ u₀ - Mᵀ *ᵥ b) ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_sub, mulVec_mulVec]
  have hLdot : (L *ᵥ u₀) ⬝ᵥ (L *ᵥ v) = ((Lᵀ * L) *ᵥ u₀) ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec]
  have hLhs : (1 / 2 : ℝ) * ∑ i : m, 2 * (M *ᵥ u₀ - b) i * (M *ᵥ v) i +
      (lam / 2 : ℝ) * ∑ l : k, 2 * (L *ᵥ u₀) l * (L *ᵥ v) l =
      (M *ᵥ u₀ - b) ⬝ᵥ (M *ᵥ v) + lam * ((L *ᵥ u₀) ⬝ᵥ (L *ᵥ v)) := by
    rw [dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hLhs, hMdot, hLdot]
  have hRhs : ∑ j : n, g j * v j = g ⬝ᵥ v := rfl
  rw [hRhs]
  simp only [g, add_mulVec, smul_mulVec, sub_dotProduct, add_dotProduct, smul_dotProduct,
    smul_eq_mul]
  ring

/-- **Variable Projection Reduced Hessian for `reducedObjective` (Equation `(9)`)**:
When the smooth Heaviside profile `h` is $C^2$ at every entry of $A\boldsymbol{\alpha}$ and the
Tikhonov normal matrix $M(\boldsymbol{\alpha})^T M(\boldsymbol{\alpha}) + \lambda L^T L$ is
positive definite, the Hessian of `reducedObjective` at $\boldsymbol{\alpha}$ equals the Schur
complement `reducedHessianSchur` of the Hessian blocks of `bilevelObjective` evaluated at
$(\boldsymbol{\alpha}, \overline{\mathbf{u}}_0(\boldsymbol{\alpha}))$. -/
theorem coordHessian_reducedObjective_eq_schur {m n n' k : Type*} [Fintype m] [Fintype n]
    [Fintype n'] [Fintype k] [DecidableEq n] [DecidableEq n']
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (L : Matrix k n ℝ) {h : ℝ → ℝ} (u₁ : ℝ)
    (p : m → ℝ) (lam : ℝ) {α : n' → ℝ}
    (hh : ∀ i : n, ContDiffAt ℝ 2 h ((A *ᵥ α) i))
    (hpd : ((backgroundForwardMatrix W A h α)ᵀ * backgroundForwardMatrix W A h α +
      lam • (Lᵀ * L)).PosDef) :
    let f : (n' → ℝ) × (n → ℝ) → ℝ := fun q ↦ bilevelObjective W A L h u₁ p lam q.1 q.2
    let q₀ : (n' → ℝ) × (n → ℝ) := (α, optimalBackground W A L h u₁ p lam α)
    coordHessian (reducedObjective W A L h u₁ p lam) α =
      reducedHessianSchur
        (partialHessFstFst f q₀) (partialHessFstSnd f q₀) (partialHessSndSnd f q₀) := by
  intro f q₀
  let linA : (n' → ℝ) →L[ℝ] (n → ℝ) := (Matrix.mulVecLin A).toContinuousLinearMap
  have h_eval_c2 : ∀ i : n, ContDiffAt ℝ 2 (fun x : n' → ℝ ↦ h ((A *ᵥ x) i)) α := fun i ↦ by
    let proj_i : (n → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (ι := n) (φ := fun _ : n ↦ ℝ) i
    have hrow : ContDiffAt ℝ 2 (fun x : n' → ℝ ↦ (A *ᵥ x) i) α :=
      (proj_i.comp linA).contDiff.contDiffAt
    exact (hh i).comp α hrow
  have h_eval_diff_ev : ∀ i : n, ∀ᶠ x in 𝓝 α,
      DifferentiableAt ℝ (fun y : n' → ℝ ↦ h ((A *ᵥ y) i)) x := fun i ↦ by
    filter_upwards [((h_eval_c2 i).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)]
      with x hx
    exact hx.differentiableAt one_ne_zero
  -- Step 1: `f` is `C^2` at `q₀`.
  have hf_c2 : ContDiffAt ℝ 2 f q₀ := by
    have hterm1 : ContDiffAt ℝ 2 (fun q : (n' → ℝ) × (n → ℝ) ↦
        (1 / 2 : ℝ) * ∑ i : m, ((W *ᵥ discretizedPlsField h A q.1 q.2 u₁ - p) i) ^ 2) q₀ := by
      refine contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦ ?_)
      have hres_i : ContDiffAt ℝ 2
          (fun q : (n' → ℝ) × (n → ℝ) ↦ (W *ᵥ discretizedPlsField h A q.1 q.2 u₁ - p) i) q₀ := by
        have hrew : (fun q : (n' → ℝ) × (n → ℝ) ↦ (W *ᵥ discretizedPlsField h A q.1 q.2 u₁ - p) i) =
            fun q ↦ (∑ j : n, W i j * ((1 - h ((A *ᵥ q.1) j)) * q.2 j + h ((A *ᵥ q.1) j) * u₁)) -
              p i := by
          ext q
          simp [Matrix.mulVec, dotProduct, discretizedPlsField_apply]
        rw [hrew]
        refine (ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul ?_).sub contDiffAt_const
        have hhj : ContDiffAt ℝ 2 (fun q : (n' → ℝ) × (n → ℝ) ↦ h ((A *ᵥ q.1) j)) q₀ :=
          ContDiffAt.comp (f := Prod.fst) (g := fun x : n' → ℝ ↦ h ((A *ᵥ x) j))
            q₀ (h_eval_c2 j) contDiffAt_fst
        have huj : ContDiffAt ℝ 2 (fun q : (n' → ℝ) × (n → ℝ) ↦ q.2 j) q₀ :=
          ((ContinuousLinearMap.proj (R := ℝ) (ι := n) (φ := fun _ : n ↦ ℝ) j).comp
            (ContinuousLinearMap.snd ℝ (n' → ℝ) (n → ℝ))).contDiff.contDiffAt
        exact ((contDiffAt_const.sub hhj).mul huj).add (hhj.mul contDiffAt_const)
      exact hres_i.pow 2
    have hterm2 : ContDiffAt ℝ 2 (fun q : (n' → ℝ) × (n → ℝ) ↦
        (lam / 2 : ℝ) * ∑ l : k, ((L *ᵥ q.2) l) ^ 2) q₀ := by
      refine contDiffAt_const.mul (ContDiffAt.sum fun l _ ↦ ?_)
      have hL : ContDiffAt ℝ 2 (fun q : (n' → ℝ) × (n → ℝ) ↦ (L *ᵥ q.2) l) q₀ :=
        (((ContinuousLinearMap.proj (R := ℝ) (ι := k) (φ := fun _ : k ↦ ℝ) l).comp
          (Matrix.mulVecLin L).toContinuousLinearMap).comp
          (ContinuousLinearMap.snd ℝ (n' → ℝ) (n → ℝ))).contDiff.contDiffAt
      exact hL.pow 2
    exact hterm1.add hterm2
  -- Step 2: `H(x) = M(x)ᵀ M(x) + lam Lᵀ L` is differentiable with nonzero determinant near `α`.
  let Hmat : (n' → ℝ) → Matrix n n ℝ := fun x ↦
    (backgroundForwardMatrix W A h x)ᵀ * backgroundForwardMatrix W A h x + lam • (Lᵀ * L)
  have hM_diff_ev : ∀ᶠ x in 𝓝 α, ∀ i : m, ∀ j : n,
      DifferentiableAt ℝ (fun y ↦ backgroundForwardMatrix W A h y i j) x := by
    have hall : ∀ᶠ x in 𝓝 α, ∀ j : n, DifferentiableAt ℝ (fun y ↦ h ((A *ᵥ y) j)) x :=
      Filter.eventually_all.mpr h_eval_diff_ev
    filter_upwards [hall] with x hx i j
    have hentry : (fun y ↦ backgroundForwardMatrix W A h y i j) =
        fun y ↦ W i j * (1 - h ((A *ᵥ y) j)) := by
      ext y
      simp [backgroundForwardMatrix_def, Matrix.mul_diagonal]
    rw [hentry]
    exact (differentiableAt_const _).mul ((differentiableAt_const _).sub (hx j))
  have hH_diff_ev : ∀ᶠ x in 𝓝 α, ∀ r c : n, DifferentiableAt ℝ (fun y ↦ Hmat y r c) x := by
    filter_upwards [hM_diff_ev] with x hx r c
    have hentry : (fun y ↦ Hmat y r c) =
        fun y ↦ (∑ i : m, backgroundForwardMatrix W A h y i r *
          backgroundForwardMatrix W A h y i c) + lam * (Lᵀ * L) r c := by
      ext y
      simp [Hmat, Matrix.mul_apply]
    rw [hentry]
    exact (DifferentiableAt.fun_sum fun i _ ↦ (hx i r).mul (hx i c)).add (differentiableAt_const _)
  have hdet_diff_ev : ∀ᶠ x in 𝓝 α, DifferentiableAt ℝ (fun y ↦ (Hmat y).det) x := by
    filter_upwards [hH_diff_ev] with x hx
    exact differentiableAt_matrix_det hx
  have hdet_ne : (Hmat α).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (Hmat α)).mp hpd.isUnit)
  have hdet_ne_ev : ∀ᶠ x in 𝓝 α, (Hmat x).det ≠ 0 :=
    hdet_diff_ev.self_of_nhds.continuousAt.eventually_ne hdet_ne
  -- Step 3: `optimalBackground` is differentiable near `α` via Cramer's rule.
  have hb_diff_ev : ∀ᶠ x in 𝓝 α, ∀ i : m,
      DifferentiableAt ℝ (fun y ↦ backgroundTargetVec W A h u₁ p y i) x := by
    have hall : ∀ᶠ x in 𝓝 α, ∀ j : n, DifferentiableAt ℝ (fun y ↦ h ((A *ᵥ y) j)) x :=
      Filter.eventually_all.mpr h_eval_diff_ev
    filter_upwards [hall] with x hx i
    have hentry : (fun y ↦ backgroundTargetVec W A h u₁ p y i) =
        fun y ↦ p i - u₁ * ∑ j : n, W i j * h ((A *ᵥ y) j) := by
      ext y
      simp [backgroundTargetVec_def, Matrix.mulVec, dotProduct]
    rw [hentry]
    exact (differentiableAt_const _).sub
      ((differentiableAt_const _).mul (DifferentiableAt.fun_sum fun j _ ↦
        (differentiableAt_const _).mul (hx j)))
  have hu_diff : ∀ᶠ x in 𝓝 α, DifferentiableAt ℝ (optimalBackground W A L h u₁ p lam) x := by
    filter_upwards [hM_diff_ev, hH_diff_ev, hdet_diff_ev, hdet_ne_ev, hb_diff_ev]
      with x hMx hHx hdetx hdet_nex hbx
    rw [differentiableAt_pi]
    intro r
    have hcoord : (fun y ↦ optimalBackground W A L h u₁ p lam y r) =
        fun y ↦ ∑ c : n, (((Hmat y).det)⁻¹ * (Hmat y).adjugate r c) *
          (∑ i : m, backgroundForwardMatrix W A h y i c * backgroundTargetVec W A h u₁ p y i) := by
      ext y
      simp only [optimalBackground_def, Hmat, Matrix.inv_def, Ring.inverse_eq_inv',
        Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply]
    rw [hcoord]
    refine DifferentiableAt.fun_sum fun c _ ↦ ?_
    refine ((hdetx.inv hdet_nex).mul (differentiableAt_matrix_adjugate hHx r c)).mul ?_
    exact DifferentiableAt.fun_sum fun i _ ↦ (hMx i c).mul (hbx i)
  -- Step 4: Inner stationarity near `α` and `partialHessSndSnd f q₀ = Hmat α`.
  have hgradSnd_formula : ∀ x u, DifferentiableAt ℝ f (x, u) →
      partialGradSnd f (x, u) = Hmat x *ᵥ u - (backgroundForwardMatrix W A h x)ᵀ *ᵥ
        backgroundTargetVec W A h u₁ p x := by
    intro x u hfx
    have hcomp : HasFDerivAt (fun v ↦ f (x, v))
        ((fderiv ℝ f (x, u)).comp (ContinuousLinearMap.inr ℝ (n' → ℝ) (n → ℝ))) u :=
      hfx.hasFDerivAt.comp u ((hasFDerivAt_const x u).prodMk (hasFDerivAt_id u))
    have hdirect := hasFDerivAt_bilevelObjective_u0 W A L h u₁ p lam x u
    have huniq := hcomp.unique hdirect
    ext r
    have hr := DFunLike.congr_fun huniq (Pi.single r 1)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hr
    exact hr
  have hf_diff_ev : ∀ᶠ x in 𝓝 α,
      DifferentiableAt ℝ f (x, optimalBackground W A L h u₁ p lam x) := by
    have hcont : ContinuousAt (fun x ↦ (x, optimalBackground W A L h u₁ p lam x)) α :=
      continuousAt_id.prodMk hu_diff.self_of_nhds.continuousAt
    have hf1 : ∀ᶠ q in 𝓝 q₀, DifferentiableAt ℝ f q := by
      filter_upwards [(hf_c2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)]
        with q hq
      exact hq.differentiableAt one_ne_zero
    exact hcont.eventually hf1
  have hstat : ∀ᶠ x in 𝓝 α,
      partialGradSnd f (x, optimalBackground W A L h u₁ p lam x) = 0 := by
    filter_upwards [hf_diff_ev, hdet_ne_ev] with x hfx hdetx
    rw [hgradSnd_formula x _ hfx]
    have hunit_x : IsUnit (Hmat x).det := isUnit_iff_ne_zero.mpr hdetx
    have hnorm : Hmat x *ᵥ optimalBackground W A L h u₁ p lam x =
        (backgroundForwardMatrix W A h x)ᵀ *ᵥ backgroundTargetVec W A h u₁ p x := by
      simp only [optimalBackground_def, Hmat]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit_x, Matrix.one_mulVec]
    rw [hnorm, sub_self]
  have hhess_uu : partialHessSndSnd f q₀ = Hmat α := by
    have hf1 : ∀ᶠ q in 𝓝 q₀, DifferentiableAt ℝ f q := by
      filter_upwards [(hf_c2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)]
        with q hq
      exact hq.differentiableAt one_ne_zero
    have hslice_ev : (fun u ↦ partialGradSnd f (α, u)) =ᶠ[𝓝 q₀.2]
        fun u ↦ Hmat α *ᵥ u - (backgroundForwardMatrix W A h α)ᵀ *ᵥ
          backgroundTargetVec W A h u₁ p α := by
      have hcont : ContinuousAt (fun u ↦ (α, u)) q₀.2 :=
        continuousAt_const.prodMk continuousAt_id
      filter_upwards [hcont.eventually hf1] with u hu
      exact hgradSnd_formula α u hu
    have hslice_fd : HasFDerivAt (fun u ↦ partialGradSnd f (α, u))
        (Matrix.mulVecLin (Hmat α)).toContinuousLinearMap q₀.2 := by
      let linH := (Matrix.mulVecLin (Hmat α)).toContinuousLinearMap
      exact (linH.hasFDerivAt.sub_const _).congr_of_eventuallyEq hslice_ev
    have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ f) q₀ :=
      (hf_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hgradSnd_diff : DifferentiableAt ℝ (partialGradSnd f) q₀ := by
      rw [differentiableAt_pi]
      intro r
      let ev := ContinuousLinearMap.apply ℝ ℝ ((0 : n' → ℝ), (Pi.single r (1 : ℝ) : n → ℝ))
      exact ev.differentiableAt.comp q₀ hfderiv_diff
    have hcomp_fd : HasFDerivAt (fun u ↦ partialGradSnd f (α, u))
        ((fderiv ℝ (partialGradSnd f) q₀).comp (ContinuousLinearMap.inr ℝ (n' → ℝ) (n → ℝ))) q₀.2 :=
      hgradSnd_diff.hasFDerivAt.comp q₀.2 ((hasFDerivAt_const α q₀.2).prodMk (hasFDerivAt_id q₀.2))
    have huniq := hcomp_fd.unique hslice_fd
    ext r c
    have hrc := congrFun (DFunLike.congr_fun huniq (Pi.single c 1)) r
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, Matrix.mulVec_single,
      Pi.smul_apply, op_smul_eq_smul, one_smul, Matrix.col_apply] at hrc
    exact hrc
  have hunit : IsUnit (partialHessSndSnd f q₀).det := by
    rw [hhess_uu]
    exact (Matrix.isUnit_iff_isUnit_det (Hmat α)).mp hpd.isUnit
  exact coordHessian_reduced_eq_schur hf_c2 hu_diff hstat hunit

end

end Papers.arxiv_1704_00568
