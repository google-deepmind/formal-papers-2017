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

public import PaperLib.Analysis.RadonTransform.RealPlanar
public import PaperLib.Geometry.Euclidean.SignedDistance.Basic
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parametric Level-Set Formulation and Smooth Heaviside Approximation

This module formalizes the continuous and discrete tomographic forward model, the partially
discrete level-set field parametrization via compactly supported radial basis functions, the
piecewise trigonometric-linear Dirac-delta and Heaviside approximations, and the level-set
boundary gradient relation of Kadu, van Leeuwen, and Batenburg (`arXiv:1704.00568v1`).

## Main declarations

- `unitSquareDomain`, `radonProjection`, `radonSystemMatrix`, `radonProjection_basis_expansion`:
  the continuous Radon forward model on $\mathcal{D} = [0,1]^2$ and its linear discretization
  $\mathbf{p} = W \mathbf{u}$.
- `levelSetDomain`, `sharpPartiallyDiscreteField`, `smoothPartiallyDiscreteField`:
  the level-set domain $\Omega = \{\mathbf{x} \mid \phi(\mathbf{x}) > 0\}$ and two-phase
  partially discrete image representation.
- `wendlandPsi33`, `rbfKernelMatrix`, `rbfLevelSet`, `discretizedPlsField`:
  Wendland's compactly supported $C^6$ radial basis kernel $\Psi(r) = (1-r)_+^8(32r^3+25r^2+8r+1)$
  and the discretized parametric level-set vector model.
- `diracDeltaPrinted`, `diracDeltaUnitMass`, `heavisideUnitMass`, `integral_diracDeltaUnitMass`,
  `hasDerivAt_heavisideUnitMass`, `integral_diracDeltaPrinted_one_fifth`: the compactly supported
  Dirac-delta and $C^1$ Heaviside approximations.
- `levelSetBoundary`, `abs_inner_grad_le_of_mem_levelSetBoundary`,
  `abs_inner_grad_le_of_mem_levelSetBoundary_of_contDiff`: the $\epsilon$-transition boundary
  $\partial_\epsilon\Omega = \{\mathbf{x} \mid h_\epsilon'(\phi(\mathbf{x})) > 0\}$ and its
  gradient-width inequality with explicit quadratic Taylor remainder.

## Source correspondence

- Section 1 (`main.tex` lines 71–107): Radon transform projection, pixel basis matrix $W$, and
  partially discrete decomposition into background $u_0$ and constant anomaly $u_1$.
- Section 2 (`main.tex` lines 115–147, Equation `(2)`): smooth Heaviside formulation and radial
  basis function kernel matrix $A(\boldsymbol{\chi}, \boldsymbol{\beta})$.
- Section 2.1 (`main.tex` lines 204–252, Equation `(5)`, Definition 2.1, Lemma 2.1): compactly
  supported Dirac-delta / Heaviside functions and the level-set boundary gradient relation.
- Section 4 (`main.tex` line 319): compactly supported Wendland radial basis function $\Psi(r)$.

## Formalization notes

- Equation `(5)` (`main.tex` lines 208–215) writes plateau breakpoints $\pm\mu\epsilon$ instead of
  $\pm(1-2\mu)\epsilon$ while using transition branches centered at $\mp(1-\mu)\epsilon$ with
  half-width $\mu\epsilon$ (full transition width $2\mu\epsilon$), producing a jump discontinuity
  and non-unit mass whenever $\mu \ne 1/3$ (for example, `integral_diracDeltaPrinted_one_fifth`
  proves $\int_{-1}^{1} \delta_{\mathrm{printed}, 1, 1/5}(t)\,\mathrm{d}t = 5/4 \ne 1$). Both
  `diracDeltaPrinted` and the continuous unit-mass `diracDeltaUnitMass` matching Figure 3 are
  formalized here.
- Section 1 (`main.tex` lines 94–106) assigns $u_0$ on $\Omega = \{\phi > 0\}$ and $u_1$ outside,
  whereas Section 2 (`main.tex` lines 120–122 and Equation `(2)`) uses $(1 - h(\phi)) u_0 +
  h(\phi) u_1$, assigning $u_1$ where $h(\phi) = 1$ ($\phi > 0$) and $u_0$ where $h(\phi) = 0$
  ($\phi < 0$). Both formulas are preserved separately as `sharpPartiallyDiscreteField` and
  `smoothPartiallyDiscreteField` / `discretizedPlsField`.
- Lemma 2.1 (`main.tex` lines 223–233) omits the quadratic Taylor remainder
  $\mathcal{O}(\|\mathbf{x}-\mathbf{x}_0\|^2)$; `abs_inner_grad_le_of_mem_levelSetBoundary` and
  `abs_inner_grad_le_of_mem_levelSetBoundary_of_contDiff` establish the exact inequality
  $|\langle \mathbf{x} - \mathbf{x}_0, \nabla\phi(\mathbf{x}_0)\rangle| \le \epsilon +
  \frac{L}{2}\|\mathbf{x} - \mathbf{x}_0\|^2$ for differentiable functions with $L$-Lipschitz
  gradient and for $C^2$ functions with second derivative bounded by $L$.
-/

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix Topology

namespace Papers.arxiv_1704_00568

public section

/-! ### 1. Continuous Radon Model and Partially Discrete Decomposition -/

/-- The unit square image domain $\mathcal{D} = [0,1]^2 \subset \mathbb{R}^2$. -/
def unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1}

/-- Definitional characterization of `unitSquareDomain`. -/
theorem unitSquareDomain_def :
    unitSquareDomain = {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1} := by rfl

/-- Membership characterization for `unitSquareDomain`. -/
@[simp, grind =]
theorem mem_unitSquareDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquareDomain ↔ x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1 := by rfl

/-- Tomographic line projection $p_i = \int_{\mathcal{D}} u(\mathbf{x})\delta(s_i -
\mathbf{n}(\theta_i)\cdot\mathbf{x})\,\mathrm{d}\mathbf{x}$ at shift `s` and angle `θ`. -/
noncomputable def radonProjection (u : EuclideanSpace ℝ (Fin 2) → ℝ) (θ s : ℝ) : ℝ :=
  MeasureTheory.realRadonTransform (unitSquareDomain.indicator u)
    (MeasureTheory.unitCircleMap θ) s

/-- Definitional unfolding of `radonProjection`. -/
theorem radonProjection_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) (θ s : ℝ) :
    radonProjection u θ s = MeasureTheory.realRadonTransform (unitSquareDomain.indicator u)
      (MeasureTheory.unitCircleMap θ) s := by rfl

/-- Entry $w_{ij}$ of the discretized Radon projection matrix $W$ for basis function `b`
centered at pixel nodes `xNode` and ray geometry `(θ i, s i)`. -/
noncomputable def radonSystemMatrix {m n : Type*}
    (b : EuclideanSpace ℝ (Fin 2) → ℝ) (xNode : n → EuclideanSpace ℝ (Fin 2))
    (θ s : m → ℝ) : Matrix m n ℝ :=
  fun i j ↦ radonProjection (fun x ↦ b (x - xNode j)) (θ i) (s i)

/-- Definitional entry formula for `radonSystemMatrix`. -/
theorem radonSystemMatrix_def {m n : Type*}
    (b : EuclideanSpace ℝ (Fin 2) → ℝ) (xNode : n → EuclideanSpace ℝ (Fin 2))
    (θ s : m → ℝ) (i : m) (j : n) :
    radonSystemMatrix b xNode θ s i j =
      radonProjection (fun x ↦ b (x - xNode j)) (θ i) (s i) := by rfl

/-- Discretization identity $\mathbf{p} = W \mathbf{u}$: when $u(\mathbf{x}) = \sum_j u_j
b(\mathbf{x} - \mathbf{x}_j)$ and each shifted basis function is integrable along ray `i`,
the continuous Radon projection equals `(radonSystemMatrix b xNode θ s *ᵥ u) i`. -/
theorem radonProjection_basis_expansion {m n : Type*} [Fintype n]
    (b : EuclideanSpace ℝ (Fin 2) → ℝ) (xNode : n → EuclideanSpace ℝ (Fin 2))
    (θ s : m → ℝ) (u : n → ℝ) (i : m)
    (hint : ∀ j : n, Integrable (fun t : ℝ ↦
      unitSquareDomain.indicator (fun x ↦ b (x - xNode j))
        (s i • (MeasureTheory.unitCircleMap (θ i)).1 +
          t • perpUnit2 (MeasureTheory.unitCircleMap (θ i)).1)) volume) :
    radonProjection (fun x ↦ ∑ j : n, u j * b (x - xNode j)) (θ i) (s i) =
      (radonSystemMatrix b xNode θ s *ᵥ u) i := by
  classical
  have hind : unitSquareDomain.indicator (fun x ↦ ∑ j : n, u j * b (x - xNode j)) =
      ∑ j : n, u j • unitSquareDomain.indicator (fun x ↦ b (x - xNode j)) := by
    ext x
    by_cases hx : x ∈ unitSquareDomain <;> simp [hx, Finset.sum_apply, smul_eq_mul]
  rw [radonProjection_def, hind, Matrix.mulVec, dotProduct]
  have hsum : ∀ (S : Finset n),
      (∀ j ∈ S, Integrable (fun t : ℝ ↦
        unitSquareDomain.indicator (fun x ↦ b (x - xNode j))
          (s i • (MeasureTheory.unitCircleMap (θ i)).1 +
            t • perpUnit2 (MeasureTheory.unitCircleMap (θ i)).1)) volume) →
      MeasureTheory.realRadonTransform
        (∑ j ∈ S, u j • unitSquareDomain.indicator (fun x ↦ b (x - xNode j)))
        (MeasureTheory.unitCircleMap (θ i)) (s i) =
      ∑ j ∈ S, radonSystemMatrix b xNode θ s i j * u j ∧
      Integrable (fun t : ℝ ↦
        (∑ j ∈ S, u j • unitSquareDomain.indicator (fun x ↦ b (x - xNode j)))
          (s i • (MeasureTheory.unitCircleMap (θ i)).1 +
            t • perpUnit2 (MeasureTheory.unitCircleMap (θ i)).1)) volume := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert a S ha ih =>
      intro hS
      obtain ⟨ih_eq, hS_int⟩ := ih (fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))
      have ha_int : Integrable (fun t : ℝ ↦
          (u a • unitSquareDomain.indicator (fun x ↦ b (x - xNode a)))
            (s i • (MeasureTheory.unitCircleMap (θ i)).1 +
              t • perpUnit2 (MeasureTheory.unitCircleMap (θ i)).1)) volume :=
        (hS a (Finset.mem_insert_self a S)).smul (u a)
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine ⟨?_, ?_⟩
      · rw [MeasureTheory.realRadonTransform_add _ _ ha_int hS_int,
          MeasureTheory.realRadonTransform_smul, ih_eq]
        simp only [radonSystemMatrix_def, radonProjection_def]
        ring
      · have hpair : (fun t : ℝ ↦
            (u a • unitSquareDomain.indicator (fun x ↦ b (x - xNode a)) +
              ∑ j ∈ S, u j • unitSquareDomain.indicator (fun x ↦ b (x - xNode j)))
              (s i • (MeasureTheory.unitCircleMap (θ i)).1 +
                t • perpUnit2 (MeasureTheory.unitCircleMap (θ i)).1)) =
            (fun t : ℝ ↦
              (u a • unitSquareDomain.indicator (fun x ↦ b (x - xNode a)))
                (s i • (MeasureTheory.unitCircleMap (θ i)).1 +
                  t • perpUnit2 (MeasureTheory.unitCircleMap (θ i)).1)) +
            (fun t : ℝ ↦
              (∑ j ∈ S, u j • unitSquareDomain.indicator (fun x ↦ b (x - xNode j)))
                (s i • (MeasureTheory.unitCircleMap (θ i)).1 +
                  t • perpUnit2 (MeasureTheory.unitCircleMap (θ i)).1)) := rfl
        rw [hpair]
        exact ha_int.add hS_int
  exact (hsum Finset.univ (fun j _ ↦ hint j)).1

/-- The level-set region $\Omega(\phi) = \{\mathbf{x} \mid \phi(\mathbf{x}) > 0\}$. -/
def levelSetDomain {α : Type*} (φ : α → ℝ) : Set α := {x | 0 < φ x}

/-- Definitional unfolding of `levelSetDomain`. -/
theorem levelSetDomain_def {α : Type*} (φ : α → ℝ) :
    levelSetDomain φ = {x | 0 < φ x} := by rfl

/-- Membership characterization for `levelSetDomain`. -/
@[simp, grind =]
theorem mem_levelSetDomain_iff {α : Type*} {φ : α → ℝ} {x : α} :
    x ∈ levelSetDomain φ ↔ 0 < φ x := by rfl

/-- Sharp partially discrete field taking background values $u_0(\mathbf{x})$ on
$\Omega(\phi)$ and constant anomaly value $u_1$ outside $\Omega(\phi)$. -/
noncomputable def sharpPartiallyDiscreteField {α : Type*} (φ u₀ : α → ℝ) (u₁ : ℝ)
    (x : α) : ℝ :=
  by classical exact if x ∈ levelSetDomain φ then u₀ x else u₁

/-- Definitional unfolding of `sharpPartiallyDiscreteField`. -/
theorem sharpPartiallyDiscreteField_def {α : Type*} (φ u₀ : α → ℝ) (u₁ : ℝ) (x : α) :
    sharpPartiallyDiscreteField φ u₀ u₁ x =
      by classical exact if x ∈ levelSetDomain φ then u₀ x else u₁ := by rfl

/-- Smooth level-set field $u(\mathbf{x}) = (1 - h(\phi(\mathbf{x}))) u_0(\mathbf{x}) +
h(\phi(\mathbf{x})) u_1$ using a regularized Heaviside profile `h`. -/
def smoothPartiallyDiscreteField {α : Type*} (h : ℝ → ℝ) (φ u₀ : α → ℝ) (u₁ : ℝ)
    (x : α) : ℝ :=
  (1 - h (φ x)) * u₀ x + h (φ x) * u₁

/-- Definitional unfolding of `smoothPartiallyDiscreteField`. -/
theorem smoothPartiallyDiscreteField_def {α : Type*} (h : ℝ → ℝ) (φ u₀ : α → ℝ) (u₁ : ℝ)
    (x : α) :
    smoothPartiallyDiscreteField h φ u₀ u₁ x =
      (1 - h (φ x)) * u₀ x + h (φ x) * u₁ := by rfl

/-- Where `h (φ x) = 0`, `smoothPartiallyDiscreteField` equals the background `u₀ x`. -/
@[simp, grind =]
theorem smoothPartiallyDiscreteField_of_heaviside_eq_zero {α : Type*} {h : ℝ → ℝ}
    {φ u₀ : α → ℝ} {u₁ : ℝ} {x : α} (hx : h (φ x) = 0) :
    smoothPartiallyDiscreteField h φ u₀ u₁ x = u₀ x := by
  simp [smoothPartiallyDiscreteField, hx]

/-- Where `h (φ x) = 1`, `smoothPartiallyDiscreteField` equals the anomaly value `u₁`. -/
@[simp, grind =]
theorem smoothPartiallyDiscreteField_of_heaviside_eq_one {α : Type*} {h : ℝ → ℝ}
    {φ u₀ : α → ℝ} {u₁ : ℝ} {x : α} (hx : h (φ x) = 1) :
    smoothPartiallyDiscreteField h φ u₀ u₁ x = u₁ := by
  simp [smoothPartiallyDiscreteField, hx]

/-! ### 2. Wendland RBF Kernel and Parametric Level-Set Discretization -/

/-- Wendland's compactly supported $C^6$ radial basis function
$\Psi(r) = (1 - r)_+^8 (32 r^3 + 25 r^2 + 8 r + 1)$. -/
def wendlandPsi33 (r : ℝ) : ℝ :=
  Wendland.wendlandTruncPow 8 r * (32 * r ^ 3 + 25 * r ^ 2 + 8 * r + 1)

/-- Definitional unfolding of `wendlandPsi33`. -/
theorem wendlandPsi33_def (r : ℝ) :
    wendlandPsi33 r =
      Wendland.wendlandTruncPow 8 r * (32 * r ^ 3 + 25 * r ^ 2 + 8 * r + 1) := by rfl

/-- `wendlandPsi33` vanishes for all $r \ge 1$. -/
@[simp, grind =]
theorem wendlandPsi33_of_one_le {r : ℝ} (hr : 1 ≤ r) : wendlandPsi33 r = 0 := by
  have hmax : max (1 - r) 0 = 0 := max_eq_right (sub_nonpos.mpr hr)
  rw [wendlandPsi33_def, Wendland.wendlandTruncPow_def, hmax]
  simp

/-- `wendlandPsi33` evaluates to $1$ at $r = 0$. -/
@[simp, grind =]
theorem wendlandPsi33_zero : wendlandPsi33 0 = 1 := by
  simp [wendlandPsi33]

/-- `wendlandPsi33` is nonnegative for all $r \ge 0$. -/
theorem wendlandPsi33_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ wendlandPsi33 r := by
  rw [wendlandPsi33_def, Wendland.wendlandTruncPow_def]
  refine mul_nonneg (pow_nonneg (le_max_right _ _) 8) ?_
  positivity

/-- `wendlandPsi33` is continuous on $\mathbb{R}$. -/
theorem continuous_wendlandPsi33 : Continuous wendlandPsi33 := by
  have h : wendlandPsi33 =
      fun r : ℝ ↦ max (1 - r) 0 ^ 8 * (32 * r ^ 3 + 25 * r ^ 2 + 8 * r + 1) := by
    ext r
    rw [wendlandPsi33_def, Wendland.wendlandTruncPow_def]
  rw [h]
  fun_prop

/-- RBF kernel matrix $A(\boldsymbol{\chi}, \boldsymbol{\beta})$ with entries
$a_{ij} = \Psi(\beta_j \|\mathbf{x}_i - \boldsymbol{\chi}_j\|_2)$. -/
noncomputable def rbfKernelMatrix {E : Type*} [SeminormedAddCommGroup E]
    {n n' : Type*} (ψ : ℝ → ℝ) (xGrid : n → E) (χ : n' → E) (β : n' → ℝ) :
    Matrix n n' ℝ :=
  fun i j ↦ ψ (β j * ‖xGrid i - χ j‖)

/-- Definitional entry formula for `rbfKernelMatrix`. -/
theorem rbfKernelMatrix_def {E : Type*} [SeminormedAddCommGroup E]
    {n n' : Type*} (ψ : ℝ → ℝ) (xGrid : n → E) (χ : n' → E) (β : n' → ℝ)
    (i : n) (j : n') :
    rbfKernelMatrix ψ xGrid χ β i j = ψ (β j * ‖xGrid i - χ j‖) := by rfl

/-- Parametric RBF level-set function
$\phi(\mathbf{x}) = \sum_{j=1}^{n'} \alpha_j
\Psi(\beta_j \|\mathbf{x} - \boldsymbol{\chi}_j\|_2)$. -/
noncomputable def rbfLevelSet {E : Type*} [SeminormedAddCommGroup E]
    {n' : Type*} [Fintype n'] (ψ : ℝ → ℝ) (χ : n' → E) (β α : n' → ℝ) (x : E) : ℝ :=
  ∑ j : n', α j * ψ (β j * ‖x - χ j‖)

/-- Definitional unfolding of `rbfLevelSet`. -/
theorem rbfLevelSet_def {E : Type*} [SeminormedAddCommGroup E]
    {n' : Type*} [Fintype n'] (ψ : ℝ → ℝ) (χ : n' → E) (β α : n' → ℝ) (x : E) :
    rbfLevelSet ψ χ β α x = ∑ j : n', α j * ψ (β j * ‖x - χ j‖) := by rfl

/-- Evaluating `rbfLevelSet` at grid point `xGrid i` equals `(A *ᵥ α) i`. -/
theorem rbfLevelSet_at_grid {E : Type*} [SeminormedAddCommGroup E]
    {n n' : Type*} [Fintype n'] (ψ : ℝ → ℝ) (xGrid : n → E) (χ : n' → E)
    (β α : n' → ℝ) (i : n) :
    rbfLevelSet ψ χ β α (xGrid i) = (rbfKernelMatrix ψ xGrid χ β *ᵥ α) i := by
  simp only [rbfLevelSet_def, rbfKernelMatrix_def, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Discretized parametric level-set model vector
$\mathbf{u} = (1 - h(A\boldsymbol{\alpha})) \odot \mathbf{u}_0 + h(A\boldsymbol{\alpha}) u_1$
(Equation `(2)`). -/
def discretizedPlsField {n n' : Type*} [Fintype n'] (h : ℝ → ℝ)
    (A : Matrix n n' ℝ) (α : n' → ℝ) (u₀ : n → ℝ) (u₁ : ℝ) : n → ℝ :=
  fun i ↦ (1 - h ((A *ᵥ α) i)) * u₀ i + h ((A *ᵥ α) i) * u₁

/-- Entrywise evaluation of `discretizedPlsField`. -/
@[simp, grind =]
theorem discretizedPlsField_apply {n n' : Type*} [Fintype n'] (h : ℝ → ℝ)
    (A : Matrix n n' ℝ) (α : n' → ℝ) (u₀ : n → ℝ) (u₁ : ℝ) (i : n) :
    discretizedPlsField h A α u₀ u₁ i =
      (1 - h ((A *ᵥ α) i)) * u₀ i + h ((A *ᵥ α) i) * u₁ := by rfl

/-! ### 3. Compactly Supported Dirac-Delta and Heaviside Approximations -/

/-- Piecewise trigonometric-linear Dirac-delta approximation printed in Equation `(5)`
(`main.tex` lines 208–215). -/
noncomputable def diracDeltaPrinted (ε μ x : ℝ) : ℝ :=
  if x ≤ -ε then 0
  else if x ≤ -μ * ε then
    (1 / (4 * (1 - μ) * ε)) *
      (1 + (x + (1 - μ) * ε) / (μ * ε) +
        (1 / Real.pi) * Real.sin (Real.pi * ((x + (1 - μ) * ε) / (μ * ε))))
  else if x ≤ μ * ε then
    1 / (2 * (1 - μ) * ε)
  else if x ≤ ε then
    (1 / (4 * (1 - μ) * ε)) *
      (1 - (x - (1 - μ) * ε) / (μ * ε) -
        (1 / Real.pi) * Real.sin (Real.pi * ((x - (1 - μ) * ε) / (μ * ε))))
  else 0

/-- Definitional unfolding of `diracDeltaPrinted`. -/
theorem diracDeltaPrinted_def (ε μ x : ℝ) :
    diracDeltaPrinted ε μ x =
      if x ≤ -ε then 0
      else if x ≤ -μ * ε then
        (1 / (4 * (1 - μ) * ε)) *
          (1 + (x + (1 - μ) * ε) / (μ * ε) +
            (1 / Real.pi) * Real.sin (Real.pi * ((x + (1 - μ) * ε) / (μ * ε))))
      else if x ≤ μ * ε then
        1 / (2 * (1 - μ) * ε)
      else if x ≤ ε then
        (1 / (4 * (1 - μ) * ε)) *
          (1 - (x - (1 - μ) * ε) / (μ * ε) -
            (1 / Real.pi) * Real.sin (Real.pi * ((x - (1 - μ) * ε) / (μ * ε))))
      else 0 := by rfl

/-- `diracDeltaPrinted` vanishes for $x \le -\epsilon$. -/
@[simp, grind =]
theorem diracDeltaPrinted_of_le_neg (ε μ : ℝ) {x : ℝ} (hx : x ≤ -ε) :
    diracDeltaPrinted ε μ x = 0 := by
  simp [diracDeltaPrinted, hx]

private lemma one_sub_one_sub_div_eq_one {ε μ : ℝ} (hε : 0 < ε) (hμ0 : 0 < μ) :
    (ε - (1 - μ) * ε) / (μ * ε) = 1 := by
  have hne : μ * ε ≠ 0 := mul_ne_zero hμ0.ne' hε.ne'
  field_simp [hne]
  ring

/-- `diracDeltaPrinted` vanishes for $x \ge \epsilon$ when $\epsilon > 0$ and $\mu \in (0, 1)$. -/
@[simp, grind =]
theorem diracDeltaPrinted_of_ge {ε μ x : ℝ} (hε : 0 < ε) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hx : ε ≤ x) :
    diracDeltaPrinted ε μ x = 0 := by
  have h1 : ¬ x ≤ -ε := by linarith
  have h2 : ¬ x ≤ -μ * ε := by nlinarith
  have h3 : ¬ x ≤ μ * ε := by nlinarith
  rcases eq_or_lt_of_le hx with rfl | hgt
  · rw [diracDeltaPrinted_def, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
      ite_eq_left le_rfl, one_sub_one_sub_div_eq_one hε hμ0, mul_one, Real.sin_pi]
    ring
  · rw [diracDeltaPrinted_def, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
      ite_eq_right (not_le_of_gt hgt)]

/-- Unit-mass compactly supported Dirac-delta approximation with plateau $[-(1-2\mu)\epsilon,
(1-2\mu)\epsilon]$ and cosine transitions of width $2\mu\epsilon$ (matching Figure 3(a)–(b)). -/
noncomputable def diracDeltaUnitMass (ε μ x : ℝ) : ℝ :=
  if x ≤ -ε then 0
  else if x ≤ -(1 - 2 * μ) * ε then
    (1 / (4 * (1 - μ) * ε)) *
      (1 + (x + (1 - μ) * ε) / (μ * ε) +
        (1 / Real.pi) * Real.sin (Real.pi * ((x + (1 - μ) * ε) / (μ * ε))))
  else if x ≤ (1 - 2 * μ) * ε then
    1 / (2 * (1 - μ) * ε)
  else if x ≤ ε then
    (1 / (4 * (1 - μ) * ε)) *
      (1 - (x - (1 - μ) * ε) / (μ * ε) -
        (1 / Real.pi) * Real.sin (Real.pi * ((x - (1 - μ) * ε) / (μ * ε))))
  else 0

/-- Definitional unfolding of `diracDeltaUnitMass`. -/
theorem diracDeltaUnitMass_def (ε μ x : ℝ) :
    diracDeltaUnitMass ε μ x =
      if x ≤ -ε then 0
      else if x ≤ -(1 - 2 * μ) * ε then
        (1 / (4 * (1 - μ) * ε)) *
          (1 + (x + (1 - μ) * ε) / (μ * ε) +
            (1 / Real.pi) * Real.sin (Real.pi * ((x + (1 - μ) * ε) / (μ * ε))))
      else if x ≤ (1 - 2 * μ) * ε then
        1 / (2 * (1 - μ) * ε)
      else if x ≤ ε then
        (1 / (4 * (1 - μ) * ε)) *
          (1 - (x - (1 - μ) * ε) / (μ * ε) -
            (1 / Real.pi) * Real.sin (Real.pi * ((x - (1 - μ) * ε) / (μ * ε))))
      else 0 := by rfl

/-- `diracDeltaUnitMass` vanishes for $x \le -\epsilon$. -/
@[simp, grind =]
theorem diracDeltaUnitMass_of_le_neg (ε μ : ℝ) {x : ℝ} (hx : x ≤ -ε) :
    diracDeltaUnitMass ε μ x = 0 := by
  simp [diracDeltaUnitMass, hx]

/-- `diracDeltaUnitMass` vanishes for $x \ge \epsilon$ when $\epsilon > 0$, $\mu > 0$,
and $2\mu < 1$. -/
@[simp, grind =]
theorem diracDeltaUnitMass_of_ge {ε μ x : ℝ} (hε : 0 < ε) (hμ0 : 0 < μ) (hμ1 : 2 * μ < 1)
    (hx : ε ≤ x) :
    diracDeltaUnitMass ε μ x = 0 := by
  have h1 : ¬ x ≤ -ε := by linarith
  have h2 : ¬ x ≤ -(1 - 2 * μ) * ε := by nlinarith
  have h3 : ¬ x ≤ (1 - 2 * μ) * ε := by nlinarith
  rcases eq_or_lt_of_le hx with rfl | hgt
  · rw [diracDeltaUnitMass_def, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
      ite_eq_left le_rfl, one_sub_one_sub_div_eq_one hε hμ0, mul_one, Real.sin_pi]
    ring
  · rw [diracDeltaUnitMass_def, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
      ite_eq_right (not_le_of_gt hgt)]

/-- Closed-form $C^1$ compactly supported Heaviside approximation $h_{\epsilon,\mu}(x) =
\int_{-\epsilon}^x \delta_{\epsilon,\mu}(t)\,\mathrm{d}t$ corresponding to `diracDeltaUnitMass`. -/
noncomputable def heavisideUnitMass (ε μ x : ℝ) : ℝ :=
  if x ≤ -ε then 0
  else if x ≤ -(1 - 2 * μ) * ε then
    let u := (x + (1 - μ) * ε) / (μ * ε)
    (μ / (4 * (1 - μ))) * (1 / 2 + u + u ^ 2 / 2 - (1 + Real.cos (Real.pi * u)) / Real.pi ^ 2)
  else if x ≤ (1 - 2 * μ) * ε then
    1 / 2 + x / (2 * (1 - μ) * ε)
  else if x ≤ ε then
    let v := (x - (1 - μ) * ε) / (μ * ε)
    1 - (μ / (4 * (1 - μ))) *
      (1 / 2 - v + v ^ 2 / 2 - (1 + Real.cos (Real.pi * v)) / Real.pi ^ 2)
  else 1

/-- Definitional unfolding of `heavisideUnitMass`. -/
theorem heavisideUnitMass_def (ε μ x : ℝ) :
    heavisideUnitMass ε μ x =
      if x ≤ -ε then 0
      else if x ≤ -(1 - 2 * μ) * ε then
        let u := (x + (1 - μ) * ε) / (μ * ε)
        (μ / (4 * (1 - μ))) * (1 / 2 + u + u ^ 2 / 2 - (1 + Real.cos (Real.pi * u)) / Real.pi ^ 2)
      else if x ≤ (1 - 2 * μ) * ε then
        1 / 2 + x / (2 * (1 - μ) * ε)
      else if x ≤ ε then
        let v := (x - (1 - μ) * ε) / (μ * ε)
        1 - (μ / (4 * (1 - μ))) *
          (1 / 2 - v + v ^ 2 / 2 - (1 + Real.cos (Real.pi * v)) / Real.pi ^ 2)
      else 1 := by rfl

/-- `heavisideUnitMass` vanishes for $x \le -\epsilon$. -/
@[simp, grind =]
theorem heavisideUnitMass_of_le_neg (ε μ : ℝ) {x : ℝ} (hx : x ≤ -ε) :
    heavisideUnitMass ε μ x = 0 := by
  simp [heavisideUnitMass, hx]

/-- `heavisideUnitMass` equals $1$ for $x \ge \epsilon$ when $\epsilon > 0$ and $0 < 2\mu < 1$. -/
@[simp, grind =]
theorem heavisideUnitMass_of_ge {ε μ x : ℝ} (hε : 0 < ε) (hμ0 : 0 < μ) (hμ1 : 2 * μ < 1)
    (hx : ε ≤ x) :
    heavisideUnitMass ε μ x = 1 := by
  have h1 : ¬ x ≤ -ε := by linarith
  have h2 : ¬ x ≤ -(1 - 2 * μ) * ε := by nlinarith
  have h3 : ¬ x ≤ (1 - 2 * μ) * ε := by nlinarith
  rcases eq_or_lt_of_le hx with rfl | hgt
  · rw [heavisideUnitMass_def, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
      ite_eq_left le_rfl]
    dsimp only
    rw [one_sub_one_sub_div_eq_one hε hμ0, mul_one, Real.cos_pi]
    ring
  · rw [heavisideUnitMass_def, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
      ite_eq_right (not_le_of_gt hgt)]

/-- `heavisideUnitMass` evaluates to $1/2$ at $x = 0$ when $\epsilon > 0$ and $2\mu < 1$. -/
@[simp, grind =]
theorem heavisideUnitMass_zero {ε μ : ℝ} (hε : 0 < ε) (hμ1 : 2 * μ < 1) :
    heavisideUnitMass ε μ 0 = 1 / 2 := by
  have h1 : ¬ (0 : ℝ) ≤ -ε := by linarith
  have h2 : ¬ (0 : ℝ) ≤ -(1 - 2 * μ) * ε := by nlinarith
  have h3 : (0 : ℝ) ≤ (1 - 2 * μ) * ε := by nlinarith
  rw [heavisideUnitMass_def, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
  ring

private lemma hasDerivAt_left_branch {ε μ x : ℝ} (hε : 0 < ε) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    HasDerivAt (fun t : ℝ ↦
      let u := (t + (1 - μ) * ε) / (μ * ε)
      (μ / (4 * (1 - μ))) * (1 / 2 + u + u ^ 2 / 2 - (1 + Real.cos (Real.pi * u)) / Real.pi ^ 2))
      ((1 / (4 * (1 - μ) * ε)) *
        (1 + (x + (1 - μ) * ε) / (μ * ε) +
          (1 / Real.pi) * Real.sin (Real.pi * ((x + (1 - μ) * ε) / (μ * ε))))) x := by
  have hμε : μ * ε ≠ 0 := mul_ne_zero hμ0.ne' hε.ne'
  have h1m : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ1.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let u : ℝ → ℝ := fun t ↦ (t + (1 - μ) * ε) / (μ * ε)
  have hu : HasDerivAt u (1 / (μ * ε)) x := by
    simpa [u] using ((hasDerivAt_id' x).add_const ((1 - μ) * ε)).div_const (μ * ε)
  have hu2 : HasDerivAt (fun t ↦ u t ^ 2 / 2) (u x * (1 / (μ * ε))) x := by
    convert ((hu.pow 2).div_const 2) using 1
    ring
  have hcos : HasDerivAt (fun t ↦ (1 + Real.cos (Real.pi * u t)) / Real.pi ^ 2)
      ((-Real.sin (Real.pi * u x) * (Real.pi * (1 / (μ * ε)))) / Real.pi ^ 2) x := by
    have hinner : HasDerivAt (fun t ↦ Real.pi * u t) (Real.pi * (1 / (μ * ε))) x :=
      hu.const_mul Real.pi
    exact ((hinner.cos).const_add 1).div_const (Real.pi ^ 2)
  have hcomb := (((hu.const_add (1 / 2 : ℝ)).add hu2).sub hcos).const_mul (μ / (4 * (1 - μ)))
  convert hcomb using 1
  dsimp only [u]
  field_simp [hμε, h1m, hpi]
  ring

private lemma hasDerivAt_right_branch {ε μ x : ℝ} (hε : 0 < ε) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    HasDerivAt (fun t : ℝ ↦
      let v := (t - (1 - μ) * ε) / (μ * ε)
      1 - (μ / (4 * (1 - μ))) *
        (1 / 2 - v + v ^ 2 / 2 - (1 + Real.cos (Real.pi * v)) / Real.pi ^ 2))
      ((1 / (4 * (1 - μ) * ε)) *
        (1 - (x - (1 - μ) * ε) / (μ * ε) -
          (1 / Real.pi) * Real.sin (Real.pi * ((x - (1 - μ) * ε) / (μ * ε))))) x := by
  have hμε : μ * ε ≠ 0 := mul_ne_zero hμ0.ne' hε.ne'
  have h1m : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ1.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let v : ℝ → ℝ := fun t ↦ (t - (1 - μ) * ε) / (μ * ε)
  have hv : HasDerivAt v (1 / (μ * ε)) x := by
    simpa [v] using ((hasDerivAt_id' x).sub_const ((1 - μ) * ε)).div_const (μ * ε)
  have hv2 : HasDerivAt (fun t ↦ v t ^ 2 / 2) (v x * (1 / (μ * ε))) x := by
    convert ((hv.pow 2).div_const 2) using 1
    ring
  have hcos : HasDerivAt (fun t ↦ (1 + Real.cos (Real.pi * v t)) / Real.pi ^ 2)
      ((-Real.sin (Real.pi * v x) * (Real.pi * (1 / (μ * ε)))) / Real.pi ^ 2) x := by
    have hinner : HasDerivAt (fun t ↦ Real.pi * v t) (Real.pi * (1 / (μ * ε))) x :=
      hv.const_mul Real.pi
    exact ((hinner.cos).const_add 1).div_const (Real.pi ^ 2)
  have hcomb := (((hv.const_sub (1 / 2 : ℝ)).add hv2).sub hcos).const_mul (μ / (4 * (1 - μ)))
  have hsub := hcomb.const_sub 1
  convert hsub using 1
  dsimp only [v]
  field_simp [hμε, h1m, hpi]
  ring

private lemma hasDerivAt_piecewise_stitch {f₁ f₂ : ℝ → ℝ} {d c : ℝ}
    (hf₁ : HasDerivAt f₁ d c) (hf₂ : HasDerivAt f₂ d c) (heq : f₁ c = f₂ c) :
    HasDerivAt (fun t ↦ if t ≤ c then f₁ t else f₂ t) d c := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 := hasDerivAt_iff_tendsto_slope.mp hf₁
  have h2 := hasDerivAt_iff_tendsto_slope.mp hf₂
  rw [Metric.tendsto_nhds] at h1 h2 ⊢
  intro δ hδ
  filter_upwards [h1 δ hδ, h2 δ hδ] with t ht1 ht2
  simp only [slope_def_field] at ht1 ht2 ⊢
  rw [ite_eq_left le_rfl]
  split_ifs with htc
  · exact ht1
  · rw [heq]
    exact ht2

private lemma hasDerivAt_ite_le {f₁ f₂ f₁' f₂' : ℝ → ℝ} {c x : ℝ}
    (hf₁ : ∀ y, HasDerivAt f₁ (f₁' y) y) (hf₂ : ∀ y, HasDerivAt f₂ (f₂' y) y)
    (hval : f₁ c = f₂ c) (hder : f₁' c = f₂' c) :
    HasDerivAt (fun t ↦ if t ≤ c then f₁ t else f₂ t) (if x ≤ c then f₁' x else f₂' x) x := by
  rcases lt_trichotomy x c with hlt | h_eq | hgt
  · rw [ite_eq_left hlt.le]
    refine (hf₁ x).congr_of_eventuallyEq ?_
    filter_upwards [eventually_le_nhds hlt] with t ht
    exact ite_eq_left ht
  · subst h_eq
    rw [ite_eq_left le_rfl]
    refine hasDerivAt_piecewise_stitch (hf₁ x) ?_ hval
    rw [hder]
    exact hf₂ x
  · rw [ite_eq_right (not_le_of_gt hgt)]
    refine (hf₂ x).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hgt] with t ht
    exact ite_eq_right (not_le_of_gt ht)

/-- `heavisideUnitMass ε μ` is differentiable everywhere on $\mathbb{R}$ with derivative
`diracDeltaUnitMass ε μ`. -/
theorem hasDerivAt_heavisideUnitMass {ε μ : ℝ} (hε : 0 < ε) (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2)
    (x : ℝ) :
    HasDerivAt (heavisideUnitMass ε μ) (diracDeltaUnitMass ε μ x) x := by
  have h1m : 1 - μ ≠ 0 := by linarith
  have hμε : μ * ε ≠ 0 := mul_ne_zero hμ0.ne' hε.ne'
  have h1mε : 2 * (1 - μ) * ε ≠ 0 := by positivity
  let b1 : ℝ → ℝ := fun _ ↦ 0
  let d1 : ℝ → ℝ := fun _ ↦ 0
  let b2 : ℝ → ℝ := fun t ↦
    let u := (t + (1 - μ) * ε) / (μ * ε)
    (μ / (4 * (1 - μ))) * (1 / 2 + u + u ^ 2 / 2 - (1 + Real.cos (Real.pi * u)) / Real.pi ^ 2)
  let d2 : ℝ → ℝ := fun t ↦
    (1 / (4 * (1 - μ) * ε)) *
      (1 + (t + (1 - μ) * ε) / (μ * ε) +
        (1 / Real.pi) * Real.sin (Real.pi * ((t + (1 - μ) * ε) / (μ * ε))))
  let b3 : ℝ → ℝ := fun t ↦ 1 / 2 + t / (2 * (1 - μ) * ε)
  let d3 : ℝ → ℝ := fun _ ↦ 1 / (2 * (1 - μ) * ε)
  let b4 : ℝ → ℝ := fun t ↦
    let v := (t - (1 - μ) * ε) / (μ * ε)
    1 - (μ / (4 * (1 - μ))) *
      (1 / 2 - v + v ^ 2 / 2 - (1 + Real.cos (Real.pi * v)) / Real.pi ^ 2)
  let d4 : ℝ → ℝ := fun t ↦
    (1 / (4 * (1 - μ) * ε)) *
      (1 - (t - (1 - μ) * ε) / (μ * ε) -
        (1 / Real.pi) * Real.sin (Real.pi * ((t - (1 - μ) * ε) / (μ * ε))))
  let b5 : ℝ → ℝ := fun _ ↦ 1
  let d5 : ℝ → ℝ := fun _ ↦ 0
  have hd1 : ∀ y, HasDerivAt b1 (d1 y) y := fun y ↦ hasDerivAt_const y (0 : ℝ)
  have hd2 : ∀ y, HasDerivAt b2 (d2 y) y := fun y ↦ hasDerivAt_left_branch hε hμ0 (by linarith)
  have hd3 : ∀ y, HasDerivAt b3 (d3 y) y := fun y ↦ by
    simpa [b3, d3] using ((hasDerivAt_id' y).div_const (2 * (1 - μ) * ε)).const_add (1 / 2 : ℝ)
  have hd4 : ∀ y, HasDerivAt b4 (d4 y) y := fun y ↦ hasDerivAt_right_branch hε hμ0 (by linarith)
  have hd5 : ∀ y, HasDerivAt b5 (d5 y) y := fun y ↦ hasDerivAt_const y (1 : ℝ)
  have h45 : ∀ y, HasDerivAt (fun t ↦ if t ≤ ε then b4 t else b5 t)
      (if y ≤ ε then d4 y else d5 y) y := fun y ↦
    hasDerivAt_ite_le (c := ε) (x := y) hd4 hd5
      (by
        dsimp only [b4, b5]
        have hdiv : (ε - (1 - μ) * ε) / (μ * ε) = 1 := by field_simp [hμε]; ring
        rw [hdiv, mul_one, Real.cos_pi]
        ring)
      (by
        dsimp only [d4, d5]
        have hdiv : (ε - (1 - μ) * ε) / (μ * ε) = 1 := by field_simp [hμε]; ring
        rw [hdiv, mul_one, Real.sin_pi]
        ring)
  have h345 : ∀ y, HasDerivAt
      (fun t ↦ if t ≤ (1 - 2 * μ) * ε then b3 t else if t ≤ ε then b4 t else b5 t)
      (if y ≤ (1 - 2 * μ) * ε then d3 y else if y ≤ ε then d4 y else d5 y) y := fun y ↦
    hasDerivAt_ite_le (c := (1 - 2 * μ) * ε) (x := y) hd3 h45
      (by
        rw [ite_eq_left (by nlinarith : (1 - 2 * μ) * ε ≤ ε)]
        dsimp only [b3, b4]
        have hdiv : ((1 - 2 * μ) * ε - (1 - μ) * ε) / (μ * ε) = -1 := by field_simp [hμε]; ring
        rw [hdiv, mul_neg_one, Real.cos_neg, Real.cos_pi]
        field_simp [h1mε]
        ring)
      (by
        rw [ite_eq_left (by nlinarith : (1 - 2 * μ) * ε ≤ ε)]
        dsimp only [d3, d4]
        have hdiv : ((1 - 2 * μ) * ε - (1 - μ) * ε) / (μ * ε) = -1 := by field_simp [hμε]; ring
        rw [hdiv, mul_neg_one, Real.sin_neg, Real.sin_pi]
        field_simp [h1mε]
        ring)
  have h2345 : ∀ y, HasDerivAt
      (fun t ↦ if t ≤ -(1 - 2 * μ) * ε then b2 t
        else if t ≤ (1 - 2 * μ) * ε then b3 t else if t ≤ ε then b4 t else b5 t)
      (if y ≤ -(1 - 2 * μ) * ε then d2 y
        else if y ≤ (1 - 2 * μ) * ε then d3 y else if y ≤ ε then d4 y else d5 y) y := fun y ↦
    hasDerivAt_ite_le (c := -(1 - 2 * μ) * ε) (x := y) hd2 h345
      (by
        rw [ite_eq_left (by nlinarith : -(1 - 2 * μ) * ε ≤ (1 - 2 * μ) * ε)]
        dsimp only [b2, b3]
        have hdiv : (-(1 - 2 * μ) * ε + (1 - μ) * ε) / (μ * ε) = 1 := by field_simp [hμε]; ring
        rw [hdiv, mul_one, Real.cos_pi]
        field_simp [h1mε]
        ring)
      (by
        rw [ite_eq_left (by nlinarith : -(1 - 2 * μ) * ε ≤ (1 - 2 * μ) * ε)]
        dsimp only [d2, d3]
        have hdiv : (-(1 - 2 * μ) * ε + (1 - μ) * ε) / (μ * ε) = 1 := by field_simp [hμε]; ring
        rw [hdiv, mul_one, Real.sin_pi]
        field_simp [h1mε]
        ring)
  exact hasDerivAt_ite_le (c := -ε) (x := x) hd1 h2345
    (by
      rw [ite_eq_left (by nlinarith : -ε ≤ -(1 - 2 * μ) * ε)]
      dsimp only [b1, b2]
      have hdiv : (-ε + (1 - μ) * ε) / (μ * ε) = -1 := by field_simp [hμε]; ring
      rw [hdiv, mul_neg_one, Real.cos_neg, Real.cos_pi]
      ring)
    (by
      rw [ite_eq_left (by nlinarith : -ε ≤ -(1 - 2 * μ) * ε)]
      dsimp only [d1, d2]
      have hdiv : (-ε + (1 - μ) * ε) / (μ * ε) = -1 := by field_simp [hμε]; ring
      rw [hdiv, mul_neg_one, Real.sin_neg, Real.sin_pi]
      ring)

/-- `diracDeltaUnitMass ε μ` is continuous everywhere on $\mathbb{R}$. -/
theorem continuous_diracDeltaUnitMass {ε μ : ℝ} (hε : 0 < ε) (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2) :
    Continuous (diracDeltaUnitMass ε μ) := by
  have h1m : 1 - μ ≠ 0 := by linarith
  have hμε : μ * ε ≠ 0 := mul_ne_zero hμ0.ne' hε.ne'
  have h1mε : 2 * (1 - μ) * ε ≠ 0 := by positivity
  refine Continuous.if (fun a ha ↦ ?_) continuous_const ?_
  · change a ∈ frontier (Iic (-ε)) at ha
    rw [frontier_Iic, mem_singleton_iff] at ha
    have hlt : -ε < -(1 - 2 * μ) * ε := by nlinarith
    rw [ha, ite_eq_left hlt.le]
    have hdiv : (-ε + (1 - μ) * ε) / (μ * ε) = -1 := by field_simp [hμε]; ring
    rw [hdiv, mul_neg_one, Real.sin_neg, Real.sin_pi]
    ring
  · refine Continuous.if (fun a ha ↦ ?_) (by fun_prop) ?_
    · change a ∈ frontier (Iic (-(1 - 2 * μ) * ε)) at ha
      rw [frontier_Iic, mem_singleton_iff] at ha
      have hlt : -(1 - 2 * μ) * ε < (1 - 2 * μ) * ε := by nlinarith
      rw [ha, ite_eq_left hlt.le]
      have hdiv : (-(1 - 2 * μ) * ε + (1 - μ) * ε) / (μ * ε) = 1 := by field_simp [hμε]; ring
      rw [hdiv, mul_one, Real.sin_pi]
      field_simp [h1mε]
      ring
    · refine Continuous.if (fun a ha ↦ ?_) continuous_const ?_
      · change a ∈ frontier (Iic ((1 - 2 * μ) * ε)) at ha
        rw [frontier_Iic, mem_singleton_iff] at ha
        have hlt : (1 - 2 * μ) * ε < ε := by nlinarith
        rw [ha, ite_eq_left hlt.le]
        have hdiv : ((1 - 2 * μ) * ε - (1 - μ) * ε) / (μ * ε) = -1 := by field_simp [hμε]; ring
        rw [hdiv, mul_neg_one, Real.sin_neg, Real.sin_pi]
        field_simp [h1mε]
        ring
      · refine Continuous.if (fun a ha ↦ ?_) (by fun_prop) continuous_const
        change a ∈ frontier (Iic ε) at ha
        rw [frontier_Iic, mem_singleton_iff] at ha
        rw [ha]
        have hdiv : (ε - (1 - μ) * ε) / (μ * ε) = 1 := by field_simp [hμε]; ring
        rw [hdiv, mul_one, Real.sin_pi]
        ring

/-- `diracDeltaUnitMass` has unit integral $\int_{-\epsilon}^{\epsilon} \delta_{\epsilon,\mu}(t)\,
\mathrm{d}t = 1$ for every $\epsilon > 0$ and $\mu \in (0, 1/2)$. -/
theorem integral_diracDeltaUnitMass {ε μ : ℝ} (hε : 0 < ε) (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2) :
    ∫ t in (-ε)..ε, diracDeltaUnitMass ε μ t = 1 := by
  have hderiv : ∀ t ∈ uIcc (-ε) ε,
      HasDerivAt (heavisideUnitMass ε μ) (diracDeltaUnitMass ε μ t) t :=
    fun t _ ↦ hasDerivAt_heavisideUnitMass hε hμ0 hμ1 t
  have hint : IntervalIntegrable (diracDeltaUnitMass ε μ) volume (-ε) ε :=
    (continuous_diracDeltaUnitMass hε hμ0 hμ1).intervalIntegrable (-ε) ε
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    heavisideUnitMass_of_ge hε hμ0 (by linarith) le_rfl,
    heavisideUnitMass_of_le_neg ε μ le_rfl, sub_zero]

private lemma one_add_s_add_sin_div_pi_pos {s : ℝ} (hs0 : -1 < s) (hs1 : s ≤ 1) :
    0 < 1 + s + (1 / Real.pi) * Real.sin (Real.pi * s) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases le_or_gt s 0 with hle0 | hgt0
  · have hsin_eq : Real.sin (Real.pi * s) = -Real.sin (Real.pi * (s + 1)) := by
      have : Real.pi * (s + 1) = Real.pi * s + Real.pi := by ring
      rw [this, Real.sin_add_pi, neg_neg]
    have h0 : 0 < Real.pi * (s + 1) := by nlinarith
    have hlt : Real.sin (Real.pi * (s + 1)) < Real.pi * (s + 1) := Real.sin_lt h0
    have hdiv : Real.sin (Real.pi * (s + 1)) / Real.pi < s + 1 :=
      (div_lt_iff₀ hpi).mpr (by linarith [mul_comm Real.pi (s + 1)])
    have hrew : 1 + s + (1 / Real.pi) * Real.sin (Real.pi * s) =
        (s + 1) - Real.sin (Real.pi * (s + 1)) / Real.pi := by
      rw [hsin_eq]
      ring
    linarith
  · have hsin_nonneg : 0 ≤ Real.sin (Real.pi * s) :=
      Real.sin_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
    have hdiv_nonneg : 0 ≤ (1 / Real.pi) * Real.sin (Real.pi * s) := by positivity
    linarith

/-- Strict positivity equivalence for `diracDeltaUnitMass`:
$\delta_{\epsilon,\mu}(x) > 0 \iff |x| < \epsilon$. -/
theorem diracDeltaUnitMass_pos_iff {ε μ x : ℝ} (hε : 0 < ε) (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2) :
    0 < diracDeltaUnitMass ε μ x ↔ |x| < ε := by
  rw [abs_lt]
  constructor
  · intro hpos
    constructor
    · by_contra hle
      push Not at hle
      rw [diracDeltaUnitMass_of_le_neg ε μ hle] at hpos
      exact lt_irrefl 0 hpos
    · by_contra hge
      push Not at hge
      rw [diracDeltaUnitMass_of_ge hε hμ0 (by linarith) hge] at hpos
      exact lt_irrefl 0 hpos
  · rintro ⟨hgt, hlt⟩
    have h1m : 0 < 1 - μ := by linarith
    have hμε : 0 < μ * ε := mul_pos hμ0 hε
    rw [diracDeltaUnitMass_def, ite_eq_right (not_le_of_gt hgt)]
    split_ifs with hx2 hx3 hx4
    · refine mul_pos (by positivity) ?_
      set s := (x + (1 - μ) * ε) / (μ * ε)
      have hs0 : -1 < s := by
        rw [lt_div_iff₀ hμε]
        linarith
      have hs1 : s ≤ 1 := by
        rw [div_le_iff₀ hμε]
        nlinarith
      exact one_add_s_add_sin_div_pi_pos hs0 hs1
    · positivity
    · refine mul_pos (by positivity) ?_
      set s := -(x - (1 - μ) * ε) / (μ * ε)
      have hs0 : -1 < s := by
        rw [lt_div_iff₀ hμε]
        linarith
      have hs1 : s ≤ 1 := by
        rw [div_le_iff₀ hμε]
        nlinarith
      have hlin : 1 - (x - (1 - μ) * ε) / (μ * ε) = 1 + s := by dsimp [s]; ring
      have hsin : -((1 / Real.pi) * Real.sin (Real.pi * ((x - (1 - μ) * ε) / (μ * ε)))) =
          (1 / Real.pi) * Real.sin (Real.pi * s) := by
        have harg : Real.pi * ((x - (1 - μ) * ε) / (μ * ε)) = -(Real.pi * s) := by
          dsimp [s]; ring
        rw [harg, Real.sin_neg]
        ring
      linarith [one_add_s_add_sin_div_pi_pos hs0 hs1]
    · exact False.elim (hx4 hlt.le)

/-- Exact total integral of the printed Equation `(5)` formula at $\epsilon = 1, \mu = 1/5$:
$\int_{-1}^{1} \delta_{\mathrm{printed}, 1, 1/5}(t)\,\mathrm{d}t = 5/4 \ne 1$. -/
theorem integral_diracDeltaPrinted_one_fifth :
    ∫ t in (-1 : ℝ)..1, diracDeltaPrinted 1 (1 / 5) t = 5 / 4 := by
  let b2 : ℝ → ℝ := fun t ↦
    let u := (t + (1 - 1 / 5) * 1) / ((1 / 5) * 1)
    ((1 / 5) / (4 * (1 - 1 / 5))) *
      (1 / 2 + u + u ^ 2 / 2 - (1 + Real.cos (Real.pi * u)) / Real.pi ^ 2)
  let d2 : ℝ → ℝ := fun t ↦
    (1 / (4 * (1 - 1 / 5) * 1)) *
      (1 + (t + (1 - 1 / 5) * 1) / ((1 / 5) * 1) +
        (1 / Real.pi) * Real.sin (Real.pi * ((t + (1 - 1 / 5) * 1) / ((1 / 5) * 1))))
  let b4 : ℝ → ℝ := fun t ↦
    let v := (t - (1 - 1 / 5) * 1) / ((1 / 5) * 1)
    1 - ((1 / 5) / (4 * (1 - 1 / 5))) *
      (1 / 2 - v + v ^ 2 / 2 - (1 + Real.cos (Real.pi * v)) / Real.pi ^ 2)
  let d4 : ℝ → ℝ := fun t ↦
    (1 / (4 * (1 - 1 / 5) * 1)) *
      (1 - (t - (1 - 1 / 5) * 1) / ((1 / 5) * 1) -
        (1 / Real.pi) * Real.sin (Real.pi * ((t - (1 - 1 / 5) * 1) / ((1 / 5) * 1))))
  have hd2_cont : Continuous d2 := by dsimp only [d2]; fun_prop
  have hd4_cont : Continuous d4 := by dsimp only [d4]; fun_prop
  have hcos3 : Real.cos (Real.pi * (3 : ℝ)) = -1 := by
    have harg : Real.pi * (3 : ℝ) = Real.pi + 2 * Real.pi := by ring
    rw [harg, Real.cos_add_two_pi, Real.cos_pi]
  have hcos_neg3 : Real.cos (Real.pi * (-3 : ℝ)) = -1 := by
    have harg : Real.pi * (-3 : ℝ) = -(Real.pi * (3 : ℝ)) := by ring
    rw [harg, Real.cos_neg, hcos3]
  have heq1 : ∀ t ∈ uIoc (-1 : ℝ) (-1 / 5), diracDeltaPrinted 1 (1 / 5) t = d2 t := by
    intro t ht
    rw [uIoc_of_le (by norm_num)] at ht
    rw [diracDeltaPrinted_def, ite_eq_right (not_le_of_gt ht.1), ite_eq_left (by linarith [ht.2])]
  have heq2 : ∀ t ∈ uIoc (-1 / 5 : ℝ) (1 / 5), diracDeltaPrinted 1 (1 / 5) t = 5 / 8 := by
    intro t ht
    rw [uIoc_of_le (by norm_num)] at ht
    rw [diracDeltaPrinted_def, ite_eq_right (by linarith [ht.1]),
      ite_eq_right (by linarith [ht.1]), ite_eq_left (by linarith [ht.2])]
    norm_num
  have heq3 : ∀ t ∈ uIoc (1 / 5 : ℝ) 1, diracDeltaPrinted 1 (1 / 5) t = d4 t := by
    intro t ht
    rw [uIoc_of_le (by norm_num)] at ht
    rw [diracDeltaPrinted_def, ite_eq_right (by linarith [ht.1]),
      ite_eq_right (by linarith [ht.1]), ite_eq_right (by linarith [ht.1]),
      ite_eq_left ht.2]
  have hint1 : IntervalIntegrable (diracDeltaPrinted 1 (1 / 5)) volume (-1) (-1 / 5) :=
    (hd2_cont.intervalIntegrable (-1) (-1 / 5)).congr_ae
      (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ (heq1 t ht).symm)
  have hint2 : IntervalIntegrable (diracDeltaPrinted 1 (1 / 5)) volume (-1 / 5) (1 / 5) :=
    (intervalIntegrable_const (c := (5 / 8 : ℝ))).congr_ae
      (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ (heq2 t ht).symm)
  have hint3 : IntervalIntegrable (diracDeltaPrinted 1 (1 / 5)) volume (1 / 5) 1 :=
    (hd4_cont.intervalIntegrable (1 / 5) 1).congr_ae
      (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ (heq3 t ht).symm)
  have hI1 : ∫ t in (-1 : ℝ)..(-1 / 5), diracDeltaPrinted 1 (1 / 5) t = 1 / 2 := by
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ heq1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_left_branch (by norm_num) (by norm_num) (by norm_num))
        (hd2_cont.intervalIntegrable (-1) (-1 / 5))]
    dsimp only [b2]
    have h1 : ((-1 / 5 : ℝ) + (1 - 1 / 5) * 1) / ((1 / 5) * 1) = 3 := by norm_num
    have h0 : ((-1 : ℝ) + (1 - 1 / 5) * 1) / ((1 / 5) * 1) = -1 := by norm_num
    rw [h1, h0, hcos3, mul_neg_one, Real.cos_neg, Real.cos_pi]
    norm_num
  have hI2 : ∫ t in (-1 / 5 : ℝ)..(1 / 5), diracDeltaPrinted 1 (1 / 5) t = 1 / 4 := by
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ heq2), intervalIntegral.integral_const,
      smul_eq_mul]
    norm_num
  have hI3 : ∫ t in (1 / 5 : ℝ)..1, diracDeltaPrinted 1 (1 / 5) t = 1 / 2 := by
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ heq3),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_right_branch (by norm_num) (by norm_num) (by norm_num))
        (hd4_cont.intervalIntegrable (1 / 5) 1)]
    dsimp only [b4]
    have h1 : ((1 : ℝ) - (1 - 1 / 5) * 1) / ((1 / 5) * 1) = 1 := by norm_num
    have h0 : ((1 / 5 : ℝ) - (1 - 1 / 5) * 1) / ((1 / 5) * 1) = -3 := by norm_num
    rw [h1, h0, mul_one, Real.cos_pi, hcos_neg3]
    norm_num
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3
  linarith

/-! ### 4. Level-Set Boundary and Gradient Relation (Definition 2.1 and Lemma 2.1) -/

/-- Level-set transition boundary $\partial_\epsilon\Omega = \{\mathbf{x} \mid
h_\epsilon'(\phi(\mathbf{x})) > 0\}$ (Definition 2.1, `main.tex` lines 219–221). -/
def levelSetBoundary {α : Type*} (hDeriv : ℝ → ℝ) (φ : α → ℝ) : Set α :=
  {x | 0 < hDeriv (φ x)}

/-- Definitional unfolding of `levelSetBoundary`. -/
theorem levelSetBoundary_def {α : Type*} (hDeriv : ℝ → ℝ) (φ : α → ℝ) :
    levelSetBoundary hDeriv φ = {x | 0 < hDeriv (φ x)} := by rfl

/-- Membership characterization for `levelSetBoundary`. -/
@[simp, grind =]
theorem mem_levelSetBoundary_iff {α : Type*} {hDeriv : ℝ → ℝ} {φ : α → ℝ} {x : α} :
    x ∈ levelSetBoundary hDeriv φ ↔ 0 < hDeriv (φ x) := by rfl

/-- Whenever $h_\epsilon'(y) > 0 \iff |y| < \epsilon$, `levelSetBoundary hDeriv φ` coincides
with `EuclideanGeometry.openTube φ ε`. -/
theorem levelSetBoundary_eq_openTube {α : Type*} {hDeriv : ℝ → ℝ} (φ : α → ℝ) (ε : ℝ)
    (hsupp : ∀ y : ℝ, 0 < hDeriv y ↔ |y| < ε) :
    levelSetBoundary hDeriv φ = EuclideanGeometry.openTube φ ε := by
  ext x
  simp [mem_levelSetBoundary_iff, EuclideanGeometry.mem_openTube_iff, hsupp]

/-- **Lemma 2.1 (Exact Taylor-remainder form)**:
Let $\mathbf{x}_0$ lie on the zero level set $\phi(\mathbf{x}_0) = 0$ and let $\mathbf{x} \in
\partial_\epsilon\Omega$ satisfy $h_\epsilon'(\phi(\mathbf{x})) > 0$ (so $|\phi(\mathbf{x})| <
\epsilon$). If $\phi$ is Fréchet differentiable along the segment from $\mathbf{x}_0$ to
$\mathbf{x}$ and its gradient satisfies the radial Lipschitz bound
$\|\nabla\phi(\mathbf{x}_0 + t(\mathbf{x}-\mathbf{x}_0)) - \nabla\phi(\mathbf{x}_0)\| \le
L \|t(\mathbf{x}-\mathbf{x}_0)\|$ for $t \in [0, 1]$, then
$|\langle \mathbf{x} - \mathbf{x}_0, \nabla\phi(\mathbf{x}_0) \rangle| \le \epsilon +
\frac{L}{2} \|\mathbf{x} - \mathbf{x}_0\|^2$. -/
theorem abs_inner_grad_le_of_mem_levelSetBoundary {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {hDeriv : ℝ → ℝ} {φ : E → ℝ} {ε L : ℝ}
    (hsupp : ∀ y : ℝ, 0 < hDeriv y ↔ |y| < ε)
    {x₀ x : E} (hx₀ : x₀ ∈ EuclideanGeometry.levelSet φ 0)
    (hx : x ∈ levelSetBoundary hDeriv φ)
    (hdiff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ φ (x₀ + t • (x - x₀)))
    (hlip : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖gradient φ (x₀ + t • (x - x₀)) - gradient φ x₀‖ ≤ L * ‖t • (x - x₀)‖) :
    |⟪x - x₀, gradient φ x₀⟫_ℝ| ≤ ε + (L / 2) * ‖x - x₀‖ ^ 2 := by
  set v : E := x - x₀
  let γ : ℝ → E := fun t ↦ x₀ + t • v
  let g : ℝ → ℝ := fun t ↦ φ (γ t) - φ x₀ - t * ⟪v, gradient φ x₀⟫_ℝ
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g ⟪v, gradient φ (γ t) - gradient φ x₀⟫_ℝ t := by
    intro t ht
    have hγ : HasDerivAt γ v t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add x₀
    have hφγ : HasFDerivAt φ (InnerProductSpace.toDual ℝ E (gradient φ (γ t))) (γ t) :=
      (hdiff t ht).hasGradientAt.hasFDerivAt
    have hcomp : HasDerivAt (fun s ↦ φ (γ s)) ⟪gradient φ (γ t), v⟫_ℝ t := by
      have hraw := hφγ.comp_hasDerivAt t hγ
      have hval : (InnerProductSpace.toDual ℝ E (gradient φ (γ t))) v = ⟪gradient φ (γ t), v⟫_ℝ :=
        InnerProductSpace.toDual_apply_apply
      rw [hval] at hraw
      exact hraw
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪v, gradient φ x₀⟫_ℝ) ⟪v, gradient φ x₀⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪v, gradient φ x₀⟫_ℝ
    have hsub : HasDerivAt g (⟪gradient φ (γ t), v⟫_ℝ - ⟪v, gradient φ x₀⟫_ℝ) t :=
      (hcomp.sub_const (φ x₀)).sub hlin
    convert hsub using 1
    rw [inner_sub_right, real_inner_comm v (gradient φ (γ t))]
  have hg_bound : ∀ t ∈ Icc (0 : ℝ) 1,
      |⟪v, gradient φ (γ t) - gradient φ x₀⟫_ℝ| ≤ L * t * ‖v‖ ^ 2 := by
    intro t ht
    have hcs : |⟪v, gradient φ (γ t) - gradient φ x₀⟫_ℝ| ≤
        ‖v‖ * ‖gradient φ (γ t) - gradient φ x₀‖ := abs_real_inner_le_norm _ _
    have hnorm : ‖t • v‖ = t * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
    have hlt := hlip t ht
    rw [hnorm] at hlt
    calc |⟪v, gradient φ (γ t) - gradient φ x₀⟫_ℝ|
        ≤ ‖v‖ * ‖gradient φ (γ t) - gradient φ x₀‖ := hcs
      _ ≤ ‖v‖ * (L * (t * ‖v‖)) := mul_le_mul_of_nonneg_left hlt (norm_nonneg v)
      _ = L * t * ‖v‖ ^ 2 := by ring
  let hPlus : ℝ → ℝ := fun t ↦ g t - (L / 2) * t ^ 2 * ‖v‖ ^ 2
  let hMinus : ℝ → ℝ := fun t ↦ g t + (L / 2) * t ^ 2 * ‖v‖ ^ 2
  have hquad_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2 * ‖v‖ ^ 2) (L * t * ‖v‖ ^ 2) t := by
    intro t
    have hpow := ((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖v‖ ^ 2)
    convert hpow using 1
    ring
  have hhPlus_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt hPlus (⟪v, gradient φ (γ t) - gradient φ x₀⟫_ℝ - L * t * ‖v‖ ^ 2) t :=
    fun t ht ↦ (hg_deriv t ht).sub (hquad_deriv t)
  have hhMinus_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt hMinus (⟪v, gradient φ (γ t) - gradient φ x₀⟫_ℝ + L * t * ‖v‖ ^ 2) t :=
    fun t ht ↦ (hg_deriv t ht).add (hquad_deriv t)
  have hPlus_anti : AntitoneOn hPlus (Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hhPlus_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hhPlus_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hhPlus_deriv t ht').deriv]
    linarith [(abs_le.mp (hg_bound t ht')).2]
  have hMinus_mono : MonotoneOn hMinus (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hhMinus_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hhMinus_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hhMinus_deriv t ht').deriv]
    linarith [(abs_le.mp (hg_bound t ht')).1]
  have hg0 : g 0 = 0 := by simp [g, γ]
  have hg1 : g 1 = φ x - φ x₀ - ⟪x - x₀, gradient φ x₀⟫_ℝ := by
    simp [g, γ, v]
  have hup : g 1 ≤ (L / 2) * ‖v‖ ^ 2 := by
    have hle := hPlus_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    dsimp only [hPlus] at hle
    rw [hg0] at hle
    linarith
  have hlo : -((L / 2) * ‖v‖ ^ 2) ≤ g 1 := by
    have hle := hMinus_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    dsimp only [hMinus] at hle
    rw [hg0] at hle
    linarith
  have htaylor : |φ x - φ x₀ - ⟪x - x₀, gradient φ x₀⟫_ℝ| ≤ (L / 2) * ‖x - x₀‖ ^ 2 := by
    rw [← hg1]
    exact abs_le.mpr ⟨hlo, hup⟩
  have hφ₀ : φ x₀ = 0 := EuclideanGeometry.mem_levelSet_iff.mp hx₀
  have hφx : |φ x| < ε := (hsupp (φ x)).mp (mem_levelSetBoundary_iff.mp hx)
  have htri : |⟪x - x₀, gradient φ x₀⟫_ℝ| ≤ |φ x| + |φ x - φ x₀ - ⟪x - x₀, gradient φ x₀⟫_ℝ| := by
    have hsplit : ⟪x - x₀, gradient φ x₀⟫_ℝ = φ x - (φ x - φ x₀ - ⟪x - x₀, gradient φ x₀⟫_ℝ) := by
      rw [hφ₀]
      ring
    calc |⟪x - x₀, gradient φ x₀⟫_ℝ|
        = |φ x - (φ x - φ x₀ - ⟪x - x₀, gradient φ x₀⟫_ℝ)| := congrArg abs hsplit
      _ ≤ |φ x| + |φ x - φ x₀ - ⟪x - x₀, gradient φ x₀⟫_ℝ| := abs_sub _ _
  linarith

/-- **Lemma 2.1 ($C^2$ bridge)**:
If $\phi$ is $C^2$ on an open convex set $U$ containing $\mathbf{x}_0$ and $\mathbf{x}$ with
second Fréchet derivative bounded by $L$ on $U$, then every $\mathbf{x}_0 \in \phi^{-1}(0)$ and
$\mathbf{x} \in \partial_\epsilon\Omega$ satisfy
$|\langle \mathbf{x} - \mathbf{x}_0, \nabla\phi(\mathbf{x}_0) \rangle| \le \epsilon +
\frac{L}{2} \|\mathbf{x} - \mathbf{x}_0\|^2$. -/
theorem abs_inner_grad_le_of_mem_levelSetBoundary_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {hDeriv : ℝ → ℝ} {φ : E → ℝ} {U : Set E} {ε L : ℝ}
    (hU : IsOpen U) (hUconv : Convex ℝ U)
    (hC2 : ContDiffOn ℝ 2 φ U)
    (hhess : ∀ z ∈ U, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ L)
    (hsupp : ∀ y : ℝ, 0 < hDeriv y ↔ |y| < ε)
    {x₀ x : E} (hx₀U : x₀ ∈ U) (hxU : x ∈ U)
    (hx₀ : x₀ ∈ EuclideanGeometry.levelSet φ 0)
    (hx : x ∈ levelSetBoundary hDeriv φ) :
    |⟪x - x₀, gradient φ x₀⟫_ℝ| ≤ ε + (L / 2) * ‖x - x₀‖ ^ 2 := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • (x - x₀) ∈ U := by
    intro t ht
    have hcomb : x₀ + t • (x - x₀) = (1 - t) • x₀ + t • x := by module
    rw [hcomb]
    exact hUconv hx₀U hxU (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hdiffU : ∀ z ∈ U, DifferentiableAt ℝ φ z := fun z hz ↦
    ((hC2 z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)
  have hfderiv_diff : ∀ z ∈ U, DifferentiableAt ℝ (fderiv ℝ φ) z := fun z hz ↦
    (((hC2 z hz).contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  refine abs_inner_grad_le_of_mem_levelSetBoundary hsupp hx₀ hx
    (fun t ht ↦ hdiffU _ (hmem t ht)) (fun t ht ↦ ?_)
  have hlip_fderiv : ‖fderiv ℝ φ (x₀ + t • (x - x₀)) - fderiv ℝ φ x₀‖ ≤
      L * ‖(x₀ + t • (x - x₀)) - x₀‖ :=
    hUconv.norm_image_sub_le_of_norm_fderiv_le hfderiv_diff hhess hx₀U (hmem t ht)
  have hnorm_eq : ‖gradient φ (x₀ + t • (x - x₀)) - gradient φ x₀‖ =
      ‖fderiv ℝ φ (x₀ + t • (x - x₀)) - fderiv ℝ φ x₀‖ := by
    rw [← (InnerProductSpace.toDual ℝ E).norm_map, map_sub, toDual_gradient, toDual_gradient]
  rw [← hnorm_eq, add_sub_cancel_left] at hlip_fderiv
  exact hlip_fderiv

/-- **Lemma 2.1 (First-order / affine specialization)**: when higher-order Taylor terms vanish
($\phi(\mathbf{x}) = \langle \mathbf{x} - \mathbf{x}_0, \mathbf{g} \rangle$), every point
$\mathbf{x} \in \partial_\epsilon\Omega$ satisfies
$|\langle \mathbf{x} - \mathbf{x}_0, \mathbf{g} \rangle| < \epsilon$. -/
theorem abs_inner_grad_lt_of_affine_levelSet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {hDeriv : ℝ → ℝ} {gradφ₀ : E} {ε : ℝ}
    (hsupp : ∀ y : ℝ, 0 < hDeriv y ↔ |y| < ε)
    {x₀ x : E}
    (hx : x ∈ levelSetBoundary hDeriv (fun z ↦ ⟪z - x₀, gradφ₀⟫_ℝ)) :
    |⟪x - x₀, gradφ₀⟫_ℝ| < ε :=
  (hsupp _).mp (mem_levelSetBoundary_iff.mp hx)

end

end Papers.arxiv_1704_00568
