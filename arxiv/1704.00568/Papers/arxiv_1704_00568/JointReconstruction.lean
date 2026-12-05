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

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_1704_00568.GaussNewtonAndVarPro
public import Papers.arxiv_1704_00568.HeavisideAndLevelSet

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Joint Reconstruction Algorithm, Residual Metrics, and Discrepancy Witnesses

This module formalizes the adaptive Heaviside width rule, the alternating bi-level Gauss–Newton
joint reconstruction algorithm (`Algorithm 1`), its per-iteration descent and monotonicity
properties, the data/model/shape least-squares residual measures, and compiling genuine-carrier
counterexamples for the compiled-source discrepancies of Kadu, van Leeuwen, and Batenburg
(`arXiv:1704.00568v1`).

## Main declarations

- `adaptiveHeavisideWidth`, `adaptiveHeavisideWidth_nonneg`, `adaptiveHeavisideWidth_pos_of_ne`:
  the grid-adaptive Heaviside transition width
  $\epsilon = \kappa (\max(A\boldsymbol{\alpha}) - \min(A\boldsymbol{\alpha})) / \Delta x$
  (Equation `(6)`).
- `jointRecStep`, `jointRecRun`, `jointRecOutput`, `jointRecFixedStep`: the alternating bi-level
  Gauss–Newton iteration (Algorithm 1, steps 2–6).
- `bilevelObjective_u0_step_le`, `bilevelObjective_jointRecStep_le_of_armijo`,
  `bilevelObjective_jointRecFixedStep_le_of_armijo`, `bilevelObjective_jointRecFixedRun_le`:
  exact subproblem descent in $\mathbf{u}_0$, single-step Armijo descent in $\boldsymbol{\alpha}$,
  and $K$-step fixed-width objective monotonicity.
- `dataResidual`, `modelResidual`, `shapeResidual`, `shapeResidual_eq_zero_iff`: the three
  least-squares residual metrics ($\mathrm{DR}$, $\mathrm{MR}$, $\mathrm{SR}$) of Section 4.1.
- `erratum_lemma_relation_counterexample`, `erratum_dirac_delta_printed_mass_counterexample`,
  `erratum_half_factor_counterexample`: compiling counterexamples on genuine carriers for the
  discrepancies documented in `README.md`.

## Source correspondence

- Section 2.1 (`main.tex` line 238, Equation `(6)`): adaptive Heaviside width
  $\epsilon = \kappa (\max(A\boldsymbol{\alpha}) - \min(A\boldsymbol{\alpha})) / \Delta x$.
- Section 3 (`main.tex` lines 272–297, Equations `(10)`–`(11)`, Algorithm 1): alternating
  background-shape reconstruction loop and finite-step Armijo descent.
- Section 4.1 (`main.tex` line 328): Data Residual ($\mathrm{DR}$), Model Residual ($\mathrm{MR}$),
  and Shape Residual ($\mathrm{SR}$).

## Formalization notes

- Lemma 2.1 (`main.tex` line 224) omits the $\mathcal{O}(\|\mathbf{x} - \mathbf{x}_0\|^2)$ Taylor
  remainder; `erratum_lemma_relation_counterexample` exhibits a smooth level-set function
  $\phi(\mathbf{x}) = x_0 - x_0^2$ with formally verified Fréchet gradients at both $\mathbf{x}_0$
  and $\mathbf{x} \in \partial_\epsilon\Omega$ where both
  $|\langle \mathbf{x} - \mathbf{x}_0, \nabla\phi(\mathbf{x}_0)\rangle| > \epsilon$ and
  $|\langle \mathbf{x} - \mathbf{x}_0, \nabla\phi(\mathbf{x})\rangle| > \epsilon$.
- Equation `(5)` (`main.tex` lines 208–215) uses plateau breakpoints $\pm\mu\epsilon$ instead of
  $\pm(1-2\mu)\epsilon$; `erratum_dirac_delta_printed_mass_counterexample` proves that at
  $\epsilon = 1, \mu = 1/5$ the printed formula jumps from $5/4$ at $x = -1/5$ to $5/8$ on
  $(-1/5, 1/5]$ and has total integral $5/4 \ne 1$, whereas `diracDeltaUnitMass 1 (1/5)`
  integrates to $1$.
- Equation `(3)` (`main.tex` line 163) omits the $\frac{1}{2}$ prefactor present in Equation `(7)`
  (`main.tex` line 258); `erratum_half_factor_counterexample` exhibits a 1-pixel instance where
  `plsGradient` matches the Fréchet derivative of `plsHalfShapeObjective` ($1$) rather than the
  unscaled `plsShapeObjective` ($2$).
-/

open Filter MeasureTheory Matrix Set
open scoped BigOperators InnerProductSpace Matrix Topology

namespace Papers.arxiv_1704_00568

public section

/-! ### 1. Adaptive Heaviside Width (Equation (6)) -/

/-- Adaptive Heaviside transition width
$\epsilon(\boldsymbol{\alpha}) = \kappa \frac{\max_i (A\boldsymbol{\alpha})_i -
\min_i (A\boldsymbol{\alpha})_i}{\Delta x}$ (Equation `(6)`). -/
noncomputable def adaptiveHeavisideWidth {n n' : Type*} [Fintype n] [Nonempty n] [Fintype n']
    (κ dx : ℝ) (A : Matrix n n' ℝ) (α : n' → ℝ) : ℝ :=
  let vals := Finset.univ.image (fun i : n ↦ (A *ᵥ α) i)
  have hne : vals.Nonempty := Finset.univ_nonempty.image _
  κ * ((vals.max' hne - vals.min' hne) / dx)

/-- Definitional unfolding of `adaptiveHeavisideWidth`. -/
theorem adaptiveHeavisideWidth_def {n n' : Type*} [Fintype n] [Nonempty n] [Fintype n']
    (κ dx : ℝ) (A : Matrix n n' ℝ) (α : n' → ℝ) :
    adaptiveHeavisideWidth κ dx A α =
      let vals := Finset.univ.image (fun i : n ↦ (A *ᵥ α) i)
      have hne : vals.Nonempty := Finset.univ_nonempty.image _
      κ * ((vals.max' hne - vals.min' hne) / dx) := by rfl

/-- Nonnegativity of `adaptiveHeavisideWidth` whenever $\kappa \ge 0$ and $\Delta x > 0$. -/
theorem adaptiveHeavisideWidth_nonneg {n n' : Type*} [Fintype n] [Nonempty n] [Fintype n']
    {κ dx : ℝ} (hκ : 0 ≤ κ) (hdx : 0 < dx) (A : Matrix n n' ℝ) (α : n' → ℝ) :
    0 ≤ adaptiveHeavisideWidth κ dx A α := by
  rw [adaptiveHeavisideWidth_def]
  dsimp only
  set vals := Finset.univ.image (fun i : n ↦ (A *ᵥ α) i)
  have hne : vals.Nonempty := Finset.univ_nonempty.image _
  have hle : vals.min' hne ≤ vals.max' hne := Finset.min'_le_max' vals hne
  exact mul_nonneg hκ (div_nonneg (sub_nonneg.mpr hle) hdx.le)

/-- Strict positivity of `adaptiveHeavisideWidth` when $\kappa > 0$, $\Delta x > 0$, and
$A\boldsymbol{\alpha}$ takes two distinct grid values. -/
theorem adaptiveHeavisideWidth_pos_of_ne {n n' : Type*} [Fintype n] [Nonempty n] [Fintype n']
    {κ dx : ℝ} (hκ : 0 < κ) (hdx : 0 < dx) (A : Matrix n n' ℝ) (α : n' → ℝ)
    {i₁ i₂ : n} (hne_val : (A *ᵥ α) i₁ ≠ (A *ᵥ α) i₂) :
    0 < adaptiveHeavisideWidth κ dx A α := by
  rw [adaptiveHeavisideWidth_def]
  dsimp only
  set vals := Finset.univ.image (fun i : n ↦ (A *ᵥ α) i)
  have hne : vals.Nonempty := Finset.univ_nonempty.image _
  have hm₁ : (A *ᵥ α) i₁ ∈ vals := Finset.mem_image_of_mem _ (Finset.mem_univ i₁)
  have hm₂ : (A *ᵥ α) i₂ ∈ vals := Finset.mem_image_of_mem _ (Finset.mem_univ i₂)
  have hlt : vals.min' hne < vals.max' hne := by
    have h1 := Finset.min'_le vals _ hm₁
    have h2 := Finset.le_max' vals _ hm₁
    have h3 := Finset.min'_le vals _ hm₂
    have h4 := Finset.le_max' vals _ hm₂
    rcases lt_or_gt_of_ne hne_val with hlt12 | hgt12 <;> linarith
  exact mul_pos hκ (div_pos (sub_pos.mpr hlt) hdx)

/-! ### 2. Joint Reconstruction Algorithm (Algorithm 1) and Descent Properties -/

/-- One iteration of the Joint Reconstruction Algorithm (`Algorithm 1`, lines 2–4):
updates the adaptive Heaviside width $\epsilon$ (Equation `(6)`), solves for
$\mathbf{u}_0^{(k+1)}$ via Tikhonov normal equations (Equation `(10)`), and updates
$\boldsymbol{\alpha}^{(k+1)}$ via a Gauss–Newton step (Equation `(11)`). -/
noncomputable def jointRecStep {m n n' k : Type*} [Fintype m] [Fintype n] [Nonempty n]
    [Fintype n'] [Fintype k] [DecidableEq n] [DecidableEq n']
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (L : Matrix k n ℝ) (u₁ : ℝ)
    (p : m → ℝ) (lam κ μ dx stepSize : ℝ) (state : (n' → ℝ) × (n → ℝ)) :
    (n' → ℝ) × (n → ℝ) :=
  let α := state.1
  let ε := adaptiveHeavisideWidth κ dx A α
  let h := heavisideUnitMass ε μ
  let h' := diracDeltaUnitMass ε μ
  let u₀Next := optimalBackground W A L h u₁ p lam α
  let αNext := gaussNewtonAlphaUpdate W A h h' u₀Next u₁ p stepSize α
  (αNext, u₀Next)

/-- Definitional unfolding of `jointRecStep`. -/
theorem jointRecStep_def {m n n' k : Type*} [Fintype m] [Fintype n] [Nonempty n]
    [Fintype n'] [Fintype k] [DecidableEq n] [DecidableEq n']
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (L : Matrix k n ℝ) (u₁ : ℝ)
    (p : m → ℝ) (lam κ μ dx stepSize : ℝ) (state : (n' → ℝ) × (n → ℝ)) :
    jointRecStep W A L u₁ p lam κ μ dx stepSize state =
      let α := state.1
      let ε := adaptiveHeavisideWidth κ dx A α
      let h := heavisideUnitMass ε μ
      let h' := diracDeltaUnitMass ε μ
      let u₀Next := optimalBackground W A L h u₁ p lam α
      let αNext := gaussNewtonAlphaUpdate W A h h' u₀Next u₁ p stepSize α
      (αNext, u₀Next) := by rfl

/-- `K`-iteration execution of `Algorithm 1` (`for k = 0 to K - 1`). -/
noncomputable def jointRecRun {m n n' k : Type*} [Fintype m] [Fintype n] [Nonempty n]
    [Fintype n'] [Fintype k] [DecidableEq n] [DecidableEq n']
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (L : Matrix k n ℝ) (u₁ : ℝ)
    (p : m → ℝ) (lam κ μ dx : ℝ) (stepSizes : ℕ → ℝ) (K : ℕ)
    (init : (n' → ℝ) × (n → ℝ)) : (n' → ℝ) × (n → ℝ) :=
  Nat.rec init (fun iter acc ↦ jointRecStep W A L u₁ p lam κ μ dx (stepSizes iter) acc) K

/-- Final reconstructed image $\mathbf{u}$ produced in line 6 of `Algorithm 1` via
Equation `(2)`. -/
noncomputable def jointRecOutput {n n' : Type*} [Fintype n] [Nonempty n] [Fintype n']
    (A : Matrix n n' ℝ) (u₁ κ μ dx : ℝ) (finalState : (n' → ℝ) × (n → ℝ)) : n → ℝ :=
  let ε := adaptiveHeavisideWidth κ dx A finalState.1
  discretizedPlsField (heavisideUnitMass ε μ) A finalState.1 finalState.2 u₁

/-- Step-1 descent in `Algorithm 1`: updating $\mathbf{u}_0$ to
$\mathbf{u}_0^{(k+1)}$ never increases the bi-level objective at fixed
$\boldsymbol{\alpha}^{(k)}$. -/
theorem bilevelObjective_u0_step_le {m n n' k : Type*} [Fintype m] [Fintype n] [Nonempty n]
    [Fintype n'] [Fintype k] [DecidableEq n] [DecidableEq n']
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (L : Matrix k n ℝ) (u₁ : ℝ)
    (p : m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (κ μ dx stepSize : ℝ)
    (state : (n' → ℝ) × (n → ℝ))
    (hpd : let ε := adaptiveHeavisideWidth κ dx A state.1
      let h := heavisideUnitMass ε μ
      ((backgroundForwardMatrix W A h state.1)ᵀ * backgroundForwardMatrix W A h state.1 +
        lam • (Lᵀ * L)).PosDef) :
    let ε := adaptiveHeavisideWidth κ dx A state.1
    let h := heavisideUnitMass ε μ
    let next := jointRecStep W A L u₁ p lam κ μ dx stepSize state
    bilevelObjective W A L h u₁ p lam state.1 next.2 ≤
      bilevelObjective W A L h u₁ p lam state.1 state.2 := by
  dsimp only [jointRecStep]
  exact (optimalBackground_isUniqueMin W A L _ u₁ p hlam state.1 hpd).1 state.2

/-- Full-iteration descent in `Algorithm 1` when the Gauss–Newton Hessian is nonsingular and
the step size `stepSize ≥ 0` satisfies the Armijo / strong-Wolfe sufficient decrease condition
along the Gauss–Newton update direction (`main.tex` line 278, `\cite{wright1999numerical}`). -/
theorem bilevelObjective_jointRecStep_le_of_armijo {m n n' k : Type*} [Fintype m] [Fintype n]
    [Nonempty n] [Fintype n'] [Fintype k] [DecidableEq n] [DecidableEq n']
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (L : Matrix k n ℝ) (u₁ : ℝ)
    (p : m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (κ μ dx : ℝ) {stepSize c₁ : ℝ}
    (hstep : 0 ≤ stepSize) (hc₁ : 0 ≤ c₁) (state : (n' → ℝ) × (n → ℝ))
    (hpd : let ε := adaptiveHeavisideWidth κ dx A state.1
      let h := heavisideUnitMass ε μ
      ((backgroundForwardMatrix W A h state.1)ᵀ * backgroundForwardMatrix W A h state.1 +
        lam • (Lᵀ * L)).PosDef)
    (hunit : let ε := adaptiveHeavisideWidth κ dx A state.1
      let h' := diracDeltaUnitMass ε μ
      let next := jointRecStep W A L u₁ p lam κ μ dx stepSize state
      IsUnit (plsGaussNewtonHessian W A h' next.2 u₁ state.1).det)
    (harmijo : let ε := adaptiveHeavisideWidth κ dx A state.1
      let h := heavisideUnitMass ε μ
      let h' := diracDeltaUnitMass ε μ
      let next := jointRecStep W A L u₁ p lam κ μ dx stepSize state
      let dir := -((plsGaussNewtonHessian W A h' next.2 u₁ state.1)⁻¹ *ᵥ
        plsGradient W A h h' next.2 u₁ p state.1)
      bilevelObjective W A L h u₁ p lam next.1 next.2 ≤
        bilevelObjective W A L h u₁ p lam state.1 next.2 +
          c₁ * stepSize * (plsGradient W A h h' next.2 u₁ p state.1 ⬝ᵥ dir)) :
    let ε := adaptiveHeavisideWidth κ dx A state.1
    let h := heavisideUnitMass ε μ
    let next := jointRecStep W A L u₁ p lam κ μ dx stepSize state
    bilevelObjective W A L h u₁ p lam next.1 next.2 ≤
      bilevelObjective W A L h u₁ p lam state.1 state.2 := by
  dsimp only at hunit harmijo ⊢
  have hu0 := bilevelObjective_u0_step_le W A L u₁ p hlam κ μ dx stepSize state hpd
  dsimp only at hu0
  set ε := adaptiveHeavisideWidth κ dx A state.1
  set h := heavisideUnitMass ε μ
  set h' := diracDeltaUnitMass ε μ
  set next := jointRecStep W A L u₁ p lam κ μ dx stepSize state
  set H := plsGaussNewtonHessian W A h' next.2 u₁ state.1
  set g := plsGradient W A h h' next.2 u₁ p state.1
  have hHv : H *ᵥ (H⁻¹ *ᵥ g) = g := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv H hunit, one_mulVec]
  have hpsd : 0 ≤ (H⁻¹ *ᵥ g) ⬝ᵥ (H *ᵥ (H⁻¹ *ᵥ g)) := by
    simpa only [star_trivial] using
      (posSemidef_plsGaussNewtonHessian W A h' next.2 u₁ state.1).dotProduct_mulVec_nonneg
        (H⁻¹ *ᵥ g)
  have hdir : g ⬝ᵥ -(H⁻¹ *ᵥ g) ≤ 0 := by
    calc g ⬝ᵥ -(H⁻¹ *ᵥ g)
        = -((H⁻¹ *ᵥ g) ⬝ᵥ g) := by rw [dotProduct_neg, dotProduct_comm]
      _ = -((H⁻¹ *ᵥ g) ⬝ᵥ (H *ᵥ (H⁻¹ *ᵥ g))) := by rw [hHv]
      _ ≤ 0 := neg_nonpos.mpr hpsd
  have hnonpos : c₁ * stepSize * (g ⬝ᵥ -(H⁻¹ *ᵥ g)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc₁ hstep) hdir
  linarith [harmijo]

/-- Fixed-Heaviside alternating step (`jointRecFixedStep`) and `K`-step telescoping descent
across iterations `0 .. K - 1`. -/
noncomputable def jointRecFixedStep {m n n' k : Type*} [Fintype m] [Fintype n] [Fintype n']
    [Fintype k] [DecidableEq n] [DecidableEq n']
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (L : Matrix k n ℝ) (h h' : ℝ → ℝ) (u₁ : ℝ)
    (p : m → ℝ) (lam stepSize : ℝ) (state : (n' → ℝ) × (n → ℝ)) :
    (n' → ℝ) × (n → ℝ) :=
  let u₀Next := optimalBackground W A L h u₁ p lam state.1
  let αNext := gaussNewtonAlphaUpdate W A h h' u₀Next u₁ p stepSize state.1
  (αNext, u₀Next)

/-- Single-iteration descent for `jointRecFixedStep` when `lam ≥ 0`, the Tikhonov normal matrix
is positive definite, the Gauss–Newton Hessian is nonsingular, and `stepSize ≥ 0` satisfies the
Armijo sufficient decrease condition along the Gauss–Newton update direction. -/
theorem bilevelObjective_jointRecFixedStep_le_of_armijo {m n n' k : Type*} [Fintype m] [Fintype n]
    [Fintype n'] [Fintype k] [DecidableEq n] [DecidableEq n']
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (L : Matrix k n ℝ) (h h' : ℝ → ℝ) (u₁ : ℝ)
    (p : m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) {stepSize c₁ : ℝ}
    (hstep : 0 ≤ stepSize) (hc₁ : 0 ≤ c₁) (state : (n' → ℝ) × (n → ℝ))
    (hpd : ((backgroundForwardMatrix W A h state.1)ᵀ * backgroundForwardMatrix W A h state.1 +
      lam • (Lᵀ * L)).PosDef)
    (hunit : let next := jointRecFixedStep W A L h h' u₁ p lam stepSize state
      IsUnit (plsGaussNewtonHessian W A h' next.2 u₁ state.1).det)
    (harmijo : let next := jointRecFixedStep W A L h h' u₁ p lam stepSize state
      let dir := -((plsGaussNewtonHessian W A h' next.2 u₁ state.1)⁻¹ *ᵥ
        plsGradient W A h h' next.2 u₁ p state.1)
      bilevelObjective W A L h u₁ p lam next.1 next.2 ≤
        bilevelObjective W A L h u₁ p lam state.1 next.2 +
          c₁ * stepSize * (plsGradient W A h h' next.2 u₁ p state.1 ⬝ᵥ dir)) :
    let next := jointRecFixedStep W A L h h' u₁ p lam stepSize state
    bilevelObjective W A L h u₁ p lam next.1 next.2 ≤
      bilevelObjective W A L h u₁ p lam state.1 state.2 := by
  dsimp only at hunit harmijo ⊢
  have hu0 : bilevelObjective W A L h u₁ p lam state.1
      (jointRecFixedStep W A L h h' u₁ p lam stepSize state).2 ≤
      bilevelObjective W A L h u₁ p lam state.1 state.2 := by
    dsimp only [jointRecFixedStep]
    exact (optimalBackground_isUniqueMin W A L h u₁ p hlam state.1 hpd).1 state.2
  set next := jointRecFixedStep W A L h h' u₁ p lam stepSize state
  set H := plsGaussNewtonHessian W A h' next.2 u₁ state.1
  set g := plsGradient W A h h' next.2 u₁ p state.1
  have hHv : H *ᵥ (H⁻¹ *ᵥ g) = g := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv H hunit, one_mulVec]
  have hpsd : 0 ≤ (H⁻¹ *ᵥ g) ⬝ᵥ (H *ᵥ (H⁻¹ *ᵥ g)) := by
    simpa only [star_trivial] using
      (posSemidef_plsGaussNewtonHessian W A h' next.2 u₁ state.1).dotProduct_mulVec_nonneg
        (H⁻¹ *ᵥ g)
  have hdir : g ⬝ᵥ -(H⁻¹ *ᵥ g) ≤ 0 := by
    calc g ⬝ᵥ -(H⁻¹ *ᵥ g)
        = -((H⁻¹ *ᵥ g) ⬝ᵥ g) := by rw [dotProduct_neg, dotProduct_comm]
      _ = -((H⁻¹ *ᵥ g) ⬝ᵥ (H *ᵥ (H⁻¹ *ᵥ g))) := by rw [hHv]
      _ ≤ 0 := neg_nonpos.mpr hpsd
  have hnonpos : c₁ * stepSize * (g ⬝ᵥ -(H⁻¹ *ᵥ g)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc₁ hstep) hdir
  linarith [harmijo]

/-- `K`-step telescoping objective monotonicity for the alternating reconstruction loop when every
iteration `iter < K` has nonnegative step size, positive-definite Tikhonov normal matrix,
nonsingular Gauss–Newton Hessian, and satisfies the Armijo sufficient decrease condition
(`main.tex` line 278, `\cite{wright1999numerical}`). -/
theorem bilevelObjective_jointRecFixedRun_le {m n n' k : Type*} [Fintype m] [Fintype n]
    [Fintype n'] [Fintype k] [DecidableEq n] [DecidableEq n']
    (W : Matrix m n ℝ) (A : Matrix n n' ℝ) (L : Matrix k n ℝ) (h h' : ℝ → ℝ) (u₁ : ℝ)
    (p : m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (stepSizes : ℕ → ℝ) {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (K : ℕ) (init : (n' → ℝ) × (n → ℝ))
    (hstep_nonneg : ∀ iter : ℕ, iter < K → 0 ≤ stepSizes iter)
    (hpd : ∀ iter : ℕ, iter < K →
      let st : (n' → ℝ) × (n → ℝ) := Nat.rec (motive := fun _ ↦ (n' → ℝ) × (n → ℝ)) init
        (fun j acc ↦ jointRecFixedStep W A L h h' u₁ p lam (stepSizes j) acc) iter
      ((backgroundForwardMatrix W A h st.1)ᵀ * backgroundForwardMatrix W A h st.1 +
        lam • (Lᵀ * L)).PosDef)
    (hunit : ∀ iter : ℕ, iter < K →
      let st : (n' → ℝ) × (n → ℝ) := Nat.rec (motive := fun _ ↦ (n' → ℝ) × (n → ℝ)) init
        (fun j acc ↦ jointRecFixedStep W A L h h' u₁ p lam (stepSizes j) acc) iter
      let st' := jointRecFixedStep W A L h h' u₁ p lam (stepSizes iter) st
      IsUnit (plsGaussNewtonHessian W A h' st'.2 u₁ st.1).det)
    (harmijo : ∀ iter : ℕ, iter < K →
      let st : (n' → ℝ) × (n → ℝ) := Nat.rec (motive := fun _ ↦ (n' → ℝ) × (n → ℝ)) init
        (fun j acc ↦ jointRecFixedStep W A L h h' u₁ p lam (stepSizes j) acc) iter
      let st' := jointRecFixedStep W A L h h' u₁ p lam (stepSizes iter) st
      let dir := -((plsGaussNewtonHessian W A h' st'.2 u₁ st.1)⁻¹ *ᵥ
        plsGradient W A h h' st'.2 u₁ p st.1)
      bilevelObjective W A L h u₁ p lam st'.1 st'.2 ≤
        bilevelObjective W A L h u₁ p lam st.1 st'.2 +
          c₁ * stepSizes iter * (plsGradient W A h h' st'.2 u₁ p st.1 ⬝ᵥ dir)) :
    let finalSt : (n' → ℝ) × (n → ℝ) := Nat.rec (motive := fun _ ↦ (n' → ℝ) × (n → ℝ)) init
      (fun j acc ↦ jointRecFixedStep W A L h h' u₁ p lam (stepSizes j) acc) K
    bilevelObjective W A L h u₁ p lam finalSt.1 finalSt.2 ≤
      bilevelObjective W A L h u₁ p lam init.1 init.2 := by
  induction K with
  | zero => exact le_rfl
  | succ K ih =>
    have hprev := ih
      (fun iter hlt ↦ hstep_nonneg iter (Nat.lt_succ_of_lt hlt))
      (fun iter hlt ↦ hpd iter (Nat.lt_succ_of_lt hlt))
      (fun iter hlt ↦ hunit iter (Nat.lt_succ_of_lt hlt))
      (fun iter hlt ↦ harmijo iter (Nat.lt_succ_of_lt hlt))
    have hlast := bilevelObjective_jointRecFixedStep_le_of_armijo W A L h h' u₁ p hlam
      (hstep_nonneg K (Nat.lt_succ_self K)) hc₁
      (Nat.rec (motive := fun _ ↦ (n' → ℝ) × (n → ℝ)) init
        (fun j acc ↦ jointRecFixedStep W A L h h' u₁ p lam (stepSizes j) acc) K)
      (hpd K (Nat.lt_succ_self K))
      (hunit K (Nat.lt_succ_self K))
      (harmijo K (Nat.lt_succ_self K))
    exact le_trans hlast hprev

/-! ### 3. Evaluation Residual Measures (Section 4.1) -/

/-- Data residual $\mathrm{DR}(\mathbf{u}) = \|W\mathbf{u} - \mathbf{p}\|_2^2$ measuring
data fit between predicted and observed tomographic projections (`main.tex` line 328). -/
def dataResidual {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix m n ℝ) (p : m → ℝ) (u : n → ℝ) : ℝ :=
  ∑ i : m, ((W *ᵥ u - p) i) ^ 2

/-- Definitional unfolding of `dataResidual`. -/
theorem dataResidual_def {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix m n ℝ) (p : m → ℝ) (u : n → ℝ) :
    dataResidual W p u = ∑ i : m, ((W *ᵥ u - p) i) ^ 2 := by rfl

/-- Model residual $\mathrm{MR}(\mathbf{u}) = \|\mathbf{u} - \mathbf{u}_{\mathrm{true}}\|_2^2$
measuring squared reconstruction error against the ground-truth model (`main.tex` line 328). -/
def modelResidual {n : Type*} [Fintype n] (uTrue u : n → ℝ) : ℝ :=
  ∑ i : n, (u i - uTrue i) ^ 2

/-- Definitional unfolding of `modelResidual`. -/
theorem modelResidual_def {n : Type*} [Fintype n] (uTrue u : n → ℝ) :
    modelResidual uTrue u = ∑ i : n, (u i - uTrue i) ^ 2 := by rfl

/-- Shape residual $\mathrm{SR}(\chi_{\mathrm{rec}}, \chi_{\mathrm{true}}) =
\|\chi_{\mathrm{rec}} - \chi_{\mathrm{true}}\|_2^2$ measuring discrepancy between reconstructed
and ground-truth anomaly indicator masks (`main.tex` line 328). -/
def shapeResidual {n : Type*} [Fintype n] (χTrue χRec : n → ℝ) : ℝ :=
  ∑ i : n, (χRec i - χTrue i) ^ 2

/-- Definitional unfolding of `shapeResidual`. -/
theorem shapeResidual_def {n : Type*} [Fintype n] (χTrue χRec : n → ℝ) :
    shapeResidual χTrue χRec = ∑ i : n, (χRec i - χTrue i) ^ 2 := by rfl

/-- Nonnegativity of `dataResidual`. -/
theorem dataResidual_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix m n ℝ) (p : m → ℝ) (u : n → ℝ) : 0 ≤ dataResidual W p u :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `modelResidual`. -/
theorem modelResidual_nonneg {n : Type*} [Fintype n] (uTrue u : n → ℝ) :
    0 ≤ modelResidual uTrue u :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `shapeResidual`. -/
theorem shapeResidual_nonneg {n : Type*} [Fintype n] (χTrue χRec : n → ℝ) :
    0 ≤ shapeResidual χTrue χRec :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Zero-characterization of `shapeResidual`: $\mathrm{SR}(\chi_{\mathrm{rec}},
\chi_{\mathrm{true}}) = 0 \iff \chi_{\mathrm{rec}} = \chi_{\mathrm{true}}$. -/
theorem shapeResidual_eq_zero_iff {n : Type*} [Fintype n] (χTrue χRec : n → ℝ) :
    shapeResidual χTrue χRec = 0 ↔ χRec = χTrue := by
  rw [shapeResidual_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩

/-! ### 4. Compiling Counterexamples for Compiled-Source Discrepancies -/

/-- **Counterexample for Lemma 2.1 (`main.tex` lines 223–233)**:
For the smooth ($C^\infty$) level-set function $\phi(\mathbf{z}) = z_0 - z_0^2$ on $\mathbb{R}^2$,
$\mathbf{x}_0 = (0, 0)$ lies on the zero level set $\phi(\mathbf{x}_0) = 0$ with verified
Fréchet gradient $\nabla\phi(\mathbf{x}_0) = (1, 0)$. With $\epsilon = 1/4$ and $\mu = 1/5$,
the point $\mathbf{x} = (4/5, 0)$ lies in the level-set boundary
$\partial_\epsilon\Omega = \{\mathbf{z} \mid \delta_{\epsilon,\mu}(\phi(\mathbf{z})) > 0\}$
(since $\phi(\mathbf{x}) = 4/25 < 1/4$) with verified Fréchet gradient
$\nabla\phi(\mathbf{x}) = (-3/5, 0)$, yet BOTH
$|\langle \mathbf{x} - \mathbf{x}_0, \nabla\phi(\mathbf{x}_0) \rangle| = 4/5 > 1/4 = \epsilon$
and
$|\langle \mathbf{x} - \mathbf{x}_0, \nabla\phi(\mathbf{x}) \rangle| = 12/25 > 1/4 = \epsilon$,
demonstrating why the quadratic Taylor remainder cannot be omitted for nonlinear level-set
functions (under either gradient evaluation point). -/
theorem erratum_lemma_relation_counterexample :
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0 - (z 0) ^ 2
    let gradφ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let gradφx : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-3 / 5, 0]
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, 0]
    let ε : ℝ := 1 / 4
    let μ : ℝ := 1 / 5
    ContDiff ℝ ⊤ φ ∧
    HasFDerivAt φ (innerSL ℝ gradφ₀) x₀ ∧
    gradient φ x₀ = gradφ₀ ∧
    HasFDerivAt φ (innerSL ℝ gradφx) x ∧
    gradient φ x = gradφx ∧
    x₀ ∈ EuclideanGeometry.levelSet φ 0 ∧
    x ∈ levelSetBoundary (diracDeltaUnitMass ε μ) φ ∧
    ε < |⟪x - x₀, gradient φ x₀⟫_ℝ| ∧
    ε < |⟪x - x₀, gradient φ x⟫_ℝ| := by
  intro φ gradφ₀ gradφx x₀ x ε μ
  have hproj_clm : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hsmooth : ContDiff ℝ ⊤ φ := hproj_clm.sub (hproj_clm.pow 2)
  have hfderiv_at : ∀ z : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt φ ((1 - 2 * z 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z := by
    intro z
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := z)
    have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0) ^ 2)
        (((2 : ℝ) * (z 0) ^ 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z := by
      simpa [pow_one] using hproj.pow 2
    refine (hproj.sub hsq).congr_fderiv ?_
    ext v
    simp only [sub_apply, smul_apply, PiLp.proj_apply, pow_one, smul_eq_mul]
    ring
  have hfd0 : HasFDerivAt φ (innerSL ℝ gradφ₀) x₀ := by
    refine (hfderiv_at x₀).congr_fderiv ?_
    ext v
    have hx0 : x₀ 0 = 0 := rfl
    simp [gradφ₀, hx0, EuclideanSpace.inner_eq_star_dotProduct, Matrix.vecHead]
  have hfdx : HasFDerivAt φ (innerSL ℝ gradφx) x := by
    refine (hfderiv_at x).congr_fderiv ?_
    ext v
    have hxv : x 0 = 4 / 5 := rfl
    simp only [smul_apply, PiLp.proj_apply, hxv, innerSL_apply_apply, gradφx,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    ring
  have hgrad0 : gradient φ x₀ = gradφ₀ := by
    have hg : HasGradientAt φ gradφ₀ x₀ := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact hfd0
    exact hg.gradient
  have hgradx : gradient φ x = gradφx := by
    have hg : HasGradientAt φ gradφx x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact hfdx
    exact hg.gradient
  refine ⟨hsmooth, hfd0, hgrad0, hfdx, hgradx, ?_, ?_, ?_, ?_⟩
  · simp [EuclideanGeometry.mem_levelSet_iff, φ, x₀]
  · rw [mem_levelSetBoundary_iff, diracDeltaUnitMass_pos_iff (by norm_num [ε]) (by norm_num [μ])
      (by norm_num [μ])]
    have hval : φ x = (4 / 25 : ℝ) := by simp only [φ, x]; norm_num
    rw [hval, abs_of_pos (by norm_num)]
    norm_num [ε]
  · rw [hgrad0, sub_zero, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [x, gradφ₀, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [ε]
  · rw [hgradx, sub_zero, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [x, gradφx, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [ε]

/-- **Counterexample for Equation `(5)` (`main.tex` lines 208–215)**:
With $\epsilon = 1$ and $\mu = 1/5$, the printed formula `diracDeltaPrinted 1 (1/5)` evaluates to
$5/4$ at $x = -1/5$, jumps to $5/8$ on $(-1/5, 1/5]$, and integrates to $5/4 \ne 1$ on $[-1, 1]$,
whereas the corrected formula `diracDeltaUnitMass 1 (1/5)` is continuous and integrates to $1$ on
$[-1, 1]$. -/
theorem erratum_dirac_delta_printed_mass_counterexample :
    diracDeltaPrinted 1 (1 / 5) (-1 / 5) = 5 / 4 ∧
    (∀ x : ℝ, -1 / 5 < x → x ≤ 1 / 5 → diracDeltaPrinted 1 (1 / 5) x = 5 / 8) ∧
    (∫ t in (-1 : ℝ)..1, diracDeltaPrinted 1 (1 / 5) t = 5 / 4) ∧
    (∫ t in (-1 : ℝ)..1, diracDeltaUnitMass 1 (1 / 5) t = 1) := by
  refine ⟨?_, ?_, integral_diracDeltaPrinted_one_fifth,
    integral_diracDeltaUnitMass (by norm_num) (by norm_num) (by norm_num)⟩
  · rw [diracDeltaPrinted_def]
    rw [ite_eq_right (by norm_num : ¬ (-1 / 5 : ℝ) ≤ -1)]
    rw [ite_eq_left (by norm_num : (-1 / 5 : ℝ) ≤ -(1 / 5) * 1)]
    have hdiv : (-1 / 5 + (1 - 1 / 5) * 1) / ((1 / 5) * 1) = (3 : ℝ) := by norm_num
    have hsin : Real.sin (Real.pi * (3 : ℝ)) = 0 := by
      have harg : Real.pi * (3 : ℝ) = (3 : ℕ) * Real.pi := by norm_num; ring
      rw [harg, Real.sin_nat_mul_pi]
    rw [hdiv, hsin]
    norm_num
  · intro x hx1 hx2
    rw [diracDeltaPrinted_def]
    rw [ite_eq_right (by linarith : ¬ x ≤ -1)]
    rw [ite_eq_right (by linarith : ¬ x ≤ -(1 / 5) * 1)]
    rw [ite_eq_left (by linarith : x ≤ (1 / 5) * 1)]
    norm_num

/-- **Counterexample for Equation `(3)` vs Equation `(4)` (`main.tex` lines 163–173)**:
On a 1-pixel, 1-ray, 1-RBF instance ($W = [1]$, $A = [1]$, $h = \mathrm{id}$, $u_0 = [0]$,
$u_1 = 1$, $p = [0]$, $\alpha = [1]$), the residual is $r(\alpha) = \alpha$, `plsGradient`
evaluates to $1$ (matching the Fréchet derivative of `plsHalfShapeObjective` $= \frac{1}{2}
\alpha^2$), whereas the unscaled objective `plsShapeObjective` $= \alpha^2$ has Fréchet
derivative $2 \ne 1$. -/
theorem erratum_half_factor_counterexample :
    let W : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let u₀ : Fin 1 → ℝ := 0
    let p : Fin 1 → ℝ := 0
    let α : Fin 1 → ℝ := fun _ ↦ 1
    plsShapeObjective W A id u₀ 1 p α = 1 ∧
    plsHalfShapeObjective W A id u₀ 1 p α = 1 / 2 ∧
    plsGradient W A id (fun _ ↦ 1) u₀ 1 p α 0 = 1 ∧
    HasFDerivAt (plsHalfShapeObjective W A id u₀ 1 p)
      ((1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ : Fin 1 ↦ ℝ) 0) α ∧
    HasFDerivAt (plsShapeObjective W A id u₀ 1 p)
      ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ : Fin 1 ↦ ℝ) 0) α := by
  intro W A u₀ p α
  have hgrad : plsGradient W A id (fun _ ↦ 1) u₀ 1 p α 0 = 1 := by
    rw [plsGradient_def, plsSensitivityDiag_def, plsResidual_def]
    simp [W, A, u₀, p, α, Matrix.mulVec, dotProduct]
  have hhalf_fd : HasFDerivAt (plsHalfShapeObjective W A id u₀ 1 p)
      ((1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ : Fin 1 ↦ ℝ) 0) α := by
    simpa [Fin.sum_univ_one, hgrad] using
      hasFDerivAt_plsHalfShapeObjective W A (fun t ↦ hasDerivAt_id t) u₀ 1 p α
  have hsq_fd : HasFDerivAt (plsShapeObjective W A id u₀ 1 p)
      ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ : Fin 1 ↦ ℝ) 0) α := by
    have hfun : (fun x : Fin 1 → ℝ ↦ 2 * plsHalfShapeObjective W A id u₀ 1 p x) =
        plsShapeObjective W A id u₀ 1 p := by
      ext x
      rw [plsHalfShapeObjective_def, plsShapeObjective_def]
      ring
    have hscaled := hhalf_fd.const_mul (2 : ℝ)
    rw [hfun] at hscaled
    simpa [smul_smul] using hscaled
  refine ⟨?_, ?_, hgrad, hhalf_fd, hsq_fd⟩
  · rw [plsShapeObjective_def, plsResidual_def]
    simp [W, A, u₀, p, α, Matrix.mulVec, dotProduct]
  · rw [plsHalfShapeObjective_def, plsResidual_def]
    simp [W, A, u₀, p, α, Matrix.mulVec, dotProduct]

end

end Papers.arxiv_1704_00568
