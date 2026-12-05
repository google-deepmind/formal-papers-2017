module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Hu, Laurent Lessard, "Dissipativity
   Theory for Nesterov's Accelerated Method", arXiv:1706.04381v1,
   https://arxiv.org/abs/1706.04381. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Classical Dissipativity Theory and Gradient Descent

This module formalizes the foundational optimization inequalities, Kronecker block-matrix calculus,
discrete-time linear time-invariant (LTI) dissipativity theory, linear matrix inequality (LMI)
Lyapunov synthesis, and the dissipative convergence analysis of gradient descent in Lean with
standard axioms.

## Main declarations

* **Smoothness, strong convexity, and critical points**:
  `differentiable_of_hasLipschitzGrad`, `hasGradientAt_of_hasLipschitzGrad`,
  `gradient_eq_of_hasLipschitzGrad`, `strongConvexOn_univ_iff_gradient_lower_bound`,
  `strong_convexity_lower_bound`, `strong_convexity_lower_bound_of_hasLipschitzGrad`,
  `smoothness_lower_bound`, `smoothness_upper_bound`, `smoothness_grad_step_lower_bound`,
  `bregman_cocoercive_lower_bound`, `gradient_eq_zero_iff_isMinOn`,
  `existsUnique_gradient_eq_zero`.
* **Kronecker vector stacking and block-index equivalences**:
  `stackVec`, `stackOne`, `stackTwo`, `stackThree`, `kronecker_one_mulVec_stackVec`,
  `dotProduct_stackVec_kronecker_one_mulVec`, `dotProduct_stackTwo_kronecker_one`,
  `dotProduct_stackThree_kronecker_one`, `finTwoOneEquiv`, `blockTwoOneProdEquiv`,
  `sumElim_stackTwo_stackOne_comp_symm`, `stackThree_comp_blockTwoOneProdEquiv`,
  `finSumSelfEquivTwoProd`, `sumElim_ofLp_eq_stackTwo_comp`.
* **Classical discrete-time dissipativity and quadratic LMIs**:
  `IsLTITrajectory`, `ltiTrajectory`, `isLTITrajectory_ltiTrajectory`, `IsDissipative`,
  `IsExpDissipative`, `isExpDissipative_one_iff`, `lyapunov_step_of_supply_nonpos`,
  `lyapunov_pow_le_of_supply_nonpos`, `quadraticSupplyRate`, `quadraticStorage`,
  `quadraticStorage_nonneg`, `discreteLMIBlock`, `dissipation_ineq_of_lmi_nonpos`,
  `dissipation_ineq_of_discrete_lmi`, `isExpDissipative_of_discrete_lmi`,
  `convex_discreteLMIFeasibleSet`, `reducedDiscreteLMI3`,
  `discreteLMIBlock_kronecker_one_eq_submatrix`,
  `discreteLMIBlock_kronecker_one_le_zero_of_reduced`.
* **Dissipativity for gradient descent and Polyak convergence rates**:
  `IsGradientDescentTrajectory`, `gradientDescentTrajectory`, `isLTITrajectory_gradientDescent`,
  `gdSupplyTilde`, `gdSupplyMatrix`, `gdSupply_nonpos`, `gdLMIMatrix`,
  `discreteLMIBlock_gd_le_zero`, `isExpDissipative_gradientDescent`,
  `gradientDescent_storage_step_le`, `gradientDescent_norm_sq_pow_le`,
  `gdLMIMatrix_polyak_inv_L_le_zero`, `gradientDescent_rate_inv_L`,
  `gradientDescent_rate_inv_L_of_nontrivial`, `gdLMIMatrix_polyak_optimal_eq_zero`,
  `gradientDescent_rate_optimal`, `gradientDescent_rate_optimal_of_nontrivial`,
  `anisotropicQuad`, `anisotropicQuad_polyak_rates_witness`.

## Source correspondence

From `diss_PaperwithSupplementary.tex`:

* Section 2.1 (Notation) and Supplementary Material Proposition S1 (`\label{lem:S1}`):
  - Strong convexity first-order characterization: `strongConvexOn_univ_iff_gradient_lower_bound`.
  - `\label{e1a}` (S1): `strong_convexity_lower_bound`,
    `strong_convexity_lower_bound_of_hasLipschitzGrad`.
  - `\label{e1b}` (S2) and gradient-step descent in (S3): `smoothness_lower_bound`,
    `smoothness_upper_bound`, `smoothness_grad_step_lower_bound`.
  - Existence and uniqueness of `x_\star` with `\nabla f(x_\star) = 0`:
    `gradient_eq_zero_iff_isMinOn`, `existsUnique_gradient_eq_zero`.
* Section 2.2 (Classical Dissipativity Theory):
  - `\label{eq:sys1}`: `IsLTITrajectory`, `ltiTrajectory`, `isLTITrajectory_ltiTrajectory`.
  - Definition 1 (`\label{eq:DI}`) and exponential dissipation (`\label{eq:DI1}`):
    `IsDissipative`, `IsExpDissipative`, `isExpDissipative_one_iff`,
    `lyapunov_step_of_supply_nonpos`, `lyapunov_pow_le_of_supply_nonpos`.
  - `\label{eq:supply}`, `\label{eq:lmi1}`, and Theorem 2 (`\label{thm:DI}`):
    `quadraticSupplyRate`, `quadraticStorage`, `discreteLMIBlock`,
    `dissipation_ineq_of_discrete_lmi`, `isExpDissipative_of_discrete_lmi`,
    `convex_discreteLMIFeasibleSet`, `reducedDiscreteLMI3`,
    `discreteLMIBlock_kronecker_one_le_zero_of_reduced`.
* Section 2.3 (`\label{sec:grad1}`, Example: Dissipativity for Gradient Descent):
  - `\label{eq:gradient_descent}`: `IsGradientDescentTrajectory`, `gradientDescentTrajectory`,
    `isLTITrajectory_gradientDescent`.
  - `\label{eq:supply1}`: `gdSupplyTilde`, `gdSupplyMatrix`, `gdSupply_nonpos`.
  - `\label{eq:lmiGD}` and Polyak parameterizations: `gdLMIMatrix`,
    `gradientDescent_storage_step_le`, `gradientDescent_norm_sq_pow_le`,
    `gdLMIMatrix_polyak_inv_L_le_zero`, `gradientDescent_rate_inv_L`,
    `gradientDescent_rate_inv_L_of_nontrivial`, `gdLMIMatrix_polyak_optimal_eq_zero`,
    `gradientDescent_rate_optimal`, `gradientDescent_rate_optimal_of_nontrivial`.
-/

@[expose] public section

open Set Matrix
open scoped InnerProductSpace MatrixOrder Kronecker

namespace Papers.arxiv_1706_04381

/-! ### Smoothness, Strong Convexity, and Unique Minimizer -/

section SmoothStrongConvex

/-- Any scalar potential `f : EuclideanSpace ℝ (Fin p) → ℝ` with an `L`-Lipschitz gradient field
`g` is globally Fréchet differentiable over `ℝ`. -/
theorem differentiable_of_hasLipschitzGrad {p : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hf : TauCeti.HasLipschitzGrad L f g) : Differentiable ℝ f :=
  fun x ↦ (hf.hasFDerivAt x).differentiableAt

private lemma hasGradientAt_iff_hasFDerivAt_innerSL {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {v x : EuclideanSpace ℝ (Fin p)} :
    HasGradientAt f v x ↔ HasFDerivAt f (innerSL ℝ v) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) v = innerSL ℝ v := by
    ext u
    rfl
  rw [h]

/-- Pointwise `HasGradientAt` witness extracted from `TauCeti.HasLipschitzGrad`. -/
theorem hasGradientAt_of_hasLipschitzGrad {p : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hf : TauCeti.HasLipschitzGrad L f g) (x : EuclideanSpace ℝ (Fin p)) :
    HasGradientAt f (g x) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hf.hasFDerivAt x)

/-- Uniqueness identification `gradient f = g` for an `L`-Lipschitz gradient field `g`. -/
theorem gradient_eq_of_hasLipschitzGrad {p : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hf : TauCeti.HasLipschitzGrad L f g) : gradient f = g :=
  gradient_eq (hasGradientAt_of_hasLipschitzGrad hf)

/-- First-order quadratic lower-bound characterization of `m`-strong convexity on
`EuclideanSpace ℝ (Fin p)` for differentiable functions. -/
theorem strongConvexOn_univ_iff_gradient_lower_bound {p : ℕ} {m : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hf_diff : Differentiable ℝ f) :
    StrongConvexOn Set.univ m f ↔
      ∀ x y : EuclideanSpace ℝ (Fin p),
        f y + ⟪gradient f y, x - y⟫_ℝ + m / 2 * ‖x - y‖ ^ 2 ≤ f x := by
  constructor
  · intro hf_sc x y
    exact hf_sc.add_inner_add_half_le_of_hasFDerivAt
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff y).hasGradientAt) x
  · intro h
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    set z : EuclideanSpace ℝ (Fin p) := a • x + b • y
    have hzx : x - z = b • (x - y) := by
      have ha' : a = 1 - b := by linarith
      rw [show z = (1 - b) • x + b • y by simp [z, ha']]
      module
    have hzy : y - z = (-a) • (x - y) := by
      have hb' : b = 1 - a := by linarith
      rw [show z = a • x + (1 - a) • y by simp [z, hb']]
      module
    have hx := h x z
    have hy := h y z
    rw [hzx, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hx
    rw [hzy, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hy
    have hlin := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    have heq : a * (f z + b * ⟪gradient f z, x - y⟫_ℝ + m / 2 * (b ^ 2 * ‖x - y‖ ^ 2)) +
        b * (f z + -a * ⟪gradient f z, x - y⟫_ℝ + m / 2 * ((-a) ^ 2 * ‖x - y‖ ^ 2)) =
        (a + b) * f z + a * b * (a + b) * (m / 2 * ‖x - y‖ ^ 2) := by ring
    rw [heq, hab, one_mul, mul_one] at hlin
    simp only [smul_eq_mul]
    linarith

/-- Quadratic tangent lower bound `⟪gradient f y, x - y⟫_ℝ + m / 2 * ‖x - y‖ ^ 2 ≤ f x - f y`
for an `m`-strongly convex differentiable function on `EuclideanSpace ℝ (Fin p)`. -/
theorem strong_convexity_lower_bound {p : ℕ} {m : ℝ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf_sc : StrongConvexOn Set.univ m f) (hf_diff : Differentiable ℝ f)
    (x y : EuclideanSpace ℝ (Fin p)) :
    ⟪gradient f y, x - y⟫_ℝ + m / 2 * ‖x - y‖ ^ 2 ≤ f x - f y := by
  linarith [(strongConvexOn_univ_iff_gradient_lower_bound hf_diff).mp hf_sc x y]

/-- Specialization of `strong_convexity_lower_bound` when `f` has `L`-Lipschitz gradient. -/
theorem strong_convexity_lower_bound_of_hasLipschitzGrad {p : ℕ} {m L : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf_sc : StrongConvexOn Set.univ m f) (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f))
    (x y : EuclideanSpace ℝ (Fin p)) :
    ⟪gradient f y, x - y⟫_ℝ + m / 2 * ‖x - y‖ ^ 2 ≤ f x - f y :=
  strong_convexity_lower_bound hf_sc (differentiable_of_hasLipschitzGrad hf_sm) x y

/-- Quadratic upper bound `f x - f y ≤ ⟪gradient f y, x - y⟫_ℝ + L / 2 * ‖x - y‖ ^ 2` for an
`L`-smooth function on `EuclideanSpace ℝ (Fin p)`. -/
theorem smoothness_upper_bound {p : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (x y : EuclideanSpace ℝ (Fin p)) :
    f x - f y ≤ ⟪gradient f y, x - y⟫_ℝ + L / 2 * ‖x - y‖ ^ 2 := by
  linarith [hf.apply_le_add_inner_add_div_norm_sq y x]

/-- Smoothness difference lower bound
`⟪gradient f y, y - x⟫_ℝ - L / 2 * ‖y - x‖ ^ 2 ≤ f y - f x` for an `L`-smooth function on
`EuclideanSpace ℝ (Fin p)`. -/
theorem smoothness_lower_bound {p : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (x y : EuclideanSpace ℝ (Fin p)) :
    ⟪gradient f y, y - x⟫_ℝ - L / 2 * ‖y - x‖ ^ 2 ≤ f y - f x := by
  have h := hf.apply_le_add_inner_add_div_norm_sq y x
  have hin : ⟪gradient f y, x - y⟫_ℝ = -⟪gradient f y, y - x⟫_ℝ := by
    rw [show x - y = -(y - x) by abel, inner_neg_right]
  rw [hin, norm_sub_rev x y] at h
  linarith

/-- Exact gradient-step descent lower bound
`α / 2 * (2 - L * α) * ‖gradient f y‖ ^ 2 ≤ f y - f (y - α • gradient f y)` for an `L`-smooth
function and any step size `α : ℝ`. -/
theorem smoothness_grad_step_lower_bound {p : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (α : ℝ) (y : EuclideanSpace ℝ (Fin p)) :
    α / 2 * (2 - L * α) * ‖gradient f y‖ ^ 2 ≤ f y - f (y - α • gradient f y) := by
  have h := smoothness_lower_bound hf (y - α • gradient f y) y
  rw [sub_sub_cancel y _, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs] at h
  linarith

private lemma bregman_cocoercive_of_bounds {p : ℕ} {L : ℝ}
    {φ : EuclideanSpace ℝ (Fin p) → ℝ}
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hL : 0 < L)
    (hlow : ∀ u v, φ v + ⟪g v, u - v⟫_ℝ ≤ φ u)
    (hupp : ∀ u v, φ v ≤ φ u + ⟪g u, v - u⟫_ℝ + L / 2 * ‖v - u‖ ^ 2)
    (x y : EuclideanSpace ℝ (Fin p)) :
    1 / (2 * L) * ‖g y - g x‖ ^ 2 ≤ φ y - φ x - ⟪g x, y - x⟫_ℝ := by
  set d := g y - g x
  set z := y - (1 / L) • d
  have h1 := hlow z x
  have h2 := hupp y z
  have hzx : z - x = (y - x) - (1 / L) • d := by simp [z]; abel
  have hzy : z - y = -((1 / L) • d) := by simp [z]
  rw [hzx, inner_sub_right, real_inner_smul_right] at h1
  rw [hzy, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hL), mul_pow] at h2
  have hdd' : 1 / L * ⟪g y, d⟫_ℝ - 1 / L * ⟪g x, d⟫_ℝ = 1 / L * ‖d‖ ^ 2 := by
    rw [← mul_sub, ← inner_sub_left, real_inner_self_eq_norm_sq]
  have halg : (1 / L) * ‖d‖ ^ 2 - L / 2 * ((1 / L) ^ 2 * ‖d‖ ^ 2) = 1 / (2 * L) * ‖d‖ ^ 2 := by
    have hLne : L ≠ 0 := hL.ne'
    field_simp
    ring
  linarith

/-- Bregman cocoercivity lower bound
`1 / (2 * L) * ‖gradient f y - gradient f x‖ ^ 2 ≤ f y - f x - ⟪gradient f x, y - x⟫_ℝ` for a
convex `L`-smooth function (`0 < L`) on `EuclideanSpace ℝ (Fin p)`. -/
theorem bregman_cocoercive_lower_bound {p : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f))
    (x y : EuclideanSpace ℝ (Fin p)) :
    1 / (2 * L) * ‖gradient f y - gradient f x‖ ^ 2 ≤ f y - f x - ⟪gradient f x, y - x⟫_ℝ :=
  bregman_cocoercive_of_bounds hL
    (fun u v ↦ hf_conv.add_inner_le_of_hasFDerivAt (hf_sm.hasFDerivAt v) u)
    (fun u v ↦ hf_sm.apply_le_add_inner_add_div_norm_sq u v) x y

/-- First-order Fermat optimality characterization `gradient f xStar = 0 ↔ IsMinOn f Set.univ xStar`
for a differentiable convex function on `EuclideanSpace ℝ (Fin p)`. -/
theorem gradient_eq_zero_iff_isMinOn {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (xStar : EuclideanSpace ℝ (Fin p)) :
    gradient f xStar = 0 ↔ IsMinOn f Set.univ xStar := by
  constructor
  · intro hgrad x _
    have h := hf_conv.add_inner_le_of_hasFDerivAt
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff xStar).hasGradientAt) x
    simpa [hgrad] using h
  · intro hmin
    have hloc : IsLocalMin f xStar := Filter.Eventually.of_forall fun x ↦ hmin (mem_univ x)
    have hfd : HasFDerivAt f (innerSL ℝ (gradient f xStar)) xStar :=
      hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff xStar).hasGradientAt
    have hzero : innerSL ℝ (gradient f xStar) = 0 := hloc.hasFDerivAt_eq_zero hfd
    have hsq : ‖gradient f xStar‖ ^ 2 = 0 := by
      have := congrArg (fun L : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ ↦ L (gradient f xStar)) hzero
      simpa [real_inner_self_eq_norm_sq] using this
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Existence and uniqueness of the stationary point `gradient f xStar = 0` for a differentiable
`m`-strongly convex function with `0 < m` on `EuclideanSpace ℝ (Fin p)`. -/
theorem existsUnique_gradient_eq_zero {p : ℕ} {m : ℝ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hm : 0 < m) (hf_sc : StrongConvexOn Set.univ m f) (hf_diff : Differentiable ℝ f) :
    ∃! xStar : EuclideanSpace ℝ (Fin p), gradient f xStar = 0 := by
  have hf_conv : ConvexOn ℝ Set.univ f := strongConvexOn_zero.mp (hf_sc.mono hm.le)
  set R : ℝ := 2 * ‖gradient f 0‖ / m
  have hR : 0 ≤ R := by positivity
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR⟩
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin p)) R).exists_isMinOn hne
      hf_diff.continuous.continuousOn
  have hglobal : IsMinOn f Set.univ xStar := by
    intro x _
    by_cases hx : ‖x‖ ≤ R
    · exact hxStar_min (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
    · push Not at hx
      have h0 : f xStar ≤ f 0 := hxStar_min (Metric.mem_closedBall_self hR)
      have hsc := strong_convexity_lower_bound hf_sc hf_diff x 0
      rw [sub_zero] at hsc
      have hcs : -(‖gradient f 0‖ * ‖x‖) ≤ ⟪gradient f 0, x⟫_ℝ := by
        have := abs_real_inner_le_norm (gradient f 0) x
        linarith [neg_abs_le ⟪gradient f 0, x⟫_ℝ]
      have hquad : 0 ≤ m / 2 * ‖x‖ ^ 2 - ‖gradient f 0‖ * ‖x‖ := by
        have hmx : 2 * ‖gradient f 0‖ < ‖x‖ * m := (div_lt_iff₀ hm).mp hx
        nlinarith [norm_nonneg x]
      change f xStar ≤ f x
      linarith
  refine ⟨xStar, (gradient_eq_zero_iff_isMinOn hf_conv hf_diff xStar).mpr hglobal, ?_⟩
  intro y hy
  have h1 := strong_convexity_lower_bound hf_sc hf_diff y xStar
  have h2 := strong_convexity_lower_bound hf_sc hf_diff xStar y
  rw [(gradient_eq_zero_iff_isMinOn hf_conv hf_diff xStar).mpr hglobal, inner_zero_left,
    zero_add] at h1
  rw [hy, inner_zero_left, zero_add, norm_sub_rev] at h2
  have hsq : ‖y - xStar‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

end SmoothStrongConvex

/-! ### Kronecker Vector Stacking and Block-Matrix Calculus -/

section KroneckerStacking

/-- Stacks `m` vectors in `EuclideanSpace ℝ (Fin p)` into a block-indexed vector
`Fin m × Fin p → ℝ`. -/
def stackVec {m p : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin p)) : Fin m × Fin p → ℝ :=
  fun ij ↦ (v ij.1).ofLp ij.2

theorem stackVec_def {m p : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin p)) :
    stackVec v = fun ij ↦ (v ij.1).ofLp ij.2 := rfl

@[simp, grind =]
theorem stackVec_apply {m p : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin p)) (ij : Fin m × Fin p) :
    stackVec v ij = (v ij.1).ofLp ij.2 := rfl

@[simp, grind =]
theorem stackVec_zero {m p : ℕ} : stackVec (0 : Fin m → EuclideanSpace ℝ (Fin p)) = 0 := rfl

theorem stackVec_add {m p : ℕ} (u v : Fin m → EuclideanSpace ℝ (Fin p)) :
    stackVec (u + v) = stackVec u + stackVec v := rfl

theorem stackVec_sub {m p : ℕ} (u v : Fin m → EuclideanSpace ℝ (Fin p)) :
    stackVec (u - v) = stackVec u - stackVec v := rfl

theorem stackVec_smul {m p : ℕ} (c : ℝ) (v : Fin m → EuclideanSpace ℝ (Fin p)) :
    stackVec (c • v) = c • stackVec v := rfl

/-- Injectivity characterization of `stackVec`. -/
theorem stackVec_ext_iff {m p : ℕ} {u v : Fin m → EuclideanSpace ℝ (Fin p)} :
    stackVec u = stackVec v ↔ u = v :=
  ⟨fun h ↦ funext fun i ↦ WithLp.ofLp_injective 2 <| funext fun j ↦ congr_fun h (i, j),
    congr_arg stackVec⟩

/-- Stacks a single vector `v₀ : EuclideanSpace ℝ (Fin p)` onto `Fin 1 × Fin p → ℝ`. -/
def stackOne {p : ℕ} (v₀ : EuclideanSpace ℝ (Fin p)) : Fin 1 × Fin p → ℝ := stackVec ![v₀]

theorem stackOne_def {p : ℕ} (v₀ : EuclideanSpace ℝ (Fin p)) : stackOne v₀ = stackVec ![v₀] := rfl

@[simp, grind =]
theorem stackOne_apply {p : ℕ} (v₀ : EuclideanSpace ℝ (Fin p)) (ij : Fin 1 × Fin p) :
    stackOne v₀ ij = v₀.ofLp ij.2 := by
  rw [stackOne_def, stackVec_apply, Fin.eq_zero ij.1]; rfl

/-- Stacks two vectors `v₀, v₁ : EuclideanSpace ℝ (Fin p)` onto `Fin 2 × Fin p → ℝ`. -/
def stackTwo {p : ℕ} (v₀ v₁ : EuclideanSpace ℝ (Fin p)) : Fin 2 × Fin p → ℝ := stackVec ![v₀, v₁]

theorem stackTwo_def {p : ℕ} (v₀ v₁ : EuclideanSpace ℝ (Fin p)) :
    stackTwo v₀ v₁ = stackVec ![v₀, v₁] := rfl

@[simp, grind =]
theorem stackTwo_mk_zero {p : ℕ} (v₀ v₁ : EuclideanSpace ℝ (Fin p)) (r : Fin p) :
    stackTwo v₀ v₁ (0, r) = v₀.ofLp r := rfl

@[simp, grind =]
theorem stackTwo_mk_one {p : ℕ} (v₀ v₁ : EuclideanSpace ℝ (Fin p)) (r : Fin p) :
    stackTwo v₀ v₁ (1, r) = v₁.ofLp r := rfl

/-- Stacks three vectors `v₀, v₁, v₂ : EuclideanSpace ℝ (Fin p)` onto `Fin 3 × Fin p → ℝ`. -/
def stackThree {p : ℕ} (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin p)) : Fin 3 × Fin p → ℝ :=
  stackVec ![v₀, v₁, v₂]

theorem stackThree_def {p : ℕ} (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin p)) :
    stackThree v₀ v₁ v₂ = stackVec ![v₀, v₁, v₂] := rfl

@[simp, grind =]
theorem stackThree_mk_zero {p : ℕ} (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin p)) (r : Fin p) :
    stackThree v₀ v₁ v₂ (0, r) = v₀.ofLp r := rfl

@[simp, grind =]
theorem stackThree_mk_one {p : ℕ} (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin p)) (r : Fin p) :
    stackThree v₀ v₁ v₂ (1, r) = v₁.ofLp r := rfl

@[simp, grind =]
theorem stackThree_mk_two {p : ℕ} (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin p)) (r : Fin p) :
    stackThree v₀ v₁ v₂ (2, r) = v₂.ofLp r := rfl

private lemma dotProduct_ofLp_eq_inner {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    dotProduct u.ofLp v.ofLp = ⟪u, v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- The dot product of two stacked vectors equals the sum of blockwise Euclidean inner products. -/
theorem dotProduct_stackVec {m p : ℕ} (u w : Fin m → EuclideanSpace ℝ (Fin p)) :
    dotProduct (stackVec u) (stackVec w) = ∑ i : Fin m, ⟪u i, w i⟫_ℝ := by
  simp only [dotProduct, Fintype.sum_prod_type, stackVec_apply]
  exact Finset.sum_congr rfl fun i _ ↦ dotProduct_ofLp_eq_inner (u i) (w i)

/-- Action of a Kronecker-lifted matrix `M ⊗ₖ 1` on a stacked vector `stackVec v`. -/
theorem kronecker_one_mulVec_stackVec {m n p : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → EuclideanSpace ℝ (Fin p)) :
    (M ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ stackVec v =
      stackVec (fun i ↦ ∑ j : Fin n, M i j • v j) := by
  ext ⟨i, r⟩
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_apply,
    smul_eq_mul]

/-- Bilinear form of a Kronecker-lifted matrix `M ⊗ₖ 1` evaluated on stacked vectors `stackVec u`
and `stackVec v`. -/
theorem dotProduct_stackVec_kronecker_one_mulVec {m n p : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → EuclideanSpace ℝ (Fin p))
    (v : Fin n → EuclideanSpace ℝ (Fin p)) :
    dotProduct (stackVec u) ((M ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ stackVec v) =
      ∑ i : Fin m, ∑ j : Fin n, M i j * ⟪u i, v j⟫_ℝ := by
  rw [kronecker_one_mulVec_stackVec, dotProduct_stackVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦ real_inner_smul_right (u i) (v j) (M i j)

/-- Explicit expansion of the `2 × 2` Kronecker quadratic form on `stackTwo v₀ v₁`. -/
theorem dotProduct_stackTwo_kronecker_one {p : ℕ}
    (M : Matrix (Fin 2) (Fin 2) ℝ) (v₀ v₁ : EuclideanSpace ℝ (Fin p)) :
    dotProduct (stackTwo v₀ v₁)
      ((M ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ stackTwo v₀ v₁) =
      M 0 0 * ‖v₀‖ ^ 2 + (M 0 1 + M 1 0) * ⟪v₀, v₁⟫_ℝ + M 1 1 * ‖v₁‖ ^ 2 := by
  rw [stackTwo_def, dotProduct_stackVec_kronecker_one_mulVec, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    real_inner_self_eq_norm_sq, real_inner_comm v₁ v₀]
  ring

/-- Explicit expansion of the `3 × 3` Kronecker quadratic form on `stackThree v₀ v₁ v₂`. -/
theorem dotProduct_stackThree_kronecker_one {p : ℕ}
    (M : Matrix (Fin 3) (Fin 3) ℝ) (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin p)) :
    dotProduct (stackThree v₀ v₁ v₂)
      ((M ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ stackThree v₀ v₁ v₂) =
      M 0 0 * ‖v₀‖ ^ 2 + M 1 1 * ‖v₁‖ ^ 2 + M 2 2 * ‖v₂‖ ^ 2 +
        (M 0 1 + M 1 0) * ⟪v₀, v₁⟫_ℝ +
        (M 0 2 + M 2 0) * ⟪v₀, v₂⟫_ℝ +
        (M 1 2 + M 2 1) * ⟪v₁, v₂⟫_ℝ := by
  rw [stackThree_def, dotProduct_stackVec_kronecker_one_mulVec, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    real_inner_self_eq_norm_sq, real_inner_comm v₁ v₀, real_inner_comm v₂ v₀,
    real_inner_comm v₂ v₁]
  ring

/-- Canonical equivalence `Fin 2 ⊕ Fin 1 ≃ Fin 3` sending `Sum.inl 0 ↦ 0`, `Sum.inl 1 ↦ 1`, and
`Sum.inr 0 ↦ 2`. -/
def finTwoOneEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3 where
  toFun
    | Sum.inl ⟨0, _⟩ => 0
    | Sum.inl ⟨1, _⟩ => 1
    | Sum.inr ⟨0, _⟩ => 2
  invFun
    | ⟨0, _⟩ => Sum.inl 0
    | ⟨1, _⟩ => Sum.inl 1
    | ⟨2, _⟩ => Sum.inr 0
  left_inv x := by
    rcases x with ⟨_ | _ | n, hn⟩ | ⟨_ | n, hn⟩ <;> try rfl
    all_goals omega
  right_inv y := by
    rcases y with ⟨_ | _ | _ | n, hn⟩ <;> try rfl
    omega

@[simp, grind =] theorem finTwoOneEquiv_inl_zero : finTwoOneEquiv (Sum.inl 0) = 0 := rfl
@[simp, grind =] theorem finTwoOneEquiv_inl_one : finTwoOneEquiv (Sum.inl 1) = 1 := rfl
@[simp, grind =] theorem finTwoOneEquiv_inr_zero : finTwoOneEquiv (Sum.inr 0) = 2 := rfl
@[simp, grind =] theorem finTwoOneEquiv_symm_zero : finTwoOneEquiv.symm 0 = Sum.inl 0 := rfl
@[simp, grind =] theorem finTwoOneEquiv_symm_one : finTwoOneEquiv.symm 1 = Sum.inl 1 := rfl
@[simp, grind =] theorem finTwoOneEquiv_symm_two : finTwoOneEquiv.symm 2 = Sum.inr 0 := rfl

/-- Canonical block-index equivalence `(Fin 2 × Fin p) ⊕ (Fin 1 × Fin p) ≃ Fin 3 × Fin p`
aligning `Sum.elim (stackTwo v₀ v₁) (stackOne v₂)` with `stackThree v₀ v₁ v₂`. -/
def blockTwoOneProdEquiv (p : ℕ) : (Fin 2 × Fin p) ⊕ (Fin 1 × Fin p) ≃ Fin 3 × Fin p where
  toFun
    | Sum.inl (i, r) => (finTwoOneEquiv (Sum.inl i), r)
    | Sum.inr (i, r) => (finTwoOneEquiv (Sum.inr i), r)
  invFun kr :=
    match finTwoOneEquiv.symm kr.1 with
    | Sum.inl i => Sum.inl (i, kr.2)
    | Sum.inr i => Sum.inr (i, kr.2)
  left_inv x := by rcases x with ⟨i, r⟩ | ⟨i, r⟩ <;> simp
  right_inv kr := by
    rcases kr with ⟨k, r⟩
    rcases h : finTwoOneEquiv.symm k with i | i <;>
      simp [← finTwoOneEquiv.eq_symm_apply.mp h.symm]

@[simp, grind =]
theorem blockTwoOneProdEquiv_inl {p : ℕ} (i : Fin 2) (r : Fin p) :
    blockTwoOneProdEquiv p (Sum.inl (i, r)) = (finTwoOneEquiv (Sum.inl i), r) := rfl

@[simp, grind =]
theorem blockTwoOneProdEquiv_inr {p : ℕ} (i : Fin 1) (r : Fin p) :
    blockTwoOneProdEquiv p (Sum.inr (i, r)) = (finTwoOneEquiv (Sum.inr i), r) := rfl

@[simp, grind =]
theorem blockTwoOneProdEquiv_symm_zero {p : ℕ} (r : Fin p) :
    (blockTwoOneProdEquiv p).symm (0, r) = Sum.inl (0, r) := rfl

@[simp, grind =]
theorem blockTwoOneProdEquiv_symm_one {p : ℕ} (r : Fin p) :
    (blockTwoOneProdEquiv p).symm (1, r) = Sum.inl (1, r) := rfl

@[simp, grind =]
theorem blockTwoOneProdEquiv_symm_two {p : ℕ} (r : Fin p) :
    (blockTwoOneProdEquiv p).symm (2, r) = Sum.inr (0, r) := rfl

/-- Precomposing `stackThree v₀ v₁ v₂` with `blockTwoOneProdEquiv p` recovers
`Sum.elim (stackTwo v₀ v₁) (stackOne v₂)`. -/
theorem stackThree_comp_blockTwoOneProdEquiv {p : ℕ} (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin p)) :
    stackThree v₀ v₁ v₂ ∘ blockTwoOneProdEquiv p = Sum.elim (stackTwo v₀ v₁) (stackOne v₂) := by
  funext x
  rcases x with ⟨⟨_ | _ | n, hn⟩, r⟩ | ⟨⟨_ | n, hn⟩, r⟩ <;> try rfl
  all_goals omega

/-- Precomposing `Sum.elim (stackTwo v₀ v₁) (stackOne v₂)` with `(blockTwoOneProdEquiv p).symm`
recovers `stackThree v₀ v₁ v₂`. -/
theorem sumElim_stackTwo_stackOne_comp_symm {p : ℕ} (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin p)) :
    Sum.elim (stackTwo v₀ v₁) (stackOne v₂) ∘ (blockTwoOneProdEquiv p).symm =
      stackThree v₀ v₁ v₂ := by
  rw [← stackThree_comp_blockTwoOneProdEquiv v₀ v₁ v₂]; funext kr; simp

/-- Canonical equivalence `Fin p ⊕ Fin p ≃ Fin 2 × Fin p` sending `Sum.inl r ↦ (0, r)` and
`Sum.inr r ↦ (1, r)`. -/
def finSumSelfEquivTwoProd (p : ℕ) : Fin p ⊕ Fin p ≃ Fin 2 × Fin p where
  toFun
    | Sum.inl r => (0, r)
    | Sum.inr r => (1, r)
  invFun
    | (⟨0, _⟩, r) => Sum.inl r
    | (⟨1, _⟩, r) => Sum.inr r
  left_inv x := by rcases x with r | r <;> rfl
  right_inv kr := by
    rcases kr with ⟨⟨_ | _ | n, hn⟩, r⟩ <;> try rfl
    omega

@[simp, grind =]
theorem finSumSelfEquivTwoProd_inl {p : ℕ} (r : Fin p) :
    finSumSelfEquivTwoProd p (Sum.inl r) = (0, r) := rfl

@[simp, grind =]
theorem finSumSelfEquivTwoProd_inr {p : ℕ} (r : Fin p) :
    finSumSelfEquivTwoProd p (Sum.inr r) = (1, r) := rfl

@[simp, grind =]
theorem finSumSelfEquivTwoProd_symm_zero {p : ℕ} (r : Fin p) :
    (finSumSelfEquivTwoProd p).symm (0, r) = Sum.inl r := rfl

@[simp, grind =]
theorem finSumSelfEquivTwoProd_symm_one {p : ℕ} (r : Fin p) :
    (finSumSelfEquivTwoProd p).symm (1, r) = Sum.inr r := rfl

/-- Precomposing `stackTwo u v` with `finSumSelfEquivTwoProd p` equals `Sum.elim u.ofLp v.ofLp`. -/
theorem sumElim_ofLp_eq_stackTwo_comp (p : ℕ) (u v : EuclideanSpace ℝ (Fin p)) :
    Sum.elim u.ofLp v.ofLp = stackTwo u v ∘ finSumSelfEquivTwoProd p := by
  funext x; rcases x with r | r <;> rfl

/-- Precomposing `Sum.elim u.ofLp v.ofLp` with `(finSumSelfEquivTwoProd p).symm` equals
`stackTwo u v`. -/
theorem sumElim_ofLp_comp_finSumSelfEquivTwoProd_symm (p : ℕ) (u v : EuclideanSpace ℝ (Fin p)) :
    Sum.elim u.ofLp v.ofLp ∘ (finSumSelfEquivTwoProd p).symm = stackTwo u v := by
  rw [sumElim_ofLp_eq_stackTwo_comp]; funext kr; simp

private lemma dotProduct_submatrix_equiv_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix β β ℝ) (e : α ≃ β) (z : α → ℝ) :
    dotProduct z (M.submatrix e e *ᵥ z) = dotProduct (z ∘ e.symm) (M *ᵥ (z ∘ e.symm)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [e.symm_apply_apply, ← e.sum_comp]
  refine congr_arg (z i * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [e.symm_apply_apply]

end KroneckerStacking

/-! ### Classical Discrete-Time Dissipativity and LMI Synthesis -/

section ClassicalDissipativity

/-- Predicate asserting that state sequence `ξ : ℕ → nξ → ℝ` and input sequence
`w : ℕ → nw → ℝ` satisfy the discrete-time linear state-space recursion
`ξ (k + 1) = A *ᵥ ξ k + B *ᵥ w k` for every `k : ℕ`. -/
def IsLTITrajectory {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    (A : Matrix nξ nξ ℝ) (B : Matrix nξ nw ℝ) (ξ : ℕ → nξ → ℝ) (w : ℕ → nw → ℝ) : Prop :=
  ∀ k : ℕ, ξ (k + 1) = A *ᵥ ξ k + B *ᵥ w k

theorem isLTITrajectory_def {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    (A : Matrix nξ nξ ℝ) (B : Matrix nξ nw ℝ) (ξ : ℕ → nξ → ℝ) (w : ℕ → nw → ℝ) :
    IsLTITrajectory A B ξ w = (∀ k : ℕ, ξ (k + 1) = A *ᵥ ξ k + B *ᵥ w k) := rfl

@[simp, grind =]
theorem isLTITrajectory_iff {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    {A : Matrix nξ nξ ℝ} {B : Matrix nξ nw ℝ} {ξ : ℕ → nξ → ℝ} {w : ℕ → nw → ℝ} :
    IsLTITrajectory A B ξ w ↔ ∀ k : ℕ, ξ (k + 1) = A *ᵥ ξ k + B *ᵥ w k := Iff.rfl

/-- Canonical state trajectory generated from initial state `ξ₀` and input sequence `w` under
`ξ (k + 1) = A *ᵥ ξ k + B *ᵥ w k`. -/
def ltiTrajectory {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    (A : Matrix nξ nξ ℝ) (B : Matrix nξ nw ℝ) (ξ₀ : nξ → ℝ) (w : ℕ → nw → ℝ) : ℕ → nξ → ℝ
  | 0 => ξ₀
  | k + 1 => A *ᵥ ltiTrajectory A B ξ₀ w k + B *ᵥ w k

@[simp, grind =]
theorem ltiTrajectory_zero {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    (A : Matrix nξ nξ ℝ) (B : Matrix nξ nw ℝ) (ξ₀ : nξ → ℝ) (w : ℕ → nw → ℝ) :
    ltiTrajectory A B ξ₀ w 0 = ξ₀ := rfl

@[simp, grind =]
theorem ltiTrajectory_succ {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    (A : Matrix nξ nξ ℝ) (B : Matrix nξ nw ℝ) (ξ₀ : nξ → ℝ) (w : ℕ → nw → ℝ) (k : ℕ) :
    ltiTrajectory A B ξ₀ w (k + 1) = A *ᵥ ltiTrajectory A B ξ₀ w k + B *ᵥ w k := rfl

/-- `ltiTrajectory A B ξ₀ w` satisfies `IsLTITrajectory A B`. -/
theorem isLTITrajectory_ltiTrajectory {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    (A : Matrix nξ nξ ℝ) (B : Matrix nξ nw ℝ) (ξ₀ : nξ → ℝ) (w : ℕ → nw → ℝ) :
    IsLTITrajectory A B (ltiTrajectory A B ξ₀ w) w := fun _ ↦ rfl

/-- Dissipativity of the discrete-time linear dynamics `(A, B)` with respect to supply rate `S`:
existence of a nonnegative storage function `V` satisfying `V (ξ (k + 1)) - V (ξ k) ≤ S (ξ k) (w k)`
along all trajectories. -/
def IsDissipative {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    (A : Matrix nξ nξ ℝ) (B : Matrix nξ nw ℝ) (S : (nξ → ℝ) → (nw → ℝ) → ℝ) : Prop :=
  ∃ V : (nξ → ℝ) → ℝ, (∀ ξ, 0 ≤ V ξ) ∧
    ∀ (ξ : ℕ → nξ → ℝ) (w : ℕ → nw → ℝ),
      IsLTITrajectory A B ξ w → ∀ k : ℕ, V (ξ (k + 1)) - V (ξ k) ≤ S (ξ k) (w k)

theorem isDissipative_def {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    (A : Matrix nξ nξ ℝ) (B : Matrix nξ nw ℝ) (S : (nξ → ℝ) → (nw → ℝ) → ℝ) :
    IsDissipative A B S =
      (∃ V : (nξ → ℝ) → ℝ, (∀ ξ, 0 ≤ V ξ) ∧
        ∀ (ξ : ℕ → nξ → ℝ) (w : ℕ → nw → ℝ),
          IsLTITrajectory A B ξ w → ∀ k : ℕ, V (ξ (k + 1)) - V (ξ k) ≤ S (ξ k) (w k)) := rfl

@[grind =]
theorem isDissipative_iff {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    {A : Matrix nξ nξ ℝ} {B : Matrix nξ nw ℝ} {S : (nξ → ℝ) → (nw → ℝ) → ℝ} :
    IsDissipative A B S ↔
      ∃ V : (nξ → ℝ) → ℝ, (∀ ξ, 0 ≤ V ξ) ∧
        ∀ (ξ : ℕ → nξ → ℝ) (w : ℕ → nw → ℝ),
          IsLTITrajectory A B ξ w → ∀ k : ℕ, V (ξ (k + 1)) - V (ξ k) ≤ S (ξ k) (w k) := Iff.rfl

/-- Exponential dissipativity of `(A, B)` with rate factor `ρ` and supply rate `S`: existence of a
nonnegative storage function `V` satisfying `V (ξ (k + 1)) - ρ ^ 2 * V (ξ k) ≤ S (ξ k) (w k)` along
all trajectories. -/
def IsExpDissipative {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    (A : Matrix nξ nξ ℝ) (B : Matrix nξ nw ℝ) (ρ : ℝ) (S : (nξ → ℝ) → (nw → ℝ) → ℝ) : Prop :=
  ∃ V : (nξ → ℝ) → ℝ, (∀ ξ, 0 ≤ V ξ) ∧
    ∀ (ξ : ℕ → nξ → ℝ) (w : ℕ → nw → ℝ),
      IsLTITrajectory A B ξ w → ∀ k : ℕ, V (ξ (k + 1)) - ρ ^ 2 * V (ξ k) ≤ S (ξ k) (w k)

theorem isExpDissipative_def {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    (A : Matrix nξ nξ ℝ) (B : Matrix nξ nw ℝ) (ρ : ℝ) (S : (nξ → ℝ) → (nw → ℝ) → ℝ) :
    IsExpDissipative A B ρ S =
      (∃ V : (nξ → ℝ) → ℝ, (∀ ξ, 0 ≤ V ξ) ∧
        ∀ (ξ : ℕ → nξ → ℝ) (w : ℕ → nw → ℝ),
          IsLTITrajectory A B ξ w →
            ∀ k : ℕ, V (ξ (k + 1)) - ρ ^ 2 * V (ξ k) ≤ S (ξ k) (w k)) := rfl

@[grind =]
theorem isExpDissipative_iff {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    {A : Matrix nξ nξ ℝ} {B : Matrix nξ nw ℝ} {ρ : ℝ} {S : (nξ → ℝ) → (nw → ℝ) → ℝ} :
    IsExpDissipative A B ρ S ↔
      ∃ V : (nξ → ℝ) → ℝ, (∀ ξ, 0 ≤ V ξ) ∧
        ∀ (ξ : ℕ → nξ → ℝ) (w : ℕ → nw → ℝ),
          IsLTITrajectory A B ξ w →
            ∀ k : ℕ, V (ξ (k + 1)) - ρ ^ 2 * V (ξ k) ≤ S (ξ k) (w k) := Iff.rfl

@[simp, grind =]
theorem isExpDissipative_one_iff {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    (A : Matrix nξ nξ ℝ) (B : Matrix nξ nw ℝ) (S : (nξ → ℝ) → (nw → ℝ) → ℝ) :
    IsExpDissipative A B 1 S ↔ IsDissipative A B S := by
  simp [IsExpDissipative, IsDissipative]

/-- Exponential dissipativity with `ρ ^ 2 ≤ 1` implies standard dissipativity (`ρ = 1`). -/
theorem IsExpDissipative.isDissipative {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    {A : Matrix nξ nξ ℝ} {B : Matrix nξ nw ℝ} {ρ : ℝ} {S : (nξ → ℝ) → (nw → ℝ) → ℝ}
    (hexp : IsExpDissipative A B ρ S) (hρ : ρ ^ 2 ≤ 1) :
    IsDissipative A B S := by
  obtain ⟨V, hV_nn, hV_step⟩ := hexp
  refine ⟨V, hV_nn, fun ξ w htraj k ↦ ?_⟩
  have hle : ρ ^ 2 * V (ξ k) ≤ 1 * V (ξ k) := mul_le_mul_of_nonneg_right hρ (hV_nn (ξ k))
  linarith [hV_step ξ w htraj k]

/-- One-step Lyapunov contraction `V (ξ (k + 1)) ≤ ρ ^ 2 * V (ξ k)` from the exponential
dissipation inequality when the supply rate is nonpositive along the trajectory. -/
theorem lyapunov_step_of_supply_nonpos {state input : Type*}
    {V : state → ℝ} {S : state → input → ℝ} {ρ : ℝ} {ξ : ℕ → state} {w : ℕ → input}
    (hdiss : ∀ k : ℕ, V (ξ (k + 1)) - ρ ^ 2 * V (ξ k) ≤ S (ξ k) (w k))
    (hS : ∀ k : ℕ, S (ξ k) (w k) ≤ 0) (k : ℕ) :
    V (ξ (k + 1)) ≤ ρ ^ 2 * V (ξ k) := by
  linarith [hdiss k, hS k]

/-- Geometric Lyapunov decay `V (ξ k) ≤ (ρ ^ 2) ^ k * V (ξ 0)` along any trajectory satisfying the
exponential dissipation inequality with nonpositive supply rate. -/
theorem lyapunov_pow_le_of_supply_nonpos {state input : Type*}
    {V : state → ℝ} {S : state → input → ℝ} {ρ : ℝ} {ξ : ℕ → state} {w : ℕ → input}
    (hdiss : ∀ k : ℕ, V (ξ (k + 1)) - ρ ^ 2 * V (ξ k) ≤ S (ξ k) (w k))
    (hS : ∀ k : ℕ, S (ξ k) (w k) ≤ 0) (k : ℕ) :
    V (ξ k) ≤ (ρ ^ 2) ^ k * V (ξ 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := lyapunov_step_of_supply_nonpos hdiss hS k
    have hmul := mul_le_mul_of_nonneg_left ih (sq_nonneg ρ)
    rw [← mul_assoc, ← pow_succ'] at hmul
    exact hstep.trans hmul

/-- Quadratic supply rate `S(ξ, w) = [ξ; w]ᵀ X [ξ; w]` determined by a block matrix
`X : Matrix (nξ ⊕ nw) (nξ ⊕ nw) ℝ`. -/
def quadraticSupplyRate {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    (X : Matrix (nξ ⊕ nw) (nξ ⊕ nw) ℝ) (ξ : nξ → ℝ) (w : nw → ℝ) : ℝ :=
  dotProduct (Sum.elim ξ w) (X *ᵥ Sum.elim ξ w)

theorem quadraticSupplyRate_def {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    (X : Matrix (nξ ⊕ nw) (nξ ⊕ nw) ℝ) (ξ : nξ → ℝ) (w : nw → ℝ) :
    quadraticSupplyRate X ξ w = dotProduct (Sum.elim ξ w) (X *ᵥ Sum.elim ξ w) := rfl

@[simp, grind =]
theorem quadraticSupplyRate_apply {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    (X : Matrix (nξ ⊕ nw) (nξ ⊕ nw) ℝ) (ξ : nξ → ℝ) (w : nw → ℝ) :
    quadraticSupplyRate X ξ w = dotProduct (Sum.elim ξ w) (X *ᵥ Sum.elim ξ w) := rfl

/-- Quadratic storage function `V(ξ) = ξᵀ P ξ` determined by `P : Matrix nξ nξ ℝ`. -/
def quadraticStorage {nξ : Type*} [Fintype nξ] (P : Matrix nξ nξ ℝ) (ξ : nξ → ℝ) : ℝ :=
  dotProduct ξ (P *ᵥ ξ)

theorem quadraticStorage_def {nξ : Type*} [Fintype nξ] (P : Matrix nξ nξ ℝ) (ξ : nξ → ℝ) :
    quadraticStorage P ξ = dotProduct ξ (P *ᵥ ξ) := rfl

@[simp, grind =]
theorem quadraticStorage_apply {nξ : Type*} [Fintype nξ] (P : Matrix nξ nξ ℝ) (ξ : nξ → ℝ) :
    quadraticStorage P ξ = dotProduct ξ (P *ᵥ ξ) := rfl

/-- Nonnegativity `0 ≤ quadraticStorage P ξ` for every positive semidefinite matrix `0 ≤ P`. -/
theorem quadraticStorage_nonneg {nξ : Type*} [Fintype nξ]
    {P : Matrix nξ nξ ℝ} (hP : 0 ≤ P) (ξ : nξ → ℝ) : 0 ≤ quadraticStorage P ξ := by
  simpa [quadraticStorage_def] using hP.posSemidef.dotProduct_mulVec_nonneg ξ

/-- Explicit expansion of `quadraticStorage (P_tilde ⊗ₖ 1)` on `stackTwo v₀ v₁`. -/
theorem quadraticStorage_kronecker_one_stackTwo {p : ℕ}
    (P_tilde : Matrix (Fin 2) (Fin 2) ℝ) (v₀ v₁ : EuclideanSpace ℝ (Fin p)) :
    quadraticStorage (P_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) (stackTwo v₀ v₁) =
      P_tilde 0 0 * ‖v₀‖ ^ 2 + (P_tilde 0 1 + P_tilde 1 0) * ⟪v₀, v₁⟫_ℝ +
        P_tilde 1 1 * ‖v₁‖ ^ 2 := by
  rw [quadraticStorage_def, dotProduct_stackTwo_kronecker_one]

/-- Discrete-time dissipation block matrix
`[Aᵀ P A - ρ² P, Aᵀ P B; Bᵀ P A, Bᵀ P B] : Matrix (nξ ⊕ nw) (nξ ⊕ nw) ℝ`. -/
def discreteLMIBlock {nξ nw : Type*} [Fintype nξ]
    (A : Matrix nξ nξ ℝ) (B : Matrix nξ nw ℝ) (P : Matrix nξ nξ ℝ) (ρ : ℝ) :
    Matrix (nξ ⊕ nw) (nξ ⊕ nw) ℝ :=
  Matrix.fromBlocks (Aᵀ * P * A - (ρ ^ 2) • P) (Aᵀ * P * B) (Bᵀ * P * A) (Bᵀ * P * B)

theorem discreteLMIBlock_def {nξ nw : Type*} [Fintype nξ]
    (A : Matrix nξ nξ ℝ) (B : Matrix nξ nw ℝ) (P : Matrix nξ nξ ℝ) (ρ : ℝ) :
    discreteLMIBlock A B P ρ =
      Matrix.fromBlocks (Aᵀ * P * A - (ρ ^ 2) • P) (Aᵀ * P * B) (Bᵀ * P * A) (Bᵀ * P * B) := rfl

/-- Additivity of `discreteLMIBlock` in the storage matrix `P`. -/
theorem discreteLMIBlock_add {nξ nw : Type*} [Fintype nξ]
    (A : Matrix nξ nξ ℝ) (B : Matrix nξ nw ℝ) (P₁ P₂ : Matrix nξ nξ ℝ) (ρ : ℝ) :
    discreteLMIBlock A B (P₁ + P₂) ρ =
      discreteLMIBlock A B P₁ ρ + discreteLMIBlock A B P₂ ρ := by
  simp only [discreteLMIBlock_def, fromBlocks_add, Matrix.mul_add, Matrix.add_mul, smul_add,
    sub_add_sub_comm]

/-- Real scalar homogeneity of `discreteLMIBlock` in the storage matrix `P`. -/
theorem discreteLMIBlock_smul {nξ nw : Type*} [Fintype nξ]
    (A : Matrix nξ nξ ℝ) (B : Matrix nξ nw ℝ) (c : ℝ) (P : Matrix nξ nξ ℝ) (ρ : ℝ) :
    discreteLMIBlock A B (c • P) ρ = c • discreteLMIBlock A B P ρ := by
  simp only [discreteLMIBlock_def, fromBlocks_smul, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
    smul_comm (ρ ^ 2) c]

/-- Symmetry of `discreteLMIBlock A B P ρ` whenever `P` is symmetric. -/
theorem isSymm_discreteLMIBlock {nξ nw : Type*} [Fintype nξ]
    {A : Matrix nξ nξ ℝ} {B : Matrix nξ nw ℝ} {P : Matrix nξ nξ ℝ} (hP : P.IsSymm) (ρ : ℝ) :
    (discreteLMIBlock A B P ρ).IsSymm := by
  rw [Matrix.IsSymm, discreteLMIBlock_def, Matrix.fromBlocks_transpose]
  have h11 : (Aᵀ * P * A - (ρ ^ 2) • P)ᵀ = Aᵀ * P * A - (ρ ^ 2) • P := by
    rw [transpose_sub, transpose_smul, transpose_mul, transpose_mul, transpose_transpose,
      hP.eq, Matrix.mul_assoc]
  have h12 : (Aᵀ * P * B)ᵀ = Bᵀ * P * A := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hP.eq, Matrix.mul_assoc]
  have h21 : (Bᵀ * P * A)ᵀ = Aᵀ * P * B := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hP.eq, Matrix.mul_assoc]
  have h22 : (Bᵀ * P * B)ᵀ = Bᵀ * P * B := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hP.eq, Matrix.mul_assoc]
  rw [h11, h12, h21, h22]

/-- In `MatrixOrder`, `0 ≤ P` and `discreteLMIBlock A B P ρ - X ≤ 0` imply `X.IsSymm`. -/
theorem isSymm_of_discreteLMIBlock_sub_nonpos {nξ nw : Type*} [Fintype nξ]
    {A : Matrix nξ nξ ℝ} {B : Matrix nξ nw ℝ} {P : Matrix nξ nξ ℝ}
    {X : Matrix (nξ ⊕ nw) (nξ ⊕ nw) ℝ} {ρ : ℝ}
    (hP : 0 ≤ P) (hlmi : discreteLMIBlock A B P ρ - X ≤ 0) : X.IsSymm := by
  have hPsym : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.posSemidef.isHermitian
  have hMsym : (discreteLMIBlock A B P ρ).IsSymm := isSymm_discreteLMIBlock hPsym ρ
  have hpos : (X - discreteLMIBlock A B P ρ).PosSemidef := Matrix.le_iff.mp (sub_nonpos.mp hlmi)
  have hDiffSym : (X - discreteLMIBlock A B P ρ).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hpos.isHermitian
  rw [show X = (X - discreteLMIBlock A B P ρ) + discreteLMIBlock A B P ρ from
    (sub_add_cancel X _).symm]
  exact hDiffSym.add hMsym

private lemma dotProduct_mul_transpose_mulVec {nξ k₁ k₂ : Type*}
    [Fintype nξ] [Fintype k₁] [Fintype k₂]
    (P : Matrix nξ nξ ℝ) (M₁ : Matrix nξ k₁ ℝ) (M₂ : Matrix nξ k₂ ℝ)
    (x : k₁ → ℝ) (y : k₂ → ℝ) :
    dotProduct x ((M₁ᵀ * P * M₂) *ᵥ y) = dotProduct (M₁ *ᵥ x) (P *ᵥ (M₂ *ᵥ y)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma dotProduct_sumElim {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    (u₁ u₂ : nξ → ℝ) (v₁ v₂ : nw → ℝ) :
    dotProduct (Sum.elim u₁ v₁) (Sum.elim u₂ v₂) = dotProduct u₁ u₂ + dotProduct v₁ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma dotProduct_discreteLMIBlock_mulVec {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    (A : Matrix nξ nξ ℝ) (B : Matrix nξ nw ℝ) (P : Matrix nξ nξ ℝ) (ρ : ℝ)
    (u : nξ → ℝ) (v : nw → ℝ) :
    dotProduct (Sum.elim u v) (discreteLMIBlock A B P ρ *ᵥ Sum.elim u v) =
      quadraticStorage P (A *ᵥ u + B *ᵥ v) - ρ ^ 2 * quadraticStorage P u := by
  rw [discreteLMIBlock_def, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_sumElim, dotProduct_add,
    sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    dotProduct_mul_transpose_mulVec, quadraticStorage_def, mulVec_add, add_dotProduct]
  ring

/-- Quadratic dissipation step inequality along any LTI trajectory when
`discreteLMIBlock A B P ρ - X ≤ 0` (requiring no definiteness sign on `P`). -/
theorem dissipation_ineq_of_lmi_nonpos {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    {A : Matrix nξ nξ ℝ} {B : Matrix nξ nw ℝ} {P : Matrix nξ nξ ℝ}
    {X : Matrix (nξ ⊕ nw) (nξ ⊕ nw) ℝ} {ρ : ℝ} {ξ : ℕ → nξ → ℝ} {w : ℕ → nw → ℝ}
    (hlmi : discreteLMIBlock A B P ρ - X ≤ 0) (htraj : IsLTITrajectory A B ξ w) (k : ℕ) :
    quadraticStorage P (ξ (k + 1)) - ρ ^ 2 * quadraticStorage P (ξ k) ≤
      quadraticSupplyRate X (ξ k) (w k) := by
  have hpsd : (X - discreteLMIBlock A B P ρ).PosSemidef := Matrix.le_iff.mp (sub_nonpos.mp hlmi)
  let z : nξ ⊕ nw → ℝ := Sum.elim (ξ k) (w k)
  have hnn : 0 ≤ dotProduct z ((X - discreteLMIBlock A B P ρ) *ᵥ z) := by
    simpa using hpsd.dotProduct_mulVec_nonneg z
  rw [sub_mulVec, dotProduct_sub] at hnn
  have hident := dotProduct_discreteLMIBlock_mulVec A B P ρ (ξ k) (w k)
  rw [← htraj k] at hident
  dsimp only [z] at hnn
  rw [hident, ← quadraticSupplyRate_def] at hnn
  linarith

/-- Discrete-time quadratic dissipation synthesis: if `0 ≤ P` and
`discreteLMIBlock A B P ρ - X ≤ 0`, then `quadraticStorage P` is globally nonnegative and
satisfies the exponential dissipation inequality along every LTI trajectory `(ξ, w)`. -/
theorem dissipation_ineq_of_discrete_lmi {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    {A : Matrix nξ nξ ℝ} {B : Matrix nξ nw ℝ} {P : Matrix nξ nξ ℝ}
    {X : Matrix (nξ ⊕ nw) (nξ ⊕ nw) ℝ} {ρ : ℝ} {ξ : ℕ → nξ → ℝ} {w : ℕ → nw → ℝ}
    (hP : 0 ≤ P) (hlmi : discreteLMIBlock A B P ρ - X ≤ 0) (htraj : IsLTITrajectory A B ξ w) :
    (∀ z : nξ → ℝ, 0 ≤ quadraticStorage P z) ∧
      ∀ k : ℕ, quadraticStorage P (ξ (k + 1)) - ρ ^ 2 * quadraticStorage P (ξ k) ≤
        quadraticSupplyRate X (ξ k) (w k) :=
  ⟨quadraticStorage_nonneg hP, dissipation_ineq_of_lmi_nonpos hlmi htraj⟩

/-- Exponential dissipativity of `(A, B)` with respect to `quadraticSupplyRate X` certified by a
positive semidefinite matrix `0 ≤ P` solving `discreteLMIBlock A B P ρ - X ≤ 0`. -/
theorem isExpDissipative_of_discrete_lmi {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    {A : Matrix nξ nξ ℝ} {B : Matrix nξ nw ℝ} {P : Matrix nξ nξ ℝ}
    {X : Matrix (nξ ⊕ nw) (nξ ⊕ nw) ℝ} {ρ : ℝ}
    (hP : 0 ≤ P) (hlmi : discreteLMIBlock A B P ρ - X ≤ 0) :
    IsExpDissipative A B ρ (quadraticSupplyRate X) :=
  ⟨quadraticStorage P, quadraticStorage_nonneg hP,
    fun _ _ htraj ↦ dissipation_ineq_of_lmi_nonpos hlmi htraj⟩

/-- Convexity of the semidefinite LMI feasible set
`{P : Matrix nξ nξ ℝ | 0 ≤ P ∧ discreteLMIBlock A B P ρ - X ≤ 0}` for fixed `A, B, X, ρ`. -/
theorem convex_discreteLMIFeasibleSet {nξ nw : Type*} [Fintype nξ]
    (A : Matrix nξ nξ ℝ) (B : Matrix nξ nw ℝ) (X : Matrix (nξ ⊕ nw) (nξ ⊕ nw) ℝ) (ρ : ℝ) :
    Convex ℝ {P : Matrix nξ nξ ℝ | 0 ≤ P ∧ discreteLMIBlock A B P ρ - X ≤ 0} := by
  intro P₁ hP₁ P₂ hP₂ a b ha hb hab
  rw [Set.mem_ofPred_eq] at hP₁ hP₂ ⊢
  refine ⟨((hP₁.1.posSemidef.smul ha).add (hP₂.1.posSemidef.smul hb)).nonneg, ?_⟩
  rw [Matrix.le_iff]
  have h₁ : (X - discreteLMIBlock A B P₁ ρ).PosSemidef := Matrix.le_iff.mp (sub_nonpos.mp hP₁.2)
  have h₂ : (X - discreteLMIBlock A B P₂ ρ).PosSemidef := Matrix.le_iff.mp (sub_nonpos.mp hP₂.2)
  have hlin : 0 - (discreteLMIBlock A B (a • P₁ + b • P₂) ρ - X) =
      a • (X - discreteLMIBlock A B P₁ ρ) + b • (X - discreteLMIBlock A B P₂ ρ) := by
    rw [discreteLMIBlock_add, discreteLMIBlock_smul, discreteLMIBlock_smul]
    ext i j
    simp only [Matrix.zero_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    have hXab : X i j = a * X i j + b * X i j := by rw [← add_mul, hab, one_mul]
    linarith
  rw [hlin]
  exact (h₁.smul ha).add (h₂.smul hb)

/-- Reduced `3 × 3` dissipation matrix obtained by reindexing `discreteLMIBlock A B P ρ` along
`finTwoOneEquiv` for `2 × 2` state and `2 × 1` input dimension templates. -/
def reducedDiscreteLMI3 (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (ρ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (discreteLMIBlock A B P ρ).submatrix finTwoOneEquiv.symm finTwoOneEquiv.symm

theorem reducedDiscreteLMI3_def (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (ρ : ℝ) :
    reducedDiscreteLMI3 A B P ρ =
      (discreteLMIBlock A B P ρ).submatrix finTwoOneEquiv.symm finTwoOneEquiv.symm := rfl

private lemma transpose_kronecker_one {m n p : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (M ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))ᵀ = Mᵀ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]

private lemma triple_mul_kronecker_one {k₁ k₂ m p : ℕ}
    (M₁ : Matrix (Fin m) (Fin k₁) ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (M₂ : Matrix (Fin m) (Fin k₂) ℝ) :
    (M₁ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))ᵀ * (P ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *
        (M₂ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) =
      (M₁ᵀ * P * M₂) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [transpose_kronecker_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.one_mul]

/-- Exact Kronecker block-reindexing identity identifying `discreteLMIBlock` of `⊗ₖ 1` lifts with
the `blockTwoOneProdEquiv p` submatrix of `reducedDiscreteLMI3 ⊗ₖ 1`. -/
theorem discreteLMIBlock_kronecker_one_eq_submatrix (p : ℕ)
    (A_tilde : Matrix (Fin 2) (Fin 2) ℝ) (B_tilde : Matrix (Fin 2) (Fin 1) ℝ)
    (P_tilde : Matrix (Fin 2) (Fin 2) ℝ) (ρ : ℝ) :
    discreteLMIBlock (A_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
        (B_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
        (P_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) ρ =
      (reducedDiscreteLMI3 A_tilde B_tilde P_tilde ρ ⊗ₖ
        (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
        (blockTwoOneProdEquiv p) (blockTwoOneProdEquiv p) := by
  have h11 : (A_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))ᵀ *
        (P_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *
        (A_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) -
        (ρ ^ 2) • (P_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) =
      (A_tildeᵀ * P_tilde * A_tilde - (ρ ^ 2) • P_tilde) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) := by
    rw [triple_mul_kronecker_one]
    ext ⟨i, r⟩ ⟨j, s⟩
    simp [sub_mul, mul_assoc]
  rw [discreteLMIBlock_def, h11, triple_mul_kronecker_one, triple_mul_kronecker_one,
    triple_mul_kronecker_one]
  ext x y
  rcases x with ⟨i, r⟩ | ⟨i, r⟩ <;> rcases y with ⟨j, s⟩ | ⟨j, s⟩ <;>
    simp [reducedDiscreteLMI3, discreteLMIBlock]

/-- Lifting a `3 × 3` reduced LMI `reducedDiscreteLMI3 A_tilde B_tilde P_tilde ρ - X_tilde ≤ 0`
via Kronecker products with `1 : Matrix (Fin p) (Fin p) ℝ` preserves positive semidefiniteness,
symmetry, LMI feasibility, and quadratic supply-rate evaluation on stacked vectors. -/
theorem discreteLMIBlock_kronecker_one_le_zero_of_reduced (p : ℕ)
    {A_tilde : Matrix (Fin 2) (Fin 2) ℝ} {B_tilde : Matrix (Fin 2) (Fin 1) ℝ}
    {P_tilde : Matrix (Fin 2) (Fin 2) ℝ} {X_tilde : Matrix (Fin 3) (Fin 3) ℝ} {ρ : ℝ}
    (hX : X_tilde.IsSymm) (hP : 0 ≤ P_tilde)
    (hlmi : reducedDiscreteLMI3 A_tilde B_tilde P_tilde ρ - X_tilde ≤ 0) :
    let A := A_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)
    let B := B_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)
    let P := P_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)
    let X := (X_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
      (blockTwoOneProdEquiv p) (blockTwoOneProdEquiv p)
    0 ≤ P ∧ X.IsSymm ∧ discreteLMIBlock A B P ρ - X ≤ 0 ∧
      ∀ v₀ v₁ w₀ : EuclideanSpace ℝ (Fin p),
        quadraticSupplyRate X (stackTwo v₀ v₁) (stackOne w₀) =
          dotProduct (stackThree v₀ v₁ w₀)
            ((X_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ stackThree v₀ v₁ w₀) := by
  dsimp only
  refine ⟨(hP.posSemidef.kronecker Matrix.PosSemidef.one).nonneg, ?_, ?_, ?_⟩
  · have hXk : (X_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).IsSymm := by
      rw [Matrix.IsSymm, transpose_kronecker_one, hX.eq]
    exact hXk.submatrix _
  · rw [Matrix.le_iff, discreteLMIBlock_kronecker_one_eq_submatrix]
    have hpsd : (0 - (reducedDiscreteLMI3 A_tilde B_tilde P_tilde ρ - X_tilde)).PosSemidef :=
      Matrix.le_iff.mp hlmi
    have hsub : 0 -
        ((reducedDiscreteLMI3 A_tilde B_tilde P_tilde ρ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
          (blockTwoOneProdEquiv p) (blockTwoOneProdEquiv p) -
        (X_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
          (blockTwoOneProdEquiv p) (blockTwoOneProdEquiv p)) =
        ((0 - (reducedDiscreteLMI3 A_tilde B_tilde P_tilde ρ - X_tilde)) ⊗ₖ
          (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
          (blockTwoOneProdEquiv p) (blockTwoOneProdEquiv p) := by
      ext x y
      simp [sub_mul]
    rw [hsub]
    exact (hpsd.kronecker Matrix.PosSemidef.one).submatrix _
  · intro v₀ v₁ w₀
    rw [quadraticSupplyRate_def, dotProduct_submatrix_equiv_mulVec,
      sumElim_stackTwo_stackOne_comp_symm]

end ClassicalDissipativity

/-! ### Dissipativity for Gradient Descent and Polyak Linear Convergence -/

section GradientDescent

/-- Predicate asserting that `x : ℕ → EuclideanSpace ℝ (Fin p)` evolves according to the
constant-stepsize gradient recursion `x (k + 1) = x k - α • g (x k)`. -/
def IsGradientDescentTrajectory {p : ℕ} (α : ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x : ℕ → EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ k : ℕ, x (k + 1) = x k - α • g (x k)

theorem isGradientDescentTrajectory_def {p : ℕ} (α : ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x : ℕ → EuclideanSpace ℝ (Fin p)) :
    IsGradientDescentTrajectory α g x = (∀ k : ℕ, x (k + 1) = x k - α • g (x k)) := rfl

@[simp, grind =]
theorem isGradientDescentTrajectory_iff {p : ℕ} {α : ℝ}
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {x : ℕ → EuclideanSpace ℝ (Fin p)} :
    IsGradientDescentTrajectory α g x ↔ ∀ k : ℕ, x (k + 1) = x k - α • g (x k) := Iff.rfl

/-- Canonical gradient-descent iterate sequence generated from initial iterate `x₀`. -/
def gradientDescentTrajectory {p : ℕ} (α : ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x₀ : EuclideanSpace ℝ (Fin p)) : ℕ → EuclideanSpace ℝ (Fin p)
  | 0 => x₀
  | k + 1 => gradientDescentTrajectory α g x₀ k - α • g (gradientDescentTrajectory α g x₀ k)

@[simp, grind =]
theorem gradientDescentTrajectory_zero {p : ℕ} (α : ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (x₀ : EuclideanSpace ℝ (Fin p)) :
    gradientDescentTrajectory α g x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem gradientDescentTrajectory_succ {p : ℕ} (α : ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x₀ : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    gradientDescentTrajectory α g x₀ (k + 1) =
      gradientDescentTrajectory α g x₀ k - α • g (gradientDescentTrajectory α g x₀ k) := rfl

/-- `gradientDescentTrajectory α g x₀` satisfies `IsGradientDescentTrajectory α g`. -/
theorem isGradientDescentTrajectory_gradientDescentTrajectory {p : ℕ} (α : ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (x₀ : EuclideanSpace ℝ (Fin p)) :
    IsGradientDescentTrajectory α g (gradientDescentTrajectory α g x₀) := fun _ ↦ rfl

/-- LTI state-space error realization `ξ_k = x_k - xStar`, `w_k = g(x_k)` with `A = I_p` and
`B = -α I_p` for any gradient-descent trajectory. -/
theorem isLTITrajectory_gradientDescent {p : ℕ} {α : ℝ}
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {x : ℕ → EuclideanSpace ℝ (Fin p)}
    (hgd : IsGradientDescentTrajectory α g x) (xStar : EuclideanSpace ℝ (Fin p)) :
    IsLTITrajectory (1 : Matrix (Fin p) (Fin p) ℝ) ((-α) • (1 : Matrix (Fin p) (Fin p) ℝ))
      (fun k ↦ (x k - xStar).ofLp) (fun k ↦ (g (x k)).ofLp) := by
  intro k
  dsimp only
  rw [hgd k, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  ext r
  simp [smul_eq_mul]
  ring

/-- Reduced `2 × 2` co-coercivity supply matrix `[2 m L, -(m + L); -(m + L), 2]` for `m`-strongly
convex and `L`-smooth gradients. -/
def gdSupplyTilde (m L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2 * m * L, -(m + L)], ![-(m + L), 2]]

theorem gdSupplyTilde_def (m L : ℝ) :
    gdSupplyTilde m L = Matrix.of ![![2 * m * L, -(m + L)], ![-(m + L), 2]] := rfl

@[simp, grind =]
theorem gdSupplyTilde_zero_zero (m L : ℝ) : gdSupplyTilde m L 0 0 = 2 * m * L := rfl

@[simp, grind =]
theorem gdSupplyTilde_zero_one (m L : ℝ) : gdSupplyTilde m L 0 1 = -(m + L) := rfl

@[simp, grind =]
theorem gdSupplyTilde_one_zero (m L : ℝ) : gdSupplyTilde m L 1 0 = -(m + L) := rfl

@[simp, grind =]
theorem gdSupplyTilde_one_one (m L : ℝ) : gdSupplyTilde m L 1 1 = 2 := rfl

/-- Symmetry of `gdSupplyTilde m L`. -/
theorem isSymm_gdSupplyTilde (m L : ℝ) : (gdSupplyTilde m L).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Lifted `(Fin p ⊕ Fin p)` co-coercivity supply matrix obtained from `gdSupplyTilde m L ⊗ₖ 1`. -/
def gdSupplyMatrix (p : ℕ) (m L : ℝ) : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ :=
  (gdSupplyTilde m L ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
    (finSumSelfEquivTwoProd p) (finSumSelfEquivTwoProd p)

theorem gdSupplyMatrix_def (p : ℕ) (m L : ℝ) :
    gdSupplyMatrix p m L =
      (gdSupplyTilde m L ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
        (finSumSelfEquivTwoProd p) (finSumSelfEquivTwoProd p) := rfl

/-- Symmetry of `gdSupplyMatrix p m L`. -/
theorem isSymm_gdSupplyMatrix (p : ℕ) (m L : ℝ) : (gdSupplyMatrix p m L).IsSymm := by
  have hsym : (gdSupplyTilde m L ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).IsSymm := by
    rw [Matrix.IsSymm, transpose_kronecker_one, (isSymm_gdSupplyTilde m L).eq]
  exact hsym.submatrix _

/-- Explicit quadratic-form formula for `quadraticSupplyRate (gdSupplyMatrix p m L)`. -/
theorem quadraticSupplyRate_gdSupplyMatrix {p : ℕ} (m L : ℝ) (ξ w : EuclideanSpace ℝ (Fin p)) :
    quadraticSupplyRate (gdSupplyMatrix p m L) ξ.ofLp w.ofLp =
      2 * m * L * ‖ξ‖ ^ 2 - 2 * (m + L) * ⟪ξ, w⟫_ℝ + 2 * ‖w‖ ^ 2 := by
  rw [quadraticSupplyRate_def, gdSupplyMatrix_def, dotProduct_submatrix_equiv_mulVec,
    sumElim_ofLp_comp_finSumSelfEquivTwoProd_symm, dotProduct_stackTwo_kronecker_one]
  simp only [gdSupplyTilde_zero_zero, gdSupplyTilde_zero_one, gdSupplyTilde_one_zero,
    gdSupplyTilde_one_one]
  ring

/-- Co-coercivity nonpositivity `S(x - xStar, ∇f(x)) ≤ 0` of `gdSupplyMatrix p m L` for any
`m`-strongly convex (`0 ≤ m`) and `L`-smooth function `f` at a stationary point `xStar`. -/
theorem gdSupply_nonpos {p : ℕ} {m L : ℝ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin p)}
    (hm : 0 ≤ m) (hf_sc : StrongConvexOn Set.univ m f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f))
    (hxStar : gradient f xStar = 0) (x : EuclideanSpace ℝ (Fin p)) :
    quadraticSupplyRate (gdSupplyMatrix p m L) (x - xStar).ofLp (gradient f x).ofLp ≤ 0 := by
  rw [quadraticSupplyRate_gdSupplyMatrix]
  by_cases hsub : Subsingleton (EuclideanSpace ℝ (Fin p))
  · simp [Subsingleton.elim x xStar, hxStar]
  · have hnt : Nontrivial (EuclideanSpace ℝ (Fin p)) := not_subsingleton_iff_nontrivial.mp hsub
    have hmL : m ≤ L := hf_sc.le_of_hasLipschitzGrad hf_sm
    let φ : EuclideanSpace ℝ (Fin p) → ℝ := fun z ↦ f z - m / 2 * ‖z‖ ^ 2
    let g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun z ↦ gradient f z - m • z
    have hlow : ∀ u v, φ v + ⟪g v, u - v⟫_ℝ ≤ φ u := by
      intro u v
      have hsc := strong_convexity_lower_bound_of_hasLipschitzGrad hf_sc hf_sm u v
      have hnorm : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪v, u - v⟫_ℝ - ‖v‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm v u]
        ring
      rw [hnorm] at hsc
      simp only [φ, g, inner_sub_left, real_inner_smul_left]
      linarith
    have hupp : ∀ u v, φ v ≤ φ u + ⟪g u, v - u⟫_ℝ + (L - m) / 2 * ‖v - u‖ ^ 2 := by
      intro u v
      have hsm := hf_sm.apply_le_add_inner_add_div_norm_sq u v
      have hnorm : ‖v - u‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪u, v - u⟫_ℝ - ‖u‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm u v]
        ring
      have hsm' : f v ≤ f u + ⟪gradient f u, v - u⟫_ℝ +
          (L - m) / 2 * ‖v - u‖ ^ 2 + m / 2 * (‖v‖ ^ 2 - 2 * ⟪u, v - u⟫_ℝ - ‖u‖ ^ 2) := by
        rw [← hnorm]
        linarith
      simp only [φ, g, inner_sub_left, real_inner_smul_left]
      linarith
    rcases hmL.eq_or_lt with rfl | hmL_lt
    · have heq : ∀ u v, φ v = φ u + ⟪g u, v - u⟫_ℝ := fun u v ↦ by
        have h1 := hlow v u
        have h2 := hupp u v
        simp only [sub_self, zero_div, zero_mul, add_zero] at h2
        linarith
      have hgx : g x = g xStar := by
        set w := g x - g xStar
        have h1 := heq x (x + w)
        have h2 := heq xStar (x + w)
        have h3 := heq xStar x
        rw [add_sub_cancel_left] at h1
        rw [show x + w - xStar = (x - xStar) + w by abel, inner_add_right] at h2
        have hsubw : ⟪w, w⟫_ℝ = ⟪g x, w⟫_ℝ - ⟪g xStar, w⟫_ℝ := inner_sub_left ..
        have hinner : ⟪w, w⟫_ℝ = 0 := by linarith
        rw [real_inner_self_eq_norm_sq] at hinner
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hinner))
      have hgrad : gradient f x = m • (x - xStar) := by
        have h1 : gradient f x - m • x = -(m • xStar) := by
          simpa [g, hxStar, neg_smul] using hgx
        have h2 : gradient f x = m • x - m • xStar := by
          rw [sub_eq_iff_eq_add] at h1
          rw [h1]
          abel
        rwa [smul_sub]
      rw [hgrad, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hm, mul_pow]
      linarith
    · have hLm : 0 < L - m := sub_pos.mpr hmL_lt
      have hb1 := bregman_cocoercive_of_bounds hLm hlow hupp x xStar
      have hb2 := bregman_cocoercive_of_bounds hLm hlow hupp xStar x
      have hsum : 1 / (L - m) * ‖g x - g xStar‖ ^ 2 ≤ ⟪g x - g xStar, x - xStar⟫_ℝ := by
        rw [norm_sub_rev (g xStar) (g x), show xStar - x = -(x - xStar) by abel,
          inner_neg_right] at hb1
        have hhalf : 1 / (2 * (L - m)) * ‖g x - g xStar‖ ^ 2 +
            1 / (2 * (L - m)) * ‖g x - g xStar‖ ^ 2 = 1 / (L - m) * ‖g x - g xStar‖ ^ 2 := by
          have hne : L - m ≠ 0 := hLm.ne'
          field_simp
          ring
        rw [inner_sub_left]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum hLm.le
      have hcancel : (L - m) * (1 / (L - m) * ‖g x - g xStar‖ ^ 2) = ‖g x - g xStar‖ ^ 2 := by
        have hne : L - m ≠ 0 := hLm.ne'
        field_simp
      rw [hcancel] at hmul
      have hgdiff : g x - g xStar = gradient f x - m • (x - xStar) := by
        simp only [g, hxStar, zero_sub, smul_sub]
        abel
      rw [hgdiff, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hm, mul_pow,
        inner_sub_left, real_inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
        real_inner_comm (x - xStar) (gradient f x)] at hmul
      linarith

/-- Reduced `2 × 2` LMI matrix for constant-stepsize gradient descent with step size `α`, rate
factor `ρ`, scalar storage multiplier `pScal`, strong convexity `m`, and smoothness `L`. -/
def gdLMIMatrix (α ρ pScal m L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 - ρ ^ 2) * pScal - 2 * m * L, -α * pScal + (m + L)],
              ![-α * pScal + (m + L), α ^ 2 * pScal - 2]]

theorem gdLMIMatrix_def (α ρ pScal m L : ℝ) :
    gdLMIMatrix α ρ pScal m L =
      Matrix.of ![![(1 - ρ ^ 2) * pScal - 2 * m * L, -α * pScal + (m + L)],
                  ![-α * pScal + (m + L), α ^ 2 * pScal - 2]] := rfl

/-- Decomposition of `gdLMIMatrix` into the state-transition block minus `gdSupplyTilde m L`. -/
theorem gdLMIMatrix_eq_sub_gdSupplyTilde (α ρ pScal m L : ℝ) :
    gdLMIMatrix α ρ pScal m L =
      Matrix.of ![![(1 - ρ ^ 2) * pScal, -α * pScal], ![-α * pScal, α ^ 2 * pScal]] -
        gdSupplyTilde m L := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gdLMIMatrix, gdSupplyTilde] <;> ring

/-- Exact Kronecker block-reindexing identity between the `(Fin p ⊕ Fin p)` gradient-descent LMI
and `gdLMIMatrix α ρ pScal m L ⊗ₖ 1`. -/
theorem discreteLMIBlock_gd_eq_submatrix (p : ℕ) (α ρ pScal m L : ℝ) :
    discreteLMIBlock (1 : Matrix (Fin p) (Fin p) ℝ) ((-α) • (1 : Matrix (Fin p) (Fin p) ℝ))
        (pScal • (1 : Matrix (Fin p) (Fin p) ℝ)) ρ - gdSupplyMatrix p m L =
      (gdLMIMatrix α ρ pScal m L ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
        (finSumSelfEquivTwoProd p) (finSumSelfEquivTwoProd p) := by
  ext x y
  rcases x with r | r <;> rcases y with s | s <;>
    simp [discreteLMIBlock, gdSupplyMatrix, gdLMIMatrix, Matrix.one_apply, smul_eq_mul]
  all_goals split_ifs <;> ring

/-- Feasibility of the `2 × 2` reduced gradient-descent LMI implies feasibility of the lifted
`(Fin p ⊕ Fin p)` LMI. -/
theorem discreteLMIBlock_gd_le_zero (p : ℕ) {α ρ pScal m L : ℝ}
    (hlmi : gdLMIMatrix α ρ pScal m L ≤ 0) :
    discreteLMIBlock (1 : Matrix (Fin p) (Fin p) ℝ) ((-α) • (1 : Matrix (Fin p) (Fin p) ℝ))
        (pScal • (1 : Matrix (Fin p) (Fin p) ℝ)) ρ - gdSupplyMatrix p m L ≤ 0 := by
  rw [Matrix.le_iff, discreteLMIBlock_gd_eq_submatrix]
  have hpsd : (0 - gdLMIMatrix α ρ pScal m L).PosSemidef := Matrix.le_iff.mp hlmi
  have hneg : 0 -
      (gdLMIMatrix α ρ pScal m L ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
        (finSumSelfEquivTwoProd p) (finSumSelfEquivTwoProd p) =
      ((0 - gdLMIMatrix α ρ pScal m L) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
        (finSumSelfEquivTwoProd p) (finSumSelfEquivTwoProd p) := by
    ext x y; simp
  rw [hneg]
  exact (hpsd.kronecker Matrix.PosSemidef.one).submatrix _

/-- Evaluation of `quadraticStorage (pScal • 1)` on `v.ofLp` equals `pScal * ‖v‖ ^ 2`. -/
theorem quadraticStorage_smul_one {p : ℕ} (pScal : ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    quadraticStorage (pScal • (1 : Matrix (Fin p) (Fin p) ℝ)) v.ofLp = pScal * ‖v‖ ^ 2 := by
  rw [quadraticStorage_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_ofLp_eq_inner, real_inner_self_eq_norm_sq]

/-- Exponential dissipativity of the gradient-descent error dynamics certified by `0 ≤ pScal` and
`gdLMIMatrix α ρ pScal m L ≤ 0`. -/
theorem isExpDissipative_gradientDescent (p : ℕ) {α ρ pScal m L : ℝ}
    (hpScal : 0 ≤ pScal) (hlmi : gdLMIMatrix α ρ pScal m L ≤ 0) :
    IsExpDissipative (1 : Matrix (Fin p) (Fin p) ℝ) ((-α) • (1 : Matrix (Fin p) (Fin p) ℝ)) ρ
      (quadraticSupplyRate (gdSupplyMatrix p m L)) :=
  isExpDissipative_of_discrete_lmi (Matrix.PosSemidef.one.smul hpScal).nonneg
    (discreteLMIBlock_gd_le_zero p hlmi)

/-- One-step quadratic storage contraction
`pScal * ‖x (k + 1) - xStar‖ ^ 2 ≤ ρ ^ 2 * (pScal * ‖x k - xStar‖ ^ 2)` for gradient descent
under `gdLMIMatrix α ρ pScal m L ≤ 0`. -/
theorem gradientDescent_storage_step_le {p : ℕ} {α ρ pScal m L : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {x : ℕ → EuclideanSpace ℝ (Fin p)}
    (hm : 0 ≤ m) (hf_sc : StrongConvexOn Set.univ m f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f)) (hxStar : gradient f xStar = 0)
    (hlmi : gdLMIMatrix α ρ pScal m L ≤ 0)
    (hgd : IsGradientDescentTrajectory α (gradient f) x) (k : ℕ) :
    pScal * ‖x (k + 1) - xStar‖ ^ 2 ≤ ρ ^ 2 * (pScal * ‖x k - xStar‖ ^ 2) := by
  have htraj := isLTITrajectory_gradientDescent hgd xStar
  have hdiss := fun j ↦
    dissipation_ineq_of_lmi_nonpos (discreteLMIBlock_gd_le_zero p hlmi) htraj j
  have hS := fun j ↦ gdSupply_nonpos hm hf_sc hf_sm hxStar (x j)
  simpa only [quadraticStorage_smul_one] using lyapunov_step_of_supply_nonpos hdiss hS k

/-- Multi-step geometric distance decay `‖x k - xStar‖ ^ 2 ≤ (ρ ^ 2) ^ k * ‖x 0 - xStar‖ ^ 2` for
gradient descent whenever `0 < pScal` and `gdLMIMatrix α ρ pScal m L ≤ 0`. -/
theorem gradientDescent_norm_sq_pow_le {p : ℕ} {α ρ pScal m L : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {x : ℕ → EuclideanSpace ℝ (Fin p)}
    (hm : 0 ≤ m) (hf_sc : StrongConvexOn Set.univ m f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f)) (hxStar : gradient f xStar = 0)
    (hpScal : 0 < pScal) (hlmi : gdLMIMatrix α ρ pScal m L ≤ 0)
    (hgd : IsGradientDescentTrajectory α (gradient f) x) (k : ℕ) :
    ‖x k - xStar‖ ^ 2 ≤ (ρ ^ 2) ^ k * ‖x 0 - xStar‖ ^ 2 := by
  have htraj := isLTITrajectory_gradientDescent hgd xStar
  have hdiss := fun j ↦
    dissipation_ineq_of_lmi_nonpos (discreteLMIBlock_gd_le_zero p hlmi) htraj j
  have hS := fun j ↦ gdSupply_nonpos hm hf_sc hf_sm hxStar (x j)
  have hpow := lyapunov_pow_le_of_supply_nonpos hdiss hS k
  simp only [quadraticStorage_smul_one] at hpow
  exact le_of_mul_le_mul_left (by linarith : pScal * ‖x k - xStar‖ ^ 2 ≤
    pScal * ((ρ ^ 2) ^ k * ‖x 0 - xStar‖ ^ 2)) hpScal

/-- Analytic feasibility `gdLMIMatrix (1 / L) (1 - m / L) (L ^ 2) m L ≤ 0` for the classical
stepsize `α = 1 / L` whenever `L ≠ 0`. -/
theorem gdLMIMatrix_polyak_inv_L_le_zero (m : ℝ) {L : ℝ} (hL : L ≠ 0) :
    gdLMIMatrix (1 / L) (1 - m / L) (L ^ 2) m L ≤ 0 := by
  rw [Matrix.le_iff]
  have hneg : 0 - gdLMIMatrix (1 / L) (1 - m / L) (L ^ 2) m L =
      Matrix.of ![![m ^ 2, -m], ![-m, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gdLMIMatrix] <;> field_simp <;> ring
  rw [hneg]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show z 0 * (m ^ 2 * z 0 + -m * z 1) + z 1 * (-m * z 0 + 1 * z 1) =
      (m * z 0 - z 1) ^ 2 by ring]
    exact sq_nonneg _

/-- Linear convergence rate `ρ = 1 - m / L` (`0 ≤ ρ < 1`) for gradient descent with stepsize
`α = 1 / L` on an `m`-strongly convex and `L`-smooth function (`0 < m ≤ L`). -/
theorem gradientDescent_rate_inv_L {p : ℕ} {m L : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {x : ℕ → EuclideanSpace ℝ (Fin p)}
    (hm : 0 < m) (hmL : m ≤ L) (hf_sc : StrongConvexOn Set.univ m f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f)) (hxStar : gradient f xStar = 0)
    (hgd : IsGradientDescentTrajectory (1 / L) (gradient f) x) :
    0 ≤ 1 - m / L ∧ 1 - m / L < 1 ∧
      ∀ k : ℕ, ‖x k - xStar‖ ^ 2 ≤ ((1 - m / L) ^ 2) ^ k * ‖x 0 - xStar‖ ^ 2 ∧
        ‖x k - xStar‖ ≤ (1 - m / L) ^ k * ‖x 0 - xStar‖ := by
  have hL : 0 < L := hm.trans_le hmL
  have hρ0 : 0 ≤ 1 - m / L := sub_nonneg.mpr ((div_le_one hL).mpr hmL)
  refine ⟨hρ0, sub_lt_self 1 (div_pos hm hL), fun k ↦ ?_⟩
  have hsq := gradientDescent_norm_sq_pow_le hm.le hf_sc hf_sm hxStar (sq_pos_of_pos hL)
    (gdLMIMatrix_polyak_inv_L_le_zero m hL.ne') hgd k
  refine ⟨hsq, (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (pow_nonneg hρ0 k) (norm_nonneg _))).mp ?_⟩
  rwa [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]

/-- Variant of `gradientDescent_rate_inv_L` on a nontrivial Euclidean space (`0 < p`), deducing
`m ≤ L` automatically from `StrongConvexOn` and `HasLipschitzGrad`. -/
theorem gradientDescent_rate_inv_L_of_nontrivial {p : ℕ}
    [Nontrivial (EuclideanSpace ℝ (Fin p))] {m L : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {x : ℕ → EuclideanSpace ℝ (Fin p)}
    (hm : 0 < m) (hf_sc : StrongConvexOn Set.univ m f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f)) (hxStar : gradient f xStar = 0)
    (hgd : IsGradientDescentTrajectory (1 / L) (gradient f) x) :
    0 ≤ 1 - m / L ∧ 1 - m / L < 1 ∧
      ∀ k : ℕ, ‖x k - xStar‖ ^ 2 ≤ ((1 - m / L) ^ 2) ^ k * ‖x 0 - xStar‖ ^ 2 ∧
        ‖x k - xStar‖ ≤ (1 - m / L) ^ k * ‖x 0 - xStar‖ :=
  gradientDescent_rate_inv_L hm (hf_sc.le_of_hasLipschitzGrad hf_sm) hf_sc hf_sm hxStar hgd

/-- Exact vanishing `gdLMIMatrix (2 / (L + m)) ((L - m) / (L + m)) ((L + m) ^ 2 / 2) m L = 0` for
Polyak's optimal stepsize `α = 2 / (L + m)` whenever `L + m ≠ 0`. -/
theorem gdLMIMatrix_polyak_optimal_eq_zero {m L : ℝ} (hLm : L + m ≠ 0) :
    gdLMIMatrix (2 / (L + m)) ((L - m) / (L + m)) ((L + m) ^ 2 / 2) m L = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gdLMIMatrix] <;> field_simp <;> ring

/-- Optimal Polyak linear convergence rate `ρ = (L - m) / (L + m)` (`0 ≤ ρ < 1`) for gradient
descent with stepsize `α = 2 / (L + m)` on an `m`-strongly convex and `L`-smooth function
(`0 < m ≤ L`). -/
theorem gradientDescent_rate_optimal {p : ℕ} {m L : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {x : ℕ → EuclideanSpace ℝ (Fin p)}
    (hm : 0 < m) (hmL : m ≤ L) (hf_sc : StrongConvexOn Set.univ m f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f)) (hxStar : gradient f xStar = 0)
    (hgd : IsGradientDescentTrajectory (2 / (L + m)) (gradient f) x) :
    0 ≤ (L - m) / (L + m) ∧ (L - m) / (L + m) < 1 ∧
      ∀ k : ℕ, ‖x k - xStar‖ ^ 2 ≤ (((L - m) / (L + m)) ^ 2) ^ k * ‖x 0 - xStar‖ ^ 2 ∧
        ‖x k - xStar‖ ≤ ((L - m) / (L + m)) ^ k * ‖x 0 - xStar‖ := by
  have hL : 0 < L := hm.trans_le hmL
  have hsum : 0 < L + m := add_pos hL hm
  have hρ0 : 0 ≤ (L - m) / (L + m) := div_nonneg (sub_nonneg.mpr hmL) hsum.le
  have hlmi : gdLMIMatrix (2 / (L + m)) ((L - m) / (L + m)) ((L + m) ^ 2 / 2) m L ≤ 0 := by
    rw [gdLMIMatrix_polyak_optimal_eq_zero hsum.ne']
  refine ⟨hρ0, (div_lt_one hsum).mpr (by linarith), fun k ↦ ?_⟩
  have hsq := gradientDescent_norm_sq_pow_le hm.le hf_sc hf_sm hxStar (by positivity) hlmi hgd k
  refine ⟨hsq, (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (pow_nonneg hρ0 k) (norm_nonneg _))).mp ?_⟩
  rwa [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]

/-- Variant of `gradientDescent_rate_optimal` on a nontrivial Euclidean space (`0 < p`), deducing
`m ≤ L` automatically from `StrongConvexOn` and `HasLipschitzGrad`. -/
theorem gradientDescent_rate_optimal_of_nontrivial {p : ℕ}
    [Nontrivial (EuclideanSpace ℝ (Fin p))] {m L : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {x : ℕ → EuclideanSpace ℝ (Fin p)}
    (hm : 0 < m) (hf_sc : StrongConvexOn Set.univ m f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f)) (hxStar : gradient f xStar = 0)
    (hgd : IsGradientDescentTrajectory (2 / (L + m)) (gradient f) x) :
    0 ≤ (L - m) / (L + m) ∧ (L - m) / (L + m) < 1 ∧
      ∀ k : ℕ, ‖x k - xStar‖ ^ 2 ≤ (((L - m) / (L + m)) ^ 2) ^ k * ‖x 0 - xStar‖ ^ 2 ∧
        ‖x k - xStar‖ ≤ ((L - m) / (L + m)) ^ k * ‖x 0 - xStar‖ :=
  gradientDescent_rate_optimal hm (hf_sc.le_of_hasLipschitzGrad hf_sm) hf_sc hf_sm hxStar hgd

/-! ### Multidimensional Anisotropic Quadratic Benchmark (`p = 2`, `m = 1`, `L = 4`) -/

/-- Two-dimensional anisotropic quadratic objective `f(x₀, x₁) = (1 / 2) x₀² + 2 x₁²` with
distinct curvature eigenvalues `m = 1` and `L = 4`. -/
noncomputable def anisotropicQuad (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (x 0) ^ 2 + 2 * (x 1) ^ 2

/-- Analytic gradient vector `[x₀, 4 x₁]` of `anisotropicQuad` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def anisotropicQuadGrad (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, 4 * x 1]

private lemma hasFDerivAt_anisotropicQuad (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt anisotropicQuad (innerSL ℝ (anisotropicQuadGrad x)) x := by
  let π₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj 0
  let π₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj 1
  have h₀ := ((π₀.hasFDerivAt (x := x)).pow 2).const_mul (1 / 2 : ℝ)
  have h₁ := ((π₁.hasFDerivAt (x := x)).pow 2).const_mul (2 : ℝ)
  refine (h₀.add h₁).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, nsmul_eq_mul,
    smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
    Real.inner_apply, anisotropicQuadGrad, π₀, π₁, EuclideanSpace.coe_proj,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `anisotropicQuad` has `4`-Lipschitz gradient `anisotropicQuadGrad` on `ℝ²`. -/
theorem hasLipschitzGrad_anisotropicQuad :
    TauCeti.HasLipschitzGrad 4 anisotropicQuad anisotropicQuadGrad := by
  refine ⟨by norm_num, hasFDerivAt_anisotropicQuad, fun x y ↦ ?_⟩
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [anisotropicQuadGrad, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]

/-- Identification `gradient anisotropicQuad = anisotropicQuadGrad`. -/
theorem gradient_anisotropicQuad_eq : gradient anisotropicQuad = anisotropicQuadGrad :=
  gradient_eq_of_hasLipschitzGrad hasLipschitzGrad_anisotropicQuad

/-- `1`-strong convexity of `anisotropicQuad` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem strongConvexOn_anisotropicQuad : StrongConvexOn Set.univ 1 anisotropicQuad := by
  have hdiff := differentiable_of_hasLipschitzGrad hasLipschitzGrad_anisotropicQuad
  rw [strongConvexOn_univ_iff_gradient_lower_bound hdiff, gradient_anisotropicQuad_eq]
  intro x y
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [anisotropicQuad, anisotropicQuadGrad, Real.inner_apply, PiLp.sub_apply,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (x 1 - y 1)]

/-- The origin `0 : EuclideanSpace ℝ (Fin 2)` is the unique critical point of `anisotropicQuad`. -/
@[simp]
theorem gradient_anisotropicQuad_zero : gradient anisotropicQuad 0 = 0 := by
  rw [gradient_anisotropicQuad_eq]
  apply WithLp.ofLp_injective 2
  ext i; fin_cases i <;> simp [anisotropicQuadGrad]

/-- Non-vacuous `ℝ²` instantiation of strong convexity (`m = 1`), smoothness (`L = 4`), and both
Polyak gradient-descent linear convergence rates (`3 / 4` at `α = 1 / 4` and `3 / 5` at
`α = 2 / 5`) from a nonzero initial condition `x₀ = (2, 1)`. -/
theorem anisotropicQuad_polyak_rates_witness :
    StrongConvexOn Set.univ 1 anisotropicQuad ∧
      TauCeti.HasLipschitzGrad 4 anisotropicQuad (gradient anisotropicQuad) ∧
      ∃ x₀ : EuclideanSpace ℝ (Fin 2), x₀ ≠ 0 ∧
        (∀ k : ℕ,
          ‖gradientDescentTrajectory (1 / 4) (gradient anisotropicQuad) x₀ k‖ ≤
            (3 / 4 : ℝ) ^ k * ‖x₀‖) ∧
        (∀ k : ℕ,
          ‖gradientDescentTrajectory (2 / 5) (gradient anisotropicQuad) x₀ k‖ ≤
            (3 / 5 : ℝ) ^ k * ‖x₀‖) := by
  have hsm : TauCeti.HasLipschitzGrad 4 anisotropicQuad (gradient anisotropicQuad) := by
    rw [gradient_anisotropicQuad_eq]; exact hasLipschitzGrad_anisotropicQuad
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  have hx₀ : x₀ ≠ 0 := by
    intro h
    have h0 : x₀ 0 = 0 := by rw [h]; rfl
    change (2 : ℝ) = 0 at h0
    norm_num at h0
  refine ⟨strongConvexOn_anisotropicQuad, hsm, x₀, hx₀, fun k ↦ ?_, fun k ↦ ?_⟩
  · have h1 := ((gradientDescent_rate_inv_L (m := 1) (L := 4) (xStar := 0)
      (by norm_num) (by norm_num) strongConvexOn_anisotropicQuad hsm gradient_anisotropicQuad_zero
      (isGradientDescentTrajectory_gradientDescentTrajectory (1 / 4) _ x₀)).2.2 k).2
    rw [sub_zero, sub_zero, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at h1
    exact h1
  · have hgd2 : IsGradientDescentTrajectory (2 / (4 + 1)) (gradient anisotropicQuad)
        (gradientDescentTrajectory (2 / 5) (gradient anisotropicQuad) x₀) := by
      simpa only [show (2 : ℝ) / (4 + 1) = 2 / 5 by norm_num] using
        isGradientDescentTrajectory_gradientDescentTrajectory (2 / 5) (gradient anisotropicQuad) x₀
    have h2 := ((gradientDescent_rate_optimal (m := 1) (L := 4) (xStar := 0)
      (by norm_num) (by norm_num) strongConvexOn_anisotropicQuad hsm gradient_anisotropicQuad_zero
      hgd2).2.2 k).2
    rw [sub_zero, sub_zero, show ((4 : ℝ) - 1) / (4 + 1) = 3 / 5 by norm_num] at h2
    exact h2

end GradientDescent

end Papers.arxiv_1706_04381
