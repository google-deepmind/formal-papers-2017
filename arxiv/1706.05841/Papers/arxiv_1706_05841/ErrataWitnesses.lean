module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Absos
Ali Shaikh, Akhlad Iqbal, and Chandan Kumar Mondal, "Some results on \varphi-convex functions and
geodesic \varphi-convex functions", arXiv:1706.05841 (v1), https://arxiv.org/abs/1706.05841.
Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1706_05841.GeodesicPhiConvexAnalysis
public import Papers.arxiv_1706_05841.PhiEpigraphs
public import TauCeti.Geometry.Manifold.Riemannian.Circle
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Cylinder Example 2.1, Intended-Domain Witnesses, and Source Discrepancy Counterexamples

This module constructs the paper's concrete Riemannian cylinder $M = \mathbb{R} \times \mathbb{S}^1$
from Example 2.1 (equipped with the canonical product Riemannian metric of the Euclidean line and
the round unit circle), proves both the valid and repaired statements of Example 2.1 alongside the
counterexample to the printed cubic formula on all of $\mathbb{R} \times \mathbb{S}^1$, provides
compiling counterexamples on genuine carriers for every mathematical discrepancy recorded in
`README.md` (`## Formalization Notes`, `arXiv:1706.05841v1`), and verifies joint hypothesis
inhabitation on genuine complete Riemannian manifolds.

## Main declarations

* `Papers.arxiv_1706_05841.circleContMDiffMetric`, `Papers.arxiv_1706_05841.RoundCircle`,
  `Papers.arxiv_1706_05841.cylinderContMDiffMetric`,
  `Papers.arxiv_1706_05841.CylinderManifold`, `Papers.arxiv_1706_05841.cylinderCube`: the
  Riemannian cylinder $\mathbb{R} \times \mathbb{S}^1$ and $f(x, s) = x^3$ (Example 2.1).
* `Papers.arxiv_1706_05841.isGeodesicCurveOn_cylinder_axial`,
  `Papers.arxiv_1706_05841.cylinder_fst_along_geodesic`: axial geodesics and projection of every
  cylinder geodesic segment onto an affine segment in $\mathbb{R}$.
* `Papers.arxiv_1706_05841.cylinderCube_not_geodesicConvexOn`: $f(x, s) = x^3$ on $\mathbb{R}
  \times \mathbb{S}^1$ is *not* geodesically convex (Example 2.1, first claim).
* `Papers.arxiv_1706_05841.cylinderCube_not_geodesicPhiConvexOn_cube_sub`: $f(x, s) = x^3$ on
  $\mathbb{R} \times \mathbb{S}^1$ is *not* geodesic $\varphi$-convex for
  $\varphi(u, v) = u^3 - v^3$ (discrepancy in Example 2.1, failing e.g. at $x_0 = 0, x_1 = 1/2,
  t = 1/2$).
* `Papers.arxiv_1706_05841.cylinderCube_geodesicPhiConvexOn_all`: on all of $\mathbb{R} \times
  \mathbb{S}^1$, $f(x, s) = x^3$ is geodesic $\varphi$-convex for
  $\varphi(u, v) = 6(|u| + |v|)$ while remaining non-geodesically-convex.
* `Papers.arxiv_1706_05841.not_remark_mvfderiv_imp_phiConvexOn`,
  `Papers.arxiv_1706_05841.not_remark_mvfderiv_imp_geodesicPhiConvexOn`,
  `Papers.arxiv_1706_05841.not_div_le_slope_imp_phiConvexOn`,
  `Papers.arxiv_1706_05841.not_thm31_second_ineq`,
  `Papers.arxiv_1706_05841.not_thm32_printed_ineq`,
  `Papers.arxiv_1706_05841.not_isSequentiallyUpperBounded_mul`,
  `Papers.arxiv_1706_05841.not_thm42_remark_const`: compiling counterexamples for the formalization
  notes in `README.md`.
* `Papers.arxiv_1706_05841.intended_domain_joint_witness`,
  `Papers.arxiv_1706_05841.intended_domain_preinvex_witness`: joint non-vacuity witnesses on a
  complete 2-dimensional Riemannian manifold (`EuclideanSpace ℝ (Fin 2)`) simultaneously inhabiting
  the hypotheses of Theorems 4.2, 4.5, 4.7, 4.8, 4.11, 4.12, 5.1, and the Section 5 Corollary.

## Source correspondence

* Section 2, Remark (after Definition 2.8):
  `Papers.arxiv_1706_05841.not_remark_mvfderiv_imp_phiConvexOn`,
  `Papers.arxiv_1706_05841.not_remark_mvfderiv_imp_geodesicPhiConvexOn`.
* Section 2, Example 2.1: `Papers.arxiv_1706_05841.CylinderManifold`,
  `Papers.arxiv_1706_05841.cylinderCube_not_geodesicConvexOn`,
  `Papers.arxiv_1706_05841.cylinderCube_not_geodesicPhiConvexOn_cube_sub`,
  `Papers.arxiv_1706_05841.cylinderCube_geodesicPhiConvexOn_all`.
* Section 3, inequality `(3.1)` converse:
  `Papers.arxiv_1706_05841.not_div_le_slope_imp_phiConvexOn`.
* Section 3, Theorem 3.1: `Papers.arxiv_1706_05841.not_thm31_second_ineq`.
* Section 3, Theorem 3.2: `Papers.arxiv_1706_05841.not_thm32_printed_ineq`.
* Section 4, Theorem 4.2 Remark: `Papers.arxiv_1706_05841.not_thm42_remark_const`.
* Section 4, Example 4.1: `Papers.arxiv_1706_05841.not_isSequentiallyUpperBounded_mul`.

## Formalization notes

All source discrepancies documented in `README.md` (`## Formalization Notes`) are verified by
compiling counterexamples and paired with sharp repaired theorems here and in the main modules.
-/

@[expose] public section

namespace Papers.arxiv_1706_05841

open Bundle Convex Filter Manifold Metric Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### 1. Counterexample to the converse of the differential characterization -/

/-- Counterexample showing that a first-order directional derivative bound does not imply
`φ`-convexity: let `I = [0, 1]`, `f(x) = x^2`, and `φ(u, v) = 2 * √v * (√u - √v)`. Then `f` is
differentiable everywhere on `ℝ` and satisfies `f'(x) * (y - x) = 2 x (y - x) ≤ φ(f(y), f(x))` for
every `x, y ∈ I`, yet `f` is *not* `φ`-convex on `I` (at `x = 1, y = 0, t = 1/2`,
`f(1/2) = 1/4 > 0 = f(0) + (1/2) * φ(f(1), f(0))`). -/
theorem not_remark_mvfderiv_imp_phiConvexOn :
    let I : Set ℝ := Icc 0 1
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    let φ : ℝ → ℝ → ℝ := fun u v ↦ 2 * Real.sqrt v * (Real.sqrt u - Real.sqrt v)
    Differentiable ℝ f ∧
    (∀ x ∈ I, ∀ y ∈ I, deriv f x * (y - x) ≤ φ (f y) (f x)) ∧
    ¬ PhiConvexOn φ I f := by
  dsimp only
  refine ⟨by fun_prop, ?_, ?_⟩
  · intro x hx y hy
    have hd : deriv (fun z : ℝ ↦ z ^ 2) x = 2 * x := by
      simp
    rw [hd, Real.sqrt_sq hx.1, Real.sqrt_sq hy.1]
  · intro hphi
    have h := hphi (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
      (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
    simp only [one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.sqrt_zero,
      mul_zero, zero_mul, add_zero] at h
    norm_num at h

/-! ### 1b. Counterexample to the one-sided secant converse -/

/-- Counterexample showing that the one-sided secant inequality for `x₁ < x < x₂` does not imply
`φ`-convexity: for `I = [0, 1]`, `f(x) = -x^2`, and `φ(u, v) = max (2 + 3 * (u - v)) (u - v)`, `f`
satisfies both the endpoint inequality `f x ≤ f y + φ (f x) (f y)` for all `x, y ∈ I` and
`φ (f x₁) (f x₂) / (x₁ - x₂) ≤ (f x₂ - f x) / (x₂ - x)` for every `x₁ < x < x₂` in `I`, yet `f` is
*not* `φ`-convex on `I` (at `x = 1, y = 0, t = 1/2`, `f(1/2) = -1/4 > -1/2 = f(0) +
(1/2) * φ(f(1), f(0))`). -/
theorem not_div_le_slope_imp_phiConvexOn :
    let I : Set ℝ := Icc 0 1
    let f : ℝ → ℝ := fun x ↦ -(x ^ 2)
    let φ : ℝ → ℝ → ℝ := fun u v ↦ max (2 + 3 * (u - v)) (u - v)
    (∀ ⦃x y : ℝ⦄, x ∈ I → y ∈ I → f x ≤ f y + φ (f x) (f y)) ∧
    (∀ ⦃x₁ x x₂ : ℝ⦄, x₁ ∈ I → x₂ ∈ I → x₁ < x → x < x₂ →
      φ (f x₁) (f x₂) / (x₁ - x₂) ≤ (f x₂ - f x) / (x₂ - x)) ∧
    ¬ PhiConvexOn φ I f := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro x y _ _
    have hle : -(x ^ 2) - -(y ^ 2) ≤ max (2 + 3 * (-(x ^ 2) - -(y ^ 2))) (-(x ^ 2) - -(y ^ 2)) :=
      le_max_right _ _
    linarith
  · intro x₁ x x₂ hx₁ hx₂ h1 h2
    have hsq : x₁ ^ 2 < x₂ ^ 2 := by nlinarith [hx₁.1, hx₂.2]
    have hφ_ge : (2 : ℝ) ≤ max (2 + 3 * (-(x₁ ^ 2) - -(x₂ ^ 2))) (-(x₁ ^ 2) - -(x₂ ^ 2)) :=
      le_trans (by linarith) (le_max_left _ _)
    have h12_neg : x₁ - x₂ < 0 := by linarith
    have h12_ge : (-1 : ℝ) ≤ x₁ - x₂ := by linarith [hx₁.1, hx₂.2]
    have hleft : max (2 + 3 * (-(x₁ ^ 2) - -(x₂ ^ 2))) (-(x₁ ^ 2) - -(x₂ ^ 2)) / (x₁ - x₂) ≤
        -2 := by
      rw [div_le_iff_of_neg h12_neg]
      nlinarith
    have hx2_pos : 0 < x₂ - x := by linarith
    have hright : (-2 : ℝ) ≤ (-(x₂ ^ 2) - -(x ^ 2)) / (x₂ - x) := by
      rw [le_div_iff₀ hx2_pos]
      have hid : -(x₂ ^ 2) - -(x ^ 2) = -(x₂ + x) * (x₂ - x) := by ring
      rw [hid]
      have hx_le : x ≤ 1 := by linarith [hx₂.2]
      nlinarith [hx₂.2]
    exact hleft.trans hright
  · intro hphi
    have h := hphi (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
      (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
    norm_num at h

/-! ### 2. Counterexample to the reversed second mean-value inequality -/

/-- Counterexample showing that `(φ(f x₁, f x₂) / (f x₁ - f x₂)) * f' η ≥ f' η` need not hold for
differentiable `φ`-convex functions: let `I = [0, 1]`, `f(x) = x`, and `φ(u, v) = (u - v) + 1`.
Then `f` is differentiable and `φ`-convex on `I`, and for `x₁ = 0 < x₂ = 1` we have
`f(x₁) = 0 ≠ 1 = f(x₂)`. However, `f'(η) = 1` for all `η`, whereas
`(φ(f(0), f(1)) / (f(0) - f(1))) * f'(η) = 0 < 1 = f'(η)` for every choice of `ξ, η ∈ (0, 1)`. -/
theorem not_thm31_second_ineq :
    let I : Set ℝ := Icc 0 1
    let f : ℝ → ℝ := fun x ↦ x
    let φ : ℝ → ℝ → ℝ := fun u v ↦ (u - v) + 1
    Differentiable ℝ f ∧
    PhiConvexOn φ I f ∧
    f 0 ≠ f 1 ∧
    ¬ (∃ ξ ∈ Ioo (0 : ℝ) 1, ∃ η ∈ Ioo (0 : ℝ) 1,
        deriv f ξ ≥ (φ (f 0) (f 1) / (f 0 - f 1)) * deriv f η ∧
        (φ (f 0) (f 1) / (f 0 - f 1)) * deriv f η ≥ deriv f η) := by
  dsimp only
  refine ⟨differentiable_id, ?_, by norm_num, ?_⟩
  · intro x y _ _ t ht
    linarith [ht.1]
  · rintro ⟨ξ, _, η, _, _, h2⟩
    rw [deriv_id''] at h2
    norm_num at h2

/-! ### 3. Counterexample to the unflipped three-point derivative quotient inequality -/

/-- Counterexample showing that `f'(y) + f'(z) ≤ (φ(f x, f y) + φ(f y, f z)) / (x - z)` fails for
`x < y < z`: let `I = [0, 2]`, `f(x) = x`, and `φ(u, v) = u - v` (so `f` is classically convex,
`φ`-convex, and smooth). For `x = 0 < y = 1 < z = 2`, `f'(y) + f'(z) = 2`, whereas
`(φ(f(x), f(y)) + φ(f(y), f(z))) / (x - z) = (-2) / (-2) = 1`. -/
theorem not_thm32_printed_ineq :
    let I : Set ℝ := Icc 0 2
    let f : ℝ → ℝ := fun x ↦ x
    let φ : ℝ → ℝ → ℝ := fun u v ↦ u - v
    Differentiable ℝ f ∧
    PhiConvexOn φ I f ∧
    (0 : ℝ) ∈ I ∧ (1 : ℝ) ∈ I ∧ (2 : ℝ) ∈ I ∧
    (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧
    ¬ (deriv f 1 + deriv f 2 ≤ (φ (f 0) (f 1) + φ (f 1) (f 2)) / (0 - 2)) := by
  dsimp only
  refine ⟨differentiable_id, ?_, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, ?_⟩
  · intro a b _ _ t _
    linarith
  · rw [deriv_id'']
    norm_num

/-! ### 4. Counterexample to sequential upper boundedness of multiplication -/

/-- Multiplication `ψ(x, y) = x * y` is *not* sequentially upper bounded on `ℝ²` (taking
`x = y = (-2, -1, -1, ...)` gives `⨆ n, ψ(x_n, y_n) = 4 > 1 = ψ(⨆ n, x_n, ⨆ n, y_n)`). -/
theorem not_isSequentiallyUpperBounded_mul :
    ¬ IsSequentiallyUpperBounded (fun x y : ℝ ↦ x * y) := by
  intro hmul
  let x : ℕ → ℝ := fun n ↦ if n = 0 then -2 else -1
  have hxA : BddAbove (range x) := ⟨-1, by rintro _ ⟨n, rfl⟩; simp only [x]; split_ifs <;> norm_num⟩
  have hxB : BddBelow (range x) := ⟨-2, by rintro _ ⟨n, rfl⟩; simp only [x]; split_ifs <;> norm_num⟩
  have hsup_x : (⨆ n, x n) = -1 := by
    apply le_antisymm
    · refine ciSup_le fun n ↦ ?_
      simp only [x]; split_ifs <;> norm_num
    · have h1 : x 1 = -1 := by simp [x]
      rw [← h1]
      exact le_ciSup hxA 1
  obtain ⟨hbdd, hle⟩ := hmul x x hxA hxB hxA hxB
  rw [hsup_x] at hle
  have h0 : (4 : ℝ) ≤ ⨆ n, x n * x n := by
    have hval : x 0 * x 0 = 4 := by simp [x]; norm_num
    rw [← hval]
    exact le_ciSup hbdd 0
  linarith

/-! ### 5. Counterexample to strict composition with a constant geodesically convex function -/

/-- Counterexample showing that composing a non-injective geodesically convex function with a
non-decreasing strictly `φ`-convex function need not be strictly geodesic `φ`-convex: on `M = ℝ`,
`A = univ`, `f(x) = 0` is geodesically convex and `g(u) = u^2` on `J = [0, ∞)` is non-decreasing
and strictly `φ`-convex for `φ(u, v) = u - v`, yet `(g ∘ f)(x) = 0` is constant and hence *not*
strictly geodesic `φ`-convex on `A`. -/
theorem not_thm42_remark_const :
    let A : Set ℝ := univ
    let J : Set ℝ := Ici 0
    let φ : ℝ → ℝ → ℝ := fun u v ↦ u - v
    let f : ℝ → ℝ := fun _ ↦ 0
    let g : ℝ → ℝ := fun u ↦ u ^ 2
    GeodesicConvexOn 𝓘(ℝ, ℝ) A f ∧
    f '' A ⊆ J ∧
    MonotoneOn g J ∧
    StrictPhiConvexOn φ J g ∧
    ¬ StrictGeodesicPhiConvexOn 𝓘(ℝ, ℝ) φ A (g ∘ f) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨isTotallyConvex_univ (I := 𝓘(ℝ, ℝ)), fun γ _ _ _ t ht ↦ ?_⟩
    linarith
  · rintro _ ⟨_, _, rfl⟩
    exact le_rfl
  · intro a ha b _ hab
    nlinarith [mem_Ici.mp ha]
  · intro x y _ _ hne t ht
    have hpos : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have ht_prod : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
    have hident : y ^ 2 + t * (x ^ 2 - y ^ 2) - (t * x + (1 - t) * y) ^ 2 =
        t * (1 - t) * (x - y) ^ 2 := by ring
    nlinarith
  · intro hstrict
    set γ : ℝ → ℝ := fun t ↦ t
    have hγ : IsGeodesicCurveOn 𝓘(ℝ, ℝ) γ (Icc (0 : ℝ) 1) := by
      have h := (isGeodesicCurveOnFrom_add_smul (0 : ℝ) (1 : ℝ)).isGeodesicCurveOn.mono
        (uniqueDiffOn_Icc zero_lt_one) (subset_univ _)
      exact h.congr fun t _ ↦ by simp [γ]
    have hlt := hstrict.2 hγ (mem_univ _) (mem_univ _) (by simp [γ])
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1)
    simp [Function.comp_apply] at hlt

/-! ### 5b. Manifold counterexample to the converse of the differential characterization -/

/-- Manifold counterexample showing that a directional derivative bound along geodesics does not
imply geodesic `φ`-convexity: on the complete Riemannian manifold `M = ℝ` (`𝓘(ℝ, ℝ)`), let
`A = [0, 1]`, `f(x) = x^2`, and `φ(u, v) = 2 * √v * (√u - √v)`. Then `A` is totally convex, `f` is
smooth everywhere, and `df_{γ 0}(γ'(0)) ≤ φ(f(γ 1), f(γ 0))` holds along every Levi-Civita geodesic
segment `γ : [0, 1] → ℝ` with endpoints in `A`, yet `f` is *not* geodesic `φ`-convex on `A`. -/
theorem not_remark_mvfderiv_imp_geodesicPhiConvexOn :
    let A : Set ℝ := Icc 0 1
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    let φ : ℝ → ℝ → ℝ := fun u v ↦ 2 * Real.sqrt v * (Real.sqrt u - Real.sqrt v)
    IsTotallyConvex 𝓘(ℝ, ℝ) A ∧
    (∀ x : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x) ∧
    (∀ ⦃γ : ℝ → ℝ⦄, IsGeodesicCurveOn 𝓘(ℝ, ℝ) γ (Icc (0 : ℝ) 1) →
      γ 0 ∈ A → γ 1 ∈ A →
      mvfderiv 𝓘(ℝ, ℝ) f (γ 0) (curveVelocityWithin 𝓘(ℝ, ℝ) γ (Icc (0 : ℝ) 1) 0) ≤
        φ (f (γ 1)) (f (γ 0))) ∧
    ¬ GeodesicPhiConvexOn 𝓘(ℝ, ℝ) φ A f := by
  dsimp only
  refine ⟨isTotallyConvex_of_convex ⟨0, ⟨le_rfl, zero_le_one⟩⟩ (convex_Icc 0 1), ?_, ?_, ?_⟩
  · intro x
    exact ((hasDerivAt_pow 2 x).differentiableAt).mdifferentiableAt
  · intro γ hγ h0 h1
    obtain ⟨p, v, hpv⟩ :=
      (isGeodesicCurveOn_iff_exists_eqOn_add_smul (uniqueDiffOn_Icc zero_lt_one)
        isPreconnected_Icc).mp hγ
    have hp : γ 0 = p := by simpa using hpv ⟨le_rfl, zero_le_one⟩
    have hp1 : γ 1 = p + v := by simpa using hpv ⟨zero_le_one, le_rfl⟩
    have hv : v = γ 1 - γ 0 := by linarith
    have hline : HasDerivWithinAt γ v (Icc (0 : ℝ) 1) 0 := by
      refine HasDerivWithinAt.congr_of_mem ?_ hpv ⟨le_rfl, zero_le_one⟩
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p).hasDerivWithinAt
    have hvel : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ (Icc (0 : ℝ) 1) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocityWithin 𝓘(ℝ, ℝ) γ (Icc (0 : ℝ) 1) 0)) :=
      hasMFDerivWithinAt_curveVelocityWithin (hγ.mdifferentiableOn 0 ⟨le_rfl, zero_le_one⟩)
    have hdiff0 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ ↦ x ^ 2) (γ 0) :=
      ((hasDerivAt_pow 2 (γ 0)).differentiableAt).mdifferentiableAt
    have hcomp1 : HasDerivWithinAt ((fun x : ℝ ↦ x ^ 2) ∘ γ)
        (mvfderiv 𝓘(ℝ, ℝ) (fun x : ℝ ↦ x ^ 2) (γ 0)
          (curveVelocityWithin 𝓘(ℝ, ℝ) γ (Icc (0 : ℝ) 1) 0))
        (Icc (0 : ℝ) 1) 0 :=
      hasDerivWithinAt_comp_curve hdiff0 hvel
    have hcomp2 : HasDerivWithinAt ((fun x : ℝ ↦ x ^ 2) ∘ γ)
        (2 * γ 0 * v) (Icc (0 : ℝ) 1) 0 := by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * γ 0) (γ 0) := by
        simpa using hasDerivAt_pow 2 (γ 0)
      simpa [mul_assoc] using hsq.comp_hasDerivWithinAt 0 hline
    have hderiv_eq : mvfderiv 𝓘(ℝ, ℝ) (fun x : ℝ ↦ x ^ 2) (γ 0)
        (curveVelocityWithin 𝓘(ℝ, ℝ) γ (Icc (0 : ℝ) 1) 0) = 2 * γ 0 * v := by
      have hud : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 :=
        uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩
      exact (hcomp1.derivWithin hud).symm.trans (hcomp2.derivWithin hud)
    rw [hderiv_eq, hv, Real.sqrt_sq h0.1, Real.sqrt_sq h1.1]
  · intro hphi
    set γ : ℝ → ℝ := fun t ↦ 1 - t
    have hγ : IsGeodesicCurveOn 𝓘(ℝ, ℝ) γ (Icc (0 : ℝ) 1) := by
      have h := (isGeodesicCurveOnFrom_add_smul (1 : ℝ) (-1 : ℝ)).isGeodesicCurveOn.mono
        (uniqueDiffOn_Icc zero_lt_one) (subset_univ _)
      exact h.congr fun t _ ↦ by simp [γ, smul_eq_mul]; ring
    have h := hphi.2 hγ (by simp [γ]) (by simp [γ])
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
    simp only [γ, sub_zero, one_pow, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Real.sqrt_zero] at h
    norm_num at h

/-! ### 6. Cubic function on the Riemannian cylinder `ℝ × 𝕊¹` -/

/-- The smooth round Riemannian metric on `Circle` (`𝕊¹`), packaged as a `C^∞`
`ContMDiffRiemannianMetric`. -/
def circleContMDiffMetric :
    ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun s : Circle ↦ TangentSpace (𝓡 1) s) := by
  let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
  let g := TauCeti.sphereRoundMetric (E := ℂ) (n := 1)
  exact
    { g.toRiemannianMetric with
      contMDiff := g.contMDiff.of_le (by simp) }

/-- `Circle` equipped with its canonical round `ContMDiffRiemannianMetric`. -/
abbrev RoundCircle : Type :=
  TauCeti.WithMetric circleContMDiffMetric

/-- The smooth product Riemannian metric on the cylinder `ℝ × RoundCircle` (`ℝ × 𝕊¹`). -/
def cylinderContMDiffMetric :
    ContMDiffRiemannianMetric (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ (ℝ × EuclideanSpace ℝ (Fin 1))
      (fun p : ℝ × RoundCircle ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 1)) p) :=
  (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := 𝓘(ℝ, ℝ)) (n := ∞) (F := ℝ) (V := fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x)).prodTangentSpace
    (TauCeti.WithMetric.metric circleContMDiffMetric)

/-- Definitional unfolding of `cylinderContMDiffMetric`. -/
theorem cylinderContMDiffMetric_def :
    cylinderContMDiffMetric =
      (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := 𝓘(ℝ, ℝ)) (n := ∞) (F := ℝ)
        (V := fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x)).prodTangentSpace
        (TauCeti.WithMetric.metric circleContMDiffMetric) := rfl

/-- The Riemannian cylinder `M = ℝ × 𝕊¹`, equipped with its canonical product Riemannian metric via
`TauCeti.WithMetric`. -/
abbrev CylinderManifold : Type :=
  TauCeti.WithMetric cylinderContMDiffMetric

/-- `CylinderManifold` is inhabited by `(0, 1) ∈ ℝ × 𝕊¹`. -/
instance instNonemptyCylinderManifold : Nonempty CylinderManifold :=
  ⟨TauCeti.WithMetric.toWithMetric cylinderContMDiffMetric
    (0, TauCeti.WithMetric.toWithMetric circleContMDiffMetric 1)⟩

/-- The cubic function `f(x, s) = x^3` on the Riemannian cylinder `CylinderManifold` (`ℝ × 𝕊¹`). -/
def cylinderCube (p : CylinderManifold) : ℝ :=
  p.ofWithMetric.1 ^ 3

@[simp, grind =]
theorem cylinderCube_apply (p : CylinderManifold) :
    cylinderCube p = p.ofWithMetric.1 ^ 3 := rfl

/-- Canonical Riemannian isometry between `CylinderManifold` and `ℝ × RoundCircle` (with the
scoped product Riemannian bundle). -/
private def cylinderEquivProd :
    open scoped _root_.TauCeti in
    TauCeti.RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1))
      CylinderManifold (ℝ × RoundCircle) := by
  open scoped _root_.TauCeti in
  refine
    { toDiffeomorph := TauCeti.WithMetric.diffeomorph cylinderContMDiffMetric ∞
      inner_mfderiv' := fun p v w ↦ ?_ }
  have hfn : ⇑(TauCeti.WithMetric.diffeomorph cylinderContMDiffMetric ∞) =
      TauCeti.WithMetric.ofWithMetric :=
    TauCeti.WithMetric.coe_diffeomorph ∞
  rw [TauCeti.WithMetric.inner_def, hfn]
  set q := p.ofWithMetric
  set u₁ := mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) TauCeti.WithMetric.ofWithMetric p v
  set u₂ := mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) TauCeti.WithMetric.ofWithMetric p w
  rw [inner_tangentSpace_prod (I := 𝓘(ℝ, ℝ)) (J := 𝓡 1) q u₁ u₂,
    show cylinderContMDiffMetric.inner q u₁ u₂ =
      ((ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := 𝓘(ℝ, ℝ)) (n := ∞) (F := ℝ)
        (V := fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x)).prodTangentSpace
        (TauCeti.WithMetric.metric circleContMDiffMetric)).inner q u₁ u₂ from rfl,
    ContMDiffRiemannianMetric.prodTangentSpace_inner,
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  rfl

private theorem cylinderEquivProd_apply (p : CylinderManifold) :
    cylinderEquivProd p = p.ofWithMetric := by
  change (TauCeti.WithMetric.diffeomorph cylinderContMDiffMetric ∞) p = p.ofWithMetric
  rw [TauCeti.WithMetric.coe_diffeomorph]

private def constRealField (b : ℝ) (r : ℝ) : TangentSpace 𝓘(ℝ, ℝ) r :=
  (tangentSpaceCastModel 𝓘(ℝ, ℝ) r).symm b

private theorem leviCivitaConnection_prod_constRealField_zero (b : ℝ) (q : ℝ × RoundCircle)
    (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 1)) q) :
    open scoped _root_.TauCeti in
    CovariantDerivative.leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 1)) (ℝ × RoundCircle)
      (prodVectorField (constRealField b)
        (0 : (y : RoundCircle) → TangentSpace (𝓡 1) y)) q v = 0 := by
  open scoped _root_.TauCeti in
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent
      (fun r ↦ TotalSpace.mk' ℝ r (constRealField b r)) q.1 :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const b)
  have h2 : MDifferentiableAt (𝓡 1) (𝓡 1).tangent
      (fun y : RoundCircle ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) y
        ((0 : (z : RoundCircle) → TangentSpace (𝓡 1) z) y)) q.2 :=
    (contMDiff_zeroSection ℝ (TangentSpace (𝓡 1)) (n := 1)).mdifferentiable one_ne_zero q.2
  apply (tangentSpaceProdEquiv q).injective
  rw [tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField h1 h2 v, map_zero]
  have hc1 : CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ) ℝ (constRealField b) q.1
      (tangentSpaceProdEquiv q v).1 = 0 := by
    apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) q.1).injective
    set w := (tangentSpaceProdEquiv q v).1
    have hw : w = (tangentSpaceCastModel 𝓘(ℝ, ℝ) q.1).symm
        (tangentSpaceCastModel 𝓘(ℝ, ℝ) q.1 w) :=
      ((tangentSpaceCastModel 𝓘(ℝ, ℝ) q.1).symm_apply_apply w).symm
    have hV : (constRealField b : ∀ t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t) = fun _ ↦ b := rfl
    rw [hw, hV, leviCivitaConnection_eq_fderiv_model_space (V := fun _ : ℝ ↦ b)
      (differentiableAt_const b), fderiv_const_apply, zero_apply, map_zero]
  have hc2 :=
    ((CovariantDerivative.leviCivitaConnection (𝓡 1) RoundCircle).isCovariantDerivativeOnUniv).zero
      (x := q.2)
  change (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ) ℝ (constRealField b) q.1
      (tangentSpaceProdEquiv q v).1,
    CovariantDerivative.leviCivitaConnection (𝓡 1) RoundCircle 0 q.2
      (tangentSpaceProdEquiv q v).2) = (0, 0)
  rw [hc1, hc2, zero_apply]

/-- Axial curves `t ↦ (a + t * b, s₀)` on the Riemannian cylinder `CylinderManifold` (`ℝ × 𝕊¹`)
are Levi-Civita geodesics on `[0, 1]`. -/
theorem isGeodesicCurveOn_cylinder_axial (a b : ℝ) (s₀ : RoundCircle) :
    IsGeodesicCurveOn (𝓘(ℝ, ℝ).prod (𝓡 1))
      (fun t : ℝ ↦ TauCeti.WithMetric.toWithMetric cylinderContMDiffMetric (a + t * b, s₀))
      (Icc (0 : ℝ) 1) := by
  open scoped _root_.TauCeti in
  let Φ := cylinderEquivProd
  set c : ℝ → ℝ × RoundCircle := fun t ↦ (a + t * b, s₀)
  set s := Icc (0 : ℝ) 1
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 1)) 2 c :=
    (contMDiff_iff_contDiff.mpr (by fun_prop)).prodMk contMDiff_const
  let X : (q : ℝ × RoundCircle) → TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 1)) q :=
    prodVectorField (constRealField b) (0 : (y : RoundCircle) → TangentSpace (𝓡 1) y)
  have hvel_eq : ∀ r ∈ s, curveVelocityWithin (𝓘(ℝ, ℝ).prod (𝓡 1)) c s r = X (c r) := by
    intro r hr
    have hd : HasDerivAt (fun u : ℝ ↦ a + u * b) b r := by
      simpa only [one_mul] using ((hasDerivAt_id' r).mul_const b).const_add a
    have hprod := hd.hasFDerivAt.hasMFDerivAt.prodMk
      (hasMFDerivAt_const (I' := 𝓡 1) s₀ r)
    have hvel : curveVelocityWithin (𝓘(ℝ, ℝ).prod (𝓡 1)) c s r =
        mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 1)) c r (1 : ℝ) := by
      rw [curveVelocityWithin_apply,
        hprod.hasMFDerivWithinAt.mfderivWithin (hs r hr).uniqueMDiffWithinAt, hprod.mfderiv]
    apply (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 1) (c r)).injective
    rw [hvel, tangentSpaceProdEquiv_apply, hprod.mfderiv, tangentSpaceProdEquiv_prodVectorField]
    refine Prod.ext ?_ rfl
    change (1 : ℝ) • b = constRealField b (c r).1
    rw [one_smul]
    rfl
  have hc_seg : IsGeodesicCurveOn (𝓘(ℝ, ℝ).prod (𝓡 1)) c s := by
    refine ⟨hs, hc.contMDiffOn, fun t ht ↦ ?_⟩
    rw [CovariantDerivative.accelerationWithin_def]
    have hcongr : CovariantDerivative.alongCurveWithin
        (CovariantDerivative.leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 1)) (ℝ × RoundCircle))
        c (curveVelocityWithin (𝓘(ℝ, ℝ).prod (𝓡 1)) c s) s t =
      CovariantDerivative.alongCurveWithin
        (CovariantDerivative.leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 1)) (ℝ × RoundCircle))
        c (fun r ↦ X (c r)) s t :=
      CovariantDerivative.alongCurveWithin_congr
        (CovariantDerivative.leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 1)) (ℝ × RoundCircle))
        c (curveVelocityWithin (𝓘(ℝ, ℝ).prod (𝓡 1)) c s)
        (eventually_nhdsWithin_of_forall hvel_eq) (hvel_eq t ht)
    have hX : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)).tangent
        (fun q ↦ TotalSpace.mk' (ℝ × EuclideanSpace ℝ (Fin 1)) q (X q)) (c t) :=
      mdifferentiableAt_prodVectorField
        (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const b))
        ((contMDiff_zeroSection ℝ (TangentSpace (𝓡 1)) (n := 1)).mdifferentiable
          one_ne_zero (c t).2)
    rw [hcongr, CovariantDerivative.alongCurveWithin_pullback_curveVelocityWithin
        (CovariantDerivative.leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 1)) (ℝ × RoundCircle))
        c X (hs t ht) (hc.mdifferentiable (by simp) t).mdifferentiableWithinAt hX,
      leviCivitaConnection_prod_constRealField_zero]
  have hsymm := Φ.symm.isLocalRiemannianIsometry.isGeodesicCurveOn_comp hc_seg
  refine hsymm.congr fun t _ ↦ ?_
  have h1 : Φ (TauCeti.WithMetric.toWithMetric cylinderContMDiffMetric (c t)) = c t := by
    rw [show Φ = cylinderEquivProd from rfl, cylinderEquivProd_apply,
      TauCeti.WithMetric.ofWithMetric_toWithMetric]
  have h2 : Φ ((Φ.symm ∘ c) t) = c t := Φ.apply_symm_apply (c t)
  exact Φ.injective (h1.trans h2.symm)

private theorem mgradient_prod_fst_cylinder (q : ℝ × RoundCircle) :
    open scoped _root_.TauCeti in
    mgradient (𝓘(ℝ, ℝ).prod (𝓡 1)) (@Prod.fst ℝ RoundCircle) q =
      prodVectorField (constRealField 1)
        (0 : (y : RoundCircle) → TangentSpace (𝓡 1) y) q := by
  open scoped _root_.TauCeti in
  apply ext_inner_right ℝ
  intro v
  rw [inner_mgradient, inner_tangentSpace_prod, tangentSpaceProdEquiv_prodVectorField,
    Pi.zero_apply, inner_zero_left, add_zero]
  have hfst : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) (@Prod.fst ℝ RoundCircle) q v =
      (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 1) q v).1 := by
    rw [mfderiv_fst, tangentSpaceProdEquiv_apply]
    rfl
  change mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) (@Prod.fst ℝ RoundCircle) q v = _
  rw [hfst]
  simp only [constRealField, inner_tangentSpace_vectorSpace, RCLike.inner_apply, conj_trivial]
  change tangentSpaceCastModel 𝓘(ℝ, ℝ) q.1 (tangentSpaceProdEquiv q v).1 =
    tangentSpaceCastModel 𝓘(ℝ, ℝ) q.1 (tangentSpaceProdEquiv q v).1 *
      tangentSpaceCastModel 𝓘(ℝ, ℝ) q.1 ((tangentSpaceCastModel 𝓘(ℝ, ℝ) q.1).symm (1 : ℝ))
  rw [ContinuousLinearEquiv.apply_symm_apply, mul_one]

private theorem hessian_cylinder_fst_eq_zero (p : CylinderManifold)
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 1)) p) :
    hessian (𝓘(ℝ, ℝ).prod (𝓡 1)) (fun q : CylinderManifold ↦ q.ofWithMetric.1) p u v = 0 := by
  open scoped _root_.TauCeti in
  let Φ := cylinderEquivProd
  let π₁ : CylinderManifold → ℝ := fun q ↦ q.ofWithMetric.1
  have hπ₁_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) 2 π₁ :=
    contMDiff_fst.comp (TauCeti.WithMetric.contMDiff_ofWithMetric (g := cylinderContMDiffMetric))
  have hcomp : π₁ ∘ Φ.symm = (@Prod.fst ℝ RoundCircle) := by
    ext ⟨t, y⟩
    have hsymm : (Φ.symm (t, y)).ofWithMetric = (t, y) := by
      rw [← cylinderEquivProd_apply]
      exact Φ.apply_symm_apply (t, y)
    simp [π₁, hsymm]
  suffices h : ∀ (q : ℝ × RoundCircle)
      (u' v' : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 1)) (Φ.symm q)),
      hessian (𝓘(ℝ, ℝ).prod (𝓡 1)) π₁ (Φ.symm q) u' v' = 0 by
    have hp := Φ.symm_apply_apply p
    generalize Φ p = q at hp
    subst hp
    exact h q u v
  intro q u' v'
  obtain ⟨u₀, rfl⟩ := Φ.symm.isLocalRiemannianIsometry.mfderiv_surjective q u'
  obtain ⟨v₀, rfl⟩ := Φ.symm.isLocalRiemannianIsometry.mfderiv_surjective q v'
  rw [← Φ.symm.isLocalRiemannianIsometry.hessian_comp (hπ₁_sm (Φ.symm q)) u₀ v₀,
    hessian_def, hcomp, show mgradient (𝓘(ℝ, ℝ).prod (𝓡 1)) (@Prod.fst ℝ RoundCircle) =
      prodVectorField (constRealField 1)
        (0 : (y : RoundCircle) → TangentSpace (𝓡 1) y)
      from funext mgradient_prod_fst_cylinder,
    leviCivitaConnection_prod_constRealField_zero, inner_zero_left]

private theorem derivWithin_derivWithin_comp_geodesic_cylinder
    {γ : ℝ → CylinderManifold} {s : Set ℝ} {ψ : CylinderManifold → ℝ} {t : ℝ}
    (hγ : IsGeodesicCurveOn (𝓘(ℝ, ℝ).prod (𝓡 1)) γ s)
    (hψ : ∀ r ∈ s, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) 2 ψ (γ r)) (ht : t ∈ s) :
    derivWithin (derivWithin (ψ ∘ γ) s) s t =
      hessian (𝓘(ℝ, ℝ).prod (𝓡 1)) ψ (γ t)
        (curveVelocityWithin (𝓘(ℝ, ℝ).prod (𝓡 1)) γ s t)
        (curveVelocityWithin (𝓘(ℝ, ℝ).prod (𝓡 1)) γ s t) := by
  let I := 𝓘(ℝ, ℝ).prod (𝓡 1)
  have hfirst : ∀ r ∈ s, derivWithin (ψ ∘ γ) s r =
      inner ℝ (mgradient I ψ (γ r)) (curveVelocityWithin I γ s r) := fun r hr ↦ by
    rw [inner_mgradient]
    exact (hasDerivWithinAt_comp_curve ((hψ r hr).mdifferentiableAt (by simp))
      (hasMFDerivWithinAt_curveVelocityWithin (hγ.mdifferentiableOn r hr))).derivWithin
      (hγ.uniqueDiffOn r hr)
  let _ : IsManifold I (1 + 1) CylinderManifold := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 CylinderManifold)
  have hG : ContMDiffAt I I.tangent 1
      (fun y : CylinderManifold ↦ (⟨y, mgradient I ψ y⟩ : TangentBundle I CylinderManifold))
      (γ t) := by
    simpa only [one_add_one_eq_two] using
      contMDiffAt_mgradient (I := I) (f := ψ) (x := γ t) (n := 1)
        (by simpa only [one_add_one_eq_two] using hψ t ht)
  have hG' : MDifferentiableAt I I.tangent
      (fun y : CylinderManifold ↦ (⟨y, mgradient I ψ y⟩ : TangentBundle I CylinderManifold))
      (γ t) := hG.mdifferentiableAt (by simp)
  have hbase := FiberBundle.mem_baseSet_trivializationAt (ℝ × EuclideanSpace ℝ (Fin 1))
    (TangentSpace I) (γ t)
  have hV := differentiableWithinAt_sectionCoord γ (fun r ↦ mgradient I ψ (γ r))
    (hG'.comp_mdifferentiableWithinAt t (hγ.mdifferentiableOn t ht)) hbase
  have hW := differentiableWithinAt_sectionCoord_curveVelocityWithin γ
    hγ.uniqueDiffOn hγ.contMDiffOn ht hbase
  have hprod := (CovariantDerivative.isMetricCompatible_leviCivitaConnection
    (I := I) (M := CylinderManifold)).hasDerivWithinAt_inner_alongCurveWithin
    (hγ.mdifferentiableOn t ht) hV hW
  have hderiv : HasDerivWithinAt (derivWithin (ψ ∘ γ) s)
      (hessian I ψ (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t)) s t := by
    refine (hprod.congr hfirst (hfirst t ht)).congr_deriv ?_
    rw [CovariantDerivative.alongCurveWithin_pullback_curveVelocityWithin
        (CovariantDerivative.leviCivitaConnection I CylinderManifold) γ (mgradient I ψ)
        (hγ.uniqueDiffOn t ht) (hγ.mdifferentiableOn t ht) hG',
      ← CovariantDerivative.accelerationWithin_def, hγ.accelerationWithin_eq_zero t ht,
      inner_zero_right, add_zero, hessian_def]
  exact hderiv.derivWithin (hγ.uniqueDiffOn t ht)

/-- Every Levi-Civita geodesic segment `γ : [0, 1] → CylinderManifold` on `ℝ × 𝕊¹` has an affine
first coordinate `t ↦ (1 - t) * x₀ + t * x₁` (matching the axial projection of cylindrical
helices). -/
theorem cylinder_fst_along_geodesic {γ : ℝ → CylinderManifold}
    (hγ : IsGeodesicCurveOn (𝓘(ℝ, ℝ).prod (𝓡 1)) γ (Icc (0 : ℝ) 1)) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      (γ t).ofWithMetric.1 = (1 - t) * (γ 0).ofWithMetric.1 + t * (γ 1).ofWithMetric.1 := by
  let π₁ : CylinderManifold → ℝ := fun p ↦ p.ofWithMetric.1
  have hπ₁_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) 2 π₁ :=
    contMDiff_fst.comp (TauCeti.WithMetric.contMDiff_ofWithMetric (g := cylinderContMDiffMetric))
  set s := Icc (0 : ℝ) 1
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
  have hg_c2 : ContDiffOn ℝ 2 (π₁ ∘ γ) s :=
    contMDiffOn_iff_contDiffOn.mp (hπ₁_sm.comp_contMDiffOn hγ.contMDiffOn)
  have hd2 : ∀ r ∈ s, derivWithin (derivWithin (π₁ ∘ γ) s) s r = 0 := fun r hr ↦ by
    rw [derivWithin_derivWithin_comp_geodesic_cylinder hγ (fun q _ ↦ hπ₁_sm.contMDiffAt) hr,
      hessian_cylinder_fst_eq_zero]
  have hgeo_real : IsGeodesicCurveOn 𝓘(ℝ, ℝ) (π₁ ∘ γ) s :=
    (isGeodesicCurveOn_iff_model_space hs).mpr ⟨hg_c2, hd2⟩
  obtain ⟨p₀, v₀, hpv⟩ :=
    (isGeodesicCurveOn_iff_exists_eqOn_add_smul hs isPreconnected_Icc).mp hgeo_real
  have hp0 : (π₁ ∘ γ) 0 = p₀ := by simpa [s] using hpv ⟨le_rfl, zero_le_one⟩
  have hp1 : (π₁ ∘ γ) 1 = p₀ + v₀ := by simpa [s] using hpv ⟨zero_le_one, le_rfl⟩
  intro t ht
  have hpt : π₁ (γ t) = p₀ + t * v₀ := by simpa [Function.comp_apply, smul_eq_mul] using hpv ht
  have hp0' : π₁ (γ 0) = p₀ := hp0
  have hp1' : π₁ (γ 1) = p₀ + v₀ := hp1
  change π₁ (γ t) = (1 - t) * π₁ (γ 0) + t * π₁ (γ 1)
  rw [hpt, hp0', hp1']
  ring

/-- The cubic function `f(x, s) = x^3` on the Riemannian cylinder `ℝ × 𝕊¹` is *not* geodesically
convex on `CylinderManifold`. -/
theorem cylinderCube_not_geodesicConvexOn :
    ¬ GeodesicConvexOn (𝓘(ℝ, ℝ).prod (𝓡 1)) univ cylinderCube := by
  intro hconv
  let s₀ : RoundCircle := TauCeti.WithMetric.toWithMetric circleContMDiffMetric 1
  have hγ := isGeodesicCurveOn_cylinder_axial (-2) 2 s₀
  have hle := hconv.2 hγ (mem_univ _) (mem_univ _)
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
  simp only [cylinderCube_apply] at hle
  norm_num at hle

/-- The cubic function `f(x, s) = x^3` on the full Riemannian cylinder `ℝ × 𝕊¹` is *not* geodesic
`φ`-convex for `φ(u, v) = u^3 - v^3` (at `x₀ = 0, x₁ = 1/2, t = 1/2`, `f(γ(1/2)) = 1/64 > 1/1024 =
f(γ(0)) + (1/2) * ((1/8)^3 - 0^3)`). -/
theorem cylinderCube_not_geodesicPhiConvexOn_cube_sub :
    ¬ GeodesicPhiConvexOn (𝓘(ℝ, ℝ).prod (𝓡 1)) (fun u v : ℝ ↦ u ^ 3 - v ^ 3)
        univ cylinderCube := by
  intro hphi
  let s₀ : RoundCircle := TauCeti.WithMetric.toWithMetric circleContMDiffMetric 1
  have hγ := isGeodesicCurveOn_cylinder_axial 0 (1 / 2) s₀
  have hle := hphi.2 hγ (mem_univ _) (mem_univ _)
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
  simp only [cylinderCube_apply] at hle
  norm_num at hle

/-- Separation of geodesic `φ`-convexity from geodesic convexity on `ℝ × 𝕊¹`: the function
`f(x, s) = x^3` on `CylinderManifold` (`ℝ × 𝕊¹`) is *not* geodesically convex on `ℝ × 𝕊¹`, whereas
for `φ(u, v) = 6 * (|u| + |v|)` it *is* geodesic `φ`-convex on all of `ℝ × 𝕊¹`. -/
theorem cylinderCube_geodesicPhiConvexOn_all :
    let φ : ℝ → ℝ → ℝ := fun u v ↦ 6 * (|u| + |v|)
    GeodesicPhiConvexOn (𝓘(ℝ, ℝ).prod (𝓡 1)) φ univ cylinderCube ∧
      ¬ GeodesicConvexOn (𝓘(ℝ, ℝ).prod (𝓡 1)) univ cylinderCube := by
  refine ⟨⟨isTotallyConvex_univ (I := (𝓘(ℝ, ℝ).prod (𝓡 1))), fun γ hγ _ _ t ht ↦ ?_⟩,
    cylinderCube_not_geodesicConvexOn⟩
  simp only [cylinderCube_apply]
  rw [cylinder_fst_along_geodesic hγ t ht]
  set y := (γ 0).ofWithMetric.1
  set x := (γ 1).ofWithMetric.1
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  set a := |x|
  set b := |y|
  have ha : 0 ≤ a := abs_nonneg x
  have hb : 0 ≤ b := abs_nonneg y
  have hyoung1 : 3 * b ^ 2 * a ≤ a ^ 3 + 2 * b ^ 3 := by
    have hfac : a ^ 3 + 2 * b ^ 3 - 3 * b ^ 2 * a = (a - b) ^ 2 * (a + 2 * b) := by ring
    nlinarith [sq_nonneg (a - b), mul_nonneg (sq_nonneg (a - b)) (by linarith : 0 ≤ a + 2 * b)]
  have hyoung2 : 3 * b * a ^ 2 ≤ 2 * a ^ 3 + b ^ 3 := by
    have hfac : 2 * a ^ 3 + b ^ 3 - 3 * b * a ^ 2 = (b - a) ^ 2 * (2 * a + b) := by ring
    nlinarith [sq_nonneg (b - a), mul_nonneg (sq_nonneg (b - a)) (by linarith : 0 ≤ 2 * a + b)]
  set d := x - y
  have hexpand : ((1 - t) * y + t * x) ^ 3 - y ^ 3 =
      t * (t ^ 2 * x ^ 3 + 3 * t * (1 - t) * x ^ 2 * y +
        3 * (1 - t) ^ 2 * x * y ^ 2 - (t ^ 2 - 3 * t + 3) * y ^ 3) := by
    ring
  have ht_quad_pos : 0 ≤ t ^ 2 - 3 * t + 3 := by
    have hsq : t ^ 2 - 3 * t + 3 = (t - 3 / 2) ^ 2 + 3 / 4 := by ring
    nlinarith [sq_nonneg (t - 3 / 2)]
  have ht_quad_le : t ^ 2 - 3 * t + 3 ≤ 3 := by nlinarith
  have hterm1 : t ^ 2 * x ^ 3 ≤ a ^ 3 := by
    have hx3 : x ^ 3 ≤ a ^ 3 := by
      have h := le_abs_self (x ^ 3)
      rwa [abs_pow] at h
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    calc
      t ^ 2 * x ^ 3 ≤ t ^ 2 * a ^ 3 := mul_le_mul_of_nonneg_left hx3 (sq_nonneg t)
      _ ≤ 1 * a ^ 3 := mul_le_mul_of_nonneg_right ht2 (pow_nonneg ha 3)
      _ = a ^ 3 := one_mul _
  have hterm2 : 3 * t * (1 - t) * x ^ 2 * y ≤ 2 * a ^ 3 + b ^ 3 := by
    have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have ht1mt : t * (1 - t) ≤ 1 := by nlinarith
    have hxy : x ^ 2 * y ≤ a ^ 2 * b := by
      have hx2 : x ^ 2 = a ^ 2 := by simp [a]
      rw [hx2]
      exact mul_le_mul_of_nonneg_left (le_abs_self y) (sq_nonneg a)
    calc
      3 * t * (1 - t) * x ^ 2 * y
          = (t * (1 - t)) * (3 * (x ^ 2 * y)) := by ring
      _ ≤ (t * (1 - t)) * (3 * (a * a * b)) := by
            have : x ^ 2 * y ≤ a * a * b := by simpa [sq] using hxy
            exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg ht0 h1mt)
      _ ≤ 1 * (3 * (a * a * b)) :=
            mul_le_mul_of_nonneg_right ht1mt (by positivity)
      _ = 3 * b * a ^ 2 := by ring
      _ ≤ 2 * a ^ 3 + b ^ 3 := hyoung2
  have hterm3 : 3 * (1 - t) ^ 2 * x * y ^ 2 ≤ a ^ 3 + 2 * b ^ 3 := by
    have h1mt2 : (1 - t) ^ 2 ≤ 1 := by nlinarith
    have hxy : x * y ^ 2 ≤ a * b ^ 2 := by
      have hy2 : y ^ 2 = b ^ 2 := by simp [b]
      rw [hy2]
      exact mul_le_mul_of_nonneg_right (le_abs_self x) (sq_nonneg b)
    calc
      3 * (1 - t) ^ 2 * x * y ^ 2
          = (1 - t) ^ 2 * (3 * (x * y ^ 2)) := by ring
      _ ≤ (1 - t) ^ 2 * (3 * (a * (b * b))) := by
            have : x * y ^ 2 ≤ a * (b * b) := by simpa [sq] using hxy
            exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg (1 - t))
      _ ≤ 1 * (3 * (a * (b * b))) :=
            mul_le_mul_of_nonneg_right h1mt2 (by positivity)
      _ = 3 * b ^ 2 * a := by ring
      _ ≤ a ^ 3 + 2 * b ^ 3 := hyoung1
  have hterm4 : -(t ^ 2 - 3 * t + 3) * y ^ 3 ≤ 3 * b ^ 3 := by
    have hneg_y3 : -y ^ 3 ≤ b ^ 3 := by
      have h := neg_le_abs (y ^ 3)
      rwa [abs_pow] at h
    calc
      -(t ^ 2 - 3 * t + 3) * y ^ 3
          = (t ^ 2 - 3 * t + 3) * (-y ^ 3) := by ring
      _ ≤ (t ^ 2 - 3 * t + 3) * b ^ 3 :=
            mul_le_mul_of_nonneg_left hneg_y3 ht_quad_pos
      _ ≤ 3 * b ^ 3 := mul_le_mul_of_nonneg_right ht_quad_le (pow_nonneg hb 3)
  have hsum : t ^ 2 * x ^ 3 + 3 * t * (1 - t) * x ^ 2 * y +
      3 * (1 - t) ^ 2 * x * y ^ 2 - (t ^ 2 - 3 * t + 3) * y ^ 3 ≤
      6 * (|x ^ 3| + |y ^ 3|) := by
    have ha3 : |x ^ 3| = a ^ 3 := by simp [a, abs_pow]
    have hb3 : |y ^ 3| = b ^ 3 := by simp [b, abs_pow]
    rw [ha3, hb3]
    have ha3_nonneg : 0 ≤ a ^ 3 := pow_nonneg ha 3
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum ht0
  linarith [hexpand]

/-! ### 7. Joint intended-domain non-vacuity witness -/

/-- Joint intended-domain non-vacuity witness on the complete 2-dimensional Riemannian manifold
`EuclideanSpace ℝ (Fin 2)`: on the open unit ball `A = Metric.ball 0 1`, `f(p) = ‖p‖^2` and
`φ(u, v) = 2 * u` (non-decreasing, nonnegatively linear, sequentially upper bounded, and bounded
above on `f(A) × f(A)` by `2`) simultaneously satisfy total convexity, geodesic `φ`-convexity,
geodesic `φ`-convexity of the epigraph, interior continuity, and the local-minimum nonnegativity
criterion at `0`, while for `ψ(u, v) = u - v` (antisymmetric) `f` is strictly geodesic `ψ`-convex
and has distinct endpoint directional derivatives along every non-constant geodesic chord. -/
theorem intended_domain_joint_witness :
    let M := EuclideanSpace ℝ (Fin 2)
    let A : Set M := Metric.ball 0 1
    let f : M → ℝ := fun p ↦ ‖p‖ ^ 2
    let φ : ℝ → ℝ → ℝ := fun u _ ↦ 2 * u
    IsTotallyConvex 𝓘(ℝ, M) A ∧
    IsNonDecreasingBifunction φ ∧
    IsNonnegLinear φ ∧
    IsSequentiallyUpperBounded φ ∧
    GeodesicPhiConvexOn 𝓘(ℝ, M) φ A f ∧
    IsGeodesicPhiConvexSet 𝓘(ℝ, M) φ (phiEpigraph A f) ∧
    ContinuousOn f (interior A) ∧
    ((0 : M) ∈ interior A ∧ IsLocalMin f 0 ∧ ∀ x ∈ A, 0 ≤ φ (f x) (f 0)) ∧
    StrictGeodesicPhiConvexOn 𝓘(ℝ, M) (fun u v ↦ u - v) A f ∧
    (∀ ⦃γ : ℝ → M⦄, IsGeodesicCurveOn 𝓘(ℝ, M) γ (Icc (0 : ℝ) 1) →
      γ 0 ∈ A → γ 1 ∈ A → γ 0 ≠ γ 1 →
      mvfderiv 𝓘(ℝ, M) f (γ 0) (curveVelocityWithin 𝓘(ℝ, M) γ (Icc (0 : ℝ) 1) 0) ≠
        mvfderiv 𝓘(ℝ, M) f (γ 1) (curveVelocityWithin 𝓘(ℝ, M) γ (Icc (0 : ℝ) 1) 1)) := by
  intro M A f φ
  have hA : IsTotallyConvex 𝓘(ℝ, M) A :=
    isTotallyConvex_of_convex ⟨0, mem_ball_self zero_lt_one⟩ (convex_ball 0 1)
  have hφ_mono : IsNonDecreasingBifunction φ := fun x₁ x₂ _ _ hx _ ↦ by simp only [φ]; linarith
  have hφ_lin : IsNonnegLinear φ :=
    ⟨fun x _ lam _ ↦ by simp only [φ]; ring, fun x₁ x₂ _ _ ↦ by simp only [φ]; ring⟩
  have hφ_seq : IsSequentiallyUpperBounded φ := hφ_mono.isSequentiallyUpperBounded
  have hf_norm : GeodesicConvexOn 𝓘(ℝ, M) A (fun p ↦ ‖p‖) := by
    refine ⟨hA, fun γ hγ _ _ t ht ↦ ?_⟩
    obtain ⟨p, v, hpv⟩ :=
      (isGeodesicCurveOn_iff_exists_eqOn_add_smul (uniqueDiffOn_Icc zero_lt_one)
        isPreconnected_Icc).mp hγ
    have hp0 : γ 0 = p := by simpa using hpv ⟨le_rfl, zero_le_one⟩
    have hp1 : γ 1 = p + v := by simpa using hpv ⟨zero_le_one, le_rfl⟩
    have hγt : γ t = (1 - t) • γ 0 + t • γ 1 := by
      rw [hpv ht, hp0, hp1, smul_add, sub_smul, one_smul]
      abel_nf
    rw [hγt]
    calc
      ‖(1 - t) • γ 0 + t • γ 1‖ ≤ ‖(1 - t) • γ 0‖ + ‖t • γ 1‖ := norm_add_le _ _
      _ = (1 - t) * ‖γ 0‖ + t * ‖γ 1‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
          Real.norm_of_nonneg ht.1]
  have hf_phi : GeodesicPhiConvexOn 𝓘(ℝ, M) φ A f := by
    refine hf_norm.comp_phiConvexOn (J := Ici 0) (g := fun u ↦ u ^ 2) (convex_Ici 0)
      (by rintro _ ⟨p, _, rfl⟩; exact norm_nonneg p)
      (fun a ha b _ hab ↦ by nlinarith [mem_Ici.mp ha]) ?_
    intro x y _ _ t ht
    have hsq : (t * x + (1 - t) * y) ^ 2 ≤ t * x ^ 2 + (1 - t) * y ^ 2 := by
      have hid : t * x ^ 2 + (1 - t) * y ^ 2 - (t * x + (1 - t) * y) ^ 2 =
          t * (1 - t) * (x - y) ^ 2 := by ring
      nlinarith [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (x - y))]
    have hge : t * x ^ 2 + (1 - t) * y ^ 2 ≤ y ^ 2 + t * φ (x ^ 2) (y ^ 2) := by
      simp only [φ]
      nlinarith [mul_nonneg ht.1 (sq_nonneg x), mul_nonneg ht.1 (sq_nonneg y)]
    exact hsq.trans hge
  have hepi : IsGeodesicPhiConvexSet 𝓘(ℝ, M) φ (phiEpigraph A f) :=
    (geodesicPhiConvexOn_iff_isGeodesicPhiConvexSet_phiEpigraph hA hφ_mono).mp hf_phi
  have hcont : ContinuousOn f (interior A) :=
    hf_phi.continuousOn_interior 2 fun x hx _ _ ↦ by
      have hx1 : ‖x‖ < 1 := by simpa [A] using hx
      simp only [φ, f]
      nlinarith [norm_nonneg x]
  have h0_int : (0 : M) ∈ interior A := by
    rw [isOpen_ball.interior_eq]
    exact mem_ball_self zero_lt_one
  have h0_min : IsLocalMin f 0 :=
    Filter.Eventually.of_forall fun x ↦ by
      change ‖(0 : M)‖ ^ 2 ≤ ‖x‖ ^ 2
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact sq_nonneg ‖x‖
  have hf_strict : StrictGeodesicPhiConvexOn 𝓘(ℝ, M) (fun u v ↦ u - v) A f := by
    refine ⟨hA, fun γ hγ _ _ hne t ht ↦ ?_⟩
    obtain ⟨p, v, hpv⟩ :=
      (isGeodesicCurveOn_iff_exists_eqOn_add_smul (uniqueDiffOn_Icc zero_lt_one)
        isPreconnected_Icc).mp hγ
    have hp : γ 0 = p := by simpa using hpv ⟨le_rfl, zero_le_one⟩
    have hpv1 : γ 1 = p + v := by simpa using hpv ⟨zero_le_one, le_rfl⟩
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hne
      rw [hp, hpv1, hv0, add_zero]
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv_ne)
    have hγt : γ t = p + t • v := hpv ⟨ht.1.le, ht.2.le⟩
    simp only [f, hγt, hp, hpv1]
    have hexp1 : ‖p + t • v‖ ^ 2 = ‖p‖ ^ 2 + 2 * t * inner ℝ p v + t ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
      ring
    have hexp2 : ‖p + v‖ ^ 2 = ‖p‖ ^ 2 + 2 * inner ℝ p v + ‖v‖ ^ 2 := by
      rw [norm_add_sq_real]
    rw [hexp1, hexp2]
    have hdiff : ‖p‖ ^ 2 + t * (‖p‖ ^ 2 + 2 * inner ℝ p v + ‖v‖ ^ 2 - ‖p‖ ^ 2) -
        (‖p‖ ^ 2 + 2 * t * inner ℝ p v + t ^ 2 * ‖v‖ ^ 2) =
        t * (1 - t) * ‖v‖ ^ 2 := by ring
    have ht_pos : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
    nlinarith [mul_pos ht_pos hv_pos]
  have hdiff_f : ∀ x : M, MDifferentiableAt 𝓘(ℝ, M) 𝓘(ℝ, ℝ) f x := fun x ↦ by
    have hcd : ContDiff ℝ 1 f := by
      change ContDiff ℝ 1 fun p : M ↦ ‖p‖ ^ 2
      exact contDiff_norm_sq ℝ
    exact (hcd.differentiable one_ne_zero x).mdifferentiableAt
  have hsep :
      ∀ ⦃γ : ℝ → M⦄, IsGeodesicCurveOn 𝓘(ℝ, M) γ (Icc (0 : ℝ) 1) →
        γ 0 ∈ A → γ 1 ∈ A → γ 0 ≠ γ 1 →
        mvfderiv 𝓘(ℝ, M) f (γ 0) (curveVelocityWithin 𝓘(ℝ, M) γ (Icc (0 : ℝ) 1) 0) ≠
          mvfderiv 𝓘(ℝ, M) f (γ 1) (curveVelocityWithin 𝓘(ℝ, M) γ (Icc (0 : ℝ) 1) 1) :=
    fun _ hγ h0 h1 hne ↦
      hf_strict.mvfderiv_ne_of_antisymmetric isAntisymmetricBifunction_sub
        (fun x _ ↦ hdiff_f x) hγ h0 h1 hne
  refine ⟨hA, hφ_mono, hφ_lin, hφ_seq, hf_phi, hepi, hcont,
    ⟨h0_int, h0_min, hf_phi.phi_nonneg_of_isLocalMin h0_int h0_min⟩, hf_strict, hsep⟩

/-- Joint intended-domain non-vacuity witness for geodesic invexity and preinvex composition on the
complete 2-dimensional Riemannian manifold `EuclideanSpace ℝ (Fin 2)`: on the open unit ball
`S = Metric.ball 0 1` with `η x y = x - y`, `f(p) = ‖p‖^2`, `φ(u, v) = u`, `g(u) = u^2` on
`J = [0, ∞)`, and `ψ(u, v) = 2 * u + 2 * v`, geodesic invexity, geodesic `η`-preinvexity, geodesic
`φ`-preinvexity, `G`-preinvexity of `g`, and geodesic `ψ`-preinvexity of `g ∘ f` hold
simultaneously. -/
theorem intended_domain_preinvex_witness :
    let M := EuclideanSpace ℝ (Fin 2)
    let S : Set M := Metric.ball 0 1
    let η : M → Π y : M, TangentSpace 𝓘(ℝ, M) y := fun x y ↦ x - y
    let f : M → ℝ := fun p ↦ ‖p‖ ^ 2
    let φ : ℝ → ℝ → ℝ := fun u _ ↦ u
    let J : Set ℝ := Ici 0
    let g : ℝ → ℝ := fun u ↦ u ^ 2
    let ψ : ℝ → ℝ → ℝ := fun u v ↦ 2 * u + 2 * v
    IsGeodesicInvexSet 𝓘(ℝ, M) η S ∧
    GeodesicEtaPreinvexOn 𝓘(ℝ, M) η S f ∧
    GeodesicPhiPreinvexOn 𝓘(ℝ, M) η φ S f ∧
    IsInvexSet φ J ∧
    MonotoneOn g J ∧
    IsGPreinvexOn φ ψ J g ∧
    GeodesicPhiPreinvexOn 𝓘(ℝ, M) η ψ S (g ∘ f) := by
  intro M S η f φ J g ψ
  have hS : IsGeodesicInvexSet 𝓘(ℝ, M) η S := by
    refine ⟨⟨0, mem_ball_self zero_lt_one⟩, fun x y hx hy ↦ ⟨?_, ?_⟩⟩
    · refine ⟨fun t : ℝ ↦ y + t • (x - y), ?_, fun t ht ↦ ?_⟩
      · exact (isGeodesicCurveOnFrom_iff_eqOn_add_smul (uniqueDiffOn_Icc zero_lt_one)
          isPreconnected_Icc ⟨le_rfl, zero_le_one⟩).mpr (eqOn_refl _ _)
      · have hrew : y + t • (x - y) = (1 - t) • y + t • x := by
          simp only [smul_sub, sub_smul, one_smul]
          abel_nf
        dsimp only
        rw [hrew]
        exact (convex_ball 0 1) hy hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
    · intro γ₁ γ₂ hγ₁ hγ₂
      have h1 := (isGeodesicCurveOnFrom_iff_eqOn_add_smul (uniqueDiffOn_Icc zero_lt_one)
        isPreconnected_Icc ⟨le_rfl, zero_le_one⟩).mp hγ₁
      have h2 := (isGeodesicCurveOnFrom_iff_eqOn_add_smul (uniqueDiffOn_Icc zero_lt_one)
        isPreconnected_Icc ⟨le_rfl, zero_le_one⟩).mp hγ₂
      exact h1.trans h2.symm
  have hf_eta : GeodesicEtaPreinvexOn 𝓘(ℝ, M) η S f := by
    refine ⟨hS, fun x y _ _ γ hγ t ht ↦ ?_⟩
    have hline := (isGeodesicCurveOnFrom_iff_eqOn_add_smul (uniqueDiffOn_Icc zero_lt_one)
      isPreconnected_Icc ⟨le_rfl, zero_le_one⟩).mp hγ
    rw [hline ht]
    simp only [f, η]
    have hexp1 : ‖y + t • (x - y)‖ ^ 2 =
        ‖y‖ ^ 2 + 2 * t * inner ℝ y (x - y) + t ^ 2 * ‖x - y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
      ring
    have hexp2 : ‖x‖ ^ 2 = ‖y‖ ^ 2 + 2 * inner ℝ y (x - y) + ‖x - y‖ ^ 2 := by
      simpa using norm_add_sq_real y (x - y)
    rw [hexp1, hexp2]
    have hid : t * (‖y‖ ^ 2 + 2 * inner ℝ y (x - y) + ‖x - y‖ ^ 2) + (1 - t) * ‖y‖ ^ 2 -
        (‖y‖ ^ 2 + 2 * t * inner ℝ y (x - y) + t ^ 2 * ‖x - y‖ ^ 2) =
        t * (1 - t) * ‖x - y‖ ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg ‖x - y‖)]
  have hf_phi : GeodesicPhiPreinvexOn 𝓘(ℝ, M) η φ S f := by
    refine ⟨hS, fun x y hx hy γ hγ t ht ↦ ?_⟩
    have hle := hf_eta.2 hx hy hγ ht
    simp only [φ]
    nlinarith [mul_nonneg ht.1 (sq_nonneg ‖y‖)]
  have hJ : IsInvexSet φ J := fun x y hx hy lam hlam ↦ by
    simp only [J, mem_Ici, φ, smul_eq_mul] at hx hy ⊢
    nlinarith [hlam.1]
  have hg_mono : MonotoneOn g J := fun a ha b _ hab ↦ by
    simp only [J, mem_Ici] at ha
    simp only [g]
    nlinarith
  have hg_pre : IsGPreinvexOn φ ψ J g := by
    refine ⟨hJ, fun x y hx hy t ht ↦ ?_⟩
    simp only [J, mem_Ici] at hx hy
    simp only [g, φ, ψ, smul_eq_mul]
    have ht1 : t ^ 2 ≤ t := by nlinarith [ht.1, ht.2]
    have hxy : 2 * x * y ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y)]
    have h1 : (y + t * x) ^ 2 = y ^ 2 + 2 * t * (x * y) + t ^ 2 * x ^ 2 := by ring
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_left hxy ht.1, mul_le_mul_of_nonneg_right ht1 (sq_nonneg x),
      mul_nonneg ht.1 (sq_nonneg y)]
  exact ⟨hS, hf_eta, hf_phi, hJ, hg_mono, hg_pre,
    hf_phi.comp_gPreinvexOn (by rintro _ ⟨p, _, rfl⟩; exact sq_nonneg _) hg_mono hg_pre⟩

end

end Papers.arxiv_1706_05841


