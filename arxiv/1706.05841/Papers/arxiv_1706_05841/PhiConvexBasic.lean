module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Absos
Ali Shaikh, Akhlad Iqbal, and Chandan Kumar Mondal, "Some results on \varphi-convex functions and
geodesic \varphi-convex functions", arXiv:1706.05841 (v1), https://arxiv.org/abs/1706.05841.
Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Order.OrderClosed

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Real $\varphi$-Convex Functions, Invex Sets, and Mean-Value Inequalities

This module formalizes the real-variable definitions from Section 2 and the mean-value-type
differential inequalities from Section 3 of Shaikh, Iqbal, and Mondal (`arXiv:1706.05841v1`).

## Main declarations

* `Papers.arxiv_1706_05841.PhiConvexOn`, `Papers.arxiv_1706_05841.StrictPhiConvexOn`:
  $\varphi$-convex and strictly $\varphi$-convex real functions on a subset
  $I \subseteq \mathbb{R}$.
* `Papers.arxiv_1706_05841.IsNonnegHomogeneous`,
  `Papers.arxiv_1706_05841.IsAdditiveBifunction`, `Papers.arxiv_1706_05841.IsNonnegLinear`:
  nonnegative homogeneity, additivity, and nonnegative linearity of a bifunction $\varphi :
  \mathbb{R} \times \mathbb{R} \to \mathbb{R}$.
* `Papers.arxiv_1706_05841.IsInvexSet`, `Papers.arxiv_1706_05841.IsGPreinvexOn`: Hanson's
  invex sets in a real vector space and $G$-preinvex functions with respect to $\eta$ and $\psi$.
* `Papers.arxiv_1706_05841.IsNonDecreasingBifunction`,
  `Papers.arxiv_1706_05841.IsSequentiallyUpperBounded`,
  `Papers.arxiv_1706_05841.isSequentiallyUpperBounded_iff_isNonDecreasingBifunction`:
  monotonicity and sequential upper boundedness of bifunctions on $\mathbb{R}^2$.
* `Papers.arxiv_1706_05841.PhiConvexOn.div_le_slope`,
  `Papers.arxiv_1706_05841.phiConvexOn_of_div_le_slope`: secant-slope reformulation (3.1).
* `Papers.arxiv_1706_05841.PhiConvexOn.exists_deriv_ge_mul_deriv`,
  `Papers.arxiv_1706_05841.PhiConvexOn.exists_deriv_ge_mul_deriv_le_deriv`,
  `Papers.arxiv_1706_05841.PhiConvexOn.exists_deriv_ge_mul_deriv_ge_deriv_of_eq`: mean-value
  inequalities (Theorem 3.1).
* `Papers.arxiv_1706_05841.PhiConvexOn.deriv_mul_sub_add_deriv_mul_sub_le`,
  `Papers.arxiv_1706_05841.PhiConvexOn.div_le_deriv_add_deriv`: three-point derivative
  inequalities (Theorem 3.2, intermediate and repaired forms).

## Source correspondence

* Section 2, Definitions 2.1–2.5: `ConvexOn`, `Papers.arxiv_1706_05841.PhiConvexOn`,
  `Papers.arxiv_1706_05841.IsNonnegHomogeneous`,
  `Papers.arxiv_1706_05841.IsAdditiveBifunction`, `Papers.arxiv_1706_05841.IsNonnegLinear`,
  `Papers.arxiv_1706_05841.IsInvexSet`, `Papers.arxiv_1706_05841.IsGPreinvexOn`.
* Section 3, inequality (3.1): `Papers.arxiv_1706_05841.PhiConvexOn.div_le_slope`,
  `Papers.arxiv_1706_05841.phiConvexOn_of_div_le_slope`.
* Section 3, Theorem 3.1:
  `Papers.arxiv_1706_05841.PhiConvexOn.exists_deriv_ge_mul_deriv`,
  `Papers.arxiv_1706_05841.PhiConvexOn.exists_deriv_ge_mul_deriv_le_deriv`,
  `Papers.arxiv_1706_05841.PhiConvexOn.exists_deriv_ge_mul_deriv_ge_deriv_of_eq`.
* Section 3, Theorem 3.2:
  `Papers.arxiv_1706_05841.PhiConvexOn.deriv_mul_sub_add_deriv_mul_sub_le`,
  `Papers.arxiv_1706_05841.PhiConvexOn.div_le_deriv_add_deriv`.
* Section 4, Definition 4.1 (sequentially upper bounded) and Example 4.1:
  `Papers.arxiv_1706_05841.IsSequentiallyUpperBounded`,
  `Papers.arxiv_1706_05841.isSequentiallyUpperBounded_add`.
* Section 5, Definition 5.2 (non-decreasing bifunction):
  `Papers.arxiv_1706_05841.IsNonDecreasingBifunction`.

## Formalization notes

* Section 3, inequality `(3.1)` converse: inequality `(3.1)` stated only for $x_1 < x < x_2$ does
  not by itself imply $\varphi$-convexity (a counterexample is proved in
  `Papers/arxiv_1706_05841/ErrataWitnesses.lean`); the repaired converse
  `Papers.arxiv_1706_05841.phiConvexOn_of_div_le_slope` includes the $t = 1$ endpoint bound and
  the reversed-order secant inequality $x_2 < x < x_1$.
* Theorem 3.1: the first inequality `(3.2)`,
  $f'(\xi) \ge \frac{\varphi(f(x_1), f(x_2))}{f(x_1) - f(x_2)} f'(\eta)$, holds verbatim
  (`Papers.arxiv_1706_05841.PhiConvexOn.exists_deriv_ge_mul_deriv`). However, the second
  inequality `(3.3)`,
  $\frac{\varphi(f(x_1), f(x_2))}{f(x_1) - f(x_2)} f'(\eta) \ge f'(\eta)$, has the opposite
  direction for general $\varphi$-convex functions because the product equals
  $\varphi(f(x_1), f(x_2)) / (x_1 - x_2) \le (f(x_1) - f(x_2)) / (x_1 - x_2) = f'(\eta)$
  (proved in `exists_deriv_ge_mul_deriv_le_deriv`); a counterexample to the printed second
  inequality is in `Papers/arxiv_1706_05841/ErrataWitnesses.lean`.
* Theorem 3.2: the proof divides by $x - z < 0$ without reversing the inequality and assumes
  $f'(y), f'(z) \ge 0$ when replacing $x - y$ and $y - z$ by $x - z$. The sharp repaired version
  `Papers.arxiv_1706_05841.PhiConvexOn.div_le_deriv_add_deriv` has the reversed inequality under
  $f'(y), f'(z) \ge 0$, and a counterexample to the printed inequality is in
  `Papers/arxiv_1706_05841/ErrataWitnesses.lean`.
* Example 4.1: $\psi(x, y) = xy$ is not sequentially upper bounded on $\mathbb{R}^2$ (counterexample
  in `ErrataWitnesses.lean`); $\varphi(x, y) = x + y$ is proved sequentially upper bounded here.
-/

@[expose] public section

namespace Papers.arxiv_1706_05841

open Convex Filter Set
open scoped Topology

/-! ### Bifunction properties -/

/-- A bifunction `φ : ℝ → ℝ → ℝ` is *nonnegatively homogeneous* if
`φ (lam * x) (lam * y) = lam * φ x y` for all `x, y ∈ ℝ` and `0 ≤ lam`. -/
def IsNonnegHomogeneous (φ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y lam : ℝ, 0 ≤ lam → φ (lam * x) (lam * y) = lam * φ x y

/-- Definitional unfolding of `IsNonnegHomogeneous`. -/
theorem isNonnegHomogeneous_def (φ : ℝ → ℝ → ℝ) :
    IsNonnegHomogeneous φ = (∀ x y lam : ℝ, 0 ≤ lam → φ (lam * x) (lam * y) = lam * φ x y) := rfl

@[simp, grind =]
theorem isNonnegHomogeneous_iff (φ : ℝ → ℝ → ℝ) :
    IsNonnegHomogeneous φ ↔ ∀ x y lam : ℝ, 0 ≤ lam → φ (lam * x) (lam * y) = lam * φ x y :=
  Iff.rfl

/-- A bifunction `φ : ℝ → ℝ → ℝ` is *additive* if
`φ (x₁ + x₂) (y₁ + y₂) = φ x₁ y₁ + φ x₂ y₂` for all `x₁, x₂, y₁, y₂ ∈ ℝ`. -/
def IsAdditiveBifunction (φ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x₁ x₂ y₁ y₂ : ℝ, φ (x₁ + x₂) (y₁ + y₂) = φ x₁ y₁ + φ x₂ y₂

/-- Definitional unfolding of `IsAdditiveBifunction`. -/
theorem isAdditiveBifunction_def (φ : ℝ → ℝ → ℝ) :
    IsAdditiveBifunction φ =
      (∀ x₁ x₂ y₁ y₂ : ℝ, φ (x₁ + x₂) (y₁ + y₂) = φ x₁ y₁ + φ x₂ y₂) := rfl

@[simp, grind =]
theorem isAdditiveBifunction_iff (φ : ℝ → ℝ → ℝ) :
    IsAdditiveBifunction φ ↔
      ∀ x₁ x₂ y₁ y₂ : ℝ, φ (x₁ + x₂) (y₁ + y₂) = φ x₁ y₁ + φ x₂ y₂ :=
  Iff.rfl

/-- A bifunction `φ : ℝ → ℝ → ℝ` is *nonnegatively linear* if it is both nonnegatively
homogeneous and additive. -/
def IsNonnegLinear (φ : ℝ → ℝ → ℝ) : Prop :=
  IsNonnegHomogeneous φ ∧ IsAdditiveBifunction φ

/-- Definitional unfolding of `IsNonnegLinear`. -/
theorem isNonnegLinear_def (φ : ℝ → ℝ → ℝ) :
    IsNonnegLinear φ = (IsNonnegHomogeneous φ ∧ IsAdditiveBifunction φ) := rfl

@[simp, grind =]
theorem isNonnegLinear_iff (φ : ℝ → ℝ → ℝ) :
    IsNonnegLinear φ ↔ IsNonnegHomogeneous φ ∧ IsAdditiveBifunction φ :=
  Iff.rfl

/-- An additive bifunction vanishes at `(0, 0)`. -/
theorem IsAdditiveBifunction.map_zero {φ : ℝ → ℝ → ℝ} (hφ : IsAdditiveBifunction φ) :
    φ 0 0 = 0 := by
  have h := hφ 0 0 0 0
  rw [add_zero] at h
  linarith

/-- An additive bifunction commutes with finite sums in both arguments simultaneously. -/
theorem IsAdditiveBifunction.map_sum {ι : Type*} {φ : ℝ → ℝ → ℝ} (hφ : IsAdditiveBifunction φ)
    (s : Finset ι) (a b : ι → ℝ) :
    φ (∑ i ∈ s, a i) (∑ i ∈ s, b i) = ∑ i ∈ s, φ (a i) (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hφ.map_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, hφ, ih]

/-- A nonnegatively linear bifunction commutes with nonnegative finite linear combinations. -/
theorem IsNonnegLinear.map_sum_mul {ι : Type*} {φ : ℝ → ℝ → ℝ} (hφ : IsNonnegLinear φ)
    (s : Finset ι) (lam a b : ι → ℝ) (hlam : ∀ i ∈ s, 0 ≤ lam i) :
    φ (∑ i ∈ s, lam i * a i) (∑ i ∈ s, lam i * b i) = ∑ i ∈ s, lam i * φ (a i) (b i) := by
  rw [hφ.2.map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact hφ.1 (a i) (b i) (lam i) (hlam i hi)

/-- A bifunction `φ : ℝ → ℝ → ℝ` is *non-decreasing* (in the sense of Lindner) if `x₁ ≤ x₂` and
`y₁ ≤ y₂` imply `φ x₁ y₁ ≤ φ x₂ y₂`. -/
def IsNonDecreasingBifunction (φ : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → φ x₁ y₁ ≤ φ x₂ y₂

/-- Definitional unfolding of `IsNonDecreasingBifunction`. -/
theorem isNonDecreasingBifunction_def (φ : ℝ → ℝ → ℝ) :
    IsNonDecreasingBifunction φ =
      (∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → φ x₁ y₁ ≤ φ x₂ y₂) := rfl

@[simp, grind =]
theorem isNonDecreasingBifunction_iff (φ : ℝ → ℝ → ℝ) :
    IsNonDecreasingBifunction φ ↔
      ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → φ x₁ y₁ ≤ φ x₂ y₂ :=
  Iff.rfl

/-- A bifunction `φ : ℝ → ℝ → ℝ` is *sequentially upper bounded* if for any two bounded real
sequences `x, y : ℕ → ℝ`, the sequence `n ↦ φ (x n) (y n)` is bounded above and
`⨆ n, φ (x n) (y n) ≤ φ (⨆ n, x n) (⨆ n, y n)`. -/
def IsSequentiallyUpperBounded (φ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℕ → ℝ,
    BddAbove (range x) → BddBelow (range x) →
    BddAbove (range y) → BddBelow (range y) →
    BddAbove (range fun n ↦ φ (x n) (y n)) ∧
      (⨆ n, φ (x n) (y n)) ≤ φ (⨆ n, x n) (⨆ n, y n)

/-- Definitional unfolding of `IsSequentiallyUpperBounded`. -/
theorem isSequentiallyUpperBounded_def (φ : ℝ → ℝ → ℝ) :
    IsSequentiallyUpperBounded φ =
      (∀ x y : ℕ → ℝ,
        BddAbove (range x) → BddBelow (range x) →
        BddAbove (range y) → BddBelow (range y) →
        BddAbove (range fun n ↦ φ (x n) (y n)) ∧
          (⨆ n, φ (x n) (y n)) ≤ φ (⨆ n, x n) (⨆ n, y n)) := rfl

@[simp, grind =]
theorem isSequentiallyUpperBounded_iff (φ : ℝ → ℝ → ℝ) :
    IsSequentiallyUpperBounded φ ↔
      ∀ x y : ℕ → ℝ,
        BddAbove (range x) → BddBelow (range x) →
        BddAbove (range y) → BddBelow (range y) →
        BddAbove (range fun n ↦ φ (x n) (y n)) ∧
          (⨆ n, φ (x n) (y n)) ≤ φ (⨆ n, x n) (⨆ n, y n) :=
  Iff.rfl

/-- The bifunction `φ(x, y) = x + y` is sequentially upper bounded on `ℝ²`. -/
theorem isSequentiallyUpperBounded_add :
    IsSequentiallyUpperBounded (fun x y : ℝ ↦ x + y) := by
  intro x y hxA _ hyA _
  have hle : ∀ n, x n + y n ≤ (⨆ k, x k) + (⨆ k, y k) := fun n ↦
    add_le_add (le_ciSup hxA n) (le_ciSup hyA n)
  refine ⟨⟨(⨆ k, x k) + (⨆ k, y k), ?_⟩, ciSup_le hle⟩
  rintro _ ⟨n, rfl⟩
  exact hle n

/-- Every non-decreasing bifunction is sequentially upper bounded. -/
theorem IsNonDecreasingBifunction.isSequentiallyUpperBounded {φ : ℝ → ℝ → ℝ}
    (hφ : IsNonDecreasingBifunction φ) : IsSequentiallyUpperBounded φ := by
  intro x y hxA _ hyA _
  have hle : ∀ n, φ (x n) (y n) ≤ φ (⨆ k, x k) (⨆ k, y k) := fun n ↦
    hφ (le_ciSup hxA n) (le_ciSup hyA n)
  refine ⟨⟨φ (⨆ k, x k) (⨆ k, y k), ?_⟩, ciSup_le hle⟩
  rintro _ ⟨n, rfl⟩
  exact hle n

/-- Every sequentially upper bounded bifunction on `ℝ²` is non-decreasing. -/
theorem IsSequentiallyUpperBounded.isNonDecreasingBifunction {φ : ℝ → ℝ → ℝ}
    (hφ : IsSequentiallyUpperBounded φ) : IsNonDecreasingBifunction φ := by
  intro x₁ x₂ y₁ y₂ hx hy
  let x : ℕ → ℝ := fun n ↦ if n = 0 then x₁ else x₂
  let y : ℕ → ℝ := fun n ↦ if n = 0 then y₁ else y₂
  have hxA : BddAbove (range x) := ⟨x₂, by
    rintro _ ⟨n, rfl⟩; dsimp only [x]; split_ifs <;> linarith⟩
  have hxB : BddBelow (range x) := ⟨x₁, by
    rintro _ ⟨n, rfl⟩; dsimp only [x]; split_ifs <;> linarith⟩
  have hyA : BddAbove (range y) := ⟨y₂, by
    rintro _ ⟨n, rfl⟩; dsimp only [y]; split_ifs <;> linarith⟩
  have hyB : BddBelow (range y) := ⟨y₁, by
    rintro _ ⟨n, rfl⟩; dsimp only [y]; split_ifs <;> linarith⟩
  have hsup_x : (⨆ n, x n) = x₂ := by
    apply le_antisymm
    · exact ciSup_le fun n ↦ by dsimp only [x]; split_ifs <;> linarith
    · have h1 : x 1 = x₂ := by simp [x]
      rw [← h1]
      exact le_ciSup hxA 1
  have hsup_y : (⨆ n, y n) = y₂ := by
    apply le_antisymm
    · exact ciSup_le fun n ↦ by dsimp only [y]; split_ifs <;> linarith
    · have h1 : y 1 = y₂ := by simp [y]
      rw [← h1]
      exact le_ciSup hyA 1
  obtain ⟨hbdd, hle⟩ := hφ x y hxA hxB hyA hyB
  rw [hsup_x, hsup_y] at hle
  have h0 : φ x₁ y₁ ≤ ⨆ n, φ (x n) (y n) := by
    have hval : φ (x 0) (y 0) = φ x₁ y₁ := by simp [x, y]
    rw [← hval]
    exact le_ciSup hbdd 0
  exact h0.trans hle

/-- Sequential upper boundedness on `ℝ²` is equivalent to non-decreasingness in both variables. -/
theorem isSequentiallyUpperBounded_iff_isNonDecreasingBifunction (φ : ℝ → ℝ → ℝ) :
    IsSequentiallyUpperBounded φ ↔ IsNonDecreasingBifunction φ :=
  ⟨IsSequentiallyUpperBounded.isNonDecreasingBifunction,
    IsNonDecreasingBifunction.isSequentiallyUpperBounded⟩

/-- A bifunction `φ : ℝ → ℝ → ℝ` is *antisymmetric* if `φ x y = -φ y x` for all `x, y ∈ ℝ`. -/
def IsAntisymmetricBifunction (φ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, φ x y = -φ y x

/-- Definitional unfolding of `IsAntisymmetricBifunction`. -/
theorem isAntisymmetricBifunction_def (φ : ℝ → ℝ → ℝ) :
    IsAntisymmetricBifunction φ = (∀ x y : ℝ, φ x y = -φ y x) := rfl

@[simp, grind =]
theorem isAntisymmetricBifunction_iff (φ : ℝ → ℝ → ℝ) :
    IsAntisymmetricBifunction φ ↔ ∀ x y : ℝ, φ x y = -φ y x :=
  Iff.rfl

/-- Subtraction `φ(x, y) = x - y` is nonnegatively linear and antisymmetric. -/
theorem isNonnegLinear_sub : IsNonnegLinear (fun x y : ℝ ↦ x - y) :=
  ⟨fun _ _ _ _ ↦ by ring, fun _ _ _ _ ↦ by ring⟩

/-- Subtraction `φ(x, y) = x - y` is antisymmetric. -/
theorem isAntisymmetricBifunction_sub : IsAntisymmetricBifunction (fun x y : ℝ ↦ x - y) :=
  fun _ _ ↦ by ring

/-! ### Real $\varphi$-convex functions, invex sets, and $G$-preinvex functions -/

/-- A real function `f : ℝ → ℝ` is *$\varphi$-convex* on `I ⊆ ℝ` if
`f (t * x + (1 - t) * y) ≤ f y + t * φ (f x) (f y)` for all `x, y ∈ I` and `t ∈ [0, 1]`. -/
def PhiConvexOn (φ : ℝ → ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, x ∈ I → y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
    f (t * x + (1 - t) * y) ≤ f y + t * φ (f x) (f y)

/-- Definitional unfolding of `PhiConvexOn`. -/
theorem phiConvexOn_def (φ : ℝ → ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) :
    PhiConvexOn φ I f =
      (∀ ⦃x y : ℝ⦄, x ∈ I → y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        f (t * x + (1 - t) * y) ≤ f y + t * φ (f x) (f y)) := rfl

@[simp, grind =]
theorem phiConvexOn_iff (φ : ℝ → ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) :
    PhiConvexOn φ I f ↔
      ∀ ⦃x y : ℝ⦄, x ∈ I → y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        f (t * x + (1 - t) * y) ≤ f y + t * φ (f x) (f y) :=
  Iff.rfl

/-- A real function `f : ℝ → ℝ` is *strictly $\varphi$-convex* on `I ⊆ ℝ` if
`f (t * x + (1 - t) * y) < f y + t * φ (f x) (f y)` for all distinct `x, y ∈ I` and
`t ∈ (0, 1)`. -/
def StrictPhiConvexOn (φ : ℝ → ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, x ∈ I → y ∈ I → x ≠ y → ∀ ⦃t : ℝ⦄, t ∈ Ioo (0 : ℝ) 1 →
    f (t * x + (1 - t) * y) < f y + t * φ (f x) (f y)

/-- Definitional unfolding of `StrictPhiConvexOn`. -/
theorem strictPhiConvexOn_def (φ : ℝ → ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) :
    StrictPhiConvexOn φ I f =
      (∀ ⦃x y : ℝ⦄, x ∈ I → y ∈ I → x ≠ y → ∀ ⦃t : ℝ⦄, t ∈ Ioo (0 : ℝ) 1 →
        f (t * x + (1 - t) * y) < f y + t * φ (f x) (f y)) := rfl

@[simp, grind =]
theorem strictPhiConvexOn_iff (φ : ℝ → ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) :
    StrictPhiConvexOn φ I f ↔
      ∀ ⦃x y : ℝ⦄, x ∈ I → y ∈ I → x ≠ y → ∀ ⦃t : ℝ⦄, t ∈ Ioo (0 : ℝ) 1 →
        f (t * x + (1 - t) * y) < f y + t * φ (f x) (f y) :=
  Iff.rfl

/-- For `φ(x, y) = x - y`, $\varphi$-convexity on a convex set `I ⊆ ℝ` coincides with standard
convexity `ConvexOn ℝ I f`. -/
theorem phiConvexOn_sub_iff_convexOn {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ} :
    PhiConvexOn (fun x y ↦ x - y) I f ↔ ConvexOn ℝ I f := by
  constructor
  · intro hf
    refine ⟨hI, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have ha1 : a ≤ 1 := by linarith
    have hb_eq : b = 1 - a := by linarith
    have h := hf hx hy ⟨ha, ha1⟩
    simp only [smul_eq_mul]
    rw [hb_eq]
    linarith
  · intro hf x y hx hy t ht
    have h := hf.2 hx hy ht.1 (sub_nonneg.mpr ht.2) (by ring : t + (1 - t) = 1)
    simp only [smul_eq_mul] at h
    linarith

/-- Evaluating the $\varphi$-convexity inequality at `t = 1` gives `f x - f y ≤ φ (f x) (f y)`. -/
theorem PhiConvexOn.sub_le_phi {φ : ℝ → ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : PhiConvexOn φ I f) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    f x - f y ≤ φ (f x) (f y) := by
  have h := hf hx hy ⟨zero_le_one, le_rfl⟩
  simp only [one_mul, sub_self, zero_mul, add_zero] at h
  linarith

/-- A subset `K` of a real vector space `E` is *invex* with respect to `η : E → E → E` (in the
sense of Hanson) if `y + lam • η x y ∈ K` for all `x, y ∈ K` and `lam ∈ [0, 1]`. -/
def IsInvexSet {E : Type*} [AddCommGroup E] [Module ℝ E] (η : E → E → E) (K : Set E) : Prop :=
  ∀ ⦃x y : E⦄, x ∈ K → y ∈ K → ∀ ⦃lam : ℝ⦄, lam ∈ Icc (0 : ℝ) 1 → y + lam • η x y ∈ K

/-- Definitional unfolding of `IsInvexSet`. -/
theorem isInvexSet_def {E : Type*} [AddCommGroup E] [Module ℝ E] (η : E → E → E) (K : Set E) :
    IsInvexSet η K =
      (∀ ⦃x y : E⦄, x ∈ K → y ∈ K → ∀ ⦃lam : ℝ⦄, lam ∈ Icc (0 : ℝ) 1 → y + lam • η x y ∈ K) := rfl

@[simp, grind =]
theorem isInvexSet_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (η : E → E → E) (K : Set E) :
    IsInvexSet η K ↔
      ∀ ⦃x y : E⦄, x ∈ K → y ∈ K → ∀ ⦃lam : ℝ⦄, lam ∈ Icc (0 : ℝ) 1 → y + lam • η x y ∈ K :=
  Iff.rfl

/-- A function `f : E → ℝ` on a set `K` is *$G$-preinvex* with respect to `η` and `ψ` if `K` is
invex with respect to `η` and `f (y + t • η x y) ≤ f y + t * ψ (f x) (f y)` for all `x, y ∈ K`
and `t ∈ [0, 1]`. -/
def IsGPreinvexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    (η : E → E → E) (ψ : ℝ → ℝ → ℝ) (K : Set E) (f : E → ℝ) : Prop :=
  IsInvexSet η K ∧
    ∀ ⦃x y : E⦄, x ∈ K → y ∈ K → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      f (y + t • η x y) ≤ f y + t * ψ (f x) (f y)

/-- Definitional unfolding of `IsGPreinvexOn`. -/
theorem isGPreinvexOn_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (η : E → E → E) (ψ : ℝ → ℝ → ℝ) (K : Set E) (f : E → ℝ) :
    IsGPreinvexOn η ψ K f =
      (IsInvexSet η K ∧
        ∀ ⦃x y : E⦄, x ∈ K → y ∈ K → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          f (y + t • η x y) ≤ f y + t * ψ (f x) (f y)) := rfl

@[simp, grind =]
theorem isGPreinvexOn_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (η : E → E → E) (ψ : ℝ → ℝ → ℝ) (K : Set E) (f : E → ℝ) :
    IsGPreinvexOn η ψ K f ↔
      IsInvexSet η K ∧
        ∀ ⦃x y : E⦄, x ∈ K → y ∈ K → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          f (y + t • η x y) ≤ f y + t * ψ (f x) (f y) :=
  Iff.rfl

/-- On `ℝ`, `PhiConvexOn ψ I f` on a convex set `I` is a special case of `IsGPreinvexOn` with
`η x y = x - y`. -/
theorem isGPreinvexOn_sub_iff_phiConvexOn {ψ : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {f : ℝ → ℝ} :
    IsGPreinvexOn (fun x y : ℝ ↦ x - y) ψ I f ↔ PhiConvexOn ψ I f := by
  constructor
  · intro hf x y hx hy t ht
    have h := hf.2 hx hy ht
    have hlin : y + t • (x - y) = t * x + (1 - t) * y := by simp [smul_eq_mul]; ring
    rwa [hlin] at h
  · intro hf
    refine ⟨fun x y hx hy lam hlam ↦ ?_, fun x y hx hy t ht ↦ ?_⟩
    · have hlin : y + lam • (x - y) = lam • x + (1 - lam) • y := by simp [smul_eq_mul]; ring
      rw [hlin]
      exact hI hx hy hlam.1 (sub_nonneg.mpr hlam.2) (by ring)
    · have hlin : y + t • (x - y) = t * x + (1 - t) * y := by simp [smul_eq_mul]; ring
      rw [hlin]
      exact hf hx hy ht

/-! ### Secant-slope and mean-value inequalities -/

/-- Secant-slope inequality for $\varphi$-convex functions: if `f` is $\varphi$-convex on `I`
and `x₁ < x < x₂` with `x₁, x₂ ∈ I`, then `φ (f x₁) (f x₂) / (x₁ - x₂) ≤ (f x₂ - f x) / (x₂ - x)`.
-/
theorem PhiConvexOn.div_le_slope {φ : ℝ → ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : PhiConvexOn φ I f) {x₁ x x₂ : ℝ} (hx₁ : x₁ ∈ I) (hx₂ : x₂ ∈ I)
    (h1 : x₁ < x) (h2 : x < x₂) :
    φ (f x₁) (f x₂) / (x₁ - x₂) ≤ (f x₂ - f x) / (x₂ - x) := by
  have h12 : 0 < x₂ - x₁ := by linarith
  have hx2 : 0 < x₂ - x := by linarith
  set t := (x₂ - x) / (x₂ - x₁)
  have ht0 : 0 ≤ t := div_nonneg hx2.le h12.le
  have ht1 : t ≤ 1 := (div_le_one h12).mpr (by linarith)
  have hcomb : t * x₁ + (1 - t) * x₂ = x := by
    simp only [t]
    field_simp [h12.ne']
    ring
  have hle := hf hx₁ hx₂ ⟨ht0, ht1⟩
  rw [hcomb] at hle
  have hneg : x₁ - x₂ = -(x₂ - x₁) := by ring
  rw [hneg, div_neg, neg_le_iff_add_nonneg]
  have hmul : f x - f x₂ ≤ (x₂ - x) / (x₂ - x₁) * φ (f x₁) (f x₂) := by linarith
  have hdiv : (f x - f x₂) / (x₂ - x) ≤ φ (f x₁) (f x₂) / (x₂ - x₁) := by
    rw [div_le_iff₀ hx2]
    have heq : φ (f x₁) (f x₂) / (x₂ - x₁) * (x₂ - x) =
        (x₂ - x) / (x₂ - x₁) * φ (f x₁) (f x₂) := by ring
    linarith
  have hsub : (f x₂ - f x) / (x₂ - x) = -((f x - f x₂) / (x₂ - x)) := by ring
  linarith

/-- Two-sided secant-slope criterion for $\varphi$-convexity: if `f` satisfies
`f x₁ ≤ f x₂ + φ (f x₁) (f x₂)` for all `x₁, x₂ ∈ I` together with the secant inequalities for
both `x₁ < x < x₂` and `x₂ < x < x₁`, then `f` is $\varphi$-convex on `I`. -/
theorem phiConvexOn_of_div_le_slope {φ : ℝ → ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (h1 : ∀ ⦃x y : ℝ⦄, x ∈ I → y ∈ I → f x ≤ f y + φ (f x) (f y))
    (h_lt : ∀ ⦃x₁ x x₂ : ℝ⦄, x₁ ∈ I → x₂ ∈ I → x₁ < x → x < x₂ →
      φ (f x₁) (f x₂) / (x₁ - x₂) ≤ (f x₂ - f x) / (x₂ - x))
    (h_gt : ∀ ⦃x₁ x x₂ : ℝ⦄, x₁ ∈ I → x₂ ∈ I → x₂ < x → x < x₁ →
      (f x₂ - f x) / (x₂ - x) ≤ φ (f x₁) (f x₂) / (x₁ - x₂)) :
    PhiConvexOn φ I f := by
  intro x y hx hy t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · simpa using h1 hx hy
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · set z := t * x + (1 - t) * y
    have hxz : x < z := by simp only [z]; nlinarith
    have hzy : z < y := by simp only [z]; nlinarith
    have hslope := h_lt hx hy hxz hzy
    have hyz_pos : 0 < y - z := sub_pos.mpr hzy
    have hyx_pos : 0 < y - x := sub_pos.mpr hxy
    have ht_eq : t = (y - z) / (y - x) := by
      simp only [z]
      field_simp [hyx_pos.ne']
      ring
    have hmul : φ (f x) (f y) / (x - y) * (y - z) ≤ f y - f z :=
      (le_div_iff₀ hyz_pos).mp hslope
    have hrew : φ (f x) (f y) / (x - y) * (y - z) = -(t * φ (f x) (f y)) := by
      rw [ht_eq]
      have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy.ne
      field_simp [hne, hyx_pos.ne']
      ring
    linarith
  · have hlin : t * x + (1 - t) * x = x := by ring
    rw [hlin]
    have h0 : 0 ≤ φ (f x) (f x) := by linarith [h1 hx hx]
    nlinarith
  · set z := t * x + (1 - t) * y
    have hyz : y < z := by simp only [z]; nlinarith
    have hzx : z < x := by simp only [z]; nlinarith
    have hslope := h_gt hx hy hyz hzx
    have hzy_neg : y - z < 0 := sub_neg.mpr hyz
    have hxy_pos : 0 < x - y := sub_pos.mpr hyx
    have ht_eq : t = (z - y) / (x - y) := by
      simp only [z]
      field_simp [hxy_pos.ne']
      ring
    have hmul : f y - f z ≥ φ (f x) (f y) / (x - y) * (y - z) := by
      have := mul_le_mul_of_nonpos_right hslope hzy_neg.le
      rwa [div_mul_cancel₀ _ hzy_neg.ne] at this
    have hrew : φ (f x) (f y) / (x - y) * (y - z) = -(t * φ (f x) (f y)) := by
      rw [ht_eq]
      field_simp [hxy_pos.ne']
      ring
    linarith

/-- First mean-value derivative inequality for $\varphi$-convex functions: if `f` is
$\varphi$-convex on `I`, continuous on `[x₁, x₂]`, differentiable on `(x₁, x₂)` with `x₁ < x₂`,
`x₁, x₂ ∈ I`, and `f x₁ ≠ f x₂`, then there exist `ξ, η ∈ (x₁, x₂)` such that
`f' ξ ≥ (φ (f x₁) (f x₂) / (f x₁ - f x₂)) * f' η`.

Note that `(φ (f x₁) (f x₂) / (f x₁ - f x₂)) * ((f x₂ - f x₁) / (x₂ - x₁)) =
φ (f x₁) (f x₂) / (x₁ - x₂)` identically because the two sign flips `(f x₂ - f x₁) = -(f x₁ - f x₂)`
and `(x₁ - x₂) = -(x₂ - x₁)` cancel. -/
theorem PhiConvexOn.exists_deriv_ge_mul_deriv {φ : ℝ → ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : PhiConvexOn φ I f) {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ I) (hx₂ : x₂ ∈ I) (h12 : x₁ < x₂)
    (hcont : ContinuousOn f (Icc x₁ x₂)) (hdiff : DifferentiableOn ℝ f (Ioo x₁ x₂))
    (hne : f x₁ ≠ f x₂) :
    ∃ ξ ∈ Ioo x₁ x₂, ∃ η ∈ Ioo x₁ x₂,
      deriv f ξ ≥ (φ (f x₁) (f x₂) / (f x₁ - f x₂)) * deriv f η := by
  set x := (x₁ + x₂) / 2
  have hx1 : x₁ < x := by simp only [x]; linarith
  have hx2 : x < x₂ := by simp only [x]; linarith
  have hslope := hf.div_le_slope hx₁ hx₂ hx1 hx2
  have hcont_sub : ContinuousOn f (Icc x x₂) :=
    hcont.mono (Icc_subset_Icc hx1.le le_rfl)
  have hdiff_sub : DifferentiableOn ℝ f (Ioo x x₂) :=
    hdiff.mono (Ioo_subset_Ioo hx1.le le_rfl)
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope f hx2 hcont_sub hdiff_sub
  obtain ⟨η, hη_mem, hη_eq⟩ := exists_deriv_eq_slope f h12 hcont hdiff
  refine ⟨ξ, ⟨hx1.trans hξ_mem.1, hξ_mem.2⟩, η, hη_mem, ?_⟩
  rw [hξ_eq, hη_eq]
  have hfd : f x₁ - f x₂ ≠ 0 := sub_ne_zero.mpr hne
  have hxd : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr h12.ne'
  have hxd' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr h12.ne
  have hident : (φ (f x₁) (f x₂) / (f x₁ - f x₂)) * ((f x₂ - f x₁) / (x₂ - x₁)) =
      φ (f x₁) (f x₂) / (x₁ - x₂) := by
    field_simp [hfd, hxd, hxd']
    ring
  rw [hident]
  exact hslope

/-- Two-step mean-value derivative inequality for $\varphi$-convex functions: since
`f x₁ - f x₂ ≤ φ (f x₁) (f x₂)` and `x₁ < x₂`, the scaled slope satisfies
`(φ (f x₁) (f x₂) / (f x₁ - f x₂)) * f' η = φ (f x₁) (f x₂) / (x₁ - x₂) ≤ (f x₁ - f x₂) / (x₁ - x₂)
= (f x₂ - f x₁) / (x₂ - x₁) = f' η` while staying bounded above by `f' ξ`. -/
theorem PhiConvexOn.exists_deriv_ge_mul_deriv_le_deriv {φ : ℝ → ℝ → ℝ} {I : Set ℝ}
    {f : ℝ → ℝ} (hf : PhiConvexOn φ I f) {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ I) (hx₂ : x₂ ∈ I)
    (h12 : x₁ < x₂) (hcont : ContinuousOn f (Icc x₁ x₂))
    (hdiff : DifferentiableOn ℝ f (Ioo x₁ x₂)) (hne : f x₁ ≠ f x₂) :
    ∃ ξ ∈ Ioo x₁ x₂, ∃ η ∈ Ioo x₁ x₂,
      deriv f ξ ≥ (φ (f x₁) (f x₂) / (f x₁ - f x₂)) * deriv f η ∧
      (φ (f x₁) (f x₂) / (f x₁ - f x₂)) * deriv f η ≤ deriv f η := by
  set x := (x₁ + x₂) / 2
  have hx1 : x₁ < x := by simp only [x]; linarith
  have hx2 : x < x₂ := by simp only [x]; linarith
  have hslope := hf.div_le_slope hx₁ hx₂ hx1 hx2
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope f hx2
    (hcont.mono (Icc_subset_Icc hx1.le le_rfl)) (hdiff.mono (Ioo_subset_Ioo hx1.le le_rfl))
  obtain ⟨η, hη_mem, hη_eq⟩ := exists_deriv_eq_slope f h12 hcont hdiff
  have hfd : f x₁ - f x₂ ≠ 0 := sub_ne_zero.mpr hne
  have hxd : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr h12.ne'
  have hxd' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr h12.ne
  have hident : (φ (f x₁) (f x₂) / (f x₁ - f x₂)) * ((f x₂ - f x₁) / (x₂ - x₁)) =
      φ (f x₁) (f x₂) / (x₁ - x₂) := by
    field_simp [hfd, hxd, hxd']
    ring
  refine ⟨ξ, ⟨hx1.trans hξ_mem.1, hξ_mem.2⟩, η, hη_mem, ?_, ?_⟩
  · rw [hξ_eq, hη_eq, hident]
    exact hslope
  · rw [hη_eq, hident]
    have hφ_ge : f x₁ - f x₂ ≤ φ (f x₁) (f x₂) := hf.sub_le_phi hx₁ hx₂
    have hneg : x₁ - x₂ < 0 := sub_neg.mpr h12
    have hdiv : φ (f x₁) (f x₂) / (x₁ - x₂) ≤ (f x₁ - f x₂) / (x₁ - x₂) := by
      rw [div_le_iff_of_neg hneg, div_mul_cancel₀ _ hneg.ne]
      exact hφ_ge
    have hrew : (f x₁ - f x₂) / (x₁ - x₂) = (f x₂ - f x₁) / (x₂ - x₁) := by
      field_simp [hxd, hxd']
      ring
    linarith

/-- Mean-value chain in the classical difference case `φ (f x₁) (f x₂) = f x₁ - f x₂`: both
`f' ξ ≥ (φ (f x₁) (f x₂) / (f x₁ - f x₂)) * f' η` and `(φ (f x₁) (f x₂) / (f x₁ - f x₂)) *
f' η ≥ f' η` hold. -/
theorem PhiConvexOn.exists_deriv_ge_mul_deriv_ge_deriv_of_eq {φ : ℝ → ℝ → ℝ} {I : Set ℝ}
    {f : ℝ → ℝ} (hf : PhiConvexOn φ I f) {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ I) (hx₂ : x₂ ∈ I)
    (h12 : x₁ < x₂) (hcont : ContinuousOn f (Icc x₁ x₂))
    (hdiff : DifferentiableOn ℝ f (Ioo x₁ x₂)) (hne : f x₁ ≠ f x₂)
    (heq : φ (f x₁) (f x₂) = f x₁ - f x₂) :
    ∃ ξ ∈ Ioo x₁ x₂, ∃ η ∈ Ioo x₁ x₂,
      deriv f ξ ≥ (φ (f x₁) (f x₂) / (f x₁ - f x₂)) * deriv f η ∧
      (φ (f x₁) (f x₂) / (f x₁ - f x₂)) * deriv f η ≥ deriv f η := by
  obtain ⟨ξ, hξ, η, hη, h1⟩ := hf.exists_deriv_ge_mul_deriv hx₁ hx₂ h12 hcont hdiff hne
  refine ⟨ξ, hξ, η, hη, h1, ?_⟩
  rw [heq, div_self (sub_ne_zero.mpr hne), one_mul]

/-- One-sided directional derivative bound for a differentiable $\varphi$-convex function:
if `f` is $\varphi$-convex on `I` and differentiable at `y ∈ I`, then for any `x ∈ I`,
`f' y * (x - y) ≤ φ (f x) (f y)`. -/
theorem PhiConvexOn.deriv_mul_sub_le {φ : ℝ → ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : PhiConvexOn φ I f) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I)
    (hdiff : DifferentiableAt ℝ f y) :
    deriv f y * (x - y) ≤ φ (f x) (f y) := by
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (t * x + (1 - t) * y)) (deriv f y * (x - y)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ t * x + (1 - t) * y) (x - y) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * x) (1 * x) 0 := (hasDerivAt_id (0 : ℝ)).mul_const x
      have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) * y) ((0 - 1) * y) 0 :=
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).mul_const y
      convert h1.add h2 using 1
      ring
    have h0 : (0 : ℝ) * x + (1 - 0) * y = y := by ring
    have hf0 : HasDerivAt f (deriv f y) ((0 : ℝ) * x + (1 - 0) * y) := by
      rw [h0]
      exact hdiff.hasDerivAt
    exact hf0.comp 0 hlin
  have htend : Tendsto (fun t : ℝ ↦ (f (t * x + (1 - t) * y) - f y) / t)
      (𝓝[>] 0) (𝓝 (deriv f y * (x - y))) := by
    have h := hcomp.tendsto_slope_zero_right
    simpa [slope_def_field, div_eq_inv_mul, zero_mul, sub_zero, one_mul] using h
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, (f (t * x + (1 - t) * y) - f y) / t ≤ φ (f x) (f y) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have h := hf hx hy ⟨ht.1.le, ht.2.le⟩
    exact (div_le_iff₀ ht.1).mpr (by linarith)
  exact le_of_tendsto htend hle

/-- Three-point intermediate derivative inequality: for a differentiable $\varphi$-convex function
`f` on `I` and `x, y, z ∈ I`, `f' y * (x - y) + f' z * (y - z) ≤ φ (f x) (f y) + φ (f y) (f z)`.
-/
theorem PhiConvexOn.deriv_mul_sub_add_deriv_mul_sub_le {φ : ℝ → ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : PhiConvexOn φ I f) {x y z : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I)
    (hy_diff : DifferentiableAt ℝ f y) (hz_diff : DifferentiableAt ℝ f z) :
    deriv f y * (x - y) + deriv f z * (y - z) ≤ φ (f x) (f y) + φ (f y) (f z) :=
  add_le_add (hf.deriv_mul_sub_le hx hy hy_diff) (hf.deriv_mul_sub_le hy hz hz_diff)

/-- Three-point derivative quotient inequality: for a differentiable $\varphi$-convex function
`f` on `I` and `x < y < z` in `I` with `0 ≤ f' y` and `0 ≤ f' z`, dividing by `x - z < 0` gives
`(φ (f x) (f y) + φ (f y) (f z)) / (x - z) ≤ f' y + f' z`. -/
theorem PhiConvexOn.div_le_deriv_add_deriv {φ : ℝ → ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : PhiConvexOn φ I f) {x y z : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I)
    (hxy : x < y) (hyz : y < z)
    (hy_diff : DifferentiableAt ℝ f y) (hz_diff : DifferentiableAt ℝ f z)
    (hdy : 0 ≤ deriv f y) (hdz : 0 ≤ deriv f z) :
    (φ (f x) (f y) + φ (f y) (f z)) / (x - z) ≤ deriv f y + deriv f z := by
  have hmid := hf.deriv_mul_sub_add_deriv_mul_sub_le hx hy hz hy_diff hz_diff
  have h1 : (x - z) * deriv f y ≤ (x - y) * deriv f y :=
    mul_le_mul_of_nonneg_right (by linarith) hdy
  have h2 : (x - z) * deriv f z ≤ (y - z) * deriv f z :=
    mul_le_mul_of_nonneg_right (by linarith) hdz
  have hprod : (x - z) * (deriv f y + deriv f z) ≤ φ (f x) (f y) + φ (f y) (f z) := by linarith
  have hxz : x - z < 0 := by linarith
  exact (div_le_iff_of_neg hxz).mpr (by linarith)

end Papers.arxiv_1706_05841

end
