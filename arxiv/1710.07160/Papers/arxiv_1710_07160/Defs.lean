module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo and Rosario Maggistro,
"Hybrid thermostatic approximations of junctions for some optimal control problems on networks",
arXiv:1710.07160 (v1), https://arxiv.org/abs/1710.07160. Original paper copyright (c) 2017 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Papers.arxiv_1710_07160.ViscosityComparison

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor

/-!
# Standing Assumptions, Controlled Trajectories, and Discounted Exit Value Functions

This module formalizes the foundational objects and single-branch trajectory/value theory of
Bagagiolo and Maggistro (`arXiv:1710.07160v3`) under standard Lean axioms:

1. **Standing assumptions, constancy extensions, and branch Hamiltonians**: bounded Lipschitz
   branch dynamics (`IsBranchDynamics`), junction controllability
   (`IsBranchControllable`), bounded uniformly continuous nonnegative running costs
   (`IsBranchCost`), half-line constancy extensions (`Papers.«arxiv-1710.07160».extendRight0`,
   `Papers.«arxiv-1710.07160».extendLeft0`), and branch Hamiltonians (`branchHamiltonian`)
   satisfying `IsRegularHamiltonian1D`.
2. **Global Carathéodory controlled trajectories on `[0, ∞)`**: measurable control shift and
   gluing combinators (`shiftControl`, `glueControl`) and coherent
   global Carathéodory trajectories (`branchTraj`) with continuity, integral
   characterization, uniqueness, Lipschitz and Grönwall bounds, semiflow, congruence, stationary,
   and spatial-reflection properties.
3. **Discounted costs, exit times, state-constraint, and single-branch exit-time value functions**:
   infinite-horizon discounted cost (`discountedCost`), finite/infinite-horizon exit
   cost functional (`exitCostFunctional`) with dynamic-programming time splitting,
   half-line first strict exit times (`firstExitIci`, `firstExitIic`)
   with Grönwall inward invariance, and half-line state-constraint and exit-time value functions
   (`stateConstraintValIci`, `stateConstraintValIic`,
   `exitValIci`, `exitValIic`).

## Main declarations

* `Papers.«arxiv-1710.07160».extendRight0`, `Papers.«arxiv-1710.07160».extendLeft0`,
  `IsBranchDynamics`, `IsBranchControllable`,
  `IsBranchCost`, `branchHamiltonian`,
  `isRegularHamiltonian1D_branchHamiltonian`
* `shiftControl`, `glueControl`,
  `isCaratheodoryLipschitzOn_control`, `branchTraj`
* `discountedCost`, `exitCostFunctional`,
  `firstExitIci`, `firstExitIic`,
  `firstExitIci_eq_top_of_forall_nonneg`
* `stateConstraintValIci`, `stateConstraintValIic`,
  `exitValIci`, `exitValIic`

## Source correspondence

* `\label{sect:2}`, `\label{eq:Lip}`, `\label{eq:Controllability}`, `\label{eq:systemjunction}`,
  `\label{eq:costfunctionaljunction}`, `\label{eq:LLip}`:
  `IsBranchDynamics`, `IsBranchControllable`,
  `IsBranchCost`, `branchTraj`, `discountedCost`.
* `\label{eq:[4]}`, `\label{eq:omega}`, `\label{th:sistemapprox}`, `\label{s1}`, `\label{sec:3}`,
  `\label{s2}`: `Papers.«arxiv-1710.07160».extendRight0`, `Papers.«arxiv-1710.07160».extendLeft0`,
  `branchHamiltonian`, `exitCostFunctional`,
  `firstExitIci`, `firstExitIic`,
  `stateConstraintValIci`, `stateConstraintValIic`,
  `exitValIci`, `exitValIic`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1710_07160

/-! ### Section 1: Standing Hypotheses, Constancy Extensions, and Branch Hamiltonians -/

section StandingAndHamiltonian

variable {A : Type*}

/-- Constancy extension of `[0, ∞) × A → ℝ` to `ℝ × A` clamping `x ≤ 0` to `0`. -/
def extendRight0 (g : ℝ → A → ℝ) (x : ℝ) (a : A) : ℝ := g (max x 0) a

theorem extendRight0_def (g : ℝ → A → ℝ) (x : ℝ) (a : A) :
    extendRight0 g x a = g (max x 0) a := by rw [extendRight0]

@[grind =]
theorem extendRight0_apply (g : ℝ → A → ℝ) (x : ℝ) (a : A) :
    extendRight0 g x a = g (max x 0) a := extendRight0_def g x a

@[simp, grind =]
theorem extendRight0_of_nonneg (g : ℝ → A → ℝ) {x : ℝ} (hx : 0 ≤ x) (a : A) :
    extendRight0 g x a = g x a := by rw [extendRight0_def, max_eq_left hx]

@[simp, grind =]
theorem extendRight0_of_nonpos (g : ℝ → A → ℝ) {x : ℝ} (hx : x ≤ 0) (a : A) :
    extendRight0 g x a = g 0 a := by rw [extendRight0_def, max_eq_right hx]

/-- Constancy extension of `(-∞, 0] × A → ℝ` to `ℝ × A` clamping `0 ≤ x` to `0`. -/
def extendLeft0 (g : ℝ → A → ℝ) (x : ℝ) (a : A) : ℝ := g (min x 0) a

theorem extendLeft0_def (g : ℝ → A → ℝ) (x : ℝ) (a : A) :
    extendLeft0 g x a = g (min x 0) a := by rw [extendLeft0]

@[grind =]
theorem extendLeft0_apply (g : ℝ → A → ℝ) (x : ℝ) (a : A) :
    extendLeft0 g x a = g (min x 0) a := extendLeft0_def g x a

@[simp, grind =]
theorem extendLeft0_of_nonpos (g : ℝ → A → ℝ) {x : ℝ} (hx : x ≤ 0) (a : A) :
    extendLeft0 g x a = g x a := by rw [extendLeft0_def, min_eq_left hx]

@[simp, grind =]
theorem extendLeft0_of_nonneg (g : ℝ → A → ℝ) {x : ℝ} (hx : 0 ≤ x) (a : A) :
    extendLeft0 g x a = g 0 a := by rw [extendLeft0_def, min_eq_right hx]

private lemma abs_max_zero_sub_le (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| := by
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy,
      abs_of_nonpos (by linarith)]; linarith
  · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx,
      abs_of_nonneg (by linarith)]; linarith
  · rw [max_eq_left hx, max_eq_left hy]

private lemma abs_min_zero_sub_le (x y : ℝ) : |min x 0 - min y 0| ≤ |x - y| := by
  have h := abs_max_zero_sub_le (-x) (-y)
  have hmx : min x 0 = -max (-x) 0 := by
    rcases le_total x 0 with hx | hx
    · rw [min_eq_left hx, max_eq_left (neg_nonneg.mpr hx), neg_neg]
    · rw [min_eq_right hx, max_eq_right (neg_nonpos.mpr hx), neg_zero]
  have hmy : min y 0 = -max (-y) 0 := by
    rcases le_total y 0 with hy | hy
    · rw [min_eq_left hy, max_eq_left (neg_nonneg.mpr hy), neg_neg]
    · rw [min_eq_right hy, max_eq_right (neg_nonpos.mpr hy), neg_zero]
  rw [hmx, hmy, show -max (-x) 0 - -max (-y) 0 = -(max (-x) 0 - max (-y) 0) by ring, abs_neg]
  exact h.trans_eq (by rw [show -x - -y = -(x - y) by ring, abs_neg])

/-- Standing branch-dynamics hypothesis: joint continuity on `ℝ × A`, uniform boundedness, and
global spatial Lipschitz continuity uniform in `a : A`. -/
def IsBranchDynamics [TopologicalSpace A] (f : ℝ → A → ℝ) : Prop :=
  Continuous (Function.uncurry f) ∧
    (∃ M > 0, ∀ x a, |f x a| ≤ M) ∧ (∃ L > 0, ∀ x y a, |f x a - f y a| ≤ L * |x - y|)

theorem isBranchDynamics_def [TopologicalSpace A] (f : ℝ → A → ℝ) :
    IsBranchDynamics f = (Continuous (Function.uncurry f) ∧
      (∃ M > 0, ∀ x a, |f x a| ≤ M) ∧ (∃ L > 0, ∀ x y a, |f x a - f y a| ≤ L * |x - y|)) := by
  rw [IsBranchDynamics]

@[grind =]
theorem isBranchDynamics_iff [TopologicalSpace A] {f : ℝ → A → ℝ} :
    IsBranchDynamics f ↔ Continuous (Function.uncurry f) ∧
      (∃ M > 0, ∀ x a, |f x a| ≤ M) ∧ (∃ L > 0, ∀ x y a, |f x a - f y a| ≤ L * |x - y|) := by
  rw [isBranchDynamics_def]

theorem IsBranchDynamics.continuous_uncurry [TopologicalSpace A] {f : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) : Continuous (Function.uncurry f) := hf.1

theorem IsBranchDynamics.continuous_right [TopologicalSpace A] {f : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) (x : ℝ) : Continuous (f x) :=
  hf.continuous_uncurry.comp (continuous_const.prodMk continuous_id)

theorem IsBranchDynamics.exists_bound [TopologicalSpace A] {f : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) : ∃ M > 0, ∀ x a, |f x a| ≤ M := hf.2.1

theorem IsBranchDynamics.exists_lipschitz [TopologicalSpace A] {f : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) : ∃ L > 0, ∀ x y a, |f x a - f y a| ≤ L * |x - y| := hf.2.2

/-- Canonical positive uniform bound extracted from `hf : IsBranchDynamics f`. -/
def IsBranchDynamics.bound [TopologicalSpace A] {f : ℝ → A → ℝ} (hf : IsBranchDynamics f) : ℝ :=
  hf.exists_bound.choose

theorem IsBranchDynamics.bound_def [TopologicalSpace A] {f : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) : hf.bound = hf.exists_bound.choose := by rw [IsBranchDynamics.bound]

theorem IsBranchDynamics.bound_pos [TopologicalSpace A] {f : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) : 0 < hf.bound := hf.exists_bound.choose_spec.1

theorem IsBranchDynamics.abs_le_bound [TopologicalSpace A] {f : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) (x : ℝ) (a : A) : |f x a| ≤ hf.bound :=
  hf.exists_bound.choose_spec.2 x a

/-- Canonical positive uniform Lipschitz constant extracted from `hf : IsBranchDynamics f`. -/
def IsBranchDynamics.lip [TopologicalSpace A] {f : ℝ → A → ℝ} (hf : IsBranchDynamics f) : ℝ :=
  hf.exists_lipschitz.choose

theorem IsBranchDynamics.lip_def [TopologicalSpace A] {f : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) : hf.lip = hf.exists_lipschitz.choose := by rw [IsBranchDynamics.lip]

theorem IsBranchDynamics.lip_pos [TopologicalSpace A] {f : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) : 0 < hf.lip := hf.exists_lipschitz.choose_spec.1

theorem IsBranchDynamics.abs_sub_le_lip [TopologicalSpace A] {f : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) (x y : ℝ) (a : A) : |f x a - f y a| ≤ hf.lip * |x - y| :=
  hf.exists_lipschitz.choose_spec.2 x y a

/-- Spatial reflection `(x, a) ↦ -f (-x) a` preserves `IsBranchDynamics`. -/
theorem IsBranchDynamics.reflect [TopologicalSpace A] {f : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) : IsBranchDynamics (fun x a ↦ -f (-x) a) := by
  rcases hf with ⟨hc, ⟨M, hM0, hM⟩, ⟨L, hL0, hL⟩⟩
  refine ⟨(hc.comp (continuous_fst.neg.prodMk continuous_snd)).neg,
    ⟨M, hM0, fun x a ↦ by simpa only [abs_neg] using hM (-x) a⟩,
    ⟨L, hL0, fun x y a ↦ ?_⟩⟩
  have h1 := hL (-x) (-y) a
  rw [show -x - -y = -(x - y) by ring, abs_neg] at h1
  simpa only [show -f (-x) a - -f (-y) a = -(f (-x) a - f (-y) a) by ring, abs_neg] using h1

/-- Right constancy extension `extendRight0` preserves `IsBranchDynamics`. -/
theorem IsBranchDynamics.extendRight0 [TopologicalSpace A] {f : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) : IsBranchDynamics (Papers.arxiv_1710_07160.extendRight0 f) := by
  rcases hf with ⟨hc, ⟨M, hM0, hM⟩, ⟨L, hL0, hL⟩⟩
  exact ⟨hc.comp ((continuous_fst.max continuous_const).prodMk continuous_snd),
    ⟨M, hM0, fun x a ↦ hM (max x 0) a⟩,
    ⟨L, hL0, fun x y a ↦ (hL (max x 0) (max y 0) a).trans
      (mul_le_mul_of_nonneg_left (abs_max_zero_sub_le x y) hL0.le)⟩⟩

/-- Left constancy extension `extendLeft0` preserves `IsBranchDynamics`. -/
theorem IsBranchDynamics.extendLeft0 [TopologicalSpace A] {f : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) : IsBranchDynamics (Papers.arxiv_1710_07160.extendLeft0 f) := by
  rcases hf with ⟨hc, ⟨M, hM0, hM⟩, ⟨L, hL0, hL⟩⟩
  exact ⟨hc.comp ((continuous_fst.min continuous_const).prodMk continuous_snd),
    ⟨M, hM0, fun x a ↦ hM (min x 0) a⟩,
    ⟨L, hL0, fun x y a ↦ (hL (min x 0) (min y 0) a).trans
      (mul_le_mul_of_nonneg_left (abs_min_zero_sub_le x y) hL0.le)⟩⟩

/-- Junction controllability at `0`: `∃ a_neg a_pos : A, f 0 a_neg < 0 ∧ 0 < f 0 a_pos`. -/
def IsBranchControllable (f : ℝ → A → ℝ) : Prop :=
  ∃ a_neg a_pos : A, f 0 a_neg < 0 ∧ 0 < f 0 a_pos

theorem isBranchControllable_def (f : ℝ → A → ℝ) :
    IsBranchControllable f = (∃ a_neg a_pos : A, f 0 a_neg < 0 ∧ 0 < f 0 a_pos) := by
  rw [IsBranchControllable]

@[grind =]
theorem isBranchControllable_iff {f : ℝ → A → ℝ} :
    IsBranchControllable f ↔ ∃ a_neg a_pos : A, f 0 a_neg < 0 ∧ 0 < f 0 a_pos := by
  rw [isBranchControllable_def]

theorem IsBranchControllable.nonempty {f : ℝ → A → ℝ} (hf : IsBranchControllable f) :
    Nonempty A := by rcases hf with ⟨a, _, _⟩; exact ⟨a⟩

theorem IsBranchControllable.reflect {f : ℝ → A → ℝ} (hf : IsBranchControllable f) :
    IsBranchControllable (fun x a ↦ -f (-x) a) := by
  rcases hf with ⟨a_neg, a_pos, hneg, hpos⟩
  exact ⟨a_pos, a_neg, by simpa using hpos, by simpa using hneg⟩

@[simp, grind =]
theorem isBranchControllable_extendRight0_iff {f : ℝ → A → ℝ} :
    IsBranchControllable (extendRight0 f) ↔ IsBranchControllable f := by
  simp [isBranchControllable_iff]

@[simp, grind =]
theorem isBranchControllable_extendLeft0_iff {f : ℝ → A → ℝ} :
    IsBranchControllable (extendLeft0 f) ↔ IsBranchControllable f := by
  simp [isBranchControllable_iff]

/-- Standing running-cost hypothesis: joint continuity, nonnegativity, uniform boundedness, and
spatial modulus of continuity uniform in `a : A`. -/
def IsBranchCost [TopologicalSpace A] (ℓ : ℝ → A → ℝ) : Prop :=
  Continuous (Function.uncurry ℓ) ∧ (∀ x a, 0 ≤ ℓ x a) ∧ (∃ M ≥ 0, ∀ x a, ℓ x a ≤ M) ∧
    ∃ ω : ℝ → ℝ, ContinuousOn ω (Set.Ici 0) ∧ MonotoneOn ω (Set.Ici 0) ∧ ω 0 = 0 ∧
      ∀ x y a, |ℓ x a - ℓ y a| ≤ ω |x - y|

theorem isBranchCost_def [TopologicalSpace A] (ℓ : ℝ → A → ℝ) :
    IsBranchCost ℓ = (Continuous (Function.uncurry ℓ) ∧ (∀ x a, 0 ≤ ℓ x a) ∧
      (∃ M ≥ 0, ∀ x a, ℓ x a ≤ M) ∧
      ∃ ω : ℝ → ℝ, ContinuousOn ω (Set.Ici 0) ∧ MonotoneOn ω (Set.Ici 0) ∧ ω 0 = 0 ∧
        ∀ x y a, |ℓ x a - ℓ y a| ≤ ω |x - y|) := by rw [IsBranchCost]

@[grind =]
theorem isBranchCost_iff [TopologicalSpace A] {ℓ : ℝ → A → ℝ} :
    IsBranchCost ℓ ↔ Continuous (Function.uncurry ℓ) ∧ (∀ x a, 0 ≤ ℓ x a) ∧
      (∃ M ≥ 0, ∀ x a, ℓ x a ≤ M) ∧
      ∃ ω : ℝ → ℝ, ContinuousOn ω (Set.Ici 0) ∧ MonotoneOn ω (Set.Ici 0) ∧ ω 0 = 0 ∧
        ∀ x y a, |ℓ x a - ℓ y a| ≤ ω |x - y| := by rw [isBranchCost_def]

theorem IsBranchCost.continuous_uncurry [TopologicalSpace A] {ℓ : ℝ → A → ℝ}
    (hℓ : IsBranchCost ℓ) : Continuous (Function.uncurry ℓ) := hℓ.1

theorem IsBranchCost.continuous_right [TopologicalSpace A] {ℓ : ℝ → A → ℝ}
    (hℓ : IsBranchCost ℓ) (x : ℝ) : Continuous (ℓ x) :=
  hℓ.continuous_uncurry.comp (continuous_const.prodMk continuous_id)

theorem IsBranchCost.nonneg [TopologicalSpace A] {ℓ : ℝ → A → ℝ}
    (hℓ : IsBranchCost ℓ) (x : ℝ) (a : A) : 0 ≤ ℓ x a := hℓ.2.1 x a

theorem IsBranchCost.exists_bound [TopologicalSpace A] {ℓ : ℝ → A → ℝ}
    (hℓ : IsBranchCost ℓ) : ∃ M ≥ 0, ∀ x a, ℓ x a ≤ M := hℓ.2.2.1

theorem IsBranchCost.exists_modulus [TopologicalSpace A] {ℓ : ℝ → A → ℝ}
    (hℓ : IsBranchCost ℓ) :
    ∃ ω : ℝ → ℝ, ContinuousOn ω (Set.Ici 0) ∧ MonotoneOn ω (Set.Ici 0) ∧ ω 0 = 0 ∧
      ∀ x y a, |ℓ x a - ℓ y a| ≤ ω |x - y| := hℓ.2.2.2

theorem IsBranchCost.reflect [TopologicalSpace A] {ℓ : ℝ → A → ℝ}
    (hℓ : IsBranchCost ℓ) : IsBranchCost (fun x a ↦ ℓ (-x) a) := by
  rcases hℓ with ⟨hc, hnn, ⟨M, hM0, hM⟩, ⟨ω, hωc, hωm, hω0, hω⟩⟩
  refine ⟨hc.comp (continuous_fst.neg.prodMk continuous_snd), fun x a ↦ hnn (-x) a,
    ⟨M, hM0, fun x a ↦ hM (-x) a⟩, ⟨ω, hωc, hωm, hω0, fun x y a ↦ ?_⟩⟩
  simpa only [show -x - -y = -(x - y) by ring, abs_neg] using hω (-x) (-y) a

theorem IsBranchCost.extendRight0 [TopologicalSpace A] {ℓ : ℝ → A → ℝ}
    (hℓ : IsBranchCost ℓ) : IsBranchCost (Papers.arxiv_1710_07160.extendRight0 ℓ) := by
  rcases hℓ with ⟨hc, hnn, ⟨M, hM0, hM⟩, ⟨ω, hωc, hωm, hω0, hω⟩⟩
  exact ⟨hc.comp ((continuous_fst.max continuous_const).prodMk continuous_snd),
    fun x a ↦ hnn (max x 0) a, ⟨M, hM0, fun x a ↦ hM (max x 0) a⟩,
    ⟨ω, hωc, hωm, hω0, fun x y a ↦ (hω (max x 0) (max y 0) a).trans
      (hωm (abs_nonneg _) (abs_nonneg _) (abs_max_zero_sub_le x y))⟩⟩

theorem IsBranchCost.extendLeft0 [TopologicalSpace A] {ℓ : ℝ → A → ℝ}
    (hℓ : IsBranchCost ℓ) : IsBranchCost (Papers.arxiv_1710_07160.extendLeft0 ℓ) := by
  rcases hℓ with ⟨hc, hnn, ⟨M, hM0, hM⟩, ⟨ω, hωc, hωm, hω0, hω⟩⟩
  exact ⟨hc.comp ((continuous_fst.min continuous_const).prodMk continuous_snd),
    fun x a ↦ hnn (min x 0) a, ⟨M, hM0, fun x a ↦ hM (min x 0) a⟩,
    ⟨ω, hωc, hωm, hω0, fun x y a ↦ (hω (min x 0) (min y 0) a).trans
      (hωm (abs_nonneg _) (abs_nonneg _) (abs_min_zero_sub_le x y))⟩⟩

/-- Stationary branch Hamiltonian `H(x, p) = sup_{a ∈ A} (-f(x, a) p - ℓ(x, a))`. -/
def branchHamiltonian (f ℓ : ℝ → A → ℝ) (x p : ℝ) : ℝ :=
  sSup (Set.range fun a : A ↦ -f x a * p - ℓ x a)

theorem branchHamiltonian_def (f ℓ : ℝ → A → ℝ) (x p : ℝ) :
    branchHamiltonian f ℓ x p = sSup (Set.range fun a : A ↦ -f x a * p - ℓ x a) := by
  rw [branchHamiltonian]

private lemma bddAbove_branchHamiltonian_range [TopologicalSpace A] {f ℓ : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ) (x p : ℝ) :
    BddAbove (Set.range fun a : A ↦ -f x a * p - ℓ x a) := by
  rcases hf.exists_bound with ⟨M, _, hM⟩
  refine ⟨M * |p|, ?_⟩
  rintro _ ⟨a, rfl⟩
  have h1 : -f x a * p ≤ |f x a| * |p| :=
    (le_abs_self _).trans_eq (by rw [abs_mul, abs_neg])
  linarith [mul_le_mul_of_nonneg_right (hM x a) (abs_nonneg p), hℓ.nonneg x a]

theorem le_branchHamiltonian [TopologicalSpace A] {f ℓ : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ) (x p : ℝ) (a : A) :
    -f x a * p - ℓ x a ≤ branchHamiltonian f ℓ x p :=
  le_csSup (bddAbove_branchHamiltonian_range hf hℓ x p) ⟨a, rfl⟩

theorem branchHamiltonian_le_iff [TopologicalSpace A] [Nonempty A] {f ℓ : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ) {x p C : ℝ} :
    branchHamiltonian f ℓ x p ≤ C ↔ ∀ a : A, -f x a * p - ℓ x a ≤ C := by
  rw [branchHamiltonian_def,
    csSup_le_iff (bddAbove_branchHamiltonian_range hf hℓ x p) (Set.range_nonempty _)]
  exact Set.forall_mem_range

/-- On a compact nonempty control space `A`, the supremum in `branchHamiltonian f ℓ x p` is
attained at some `a : A`. -/
theorem exists_eq_branchHamiltonian [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {f ℓ : ℝ → A → ℝ} (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ) (x p : ℝ) :
    ∃ a : A, -f x a * p - ℓ x a = branchHamiltonian f ℓ x p := by
  have hc : Continuous (fun a : A ↦ -f x a * p - ℓ x a) :=
    ((hf.continuous_right x).neg.mul continuous_const).sub (hℓ.continuous_right x)
  rcases isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn with ⟨a, _, hamax⟩
  exact ⟨a, le_antisymm (le_branchHamiltonian hf hℓ x p a)
    ((branchHamiltonian_le_iff hf hℓ).mpr fun b ↦ hamax (mem_univ b))⟩

theorem branchHamiltonian_reflect (f ℓ : ℝ → A → ℝ) (x p : ℝ) :
    branchHamiltonian (fun y a ↦ -f (-y) a) (fun y a ↦ ℓ (-y) a) x p =
      branchHamiltonian f ℓ (-x) (-p) := by
  simp only [branchHamiltonian_def]; congr 1; ext v; exact exists_congr fun a ↦ by ring_nf

theorem branchHamiltonian_extendRight0_of_nonpos (f ℓ : ℝ → A → ℝ) {x : ℝ} (hx : x ≤ 0) (p : ℝ) :
    branchHamiltonian (extendRight0 f) (extendRight0 ℓ) x p = branchHamiltonian f ℓ 0 p := by
  simp only [branchHamiltonian_def, extendRight0_of_nonpos _ hx]

theorem branchHamiltonian_extendRight0_of_nonneg (f ℓ : ℝ → A → ℝ) {x : ℝ} (hx : 0 ≤ x) (p : ℝ) :
    branchHamiltonian (extendRight0 f) (extendRight0 ℓ) x p = branchHamiltonian f ℓ x p := by
  simp only [branchHamiltonian_def, extendRight0_of_nonneg _ hx]

theorem branchHamiltonian_extendLeft0_of_nonneg (f ℓ : ℝ → A → ℝ) {x : ℝ} (hx : 0 ≤ x) (p : ℝ) :
    branchHamiltonian (extendLeft0 f) (extendLeft0 ℓ) x p = branchHamiltonian f ℓ 0 p := by
  simp only [branchHamiltonian_def, extendLeft0_of_nonneg _ hx]

theorem branchHamiltonian_extendLeft0_of_nonpos (f ℓ : ℝ → A → ℝ) {x : ℝ} (hx : x ≤ 0) (p : ℝ) :
    branchHamiltonian (extendLeft0 f) (extendLeft0 ℓ) x p = branchHamiltonian f ℓ x p := by
  simp only [branchHamiltonian_def, extendLeft0_of_nonpos _ hx]

private lemma hamiltonian_term_sub_le {f ℓ : ℝ → A → ℝ} {L M : ℝ} {ω : ℝ → ℝ}
    (hL : ∀ x y a, |f x a - f y a| ≤ L * |x - y|) (hM : ∀ x a, |f x a| ≤ M)
    (hω : ∀ x y a, |ℓ x a - ℓ y a| ≤ ω |x - y|) (x y p q : ℝ) (a : A) :
    |(-f x a * p - ℓ x a) - (-f y a * q - ℓ y a)| ≤
      L * |x - y| * |p| + M * |p - q| + ω |x - y| := by
  rw [show (-f x a * p - ℓ x a) - (-f y a * q - ℓ y a) =
    (-(f x a - f y a) * p + -f y a * (p - q)) - (ℓ x a - ℓ y a) by ring]
  have h1 : |-(f x a - f y a) * p| ≤ L * |x - y| * |p| := by
    rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right (hL x y a) (abs_nonneg p)
  have h2 : |-f y a * (p - q)| ≤ M * |p - q| := by
    rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right (hM y a) (abs_nonneg _)
  linarith [abs_sub (-(f x a - f y a) * p + -f y a * (p - q)) (ℓ x a - ℓ y a),
    abs_add_le (-(f x a - f y a) * p) (-f y a * (p - q)), hω x y a]

/-- Under `IsBranchDynamics f` and `IsBranchCost ℓ`, `branchHamiltonian f ℓ` satisfies
`IsRegularHamiltonian1D`. -/
theorem isRegularHamiltonian1D_branchHamiltonian [TopologicalSpace A] {f ℓ : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ) :
    IsRegularHamiltonian1D (branchHamiltonian f ℓ) := by
  rcases hf.exists_bound with ⟨M, hM0, hM⟩
  rcases hf.exists_lipschitz with ⟨L, hL0, hL⟩
  rcases hℓ.exists_modulus with ⟨ω, hωc, hωm, hω0, hω⟩
  refine isRegularHamiltonian1D_iff.mpr ⟨L, M, ω, hL0.le, hM0.le, hωc, hωm, hω0, fun x y p q ↦ ?_⟩
  have hω_nn : 0 ≤ ω |x - y| := hω0 ▸ hωm (le_refl 0) (abs_nonneg _) (abs_nonneg _)
  rcases isEmpty_or_nonempty A with hE | _
  · have hemp : ∀ z r, (Set.range fun a : A ↦ -f z a * r - ℓ z a) = ∅ := fun z r ↦
      Set.eq_empty_of_forall_notMem (by rintro _ ⟨a, _⟩; exact hE.false a)
    rw [branchHamiltonian_def, branchHamiltonian_def, hemp, hemp, Real.sSup_empty, sub_self,
      abs_zero]
    positivity
  · have hpt := hamiltonian_term_sub_le hL hM hω x y p q
    have hle1 : branchHamiltonian f ℓ y q ≤
        branchHamiltonian f ℓ x p + (L * |x - y| * |p| + M * |p - q| + ω |x - y|) :=
      (branchHamiltonian_le_iff hf hℓ).mpr fun a ↦ by
        linarith [(abs_le.mp (hpt a)).1, le_branchHamiltonian hf hℓ x p a]
    have hle2 : branchHamiltonian f ℓ x p ≤
        branchHamiltonian f ℓ y q + (L * |x - y| * |p| + M * |p - q| + ω |x - y|) :=
      (branchHamiltonian_le_iff hf hℓ).mpr fun a ↦ by
        linarith [(abs_le.mp (hpt a)).2, le_branchHamiltonian hf hℓ y q a]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end StandingAndHamiltonian

/-! ### Section 2: Global Carathéodory Controlled Trajectories on `[0, ∞)` -/

section ControlCombinators

variable {A : Type*}

/-- Time-shifted control `t ↦ α (T + t)`. -/
def shiftControl (T : ℝ) (α : ℝ → A) : ℝ → A := fun t ↦ α (T + t)

theorem shiftControl_def (T : ℝ) (α : ℝ → A) :
    shiftControl T α = fun t ↦ α (T + t) := by ext t; rw [shiftControl]

@[simp, grind =]
theorem shiftControl_apply (T : ℝ) (α : ℝ → A) (t : ℝ) :
    shiftControl T α t = α (T + t) := by rw [shiftControl]

@[simp]
theorem shiftControl_zero (α : ℝ → A) : shiftControl 0 α = α := by ext t; simp

@[simp]
theorem shiftControl_shiftControl (T₁ T₂ : ℝ) (α : ℝ → A) :
    shiftControl T₂ (shiftControl T₁ α) = shiftControl (T₁ + T₂) α := by
  ext t; simp [add_assoc]

theorem measurable_shiftControl [MeasurableSpace A] (T : ℝ) {α : ℝ → A} (hα : Measurable α) :
    Measurable (shiftControl T α) := hα.comp (measurable_const.add measurable_id)

/-- Piecewise concatenation of controls at time `T`: `α₁ t` for `t < T` and `α₂ (t - T)` for
`T ≤ t`. -/
def glueControl (T : ℝ) (α₁ α₂ : ℝ → A) : ℝ → A :=
  fun t ↦ if t < T then α₁ t else α₂ (t - T)

theorem glueControl_def (T : ℝ) (α₁ α₂ : ℝ → A) :
    glueControl T α₁ α₂ = fun t ↦ if t < T then α₁ t else α₂ (t - T) := by
  ext t; rw [glueControl]

@[grind =]
theorem glueControl_apply (T : ℝ) (α₁ α₂ : ℝ → A) (t : ℝ) :
    glueControl T α₁ α₂ t = if t < T then α₁ t else α₂ (t - T) := by rw [glueControl]

@[simp, grind =]
theorem glueControl_of_lt (T : ℝ) (α₁ α₂ : ℝ → A) {t : ℝ} (ht : t < T) :
    glueControl T α₁ α₂ t = α₁ t := by
  rw [glueControl_apply, ite_eq_left_iff.mpr fun h ↦ (h ht).elim]

@[simp, grind =]
theorem glueControl_of_ge (T : ℝ) (α₁ α₂ : ℝ → A) {t : ℝ} (ht : T ≤ t) :
    glueControl T α₁ α₂ t = α₂ (t - T) := by
  rw [glueControl_apply, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr ht h).elim]

theorem measurable_glueControl [MeasurableSpace A] (T : ℝ) {α₁ α₂ : ℝ → A}
    (hα₁ : Measurable α₁) (hα₂ : Measurable α₂) : Measurable (glueControl T α₁ α₂) :=
  Measurable.ite measurableSet_Iio hα₁ (hα₂.comp (measurable_id.sub measurable_const))

theorem shiftControl_glueControl_of_nonneg (T : ℝ) (α₁ α₂ : ℝ → A) {t : ℝ} (ht : 0 ≤ t) :
    shiftControl T (glueControl T α₁ α₂) t = α₂ t := by
  rw [shiftControl_apply, glueControl_of_ge _ _ _ (by linarith), add_sub_cancel_left]

end ControlCombinators

section BranchTrajectories

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]

/-- Under `IsBranchDynamics f` and `Measurable α`, `(t, x) ↦ f x (α t)` satisfies
`ODE.IsCaratheodoryLipschitzOn` on `[0, T]` (`0 ≤ T`). -/
theorem isCaratheodoryLipschitzOn_control {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {α : ℝ → A} (hα : Measurable α) {L : ℝ} (hL : ∀ x y a, |f x a - f y a| ≤ L * |x - y|)
    {T : ℝ} (hT : 0 ≤ T) :
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (α t)) 0 T (fun _ ↦ L) := by
  have hL0 : 0 ≤ L := by simpa using (abs_nonneg _).trans (hL 0 1 (α 0))
  have hmeas : ∀ x : ℝ, Measurable (fun t ↦ f x (α t)) := fun x ↦
    (hf.continuous_right x).measurable.comp hα
  rcases hf.exists_bound with ⟨M, _, hM⟩
  have hf0_int : IntegrableOn (fun t ↦ f 0 (α t)) (Icc 0 T) :=
    (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)).mono'
      (hmeas 0).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hM 0 (α t))
  exact (ODE.isCaratheodoryLipschitzOn_iff _ _ _ _).mpr
    ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne), Eventually.of_forall fun _ ↦ hL0,
      fun x ↦ (hmeas x).aestronglyMeasurable, hf0_int,
      Eventually.of_forall fun t x y ↦ by simpa only [Real.norm_eq_abs] using hL x y (α t)⟩

/-- Coherent global Carathéodory trajectory of `y'(t) = f(y(t), α(t))` on `[0, ∞)` with `y(0) = x₀`
(constant `x₀` on `(-∞, 0]`). -/
def branchTraj (f : ℝ → A → ℝ) (hf : IsBranchDynamics f) (α : ℝ → A) (hα : Measurable α)
    (x₀ : ℝ) (t : ℝ) : ℝ :=
  (isCaratheodoryLipschitzOn_control hf hα hf.abs_sub_le_lip
    (T := (⌊max t 0⌋₊ : ℝ) + 1) (by positivity)).forwardSol x₀ (max t 0)

theorem branchTraj_def (f : ℝ → A → ℝ) (hf : IsBranchDynamics f) (α : ℝ → A) (hα : Measurable α)
    (x₀ t : ℝ) :
    branchTraj f hf α hα x₀ t =
      (isCaratheodoryLipschitzOn_control hf hα hf.abs_sub_le_lip
        (T := (⌊max t 0⌋₊ : ℝ) + 1) (by positivity)).forwardSol x₀ (max t 0) := by
  rw [branchTraj]

private lemma forwardSol_control_congr_T {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {α : ℝ → A} (hα : Measurable α) (x₀ : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (h12 : T₁ ≤ T₂) :
    EqOn ((isCaratheodoryLipschitzOn_control hf hα hf.abs_sub_le_lip hT₂).forwardSol x₀)
      ((isCaratheodoryLipschitzOn_control hf hα hf.abs_sub_le_lip hT₁).forwardSol x₀)
      (Icc 0 T₁) := by
  set c₁ := isCaratheodoryLipschitzOn_control hf hα hf.abs_sub_le_lip hT₁
  set c₂ := isCaratheodoryLipschitzOn_control hf hα hf.abs_sub_le_lip hT₂
  exact c₁.eqOn_forwardSol_of_eq_add_intervalIntegral
    ((c₂.continuousOn_forwardSol x₀).mono (Icc_subset_Icc_right h12))
    (fun t ht ↦ c₂.forwardSol_eq_add_intervalIntegral x₀ t ⟨ht.1, ht.2.trans h12⟩)

private lemma branchTraj_eqOn_forwardSol {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {α : ℝ → A} (hα : Measurable α) (x₀ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    EqOn (branchTraj f hf α hα x₀)
      ((isCaratheodoryLipschitzOn_control hf hα hf.abs_sub_le_lip hT).forwardSol x₀)
      (Icc 0 T) := by
  intro t ht
  have ht_max : max t 0 = t := max_eq_left ht.1
  have hT₁ : 0 ≤ (⌊max t 0⌋₊ : ℝ) + 1 := by positivity
  have hT_sup : 0 ≤ max T ((⌊max t 0⌋₊ : ℝ) + 1) := hT.trans (le_max_left _ _)
  have ht_T₁ : t ∈ Icc 0 ((⌊max t 0⌋₊ : ℝ) + 1) :=
    ⟨ht.1, le_of_lt (ht_max.symm ▸ Nat.lt_floor_add_one (max t 0))⟩
  have h1 := forwardSol_control_congr_T hf hα x₀ hT₁ hT_sup (le_max_right _ _) ht_T₁
  have h2 := forwardSol_control_congr_T hf hα x₀ hT hT_sup (le_max_left _ _) ht
  rw [branchTraj_def]
  exact (congrArg ((isCaratheodoryLipschitzOn_control hf hα hf.abs_sub_le_lip hT₁).forwardSol x₀)
    ht_max).trans (h1.symm.trans h2)

theorem branchTraj_of_nonpos {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {α : ℝ → A} (hα : Measurable α) (x₀ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    branchTraj f hf α hα x₀ t = x₀ := by
  simp only [branchTraj_def, max_eq_right ht, ODE.IsCaratheodoryLipschitzOn.forwardSol_initial]

@[simp, grind =]
theorem branchTraj_zero {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {α : ℝ → A} (hα : Measurable α) (x₀ : ℝ) :
    branchTraj f hf α hα x₀ 0 = x₀ := branchTraj_of_nonpos hf hα x₀ le_rfl

/-- Global continuity of `branchTraj f hf α hα x₀` on `ℝ`. -/
theorem continuous_branchTraj {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {α : ℝ → A} (hα : Measurable α) (x₀ : ℝ) :
    Continuous (branchTraj f hf α hα x₀) := by
  rw [continuous_iff_continuousAt]; intro t₀
  set T : ℝ := max t₀ 0 + 1
  have hT : 0 ≤ T := by positivity
  have hc_neg : ContinuousOn (branchTraj f hf α hα x₀) (Iic 0) :=
    continuousOn_const.congr fun t ht ↦ branchTraj_of_nonpos hf hα x₀ ht
  have hc_pos : ContinuousOn (branchTraj f hf α hα x₀) (Icc 0 T) :=
    ((isCaratheodoryLipschitzOn_control hf hα hf.abs_sub_le_lip hT).continuousOn_forwardSol
      x₀).congr (branchTraj_eqOn_forwardSol hf hα x₀ hT)
  have hc_union := hc_neg.union_of_isClosed hc_pos isClosed_Iic isClosed_Icc
  have hunion_eq : Iic 0 ∪ Icc 0 T = Iic T := by
    ext t; simp only [mem_union, mem_Iic, mem_Icc]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.trans hT) And.right,
      fun h ↦ (le_total t 0).imp id fun h0 ↦ ⟨h0, h⟩⟩
  rw [hunion_eq] at hc_union
  exact hc_union.continuousAt (Iic_mem_nhds (by linarith [le_max_left t₀ 0]))

theorem continuousOn_branchTraj {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {α : ℝ → A} (hα : Measurable α) (x₀ : ℝ) :
    ContinuousOn (branchTraj f hf α hα x₀) (Ici 0) :=
  (continuous_branchTraj hf hα x₀).continuousOn

private lemma intervalIntegrable_control_comp {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {α : ℝ → A} (hα : Measurable α) {y : ℝ → ℝ} (hy : ContinuousOn y (Ici 0))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    IntervalIntegrable (fun s ↦ f (y s) (α s)) volume t₁ t₂ := by
  set T := max t₁ t₂
  have hT : 0 ≤ T := le_trans ht₁ (le_max_left _ _)
  have hint := (isCaratheodoryLipschitzOn_control hf hα hf.abs_sub_le_lip hT).integrableOn_comp
    (hy.mono Icc_subset_Ici_self)
  exact (hint.mono_set
    (uIcc_subset_Icc ⟨ht₁, le_max_left _ _⟩ ⟨ht₂, le_max_right _ _⟩)).intervalIntegrable

/-- Integral equation satisfied by `branchTraj` for all `t ≥ 0`. -/
theorem branchTraj_eq_add_intervalIntegral {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {α : ℝ → A} (hα : Measurable α) (x₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    branchTraj f hf α hα x₀ t =
      x₀ + ∫ s in (0 : ℝ)..t, f (branchTraj f hf α hα x₀ s) (α s) := by
  have heq := branchTraj_eqOn_forwardSol hf hα x₀ ht
  rw [heq ⟨ht, le_rfl⟩, (isCaratheodoryLipschitzOn_control hf hα hf.abs_sub_le_lip
    ht).forwardSol_eq_add_intervalIntegral x₀ t ⟨ht, le_rfl⟩]
  congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [heq (uIcc_of_le ht ▸ hs)]

theorem eqOn_branchTraj_Icc_of_eq_add_intervalIntegral {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {α : ℝ → A} (hα : Measurable α) {x₀ T : ℝ} (hT : 0 ≤ T) {y : ℝ → ℝ}
    (hy : ContinuousOn y (Icc 0 T))
    (hsol : ∀ t ∈ Icc 0 T, y t = x₀ + ∫ s in (0 : ℝ)..t, f (y s) (α s)) :
    EqOn y (branchTraj f hf α hα x₀) (Icc 0 T) :=
  ((isCaratheodoryLipschitzOn_control hf hα hf.abs_sub_le_lip
    hT).eqOn_forwardSol_of_eq_add_intervalIntegral hy hsol).trans
    (branchTraj_eqOn_forwardSol hf hα x₀ hT).symm

/-- Uniqueness of continuous Carathéodory integral solutions on `[0, ∞)`. -/
theorem eq_branchTraj_of_eq_add_intervalIntegral {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {α : ℝ → A} (hα : Measurable α) {x₀ : ℝ} {y : ℝ → ℝ} (hy : ContinuousOn y (Ici 0))
    (hsol : ∀ r ≥ 0, y r = x₀ + ∫ s in (0 : ℝ)..r, f (y s) (α s)) :
    ∀ t ≥ 0, y t = branchTraj f hf α hα x₀ t := fun _t ht ↦
  eqOn_branchTraj_Icc_of_eq_add_intervalIntegral hf hα ht (hy.mono Icc_subset_Ici_self)
    (fun s hs ↦ hsol s hs.1) ⟨ht, le_rfl⟩

/-- Time-Lipschitz bound `|y(t₁) - y(t₂)| ≤ M * |t₁ - t₂|` on `[0, ∞)` when `|f x a| ≤ M`. -/
theorem abs_branchTraj_sub_le {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {α : ℝ → A} (hα : Measurable α) (x₀ : ℝ) {M : ℝ} (hM : ∀ x a, |f x a| ≤ M)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    |branchTraj f hf α hα x₀ t₁ - branchTraj f hf α hα x₀ t₂| ≤ M * |t₁ - t₂| := by
  let y := branchTraj f hf α hα x₀
  have hle_ord : ∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → r₁ ≤ r₂ → |y r₂ - y r₁| ≤ M * (r₂ - r₁) := by
    intro r₁ r₂ hr₁ hr₁₂
    have hr₂ : 0 ≤ r₂ := hr₁.trans hr₁₂
    have hi₁ := intervalIntegrable_control_comp hf hα (continuousOn_branchTraj hf hα x₀) le_rfl hr₁
    have hi₁₂ := intervalIntegrable_control_comp hf hα (continuousOn_branchTraj hf hα x₀) hr₁ hr₂
    have hdiff : y r₂ - y r₁ = ∫ s in r₁..r₂, f (y s) (α s) := by
      have h1 := branchTraj_eq_add_intervalIntegral hf hα x₀ hr₁
      have h2 := branchTraj_eq_add_intervalIntegral hf hα x₀ hr₂
      have hadj := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₁₂
      change y r₁ = _ at h1; change y r₂ = _ at h2; linarith
    rw [hdiff, ← Real.norm_eq_abs]
    calc ‖∫ s in r₁..r₂, f (y s) (α s)‖
        ≤ ∫ _ in r₁..r₂, M :=
          intervalIntegral.norm_integral_le_of_norm_le hr₁₂
            (Eventually.of_forall fun s _ ↦ by rw [Real.norm_eq_abs]; exact hM (y s) (α s))
            intervalIntegrable_const
      _ = M * (r₂ - r₁) := by simp [mul_comm]
  rcases le_total t₂ t₁ with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact hle_ord ht₂ h
  · rw [abs_sub_comm, abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr h)]; exact hle_ord ht₁ h

/-- Initial-state Grönwall sensitivity bound `|y₁(t) - y₂(t)| ≤ |x₁ - x₂| * exp (L * t)`. -/
theorem abs_branchTraj_sub_branchTraj_le {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {α : ℝ → A} (hα : Measurable α) {L : ℝ} (hL : ∀ x y a, |f x a - f y a| ≤ L * |x - y|)
    (x₁ x₂ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |branchTraj f hf α hα x₁ t - branchTraj f hf α hα x₂ t| ≤
      |x₁ - x₂| * Real.exp (L * t) := by
  have hcL := isCaratheodoryLipschitzOn_control hf hα hL ht
  let y₁ := branchTraj f hf α hα x₁
  let y₂ := branchTraj f hf α hα x₂
  have hy₁_c : ContinuousOn y₁ (Icc 0 t) := (continuous_branchTraj hf hα x₁).continuousOn
  have hy₂_c : ContinuousOn y₂ (Icc 0 t) := (continuous_branchTraj hf hα x₂).continuousOn
  have hb := ODE.norm_sub_le_of_eq_add_intervalIntegral
    (f₁ := fun s x ↦ f x (α s)) (f₂ := fun s x ↦ f x (α s)) hcL hy₁_c hy₂_c
    (hcL.integrableOn_comp hy₂_c)
    (fun r hr ↦ by
      change branchTraj f hf α hα x₁ r = branchTraj f hf α hα x₁ 0 + _
      rw [branchTraj_zero]; exact branchTraj_eq_add_intervalIntegral hf hα x₁ hr.1)
    (fun r hr ↦ by
      change branchTraj f hf α hα x₂ r = branchTraj f hf α hα x₂ 0 + _
      rw [branchTraj_zero]; exact branchTraj_eq_add_intervalIntegral hf hα x₂ hr.1)
    t ⟨ht, le_rfl⟩
  simpa only [y₁, y₂, branchTraj_zero, sub_self, norm_zero, intervalIntegral.integral_zero,
    add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t L,
    Real.norm_eq_abs] using hb

/-- Semiflow property of `branchTraj` under `shiftControl T α` (`0 ≤ T`, `0 ≤ t`). -/
theorem branchTraj_add {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {α : ℝ → A} (hα : Measurable α) (x₀ : ℝ) {T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) :
    branchTraj f hf α hα x₀ (T + t) =
      branchTraj f hf (shiftControl T α) (measurable_shiftControl T hα)
        (branchTraj f hf α hα x₀ T) t := by
  let y := branchTraj f hf α hα x₀
  let z : ℝ → ℝ := fun r ↦ y (T + r)
  have hz_cont : ContinuousOn z (Icc 0 t) :=
    ((continuous_branchTraj hf hα x₀).comp (continuous_const.add continuous_id)).continuousOn
  refine eqOn_branchTraj_Icc_of_eq_add_intervalIntegral hf (measurable_shiftControl T hα) ht
    hz_cont (fun r hr ↦ ?_) ⟨ht, le_rfl⟩
  have hTr : 0 ≤ T + r := add_nonneg hT hr.1
  have hi₁ := intervalIntegrable_control_comp hf hα (continuousOn_branchTraj hf hα x₀) le_rfl hT
  have hi₂ := intervalIntegrable_control_comp hf hα (continuousOn_branchTraj hf hα x₀) hT hTr
  have h1 := branchTraj_eq_add_intervalIntegral hf hα x₀ hT
  have h2 := branchTraj_eq_add_intervalIntegral hf hα x₀ hTr
  have hadj := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
  have hshift : (∫ u in (0 : ℝ)..r, f (z u) (shiftControl T α u)) =
      ∫ s in T..(T + r), f (y s) (α s) := by
    simpa only [z, shiftControl_apply, add_zero] using
      intervalIntegral.integral_comp_add_left (fun s ↦ f (y s) (α s)) T (a := 0) (b := r)
  change y (T + r) = y T + _
  rw [hshift]; change y T = _ at h1; change y (T + r) = _ at h2; linarith

/-- Trajectory congruence on `[0, T]` when two measurable controls agree on `[0, T)`. -/
theorem branchTraj_congr_Ico {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {α₁ α₂ : ℝ → A} (hα₁ : Measurable α₁) (hα₂ : Measurable α₂) (x₀ : ℝ)
    {T : ℝ} (hT : 0 ≤ T) (hcongr : ∀ s ∈ Ico 0 T, α₁ s = α₂ s) :
    ∀ t ∈ Icc 0 T, branchTraj f hf α₁ hα₁ x₀ t = branchTraj f hf α₂ hα₂ x₀ t := by
  refine eqOn_branchTraj_Icc_of_eq_add_intervalIntegral hf hα₂ hT
    (continuous_branchTraj hf hα₁ x₀).continuousOn fun t ht ↦ ?_
  rw [branchTraj_eq_add_intervalIntegral hf hα₁ x₀ ht.1]
  congr 1
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ T := by simp [ae_iff]
  refine intervalIntegral.integral_congr_ae (hne.mono fun s hsT hst ↦ ?_)
  rw [uIoc_of_le ht.1] at hst
  rw [hcongr s ⟨hst.1.le, lt_of_le_of_ne (hst.2.trans ht.2) hsT⟩]

/-- Trajectory congruence on `[0, T]` when two measurable controls agree on `[0, T]`. -/
theorem branchTraj_congr {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {α₁ α₂ : ℝ → A} (hα₁ : Measurable α₁) (hα₂ : Measurable α₂) (x₀ : ℝ)
    {T : ℝ} (hT : 0 ≤ T) (hcongr : ∀ s ∈ Icc 0 T, α₁ s = α₂ s) :
    ∀ t ∈ Icc 0 T, branchTraj f hf α₁ hα₁ x₀ t = branchTraj f hf α₂ hα₂ x₀ t :=
  branchTraj_congr_Ico hf hα₁ hα₂ x₀ hT fun s hs ↦ hcongr s (Ico_subset_Icc_self hs)

/-- Shifting by `0` leaves `branchTraj` unchanged. -/
theorem branchTraj_shiftControl_zero {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {α : ℝ → A} (hα : Measurable α) (x₀ : ℝ) :
    branchTraj f hf (shiftControl 0 α) (measurable_shiftControl 0 hα) x₀ =
      branchTraj f hf α hα x₀ := by
  ext t; rcases le_total t 0 with ht | ht
  · rw [branchTraj_of_nonpos hf _ x₀ ht, branchTraj_of_nonpos hf _ x₀ ht]
  · exact branchTraj_congr hf _ hα x₀ ht (fun s _ ↦ by simp) t ⟨ht, le_rfl⟩

theorem branchTraj_glueControl_of_le {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {α₁ α₂ : ℝ → A} (hα₁ : Measurable α₁) (hα₂ : Measurable α₂) (x₀ : ℝ)
    {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    branchTraj f hf (glueControl T α₁ α₂) (measurable_glueControl T hα₁ hα₂) x₀ t =
      branchTraj f hf α₁ hα₁ x₀ t :=
  branchTraj_congr_Ico hf (measurable_glueControl T hα₁ hα₂) hα₁ x₀ (ht0.trans htT)
    (fun _ hs ↦ glueControl_of_lt T α₁ α₂ hs.2) t ⟨ht0, htT⟩

theorem branchTraj_glueControl_of_ge {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {α₁ α₂ : ℝ → A} (hα₁ : Measurable α₁) (hα₂ : Measurable α₂) (x₀ : ℝ)
    {T t : ℝ} (hT : 0 ≤ T) (htT : T ≤ t) :
    branchTraj f hf (glueControl T α₁ α₂) (measurable_glueControl T hα₁ hα₂) x₀ t =
      branchTraj f hf α₂ hα₂ (branchTraj f hf α₁ hα₁ x₀ T) (t - T) := by
  have hsub : 0 ≤ t - T := sub_nonneg.mpr htT
  conv_lhs => rw [show t = T + (t - T) by ring]
  rw [branchTraj_add hf (measurable_glueControl T hα₁ hα₂) x₀ hT hsub,
    branchTraj_glueControl_of_le hf hα₁ hα₂ x₀ hT le_rfl]
  exact branchTraj_congr hf (measurable_shiftControl T (measurable_glueControl T hα₁ hα₂)) hα₂ _
    hsub (fun s hs ↦ shiftControl_glueControl_of_nonneg T α₁ α₂ hs.1) (t - T) ⟨hsub, le_rfl⟩

/-- Equilibrium stationarity: if `f x₀ a = 0`, constant control `a` holds `branchTraj` at `x₀`. -/
theorem branchTraj_const_of_zero {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {x₀ : ℝ} {a : A} (h0 : f x₀ a = 0) {t : ℝ} (ht : 0 ≤ t) :
    branchTraj f hf (fun _ ↦ a) measurable_const x₀ t = x₀ :=
  (eq_branchTraj_of_eq_add_intervalIntegral hf measurable_const continuousOn_const
    (fun _ _ ↦ by simp [h0]) t ht).symm

/-- Spatial reflection compatibility of `branchTraj`. -/
theorem branchTraj_reflect {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {α : ℝ → A} (hα : Measurable α) (x₀ t : ℝ) :
    branchTraj (fun x a ↦ -f (-x) a) hf.reflect α hα (-x₀) t =
      -branchTraj f hf α hα x₀ t := by
  rcases le_total t 0 with ht | ht
  · rw [branchTraj_of_nonpos hf.reflect hα (-x₀) ht, branchTraj_of_nonpos hf hα x₀ ht]
  · symm
    refine eq_branchTraj_of_eq_add_intervalIntegral (y := fun r ↦ -branchTraj f hf α hα x₀ r)
      hf.reflect hα (continuousOn_branchTraj hf hα x₀).neg (fun r hr ↦ ?_) t ht
    rw [branchTraj_eq_add_intervalIntegral hf hα x₀ hr, neg_add, ← intervalIntegral.integral_neg]
    congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by simp

end BranchTrajectories

/-! ### Section 3: Discounted Cost, Exit Times, State-Constraint & Exit-Time Value Functions -/

section DiscountedAndExitCosts

/-- Infinite-horizon exponentially discounted cost `∫_{(0, ∞)} e^{-λ t} c(t) dt`. -/
def discountedCost (lam : ℝ) (c : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * c t

theorem discountedCost_def (lam : ℝ) (c : ℝ → ℝ) :
    discountedCost lam c = ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * c t := by
  rw [discountedCost]

private lemma measurePreserving_add_left_Ioi (T : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ T + s) (volume.restrict (Ioi 0)) (volume.restrict (Ioi T)) := by
  have hpre : (fun s : ℝ ↦ T + s) ⁻¹' Ioi T = Ioi (0 : ℝ) := by ext s; simp
  have hmp := (measurePreserving_add_left (volume : Measure ℝ) T).restrict_preimage
    (s := Ioi T) measurableSet_Ioi
  rwa [hpre] at hmp

private lemma setIntegral_Ioi_add_left (T : ℝ) (g : ℝ → ℝ) :
    (∫ t in Ioi T, g t) = ∫ s in Ioi (0 : ℝ), g (T + s) :=
  ((measurePreserving_add_left_Ioi T).integral_comp
    (Homeomorph.addLeft T).isClosedEmbedding.measurableEmbedding g).symm

/-- Integrability of `t ↦ exp (-lam * t) * c t` on `(0, ∞)` for bounded measurable `c`
(`0 < lam`). -/
theorem integrableOn_exp_neg_mul_of_bdd {lam M : ℝ} {c : ℝ → ℝ}
    (hlam : 0 < lam) (hc : AEStronglyMeasurable c (volume.restrict (Ioi 0)))
    (hM : ∀ t > 0, |c t| ≤ M) :
    IntegrableOn (fun t ↦ Real.exp (-lam * t) * c t) (Ioi 0) := by
  have hexp : IntegrableOn (fun t ↦ Real.exp (-lam * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0
  refine (hexp.mul_const M).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hc)
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hM t ht) (Real.exp_nonneg _)

theorem discountedCost_nonneg {lam : ℝ} {c : ℝ → ℝ} (hc : ∀ t > 0, 0 ≤ c t) :
    0 ≤ discountedCost lam c := by
  rw [discountedCost_def]
  exact setIntegral_nonneg measurableSet_Ioi fun t ht ↦ mul_nonneg (Real.exp_nonneg _) (hc t ht)

@[simp]
theorem discountedCost_const {lam : ℝ} (hlam : 0 < lam) (C : ℝ) :
    discountedCost lam (fun _ ↦ C) = C / lam := by
  rw [discountedCost_def, MeasureTheory.integral_mul_const,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0]
  simp only [mul_zero, Real.exp_zero]; field_simp

theorem abs_discountedCost_le_div {lam M : ℝ} {c : ℝ → ℝ} (hlam : 0 < lam)
    (hc : AEStronglyMeasurable c (volume.restrict (Ioi 0))) (hM : ∀ t > 0, |c t| ≤ M) :
    |discountedCost lam c| ≤ M / lam := by
  have hexp : IntegrableOn (fun t ↦ Real.exp (-lam * t) * M) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).mul_const M
  rw [discountedCost_def, ← Real.norm_eq_abs]
  calc ‖∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * c t‖
      ≤ ∫ t in Ioi (0 : ℝ), ‖Real.exp (-lam * t) * c t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * M := by
        refine setIntegral_mono_on (integrableOn_exp_neg_mul_of_bdd hlam hc hM).norm hexp
          measurableSet_Ioi fun t ht ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hM t ht) (Real.exp_nonneg _)
    _ = M / lam := by rw [← discountedCost_def, discountedCost_const hlam M]

/-- Dynamic-programming splitting of `discountedCost` at any finite horizon `T ≥ 0`. -/
theorem discountedCost_split {lam T : ℝ} {c : ℝ → ℝ} (hT : 0 ≤ T)
    (hint : IntegrableOn (fun t ↦ Real.exp (-lam * t) * c t) (Ioi 0)) :
    discountedCost lam c =
      (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * c t) +
        Real.exp (-lam * T) * discountedCost lam (fun s ↦ c (T + s)) := by
  have hunion : Ioc (0 : ℝ) T ∪ Ioi T = Ioi 0 := Ioc_union_Ioi_eq_Ioi hT
  rw [discountedCost_def, ← hunion,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self)
      (hint.mono_set (Ioi_subset_Ioi hT)),
    ← intervalIntegral.integral_of_le hT, setIntegral_Ioi_add_left T]
  congr 1
  have hfactor : (fun s : ℝ ↦ Real.exp (-lam * (T + s)) * c (T + s)) =
      fun s ↦ Real.exp (-lam * T) * (Real.exp (-lam * s) * c (T + s)) := by
    ext s; rw [show -lam * (T + s) = -lam * T + -lam * s by ring, Real.exp_add]; ring
  rw [hfactor, MeasureTheory.integral_const_mul, ← discountedCost_def]

/-- Discounted exit-time cost functional: `discountedCost lam c` if `τ = ⊤`, and
`(∫ t in 0..T, exp (-lam * t) * c t) + exp (-lam * T) * g` if `τ = (T : ℝ)`. -/
def exitCostFunctional (lam : ℝ) (c : ℝ → ℝ) (g : ℝ) : WithTop ℝ → ℝ
  | ⊤ => discountedCost lam c
  | (T : ℝ) => (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * c t) + Real.exp (-lam * T) * g

theorem exitCostFunctional_def (lam : ℝ) (c : ℝ → ℝ) (g : ℝ) (τ : WithTop ℝ) :
    exitCostFunctional lam c g τ =
      match τ with
      | ⊤ => discountedCost lam c
      | (T : ℝ) => (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * c t) + Real.exp (-lam * T) * g := by
  cases τ <;> rfl

@[simp, grind =]
theorem exitCostFunctional_top (lam : ℝ) (c : ℝ → ℝ) (g : ℝ) :
    exitCostFunctional lam c g ⊤ = discountedCost lam c := by
  rw [exitCostFunctional_def]

@[simp, grind =]
theorem exitCostFunctional_coe (lam : ℝ) (c : ℝ → ℝ) (g T : ℝ) :
    exitCostFunctional lam c g (T : WithTop ℝ) =
      (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * c t) + Real.exp (-lam * T) * g := by
  rw [exitCostFunctional_def]

theorem exitCostFunctional_nonneg {lam g : ℝ} {c : ℝ → ℝ} {τ : WithTop ℝ}
    (hc : ∀ t ≥ 0, 0 ≤ c t) (hg : 0 ≤ g) (hτ : ((0 : ℝ) : WithTop ℝ) ≤ τ) :
    0 ≤ exitCostFunctional lam c g τ := by
  cases τ with
  | top => exact discountedCost_nonneg fun t ht ↦ hc t ht.le
  | coe T =>
    have hT : 0 ≤ T := WithTop.coe_le_coe.mp hτ
    rw [exitCostFunctional_coe]
    exact add_nonneg (intervalIntegral.integral_nonneg hT fun t ht ↦
      mul_nonneg (Real.exp_nonneg _) (hc t ht.1)) (mul_nonneg (Real.exp_nonneg _) hg)

theorem abs_exitCostFunctional_le {lam M g : ℝ} {c : ℝ → ℝ} {τ : WithTop ℝ}
    (hlam : 0 < lam) (hc : Measurable c) (hM : ∀ t ≥ 0, |c t| ≤ M)
    (hτ : ((0 : ℝ) : WithTop ℝ) ≤ τ) :
    |exitCostFunctional lam c g τ| ≤ M / lam + |g| := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 le_rfl)
  cases τ with
  | top =>
    rw [exitCostFunctional_top]
    linarith [abs_discountedCost_le_div hlam hc.aestronglyMeasurable (fun t ht ↦ hM t ht.le),
      abs_nonneg g]
  | coe T =>
    have hT : 0 ≤ T := WithTop.coe_le_coe.mp hτ
    rw [exitCostFunctional_coe]
    have hexp_i : IntegrableOn (fun t ↦ Real.exp (-lam * t) * M) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).mul_const M
    have hexp_iv : IntervalIntegrable (fun t ↦ Real.exp (-lam * t) * M) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (hexp_i.mono_set Ioc_subset_Ioi_self)
    have hint1 : ‖∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * c t‖ ≤ M / lam := by
      calc ‖∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * c t‖
          ≤ ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * M :=
            intervalIntegral.norm_integral_le_of_norm_le hT
              (Eventually.of_forall fun t ht ↦ by
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
                exact mul_le_mul_of_nonneg_left (hM t ht.1.le) (Real.exp_nonneg _)) hexp_iv
        _ = ∫ t in Ioc (0 : ℝ) T, Real.exp (-lam * t) * M := intervalIntegral.integral_of_le hT
        _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * M :=
            setIntegral_mono_set hexp_i
              (Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_nonneg _) hM0)
              Ioc_subset_Ioi_self.eventuallySubset
        _ = M / lam := by rw [← discountedCost_def, discountedCost_const hlam M]
    have h2 : |Real.exp (-lam * T) * g| ≤ |g| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (abs_nonneg g) (Real.exp_le_one_iff.mpr (by nlinarith))
    rw [Real.norm_eq_abs] at hint1
    exact (abs_add_le _ _).trans (add_le_add hint1 h2)

/-- Finite-time dynamic-programming splitting identity for `exitCostFunctional` at `s ≥ 0`. -/
theorem exitCostFunctional_add {lam s g : ℝ} {c : ℝ → ℝ} {τ' : WithTop ℝ}
    (hs : 0 ≤ s) (hτ' : ((0 : ℝ) : WithTop ℝ) ≤ τ')
    (hint : IntegrableOn (fun t ↦ Real.exp (-lam * t) * c t) (Ioi 0)) :
    exitCostFunctional lam c g ((s : WithTop ℝ) + τ') =
      (∫ t in (0 : ℝ)..s, Real.exp (-lam * t) * c t) +
        Real.exp (-lam * s) * exitCostFunctional lam (fun t ↦ c (s + t)) g τ' := by
  cases τ' with
  | top =>
    rw [WithTop.add_top, exitCostFunctional_top, exitCostFunctional_top]
    exact discountedCost_split hs hint
  | coe T' =>
    have hT' : 0 ≤ T' := WithTop.coe_le_coe.mp hτ'
    rw [← WithTop.coe_add, exitCostFunctional_coe, exitCostFunctional_coe]
    have hi₁ : IntervalIntegrable (fun t ↦ Real.exp (-lam * t) * c t) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mpr (hint.mono_set Ioc_subset_Ioi_self)
    have hi₂ : IntervalIntegrable (fun t ↦ Real.exp (-lam * t) * c t) volume s (s + T') :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
        (hint.mono_set fun t ht ↦ lt_of_le_of_lt hs ht.1)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
    have hshift : (∫ t in s..(s + T'), Real.exp (-lam * t) * c t) =
        Real.exp (-lam * s) * ∫ u in (0 : ℝ)..T', Real.exp (-lam * u) * c (s + u) := by
      have hcomp := (intervalIntegral.integral_comp_add_left
        (fun t ↦ Real.exp (-lam * t) * c t) s (a := 0) (b := T')).symm
      rw [add_zero] at hcomp
      rw [hcomp, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [show -lam * (s + u) = -lam * s + -lam * u by ring, Real.exp_add]; ring
    have hexp_g : Real.exp (-lam * (s + T')) * g =
        Real.exp (-lam * s) * (Real.exp (-lam * T') * g) := by
      rw [show -lam * (s + T') = -lam * s + -lam * T' by ring, Real.exp_add]; ring
    rw [hshift, hexp_g]; ring

end DiscountedAndExitCosts

section ExitTimesAndValueFunctions

/-- First strict exit time `inf {t ≥ 0 | y(t) < a}` of `y` from `[a, ∞)`. -/
def firstExitIci (a : ℝ) (y : ℝ → ℝ) : WithTop ℝ :=
  sInf ((fun t : ℝ ↦ (t : WithTop ℝ)) '' {t : ℝ | 0 ≤ t ∧ y t < a})

theorem firstExitIci_def (a : ℝ) (y : ℝ → ℝ) :
    firstExitIci a y = sInf ((fun t : ℝ ↦ (t : WithTop ℝ)) '' {t : ℝ | 0 ≤ t ∧ y t < a}) := by
  rw [firstExitIci]

/-- First strict exit time `inf {t ≥ 0 | b < y(t)}` of `y` from `(-∞, b]`. -/
def firstExitIic (b : ℝ) (y : ℝ → ℝ) : WithTop ℝ :=
  sInf ((fun t : ℝ ↦ (t : WithTop ℝ)) '' {t : ℝ | 0 ≤ t ∧ b < y t})

theorem firstExitIic_def (b : ℝ) (y : ℝ → ℝ) :
    firstExitIic b y = sInf ((fun t : ℝ ↦ (t : WithTop ℝ)) '' {t : ℝ | 0 ≤ t ∧ b < y t}) := by
  rw [firstExitIic]

private lemma isGLB_firstExitIci (a : ℝ) (y : ℝ → ℝ) :
    IsGLB ((fun t : ℝ ↦ (t : WithTop ℝ)) '' {t : ℝ | 0 ≤ t ∧ y t < a}) (firstExitIci a y) := by
  rw [firstExitIci_def]
  exact WithTop.isGLB_sInf'
    ⟨((0 : ℝ) : WithTop ℝ), by rintro _ ⟨t, ht, rfl⟩; exact WithTop.coe_le_coe.mpr ht.1⟩

theorem zero_le_firstExitIci (a : ℝ) (y : ℝ → ℝ) : ((0 : ℝ) : WithTop ℝ) ≤ firstExitIci a y :=
  (isGLB_firstExitIci a y).2 (by rintro _ ⟨t, ht, rfl⟩; exact WithTop.coe_le_coe.mpr ht.1)

theorem firstExitIic_eq_reflect (b : ℝ) (y : ℝ → ℝ) :
    firstExitIic b y = firstExitIci (-b) (fun t ↦ -y t) := by
  rw [firstExitIic_def, firstExitIci_def]
  congr 2; ext t; exact and_congr_right fun _ ↦ neg_lt_neg_iff.symm

theorem zero_le_firstExitIic (b : ℝ) (y : ℝ → ℝ) : ((0 : ℝ) : WithTop ℝ) ≤ firstExitIic b y := by
  rw [firstExitIic_eq_reflect]; exact zero_le_firstExitIci _ _

@[simp, grind =]
theorem firstExitIci_eq_top_iff {a : ℝ} {y : ℝ → ℝ} :
    firstExitIci a y = ⊤ ↔ ∀ t ≥ 0, a ≤ y t := by
  constructor
  · intro htop t ht
    by_contra! hlt
    have hle : firstExitIci a y ≤ (t : WithTop ℝ) :=
      (isGLB_firstExitIci a y).1 ⟨t, ⟨ht, hlt⟩, rfl⟩
    rw [htop] at hle
    exact WithTop.coe_ne_top (WithTop.top_le_iff.mp hle)
  · intro hall
    have hemp : ((fun t : ℝ ↦ (t : WithTop ℝ)) '' {t : ℝ | 0 ≤ t ∧ y t < a}) = ∅ :=
      Set.eq_empty_of_forall_notMem (by rintro _ ⟨t, ⟨ht, hlt⟩, _⟩; linarith [hall t ht])
    rw [firstExitIci_def, hemp, WithTop.sInf_empty]

@[simp, grind =]
theorem firstExitIic_eq_top_iff {b : ℝ} {y : ℝ → ℝ} :
    firstExitIic b y = ⊤ ↔ ∀ t ≥ 0, y t ≤ b := by
  rw [firstExitIic_eq_reflect, firstExitIci_eq_top_iff]
  exact forall₂_congr fun _ _ ↦ neg_le_neg_iff

/-- Exact lower-bound characterization
`(s : WithTop ℝ) ≤ firstExitIci a y ↔ ∀ r ∈ [0, s), a ≤ y r`. -/
theorem coe_le_firstExitIci_iff_Ico {a s : ℝ} {y : ℝ → ℝ} :
    (s : WithTop ℝ) ≤ firstExitIci a y ↔ ∀ r ∈ Ico 0 s, a ≤ y r := by
  constructor
  · intro h r hr
    by_contra! hlt
    have hsr := WithTop.coe_le_coe.mp
      (h.trans ((isGLB_firstExitIci a y).1 ⟨r, ⟨hr.1, hlt⟩, rfl⟩))
    linarith [hr.2]
  · intro h
    refine (isGLB_firstExitIci a y).2 ?_
    rintro _ ⟨t, ⟨ht, hlt⟩, rfl⟩
    rw [WithTop.coe_le_coe]
    by_contra! hts; linarith [h t ⟨ht, hts⟩]

theorem coe_le_firstExitIic_iff_Ico {b s : ℝ} {y : ℝ → ℝ} :
    (s : WithTop ℝ) ≤ firstExitIic b y ↔ ∀ r ∈ Ico 0 s, y r ≤ b := by
  rw [firstExitIic_eq_reflect, coe_le_firstExitIci_iff_Ico]
  exact forall₂_congr fun _ _ ↦ neg_le_neg_iff

/-- Lower-bound characterization `(s : WithTop ℝ) ≤ firstExitIci a y ↔ ∀ r ∈ [0, s], a ≤ y r` for
continuous `y` with `a ≤ y 0`. -/
theorem coe_le_firstExitIci_iff {a s : ℝ} {y : ℝ → ℝ}
    (hs : 0 ≤ s) (hy0 : a ≤ y 0) (hy : ContinuousOn y (Icc 0 s)) :
    (s : WithTop ℝ) ≤ firstExitIci a y ↔ ∀ r ∈ Icc 0 s, a ≤ y r := by
  rw [coe_le_firstExitIci_iff_Ico]
  refine ⟨fun h r hr ↦ ?_, fun h r hr ↦ h r (Ico_subset_Icc_self hr)⟩
  rcases eq_or_lt_of_le hr.2 with hr_eq | hlt
  · subst hr_eq
    rcases eq_or_lt_of_le hr.1 with hr0 | hr_pos
    · simpa [← hr0] using hy0
    · by_contra! hyr
      rcases Metric.continuousOn_iff.mp hy r ⟨hr.1, le_rfl⟩ (a - y r) (by linarith) with
        ⟨δ, hδ, hball⟩
      set r' := max 0 (r - δ / 2)
      have hr'_mem : r' ∈ Ico 0 r := ⟨le_max_left _ _, max_lt hr_pos (by linarith)⟩
      have hd : dist r' r < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr'_mem.2)]
        linarith [le_max_right 0 (r - δ / 2)]
      have hy_lt := hball r' (Ico_subset_Icc_self hr'_mem) hd
      rw [Real.dist_eq] at hy_lt
      linarith [h r' hr'_mem, (abs_lt.mp hy_lt).2]
  · exact h r ⟨hr.1, hlt⟩

/-- Properties of a finite first exit time `firstExitIci a y = (T : ℝ)` for continuous `y` starting
at `y 0 ≥ a`: `0 ≤ T`, `y T = a`, and `y t ≥ a` on `[0, T]`. -/
theorem firstExitIci_eq_coe_props {a T : ℝ} {y : ℝ → ℝ}
    (hy : ContinuousOn y (Ici 0)) (hy0 : a ≤ y 0)
    (hT : firstExitIci a y = (T : WithTop ℝ)) :
    0 ≤ T ∧ y T = a ∧ ∀ t ∈ Icc 0 T, a ≤ y t := by
  have hT0 : 0 ≤ T := WithTop.coe_le_coe.mp (hT ▸ zero_le_firstExitIci a y)
  have hall : ∀ t ∈ Icc 0 T, a ≤ y t :=
    (coe_le_firstExitIci_iff hT0 hy0 (hy.mono Icc_subset_Ici_self)).mp hT.symm.le
  refine ⟨hT0, le_antisymm ?_ (hall T ⟨hT0, le_rfl⟩), hall⟩
  by_contra! hgt
  rcases Metric.continuousOn_iff.mp hy T hT0 (y T - a) (by linarith) with ⟨δ, hδ, hball⟩
  have hlt : firstExitIci a y < ((T + δ : ℝ) : WithTop ℝ) := by
    rw [hT, WithTop.coe_lt_coe]; linarith
  rcases (isGLB_firstExitIci a y).exists_between hlt with ⟨_, ⟨⟨t, ⟨ht0, hyt⟩, rfl⟩, hTt, htδ⟩⟩
  have hTt' : T ≤ t := WithTop.coe_le_coe.mp (hT ▸ hTt)
  have htδ' : t < T + δ := WithTop.coe_lt_coe.mp htδ
  have hd : dist t T < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hTt')]; linarith
  have hy_close := hball t ht0 hd
  rw [Real.dist_eq] at hy_close
  linarith [(abs_lt.mp hy_close).1]

theorem firstExitIic_eq_coe_props {b T : ℝ} {y : ℝ → ℝ}
    (hy : ContinuousOn y (Ici 0)) (hy0 : y 0 ≤ b)
    (hT : firstExitIic b y = (T : WithTop ℝ)) :
    0 ≤ T ∧ y T = b ∧ ∀ t ∈ Icc 0 T, y t ≤ b := by
  rw [firstExitIic_eq_reflect] at hT
  rcases firstExitIci_eq_coe_props (y := fun t ↦ -y t) hy.neg (neg_le_neg hy0) hT with
    ⟨hT0, hJT, hall⟩
  exact ⟨hT0, neg_inj.mp hJT, fun t ht ↦ neg_le_neg_iff.mp (hall t ht)⟩

/-- Time-shift renewal identity for `firstExitIci` when `0 ≤ s` and
`(s : WithTop ℝ) ≤ firstExitIci a y`. -/
theorem firstExitIci_eq_add_of_le {a s : ℝ} {y : ℝ → ℝ}
    (hs : 0 ≤ s) (hle : (s : WithTop ℝ) ≤ firstExitIci a y) :
    firstExitIci a y = (s : WithTop ℝ) + firstExitIci a (fun t ↦ y (s + t)) := by
  have hno : ∀ r ∈ Ico 0 s, a ≤ y r := coe_le_firstExitIci_iff_Ico.mp hle
  let S₁ := {t : ℝ | 0 ≤ t ∧ y t < a}
  let S₂ := {u : ℝ | 0 ≤ u ∧ y (s + u) < a}
  have hset : S₁ = (fun u ↦ s + u) '' S₂ := by
    ext t; constructor
    · rintro ⟨ht0, hlt⟩
      have hst : s ≤ t := by by_contra! hts; linarith [hno t ⟨ht0, hts⟩]
      exact ⟨t - s, ⟨sub_nonneg.mpr hst, by rwa [add_sub_cancel]⟩, add_sub_cancel s t⟩
    · rintro ⟨u, ⟨hu0, hlt⟩, rfl⟩
      exact ⟨add_nonneg hs hu0, hlt⟩
  by_cases hne : S₂.Nonempty
  · have hne₁ : S₁.Nonempty := hset ▸ hne.image _
    have hb₂ : BddBelow S₂ := ⟨0, fun _ h ↦ h.1⟩
    have hb₁ : BddBelow S₁ := ⟨0, fun _ h ↦ h.1⟩
    rw [firstExitIci_def, firstExitIci_def, ← WithTop.coe_sInf' hne₁ hb₁,
      ← WithTop.coe_sInf' hne hb₂, ← WithTop.coe_add]
    congr 1; rw [hset]
    refine le_antisymm ?_ ?_
    · refine le_add_of_sub_left_le (le_csInf hne fun u hu ↦ ?_)
      have hmem : s + u ∈ (fun v ↦ s + v) '' S₂ := ⟨u, hu, rfl⟩
      linarith [csInf_le (hset ▸ hb₁) hmem]
    · refine le_csInf (hset ▸ hne₁) ?_
      rintro _ ⟨u, hu, rfl⟩
      linarith [csInf_le hb₂ hu]
  · have hemp₂ : S₂ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hemp₁ : S₁ = ∅ := by rw [hset, hemp₂, image_empty]
    change sInf ((fun t : ℝ ↦ (t : WithTop ℝ)) '' S₁) =
      (s : WithTop ℝ) + sInf ((fun u : ℝ ↦ (u : WithTop ℝ)) '' S₂)
    rw [hemp₁, hemp₂, image_empty, WithTop.sInf_empty, WithTop.add_top]

/-- Time-shift renewal identity for `firstExitIic` when `0 ≤ s` and
`(s : WithTop ℝ) ≤ firstExitIic b y`. -/
theorem firstExitIic_eq_add_of_le {b s : ℝ} {y : ℝ → ℝ}
    (hs : 0 ≤ s) (hle : (s : WithTop ℝ) ≤ firstExitIic b y) :
    firstExitIic b y = (s : WithTop ℝ) + firstExitIic b (fun t ↦ y (s + t)) := by
  rw [firstExitIic_eq_reflect] at hle ⊢
  rw [firstExitIci_eq_add_of_le hs hle, firstExitIic_eq_reflect]

theorem div_le_firstExitIci_of_lipschitz {a M : ℝ} {y : ℝ → ℝ}
    (hM : 0 < M) (hlip : ∀ t ≥ 0, |y t - y 0| ≤ M * t) :
    (((y 0 - a) / M : ℝ) : WithTop ℝ) ≤ firstExitIci a y := by
  rw [coe_le_firstExitIci_iff_Ico]; intro r ⟨hr0, hr_lt⟩
  have hMr : M * r < y 0 - a := by rwa [lt_div_iff₀ hM, mul_comm] at hr_lt
  linarith [(abs_le.mp (hlip r hr0)).1]

theorem div_le_firstExitIic_of_lipschitz {b M : ℝ} {y : ℝ → ℝ}
    (hM : 0 < M) (hlip : ∀ t ≥ 0, |y t - y 0| ≤ M * t) :
    (((b - y 0) / M : ℝ) : WithTop ℝ) ≤ firstExitIic b y := by
  rw [firstExitIic_eq_reflect]
  have h := div_le_firstExitIci_of_lipschitz (a := -b) (y := fun t ↦ -y t) hM fun t ht ↦ by
    simpa only [show -y t - -y 0 = -(y t - y 0) by ring, abs_neg] using hlip t ht
  simpa only [sub_neg_eq_add, show -y 0 + b = b - y 0 by ring] using h

section ControlledExitAndValues

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]

/-- Control-wise inward invariance on `[a, ∞)`: if `a ≤ x₀` and `0 ≤ f a (α s)` for `s ≥ 0`, then
`firstExitIci a (branchTraj f hf α hα x₀) = ⊤`. -/
theorem firstExitIci_eq_top_of_nonneg_control {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {α : ℝ → A} (hα : Measurable α) {a x₀ : ℝ} (hfa : ∀ s ≥ 0, 0 ≤ f a (α s)) (hx₀ : a ≤ x₀) :
    firstExitIci a (branchTraj f hf α hα x₀) = ⊤ := by
  let y := branchTraj f hf α hα x₀
  rw [firstExitIci_eq_top_iff]; intro T hT
  by_contra! hyT
  let S := Icc 0 T ∩ y ⁻¹' Ici a
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hT⟩, by simpa [y] using hx₀⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_Ici.preimage (continuous_branchTraj hf hα x₀))
  have hS_bdd : BddAbove S := ⟨T, fun _ h ↦ h.1.2⟩
  set t₀ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
  have ht₀_lt_T : t₀ < T := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ by
    have : a ≤ y T := heq ▸ ht₀_mem.2; linarith
  have hy_le_on : ∀ s ∈ Icc t₀ T, y s ≤ a := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · by_contra! hyt₀
      rcases Metric.continuousOn_iff.mp (continuousOn_branchTraj hf hα x₀) t₀ ht₀_mem.1.1
        (y t₀ - a) (by linarith) with ⟨δ, hδ, hball⟩
      set s' := min T (t₀ + δ / 2)
      have hs'_gt : t₀ < s' := lt_min ht₀_lt_T (by linarith)
      have hd : dist s' t₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs'_gt)]
        linarith [min_le_right T (t₀ + δ / 2)]
      have hcl := hball s' (ht₀_mem.1.1.trans hs'_gt.le) hd
      rw [Real.dist_eq] at hcl
      have hs'_mem : s' ∈ S := ⟨⟨ht₀_mem.1.1.trans hs'_gt.le, min_le_left _ _⟩, by
        change a ≤ y s'
        have hy_diff : -(y t₀ - a) < y s' - y t₀ := (abs_lt.mp hcl).1
        linarith⟩
      linarith [le_csSup hS_bdd hs'_mem]
    · by_contra! hge
      have hs_mem : s ∈ S := ⟨⟨ht₀_mem.1.1.trans hs.1, hs.2⟩, hge.le⟩
      linarith [le_csSup hS_bdd hs_mem]
  rcases hf.exists_lipschitz with ⟨L, hL0, hL⟩
  let u : ℝ → ℝ := fun r ↦ a - y r
  have hu_cont : ContinuousOn u (Icc t₀ T) :=
    (continuous_const.sub (continuous_branchTraj hf hα x₀)).continuousOn
  have hgr : ∀ r ∈ Icc t₀ T, u r ≤ 0 + ∫ s in t₀..r, (fun _ ↦ L) s * u s := by
    intro r hr
    have hr0 : 0 ≤ r := ht₀_mem.1.1.trans hr.1
    have hi₁ := intervalIntegrable_control_comp hf hα (continuousOn_branchTraj hf hα x₀)
      le_rfl ht₀_mem.1.1
    have hi₂ := intervalIntegrable_control_comp hf hα (continuousOn_branchTraj hf hα x₀)
      ht₀_mem.1.1 hr0
    have hdiff : y r - y t₀ = ∫ s in t₀..r, f (y s) (α s) := by
      have h1 := branchTraj_eq_add_intervalIntegral hf hα x₀ ht₀_mem.1.1
      have h2 := branchTraj_eq_add_intervalIntegral hf hα x₀ hr0
      have hadj := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
      change y t₀ = _ at h1; change y r = _ at h2; linarith
    have ht₀_ge : a ≤ y t₀ := ht₀_mem.2
    have hle1 : u r ≤ ∫ s in t₀..r, -f (y s) (α s) := by
      rw [intervalIntegral.integral_neg]; dsimp only [u]; linarith
    have hlu_i : IntervalIntegrable (fun s ↦ (fun _ ↦ L) s * u s) volume t₀ r :=
      ((hu_cont.mono (Icc_subset_Icc_right hr.2)).const_mul L).intervalIntegrable_of_Icc hr.1
    have hpt : ∀ s ∈ Icc t₀ r, -f (y s) (α s) ≤ (fun _ ↦ L) s * u s := fun s hs ↦ by
      have hs0 : 0 ≤ s := ht₀_mem.1.1.trans hs.1
      have hys_le : y s ≤ a := hy_le_on s ⟨hs.1, hs.2.trans hr.2⟩
      have hlip := hL a (y s) (α s)
      rw [abs_of_nonneg (sub_nonneg.mpr hys_le)] at hlip
      dsimp only [u]
      linarith [hfa s hs0, le_abs_self (f a (α s) - f (y s) (α s))]
    rw [zero_add]
    exact hle1.trans (intervalIntegral.integral_mono_on hr.1 hi₂.neg hlu_i hpt)
  have hle0 := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (Eventually.of_forall fun _ ↦ hL0.le)
    hgr T ⟨ht₀_lt_T.le, le_rfl⟩
  rw [zero_mul] at hle0
  dsimp only [u, y] at hle0; linarith

/-- Uniform inward invariance on `[a, ∞)`: if `∀ u : A, 0 ≤ f a u` and `a ≤ x₀`, then for every
measurable control `α`, `firstExitIci a (branchTraj f hf α hα x₀) = ⊤`. -/
theorem firstExitIci_eq_top_of_forall_nonneg {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {a x₀ : ℝ} (hfa : ∀ u : A, 0 ≤ f a u) (hx₀ : a ≤ x₀)
    (α : ℝ → A) (hα : Measurable α) :
    firstExitIci a (branchTraj f hf α hα x₀) = ⊤ :=
  firstExitIci_eq_top_of_nonneg_control hf hα (fun s _ ↦ hfa (α s)) hx₀

theorem firstExitIic_eq_top_of_forall_nonpos {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {b x₀ : ℝ} (hfb : ∀ u : A, f b u ≤ 0) (hx₀ : x₀ ≤ b)
    (α : ℝ → A) (hα : Measurable α) :
    firstExitIic b (branchTraj f hf α hα x₀) = ⊤ := by
  have h := firstExitIci_eq_top_of_forall_nonneg hf.reflect (a := -b) (x₀ := -x₀)
    (fun u ↦ by simpa using hfb u) (neg_le_neg hx₀) α hα
  rw [firstExitIic_eq_reflect]
  convert h using 2; ext t; exact (branchTraj_reflect hf hα x₀ t).symm

/-- Infinite-horizon state-constraint value function on `[a, ∞)`. -/
def stateConstraintValIci (lam : ℝ) (f ℓ : ℝ → A → ℝ) (hf : IsBranchDynamics f)
    (a x₀ : ℝ) : ℝ :=
  sInf {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
    (∀ t ≥ 0, a ≤ branchTraj f hf α hα x₀ t) ∧
      J = discountedCost lam (fun t ↦ ℓ (branchTraj f hf α hα x₀ t) (α t))}

theorem stateConstraintValIci_def (lam : ℝ) (f ℓ : ℝ → A → ℝ) (hf : IsBranchDynamics f)
    (a x₀ : ℝ) :
    stateConstraintValIci lam f ℓ hf a x₀ =
      sInf {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
        (∀ t ≥ 0, a ≤ branchTraj f hf α hα x₀ t) ∧
          J = discountedCost lam (fun t ↦ ℓ (branchTraj f hf α hα x₀ t) (α t))} := by
  rw [stateConstraintValIci]

/-- Infinite-horizon state-constraint value function on `(-∞, b]`. -/
def stateConstraintValIic (lam : ℝ) (f ℓ : ℝ → A → ℝ) (hf : IsBranchDynamics f)
    (b x₀ : ℝ) : ℝ :=
  sInf {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
    (∀ t ≥ 0, branchTraj f hf α hα x₀ t ≤ b) ∧
      J = discountedCost lam (fun t ↦ ℓ (branchTraj f hf α hα x₀ t) (α t))}

theorem stateConstraintValIic_def (lam : ℝ) (f ℓ : ℝ → A → ℝ) (hf : IsBranchDynamics f)
    (b x₀ : ℝ) :
    stateConstraintValIic lam f ℓ hf b x₀ =
      sInf {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
        (∀ t ≥ 0, branchTraj f hf α hα x₀ t ≤ b) ∧
          J = discountedCost lam (fun t ↦ ℓ (branchTraj f hf α hα x₀ t) (α t))} := by
  rw [stateConstraintValIic]

theorem stateConstraintValIic_eq_reflect (lam : ℝ) (f ℓ : ℝ → A → ℝ) (hf : IsBranchDynamics f)
    (b x₀ : ℝ) :
    stateConstraintValIic lam f ℓ hf b x₀ =
      stateConstraintValIci lam (fun x a ↦ -f (-x) a) (fun x a ↦ ℓ (-x) a)
        hf.reflect (-b) (-x₀) := by
  rw [stateConstraintValIic_def, stateConstraintValIci_def]
  congr 1; ext J
  refine exists_congr fun α ↦ exists_congr fun hα ↦ ?_
  have href : branchTraj (fun x a ↦ -f (-x) a) hf.reflect α hα (-x₀) =
      fun t ↦ -branchTraj f hf α hα x₀ t := funext (branchTraj_reflect hf hα x₀)
  rw [href]; simp only [neg_le_neg_iff, neg_neg]

/-- Single-branch discounted exit-time value function on `[a, ∞)` with boundary exit cost `g`. -/
def exitValIci (lam : ℝ) (f ℓ : ℝ → A → ℝ) (hf : IsBranchDynamics f) (a g x₀ : ℝ) : ℝ :=
  sInf {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
    J = exitCostFunctional lam (fun t ↦ ℓ (branchTraj f hf α hα x₀ t) (α t)) g
      (firstExitIci a (branchTraj f hf α hα x₀))}

theorem exitValIci_def (lam : ℝ) (f ℓ : ℝ → A → ℝ) (hf : IsBranchDynamics f)
    (a g x₀ : ℝ) :
    exitValIci lam f ℓ hf a g x₀ =
      sInf {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
        J = exitCostFunctional lam (fun t ↦ ℓ (branchTraj f hf α hα x₀ t) (α t)) g
          (firstExitIci a (branchTraj f hf α hα x₀))} := by
  rw [exitValIci]

/-- Single-branch discounted exit-time value function on `(-∞, b]` with boundary exit cost `g`. -/
def exitValIic (lam : ℝ) (f ℓ : ℝ → A → ℝ) (hf : IsBranchDynamics f) (b g x₀ : ℝ) : ℝ :=
  sInf {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
    J = exitCostFunctional lam (fun t ↦ ℓ (branchTraj f hf α hα x₀ t) (α t)) g
      (firstExitIic b (branchTraj f hf α hα x₀))}

theorem exitValIic_def (lam : ℝ) (f ℓ : ℝ → A → ℝ) (hf : IsBranchDynamics f)
    (b g x₀ : ℝ) :
    exitValIic lam f ℓ hf b g x₀ =
      sInf {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
        J = exitCostFunctional lam (fun t ↦ ℓ (branchTraj f hf α hα x₀ t) (α t)) g
          (firstExitIic b (branchTraj f hf α hα x₀))} := by
  rw [exitValIic]

theorem exitValIic_eq_reflect (lam : ℝ) (f ℓ : ℝ → A → ℝ) (hf : IsBranchDynamics f)
    (b g x₀ : ℝ) :
    exitValIic lam f ℓ hf b g x₀ =
      exitValIci lam (fun x a ↦ -f (-x) a) (fun x a ↦ ℓ (-x) a) hf.reflect (-b) g (-x₀) := by
  rw [exitValIic_def, exitValIci_def]
  congr 1; ext J
  refine exists_congr fun α ↦ exists_congr fun hα ↦ ?_
  have href : branchTraj (fun x a ↦ -f (-x) a) hf.reflect α hα (-x₀) =
      fun t ↦ -branchTraj f hf α hα x₀ t := funext (branchTraj_reflect hf hα x₀)
  rw [href, ← firstExitIic_eq_reflect]; simp only [neg_neg]

end ControlledExitAndValues
end ExitTimesAndValueFunctions

end Papers.arxiv_1710_07160
