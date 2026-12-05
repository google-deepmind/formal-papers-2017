module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson L. A. de Araujo, Abílio Lemos,
   Alexandre M. Alves, "Conditions to the existence of center in planar systems and center for
   Abel equations", arXiv:1707.02664 (v1), https://arxiv.org/abs/1707.02664. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Abel Differential Equation, Integral Operator, and Compactness Estimates

This module formalizes under standard Lean axioms the solution predicates, Grönwall uniqueness,
equivalent integral equation, parity subspaces, and nonlinear integral operators on closed balls in
`C([a, b], ℝ)` and `C([-a, a], ℝ)` for the cubic-quadratic Abel equation
`x'(t) = f(t) x(t)^3 + g(t) x(t)^2`.

## Main declarations

* `Papers.arxiv_1707_02664.IsAbelSolIcc`, `Papers.arxiv_1707_02664.IsClosedAbelSolIcc`,
  `Papers.arxiv_1707_02664.HasAbelCenterIcc`: continuous solutions, closed solutions, and the
  center property for the Abel differential equation on a compact interval `[a, b]`.
* `Papers.arxiv_1707_02664.eq_of_isAbelSolIcc_of_eq_at`,
  `Papers.arxiv_1707_02664.apply_ne_zero_of_isAbelSolIcc_ne_zero`: two-sided Grönwall uniqueness
  and nonvanishing of nonzero Abel solutions on `[a, b]`.
* `Papers.arxiv_1707_02664.abelIntegralDenom`,
  `Papers.arxiv_1707_02664.isAbelSolIcc_and_init_iff_integral_eq`: equivalence between the Abel
  initial value problem at the left endpoint and the nonlinear integral equation
  `x(t) = ρ / (1 - ρ ∫_a^t (f(s) x(s) + g(s)) ds)`.
* `Papers.arxiv_1707_02664.existsUnique_isAbelSolIcc_of_small_init`,
  `Papers.arxiv_1707_02664.exists_isAbelSolIcc_of_small_init`: Banach fixed-point existence and
  uniqueness of global Abel solutions on `[a, b]` for small initial values `ρ`.
* `Papers.arxiv_1707_02664.IsEvenIcc`, `Papers.arxiv_1707_02664.IsOddIcc`,
  `Papers.arxiv_1707_02664.isOddIcc_of_isEvenIcc_primitive`,
  `Papers.arxiv_1707_02664.evenSubspace`, `Papers.arxiv_1707_02664.closedBallIcc`,
  `Papers.arxiv_1707_02664.evenClosedBallIcc`: parity predicates, primitive-parity inversion, and
  closed convex balls in `C([-a, a], ℝ)`.
* `Papers.arxiv_1707_02664.abelBallOp`, `Papers.arxiv_1707_02664.abelEvenBallOp`: the nonlinear
  Abel integral operators on `B_M(0)` and `B_M^E(0)`, together with their Lipschitz continuity,
  uniform norm bounds, equicontinuity, Arzelà–Ascoli relative compactness, and ball invariance.

## Source correspondence

* Section 1.3 (Equation (1.15), lines 341–365 of `arXiv:1707.02664v1`): `IsAbelSolIcc`,
  `IsClosedAbelSolIcc`, `HasAbelCenterIcc`, `IsEvenIcc`, `IsOddIcc`.
* Section 2.1 (Equations (2.1)–(2.3), lines 416–452): `abelIntegralDenom`,
  `isAbelSolIcc_and_init_iff_integral_eq`, `mul_lt_one_of_lt_inv_four`,
  `one_half_lt_abelIntegralDenom`, `abelBallOp`.
* Section 2.1, Lemma 2.1 (lines 454–475): `norm_abelBallOp_sub_le`,
  `continuous_abelBallOp`, and discrepancy witness `lemma2_1_unbounded_domain_counterexample`.
* Section 2.1, Lemma 2.2 (Equations (2.4)–(2.5), lines 477–513):
  `norm_abelBallOp_le_two_abs`, `abs_abelBallOp_apply_sub_le`,
  `isCompact_closure_range_abelBallOp`, `abelBallOp_mem_closedBallIcc`.
* Section 2.1, Lemma 2.3 (Equations (2.6)–(2.7), lines 516–570): `evenSubspace`,
  `evenClosedBallIcc`, `abelEvenBallOp`, `continuous_abelEvenBallOp`,
  `isCompact_closure_range_abelEvenBallOp`, `abelEvenBallOp_mem_evenClosedBallIcc`, and discrepancy
  witness `lemma2_3_without_odd_counterexample`.

## Formalization notes

* In Section 2.1 (Equations (2.1)–(2.3) and Lemma 2.1), the operator `Ω` is written on the
  whole space `C([-a, a])` under the bound `0 ≤ ρ < 1 / (4 a (F M + G))` that depends on a ball
  radius `M`. For unrestricted `x ∈ C([-a, a])` outside `B_M(0)`, the denominator
  `1 - ρ ∫_{-a}^t (f(s) x(s) + g(s)) ds` can vanish on `[-a, a]`
  (`lemma2_1_unbounded_domain_counterexample`). Restricting to `closedBallIcc a M` (`abelBallOp`)
  makes `1 / 2 < abelIntegralDenom` hold uniformly and yields the stated Lipschitz bound
  (`norm_abelBallOp_sub_le`, `continuous_abelBallOp`), which is what all subsequent proofs use.
* In Section 2.1 (Lemma 2.3), the proof explicitly uses that `f` and `g` are odd on `[-a, a]`
  (line 556) to conclude `Ω_E(B_M^E(0)) ⊆ B_M^E(0)`, whereas the statement omits the oddness
  hypothesis on `f` and `g`. Without oddness of `f` and `g`, `Ω_E` need not preserve even
  functions (`lemma2_3_without_odd_counterexample`); adding `IsOddIcc f` and `IsOddIcc g` yields
  the intended invariance (`abelEvenBallOp_mem_evenClosedBallIcc`).
* See `README.md` (`## Formalization Notes`) for full details.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_1707_02664

/-! ### Abel Differential Equation on Compact Intervals -/

/-- A continuous function `x ∈ C([a, b], ℝ)` is a solution of the Abel differential equation
`x'(t) = f(t) x(t)^3 + g(t) x(t)^2` on `[a, b]` if it admits a real extension having derivative
`f(t) x(t)^3 + g(t) x(t)^2` within `[a, b]` at every `t ∈ [a, b]`. -/
def IsAbelSolIcc {a b : ℝ} (f g x : C(Set.Icc a b, ℝ)) : Prop :=
  ∃ X : ℝ → ℝ, (∀ t : Set.Icc a b, X t = x t) ∧
    ∀ t : Set.Icc a b, HasDerivWithinAt X (f t * x t ^ 3 + g t * x t ^ 2) (Set.Icc a b) t

theorem isAbelSolIcc_def {a b : ℝ} (f g x : C(Set.Icc a b, ℝ)) :
    IsAbelSolIcc f g x =
      (∃ X : ℝ → ℝ, (∀ t : Set.Icc a b, X t = x t) ∧
        ∀ t : Set.Icc a b,
          HasDerivWithinAt X (f t * x t ^ 3 + g t * x t ^ 2) (Set.Icc a b) t) := by
  rfl

@[simp, grind =]
theorem isAbelSolIcc_iff {a b : ℝ} (f g x : C(Set.Icc a b, ℝ)) :
    IsAbelSolIcc f g x ↔
      ∃ X : ℝ → ℝ, (∀ t : Set.Icc a b, X t = x t) ∧
        ∀ t : Set.Icc a b,
          HasDerivWithinAt X (f t * x t ^ 3 + g t * x t ^ 2) (Set.Icc a b) t := by
  rfl

/-- The identically zero function `0 ∈ C([a, b], ℝ)` is a solution of the Abel differential
equation `x'(t) = f(t) x(t)^3 + g(t) x(t)^2` on `[a, b]`. -/
theorem isAbelSolIcc_zero {a b : ℝ} (f g : C(Set.Icc a b, ℝ)) :
    IsAbelSolIcc f g 0 := by
  refine ⟨fun _ ↦ 0, fun _ ↦ rfl, fun t ↦ ?_⟩
  simpa using hasDerivWithinAt_const (t : ℝ) (Set.Icc a b) (0 : ℝ)

/-- On a nonempty compact interval `[a, b]` (`a ≤ b`), `x` solves the Abel equation if and only if
its canonical clamped extension `Set.IccExtend hab x` has derivative `f(t) x(t)^3 + g(t) x(t)^2`
within `[a, b]` at every `t ∈ [a, b]`. -/
theorem isAbelSolIcc_iff_hasDerivWithinAt_iccExtend {a b : ℝ} (hab : a ≤ b)
    (f g x : C(Set.Icc a b, ℝ)) :
    IsAbelSolIcc f g x ↔
      ∀ t : Set.Icc a b,
        HasDerivWithinAt (Set.IccExtend hab x) (f t * x t ^ 3 + g t * x t ^ 2)
          (Set.Icc a b) t := by
  constructor
  · rintro ⟨X, hXeq, hXderiv⟩ t
    refine (hXderiv t).congr (fun s hs ↦ ?_) ?_
    · rw [Set.IccExtend_of_mem hab x hs, hXeq ⟨s, hs⟩]
    · rw [Set.IccExtend_val hab x t, hXeq t]
  · intro hderiv
    exact ⟨Set.IccExtend hab x, fun t ↦ Set.IccExtend_val hab x t, hderiv⟩

/-- A continuous function `x ∈ C([a, b], ℝ)` is a closed solution of the Abel equation on `[a, b]`
if `a ≤ b`, `x` solves `x' = f x^3 + g x^2` on `[a, b]`, and `x(a) = x(b)`. -/
def IsClosedAbelSolIcc {a b : ℝ} (f g x : C(Set.Icc a b, ℝ)) : Prop :=
  ∃ hab : a ≤ b, IsAbelSolIcc f g x ∧
    x ⟨a, Set.left_mem_Icc.mpr hab⟩ = x ⟨b, Set.right_mem_Icc.mpr hab⟩

theorem isClosedAbelSolIcc_def {a b : ℝ} (f g x : C(Set.Icc a b, ℝ)) :
    IsClosedAbelSolIcc f g x =
      (∃ hab : a ≤ b, IsAbelSolIcc f g x ∧
        x ⟨a, Set.left_mem_Icc.mpr hab⟩ = x ⟨b, Set.right_mem_Icc.mpr hab⟩) := by
  rfl

@[simp, grind =]
theorem isClosedAbelSolIcc_iff {a b : ℝ} (f g x : C(Set.Icc a b, ℝ)) :
    IsClosedAbelSolIcc f g x ↔
      ∃ hab : a ≤ b, IsAbelSolIcc f g x ∧
        x ⟨a, Set.left_mem_Icc.mpr hab⟩ = x ⟨b, Set.right_mem_Icc.mpr hab⟩ := by
  rfl

/-- On a nonempty compact interval `[a, b]` (`a ≤ b`), the identically zero function
`0 ∈ C([a, b], ℝ)` is a closed solution of the Abel differential equation on `[a, b]`. -/
theorem isClosedAbelSolIcc_zero {a b : ℝ} (hab : a ≤ b) (f g : C(Set.Icc a b, ℝ)) :
    IsClosedAbelSolIcc f g 0 :=
  ⟨hab, isAbelSolIcc_zero f g, rfl⟩

/-- The origin `x = 0` is a center for the Abel differential equation `x' = f x^3 + g x^2` on a
nontrivial compact interval `[a, b]` (`a < b`) if there exists `δ > 0` such that every initial
value `ρ` with `|ρ| < δ` at `t = a` extends to a closed global solution on `[a, b]` and every
solution on `[a, b]` starting at `ρ` satisfies `x(a) = x(b)`. -/
def HasAbelCenterIcc {a b : ℝ} (f g : C(Set.Icc a b, ℝ)) : Prop :=
  ∃ hab : a < b, ∃ δ > 0, ∀ ρ : ℝ, |ρ| < δ →
    (∃ x : C(Set.Icc a b, ℝ),
      IsClosedAbelSolIcc f g x ∧ x ⟨a, Set.left_mem_Icc.mpr hab.le⟩ = ρ) ∧
    ∀ x : C(Set.Icc a b, ℝ), IsAbelSolIcc f g x →
      x ⟨a, Set.left_mem_Icc.mpr hab.le⟩ = ρ →
      x ⟨a, Set.left_mem_Icc.mpr hab.le⟩ = x ⟨b, Set.right_mem_Icc.mpr hab.le⟩

theorem hasAbelCenterIcc_def {a b : ℝ} (f g : C(Set.Icc a b, ℝ)) :
    HasAbelCenterIcc f g =
      (∃ hab : a < b, ∃ δ > 0, ∀ ρ : ℝ, |ρ| < δ →
        (∃ x : C(Set.Icc a b, ℝ),
          IsClosedAbelSolIcc f g x ∧ x ⟨a, Set.left_mem_Icc.mpr hab.le⟩ = ρ) ∧
        ∀ x : C(Set.Icc a b, ℝ), IsAbelSolIcc f g x →
          x ⟨a, Set.left_mem_Icc.mpr hab.le⟩ = ρ →
          x ⟨a, Set.left_mem_Icc.mpr hab.le⟩ = x ⟨b, Set.right_mem_Icc.mpr hab.le⟩) := by
  rfl

@[simp, grind =]
theorem hasAbelCenterIcc_iff {a b : ℝ} (f g : C(Set.Icc a b, ℝ)) :
    HasAbelCenterIcc f g ↔
      ∃ hab : a < b, ∃ δ > 0, ∀ ρ : ℝ, |ρ| < δ →
        (∃ x : C(Set.Icc a b, ℝ),
          IsClosedAbelSolIcc f g x ∧ x ⟨a, Set.left_mem_Icc.mpr hab.le⟩ = ρ) ∧
        ∀ x : C(Set.Icc a b, ℝ), IsAbelSolIcc f g x →
          x ⟨a, Set.left_mem_Icc.mpr hab.le⟩ = ρ →
          x ⟨a, Set.left_mem_Icc.mpr hab.le⟩ = x ⟨b, Set.right_mem_Icc.mpr hab.le⟩ := by
  rfl

/-! ### Grönwall Uniqueness, Nonvanishing, and Equivalent Integral Equation -/

/-- Two solutions of the Abel differential equation on `[a, b]` (`a ≤ b`) that agree at any single
point `t₀ ∈ [a, b]` are equal everywhere on `[a, b]`. -/
theorem eq_of_isAbelSolIcc_of_eq_at {a b : ℝ} (hab : a ≤ b) {f g x y : C(Set.Icc a b, ℝ)}
    (hx : IsAbelSolIcc f g x) (hy : IsAbelSolIcc f g y) {t₀ : Set.Icc a b}
    (ht₀ : x t₀ = y t₀) : x = y := by
  rw [isAbelSolIcc_iff_hasDerivWithinAt_iccExtend hab] at hx hy
  let u : ℝ → ℝ := fun s ↦ Set.IccExtend hab x s - Set.IccExtend hab y s
  let d : ℝ → ℝ := fun s ↦
    (Set.IccExtend hab f s * Set.IccExtend hab x s ^ 3 +
        Set.IccExtend hab g s * Set.IccExtend hab x s ^ 2) -
      (Set.IccExtend hab f s * Set.IccExtend hab y s ^ 3 +
        Set.IccExtend hab g s * Set.IccExtend hab y s ^ 2)
  let R : ℝ := max ‖x‖ ‖y‖
  let K : ℝ := ‖f‖ * (3 * R ^ 2) + ‖g‖ * (2 * R)
  have hderiv : ∀ s ∈ Set.Icc a b, HasDerivWithinAt u (d s) (Set.Icc a b) s := by
    intro s hs
    have hsub := (hx ⟨s, hs⟩).fun_sub (hy ⟨s, hs⟩)
    simpa only [u, d, Set.IccExtend_of_mem hab _ hs] using hsub
  have hbound : ∀ s ∈ Set.Icc a b, ‖d s‖ ≤ K * ‖u s‖ := by
    intro s hs
    let st : Set.Icc a b := ⟨s, hs⟩
    have hxR : |x st| ≤ R := (x.norm_coe_le_norm st).trans (le_max_left _ _)
    have hyR : |y st| ≤ R := (y.norm_coe_le_norm st).trans (le_max_right _ _)
    have hR0 : 0 ≤ R := (norm_nonneg x).trans (le_max_left _ _)
    have hfN : |f st| ≤ ‖f‖ := f.norm_coe_le_norm st
    have hgN : |g st| ≤ ‖g‖ := g.norm_coe_le_norm st
    have hfac : d s =
        (f st * (x st ^ 2 + x st * y st + y st ^ 2) + g st * (x st + y st)) * u s := by
      simp only [d, u, st, Set.IccExtend_of_mem hab _ hs]
      ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hfac, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hquad : |x st ^ 2 + x st * y st + y st ^ 2| ≤ 3 * R ^ 2 := by
      calc |x st ^ 2 + x st * y st + y st ^ 2|
          ≤ |x st ^ 2 + x st * y st| + |y st ^ 2| := abs_add_le _ _
        _ ≤ |x st ^ 2| + |x st * y st| + |y st ^ 2| := by
            linarith [abs_add_le (x st ^ 2) (x st * y st)]
        _ = |x st| ^ 2 + |x st| * |y st| + |y st| ^ 2 := by
            rw [abs_pow, abs_mul, abs_pow]
        _ ≤ R ^ 2 + R * R + R ^ 2 := by
            gcongr
        _ = 3 * R ^ 2 := by ring
    have hlin : |x st + y st| ≤ 2 * R := by
      calc |x st + y st| ≤ |x st| + |y st| := abs_add_le _ _
        _ ≤ R + R := add_le_add hxR hyR
        _ = 2 * R := by ring
    calc |f st * (x st ^ 2 + x st * y st + y st ^ 2) + g st * (x st + y st)|
        ≤ |f st * (x st ^ 2 + x st * y st + y st ^ 2)| + |g st * (x st + y st)| :=
          abs_add_le _ _
      _ = |f st| * |x st ^ 2 + x st * y st + y st ^ 2| + |g st| * |x st + y st| := by
          rw [abs_mul, abs_mul]
      _ ≤ ‖f‖ * (3 * R ^ 2) + ‖g‖ * (2 * R) := by
          gcongr
  have hu0 : u t₀ = 0 := by
    simp [u, ht₀]
  have hzero := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    hderiv hbound t₀.2 hu0
  ext t
  have ht := hzero t t.2
  simpa only [u, Set.IccExtend_val, sub_eq_zero] using ht

/-- Every nonzero solution of the Abel differential equation on `[a, b]` (`a ≤ b`) is everywhere
nonzero on `[a, b]`. -/
theorem apply_ne_zero_of_isAbelSolIcc_ne_zero {a b : ℝ} (hab : a ≤ b)
    {f g x : C(Set.Icc a b, ℝ)} (hx : IsAbelSolIcc f g x) (hx0 : x ≠ 0)
    (t : Set.Icc a b) : x t ≠ 0 := by
  intro ht
  exact hx0 (eq_of_isAbelSolIcc_of_eq_at hab hx (isAbelSolIcc_zero f g) ht)

/-- The denominator `1 - ρ ∫_a^t (f(s) x(s) + g(s)) ds` appearing in the integral equation
reformulation of the Abel initial value problem on `[a, b]`. -/
noncomputable def abelIntegralDenom {a b : ℝ} (hab : a ≤ b) (f g : C(Set.Icc a b, ℝ))
    (ρ : ℝ) (x : C(Set.Icc a b, ℝ)) (t : Set.Icc a b) : ℝ :=
  1 - ρ * ∫ s in a..(t : ℝ),
    (Set.IccExtend hab f s * Set.IccExtend hab x s + Set.IccExtend hab g s)

theorem abelIntegralDenom_def {a b : ℝ} (hab : a ≤ b) (f g : C(Set.Icc a b, ℝ))
    (ρ : ℝ) (x : C(Set.Icc a b, ℝ)) (t : Set.Icc a b) :
    abelIntegralDenom hab f g ρ x t =
      1 - ρ * ∫ s in a..(t : ℝ),
        (Set.IccExtend hab f s * Set.IccExtend hab x s + Set.IccExtend hab g s) := by
  rfl

@[simp]
theorem abelIntegralDenom_left {a b : ℝ} (hab : a ≤ b) (f g : C(Set.Icc a b, ℝ))
    (ρ : ℝ) (x : C(Set.Icc a b, ℝ)) :
    abelIntegralDenom hab f g ρ x ⟨a, Set.left_mem_Icc.mpr hab⟩ = 1 := by
  simp [abelIntegralDenom]

private theorem continuous_abelIntegrand {a b : ℝ} (hab : a ≤ b)
    (f g x : C(Set.Icc a b, ℝ)) :
    Continuous (fun s : ℝ ↦
      Set.IccExtend hab f s * Set.IccExtend hab x s + Set.IccExtend hab g s) := by
  fun_prop

private theorem continuous_abelIntegralDenom {a b : ℝ} (hab : a ≤ b)
    (f g : C(Set.Icc a b, ℝ)) (ρ : ℝ) (x : C(Set.Icc a b, ℝ)) :
    Continuous (abelIntegralDenom hab f g ρ x) := by
  have hprim : Continuous (fun u : ℝ ↦ ∫ s in a..u,
      (Set.IccExtend hab f s * Set.IccExtend hab x s + Set.IccExtend hab g s)) :=
    (intervalIntegral.differentiable_integral_of_continuous
      (continuous_abelIntegrand hab f g x)).continuous
  exact continuous_const.sub (continuous_const.mul (hprim.comp continuous_subtype_val))

/-- A continuous function `x ∈ C([a, b], ℝ)` (`a ≤ b`) solves the Abel differential equation with
initial condition `x(a) = ρ` if and only if `abelIntegralDenom hab f g ρ x t > 0` and
`x(t) = ρ / abelIntegralDenom hab f g ρ x t` for every `t ∈ [a, b]`. -/
theorem isAbelSolIcc_and_init_iff_integral_eq {a b : ℝ} (hab : a ≤ b)
    (f g x : C(Set.Icc a b, ℝ)) (ρ : ℝ) :
    (IsAbelSolIcc f g x ∧ x ⟨a, Set.left_mem_Icc.mpr hab⟩ = ρ) ↔
      (∀ t : Set.Icc a b,
        0 < abelIntegralDenom hab f g ρ x t ∧ x t = ρ / abelIntegralDenom hab f g ρ x t) := by
  let ψ : ℝ → ℝ := fun s ↦
    Set.IccExtend hab f s * Set.IccExtend hab x s + Set.IccExtend hab g s
  have hψ : Continuous ψ := continuous_abelIntegrand hab f g x
  constructor
  · rintro ⟨hx, hinit⟩
    rcases eq_or_ne ρ 0 with rfl | hρ
    · have hx0 : x = 0 :=
        eq_of_isAbelSolIcc_of_eq_at hab hx (isAbelSolIcc_zero f g) hinit
      subst hx0
      intro t
      simp [abelIntegralDenom]
    · have hx_ne_zero : x ≠ 0 := by
        intro hx0
        rw [hx0] at hinit
        exact hρ hinit.symm
      have hx_ne : ∀ t : Set.Icc a b, x t ≠ 0 :=
        apply_ne_zero_of_isAbelSolIcc_ne_zero hab hx hx_ne_zero
      let X : ℝ → ℝ := Set.IccExtend hab x
      have hX_cont : Continuous X := x.continuous.Icc_extend'
      have hX_ne : ∀ s : ℝ, X s ≠ 0 := fun s ↦ hx_ne (Set.projIcc a b hab s)
      have hX_deriv := (isAbelSolIcc_iff_hasDerivWithinAt_iccExtend hab f g x).mp hx
      let G : ℝ → ℝ := fun s ↦ -(X s)⁻¹
      have hG_cont : Continuous G := (hX_cont.inv₀ hX_ne).neg
      have hint_eq : ∀ t : Set.Icc a b, ∫ s in a..(t : ℝ), ψ s = G t - G a := by
        intro t
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.2.1
          hG_cont.continuousOn (fun s hs ↦ ?_) (hψ.intervalIntegrable a t.1)
        let st : Set.Icc a b := ⟨s, hs.1.le, hs.2.le.trans t.2.2⟩
        have hmem : Set.Icc a b ∈ 𝓝 s := Icc_mem_nhds hs.1 (hs.2.trans_le t.2.2)
        have hdX : HasDerivAt X (f st * x st ^ 3 + g st * x st ^ 2) s :=
          (hX_deriv st).hasDerivAt hmem
        have hdG : HasDerivAt G (-(-(f st * x st ^ 3 + g st * x st ^ 2) / X s ^ 2)) s :=
          (hdX.fun_inv (hX_ne s)).neg
        have hXst : X s = x st := Set.IccExtend_of_mem hab x ⟨hs.1.le, hs.2.le.trans t.2.2⟩
        have hψs : ψ s = f st * x st + g st := by
          simp only [ψ, st, Set.IccExtend_of_mem hab _ ⟨hs.1.le, hs.2.le.trans t.2.2⟩]
        have hval : -(-(f st * x st ^ 3 + g st * x st ^ 2) / X s ^ 2) = ψ s := by
          rw [hXst, hψs]
          have hne : x st ≠ 0 := hx_ne st
          field_simp
        rwa [hval] at hdG
      let q : ℝ → ℝ := fun s ↦ ρ / X s
      have hq_cont : Continuous q := continuous_const.div hX_cont hX_ne
      have hq_ne : ∀ s : ℝ, q s ≠ 0 := fun s ↦ div_ne_zero hρ (hX_ne s)
      have hqa : q a = 1 := by
        simp only [q, X, Set.IccExtend_left, hinit, div_self hρ]
      intro t
      have hDenom_eq : abelIntegralDenom hab f g ρ x t = q t := by
        rw [abelIntegralDenom_def, hint_eq t]
        simp only [G, q, X, Set.IccExtend_val, Set.IccExtend_left, hinit]
        have hxt : x t ≠ 0 := hx_ne t
        field_simp
        ring
      have hq_pos : 0 < q t := by
        by_contra! hle
        have hmem : (0 : ℝ) ∈ Set.Icc (q t) (q a) := ⟨hle, by linarith⟩
        obtain ⟨s, hs0⟩ := intermediate_value_univ (t : ℝ) a hq_cont hmem
        exact hq_ne s hs0
      refine ⟨hDenom_eq ▸ hq_pos, ?_⟩
      rw [hDenom_eq]
      simp only [q, X, Set.IccExtend_val]
      have hxt : x t ≠ 0 := hx_ne t
      field_simp
  · intro h
    refine ⟨?_, ?_⟩
    · let D : ℝ → ℝ := fun u ↦ 1 - ρ * ∫ s in a..u, ψ s
      let X : ℝ → ℝ := fun u ↦ ρ * (D u)⁻¹
      refine ⟨X, fun t ↦ ?_, fun t ↦ ?_⟩
      · simp only [X, D, ← div_eq_mul_inv]
        exact ((h t).2).symm
      · have hDt_pos : 0 < D t := (h t).1
        have hD_deriv : HasDerivAt D (-(ρ * ψ t)) t := by
          simpa [D] using (hasDerivAt_const (t : ℝ) (1 : ℝ)).fun_sub
            (((hψ.integral_hasStrictDerivAt a t).hasDerivAt).const_mul ρ)
        have hX_deriv : HasDerivAt X (ρ * (-(-(ρ * ψ t)) / D t ^ 2)) t :=
          (hD_deriv.fun_inv hDt_pos.ne').const_mul ρ
        have hψt : ψ t = f t * x t + g t := by
          simp [ψ]
        have hxt : x t = ρ / D t := (h t).2
        have hval : ρ * (-(-(ρ * ψ t)) / D t ^ 2) = f t * x t ^ 3 + g t * x t ^ 2 := by
          rw [hψt, hxt]
          have hne : D t ≠ 0 := hDt_pos.ne'
          field_simp
        rw [hval] at hX_deriv
        exact hX_deriv.hasDerivWithinAt
    · have ha_eq := (h ⟨a, Set.left_mem_Icc.mpr hab⟩).2
      simpa using ha_eq

/-! ### General-Interval Local-in-`ρ` Existence and Uniqueness via Banach Contraction -/

/-- On any compact interval `[a, b]` (`a ≤ b`) with continuous coefficients `f, g ∈ C([a, b], ℝ)`,
there exists `δ > 0` such that every initial value `ρ` with `|ρ| < δ` admits a unique global
solution `x ∈ C([a, b], ℝ)` of `x' = f x^3 + g x^2` satisfying `x(a) = ρ`. -/
theorem existsUnique_isAbelSolIcc_of_small_init {a b : ℝ} (hab : a ≤ b)
    (f g : C(Set.Icc a b, ℝ)) :
    ∃ δ > 0, ∀ ρ : ℝ, |ρ| < δ →
      ∃! x : C(Set.Icc a b, ℝ),
        IsAbelSolIcc f g x ∧ x ⟨a, Set.left_mem_Icc.mpr hab⟩ = ρ := by
  let L : ℝ := b - a
  have hL : 0 ≤ L := sub_nonneg.mpr hab
  let C₁ : ℝ := 2 * (L + 1) * (‖f‖ + ‖g‖ + 1)
  let C₂ : ℝ := 8 * (L + 1) * (‖f‖ + 1)
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  let δ : ℝ := min (1 / 2) (min (1 / C₁) (1 / C₂))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun ρ hρ ↦ ?_⟩
  have hρ_half : |ρ| < 1 / 2 := hρ.trans_le (min_le_left _ _)
  have hρ_C₁ : |ρ| < 1 / C₁ :=
    hρ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_C₂ : |ρ| < 1 / C₂ :=
    hρ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hρC₁_mul : |ρ| * C₁ < 1 := (lt_div_iff₀ hC₁).mp hρ_C₁
  have hρC₂_mul : |ρ| * C₂ < 1 := (lt_div_iff₀ hC₂).mp hρ_C₂
  let S : Set C(Set.Icc a b, ℝ) := Metric.closedBall 0 1
  have hDenom_ball : ∀ x : C(Set.Icc a b, ℝ), ‖x‖ ≤ 1 →
      ∀ t : Set.Icc a b, 1 / 2 < abelIntegralDenom hab f g ρ x t := by
    intro x hx t
    have hint_bound : ∀ s ∈ Set.uIoc a (t : ℝ),
        ‖Set.IccExtend hab f s * Set.IccExtend hab x s + Set.IccExtend hab g s‖ ≤
          ‖f‖ + ‖g‖ := by
      intro s _
      let p := Set.projIcc a b hab s
      calc ‖f p * x p + g p‖ ≤ ‖f p * x p‖ + ‖g p‖ := norm_add_le _ _
        _ = ‖f p‖ * ‖x p‖ + ‖g p‖ := by rw [norm_mul]
        _ ≤ ‖f‖ * 1 + ‖g‖ := by
            gcongr
            · exact f.norm_coe_le_norm p
            · exact (x.norm_coe_le_norm p).trans hx
            · exact g.norm_coe_le_norm p
        _ = ‖f‖ + ‖g‖ := by ring
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const hint_bound
    have hta : |(t : ℝ) - a| ≤ L := by
      rw [abs_of_nonneg (sub_nonneg.mpr t.2.1)]
      exact sub_le_sub_right t.2.2 a
    have hprod : |ρ * ∫ s in a..(t : ℝ),
        (Set.IccExtend hab f s * Set.IccExtend hab x s + Set.IccExtend hab g s)| < 1 / 2 := by
      rw [abs_mul, ← Real.norm_eq_abs (∫ _ in _.._, _)]
      calc |ρ| * ‖∫ s in a..(t : ℝ),
            (Set.IccExtend hab f s * Set.IccExtend hab x s + Set.IccExtend hab g s)‖
          ≤ |ρ| * ((‖f‖ + ‖g‖) * |(t : ℝ) - a|) := by gcongr
        _ ≤ |ρ| * ((‖f‖ + ‖g‖) * L) := by gcongr
        _ ≤ |ρ| * ((L + 1) * (‖f‖ + ‖g‖ + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ρ)
            nlinarith [norm_nonneg f, norm_nonneg g]
        _ = (|ρ| * C₁) / 2 := by simp only [C₁]; ring
        _ < 1 / 2 := by linarith
    have hle := le_abs_self (ρ * ∫ s in a..(t : ℝ),
      (Set.IccExtend hab f s * Set.IccExtend hab x s + Set.IccExtend hab g s))
    rw [abelIntegralDenom_def]
    linarith
  let projBall : C(Set.Icc a b, ℝ) → C(Set.Icc a b, ℝ) := fun x ↦
    if h : ‖x‖ ≤ 1 then x else (‖x‖⁻¹ : ℝ) • x
  have hproj_norm : ∀ x, ‖projBall x‖ ≤ 1 := by
    intro x
    dsimp only [projBall]
    split_ifs with hx
    · exact hx
    · push Not at hx
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)),
        inv_mul_cancel₀ (by positivity)]
  have hproj_id : ∀ x ∈ S, projBall x = x := by
    intro x hx
    have hx' : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    simp [projBall, hx']
  let T : C(Set.Icc a b, ℝ) → C(Set.Icc a b, ℝ) := fun x ↦
    ⟨fun t ↦ ρ / abelIntegralDenom hab f g ρ (projBall x) t,
      continuous_const.div (continuous_abelIntegralDenom hab f g ρ (projBall x))
        fun t ↦ (by linarith [hDenom_ball (projBall x) (hproj_norm x) t])⟩
  have hmaps : MapsTo T S S := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    refine (ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ ?_
    have hD := hDenom_ball (projBall x) (hproj_norm x) t
    have hD0 : 0 < abelIntegralDenom hab f g ρ (projBall x) t := by linarith
    calc ‖ρ / abelIntegralDenom hab f g ρ (projBall x) t‖
        = |ρ| / abelIntegralDenom hab f g ρ (projBall x) t := by
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hD0]
      _ ≤ |ρ| / (1 / 2) :=
          div_le_div_of_nonneg_left (abs_nonneg ρ) (by norm_num) hD.le
      _ ≤ 1 := by linarith
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict T S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    simp only [Subtype.dist_eq, MapsTo.val_restrict_apply, dist_eq_norm]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    change |ρ / abelIntegralDenom hab f g ρ (projBall x.1) t -
        ρ / abelIntegralDenom hab f g ρ (projBall y.1) t| ≤
      (1 / 2 : ℝ≥0) * ‖x.1 - y.1‖
    rw [hproj_id x.1 x.2, hproj_id y.1 y.2]
    let Dx := abelIntegralDenom hab f g ρ x.1 t
    let Dy := abelIntegralDenom hab f g ρ y.1 t
    have hDx : 1 / 2 < Dx := hDenom_ball x.1 (mem_closedBall_zero_iff.mp x.2) t
    have hDy : 1 / 2 < Dy := hDenom_ball y.1 (mem_closedBall_zero_iff.mp y.2) t
    have hDx0 : 0 < Dx := by linarith
    have hDy0 : 0 < Dy := by linarith
    have hsubD : Dy - Dx = ρ * ∫ s in a..(t : ℝ),
        Set.IccExtend hab f s * (Set.IccExtend hab x.1 s - Set.IccExtend hab y.1 s) := by
      have hintx := (continuous_abelIntegrand hab f g x.1).intervalIntegrable (μ := volume) a t.1
      have hinty := (continuous_abelIntegrand hab f g y.1).intervalIntegrable (μ := volume) a t.1
      simp only [Dx, Dy, abelIntegralDenom_def]
      have hdiff : (∫ s in a..(t : ℝ),
            (Set.IccExtend hab f s * Set.IccExtend hab x.1 s + Set.IccExtend hab g s)) -
          (∫ s in a..(t : ℝ),
            (Set.IccExtend hab f s * Set.IccExtend hab y.1 s + Set.IccExtend hab g s)) =
          ∫ s in a..(t : ℝ),
            Set.IccExtend hab f s * (Set.IccExtend hab x.1 s - Set.IccExtend hab y.1 s) := by
        rw [← intervalIntegral.integral_sub hintx hinty]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        ring
      calc (1 - ρ * ∫ s in a..(t : ℝ),
              (Set.IccExtend hab f s * Set.IccExtend hab y.1 s + Set.IccExtend hab g s)) -
            (1 - ρ * ∫ s in a..(t : ℝ),
              (Set.IccExtend hab f s * Set.IccExtend hab x.1 s + Set.IccExtend hab g s))
          = ρ * ((∫ s in a..(t : ℝ),
              (Set.IccExtend hab f s * Set.IccExtend hab x.1 s + Set.IccExtend hab g s)) -
            (∫ s in a..(t : ℝ),
              (Set.IccExtend hab f s * Set.IccExtend hab y.1 s + Set.IccExtend hab g s))) := by
            ring
        _ = ρ * ∫ s in a..(t : ℝ),
            Set.IccExtend hab f s * (Set.IccExtend hab x.1 s - Set.IccExtend hab y.1 s) := by
            rw [hdiff]
    have hquot : ρ / Dx - ρ / Dy =
        ρ * (Dy - Dx) / (Dx * Dy) := by
      have h1 : Dx ≠ 0 := hDx0.ne'
      have h2 : Dy ≠ 0 := hDy0.ne'
      field_simp
    have hint_diff : |∫ s in a..(t : ℝ),
        Set.IccExtend hab f s * (Set.IccExtend hab x.1 s - Set.IccExtend hab y.1 s)| ≤
        (‖f‖ * ‖x.1 - y.1‖) * L := by
      have hbnd : ∀ s ∈ Set.uIoc a (t : ℝ),
          ‖Set.IccExtend hab f s * (Set.IccExtend hab x.1 s - Set.IccExtend hab y.1 s)‖ ≤
            ‖f‖ * ‖x.1 - y.1‖ := by
        intro s _
        let p := Set.projIcc a b hab s
        calc ‖f p * (x.1 p - y.1 p)‖ = ‖f p‖ * ‖(x.1 - y.1) p‖ := by
              rw [norm_mul]; rfl
          _ ≤ ‖f‖ * ‖x.1 - y.1‖ :=
              mul_le_mul (f.norm_coe_le_norm p) ((x.1 - y.1).norm_coe_le_norm p)
                (norm_nonneg _) (norm_nonneg _)
      have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
      rw [Real.norm_eq_abs] at hI
      have hta : |(t : ℝ) - a| ≤ L := by
        rw [abs_of_nonneg (sub_nonneg.mpr t.2.1)]
        exact sub_le_sub_right t.2.2 a
      exact hI.trans (mul_le_mul_of_nonneg_left hta (by positivity))
    have hρ_sq : ρ ^ 2 ≤ |ρ| := by
      have hle1 : |ρ| ≤ 1 := by linarith
      calc ρ ^ 2 = |ρ| * |ρ| := by rw [← sq_abs]; ring
        _ ≤ |ρ| * 1 := mul_le_mul_of_nonneg_left hle1 (abs_nonneg ρ)
        _ = |ρ| := mul_one _
    have hcoef : 4 * ρ ^ 2 * ‖f‖ * L ≤ 1 / 2 := by
      calc 4 * ρ ^ 2 * ‖f‖ * L ≤ 4 * |ρ| * ‖f‖ * L := by gcongr
        _ ≤ 4 * |ρ| * (‖f‖ + 1) * (L + 1) := by
            have : ‖f‖ * L ≤ (‖f‖ + 1) * (L + 1) := by nlinarith [norm_nonneg f]
            nlinarith [abs_nonneg ρ]
        _ = (|ρ| * C₂) / 2 := by simp only [C₂]; ring
        _ ≤ 1 / 2 := by linarith
    rw [hquot, hsubD]
    have hDprod : 1 / 4 < Dx * Dy := by nlinarith
    calc |ρ * (ρ * ∫ s in a..(t : ℝ),
          Set.IccExtend hab f s * (Set.IccExtend hab x.1 s - Set.IccExtend hab y.1 s)) /
          (Dx * Dy)|
        = ρ ^ 2 * |∫ s in a..(t : ℝ),
            Set.IccExtend hab f s * (Set.IccExtend hab x.1 s - Set.IccExtend hab y.1 s)| /
            (Dx * Dy) := by
          rw [← mul_assoc, ← sq, abs_div, abs_mul, abs_of_nonneg (sq_nonneg ρ),
            abs_of_pos (mul_pos hDx0 hDy0)]
      _ ≤ (ρ ^ 2 * ((‖f‖ * ‖x.1 - y.1‖) * L)) / (1 / 4) := by
          gcongr
      _ = (4 * ρ ^ 2 * ‖f‖ * L) * ‖x.1 - y.1‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖x.1 - y.1‖ :=
          mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
      _ = (1 / 2 : ℝ≥0) * ‖x.1 - y.1‖ := by norm_num
  have hS_complete : IsComplete S := isClosed_closedBall.isComplete
  have h0S : (0 : C(Set.Icc a b, ℝ)) ∈ S := mem_closedBall_self zero_le_one
  obtain ⟨x, hxS, hfix, -, -⟩ :=
    hcontr.exists_fixedPoint' hS_complete hmaps h0S (edist_ne_top _ _)
  have hx_sol : IsAbelSolIcc f g x ∧ x ⟨a, Set.left_mem_Icc.mpr hab⟩ = ρ := by
    rw [isAbelSolIcc_and_init_iff_integral_eq hab]
    intro t
    have hDx : 0 < abelIntegralDenom hab f g ρ x t := by
      linarith [hDenom_ball x (mem_closedBall_zero_iff.mp hxS) t]
    refine ⟨hDx, ?_⟩
    have hxt := DFunLike.congr_fun hfix.symm t
    simpa only [T, ContinuousMap.coe_mk, hproj_id x hxS] using hxt
  exact ⟨x, hx_sol, fun y hy ↦
    eq_of_isAbelSolIcc_of_eq_at hab hy.1 hx_sol.1 (hy.2.trans hx_sol.2.symm)⟩

/-- On any compact interval `[a, b]` (`a ≤ b`) with continuous coefficients `f, g ∈ C([a, b], ℝ)`,
there exists `δ > 0` such that every initial value `ρ` with `|ρ| < δ` admits a global solution
`x ∈ C([a, b], ℝ)` of `x' = f x^3 + g x^2` satisfying `x(a) = ρ`. -/
theorem exists_isAbelSolIcc_of_small_init {a b : ℝ} (hab : a ≤ b)
    (f g : C(Set.Icc a b, ℝ)) :
    ∃ δ > 0, ∀ ρ : ℝ, |ρ| < δ →
      ∃ x : C(Set.Icc a b, ℝ),
        IsAbelSolIcc f g x ∧ x ⟨a, Set.left_mem_Icc.mpr hab⟩ = ρ := by
  obtain ⟨δ, hδ, huniq⟩ := existsUnique_isAbelSolIcc_of_small_init hab f g
  exact ⟨δ, hδ, fun ρ hρ ↦ (huniq ρ hρ).exists⟩

/-! ### Parity on `C([-a, a], ℝ)` and the Closed Even Subspace -/

/-- The order-reversing involution `t ↦ -t` on the symmetric compact interval `[-a, a]`. -/
def symmIcc {a : ℝ} (t : Set.Icc (-a) a) : Set.Icc (-a) a :=
  ⟨-t.1, ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩

@[simp]
theorem coe_symmIcc {a : ℝ} (t : Set.Icc (-a) a) :
    (symmIcc t : ℝ) = -(t : ℝ) := by
  rfl

@[simp]
theorem symmIcc_symmIcc {a : ℝ} (t : Set.Icc (-a) a) :
    symmIcc (symmIcc t) = t := by
  ext
  simp

/-- The reflection map `symmIcc : t ↦ -t` on `[-a, a]` is continuous. -/
theorem continuous_symmIcc {a : ℝ} : Continuous (symmIcc (a := a)) :=
  Continuous.subtype_mk continuous_subtype_val.neg _

/-- A continuous function `u ∈ C([-a, a], ℝ)` is even if `u(-t) = u(t)` for all `t ∈ [-a, a]`. -/
def IsEvenIcc {a : ℝ} (u : C(Set.Icc (-a) a, ℝ)) : Prop :=
  ∀ t : Set.Icc (-a) a, u (symmIcc t) = u t

theorem isEvenIcc_def {a : ℝ} (u : C(Set.Icc (-a) a, ℝ)) :
    IsEvenIcc u = ∀ t : Set.Icc (-a) a, u (symmIcc t) = u t := by
  rfl

@[simp, grind =]
theorem isEvenIcc_iff {a : ℝ} (u : C(Set.Icc (-a) a, ℝ)) :
    IsEvenIcc u ↔ ∀ t : Set.Icc (-a) a, u (symmIcc t) = u t := by
  rfl

/-- A continuous function `u ∈ C([-a, a], ℝ)` is odd if `u(-t) = -u(t)` for all `t ∈ [-a, a]`. -/
def IsOddIcc {a : ℝ} (u : C(Set.Icc (-a) a, ℝ)) : Prop :=
  ∀ t : Set.Icc (-a) a, u (symmIcc t) = -u t

theorem isOddIcc_def {a : ℝ} (u : C(Set.Icc (-a) a, ℝ)) :
    IsOddIcc u = ∀ t : Set.Icc (-a) a, u (symmIcc t) = -u t := by
  rfl

@[simp, grind =]
theorem isOddIcc_iff {a : ℝ} (u : C(Set.Icc (-a) a, ℝ)) :
    IsOddIcc u ↔ ∀ t : Set.Icc (-a) a, u (symmIcc t) = -u t := by
  rfl

/-- The zero continuous function `0 ∈ C([-a, a], ℝ)` is even on `[-a, a]`. -/
theorem isEvenIcc_zero {a : ℝ} : IsEvenIcc (0 : C(Set.Icc (-a) a, ℝ)) :=
  fun _ ↦ rfl

/-- The zero continuous function `0 ∈ C([-a, a], ℝ)` is odd on `[-a, a]`. -/
theorem isOddIcc_zero {a : ℝ} : IsOddIcc (0 : C(Set.Icc (-a) a, ℝ)) := by
  intro _
  simp

/-- The sum of two even continuous functions on `[-a, a]` is even on `[-a, a]`. -/
theorem IsEvenIcc.add {a : ℝ} {u v : C(Set.Icc (-a) a, ℝ)}
    (hu : IsEvenIcc u) (hv : IsEvenIcc v) : IsEvenIcc (u + v) := by
  intro t
  simp [hu t, hv t]

/-- The negation of an even continuous function on `[-a, a]` is even on `[-a, a]`. -/
theorem IsEvenIcc.neg {a : ℝ} {u : C(Set.Icc (-a) a, ℝ)}
    (hu : IsEvenIcc u) : IsEvenIcc (-u) := by
  intro t
  simp [hu t]

/-- The difference of two even continuous functions on `[-a, a]` is even on `[-a, a]`. -/
theorem IsEvenIcc.sub {a : ℝ} {u v : C(Set.Icc (-a) a, ℝ)}
    (hu : IsEvenIcc u) (hv : IsEvenIcc v) : IsEvenIcc (u - v) := by
  intro t
  simp [hu t, hv t]

/-- Any real scalar multiple of an even continuous function on `[-a, a]` is even on `[-a, a]`. -/
theorem IsEvenIcc.smul {a : ℝ} {u : C(Set.Icc (-a) a, ℝ)}
    (hu : IsEvenIcc u) (c : ℝ) : IsEvenIcc (c • u) := by
  intro t
  simp [hu t]

/-- The product of two even continuous functions on `[-a, a]` is even on `[-a, a]`. -/
theorem IsEvenIcc.mul_isEvenIcc {a : ℝ} {u v : C(Set.Icc (-a) a, ℝ)}
    (hu : IsEvenIcc u) (hv : IsEvenIcc v) : IsEvenIcc (u * v) := by
  intro t
  simp [hu t, hv t]

/-- The sum of two odd continuous functions on `[-a, a]` is odd on `[-a, a]`. -/
theorem IsOddIcc.add {a : ℝ} {u v : C(Set.Icc (-a) a, ℝ)}
    (hu : IsOddIcc u) (hv : IsOddIcc v) : IsOddIcc (u + v) := by
  intro t
  rw [ContinuousMap.add_apply, hu t, hv t, ContinuousMap.add_apply]
  ring

/-- The negation of an odd continuous function on `[-a, a]` is odd on `[-a, a]`. -/
theorem IsOddIcc.neg {a : ℝ} {u : C(Set.Icc (-a) a, ℝ)}
    (hu : IsOddIcc u) : IsOddIcc (-u) := by
  intro t
  rw [ContinuousMap.neg_apply, hu t, ContinuousMap.neg_apply]

/-- The difference of two odd continuous functions on `[-a, a]` is odd on `[-a, a]`. -/
theorem IsOddIcc.sub {a : ℝ} {u v : C(Set.Icc (-a) a, ℝ)}
    (hu : IsOddIcc u) (hv : IsOddIcc v) : IsOddIcc (u - v) := by
  intro t
  rw [ContinuousMap.sub_apply, hu t, hv t, ContinuousMap.sub_apply]
  ring

/-- Any real scalar multiple of an odd continuous function on `[-a, a]` is odd on `[-a, a]`. -/
theorem IsOddIcc.smul {a : ℝ} {u : C(Set.Icc (-a) a, ℝ)}
    (hu : IsOddIcc u) (c : ℝ) : IsOddIcc (c • u) := by
  intro t
  rw [ContinuousMap.smul_apply, smul_eq_mul, hu t, ContinuousMap.smul_apply, smul_eq_mul]
  ring

/-- The product of an odd continuous function and an even continuous function on `[-a, a]` is odd
on `[-a, a]`. -/
theorem IsOddIcc.mul_isEvenIcc {a : ℝ} {u v : C(Set.Icc (-a) a, ℝ)}
    (hu : IsOddIcc u) (hv : IsEvenIcc v) : IsOddIcc (u * v) := by
  intro t
  rw [ContinuousMap.mul_apply, hu t, hv t, ContinuousMap.mul_apply]
  ring

/-- The product of an even continuous function and an odd continuous function on `[-a, a]` is odd
on `[-a, a]`. -/
theorem IsEvenIcc.mul_isOddIcc {a : ℝ} {u v : C(Set.Icc (-a) a, ℝ)}
    (hu : IsEvenIcc u) (hv : IsOddIcc v) : IsOddIcc (u * v) := by
  intro t
  rw [ContinuousMap.mul_apply, hu t, hv t, ContinuousMap.mul_apply]
  ring

/-- The product of two odd continuous functions on `[-a, a]` is even on `[-a, a]`. -/
theorem IsOddIcc.mul_isOddIcc {a : ℝ} {u v : C(Set.Icc (-a) a, ℝ)}
    (hu : IsOddIcc u) (hv : IsOddIcc v) : IsEvenIcc (u * v) := by
  intro t
  rw [ContinuousMap.mul_apply, hu t, hv t, ContinuousMap.mul_apply]
  ring

/-- Every odd continuous function on `[-a, a]` (`0 ≤ a`) vanishes at `0`. -/
theorem IsOddIcc.apply_zero {a : ℝ} (ha : 0 ≤ a) {u : C(Set.Icc (-a) a, ℝ)}
    (hu : IsOddIcc u) : u ⟨0, ⟨by linarith, ha⟩⟩ = 0 := by
  have h := hu ⟨0, ⟨by linarith, ha⟩⟩
  have h0 : symmIcc (⟨0, ⟨by linarith, ha⟩⟩ : Set.Icc (-a) a) = ⟨0, ⟨by linarith, ha⟩⟩ := by
    ext
    simp
  rw [h0] at h
  linarith

private theorem projIcc_neg_eq_symmIcc {a : ℝ} (hab : -a ≤ a) (s : ℝ) :
    Set.projIcc (-a) a hab (-s) = symmIcc (Set.projIcc (-a) a hab s) := by
  ext
  simp only [Set.coe_projIcc, coe_symmIcc]
  rcases le_total a (-s) with hs1 | hs1
  · have hs2 : s ≤ -a := by linarith
    rw [min_eq_left hs1, max_eq_right hab, min_eq_right (hs2.trans hab), max_eq_left hs2, neg_neg]
  · rcases le_total (-s) (-a) with hs2 | hs2
    · have hs3 : a ≤ s := by linarith
      rw [min_eq_right (hs2.trans hab), max_eq_left hs2, min_eq_left hs3, max_eq_right hab]
    · have hs3 : s ≤ a := by linarith
      have hs4 : -a ≤ s := by linarith
      rw [min_eq_right hs1, max_eq_right hs2, min_eq_right hs3, max_eq_right hs4]

private theorem iccExtend_neg_of_isOddIcc {a : ℝ} (hab : -a ≤ a)
    {h : C(Set.Icc (-a) a, ℝ)} (hh : IsOddIcc h) (s : ℝ) :
    Set.IccExtend hab h (-s) = -Set.IccExtend hab h s := by
  rw [Set.IccExtend, Function.comp_apply, projIcc_neg_eq_symmIcc hab s, hh]
  rfl

/-- The integral of an odd continuous function over the symmetric interval `[-a, a]` vanishes. -/
theorem IsOddIcc.integral_eq_zero {a : ℝ} (hab : -a ≤ a) {h : C(Set.Icc (-a) a, ℝ)}
    (hh : IsOddIcc h) :
    ∫ s in (-a)..a, Set.IccExtend hab h s = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg (Set.IccExtend hab h) (a := -a) (b := a)
  rw [neg_neg] at hcomp
  have hneg : (∫ s in (-a)..a, Set.IccExtend hab h (-s)) =
      -∫ s in (-a)..a, Set.IccExtend hab h s := by
    simp_rw [iccExtend_neg_of_isOddIcc hab hh, intervalIntegral.integral_neg]
  linarith

/-- For an odd continuous function `h ∈ C([-a, a], ℝ)`, its primitive starting at `-a` is even on
`[-a, a]`, taking equal values at `-t` and `t`. -/
theorem IsOddIcc.integral_from_neg_eq_symm {a : ℝ} (hab : -a ≤ a) {h : C(Set.Icc (-a) a, ℝ)}
    (hh : IsOddIcc h) (t : Set.Icc (-a) a) :
    ∫ s in (-a)..((symmIcc t : Set.Icc (-a) a) : ℝ), Set.IccExtend hab h s =
      ∫ s in (-a)..(t : ℝ), Set.IccExtend hab h s := by
  let H : ℝ → ℝ := Set.IccExtend hab h
  have hH : Continuous H := h.continuous.Icc_extend'
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hH.intervalIntegrable (μ := volume) (-a) (t : ℝ))
    (hH.intervalIntegrable (μ := volume) (t : ℝ) a)
  have htot : ∫ s in (-a)..a, H s = 0 := hh.integral_eq_zero hab
  have hcomp := intervalIntegral.integral_comp_neg H (a := (t : ℝ)) (b := a)
  have hneg : (∫ s in (t : ℝ)..a, H (-s)) = -∫ s in (t : ℝ)..a, H s := by
    simp_rw [H, iccExtend_neg_of_isOddIcc hab hh, intervalIntegral.integral_neg]
  rw [coe_symmIcc]
  linarith

/-- Conversely, if `0 < a` and the primitive `t ↦ ∫_{-a}^t h(s) ds` of `h ∈ C([-a, a], ℝ)` is even
on `[-a, a]`, then `h` is odd on `[-a, a]`. -/
theorem isOddIcc_of_isEvenIcc_primitive {a : ℝ} (ha : 0 < a) (hab : -a ≤ a)
    {h : C(Set.Icc (-a) a, ℝ)}
    (hprim : ∀ t : Set.Icc (-a) a,
      ∫ s in (-a)..((symmIcc t : Set.Icc (-a) a) : ℝ), Set.IccExtend hab h s =
        ∫ s in (-a)..(t : ℝ), Set.IccExtend hab h s) :
    IsOddIcc h := by
  let H : ℝ → ℝ := Set.IccExtend hab h
  have hH : Continuous H := h.continuous.Icc_extend'
  let F : ℝ → ℝ := fun u ↦ ∫ s in (-a)..u, H s
  have hIoo : Set.EqOn (fun u ↦ H (-u)) (fun u ↦ -H u) (Set.Ioo (-a) a) := by
    intro u hu
    have hdF : HasDerivAt F (H u) u := (hH.integral_hasStrictDerivAt (-a) u).hasDerivAt
    have hdF_neg : HasDerivAt (fun v ↦ F (-v)) (-H (-u)) u := by
      have hc := (hH.integral_hasStrictDerivAt (-a) (-u)).hasDerivAt.scomp u (hasDerivAt_neg u)
      simpa [F, Function.comp_def] using hc
    have hev : (fun v ↦ F (-v)) =ᶠ[𝓝 u] F := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
      exact hprim ⟨v, hv.1.le, hv.2.le⟩
    have hdF' : HasDerivAt F (-H (-u)) u := hdF_neg.congr_of_eventuallyEq hev.symm
    have heq := hdF.unique hdF'
    linarith
  have hcl : Set.EqOn (fun u ↦ H (-u)) (fun u ↦ -H u) (Set.Icc (-a) a) := by
    rw [← closure_Ioo (by linarith : -a ≠ a)]
    exact hIoo.closure (by fun_prop) (by fun_prop)
  intro t
  have ht : Set.IccExtend hab h (symmIcc t : ℝ) = -Set.IccExtend hab h (t : ℝ) := by
    simpa only [H, coe_symmIcc] using hcl t.2
  rwa [Set.IccExtend_val, Set.IccExtend_val] at ht

/-- The linear subspace `E = {u ∈ C([-a, a], ℝ) | u(-t) = u(t)}` of even continuous functions on
`[-a, a]`. -/
def evenSubspace (a : ℝ) : Submodule ℝ C(Set.Icc (-a) a, ℝ) where
  carrier := {u | IsEvenIcc u}
  zero_mem' := isEvenIcc_zero
  add_mem' hu hv := hu.add hv
  smul_mem' c _ hu := hu.smul c

@[simp]
theorem mem_evenSubspace {a : ℝ} {u : C(Set.Icc (-a) a, ℝ)} :
    u ∈ evenSubspace a ↔ IsEvenIcc u := by
  rfl

/-- The subspace `evenSubspace a` of even continuous functions is closed in `C([-a, a], ℝ)`. -/
theorem isClosed_evenSubspace (a : ℝ) :
    IsClosed (evenSubspace a : Set C(Set.Icc (-a) a, ℝ)) := by
  have heq : (evenSubspace a : Set C(Set.Icc (-a) a, ℝ)) =
      ⋂ t : Set.Icc (-a) a, {u | u (symmIcc t) = u t} := by
    ext u
    simp
  rw [heq]
  exact isClosed_iInter fun t ↦ isClosed_eq (continuous_eval_const (symmIcc t))
    (continuous_eval_const t)

/-- The closed ball `B_M(0) = {x ∈ C([-a, a], ℝ) | ‖x‖ ≤ M}` in `C([-a, a], ℝ)`. -/
noncomputable def closedBallIcc (a M : ℝ) : Set C(Set.Icc (-a) a, ℝ) :=
  Metric.closedBall 0 M

theorem closedBallIcc_def (a M : ℝ) :
    closedBallIcc a M = Metric.closedBall (0 : C(Set.Icc (-a) a, ℝ)) M := by
  rfl

@[simp, grind =]
theorem mem_closedBallIcc {a M : ℝ} {x : C(Set.Icc (-a) a, ℝ)} :
    x ∈ closedBallIcc a M ↔ ‖x‖ ≤ M := by
  rw [closedBallIcc, mem_closedBall_zero_iff]

/-- The closed ball `closedBallIcc a M` is closed in `C([-a, a], ℝ)`. -/
theorem isClosed_closedBallIcc (a M : ℝ) : IsClosed (closedBallIcc a M) :=
  Metric.isClosed_closedBall

/-- The closed ball `closedBallIcc a M` is convex over `ℝ` in `C([-a, a], ℝ)`. -/
theorem convex_closedBallIcc (a M : ℝ) : Convex ℝ (closedBallIcc a M) :=
  convex_closedBall 0 M

/-- The even closed ball `B_M^E(0) = B_M(0) ∩ E` of even continuous functions on `[-a, a]` with
supremum norm at most `M`. -/
noncomputable def evenClosedBallIcc (a M : ℝ) : Set C(Set.Icc (-a) a, ℝ) :=
  closedBallIcc a M ∩ (evenSubspace a : Set C(Set.Icc (-a) a, ℝ))

theorem evenClosedBallIcc_def (a M : ℝ) :
    evenClosedBallIcc a M =
      closedBallIcc a M ∩ (evenSubspace a : Set C(Set.Icc (-a) a, ℝ)) := by
  rfl

@[simp, grind =]
theorem mem_evenClosedBallIcc {a M : ℝ} {x : C(Set.Icc (-a) a, ℝ)} :
    x ∈ evenClosedBallIcc a M ↔ ‖x‖ ≤ M ∧ IsEvenIcc x := by
  simp [evenClosedBallIcc]

/-- The even closed ball `evenClosedBallIcc a M` is closed in `C([-a, a], ℝ)`. -/
theorem isClosed_evenClosedBallIcc (a M : ℝ) : IsClosed (evenClosedBallIcc a M) :=
  (isClosed_closedBallIcc a M).inter (isClosed_evenSubspace a)

/-- The even closed ball `evenClosedBallIcc a M` is convex over `ℝ` in `C([-a, a], ℝ)`. -/
theorem convex_evenClosedBallIcc (a M : ℝ) : Convex ℝ (evenClosedBallIcc a M) :=
  (convex_closedBallIcc a M).inter (evenSubspace a).convex

/-- For nonnegative radius `M` (`0 ≤ M`), the zero function belongs to `evenClosedBallIcc a M`. -/
theorem zero_mem_evenClosedBallIcc {a M : ℝ} (hM : 0 ≤ M) :
    (0 : C(Set.Icc (-a) a, ℝ)) ∈ evenClosedBallIcc a M :=
  ⟨mem_closedBall_self hM, isEvenIcc_zero⟩

/-! ### Nonlinear Integral Operators `Ω_M` and `Ω_E`, Compactness, and Discrepancy Witnesses -/

/-- When `0 < a`, `0 ≤ ρ`, and `0 < ‖f‖ * M + ‖g‖`, the quotient bound
`ρ < 1 / (4 * a * (‖f‖ * M + ‖g‖))` implies the product bound
`4 * a * (‖f‖ * M + ‖g‖) * |ρ| < 1` (which also accommodates `‖f‖ * M + ‖g‖ = 0`). -/
theorem mul_lt_one_of_lt_inv_four {a M : ℝ} (ha : 0 < a)
    (f g : C(Set.Icc (-a) a, ℝ)) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hFG : 0 < ‖f‖ * M + ‖g‖) (hρ : ρ < 1 / (4 * a * (‖f‖ * M + ‖g‖))) :
    4 * a * (‖f‖ * M + ‖g‖) * |ρ| < 1 := by
  rw [abs_of_nonneg hρ0, mul_comm]
  exact (lt_div_iff₀ (by positivity)).mp hρ

private theorem norm_abelIntegrand_le {a M : ℝ} (hab : -a ≤ a)
    (f g : C(Set.Icc (-a) a, ℝ)) {x : C(Set.Icc (-a) a, ℝ)} (hx : x ∈ closedBallIcc a M)
    (s : ℝ) :
    ‖Set.IccExtend hab f s * Set.IccExtend hab x s + Set.IccExtend hab g s‖ ≤
      ‖f‖ * M + ‖g‖ := by
  let p := Set.projIcc (-a) a hab s
  have hxM : ‖x‖ ≤ M := mem_closedBallIcc.mp hx
  calc ‖f p * x p + g p‖ ≤ ‖f p * x p‖ + ‖g p‖ := norm_add_le _ _
    _ = ‖f p‖ * ‖x p‖ + ‖g p‖ := by rw [norm_mul]
    _ ≤ ‖f‖ * M + ‖g‖ := by
        gcongr
        · exact f.norm_coe_le_norm p
        · exact (x.norm_coe_le_norm p).trans hxM
        · exact g.norm_coe_le_norm p

/-- Uniform lower bound `1 / 2 < 1 - ρ ∫_{-a}^t (f(s) x(s) + g(s)) ds` for every `x ∈ B_M(0)` and
`t ∈ [-a, a]` whenever `4 * a * (‖f‖ * M + ‖g‖) * |ρ| < 1`. -/
theorem one_half_lt_abelIntegralDenom {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (f g : C(Set.Icc (-a) a, ℝ)) {ρ : ℝ} (hρ : 4 * a * (‖f‖ * M + ‖g‖) * |ρ| < 1)
    {x : C(Set.Icc (-a) a, ℝ)} (hx : x ∈ closedBallIcc a M) (t : Set.Icc (-a) a) :
    1 / 2 < abelIntegralDenom (by linarith) f g ρ x t := by
  have hab : -a ≤ a := by linarith
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := -a) (b := (t : ℝ))
    fun s _ ↦ norm_abelIntegrand_le hab f g hx s
  have hta : |(t : ℝ) - -a| ≤ 2 * a := by
    rw [sub_neg_eq_add, abs_of_nonneg (by linarith [t.2.1])]
    linarith [t.2.2]
  have hFG0 : 0 ≤ ‖f‖ * M + ‖g‖ := by positivity
  have hprod : |ρ * ∫ s in (-a)..(t : ℝ),
      (Set.IccExtend hab f s * Set.IccExtend hab x s + Set.IccExtend hab g s)| < 1 / 2 := by
    rw [abs_mul, ← Real.norm_eq_abs (∫ _ in _.._, _)]
    calc |ρ| * ‖∫ s in (-a)..(t : ℝ),
          (Set.IccExtend hab f s * Set.IccExtend hab x s + Set.IccExtend hab g s)‖
        ≤ |ρ| * ((‖f‖ * M + ‖g‖) * |(t : ℝ) - -a|) := by gcongr
      _ ≤ |ρ| * ((‖f‖ * M + ‖g‖) * (2 * a)) := by gcongr
      _ = (4 * a * (‖f‖ * M + ‖g‖) * |ρ|) / 2 := by ring
      _ < 1 / 2 := by linarith
  have hle := le_abs_self (ρ * ∫ s in (-a)..(t : ℝ),
    (Set.IccExtend hab f s * Set.IccExtend hab x s + Set.IccExtend hab g s))
  rw [abelIntegralDenom_def]
  linarith

/-- The nonlinear Abel integral operator `Ω_M : B_M(0) → C([-a, a], ℝ)` sending `x ∈ B_M(0)` to
`t ↦ ρ / (1 - ρ ∫_{-a}^t (f(s) x(s) + g(s)) ds)`. -/
noncomputable def abelBallOp {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (f g : C(Set.Icc (-a) a, ℝ)) {ρ : ℝ} (hρ : 4 * a * (‖f‖ * M + ‖g‖) * |ρ| < 1)
    (x : closedBallIcc a M) : C(Set.Icc (-a) a, ℝ) :=
  ⟨fun t ↦ ρ / abelIntegralDenom (by linarith) f g ρ x.1 t,
    continuous_const.div (continuous_abelIntegralDenom (by linarith) f g ρ x.1)
      fun t ↦ (by linarith [one_half_lt_abelIntegralDenom ha hM f g hρ x.2 t])⟩

@[simp, grind =]
theorem abelBallOp_apply {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (f g : C(Set.Icc (-a) a, ℝ)) {ρ : ℝ} (hρ : 4 * a * (‖f‖ * M + ‖g‖) * |ρ| < 1)
    (x : closedBallIcc a M) (t : Set.Icc (-a) a) :
    abelBallOp ha hM f g hρ x t = ρ / abelIntegralDenom (by linarith) f g ρ x.1 t := by
  rfl

/-- Lipschitz bound `‖Ω_M(x) - Ω_M(y)‖ ≤ 8 a ρ^2 ‖f‖ ‖y - x‖` for the Abel integral operator on
the closed ball `B_M(0)`. -/
theorem norm_abelBallOp_sub_le {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (f g : C(Set.Icc (-a) a, ℝ)) {ρ : ℝ} (hρ : 4 * a * (‖f‖ * M + ‖g‖) * |ρ| < 1)
    (x y : closedBallIcc a M) :
    ‖abelBallOp ha hM f g hρ x - abelBallOp ha hM f g hρ y‖ ≤
      8 * a * ρ ^ 2 * ‖f‖ * ‖(y : C(Set.Icc (-a) a, ℝ)) - x‖ := by
  have hab : -a ≤ a := by linarith
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  change |ρ / abelIntegralDenom hab f g ρ x.1 t - ρ / abelIntegralDenom hab f g ρ y.1 t| ≤
    8 * a * ρ ^ 2 * ‖f‖ * ‖(y : C(Set.Icc (-a) a, ℝ)) - x‖
  let Dx := abelIntegralDenom hab f g ρ x.1 t
  let Dy := abelIntegralDenom hab f g ρ y.1 t
  have hDx : 1 / 2 < Dx := one_half_lt_abelIntegralDenom ha hM f g hρ x.2 t
  have hDy : 1 / 2 < Dy := one_half_lt_abelIntegralDenom ha hM f g hρ y.2 t
  have hDx0 : 0 < Dx := by linarith
  have hDy0 : 0 < Dy := by linarith
  have hsubD : Dy - Dx = -ρ * ∫ s in (-a)..(t : ℝ),
      Set.IccExtend hab f s * (Set.IccExtend hab y.1 s - Set.IccExtend hab x.1 s) := by
    have hintx := (continuous_abelIntegrand hab f g x.1).intervalIntegrable (μ := volume) (-a) t.1
    have hinty := (continuous_abelIntegrand hab f g y.1).intervalIntegrable (μ := volume) (-a) t.1
    simp only [Dx, Dy, abelIntegralDenom_def]
    have hdiff : (∫ s in (-a)..(t : ℝ),
          (Set.IccExtend hab f s * Set.IccExtend hab y.1 s + Set.IccExtend hab g s)) -
        (∫ s in (-a)..(t : ℝ),
          (Set.IccExtend hab f s * Set.IccExtend hab x.1 s + Set.IccExtend hab g s)) =
        ∫ s in (-a)..(t : ℝ),
          Set.IccExtend hab f s * (Set.IccExtend hab y.1 s - Set.IccExtend hab x.1 s) := by
      rw [← intervalIntegral.integral_sub hinty hintx]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      ring
    calc (1 - ρ * ∫ s in (-a)..(t : ℝ),
            (Set.IccExtend hab f s * Set.IccExtend hab y.1 s + Set.IccExtend hab g s)) -
          (1 - ρ * ∫ s in (-a)..(t : ℝ),
            (Set.IccExtend hab f s * Set.IccExtend hab x.1 s + Set.IccExtend hab g s))
        = -ρ * ((∫ s in (-a)..(t : ℝ),
            (Set.IccExtend hab f s * Set.IccExtend hab y.1 s + Set.IccExtend hab g s)) -
          (∫ s in (-a)..(t : ℝ),
            (Set.IccExtend hab f s * Set.IccExtend hab x.1 s + Set.IccExtend hab g s))) := by
          ring
      _ = -ρ * ∫ s in (-a)..(t : ℝ),
          Set.IccExtend hab f s * (Set.IccExtend hab y.1 s - Set.IccExtend hab x.1 s) := by
          rw [hdiff]
  have hquot : ρ / Dx - ρ / Dy = ρ * (Dy - Dx) / (Dx * Dy) := by
    have h1 : Dx ≠ 0 := hDx0.ne'
    have h2 : Dy ≠ 0 := hDy0.ne'
    field_simp
  have hint_diff : |∫ s in (-a)..(t : ℝ),
      Set.IccExtend hab f s * (Set.IccExtend hab y.1 s - Set.IccExtend hab x.1 s)| ≤
      (‖f‖ * ‖y.1 - x.1‖) * (2 * a) := by
    have hbnd : ∀ s ∈ Set.uIoc (-a) (t : ℝ),
        ‖Set.IccExtend hab f s * (Set.IccExtend hab y.1 s - Set.IccExtend hab x.1 s)‖ ≤
          ‖f‖ * ‖y.1 - x.1‖ := by
      intro s _
      let p := Set.projIcc (-a) a hab s
      calc ‖f p * (y.1 p - x.1 p)‖ = ‖f p‖ * ‖(y.1 - x.1) p‖ := by
            rw [norm_mul]; rfl
        _ ≤ ‖f‖ * ‖y.1 - x.1‖ :=
            mul_le_mul (f.norm_coe_le_norm p) ((y.1 - x.1).norm_coe_le_norm p)
              (norm_nonneg _) (norm_nonneg _)
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
    rw [Real.norm_eq_abs] at hI
    have hta : |(t : ℝ) - -a| ≤ 2 * a := by
      rw [sub_neg_eq_add, abs_of_nonneg (by linarith [t.2.1])]
      linarith [t.2.2]
    exact hI.trans (mul_le_mul_of_nonneg_left hta (by positivity))
  have hDprod : 1 / 4 < Dx * Dy := by nlinarith
  rw [hquot, hsubD]
  calc |ρ * (-ρ * ∫ s in (-a)..(t : ℝ),
        Set.IccExtend hab f s * (Set.IccExtend hab y.1 s - Set.IccExtend hab x.1 s)) /
        (Dx * Dy)|
      = ρ ^ 2 * |∫ s in (-a)..(t : ℝ),
          Set.IccExtend hab f s * (Set.IccExtend hab y.1 s - Set.IccExtend hab x.1 s)| /
          (Dx * Dy) := by
        have hnum : ρ * (-ρ * ∫ s in (-a)..(t : ℝ),
            Set.IccExtend hab f s * (Set.IccExtend hab y.1 s - Set.IccExtend hab x.1 s)) =
            -(ρ ^ 2 * ∫ s in (-a)..(t : ℝ),
              Set.IccExtend hab f s * (Set.IccExtend hab y.1 s - Set.IccExtend hab x.1 s)) := by
          ring
        rw [hnum, abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ρ),
          abs_of_pos (mul_pos hDx0 hDy0)]
    _ ≤ (ρ ^ 2 * ((‖f‖ * ‖y.1 - x.1‖) * (2 * a))) / (1 / 4) := by
        gcongr
    _ = 8 * a * ρ ^ 2 * ‖f‖ * ‖y.1 - x.1‖ := by ring

/-- The Abel integral operator `Ω_M : B_M(0) → C([-a, a], ℝ)` is continuous. -/
theorem continuous_abelBallOp {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (f g : C(Set.Icc (-a) a, ℝ)) {ρ : ℝ} (hρ : 4 * a * (‖f‖ * M + ‖g‖) * |ρ| < 1) :
    Continuous (abelBallOp ha hM f g hρ) := by
  let L : ℝ≥0 := ⟨8 * a * ρ ^ 2 * ‖f‖, by positivity⟩
  refine (LipschitzWith.of_dist_le_mul (K := L) fun x y ↦ ?_).continuous
  rw [dist_eq_norm, Subtype.dist_eq, dist_comm, dist_eq_norm]
  exact norm_abelBallOp_sub_le ha hM f g hρ x y

/-- Discrepancy witness showing that under `0 < ρ < min (M / 2) (1 / (4 a (‖f‖ M + ‖g‖)))` with odd
`f, g ∈ C([-a, a], ℝ)`, an unrestricted function `x ∈ C([-a, a], ℝ)` outside `B_M(0)` can make the
Abel integral denominator vanish on `[-a, a]`, so `Ω(x)` cannot be defined on all of
`C([-a, a], ℝ)`. -/
theorem lemma2_1_unbounded_domain_counterexample :
    ∃ (a M : ℝ) (ha : 0 < a), 0 < M ∧
      ∃ (f g : C(Set.Icc (-a) a, ℝ)) (ρ : ℝ) (x : C(Set.Icc (-a) a, ℝ))
        (t₀ : Set.Icc (-a) a),
        IsOddIcc f ∧ IsOddIcc g ∧ 0 < ‖f‖ * M + ‖g‖ ∧ 0 < ρ ∧
        ρ < min (M / 2) (1 / (4 * a * (‖f‖ * M + ‖g‖))) ∧
        abelIntegralDenom (by linarith) f g ρ x t₀ = 0 ∧
        ¬ ∃ y : C(Set.Icc (-a) a, ℝ),
          ∀ t : Set.Icc (-a) a, abelIntegralDenom (by linarith) f g ρ x t * y t = ρ := by
  let f : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨fun t ↦ (t : ℝ), continuous_subtype_val⟩
  let g : C(Set.Icc (-1 : ℝ) 1, ℝ) := 0
  let x : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun t ↦ 24 * (t : ℝ), continuous_const.mul continuous_subtype_val⟩
  let t₀ : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
  have hf_norm : ‖f‖ = 1 := by
    apply le_antisymm
    · refine (f.norm_le zero_le_one).mpr fun t ↦ ?_
      rw [Real.norm_eq_abs]
      exact abs_le.mpr t.2
    · let t₁ : Set.Icc (-1 : ℝ) 1 := ⟨1, by norm_num, by norm_num⟩
      simpa [f, t₁] using f.norm_coe_le_norm t₁
  have hg_norm : ‖g‖ = 0 := norm_zero
  have hf_odd : IsOddIcc f := fun _ ↦ rfl
  have hg_odd : IsOddIcc g := isOddIcc_zero
  have hDenom : abelIntegralDenom (by norm_num) f g (1 / 8) x t₀ = 0 := by
    have hab : (-1 : ℝ) ≤ 1 := by norm_num
    rw [abelIntegralDenom_def]
    have hint : (∫ s in (-1 : ℝ)..(t₀ : ℝ),
        (Set.IccExtend hab f s * Set.IccExtend hab x s + Set.IccExtend hab g s)) =
        ∫ s in (-1 : ℝ)..0, (24 : ℝ) * s ^ 2 := by
      change (∫ s in (-1 : ℝ)..0, _) = _
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hs
      have hs' : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨hs.1, hs.2.trans (by norm_num)⟩
      simp only [Set.IccExtend_of_mem hab _ hs', f, x, g, ContinuousMap.coe_mk,
        ContinuousMap.zero_apply]
      ring
    rw [hint, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  refine ⟨1, 1, by norm_num, by norm_num, f, g, 1 / 8, x, t₀, hf_odd, hg_odd, ?_, by norm_num,
    ?_, hDenom, ?_⟩
  · rw [hf_norm, hg_norm]
    norm_num
  · rw [hf_norm, hg_norm]
    norm_num
  · rintro ⟨y, hy⟩
    have h0 := hy t₀
    rw [hDenom, zero_mul] at h0
    norm_num at h0

/-- Uniform supremum bound `‖Ω_M(x)‖ ≤ 2 |ρ|` for every `x ∈ B_M(0)`. -/
theorem norm_abelBallOp_le_two_abs {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (f g : C(Set.Icc (-a) a, ℝ)) {ρ : ℝ} (hρ : 4 * a * (‖f‖ * M + ‖g‖) * |ρ| < 1)
    (x : closedBallIcc a M) :
    ‖abelBallOp ha hM f g hρ x‖ ≤ 2 * |ρ| := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  rw [abelBallOp_apply, Real.norm_eq_abs]
  have hD := one_half_lt_abelIntegralDenom ha hM f g hρ x.2 t
  have hD0 : 0 < abelIntegralDenom (by linarith) f g ρ x.1 t := by linarith
  calc |ρ / abelIntegralDenom (by linarith) f g ρ x.1 t|
      = |ρ| / abelIntegralDenom (by linarith) f g ρ x.1 t := by
        rw [abs_div, abs_of_pos hD0]
    _ ≤ |ρ| / (1 / 2) :=
        div_le_div_of_nonneg_left (abs_nonneg ρ) (by norm_num) hD.le
    _ = 2 * |ρ| := by ring

/-- Uniform Lipschitz equicontinuity estimate
`|Ω_M(x)(t) - Ω_M(x)(ξ)| ≤ 4 ρ^2 (‖f‖ M + ‖g‖) |t - ξ|` for `x ∈ B_M(0)` and `t, ξ ∈ [-a, a]`. -/
theorem abs_abelBallOp_apply_sub_le {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (f g : C(Set.Icc (-a) a, ℝ)) {ρ : ℝ} (hρ : 4 * a * (‖f‖ * M + ‖g‖) * |ρ| < 1)
    (x : closedBallIcc a M) (t ξ : Set.Icc (-a) a) :
    |abelBallOp ha hM f g hρ x t - abelBallOp ha hM f g hρ x ξ| ≤
      4 * ρ ^ 2 * (‖f‖ * M + ‖g‖) * |(t : ℝ) - ξ| := by
  have hab : -a ≤ a := by linarith
  rw [abelBallOp_apply, abelBallOp_apply]
  let Dt := abelIntegralDenom hab f g ρ x.1 t
  let Dξ := abelIntegralDenom hab f g ρ x.1 ξ
  let ψ : ℝ → ℝ := fun s ↦
    Set.IccExtend hab f s * Set.IccExtend hab x.1 s + Set.IccExtend hab g s
  have hψ : Continuous ψ := continuous_abelIntegrand hab f g x.1
  have hDt : 1 / 2 < Dt := one_half_lt_abelIntegralDenom ha hM f g hρ x.2 t
  have hDξ : 1 / 2 < Dξ := one_half_lt_abelIntegralDenom ha hM f g hρ x.2 ξ
  have hDt0 : 0 < Dt := by linarith
  have hDξ0 : 0 < Dξ := by linarith
  have hsubD : Dξ - Dt = ρ * ∫ s in (ξ : ℝ)..(t : ℝ), ψ s := by
    have hadj := intervalIntegral.integral_interval_sub_left
      (hψ.intervalIntegrable (μ := volume) (-a) (t : ℝ))
      (hψ.intervalIntegrable (μ := volume) (-a) (ξ : ℝ))
    calc Dξ - Dt
        = ρ * ((∫ s in (-a)..(t : ℝ), ψ s) - ∫ s in (-a)..(ξ : ℝ), ψ s) := by
          simp only [Dt, Dξ, abelIntegralDenom_def, ψ]
          ring
      _ = ρ * ∫ s in (ξ : ℝ)..(t : ℝ), ψ s := by rw [hadj]
  have hquot : ρ / Dt - ρ / Dξ = ρ * (Dξ - Dt) / (Dt * Dξ) := by
    have h1 : Dt ≠ 0 := hDt0.ne'
    have h2 : Dξ ≠ 0 := hDξ0.ne'
    field_simp
  have hI : |∫ s in (ξ : ℝ)..(t : ℝ), ψ s| ≤ (‖f‖ * M + ‖g‖) * |(t : ℝ) - ξ| := by
    have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (ξ : ℝ)) (b := (t : ℝ))
      fun s _ ↦ norm_abelIntegrand_le hab f g x.2 s
    rwa [Real.norm_eq_abs] at hbnd
  have hDprod : 1 / 4 < Dt * Dξ := by nlinarith
  rw [hquot, hsubD]
  calc |ρ * (ρ * ∫ s in (ξ : ℝ)..(t : ℝ), ψ s) / (Dt * Dξ)|
      = ρ ^ 2 * |∫ s in (ξ : ℝ)..(t : ℝ), ψ s| / (Dt * Dξ) := by
        rw [← mul_assoc, ← sq, abs_div, abs_mul, abs_of_nonneg (sq_nonneg ρ),
          abs_of_pos (mul_pos hDt0 hDξ0)]
    _ ≤ (ρ ^ 2 * ((‖f‖ * M + ‖g‖) * |(t : ℝ) - ξ|)) / (1 / 4) := by
        gcongr
    _ = 4 * ρ ^ 2 * (‖f‖ * M + ‖g‖) * |(t : ℝ) - ξ| := by ring

/-- The image `Ω_M(B_M(0))` of the Abel integral operator has compact closure in
`C([-a, a], ℝ)`. -/
theorem isCompact_closure_range_abelBallOp {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (f g : C(Set.Icc (-a) a, ℝ)) {ρ : ℝ} (hρ : 4 * a * (‖f‖ * M + ‖g‖) * |ρ| < 1) :
    IsCompact (closure (Set.range (abelBallOp ha hM f g hρ))) := by
  let K : ℝ := 4 * ρ ^ 2 * (‖f‖ * M + ‖g‖)
  have hmod : Tendsto (fun u : ℝ ↦ K * u) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul K
  have hequi : Equicontinuous fun x ↦ ⇑(abelBallOp ha hM f g hρ x) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun u ↦ K * u) hmod _ fun t ξ x ↦ ?_
    rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
    exact abs_abelBallOp_apply_sub_le ha hM f g hρ x t ξ
  refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi fun t ↦ ?_
  refine ⟨Set.Icc (-(2 * |ρ|)) (2 * |ρ|), isCompact_Icc, fun x ↦ ?_⟩
  rw [Set.mem_Icc, ← abs_le, ← Real.norm_eq_abs]
  exact ((abelBallOp ha hM f g hρ x).norm_coe_le_norm t).trans
    (norm_abelBallOp_le_two_abs ha hM f g hρ x)

/-- Whenever `2 * |ρ| ≤ M`, the Abel integral operator maps `B_M(0)` into `B_M(0)`. -/
theorem abelBallOp_mem_closedBallIcc {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (f g : C(Set.Icc (-a) a, ℝ)) {ρ : ℝ} (hρ : 4 * a * (‖f‖ * M + ‖g‖) * |ρ| < 1)
    (hρM : 2 * |ρ| ≤ M) (x : closedBallIcc a M) :
    abelBallOp ha hM f g hρ x ∈ closedBallIcc a M :=
  mem_closedBallIcc.mpr ((norm_abelBallOp_le_two_abs ha hM f g hρ x).trans hρM)

/-- Restriction `Ω_E : B_M^E(0) → C([-a, a], ℝ)` of the Abel integral operator to the closed ball
`B_M^E(0)` of even continuous functions. -/
noncomputable def abelEvenBallOp {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (f g : C(Set.Icc (-a) a, ℝ)) {ρ : ℝ} (hρ : 4 * a * (‖f‖ * M + ‖g‖) * |ρ| < 1)
    (x : evenClosedBallIcc a M) : C(Set.Icc (-a) a, ℝ) :=
  abelBallOp ha hM f g hρ ⟨x.1, mem_closedBallIcc.mpr (mem_evenClosedBallIcc.mp x.2).1⟩

theorem abelEvenBallOp_def {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (f g : C(Set.Icc (-a) a, ℝ)) {ρ : ℝ} (hρ : 4 * a * (‖f‖ * M + ‖g‖) * |ρ| < 1)
    (x : evenClosedBallIcc a M) :
    abelEvenBallOp ha hM f g hρ x =
      abelBallOp ha hM f g hρ
        ⟨x.1, mem_closedBallIcc.mpr (mem_evenClosedBallIcc.mp x.2).1⟩ := by
  rfl

@[simp, grind =]
theorem abelEvenBallOp_apply {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (f g : C(Set.Icc (-a) a, ℝ)) {ρ : ℝ} (hρ : 4 * a * (‖f‖ * M + ‖g‖) * |ρ| < 1)
    (x : evenClosedBallIcc a M) (t : Set.Icc (-a) a) :
    abelEvenBallOp ha hM f g hρ x t = ρ / abelIntegralDenom (by linarith) f g ρ x.1 t := by
  rfl

/-- The restricted Abel integral operator `Ω_E : B_M^E(0) → C([-a, a], ℝ)` is continuous. -/
theorem continuous_abelEvenBallOp {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (f g : C(Set.Icc (-a) a, ℝ)) {ρ : ℝ} (hρ : 4 * a * (‖f‖ * M + ‖g‖) * |ρ| < 1) :
    Continuous (abelEvenBallOp ha hM f g hρ) :=
  (continuous_abelBallOp ha hM f g hρ).comp
    (Continuous.subtype_mk continuous_subtype_val
      fun x ↦ mem_closedBallIcc.mpr (mem_evenClosedBallIcc.mp x.2).1)

/-- The image `Ω_E(B_M^E(0))` of the restricted Abel integral operator has compact closure in
`C([-a, a], ℝ)`. -/
theorem isCompact_closure_range_abelEvenBallOp {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (f g : C(Set.Icc (-a) a, ℝ)) {ρ : ℝ} (hρ : 4 * a * (‖f‖ * M + ‖g‖) * |ρ| < 1) :
    IsCompact (closure (Set.range (abelEvenBallOp ha hM f g hρ))) := by
  refine (isCompact_closure_range_abelBallOp ha hM f g hρ).of_isClosed_subset
    isClosed_closure (closure_mono ?_)
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨x.1, mem_closedBallIcc.mpr (mem_evenClosedBallIcc.mp x.2).1⟩, rfl⟩

/-- When `f` and `g` are odd continuous functions on `[-a, a]` and `2 * |ρ| ≤ M`, the restricted
Abel integral operator `Ω_E` maps `B_M^E(0)` into `B_M^E(0)`. -/
theorem abelEvenBallOp_mem_evenClosedBallIcc {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    {f g : C(Set.Icc (-a) a, ℝ)} (hf : IsOddIcc f) (hg : IsOddIcc g)
    {ρ : ℝ} (hρ : 4 * a * (‖f‖ * M + ‖g‖) * |ρ| < 1) (hρM : 2 * |ρ| ≤ M)
    (x : evenClosedBallIcc a M) :
    abelEvenBallOp ha hM f g hρ x ∈ evenClosedBallIcc a M := by
  have hx_mem := mem_evenClosedBallIcc.mp x.2
  rw [mem_evenClosedBallIcc]
  refine ⟨mem_closedBallIcc.mp
    (abelBallOp_mem_closedBallIcc ha hM f g hρ hρM
      ⟨x.1, mem_closedBallIcc.mpr hx_mem.1⟩), ?_⟩
  rw [isEvenIcc_iff]
  intro t
  have hab : -a ≤ a := by linarith
  let h : C(Set.Icc (-a) a, ℝ) := f * x.1 + g
  have hh_odd : IsOddIcc h := (hf.mul_isEvenIcc hx_mem.2).add hg
  have hExt : Set.IccExtend hab h = fun s ↦
      Set.IccExtend hab f s * Set.IccExtend hab x.1 s + Set.IccExtend hab g s := by
    ext s
    rfl
  have hInt := hh_odd.integral_from_neg_eq_symm hab t
  rw [hExt] at hInt
  simp only [abelEvenBallOp_apply, abelIntegralDenom_def, hInt]

/-- Discrepancy witness showing that without assuming `IsOddIcc f` and `IsOddIcc g`, the restricted
Abel integral operator `Ω_E` need not map the even closed ball `B_M^E(0)` into `B_M^E(0)`, even
when `0 ≤ ρ < min (M / 2) (1 / (4 a (‖f‖ M + ‖g‖)))`. -/
theorem lemma2_3_without_odd_counterexample :
    ∃ (a M : ℝ) (ha : 0 < a) (hM : 0 < M) (f g : C(Set.Icc (-a) a, ℝ))
      (ρ : ℝ) (hρ : 4 * a * (‖f‖ * M + ‖g‖) * |ρ| < 1) (x : evenClosedBallIcc a M),
      0 < ‖f‖ * M + ‖g‖ ∧ 0 ≤ ρ ∧ ρ < min (M / 2) (1 / (4 * a * (‖f‖ * M + ‖g‖))) ∧
      abelEvenBallOp ha hM.le f g hρ x ∉ evenClosedBallIcc a M := by
  have ha : (0 : ℝ) < 1 := by norm_num
  have hM : (0 : ℝ) < 2 := by norm_num
  let f : C(Set.Icc (-1 : ℝ) 1, ℝ) := 0
  let g : C(Set.Icc (-1 : ℝ) 1, ℝ) := 1
  have _ : Nonempty (Set.Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  have hf_norm : ‖f‖ = 0 := norm_zero
  have hg_norm : ‖g‖ = 1 := norm_one
  have hρ : 4 * (1 : ℝ) * (‖f‖ * 2 + ‖g‖) * |(1 / 10 : ℝ)| < 1 := by
    rw [hf_norm, hg_norm]
    norm_num
  let x : evenClosedBallIcc 1 2 := ⟨0, zero_mem_evenClosedBallIcc hM.le⟩
  refine ⟨1, 2, ha, hM, f, g, 1 / 10, hρ, x, ?_, by norm_num, ?_, ?_⟩
  · rw [hf_norm, hg_norm]
    norm_num
  · rw [hf_norm, hg_norm]
    norm_num
  · intro hmem
    have heven : IsEvenIcc (abelEvenBallOp ha hM.le f g hρ x) :=
      (mem_evenClosedBallIcc.mp hmem).2
    let t₁ : Set.Icc (-1 : ℝ) 1 := ⟨1, by norm_num, by norm_num⟩
    have hval := heven t₁
    have hsymm : symmIcc t₁ = ⟨-1, Set.left_mem_Icc.mpr (by norm_num)⟩ := by
      ext
      simp [t₁]
    rw [hsymm, abelEvenBallOp_apply, abelEvenBallOp_apply, abelIntegralDenom_left] at hval
    have hD1 : abelIntegralDenom (by norm_num) f g (1 / 10) x.1 t₁ = 4 / 5 := by
      have hab : (-1 : ℝ) ≤ 1 := by norm_num
      rw [abelIntegralDenom_def]
      have hint : (∫ s in (-1 : ℝ)..(t₁ : ℝ),
          (Set.IccExtend hab f s * Set.IccExtend hab x.1 s + Set.IccExtend hab g s)) =
          ∫ _ in (-1 : ℝ)..1, (1 : ℝ) := by
        change (∫ s in (-1 : ℝ)..1, _) = _
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp [f, g, x, Set.IccExtend]
      rw [hint, intervalIntegral.integral_const]
      norm_num
    rw [hD1] at hval
    norm_num at hval

end Papers.arxiv_1707_02664
