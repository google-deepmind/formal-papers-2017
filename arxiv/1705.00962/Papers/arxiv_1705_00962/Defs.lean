module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahed Zulfeqarr, Amit Ujlayan, Priyanka
   Ahuja, "A new fractional derivative and its fractional integral with some example",
   arXiv:1705.00962v1, https://arxiv.org/abs/1705.00962v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Interval.Set.Basic

/-!
# Deformable Fractional Derivative: Definitions, Bridge, and Basic Properties

Formalizes the introduction, Section 1, and Section 2 of Fahed Zulfeqarr, Amit Ujlayan, and
Priyanka Ahuja, *"A new fractional derivative and its fractional integral with some example"*
(`arXiv:1705.00962v1`).

## Main declarations

* `deformableDiffQuot`, `HasDeformableDerivAt`, `DeformableDifferentiableAt`,
  `DeformableDifferentiableOn`, `deformableDeriv`, `iteratedDeformableDeriv`:
  the deformable difference quotient `((1 + ε * (1 - α)) * f (t + ε * α) - f t) / ε`,
  punctured-limit differentiability predicate, totalized derivative operator with `0`-fallback, and
  `k`-fold sequential deformable derivative.
* `IsLocallyBoundedAt`, `DeformableDifferentiableAt.isLocallyBoundedAt`,
  `isLocallyBoundedAt_of_deformableDifferentiableOn`,
  `exists_deformableDifferentiableAt_zero_not_isLocallyBoundedAt`:
  local boundedness from `α`-differentiability when `α ≠ 0`, and sharpness at `α = 0`.
* `HasDerivAt.hasDeformableDerivAt`, `deformableDeriv_eq_of_differentiableAt`,
  `DeformableDifferentiableAt.continuousAt`, `HasDeformableDerivAt.hasDerivAt`,
  `deformableDifferentiableAt_iff_differentiableAt`,
  `deformableDifferentiableOn_Ioo_iff_differentiableOn`, `deformableDifferentiableOn_Ioo_of_pos`:
  bridge between ordinary differentiability and `α`-differentiability, continuity, and order
  independence for `α > 0`.
* `HasHigherDeformableDerivAt`, `higherDeformableDeriv`,
  `higherDeformableDeriv_eq_of_differentiableAt`, `higherDeformableDeriv_eq_of_mem_Ioo`:
  higher-order extension for `α ∈ (n, n + 1]` via the fractional part `Int.fract α`.
* `deformableDeriv_linear_comb`, `deformableDeriv_sum`, `deformableDeriv_comp_deformableDeriv_eq`,
  `deformableDeriv_comm_at`, `deformableDeriv_comm`, `deformableDeriv_iteratedDeriv_comm`,
  `deformableDeriv_const`, `deformableDeriv_mul`, `deformableDeriv_mul_right`,
  `exists_deformableDeriv_mul_ne_leibniz`:
  linearity, finite-sum linearity, commutativity, constant rule, modified product rule, and
  failure of the ordinary Leibniz rule when `α ≠ 1`.
* `deformableDeriv_rpow`, `deformableDeriv_pow`, `deformableDeriv_exp`,
  `iteratedDeformableDeriv_exp`, `deformableDeriv_sin`, `deformableDeriv_cos`,
  `deformableDeriv_log`, `continuous_deformableDeriv_param`, `deformableDeriv_mem_uIcc`:
  deformable derivatives of elementary functions, parameter continuity, and convex-combination
  bounds.

## Source correspondence

* Introduction (Definition 0.1 and Remark 0.2):
  `deformableDiffQuot`, `HasDeformableDerivAt`, `DeformableDifferentiableAt`,
  `DeformableDifferentiableOn`, `deformableDeriv`, `iteratedDeformableDeriv`,
  `hasDeformableDerivAt_zero`, `deformableDeriv_zero`, `hasDeformableDerivAt_one_iff`,
  `deformableDeriv_one`, `iteratedDeformableDeriv_one_eq_iteratedDeriv`.
* Section 1 (Theorem 1.1, Lemma 1.2, Theorem 1.3, Corollary 1.4, Theorem 1.5, Remark 1.6, and
  Definition 1.7 higher-order extension):
  `HasDerivAt.hasDeformableDerivAt`, `deformableDeriv_eq_of_differentiableAt`, `IsLocallyBoundedAt`,
  `DeformableDifferentiableAt.isLocallyBoundedAt`,
  `isLocallyBoundedAt_of_deformableDifferentiableOn`, `DeformableDifferentiableAt.continuousAt`,
  `HasDeformableDerivAt.hasDerivAt`, `deriv_eq_of_deformableDifferentiableAt`,
  `deformableDifferentiableAt_iff_differentiableAt`, `deformableDifferentiableOn_Ioo_of_pos`,
  `HasHigherDeformableDerivAt`, `higherDeformableDeriv`,
  `higherDeformableDeriv_eq_of_differentiableAt`, `higherDeformableDeriv_eq_of_mem_Ioo`.
* Section 2 (Theorem 2.1 (a)-(d), Proposition 2.2, and parameter continuity / deformation):
  `deformableDeriv_linear_comb`, `deformableDeriv_sum`, `deformableDeriv_comm_at`,
  `deformableDeriv_comm`, `deformableDeriv_iteratedDeriv_comm`, `deformableDeriv_const`,
  `deformableDeriv_mul`, `deformableDeriv_mul_right`, `exists_deformableDeriv_mul_ne_leibniz`,
  `deformableDeriv_rpow`, `deformableDeriv_pow`, `deformableDeriv_exp`,
  `iteratedDeformableDeriv_exp`, `deformableDeriv_sin`, `deformableDeriv_cos`,
  `deformableDeriv_log`, `continuous_deformableDeriv_param`, `deformableDeriv_mem_uIcc`.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_1705_00962

/-! ### 1. Deformable Difference Quotient, Core Operators, and Endpoints -/

section CoreDefs

/-- The deformable difference quotient `((1 + ε * (1 - α)) * f (t + ε * α) - f t) / ε`
of order `α` for `f : ℝ → ℝ` at `t` with step `ε`. -/
noncomputable def deformableDiffQuot (α : ℝ) (f : ℝ → ℝ) (t ε : ℝ) : ℝ :=
  ((1 + ε * (1 - α)) * f (t + ε * α) - f t) / ε

/-- Definitional unfolding formula for `deformableDiffQuot`. -/
theorem deformableDiffQuot_def (α : ℝ) (f : ℝ → ℝ) (t ε : ℝ) :
    deformableDiffQuot α f t ε = ((1 + ε * (1 - α)) * f (t + ε * α) - f t) / ε := rfl

/-- Pointwise evaluation formula for `deformableDiffQuot`. -/
@[simp, grind =]
theorem deformableDiffQuot_apply (α : ℝ) (f : ℝ → ℝ) (t ε : ℝ) :
    deformableDiffQuot α f t ε = ((1 + ε * (1 - α)) * f (t + ε * α) - f t) / ε := rfl

/-- Expression for `deformableDiffQuot` in terms of `β` when `α + β = 1`. -/
theorem deformableDiffQuot_apply_of_add_eq_one {α β : ℝ} (hβ : α + β = 1) (f : ℝ → ℝ)
    (t ε : ℝ) :
    deformableDiffQuot α f t ε = ((1 + ε * β) * f (t + ε * α) - f t) / ε := by
  have h : 1 - α = β := by linarith
  rw [deformableDiffQuot_apply, h]

/-- `f : ℝ → ℝ` has deformable derivative `L` of order `α` at `t` if the deformable difference
quotient `deformableDiffQuot α f t ε` tends to `L` as `ε → 0` with `ε ≠ 0`. -/
def HasDeformableDerivAt (α : ℝ) (f : ℝ → ℝ) (L t : ℝ) : Prop :=
  Filter.Tendsto (deformableDiffQuot α f t) (nhdsWithin 0 {0}ᶜ) (nhds L)

/-- Definitional characterization of `HasDeformableDerivAt`. -/
theorem hasDeformableDerivAt_def {α : ℝ} {f : ℝ → ℝ} {L t : ℝ} :
    HasDeformableDerivAt α f L t ↔
      Filter.Tendsto (deformableDiffQuot α f t) (𝓝[≠] 0) (𝓝 L) := Iff.rfl

/-- Simp characterization of `HasDeformableDerivAt`. -/
@[simp, grind =]
theorem hasDeformableDerivAt_iff {α : ℝ} {f : ℝ → ℝ} {L t : ℝ} :
    HasDeformableDerivAt α f L t ↔
      Filter.Tendsto (deformableDiffQuot α f t) (𝓝[≠] 0) (𝓝 L) := Iff.rfl

/-- Difference-quotient characterization of `HasDeformableDerivAt` with `α + β = 1`. -/
theorem hasDeformableDerivAt_iff_of_add_eq_one {α β : ℝ} (hβ : α + β = 1) {f : ℝ → ℝ}
    {L t : ℝ} :
    HasDeformableDerivAt α f L t ↔
      Filter.Tendsto (fun ε : ℝ ↦ ((1 + ε * β) * f (t + ε * α) - f t) / ε)
        (𝓝[≠] 0) (𝓝 L) := by
  simp only [hasDeformableDerivAt_iff, ← deformableDiffQuot_apply_of_add_eq_one hβ]

/-- Uniqueness of the deformable derivative at `t`. -/
theorem HasDeformableDerivAt.unique {α : ℝ} {f : ℝ → ℝ} {L₁ L₂ t : ℝ}
    (h₁ : HasDeformableDerivAt α f L₁ t) (h₂ : HasDeformableDerivAt α f L₂ t) : L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

/-- `f : ℝ → ℝ` is `α`-differentiable at `t` if it admits a deformable derivative of order `α`
at `t`. -/
def DeformableDifferentiableAt (α : ℝ) (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ L, HasDeformableDerivAt α f L t

/-- Definitional characterization of `DeformableDifferentiableAt`. -/
theorem deformableDifferentiableAt_def {α : ℝ} {f : ℝ → ℝ} {t : ℝ} :
    DeformableDifferentiableAt α f t ↔ ∃ L, HasDeformableDerivAt α f L t := Iff.rfl

/-- Simp characterization of `DeformableDifferentiableAt`. -/
@[simp, grind =]
theorem deformableDifferentiableAt_iff {α : ℝ} {f : ℝ → ℝ} {t : ℝ} :
    DeformableDifferentiableAt α f t ↔ ∃ L, HasDeformableDerivAt α f L t := Iff.rfl

/-- Witness `DeformableDifferentiableAt` from `HasDeformableDerivAt`. -/
theorem HasDeformableDerivAt.deformableDifferentiableAt {α : ℝ} {f : ℝ → ℝ} {L t : ℝ}
    (h : HasDeformableDerivAt α f L t) : DeformableDifferentiableAt α f t :=
  ⟨L, h⟩

/-- `f : ℝ → ℝ` is `α`-differentiable on a set `s` if it is `α`-differentiable at every
point `t ∈ s`. -/
def DeformableDifferentiableOn (α : ℝ) (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, DeformableDifferentiableAt α f t

/-- Definitional characterization of `DeformableDifferentiableOn`. -/
theorem deformableDifferentiableOn_def {α : ℝ} {f : ℝ → ℝ} {s : Set ℝ} :
    DeformableDifferentiableOn α f s ↔ ∀ t ∈ s, DeformableDifferentiableAt α f t := Iff.rfl

/-- Simp characterization of `DeformableDifferentiableOn`. -/
@[simp, grind =]
theorem deformableDifferentiableOn_iff {α : ℝ} {f : ℝ → ℝ} {s : Set ℝ} :
    DeformableDifferentiableOn α f s ↔ ∀ t ∈ s, DeformableDifferentiableAt α f t := Iff.rfl

/-- Antitonicity of `DeformableDifferentiableOn` with respect to set inclusion. -/
theorem DeformableDifferentiableOn.mono {α : ℝ} {f : ℝ → ℝ} {s u : Set ℝ}
    (hf : DeformableDifferentiableOn α f u) (hsu : s ⊆ u) :
    DeformableDifferentiableOn α f s :=
  fun t ht ↦ hf t (hsu ht)

/-- The order-`α` deformable derivative of `f : ℝ → ℝ` at `t`, or `0` if `f` is not
`α`-differentiable at `t`. -/
noncomputable def deformableDeriv (α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical exact if h : DeformableDifferentiableAt α f t then h.choose else 0

/-- Explicit `if`-`then`-`else` unfolding formula for `deformableDeriv`. -/
theorem deformableDeriv_def (α : ℝ) (f : ℝ → ℝ) (t : ℝ)
    [Decidable (DeformableDifferentiableAt α f t)] :
    deformableDeriv α f t = if h : DeformableDifferentiableAt α f t then h.choose else 0 :=
  dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `deformableDeriv α f t` is the deformable derivative of `f` at `t` whenever
`DeformableDifferentiableAt α f t` holds. -/
theorem DeformableDifferentiableAt.hasDeformableDerivAt {α : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (h : DeformableDifferentiableAt α f t) :
    HasDeformableDerivAt α f (deformableDeriv α f t) t := by
  classical
  rw [deformableDeriv_def, dite_eq_left h]
  exact h.choose_spec

/-- Any order-`α` deformable derivative `L` of `f` at `t` equals `deformableDeriv α f t`. -/
theorem HasDeformableDerivAt.deformableDeriv {α : ℝ} {f : ℝ → ℝ} {L t : ℝ}
    (h : HasDeformableDerivAt α f L t) : deformableDeriv α f t = L :=
  h.deformableDifferentiableAt.hasDeformableDerivAt.unique h

/-- Equivalence between `HasDeformableDerivAt α f L t` and `α`-differentiability with value
`L`. -/
theorem hasDeformableDerivAt_iff_deformableDeriv {α : ℝ} {f : ℝ → ℝ} {L t : ℝ} :
    HasDeformableDerivAt α f L t ↔
      DeformableDifferentiableAt α f t ∧ deformableDeriv α f t = L := by
  refine ⟨fun h ↦ ⟨h.deformableDifferentiableAt, h.deformableDeriv⟩, ?_⟩
  rintro ⟨hf, rfl⟩
  exact hf.hasDeformableDerivAt

/-- Totalized fallback: `deformableDeriv α f t = 0` when `f` is not `α`-differentiable at `t`. -/
theorem deformableDeriv_zero_of_not_deformableDifferentiableAt {α : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (h : ¬ DeformableDifferentiableAt α f t) : deformableDeriv α f t = 0 := by
  classical
  rw [deformableDeriv_def, dite_eq_right h]

/-- Local germ invariance of `HasDeformableDerivAt`: if `f =ᶠ[𝓝 t] g`, then
`HasDeformableDerivAt α f L t` implies `HasDeformableDerivAt α g L t`. -/
theorem HasDeformableDerivAt.congr_of_eventuallyEq {α : ℝ} {f g : ℝ → ℝ} {L t : ℝ}
    (hf : HasDeformableDerivAt α f L t) (hfg : f =ᶠ[𝓝 t] g) :
    HasDeformableDerivAt α g L t := by
  have ht : f t = g t := hfg.eq_of_nhds
  have hshift : Filter.Tendsto (fun ε : ℝ ↦ t + ε * α) (𝓝[≠] 0) (𝓝 t) := by
    have hcont : Continuous (fun ε : ℝ ↦ t + ε * α) :=
      continuous_const.add (continuous_id.mul continuous_const)
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[≠] 0, f (t + ε * α) = g (t + ε * α) := hshift.eventually hfg
  rw [hasDeformableDerivAt_iff] at hf ⊢
  refine hf.congr' ?_
  filter_upwards [hev] with ε hε
  simp only [deformableDiffQuot_apply, hε, ht]

/-- Local germ invariance of `DeformableDifferentiableAt`. -/
theorem DeformableDifferentiableAt.congr_of_eventuallyEq {α : ℝ} {f g : ℝ → ℝ} {t : ℝ}
    (hf : DeformableDifferentiableAt α f t) (hfg : f =ᶠ[𝓝 t] g) :
    DeformableDifferentiableAt α g t :=
  let ⟨_, hL⟩ := hf
  (hL.congr_of_eventuallyEq hfg).deformableDifferentiableAt

/-- Local germ invariance of `deformableDeriv`. -/
theorem deformableDeriv_congr_of_eventuallyEq {α : ℝ} {f g : ℝ → ℝ} {t : ℝ}
    (hfg : f =ᶠ[𝓝 t] g) : deformableDeriv α f t = deformableDeriv α g t := by
  by_cases hf : DeformableDifferentiableAt α f t
  · exact (hf.hasDeformableDerivAt.congr_of_eventuallyEq hfg).deformableDeriv.symm
  · have hg : ¬ DeformableDifferentiableAt α g t :=
      fun h ↦ hf (h.congr_of_eventuallyEq hfg.symm)
    rw [deformableDeriv_zero_of_not_deformableDifferentiableAt hf,
      deformableDeriv_zero_of_not_deformableDifferentiableAt hg]

/-- The `k`-fold sequential order-`α` deformable derivative of `f : ℝ → ℝ`. -/
noncomputable def iteratedDeformableDeriv (α : ℝ) (k : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  (deformableDeriv α)^[k] f

/-- Definitional unfolding of `iteratedDeformableDeriv`. -/
theorem iteratedDeformableDeriv_def (α : ℝ) (k : ℕ) (f : ℝ → ℝ) :
    iteratedDeformableDeriv α k f = (deformableDeriv α)^[k] f := rfl

/-- The `0`-th sequential deformable derivative of `f` is `f`. -/
@[simp]
theorem iteratedDeformableDeriv_zero (α : ℝ) (f : ℝ → ℝ) :
    iteratedDeformableDeriv α 0 f = f := rfl

/-- The `1`-st sequential deformable derivative of `f` is `deformableDeriv α f`. -/
@[simp]
theorem iteratedDeformableDeriv_one (α : ℝ) (f : ℝ → ℝ) :
    iteratedDeformableDeriv α 1 f = deformableDeriv α f := rfl

/-- Step recurrence for `iteratedDeformableDeriv`. -/
@[simp]
theorem iteratedDeformableDeriv_succ (α : ℝ) (k : ℕ) (f : ℝ → ℝ) :
    iteratedDeformableDeriv α (k + 1) f =
      deformableDeriv α (iteratedDeformableDeriv α k f) :=
  Function.iterate_succ_apply' (deformableDeriv α) k f

/-- Pointwise evaluation of the step recurrence for `iteratedDeformableDeriv`. -/
theorem iteratedDeformableDeriv_succ_apply (α : ℝ) (k : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    iteratedDeformableDeriv α (k + 1) f t =
      deformableDeriv α (iteratedDeformableDeriv α k f) t := by
  rw [iteratedDeformableDeriv_succ]

/-- At `α = 0`, every function `f` has deformable derivative `f t` at `t`. -/
theorem hasDeformableDerivAt_zero (f : ℝ → ℝ) (t : ℝ) :
    HasDeformableDerivAt 0 f (f t) t := by
  rw [hasDeformableDerivAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hne : ε ≠ 0 := hε
  simp only [deformableDiffQuot_apply, mul_zero, add_zero, sub_zero, mul_one]
  field_simp [hne]
  ring

/-- At `α = 0`, every function `f` is `0`-differentiable at every `t : ℝ`. -/
theorem deformableDifferentiableAt_zero (f : ℝ → ℝ) (t : ℝ) :
    DeformableDifferentiableAt 0 f t :=
  (hasDeformableDerivAt_zero f t).deformableDifferentiableAt

/-- Compatibility at `α = 0`: `deformableDeriv 0 f t = f t`. -/
@[simp]
theorem deformableDeriv_zero (f : ℝ → ℝ) (t : ℝ) : deformableDeriv 0 f t = f t :=
  (hasDeformableDerivAt_zero f t).deformableDeriv

/-- Compatibility at `α = 1`: `HasDeformableDerivAt 1 f L t` coincides with `HasDerivAt f L t`. -/
theorem hasDeformableDerivAt_one_iff {f : ℝ → ℝ} {L t : ℝ} :
    HasDeformableDerivAt 1 f L t ↔ HasDerivAt f L t := by
  rw [hasDeformableDerivAt_iff, hasDerivAt_iff_tendsto_slope_zero]
  refine Filter.tendsto_congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  simp only [deformableDiffQuot_apply, sub_self, mul_zero, add_zero, one_mul, mul_one,
    smul_eq_mul, div_eq_inv_mul]

/-- At `α = 1`, `DeformableDifferentiableAt 1 f t` coincides with `DifferentiableAt ℝ f t`. -/
theorem deformableDifferentiableAt_one_iff {f : ℝ → ℝ} {t : ℝ} :
    DeformableDifferentiableAt 1 f t ↔ DifferentiableAt ℝ f t := by
  simp only [deformableDifferentiableAt_iff, hasDeformableDerivAt_one_iff]
  exact ⟨fun ⟨L, hL⟩ ↦ hL.differentiableAt, fun h ↦ ⟨deriv f t, h.hasDerivAt⟩⟩

/-- Compatibility at `α = 1`: `deformableDeriv 1 f t = deriv f t`. -/
@[simp]
theorem deformableDeriv_one (f : ℝ → ℝ) (t : ℝ) : deformableDeriv 1 f t = deriv f t := by
  by_cases hf : DifferentiableAt ℝ f t
  · exact ((hasDeformableDerivAt_one_iff).mpr hf.hasDerivAt).deformableDeriv
  · have hnd : ¬ DeformableDifferentiableAt 1 f t :=
      fun h ↦ hf (deformableDifferentiableAt_one_iff.mp h)
    rw [deformableDeriv_zero_of_not_deformableDifferentiableAt hnd,
      deriv_zero_of_not_differentiableAt hf]

/-- For every `k : ℕ`, `iteratedDeformableDeriv 1 k f = iteratedDeriv k f`. -/
theorem iteratedDeformableDeriv_one_eq_iteratedDeriv (k : ℕ) (f : ℝ → ℝ) :
    iteratedDeformableDeriv 1 k f = iteratedDeriv k f := by
  induction k with
  | zero => simp
  | succ k ih =>
    ext t
    rw [iteratedDeformableDeriv_succ_apply, ih, deformableDeriv_one, iteratedDeriv_succ]

end CoreDefs

/-! ### 2. Preliminary Results (Section 1) -/

section PreliminaryResults

private lemma tendsto_shift_nhdsNE (t α : ℝ) :
    Filter.Tendsto (fun ε : ℝ ↦ t + ε * α) (𝓝[≠] 0) (𝓝 t) := by
  have hc : Continuous (fun ε : ℝ ↦ t + ε * α) :=
    continuous_const.add (continuous_id.mul continuous_const)
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_scale_nhdsNE {α : ℝ} (hα : α ≠ 0) :
    Filter.Tendsto (fun ε : ℝ ↦ ε * α) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (fun ε : ℝ ↦ ε * α) := continuous_id.mul continuous_const
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact mul_ne_zero hε hα

/-- **Differentiability implies `α`-differentiability**: if `HasDerivAt f d t`, then for any
`α : ℝ`, `f` has deformable derivative `(1 - α) * f t + α * d` at `t`. -/
theorem HasDerivAt.hasDeformableDerivAt {f : ℝ → ℝ} {d t : ℝ} (hf : HasDerivAt f d t)
    (α : ℝ) : HasDeformableDerivAt α f ((1 - α) * f t + α * d) t := by
  rw [hasDeformableDerivAt_iff]
  have hf_lim : Filter.Tendsto (fun ε : ℝ ↦ f (t + ε * α)) (𝓝[≠] 0) (𝓝 (f t)) :=
    hf.continuousAt.tendsto.comp (tendsto_shift_nhdsNE t α)
  have hdiff_lim :
      Filter.Tendsto (fun ε : ℝ ↦ (f (t + ε * α) - f t) / ε) (𝓝[≠] 0) (𝓝 (α * d)) := by
    by_cases hα : α = 0
    · subst hα
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      simp
    · have hslope : Filter.Tendsto (fun u : ℝ ↦ (f (t + u) - f t) / u) (𝓝[≠] 0) (𝓝 d) := by
        simpa [div_eq_inv_mul, smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hf
      have hcomp := (tendsto_const_nhds (x := α)).mul (hslope.comp (tendsto_scale_nhdsNE hα))
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : ε ≠ 0 := hε
      simp only [Function.comp_def]
      field_simp [hε0, hα]
  have hcomb := ((tendsto_const_nhds (x := 1 - α)).mul hf_lim).add hdiff_lim
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := hε
  simp only [deformableDiffQuot_apply]
  field_simp [hε0]
  ring

/-- If `f` is differentiable at `t`, then `f` is `α`-differentiable at `t` for every `α : ℝ`. -/
theorem DifferentiableAt.deformableDifferentiableAt {f : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (α : ℝ) : DeformableDifferentiableAt α f t :=
  HasDerivAt.hasDeformableDerivAt hf.hasDerivAt α |>.deformableDifferentiableAt

/-- Under ordinary differentiability at `t`,
`deformableDeriv α f t = (1 - α) * f t + α * deriv f t`. -/
theorem deformableDeriv_eq_of_differentiableAt (α : ℝ) {f : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) :
    deformableDeriv α f t = (1 - α) * f t + α * deriv f t :=
  (HasDerivAt.hasDeformableDerivAt hf.hasDerivAt α).deformableDeriv

/-- Variant of `deformableDeriv_eq_of_differentiableAt` using `β` with `α + β = 1`. -/
theorem deformableDeriv_eq_of_differentiableAt_of_add_eq_one {α β : ℝ} (hβ : α + β = 1)
    {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    deformableDeriv α f t = β * f t + α * deriv f t := by
  have h : 1 - α = β := by linarith
  rw [deformableDeriv_eq_of_differentiableAt α hf, h]

/-- Open-interval specialization of `deformableDeriv_eq_of_differentiableAt`. -/
theorem deformableDeriv_eq_of_differentiableOn_Ioo (α : ℝ) {f : ℝ → ℝ} {a b t : ℝ}
    (hf : DifferentiableOn ℝ f (Set.Ioo a b)) (ht : t ∈ Set.Ioo a b) :
    deformableDeriv α f t = (1 - α) * f t + α * deriv f t :=
  deformableDeriv_eq_of_differentiableAt α ((hf t ht).differentiableAt (isOpen_Ioo.mem_nhds ht))

/-- `f : ℝ → ℝ` is locally bounded at `t` if there exist `M > 0` and `δ > 0` such that
`|f (t + ε)| ≤ M` whenever `|ε| < δ`. -/
def IsLocallyBoundedAt (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ M > 0, ∃ δ > 0, ∀ ε, |ε| < δ → |f (t + ε)| ≤ M

/-- Definitional characterization of `IsLocallyBoundedAt`. -/
theorem isLocallyBoundedAt_def (f : ℝ → ℝ) (t : ℝ) :
    IsLocallyBoundedAt f t ↔ ∃ M > 0, ∃ δ > 0, ∀ ε, |ε| < δ → |f (t + ε)| ≤ M :=
  Iff.rfl

/-- Simp characterization of `IsLocallyBoundedAt`. -/
@[simp, grind =]
theorem isLocallyBoundedAt_iff (f : ℝ → ℝ) (t : ℝ) :
    IsLocallyBoundedAt f t ↔ ∃ M > 0, ∃ δ > 0, ∀ ε, |ε| < δ → |f (t + ε)| ≤ M :=
  Iff.rfl

/-- **Local boundedness**: if `α ≠ 0` and `f` is `α`-differentiable at `t`, then `f` is locally
bounded at `t`. -/
theorem DeformableDifferentiableAt.isLocallyBoundedAt {α : ℝ} (hα : α ≠ 0) {f : ℝ → ℝ} {t : ℝ}
    (hf : DeformableDifferentiableAt α f t) : IsLocallyBoundedAt f t := by
  obtain ⟨L, hL⟩ := hf
  rw [hasDeformableDerivAt_iff] at hL
  have hball : ∀ᶠ ε in 𝓝[≠] 0, dist (deformableDiffQuot α f t ε) L < 1 :=
    hL (Metric.ball_mem_nhds L zero_lt_one)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hball
  obtain ⟨δ₀, hδ₀, hball'⟩ := hball
  have h1 : 0 < (2 * (1 + |1 - α|))⁻¹ := by positivity
  set δ₁ : ℝ := min δ₀ (2 * (1 + |1 - α|))⁻¹
  have hδ₁ : 0 < δ₁ := lt_min hδ₀ h1
  set M : ℝ := max (|f t| + 1) (2 * (δ₁ * (1 + |L|) + |f t|))
  have hM : 0 < M := lt_max_of_lt_left (by positivity)
  refine ⟨M, hM, δ₁ * |α|, mul_pos hδ₁ (abs_pos.mpr hα), fun η hη ↦ ?_⟩
  by_cases hη0 : η = 0
  · subst hη0
    simp only [add_zero]
    exact le_trans (le_add_of_nonneg_right zero_le_one) (le_max_left _ _)
  · set ε : ℝ := η / α
    have hε0 : ε ≠ 0 := div_ne_zero hη0 hα
    have hε_abs : |ε| < δ₁ := by
      rw [abs_div]
      exact (div_lt_iff₀ (abs_pos.mpr hα)).mpr hη
    have hε_lt₀ : |ε| < δ₀ := lt_of_lt_of_le hε_abs (min_le_left _ _)
    have hdist : dist (deformableDiffQuot α f t ε) L < 1 :=
      hball' (by simpa [Real.dist_eq] using hε_lt₀) hε0
    have hdiff_bound : |((1 + ε * (1 - α)) * f (t + η) - f t) / ε - L| ≤ 1 := by
      have hmul : ε * α = η := div_mul_cancel₀ η hα
      simpa [deformableDiffQuot_apply, Real.dist_eq, hmul] using hdist.le
    have hnum_bound : |(1 + ε * (1 - α)) * f (t + η)| ≤ |ε| * (1 + |L|) + |f t| := by
      have h1_mul : |(1 + ε * (1 - α)) * f (t + η) - f t - ε * L| ≤ |ε| := by
        have : |(1 + ε * (1 - α)) * f (t + η) - f t - ε * L| =
            |ε| * |((1 + ε * (1 - α)) * f (t + η) - f t) / ε - L| := by
          rw [← abs_mul]
          congr 1
          field_simp [hε0]
        rw [this]
        calc
          |ε| * |((1 + ε * (1 - α)) * f (t + η) - f t) / ε - L|
              ≤ |ε| * 1 := mul_le_mul_of_nonneg_left hdiff_bound (abs_nonneg ε)
          _ = |ε| := mul_one _
      have htri1 : |(1 + ε * (1 - α)) * f (t + η)| - |f t + ε * L| ≤
          |(1 + ε * (1 - α)) * f (t + η) - (f t + ε * L)| := abs_sub_abs_le_abs_sub _ _
      have htri2 : |f t + ε * L| ≤ |f t| + |ε * L| := abs_add_le _ _
      have hsub_eq : (1 + ε * (1 - α)) * f (t + η) - (f t + ε * L) =
          (1 + ε * (1 - α)) * f (t + η) - f t - ε * L := by ring
      rw [hsub_eq] at htri1
      rw [abs_mul] at htri2
      linarith
    have hden_ge : (1 / 2 : ℝ) ≤ |1 + ε * (1 - α)| := by
      have hε_small : |ε * (1 - α)| ≤ 1 / 2 := by
        rw [abs_mul]
        have hle1 : |ε| ≤ (2 * (1 + |1 - α|))⁻¹ := (lt_of_lt_of_le hε_abs (min_le_right _ _)).le
        calc
          |ε| * |1 - α| ≤ (2 * (1 + |1 - α|))⁻¹ * |1 - α| :=
            mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
          _ ≤ 1 / 2 := by
            rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
            linarith [abs_nonneg (1 - α)]
      have htri : (1 : ℝ) - |ε * (1 - α)| ≤ |1 + ε * (1 - α)| := by
        simpa [sub_neg_eq_add] using abs_sub_abs_le_abs_sub (1 : ℝ) (-(ε * (1 - α)))
      linarith
    have hf_eta : |f (t + η)| ≤ 2 * (δ₁ * (1 + |L|) + |f t|) := by
      have hden_pos : 0 < |1 + ε * (1 - α)| := lt_of_lt_of_le (by norm_num) hden_ge
      rw [abs_mul] at hnum_bound
      calc
        |f (t + η)| = (|1 + ε * (1 - α)| * |f (t + η)|) / |1 + ε * (1 - α)| := by
          field_simp [hden_pos.ne']
        _ ≤ (|ε| * (1 + |L|) + |f t|) / (1 / 2 : ℝ) := by
          exact div_le_div₀ (by positivity) hnum_bound (by norm_num) hden_ge
        _ = 2 * (|ε| * (1 + |L|) + |f t|) := by ring
        _ ≤ 2 * (δ₁ * (1 + |L|) + |f t|) := by gcongr
    exact le_trans hf_eta (le_max_right _ _)

/-- Open-interval specialization of local boundedness for `α ∈ (0, 1]`. -/
theorem isLocallyBoundedAt_of_deformableDifferentiableOn {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {f : ℝ → ℝ} {a b t : ℝ} (hf : DeformableDifferentiableOn α f (Set.Ioo a b))
    (ht : t ∈ Set.Ioo a b) :
    IsLocallyBoundedAt f t ∧
      ∃ M > 0, ∃ δ > 0, ∀ ε, |ε| < δ → t + ε ∈ Set.Ioo a b ∧ |f (t + ε)| ≤ M := by
  have hloc : IsLocallyBoundedAt f t :=
    DeformableDifferentiableAt.isLocallyBoundedAt hα.1.ne' (hf t ht)
  obtain ⟨M, hM, δ₀, hδ₀, hbd⟩ := hloc
  set δ : ℝ := min δ₀ (min (t - a) (b - t))
  have hδ : 0 < δ := lt_min hδ₀ (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))
  refine ⟨⟨M, hM, δ₀, hδ₀, hbd⟩, M, hM, δ, hδ,
    fun ε hε ↦ ⟨⟨?_, ?_⟩, hbd ε (lt_of_lt_of_le hε (min_le_left _ _))⟩⟩
  · have hε_left : |ε| < t - a := lt_of_lt_of_le hε ((min_le_right _ _).trans (min_le_left _ _))
    linarith [(abs_lt.mp hε_left).1]
  · have hε_right : |ε| < b - t := lt_of_lt_of_le hε ((min_le_right _ _).trans (min_le_right _ _))
    linarith [(abs_lt.mp hε_right).2]

/-- Sharpness of local boundedness at `α = 0`: `fun x ↦ x⁻¹` is `0`-differentiable at `0`,
yet not locally bounded at `0`. -/
theorem exists_deformableDifferentiableAt_zero_not_isLocallyBoundedAt :
    ∃ f : ℝ → ℝ, DeformableDifferentiableAt 0 f 0 ∧ ¬ IsLocallyBoundedAt f 0 := by
  refine ⟨fun x ↦ x⁻¹, deformableDifferentiableAt_zero _ _, ?_⟩
  rintro ⟨M, hM, δ, hδ, hbd⟩
  set ε : ℝ := min (δ / 2) ((2 * M)⁻¹)
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (inv_pos.mpr (by positivity))
  have hε_lt : |ε| < δ := by
    rw [abs_of_pos hε_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hle := hbd ε hε_lt
  rw [zero_add, abs_inv, abs_of_pos hε_pos] at hle
  have hε_le : ε ≤ (2 * M)⁻¹ := min_le_right _ _
  have h2M : 0 < 2 * M := by positivity
  have hge : 2 * M ≤ ε⁻¹ := (le_inv_comm₀ hε_pos h2M).mp hε_le
  linarith

/-- **Theorem 1.3**: if `α ≠ 0` and `f` is `α`-differentiable at `t`, then `f` is
continuous at `t`. -/
theorem DeformableDifferentiableAt.continuousAt {α : ℝ} (hα : α ≠ 0) {f : ℝ → ℝ} {t : ℝ}
    (hf : DeformableDifferentiableAt α f t) : ContinuousAt f t := by
  obtain ⟨M, _, δ, hδ, hbd⟩ := DeformableDifferentiableAt.isLocallyBoundedAt hα hf
  obtain ⟨L, hL⟩ := hf
  rw [hasDeformableDerivAt_iff] at hL
  have hscale : Filter.Tendsto (fun η : ℝ ↦ η / α) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun η : ℝ ↦ η / α) := continuous_id.div_const α
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact div_ne_zero hη hα
  have hlim_eps : Filter.Tendsto (fun η : ℝ ↦ (η / α) * deformableDiffQuot α f t (η / α))
      (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Filter.Tendsto (fun η : ℝ ↦ η / α) (𝓝[≠] 0) (𝓝 0) :=
      hscale.mono_right nhdsWithin_le_nhds
    simpa using h0.mul (hL.comp hscale)
  have hlim_rem : Filter.Tendsto (fun η : ℝ ↦ (1 - α) * (η / α) * f (t + η)) (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ η in 𝓝[≠] 0, ‖(1 - α) * (η / α) * f (t + η)‖ ≤
        (|1 - α| / |α| * M) * |η| := by
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨δ, hδ, fun η hη _ ↦ ?_⟩
      have hη_abs : |η| < δ := by simpa [Real.dist_eq] using hη
      have hfη : |f (t + η)| ≤ M := hbd η hη_abs
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div]
      calc
        |1 - α| * (|η| / |α|) * |f (t + η)|
            ≤ |1 - α| * (|η| / |α|) * M := by gcongr
        _ = (|1 - α| / |α| * M) * |η| := by ring
    have hzero : Filter.Tendsto (fun η : ℝ ↦ (|1 - α| / |α| * M) * |η|) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun η : ℝ ↦ (|1 - α| / |α| * M) * |η|) :=
        continuous_const.mul continuous_abs
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
  have hsub : Filter.Tendsto (fun η : ℝ ↦ f (t + η) - f t) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Filter.Tendsto
        (fun η : ℝ ↦ (η / α) * deformableDiffQuot α f t (η / α) -
          (1 - α) * (η / α) * f (t + η)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using hlim_eps.sub hlim_rem
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη0 : η ≠ 0 := hη
    simp only [deformableDiffQuot_apply]
    have hmul : (η / α) * α = η := div_mul_cancel₀ η hα
    rw [hmul]
    field_simp [hη0, hα]
    ring
  have hadd : Filter.Tendsto (fun η : ℝ ↦ f (t + η)) (𝓝[≠] 0) (𝓝 (f t)) := by
    simpa using hsub.add (tendsto_const_nhds (x := f t))
  rw [continuousAt_iff_continuous_left'_right']
  have hwithin : Filter.Tendsto f (𝓝[≠] t) (𝓝 (f t)) := by
    have hshift : Filter.Tendsto (fun x : ℝ ↦ x - t) (𝓝[≠] t) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun x : ℝ ↦ x - t) := continuous_id.sub continuous_const
        simpa using (hc.tendsto t).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact sub_ne_zero.mpr hx
    exact (hadd.comp hshift).congr (fun x ↦ by simp)
  exact ⟨hwithin.mono_left (nhdsLT_le_nhdsNE t), hwithin.mono_left (nhdsGT_le_nhdsNE t)⟩

/-- Specialization of `DeformableDifferentiableAt.continuousAt` to `α ∈ (0, 1]`. -/
theorem DeformableDifferentiableAt.continuousAt_of_mem_Ioc {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {f : ℝ → ℝ} {t : ℝ} (hf : DeformableDifferentiableAt α f t) : ContinuousAt f t :=
  hf.continuousAt hα.1.ne'

/-- On `(a, b)`, `DeformableDifferentiableOn α f (Set.Ioo a b)` implies `ContinuousOn` when
`α ∈ (0, 1]`. -/
theorem continuousOn_Ioo_of_deformableDifferentiableOn {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {f : ℝ → ℝ} {a b : ℝ} (hf : DeformableDifferentiableOn α f (Set.Ioo a b)) :
    ContinuousOn f (Set.Ioo a b) :=
  fun t ht ↦ ((hf t ht).continuousAt hα.1.ne').continuousWithinAt

/-- **Corollary 1.4**: if `α ≠ 0` and `HasDeformableDerivAt α f L t`, then
`HasDerivAt f ((L - (1 - α) * f t) / α) t`. -/
theorem HasDeformableDerivAt.hasDerivAt {α : ℝ} (hα : α ≠ 0) {f : ℝ → ℝ} {L t : ℝ}
    (hf : HasDeformableDerivAt α f L t) : HasDerivAt f ((L - (1 - α) * f t) / α) t := by
  have hcont : ContinuousAt f t := hf.deformableDifferentiableAt.continuousAt hα
  rw [hasDeformableDerivAt_iff] at hf
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hscale : Filter.Tendsto (fun u : ℝ ↦ u / α) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun u : ℝ ↦ u / α) := continuous_id.div_const α
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact div_ne_zero hu hα
  have hshift : Filter.Tendsto (fun u : ℝ ↦ t + u) (𝓝[≠] 0) (𝓝 t) :=
    tendsto_shift_nhdsNE t 1 |>.congr (fun u ↦ by simp)
  have hlim_f : Filter.Tendsto (fun u : ℝ ↦ f (t + u)) (𝓝[≠] 0) (𝓝 (f t)) :=
    hcont.tendsto.comp hshift
  have hlim : Filter.Tendsto
      (fun u : ℝ ↦ (deformableDiffQuot α f t (u / α) - (1 - α) * f (t + u)) / α)
      (𝓝[≠] 0) (𝓝 ((L - (1 - α) * f t) / α)) :=
    ((hf.comp hscale).sub ((tendsto_const_nhds (x := 1 - α)).mul hlim_f)).div_const α
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu0 : u ≠ 0 := hu
  simp only [deformableDiffQuot_apply, smul_eq_mul]
  have hmul : (u / α) * α = u := div_mul_cancel₀ u hα
  rw [hmul]
  field_simp [hu0, hα]
  ring

/-- For `α ≠ 0`, `α`-differentiability at `t` implies ordinary differentiability at `t`. -/
theorem DeformableDifferentiableAt.differentiableAt {α : ℝ} (hα : α ≠ 0) {f : ℝ → ℝ} {t : ℝ}
    (hf : DeformableDifferentiableAt α f t) : DifferentiableAt ℝ f t :=
  (hf.hasDeformableDerivAt.hasDerivAt hα).differentiableAt

/-- For `α ≠ 0`, if `f` is `α`-differentiable at `t`, then
`deriv f t = (deformableDeriv α f t - (1 - α) * f t) / α`. -/
theorem deriv_eq_of_deformableDifferentiableAt {α : ℝ} (hα : α ≠ 0) {f : ℝ → ℝ} {t : ℝ}
    (hf : DeformableDifferentiableAt α f t) :
    deriv f t = (deformableDeriv α f t - (1 - α) * f t) / α :=
  (hf.hasDeformableDerivAt.hasDerivAt hα).deriv

/-- On `(a, b)`, `DeformableDifferentiableOn α f (Set.Ioo a b)` implies `DifferentiableOn` when
`α ∈ (0, 1]`. -/
theorem differentiableOn_Ioo_of_deformableDifferentiableOn {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {f : ℝ → ℝ} {a b : ℝ} (hf : DeformableDifferentiableOn α f (Set.Ioo a b)) :
    DifferentiableOn ℝ f (Set.Ioo a b) :=
  fun t ht ↦ ((hf t ht).differentiableAt hα.1.ne').differentiableWithinAt

/-- **Theorem 1.5**: for `α ≠ 0`, `DeformableDifferentiableAt α f t ↔
DifferentiableAt ℝ f t`. -/
theorem deformableDifferentiableAt_iff_differentiableAt {α : ℝ} (hα : α ≠ 0) {f : ℝ → ℝ}
    {t : ℝ} : DeformableDifferentiableAt α f t ↔ DifferentiableAt ℝ f t :=
  ⟨fun hf ↦ hf.differentiableAt hα, fun hf ↦ DifferentiableAt.deformableDifferentiableAt hf α⟩

/-- Open-interval equivalence between `DeformableDifferentiableOn` and `DifferentiableOn` for
`α ∈ (0, 1]`. -/
theorem deformableDifferentiableOn_Ioo_iff_differentiableOn {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {f : ℝ → ℝ} {a b : ℝ} :
    DeformableDifferentiableOn α f (Set.Ioo a b) ↔ DifferentiableOn ℝ f (Set.Ioo a b) := by
  refine ⟨fun hf ↦ differentiableOn_Ioo_of_deformableDifferentiableOn hα hf, fun hf t ht ↦ ?_⟩
  exact DifferentiableAt.deformableDifferentiableAt
    ((hf t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)) α

/-- **Remark 1.6**: existence of the `α₁`-derivative on `(a, b)` for one `α₁ > 0`
implies existence of the `α₂`-derivative on `(a, b)` for every `α₂ : ℝ`. -/
theorem deformableDifferentiableOn_Ioo_of_pos {α₁ : ℝ} (hα₁ : 0 < α₁) {f : ℝ → ℝ} {a b : ℝ}
    (hf : DeformableDifferentiableOn α₁ f (Set.Ioo a b)) (α₂ : ℝ) :
    DeformableDifferentiableOn α₂ f (Set.Ioo a b) := fun t ht ↦
  DifferentiableAt.deformableDifferentiableAt
    (DeformableDifferentiableAt.differentiableAt hα₁.ne' (hf t ht)) α₂

/-- Higher-order `HasDeformableDerivAt` for `α ∈ (n, n + 1]`, defined via `Int.fract α` acting on
the `n`-th ordinary iterated derivative `iteratedDeriv n f`. -/
def HasHigherDeformableDerivAt (n : ℕ) (α : ℝ) (f : ℝ → ℝ) (L t : ℝ) : Prop :=
  HasDeformableDerivAt (Int.fract α) (iteratedDeriv n f) L t

/-- Definitional characterization of `HasHigherDeformableDerivAt`. -/
theorem hasHigherDeformableDerivAt_def (n : ℕ) (α : ℝ) (f : ℝ → ℝ) (L t : ℝ) :
    HasHigherDeformableDerivAt n α f L t ↔
      HasDeformableDerivAt (Int.fract α) (iteratedDeriv n f) L t := Iff.rfl

/-- Exact limit characterization of `HasHigherDeformableDerivAt` for the higher-order
extension. -/
theorem hasHigherDeformableDerivAt_iff_tendsto (n : ℕ) (α : ℝ) (f : ℝ → ℝ) (L t : ℝ) :
    HasHigherDeformableDerivAt n α f L t ↔
      Filter.Tendsto
        (fun ε : ℝ ↦
          ((1 + ε * (1 - Int.fract α)) * iteratedDeriv n f (t + ε * Int.fract α) -
            iteratedDeriv n f t) / ε)
        (𝓝[≠] 0) (𝓝 L) := by
  simp only [hasHigherDeformableDerivAt_def, hasDeformableDerivAt_iff]
  rfl

/-- Higher-order deformable derivative operator `higherDeformableDeriv n α f t`, defined via
`deformableDeriv (Int.fract α) (iteratedDeriv n f) t`. -/
noncomputable def higherDeformableDeriv (n : ℕ) (α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  deformableDeriv (Int.fract α) (iteratedDeriv n f) t

/-- Definitional unfolding of `higherDeformableDeriv`. -/
theorem higherDeformableDeriv_def (n : ℕ) (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    higherDeformableDeriv n α f t = deformableDeriv (Int.fract α) (iteratedDeriv n f) t := rfl

/-- Reduction of `higherDeformableDeriv` to ordinary iterated derivatives when `iteratedDeriv n f`
is differentiable at `t`. -/
theorem higherDeformableDeriv_eq_of_differentiableAt (n : ℕ) (α : ℝ) {f : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ (iteratedDeriv n f) t) :
    higherDeformableDeriv n α f t =
      (1 - Int.fract α) * iteratedDeriv n f t + Int.fract α * iteratedDeriv (n + 1) f t := by
  rw [higherDeformableDeriv_def, deformableDeriv_eq_of_differentiableAt _ hf, iteratedDeriv_succ]

/-- Explicit reduction of `higherDeformableDeriv` when `α ∈ (n, n + 1)`. -/
theorem higherDeformableDeriv_eq_of_mem_Ioo {n : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ioo (n : ℝ) (n + 1)) {f : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ (iteratedDeriv n f) t) :
    higherDeformableDeriv n α f t =
      ((n : ℝ) + 1 - α) * iteratedDeriv n f t + (α - n) * iteratedDeriv (n + 1) f t := by
  have hfloor : ⌊α⌋ = (n : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast hα.1.le, by exact_mod_cast hα.2⟩
  have hfract : Int.fract α = α - n := by
    rw [Int.fract, hfloor, Int.cast_natCast]
  rw [higherDeformableDeriv_eq_of_differentiableAt n α hf, hfract]
  ring

end PreliminaryResults

/-! ### 3. Basic Properties and Elementary Functions (Section 2) -/

section BasicProperties

/-- Pointwise addition rule for `HasDeformableDerivAt`. -/
theorem HasDeformableDerivAt.add {α : ℝ} {f g : ℝ → ℝ} {Lf Lg t : ℝ}
    (hf : HasDeformableDerivAt α f Lf t) (hg : HasDeformableDerivAt α g Lg t) :
    HasDeformableDerivAt α (fun s ↦ f s + g s) (Lf + Lg) t := by
  rw [hasDeformableDerivAt_iff] at hf hg ⊢
  refine (hf.add hg).congr fun ε ↦ ?_
  simp only [deformableDiffQuot_apply]
  ring

/-- Pointwise subtraction rule for `HasDeformableDerivAt`. -/
theorem HasDeformableDerivAt.sub {α : ℝ} {f g : ℝ → ℝ} {Lf Lg t : ℝ}
    (hf : HasDeformableDerivAt α f Lf t) (hg : HasDeformableDerivAt α g Lg t) :
    HasDeformableDerivAt α (fun s ↦ f s - g s) (Lf - Lg) t := by
  rw [hasDeformableDerivAt_iff] at hf hg ⊢
  refine (hf.sub hg).congr fun ε ↦ ?_
  simp only [deformableDiffQuot_apply]
  ring

/-- Pointwise negation rule for `HasDeformableDerivAt`. -/
theorem HasDeformableDerivAt.neg {α : ℝ} {f : ℝ → ℝ} {Lf t : ℝ}
    (hf : HasDeformableDerivAt α f Lf t) :
    HasDeformableDerivAt α (fun s ↦ -f s) (-Lf) t := by
  rw [hasDeformableDerivAt_iff] at hf ⊢
  refine hf.neg.congr fun ε ↦ ?_
  simp only [deformableDiffQuot_apply]
  ring

/-- Left constant multiplication rule for `HasDeformableDerivAt`. -/
theorem HasDeformableDerivAt.const_mul {α : ℝ} (c : ℝ) {f : ℝ → ℝ} {Lf t : ℝ}
    (hf : HasDeformableDerivAt α f Lf t) :
    HasDeformableDerivAt α (fun s ↦ c * f s) (c * Lf) t := by
  rw [hasDeformableDerivAt_iff] at hf ⊢
  refine ((tendsto_const_nhds (x := c)).mul hf).congr fun ε ↦ ?_
  simp only [deformableDiffQuot_apply]
  ring

/-- Finite-sum rule for `HasDeformableDerivAt`. -/
theorem HasDeformableDerivAt.sum {ι : Type*} (s : Finset ι) {α : ℝ} {f : ι → ℝ → ℝ}
    {Lf : ι → ℝ} {t : ℝ} (hf : ∀ i ∈ s, HasDeformableDerivAt α (f i) (Lf i) t) :
    HasDeformableDerivAt α (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, Lf i) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, hasDeformableDerivAt_iff]
    refine tendsto_const_nhds.congr fun ε ↦ ?_
    simp [deformableDiffQuot_apply]
  | insert i s hi ih =>
    have h1 : HasDeformableDerivAt α (f i) (Lf i) t := hf i (Finset.mem_insert_self i s)
    have h2 : ∀ j ∈ s, HasDeformableDerivAt α (f j) (Lf j) t :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add (ih h2)

/-- Addition preserves `DeformableDifferentiableAt`. -/
theorem DeformableDifferentiableAt.add {α : ℝ} {f g : ℝ → ℝ} {t : ℝ}
    (hf : DeformableDifferentiableAt α f t) (hg : DeformableDifferentiableAt α g t) :
    DeformableDifferentiableAt α (fun s ↦ f s + g s) t :=
  (hf.hasDeformableDerivAt.add hg.hasDeformableDerivAt).deformableDifferentiableAt

/-- Subtraction preserves `DeformableDifferentiableAt`. -/
theorem DeformableDifferentiableAt.sub {α : ℝ} {f g : ℝ → ℝ} {t : ℝ}
    (hf : DeformableDifferentiableAt α f t) (hg : DeformableDifferentiableAt α g t) :
    DeformableDifferentiableAt α (fun s ↦ f s - g s) t :=
  (hf.hasDeformableDerivAt.sub hg.hasDeformableDerivAt).deformableDifferentiableAt

/-- Negation preserves `DeformableDifferentiableAt`. -/
theorem DeformableDifferentiableAt.neg {α : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hf : DeformableDifferentiableAt α f t) :
    DeformableDifferentiableAt α (fun s ↦ -f s) t :=
  hf.hasDeformableDerivAt.neg.deformableDifferentiableAt

/-- Constant multiplication preserves `DeformableDifferentiableAt`. -/
theorem DeformableDifferentiableAt.const_mul {α : ℝ} (c : ℝ) {f : ℝ → ℝ} {t : ℝ}
    (hf : DeformableDifferentiableAt α f t) :
    DeformableDifferentiableAt α (fun s ↦ c * f s) t :=
  (hf.hasDeformableDerivAt.const_mul c).deformableDifferentiableAt

/-- Finite sums preserve `DeformableDifferentiableAt`. -/
theorem DeformableDifferentiableAt.sum {ι : Type*} (s : Finset ι) {α : ℝ} {f : ι → ℝ → ℝ}
    {t : ℝ} (hf : ∀ i ∈ s, DeformableDifferentiableAt α (f i) t) :
    DeformableDifferentiableAt α (fun x ↦ ∑ i ∈ s, f i x) t :=
  (HasDeformableDerivAt.sum s fun i hi ↦ (hf i hi).hasDeformableDerivAt).deformableDifferentiableAt

/-- Sum rule for `deformableDeriv`. -/
theorem deformableDeriv_add {α : ℝ} {f g : ℝ → ℝ} {t : ℝ}
    (hf : DeformableDifferentiableAt α f t) (hg : DeformableDifferentiableAt α g t) :
    deformableDeriv α (fun s ↦ f s + g s) t = deformableDeriv α f t + deformableDeriv α g t :=
  (hf.hasDeformableDerivAt.add hg.hasDeformableDerivAt).deformableDeriv

/-- Difference rule for `deformableDeriv`. -/
theorem deformableDeriv_sub {α : ℝ} {f g : ℝ → ℝ} {t : ℝ}
    (hf : DeformableDifferentiableAt α f t) (hg : DeformableDifferentiableAt α g t) :
    deformableDeriv α (fun s ↦ f s - g s) t = deformableDeriv α f t - deformableDeriv α g t :=
  (hf.hasDeformableDerivAt.sub hg.hasDeformableDerivAt).deformableDeriv

/-- Negation rule for `deformableDeriv`. -/
theorem deformableDeriv_neg {α : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hf : DeformableDifferentiableAt α f t) :
    deformableDeriv α (fun s ↦ -f s) t = -deformableDeriv α f t :=
  hf.hasDeformableDerivAt.neg.deformableDeriv

/-- Constant multiplication rule for `deformableDeriv`. -/
theorem deformableDeriv_const_mul {α : ℝ} (c : ℝ) {f : ℝ → ℝ} {t : ℝ}
    (hf : DeformableDifferentiableAt α f t) :
    deformableDeriv α (fun s ↦ c * f s) t = c * deformableDeriv α f t :=
  (hf.hasDeformableDerivAt.const_mul c).deformableDeriv

/-- **Linearity (Theorem 2.1 (a))**:
`deformableDeriv α (fun s ↦ a * f s + b * g s) t =
a * deformableDeriv α f t + b * deformableDeriv α g t`. -/
theorem deformableDeriv_linear_comb (α a b : ℝ) {f g : ℝ → ℝ} {t : ℝ}
    (hf : DeformableDifferentiableAt α f t) (hg : DeformableDifferentiableAt α g t) :
    deformableDeriv α (fun s ↦ a * f s + b * g s) t =
      a * deformableDeriv α f t + b * deformableDeriv α g t :=
  ((hf.hasDeformableDerivAt.const_mul a).add
    (hg.hasDeformableDerivAt.const_mul b)).deformableDeriv

/-- Finite-sum linearity for `deformableDeriv`. -/
theorem deformableDeriv_sum {ι : Type*} (s : Finset ι) {α : ℝ} {f : ι → ℝ → ℝ} {t : ℝ}
    (hf : ∀ i ∈ s, DeformableDifferentiableAt α (f i) t) :
    deformableDeriv α (fun x ↦ ∑ i ∈ s, f i x) t = ∑ i ∈ s, deformableDeriv α (f i) t :=
  (HasDeformableDerivAt.sum s fun i hi ↦ (hf i hi).hasDeformableDerivAt).deformableDeriv

/-- Symmetric second-order expansion of `deformableDeriv α₁ (deformableDeriv α₂ f) t`. -/
theorem deformableDeriv_comp_deformableDeriv_eq (α₁ α₂ : ℝ) {f : ℝ → ℝ} {t : ℝ}
    (hf : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s)
    (hf' : DifferentiableAt ℝ (deriv f) t) :
    deformableDeriv α₁ (deformableDeriv α₂ f) t =
      (1 - α₁) * (1 - α₂) * f t + (α₁ * (1 - α₂) + α₂ * (1 - α₁)) * deriv f t +
        α₁ * α₂ * iteratedDeriv 2 f t := by
  have hev : deformableDeriv α₂ f =ᶠ[𝓝 t] fun s ↦ (1 - α₂) * f s + α₂ * deriv f s := by
    filter_upwards [hf] with s hs
    exact deformableDeriv_eq_of_differentiableAt α₂ hs
  have hft : DifferentiableAt ℝ f t := hf.self_of_nhds
  have hcomb : DifferentiableAt ℝ (fun s ↦ (1 - α₂) * f s + α₂ * deriv f s) t :=
    (hft.const_mul (1 - α₂)).add (hf'.const_mul α₂)
  rw [deformableDeriv_congr_of_eventuallyEq hev,
    deformableDeriv_eq_of_differentiableAt α₁ hcomb,
    deriv_fun_add (hft.const_mul (1 - α₂)) (hf'.const_mul α₂),
    deriv_const_mul _ hft, deriv_const_mul _ hf', iteratedDeriv_succ, iteratedDeriv_one]
  ring

/-- Symmetric second-order expansion in terms of `β₁, β₂` with `α₁ + β₁ = 1`, `α₂ + β₂ = 1`. -/
theorem deformableDeriv_comp_deformableDeriv_eq_of_add_eq_one {α₁ β₁ α₂ β₂ : ℝ}
    (hβ₁ : α₁ + β₁ = 1) (hβ₂ : α₂ + β₂ = 1) {f : ℝ → ℝ} {t : ℝ}
    (hf : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s)
    (hf' : DifferentiableAt ℝ (deriv f) t) :
    deformableDeriv α₁ (deformableDeriv α₂ f) t =
      β₁ * β₂ * f t + (α₁ * β₂ + α₂ * β₁) * deriv f t +
        α₁ * α₂ * iteratedDeriv 2 f t := by
  have h1 : 1 - α₁ = β₁ := by linarith
  have h2 : 1 - α₂ = β₂ := by linarith
  rw [deformableDeriv_comp_deformableDeriv_eq α₁ α₂ hf hf', h1, h2]

/-- **Pointwise commutativity (Theorem 2.1 (b))**:
`deformableDeriv α₁ (deformableDeriv α₂ f) t = deformableDeriv α₂ (deformableDeriv α₁ f) t`. -/
theorem deformableDeriv_comm_at (α₁ α₂ : ℝ) {f : ℝ → ℝ} {t : ℝ}
    (hf : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s)
    (hf' : DifferentiableAt ℝ (deriv f) t) :
    deformableDeriv α₁ (deformableDeriv α₂ f) t =
      deformableDeriv α₂ (deformableDeriv α₁ f) t := by
  rw [deformableDeriv_comp_deformableDeriv_eq α₁ α₂ hf hf',
    deformableDeriv_comp_deformableDeriv_eq α₂ α₁ hf hf']
  ring

/-- Global commutativity for $C^2$ functions. -/
theorem deformableDeriv_comm (α₁ α₂ : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    deformableDeriv α₁ (deformableDeriv α₂ f) =
      deformableDeriv α₂ (deformableDeriv α₁ f) := by
  ext t
  refine deformableDeriv_comm_at α₁ α₂ ?_ ?_
  · exact Eventually.of_forall fun s ↦ (hf.differentiable (by norm_num)) s
  · exact ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.differentiable (by norm_num) t

/-- Open-interval commutativity on `(a, b)` for functions that are $C^2$ on `(a, b)`. -/
theorem deformableDeriv_comm_on_Ioo (α₁ α₂ : ℝ) {f : ℝ → ℝ} {a b t : ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ioo a b)) (ht : t ∈ Set.Ioo a b) :
    deformableDeriv α₁ (deformableDeriv α₂ f) t =
      deformableDeriv α₂ (deformableDeriv α₁ f) t := by
  have hdiff_on : DifferentiableOn ℝ f (Set.Ioo a b) := hf.differentiableOn (by norm_num)
  have hderiv_on : ContDiffOn ℝ 1 (deriv f) (Set.Ioo a b) :=
    hf.deriv_of_isOpen isOpen_Ioo (by norm_num)
  refine deformableDeriv_comm_at α₁ α₂ ?_ ?_
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (hdiff_on s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)
  · exact (hderiv_on.differentiableOn (by norm_num) t ht).differentiableAt
      (isOpen_Ioo.mem_nhds ht)

/-- **Higher-order commutativity (Theorem 2.1 (b))**:
for a $C^{n + 1}$ function `f`, `deformableDeriv α (iteratedDeriv n f) =
iteratedDeriv n (deformableDeriv α f)`. -/
theorem deformableDeriv_iteratedDeriv_comm (α : ℝ) (n : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) :
    deformableDeriv α (iteratedDeriv n f) = iteratedDeriv n (deformableDeriv α f) := by
  have hf_diff : Differentiable ℝ (iteratedDeriv n f) := by
    rw [iteratedDeriv_eq_iterate]
    have hcd : ContDiff ℝ ((1 + n : ℕ) : ℕ∞ω) f := by
      simpa [Nat.add_comm] using hf
    exact (hcd.iterate_deriv' 1 n).differentiable (by norm_num)
  have h_eq : deformableDeriv α f = fun s ↦ (1 - α) * f s + α * deriv f s := by
    ext s
    exact deformableDeriv_eq_of_differentiableAt α ((hf.differentiable (by simp)) s)
  have hf_cd_n : ContDiff ℝ n f := hf.of_le (by norm_cast; omega)
  have hdf_cd_n : ContDiff ℝ n (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  ext t
  rw [deformableDeriv_eq_of_differentiableAt α (hf_diff t), h_eq,
    iteratedDeriv_fun_add (contDiffAt_const.mul hf_cd_n.contDiffAt)
      (contDiffAt_const.mul hdf_cd_n.contDiffAt),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    ← iteratedDeriv_succ, ← iteratedDeriv_succ']

private lemma contDiffOn_iteratedDeriv_Ioo (n : ℕ) {m : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffOn ℝ (m + n : ℕ) f (Set.Ioo a b)) :
    ContDiffOn ℝ m (iteratedDeriv n f) (Set.Ioo a b) := by
  rw [iteratedDeriv_eq_iterate]
  induction n generalizing f with
  | zero => simpa using hf
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    have hf' : ContDiffOn ℝ (m + n : ℕ) (deriv f) (Set.Ioo a b) := by
      refine hf.deriv_of_isOpen isOpen_Ioo ?_
      exact_mod_cast (by omega : m + n + 1 ≤ m + (n + 1))
    exact ih hf'

/-- Open-interval version of `deformableDeriv_iteratedDeriv_comm` on `(a, b)`. -/
theorem deformableDeriv_iteratedDeriv_comm_on_Ioo (α : ℝ) (n : ℕ) {f : ℝ → ℝ} {a b t : ℝ}
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Set.Ioo a b)) (ht : t ∈ Set.Ioo a b) :
    deformableDeriv α (iteratedDeriv n f) t = iteratedDeriv n (deformableDeriv α f) t := by
  have hev_f : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s := by
    have hd : DifferentiableOn ℝ f (Set.Ioo a b) := hf.differentiableOn (by simp)
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (hd s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)
  have hev_eq : deformableDeriv α f =ᶠ[𝓝 t] fun s ↦ (1 - α) * f s + α * deriv f s := by
    filter_upwards [hev_f] with s hs
    exact deformableDeriv_eq_of_differentiableAt α hs
  have hf_at : ContDiffAt ℝ (n + 1 : ℕ) f t := hf.contDiffAt (isOpen_Ioo.mem_nhds ht)
  have hf_cd_n : ContDiffAt ℝ n f t := hf_at.of_le (by norm_cast; omega)
  have hdf_cd_n : ContDiffAt ℝ n (deriv f) t :=
    (hf.deriv_of_isOpen isOpen_Ioo (le_refl _)).contDiffAt (isOpen_Ioo.mem_nhds ht)
  have hf_diff_n : DifferentiableAt ℝ (iteratedDeriv n f) t := by
    have hcd : ContDiffOn ℝ (1 + n : ℕ) f (Set.Ioo a b) := by
      simpa [Nat.add_comm] using hf
    have hcd_at : ContDiffAt ℝ 1 (iteratedDeriv n f) t :=
      (contDiffOn_iteratedDeriv_Ioo n hcd).contDiffAt (isOpen_Ioo.mem_nhds ht)
    exact hcd_at.differentiableAt (by norm_num)
  rw [hev_eq.iteratedDeriv_eq n, deformableDeriv_eq_of_differentiableAt α hf_diff_n,
    iteratedDeriv_fun_add (contDiffAt_const.mul hf_cd_n)
      (contDiffAt_const.mul hdf_cd_n),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    ← iteratedDeriv_succ, ← iteratedDeriv_succ']

/-- Constant rule (Theorem 2.1 (c)):
`HasDeformableDerivAt α (fun _ ↦ k) ((1 - α) * k) t`. -/
theorem hasDeformableDerivAt_const (α k t : ℝ) :
    HasDeformableDerivAt α (fun _ ↦ k) ((1 - α) * k) t := by
  simpa using HasDerivAt.hasDeformableDerivAt (hasDerivAt_const t k) α

/-- Constant functions are `α`-differentiable everywhere. -/
theorem deformableDifferentiableAt_const (α k t : ℝ) :
    DeformableDifferentiableAt α (fun _ ↦ k) t :=
  (hasDeformableDerivAt_const α k t).deformableDifferentiableAt

/-- **Constant rule (Theorem 2.1 (c))**:
`deformableDeriv α (fun _ ↦ k) t = (1 - α) * k`. -/
@[simp]
theorem deformableDeriv_const (α k t : ℝ) :
    deformableDeriv α (fun _ ↦ k) t = (1 - α) * k :=
  (hasDeformableDerivAt_const α k t).deformableDeriv

/-- Constant rule in terms of `β` with `α + β = 1`. -/
theorem deformableDeriv_const_of_add_eq_one {α β : ℝ} (hβ : α + β = 1) (k t : ℝ) :
    deformableDeriv α (fun _ ↦ k) t = β * k := by
  have h : 1 - α = β := by linarith
  rw [deformableDeriv_const, h]

/-- **Modified product rule (Theorem 2.1 (d))**: for `HasDerivAt f df t` and
`HasDerivAt g dg t`, `f * g` has deformable derivative
`((1 - α) * f t + α * df) * g t + α * f t * dg`. -/
theorem HasDeformableDerivAt.mul_of_hasDerivAt (α : ℝ) {f g : ℝ → ℝ} {df dg t : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDeformableDerivAt α (fun s ↦ f s * g s)
      (((1 - α) * f t + α * df) * g t + α * f t * dg) t := by
  have hmul : HasDeformableDerivAt α (fun s ↦ f s * g s)
      ((1 - α) * (f t * g t) + α * (df * g t + f t * dg)) t :=
    HasDerivAt.hasDeformableDerivAt (hf.fun_mul hg) α
  convert hmul using 1
  ring

/-- **Modified product rule (Theorem 2.1 (d))**:
`deformableDeriv α (fun s ↦ f s * g s) t = deformableDeriv α f t * g t + α * f t * deriv g t`. -/
theorem deformableDeriv_mul (α : ℝ) {f g : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    deformableDeriv α (fun s ↦ f s * g s) t =
      deformableDeriv α f t * g t + α * f t * deriv g t := by
  rw [deformableDeriv_eq_of_differentiableAt α (hf.fun_mul hg),
    deformableDeriv_eq_of_differentiableAt α hf, deriv_fun_mul hf hg]
  ring

/-- Product rule from `α`-differentiability when `α ≠ 0`. -/
theorem deformableDeriv_mul_of_deformableDifferentiableAt {α : ℝ} (hα : α ≠ 0) {f g : ℝ → ℝ}
    {t : ℝ} (hf : DeformableDifferentiableAt α f t)
    (hg : DeformableDifferentiableAt α g t) :
    deformableDeriv α (fun s ↦ f s * g s) t =
      deformableDeriv α f t * g t + α * f t * deriv g t :=
  deformableDeriv_mul α (hf.differentiableAt hα) (hg.differentiableAt hα)

/-- Right-factor symmetric form of the modified product rule:
`deformableDeriv α (fun s ↦ f s * g s) t = f t * deformableDeriv α g t + α * deriv f t * g t`. -/
theorem deformableDeriv_mul_right (α : ℝ) {f g : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    deformableDeriv α (fun s ↦ f s * g s) t =
      f t * deformableDeriv α g t + α * deriv f t * g t := by
  rw [deformableDeriv_eq_of_differentiableAt α (hf.fun_mul hg),
    deformableDeriv_eq_of_differentiableAt α hg, deriv_fun_mul hf hg]
  ring

/-- **Violation of Leibniz rule (Theorem 2.1 (d))**: whenever `α ≠ 1`, the ordinary
Leibniz rule fails for `deformableDeriv α`. -/
theorem exists_deformableDeriv_mul_ne_leibniz {α : ℝ} (hα : α ≠ 1) :
    ∃ f g : ℝ → ℝ, ∃ t : ℝ,
      DeformableDifferentiableAt α f t ∧ DeformableDifferentiableAt α g t ∧
        deformableDeriv α (fun s ↦ f s * g s) t ≠
          deformableDeriv α f t * g t + f t * deformableDeriv α g t := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, 0,
    deformableDifferentiableAt_const α 1 0, deformableDifferentiableAt_const α 1 0, ?_⟩
  simp only [mul_one, one_mul, deformableDeriv_const]
  intro h
  have : 1 - α = 0 := by linarith
  exact hα (by linarith)

/-- **Elementary functions — real power**: for `0 < t`,
`deformableDeriv α (fun s : ℝ ↦ s ^ r) t = (1 - α) * t ^ r + r * α * t ^ (r - 1)`. -/
theorem deformableDeriv_rpow (α r : ℝ) {t : ℝ} (ht : 0 < t) :
    deformableDeriv α (fun s : ℝ ↦ s ^ r) t = (1 - α) * t ^ r + r * α * t ^ (r - 1) := by
  have hd : HasDerivAt (fun s : ℝ ↦ s ^ r) (r * t ^ (r - 1)) t := by
    simpa using (Real.hasDerivAt_rpow_const (p := r) (Or.inl ht.ne'))
  rw [(HasDerivAt.hasDeformableDerivAt hd α).deformableDeriv]
  ring

/-- Real power formula in terms of `β` with `α + β = 1`. -/
theorem deformableDeriv_rpow_of_add_eq_one {α β : ℝ} (hβ : α + β = 1) (r : ℝ) {t : ℝ}
    (ht : 0 < t) :
    deformableDeriv α (fun s : ℝ ↦ s ^ r) t = β * t ^ r + r * α * t ^ (r - 1) := by
  have h : 1 - α = β := by linarith
  rw [deformableDeriv_rpow α r ht, h]

/-- **Elementary functions — natural power**: for `n : ℕ` and all `t : ℝ`,
`deformableDeriv α (fun s : ℝ ↦ s ^ n) t = (1 - α) * t ^ n + (n : ℝ) * α * t ^ (n - 1)`. -/
theorem deformableDeriv_pow (α : ℝ) (n : ℕ) (t : ℝ) :
    deformableDeriv α (fun s : ℝ ↦ s ^ n) t =
      (1 - α) * t ^ n + (n : ℝ) * α * t ^ (n - 1) := by
  have hd : HasDerivAt (fun s : ℝ ↦ s ^ n) ((n : ℝ) * t ^ (n - 1)) t := by
    simpa using (hasDerivAt_pow n t)
  rw [(HasDerivAt.hasDeformableDerivAt hd α).deformableDeriv]
  ring

/-- Figure 1(a) benchmark (`t ^ 2`):
`deformableDeriv α (fun s : ℝ ↦ s ^ 2) t = (1 - α) * t ^ 2 + 2 * α * t`. -/
theorem deformableDeriv_sq (α t : ℝ) :
    deformableDeriv α (fun s : ℝ ↦ s ^ 2) t = (1 - α) * t ^ 2 + 2 * α * t := by
  simpa using deformableDeriv_pow α 2 t

/-- Figure 1(b) benchmark (`t ^ (3 / 2)` for `0 < t`):
`deformableDeriv α (fun s : ℝ ↦ s ^ (3 / 2 : ℝ)) t =
(1 - α) * t ^ (3 / 2 : ℝ) + (3 / 2) * α * t ^ (1 / 2 : ℝ)`. -/
theorem deformableDeriv_rpow_three_halves (α : ℝ) {t : ℝ} (ht : 0 < t) :
    deformableDeriv α (fun s : ℝ ↦ s ^ (3 / 2 : ℝ)) t =
      (1 - α) * t ^ (3 / 2 : ℝ) + (3 / 2) * α * t ^ (1 / 2 : ℝ) := by
  rw [deformableDeriv_rpow α (3 / 2 : ℝ) ht]
  norm_num

/-- `Real.exp` is `α`-differentiable everywhere for every `α : ℝ`. -/
theorem deformableDifferentiableAt_exp (α t : ℝ) :
    DeformableDifferentiableAt α Real.exp t :=
  DifferentiableAt.deformableDifferentiableAt Real.differentiableAt_exp α

/-- **Elementary functions — exponential**: `deformableDeriv α Real.exp t = Real.exp t`. -/
@[simp]
theorem deformableDeriv_exp (α t : ℝ) :
    deformableDeriv α Real.exp t = Real.exp t := by
  rw [deformableDeriv_eq_of_differentiableAt α Real.differentiableAt_exp,
    (Real.hasDerivAt_exp t).deriv]
  ring

/-- Iterated deformable derivatives fix `Real.exp`. -/
@[simp]
theorem iteratedDeformableDeriv_exp (α : ℝ) (k : ℕ) :
    iteratedDeformableDeriv α k Real.exp = Real.exp := by
  induction k with
  | zero => simp
  | succ k ih =>
    ext t
    rw [iteratedDeformableDeriv_succ_apply, ih, deformableDeriv_exp]

/-- **Elementary functions — sine (Figure 1(c))**:
`deformableDeriv α Real.sin t = (1 - α) * Real.sin t + α * Real.cos t`. -/
theorem deformableDeriv_sin (α t : ℝ) :
    deformableDeriv α Real.sin t = (1 - α) * Real.sin t + α * Real.cos t := by
  rw [deformableDeriv_eq_of_differentiableAt α Real.differentiableAt_sin,
    (Real.hasDerivAt_sin t).deriv]

/-- Sine formula in terms of `β` with `α + β = 1`. -/
theorem deformableDeriv_sin_of_add_eq_one {α β : ℝ} (hβ : α + β = 1) (t : ℝ) :
    deformableDeriv α Real.sin t = β * Real.sin t + α * Real.cos t := by
  have h : 1 - α = β := by linarith
  rw [deformableDeriv_sin, h]

/-- **Elementary functions — cosine**:
`deformableDeriv α Real.cos t = (1 - α) * Real.cos t - α * Real.sin t`. -/
theorem deformableDeriv_cos (α t : ℝ) :
    deformableDeriv α Real.cos t = (1 - α) * Real.cos t - α * Real.sin t := by
  rw [deformableDeriv_eq_of_differentiableAt α Real.differentiableAt_cos,
    (Real.hasDerivAt_cos t).deriv]
  ring

/-- **Elementary functions — logarithm (Figure 1(d))**: for `0 < t`,
`deformableDeriv α Real.log t = (1 - α) * Real.log t + α / t`. -/
theorem deformableDeriv_log (α : ℝ) {t : ℝ} (ht : 0 < t) :
    deformableDeriv α Real.log t = (1 - α) * Real.log t + α / t := by
  rw [deformableDeriv_eq_of_differentiableAt α (Real.differentiableAt_log ht.ne'),
    (Real.hasDerivAt_log ht.ne').deriv, div_eq_mul_inv]

/-- Logarithm formula in terms of `β` with `α + β = 1`. -/
theorem deformableDeriv_log_of_add_eq_one {α β : ℝ} (hβ : α + β = 1) {t : ℝ} (ht : 0 < t) :
    deformableDeriv α Real.log t = β * Real.log t + α / t := by
  have h : 1 - α = β := by linarith
  rw [deformableDeriv_log α ht, h]

/-- **Parameter continuity**: when `f` is differentiable at `t`, the map
`α ↦ deformableDeriv α f t` is continuous in `α : ℝ`. -/
theorem continuous_deformableDeriv_param {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    Continuous (fun α : ℝ ↦ deformableDeriv α f t) := by
  have heq : (fun α : ℝ ↦ deformableDeriv α f t) =
      fun α : ℝ ↦ (1 - α) * f t + α * deriv f t := by
    ext α
    exact deformableDeriv_eq_of_differentiableAt α hf
  rw [heq]
  exact ((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const)

/-- **Convex-combination deformation**: for `α ∈ [0, 1]` and differentiable `f` at `t`,
`deformableDeriv α f t` lies in the closed interval `Set.uIcc (f t) (deriv f t)` between the
function value and the ordinary derivative. -/
theorem deformableDeriv_mem_uIcc {α : ℝ} (hα : α ∈ Set.Icc 0 1) {f : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) :
    deformableDeriv α f t ∈ Set.uIcc (f t) (deriv f t) := by
  rw [deformableDeriv_eq_of_differentiableAt α hf]
  have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have h0 : 0 ≤ α := hα.1
  rcases le_total (f t) (deriv f t) with hle | hge
  · rw [Set.uIcc_of_le hle]
    refine ⟨?_, ?_⟩
    · nlinarith
    · nlinarith
  · rw [Set.uIcc_of_ge hge]
    refine ⟨?_, ?_⟩
    · nlinarith
    · nlinarith

end BasicProperties

end Papers.arxiv_1705_00962
