module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahed Zulfeqarr, Amit Ujlayan, Priyanka
   Ahuja, "A new fractional derivative and its fractional integral with some example",
   arXiv:1705.00962v1, https://arxiv.org/abs/1705.00962v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1705_00962.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Set.Basic

/-!
# Deformable Fractional Integral and Applications to Fractional Differential Equations

Formalizes Section 4 and Section 5 of Fahed Zulfeqarr, Amit Ujlayan, and Priyanka Ahuja,
*"A new fractional derivative and its fractional integral with some example"*
(`arXiv:1705.00962v1`).

## Main declarations

* `deformableIntegral`, `deformableIntegral_def`, `deformableIntegral_apply`,
  `deformableIntegral_self`, `deformableIntegral_one`, `Continuous.deformableIntegral`,
  `ContinuousOn.deformableIntegral_Icc`:
  the order-`α` deformable fractional integral, endpoint values, and continuity preservation.
* `hasDeformableDerivAt_deformableIntegral_Ioo`, `deformableDeriv_deformableIntegral_Ioo`,
  `hasDeformableDerivAt_deformableIntegral`, `deformableDeriv_deformableIntegral`,
  `deformableIntegral_eq_sub_exp_mul`, `deformableIntegral_deformableDeriv_Icc`,
  `deformableIntegral_deformableDeriv`:
  Fundamental Theorem of Calculus (right-inverse and left-inverse / Newton–Leibniz properties).
* `deformableIntegral_linear_comb`, `deformableIntegral_add`, `deformableIntegral_sub`,
  `deformableIntegral_const_mul`, `deformableIntegral_comp_eq_sub`,
  `deformableIntegral_comm_uIcc`, `deformableIntegral_comm_Icc`, `deformableIntegral_comm`:
  linearity, two-parameter resolvent identity, and commutativity.
* `deformableIntegral_sin`, `deformableIntegral_exp`, `deformableIntegral_const`,
  `deformableIntegral_one_const`, `deformableIntegral_zero_pow`,
  `deformableIntegral_one_zero_pow`:
  closed-form deformable fractional integrals of elementary functions.
* `fde_homogeneous_at_iff`, `fde_homogeneous_iff_exists_const`,
  `fde_homogeneous_Ioo_iff_exists_const`, `fde_half_inhomogeneous_at_iff`,
  `fde_half_inhomogeneous_iff_exists_const`, `fde_half_inhomogeneous_Ioo_iff_exists_const`,
  `fde_second_order_iff_ode`, `fde_second_order_aux_roots_iff`,
  `fde_second_order_distinct_iff_exists_const`,
  `fde_second_order_distinct_Ioo_iff_exists_const`,
  `fde_second_order_repeated_iff_exists_const`,
  `fde_second_order_repeated_Ioo_iff_exists_const`:
  ODE reductions and general-solution characterizations for Section 5 fractional differential
  equations.

## Source correspondence

* Section 4, Definition 4.1 (`(#)`): `deformableIntegral` through
  `ContinuousOn.deformableIntegral_Icc`.
* Section 4, Theorem 4.2 (a)-(b): `deformableIntegral_linear_comb` through
  `deformableIntegral_comm`.
* Section 4, Theorem 4.3 (Inverse Property): `hasDeformableDerivAt_deformableIntegral` through
  `deformableIntegral_deformableDeriv`.
* Section 4, Proposition 4.4 (1)-(4): `deformableIntegral_sin` through
  `deformableIntegral_one_zero_pow`.
* Section 5, Examples 5.1-5.3: `fde_homogeneous_at_iff` through
  `fde_second_order_repeated_Ioo_iff_exists_const`.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology Interval

namespace Papers.arxiv_1705_00962

/-! ### 1. Fractional Integral Definition and Continuity -/

section IntegralDefs

/-- The order-`α` deformable fractional integral of `f : ℝ → ℝ` with basepoint `a` evaluated at `t`:
`(1 / α) * exp (-(((1 - α) / α) * t)) * ∫ x in a..t, exp (((1 - α) / α) * x) * f x`. -/
noncomputable def deformableIntegral (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / α) * Real.exp (-(((1 - α) / α) * t)) *
    ∫ x in a..t, Real.exp (((1 - α) / α) * x) * f x

/-- Definitional unfolding formula for `deformableIntegral`. -/
theorem deformableIntegral_def (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    deformableIntegral α a f t =
      (1 / α) * Real.exp (-(((1 - α) / α) * t)) *
        ∫ x in a..t, Real.exp (((1 - α) / α) * x) * f x := rfl

/-- Pointwise evaluation formula for `deformableIntegral`. -/
@[simp, grind =]
theorem deformableIntegral_apply (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    deformableIntegral α a f t =
      (1 / α) * Real.exp (-(((1 - α) / α) * t)) *
        ∫ x in a..t, Real.exp (((1 - α) / α) * x) * f x := rfl

/-- Expression for `deformableIntegral` in terms of `β` when `α + β = 1`. -/
theorem deformableIntegral_apply_of_add_eq_one {α β : ℝ} (hβ : α + β = 1) (a : ℝ) (f : ℝ → ℝ)
    (t : ℝ) :
    deformableIntegral α a f t =
      (1 / α) * Real.exp (-(β / α * t)) * ∫ x in a..t, Real.exp (β / α * x) * f x := by
  have h : 1 - α = β := by linarith
  rw [deformableIntegral_apply, h]

/-- Evaluating the order-`α` deformable integral at its basepoint gives `0`. -/
@[simp high]
theorem deformableIntegral_self (α a : ℝ) (f : ℝ → ℝ) :
    deformableIntegral α a f a = 0 := by
  simp only [deformableIntegral_apply, intervalIntegral.integral_same, mul_zero]

/-- At `α = 1`, `deformableIntegral` reduces to the ordinary interval integral. -/
@[simp high]
theorem deformableIntegral_one (a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    deformableIntegral 1 a f t = ∫ x in a..t, f x := by
  simp only [deformableIntegral_apply, sub_self, zero_mul, neg_zero, Real.exp_zero,
    div_one, one_mul]

private lemma continuous_exp_mul (c : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun x ↦ Real.exp (c * x) * f x) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hf

private lemma continuousOn_exp_mul (c : ℝ) {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun x ↦ Real.exp (c * x) * f x) s :=
  ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hf

private lemma deformableIntegral_congr {α a t : ℝ} {f g : ℝ → ℝ}
    (h : Set.EqOn f g (Set.uIcc a t)) :
    deformableIntegral α a f t = deformableIntegral α a g t := by
  simp only [deformableIntegral_apply]
  congr 1
  exact intervalIntegral.integral_congr fun x hx ↦ by rw [h hx]

private lemma exp_neg_mul_exp (c t : ℝ) : Real.exp (-(c * t)) * Real.exp (c * t) = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma exp_mul_exp_neg (c t : ℝ) : Real.exp (c * t) * Real.exp (-(c * t)) = 1 := by
  rw [mul_comm, exp_neg_mul_exp]

private lemma eq_mul_exp_neg_of_exp_mul_eq {c t y C : ℝ}
    (h : Real.exp (c * t) * y = C) : y = C * Real.exp (-(c * t)) := by
  calc
    y = (Real.exp (-(c * t)) * Real.exp (c * t)) * y := by rw [exp_neg_mul_exp, one_mul]
    _ = C * Real.exp (-(c * t)) := by rw [mul_assoc, h, mul_comm]

private lemma eq_mul_exp_neg_of_exp_mul_eq' {a y C : ℝ}
    (h : Real.exp a * y = C) : y = C * Real.exp (-a) := by
  have hinv : Real.exp (-a) * Real.exp a = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    y = (Real.exp (-a) * Real.exp a) * y := by rw [hinv, one_mul]
    _ = C * Real.exp (-a) := by rw [mul_assoc, h, mul_comm]

private lemma hasDerivAt_exp_linear (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  simpa only [id_eq, mul_one, mul_comm (Real.exp (c * t)) c] using
    ((hasDerivAt_id t).const_mul c).exp

private lemma hasDerivAt_exp_neg_linear (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-(c * s))) (-c * Real.exp (-(c * t))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -(c * s)) (-c) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul c).fun_neg
  simpa only [mul_comm (Real.exp (-(c * t))) (-c)] using hlin.exp

private lemma hasDerivAt_exp_sub (c a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (c * (a - s))) (-c * Real.exp (c * (a - t))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c * (a - s)) (-c) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ a - s) (-1) t := by
      simpa only [id_eq, zero_sub] using (hasDerivAt_const t a).fun_sub (hasDerivAt_id t)
    simpa only [mul_neg_one] using h1.const_mul c
  simpa only [mul_comm (Real.exp (c * (a - t))) (-c)] using hlin.exp

private lemma hasDerivAt_exp_affine (a b t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (a + b * s)) (b * Real.exp (a + b * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a + b * s) b t := by
    simpa only [id_eq, zero_add, mul_one] using
      (hasDerivAt_const t a).fun_add ((hasDerivAt_id t).const_mul b)
  simpa only [mul_comm (Real.exp (a + b * t)) b] using hlin.exp

/-- Continuity preservation on `ℝ`: if `f` is continuous, then `deformableIntegral α a f` is
continuous. -/
theorem Continuous.deformableIntegral (α a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (deformableIntegral α a f) := by
  have hint : ∀ u v, IntervalIntegrable (fun x ↦ Real.exp (((1 - α) / α) * x) * f x) volume u v :=
    fun u v ↦ (continuous_exp_mul ((1 - α) / α) hf).intervalIntegrable u v
  have hpref : Continuous (fun t ↦ (1 / α) * Real.exp (-(((1 - α) / α) * t))) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
  exact hpref.mul (intervalIntegral.continuous_primitive hint a)

/-- Continuity preservation on a closed interval `[a, b]`: if `f` is continuous on `Set.Icc a b`,
then `deformableIntegral α a f` is continuous on `Set.Icc a b`. -/
theorem ContinuousOn.deformableIntegral_Icc (α : ℝ) {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    ContinuousOn (deformableIntegral α a f) (Set.Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · have hu : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
    have hint : IntervalIntegrable (fun x ↦ Real.exp (((1 - α) / α) * x) * f x) volume a b :=
      (continuousOn_exp_mul ((1 - α) / α) hf).intervalIntegrable_of_Icc hab
    have hprim : ContinuousOn
        (fun t ↦ ∫ x in a..t, Real.exp (((1 - α) / α) * x) * f x) (Set.Icc a b) := by
      rw [← hu]
      exact intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
    have hpref : ContinuousOn (fun t ↦ (1 / α) * Real.exp (-(((1 - α) / α) * t))) (Set.Icc a b) :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).continuousOn
    exact hpref.mul hprim
  · rw [Set.Icc_eq_empty (not_le_of_gt hba)]
    exact continuousOn_empty _

end IntegralDefs

/-! ### 2. Fundamental Theorem of Calculus for the Deformable Integral -/

section FundamentalTheorem

private lemma hasDerivAt_deformableIntegral_of_hasDerivAt {α a t : ℝ} (f : ℝ → ℝ)
    (hF : HasDerivAt (fun u ↦ ∫ x in a..u, Real.exp (((1 - α) / α) * x) * f x)
      (Real.exp (((1 - α) / α) * t) * f t) t) :
    HasDerivAt (deformableIntegral α a f)
      (-((1 - α) / α) * deformableIntegral α a f t + (1 / α) * f t) t := by
  have hmul := ((hasDerivAt_exp_neg_linear ((1 - α) / α) t).const_mul (1 / α)).fun_mul hF
  have hsimp : (1 / α) * (-((1 - α) / α) * Real.exp (-(((1 - α) / α) * t))) *
      (∫ x in a..t, Real.exp (((1 - α) / α) * x) * f x) +
      (1 / α) * Real.exp (-(((1 - α) / α) * t)) *
        (Real.exp (((1 - α) / α) * t) * f t) =
      -((1 - α) / α) * deformableIntegral α a f t + (1 / α) * f t := by
    calc
      (1 / α) * (-((1 - α) / α) * Real.exp (-(((1 - α) / α) * t))) *
          (∫ x in a..t, Real.exp (((1 - α) / α) * x) * f x) +
          (1 / α) * Real.exp (-(((1 - α) / α) * t)) *
            (Real.exp (((1 - α) / α) * t) * f t)
          = -((1 - α) / α) * deformableIntegral α a f t +
            (1 / α) * (Real.exp (-(((1 - α) / α) * t)) *
              Real.exp (((1 - α) / α) * t)) * f t := by
            rw [deformableIntegral_apply]; ring
      _ = -((1 - α) / α) * deformableIntegral α a f t + (1 / α) * f t := by
            rw [exp_neg_mul_exp, mul_one]
  rwa [hsimp] at hmul

private lemma hasDeformableDerivAt_deformableIntegral_of_hasDerivAt {α : ℝ} (hα : α ≠ 0)
    (a t : ℝ) (f : ℝ → ℝ)
    (hF : HasDerivAt (fun u ↦ ∫ x in a..u, Real.exp (((1 - α) / α) * x) * f x)
      (Real.exp (((1 - α) / α) * t) * f t) t) :
    HasDeformableDerivAt α (deformableIntegral α a f) (f t) t := by
  have hd := HasDerivAt.hasDeformableDerivAt
    (hasDerivAt_deformableIntegral_of_hasDerivAt f hF) α
  have hval : (1 - α) * deformableIntegral α a f t +
      α * (-((1 - α) / α) * deformableIntegral α a f t + (1 / α) * f t) = f t := by
    field_simp [hα]
    ring
  rwa [hval] at hd

/-- **Fundamental Theorem of Calculus (Right Inverse, global)**: for `α ≠ 0` and continuous `f`,
`deformableIntegral α a f` has deformable derivative `f t` at every `t : ℝ`. -/
theorem hasDeformableDerivAt_deformableIntegral {α : ℝ} (hα : α ≠ 0) (a : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) (t : ℝ) :
    HasDeformableDerivAt α (deformableIntegral α a f) (f t) t :=
  hasDeformableDerivAt_deformableIntegral_of_hasDerivAt hα a t f
    ((continuous_exp_mul ((1 - α) / α) hf).integral_hasStrictDerivAt a t).hasDerivAt

/-- For `α ≠ 0` and continuous `f`, `deformableIntegral α a f` is `α`-differentiable everywhere
on `ℝ`. -/
theorem deformableDifferentiableAt_deformableIntegral {α : ℝ} (hα : α ≠ 0) (a : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) (t : ℝ) :
    DeformableDifferentiableAt α (deformableIntegral α a f) t :=
  (hasDeformableDerivAt_deformableIntegral hα a hf t).deformableDifferentiableAt

/-- **Fundamental Theorem of Calculus (Right Inverse, global operator form)**: for `α ≠ 0` and
continuous `f`, `deformableDeriv α (deformableIntegral α a f) t = f t`. -/
theorem deformableDeriv_deformableIntegral {α : ℝ} (hα : α ≠ 0) (a : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) (t : ℝ) :
    deformableDeriv α (deformableIntegral α a f) t = f t :=
  (hasDeformableDerivAt_deformableIntegral hα a hf t).deformableDeriv

/-- **Fundamental Theorem of Calculus (Right Inverse on `(a, b)`)**: if `a < b`, `α ∈ (0, 1]`, and
`f` is continuous on `[a, b]`, then `deformableIntegral α a f` has deformable derivative `f t` at
every `t ∈ (a, b)`. -/
theorem hasDeformableDerivAt_deformableIntegral_Ioo {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {a b t : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (ht : t ∈ Set.Ioo a b) :
    HasDeformableDerivAt α (deformableIntegral α a f) (f t) t := by
  have hk : ContinuousOn (fun x ↦ Real.exp (((1 - α) / α) * x) * f x) (Set.Icc a b) :=
    continuousOn_exp_mul ((1 - α) / α) hf
  have hsub : Set.uIcc a t ⊆ Set.Icc a b :=
    Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hab.le) (Set.Ioo_subset_Icc_self ht)
  have hint : IntervalIntegrable (fun x ↦ Real.exp (((1 - α) / α) * x) * f x) volume a t :=
    (hk.mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter
      (fun x ↦ Real.exp (((1 - α) / α) * x) * f x) (𝓝 t) volume :=
    (hk.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
  exact hasDeformableDerivAt_deformableIntegral_of_hasDerivAt hα.1.ne' a t f
    (intervalIntegral.integral_hasDerivAt_right hint hmeas
      (hk.continuousAt (Icc_mem_nhds ht.1 ht.2)))

/-- If `a < b`, `α ∈ (0, 1]`, and `f` is continuous on `[a, b]`, then `deformableIntegral α a f`
is `α`-differentiable at every `t ∈ (a, b)`. -/
theorem deformableDifferentiableAt_deformableIntegral_Ioo {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {a b t : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (ht : t ∈ Set.Ioo a b) :
    DeformableDifferentiableAt α (deformableIntegral α a f) t :=
  (hasDeformableDerivAt_deformableIntegral_Ioo hα hab hf ht).deformableDifferentiableAt

/-- If `a < b`, `α ∈ (0, 1]`, and `f` is continuous on `[a, b]`, then `deformableIntegral α a f`
is `α`-differentiable on `(a, b)`. -/
theorem deformableDifferentiableOn_deformableIntegral_Ioo {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    DeformableDifferentiableOn α (deformableIntegral α a f) (Set.Ioo a b) :=
  fun _ ht ↦ deformableDifferentiableAt_deformableIntegral_Ioo hα hab hf ht

/-- **Fundamental Theorem of Calculus (Right Inverse on `(a, b)`, operator form)**: if `a < b`,
`α ∈ (0, 1]`, and `f` is continuous on `[a, b]`, then
`deformableDeriv α (deformableIntegral α a f) t = f t` for every `t ∈ (a, b)`. -/
theorem deformableDeriv_deformableIntegral_Ioo {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {a b t : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (ht : t ∈ Set.Ioo a b) :
    deformableDeriv α (deformableIntegral α a f) t = f t :=
  (hasDeformableDerivAt_deformableIntegral_Ioo hα hab hf ht).deformableDeriv

private lemma hasDerivAt_integrating_factor_mul {α : ℝ} (hα : α ≠ 0) {f : ℝ → ℝ} {x : ℝ}
    (hf : DeformableDifferentiableAt α f x) :
    HasDerivAt (fun s ↦ Real.exp (((1 - α) / α) * s) * f s)
      ((1 / α) * Real.exp (((1 - α) / α) * x) * deformableDeriv α f x) x := by
  have hd : HasDerivAt f ((deformableDeriv α f x - (1 - α) * f x) / α) x :=
    (hf.hasDeformableDerivAt).hasDerivAt hα
  have hmul := (hasDerivAt_exp_linear ((1 - α) / α) x).fun_mul hd
  have hval : ((1 - α) / α) * Real.exp (((1 - α) / α) * x) * f x +
      Real.exp (((1 - α) / α) * x) * ((deformableDeriv α f x - (1 - α) * f x) / α) =
      (1 / α) * Real.exp (((1 - α) / α) * x) * deformableDeriv α f x := by
    field_simp [hα]
    ring
  rwa [hval] at hmul

private lemma deformableIntegral_eq_sub_of_integral_deriv {α a t : ℝ} {f g : ℝ → ℝ}
    (hint : ∫ x in a..t, (1 / α) * Real.exp (((1 - α) / α) * x) * g x =
      Real.exp (((1 - α) / α) * t) * f t - Real.exp (((1 - α) / α) * a) * f a) :
    deformableIntegral α a g t = f t - Real.exp (((1 - α) / α) * (a - t)) * f a := by
  have hint' : (1 / α) * ∫ x in a..t, Real.exp (((1 - α) / α) * x) * g x =
      Real.exp (((1 - α) / α) * t) * f t - Real.exp (((1 - α) / α) * a) * f a := by
    simpa [mul_assoc, intervalIntegral.integral_const_mul] using hint
  have h2 : Real.exp (-(((1 - α) / α) * t)) * Real.exp (((1 - α) / α) * a) =
      Real.exp (((1 - α) / α) * (a - t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [deformableIntegral_apply]
  calc
    (1 / α) * Real.exp (-(((1 - α) / α) * t)) *
        (∫ x in a..t, Real.exp (((1 - α) / α) * x) * g x)
        = Real.exp (-(((1 - α) / α) * t)) *
            ((1 / α) * ∫ x in a..t, Real.exp (((1 - α) / α) * x) * g x) := by ring
    _ = Real.exp (-(((1 - α) / α) * t)) *
          (Real.exp (((1 - α) / α) * t) * f t - Real.exp (((1 - α) / α) * a) * f a) := by
        rw [hint']
    _ = (Real.exp (-(((1 - α) / α) * t)) * Real.exp (((1 - α) / α) * t)) * f t -
          (Real.exp (-(((1 - α) / α) * t)) * Real.exp (((1 - α) / α) * a)) * f a := by ring
    _ = f t - Real.exp (((1 - α) / α) * (a - t)) * f a := by
        rw [exp_neg_mul_exp, one_mul, h2]

/-- **Fundamental Theorem of Calculus (Left Inverse / Newton–Leibniz on `[a, b]`)**: for
`α ∈ (0, 1]`, if `f` is continuous on `[a, b]` and `α`-differentiable on `(a, b)`, and `g` is
continuous on `[a, b]` with `deformableDeriv α f x = g x` on `(a, b)`, then for all `t ∈ [a, b]`,
`deformableIntegral α a g t = f t - Real.exp (((1 - α) / α) * (a - t)) * f a`. -/
theorem deformableIntegral_eq_sub_exp_mul {α a b t : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {f g : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_diff : DeformableDifferentiableOn α f (Set.Ioo a b))
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hg_eq : ∀ x ∈ Set.Ioo a b, deformableDeriv α f x = g x)
    (ht : t ∈ Set.Icc a b) :
    deformableIntegral α a g t = f t - Real.exp (((1 - α) / α) * (a - t)) * f a := by
  have hat : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl ht.2
  have hH_cont : ContinuousOn (fun s ↦ Real.exp (((1 - α) / α) * s) * f s) (Set.Icc a t) :=
    continuousOn_exp_mul ((1 - α) / α) (hf_cont.mono hat)
  have hH_deriv : ∀ x ∈ Set.Ioo a t,
      HasDerivAt (fun s ↦ Real.exp (((1 - α) / α) * s) * f s)
        ((1 / α) * Real.exp (((1 - α) / α) * x) * g x) x := by
    intro x hx
    have hxab : x ∈ Set.Ioo a b := ⟨hx.1, hx.2.trans_le ht.2⟩
    simpa [hg_eq x hxab] using hasDerivAt_integrating_factor_mul hα.1.ne' (hf_diff x hxab)
  have hG_int : IntervalIntegrable
      (fun x ↦ (1 / α) * Real.exp (((1 - α) / α) * x) * g x) volume a t := by
    have hcont : ContinuousOn
        (fun x ↦ (1 / α) * (Real.exp (((1 - α) / α) * x) * g x)) (Set.Icc a t) :=
      continuousOn_const.mul (continuousOn_exp_mul ((1 - α) / α) (hg_cont.mono hat))
    simpa [mul_assoc] using hcont.intervalIntegrable_of_Icc ht.1
  exact deformableIntegral_eq_sub_of_integral_deriv
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hH_cont hH_deriv hG_int)

/-- Variant of `deformableIntegral_eq_sub_exp_mul` in terms of `β` with `α + β = 1`. -/
theorem deformableIntegral_eq_sub_exp_mul_of_add_eq_one {α β a b t : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : α + β = 1) {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_diff : DeformableDifferentiableOn α f (Set.Ioo a b))
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hg_eq : ∀ x ∈ Set.Ioo a b, deformableDeriv α f x = g x)
    (ht : t ∈ Set.Icc a b) :
    deformableIntegral α a g t = f t - Real.exp (β / α * (a - t)) * f a := by
  have h : 1 - α = β := by linarith
  simpa [h] using deformableIntegral_eq_sub_exp_mul hα hf_cont hf_diff hg_cont hg_eq ht

/-- Direct Newton–Leibniz formula for `deformableDeriv α f` on `[a, b]`. -/
theorem deformableIntegral_deformableDeriv_Icc {α a b t : ℝ}
    (hα : α ∈ Set.Ioc 0 1) {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_diff : DeformableDifferentiableOn α f (Set.Ioo a b))
    (hdf_cont : ContinuousOn (deformableDeriv α f) (Set.Icc a b))
    (ht : t ∈ Set.Icc a b) :
    deformableIntegral α a (deformableDeriv α f) t =
      f t - Real.exp (((1 - α) / α) * (a - t)) * f a :=
  deformableIntegral_eq_sub_exp_mul hα hf_cont hf_diff hdf_cont (fun _ _ ↦ rfl) ht

/-- **Fundamental Theorem of Calculus (Left Inverse / Newton–Leibniz, global)**: for `α ≠ 0`,
if `f` is `α`-differentiable everywhere and `deformableDeriv α f` is continuous, then for all
`a t : ℝ`, `deformableIntegral α a (deformableDeriv α f) t =
f t - Real.exp (((1 - α) / α) * (a - t)) * f a`. -/
theorem deformableIntegral_deformableDeriv {α : ℝ} (hα : α ≠ 0) (a : ℝ) {f : ℝ → ℝ}
    (hf : ∀ x, DeformableDifferentiableAt α f x)
    (hg : Continuous (deformableDeriv α f)) (t : ℝ) :
    deformableIntegral α a (deformableDeriv α f) t =
      f t - Real.exp (((1 - α) / α) * (a - t)) * f a := by
  have hH_deriv : ∀ x ∈ Set.uIcc a t,
      HasDerivAt (fun s ↦ Real.exp (((1 - α) / α) * s) * f s)
        ((1 / α) * Real.exp (((1 - α) / α) * x) * deformableDeriv α f x) x :=
    fun x _ ↦ hasDerivAt_integrating_factor_mul hα (hf x)
  have hG_int : IntervalIntegrable
      (fun x ↦ (1 / α) * Real.exp (((1 - α) / α) * x) * deformableDeriv α f x) volume a t := by
    have hcont : Continuous (fun x ↦ (1 / α) * (Real.exp (((1 - α) / α) * x) *
        deformableDeriv α f x)) :=
      continuous_const.mul (continuous_exp_mul ((1 - α) / α) hg)
    simpa [mul_assoc] using hcont.intervalIntegrable a t
  exact deformableIntegral_eq_sub_of_integral_deriv
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hG_int)

end FundamentalTheorem

/-! ### 3. Linearity, Resolvent Identity, and Commutativity -/

section IntegralProperties

/-- **Linearity**: `deformableIntegral α a` preserves linear combinations on `Set.uIcc a t`. -/
theorem deformableIntegral_linear_comb (α a b c t : ℝ) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.uIcc a t)) (hg : ContinuousOn g (Set.uIcc a t)) :
    deformableIntegral α a (fun x ↦ b * f x + c * g x) t =
      b * deformableIntegral α a f t + c * deformableIntegral α a g t := by
  have hfi : IntervalIntegrable (fun x ↦ Real.exp (((1 - α) / α) * x) * f x) volume a t :=
    (continuousOn_exp_mul ((1 - α) / α) hf).intervalIntegrable
  have hgi : IntervalIntegrable (fun x ↦ Real.exp (((1 - α) / α) * x) * g x) volume a t :=
    (continuousOn_exp_mul ((1 - α) / α) hg).intervalIntegrable
  have hmul :
      (fun x ↦ Real.exp (((1 - α) / α) * x) * (b * f x + c * g x)) =
        fun x ↦ b * (Real.exp (((1 - α) / α) * x) * f x) +
          c * (Real.exp (((1 - α) / α) * x) * g x) := by
    ext x; ring
  simp only [deformableIntegral_apply, hmul]
  rw [intervalIntegral.integral_add (hfi.const_mul b) (hgi.const_mul c),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- Linearity of `deformableIntegral α a` on `[a, b]`. -/
theorem deformableIntegral_linear_comb_Icc (α : ℝ) {a b : ℝ} (c d : ℝ) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    deformableIntegral α a (fun x ↦ c * f x + d * g x) t =
      c * deformableIntegral α a f t + d * deformableIntegral α a g t :=
  deformableIntegral_linear_comb α a c d t
    (hf.mono (Set.uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht))
    (hg.mono (Set.uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht))

/-- Additivity of `deformableIntegral`. -/
theorem deformableIntegral_add (α a t : ℝ) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.uIcc a t)) (hg : ContinuousOn g (Set.uIcc a t)) :
    deformableIntegral α a (fun x ↦ f x + g x) t =
      deformableIntegral α a f t + deformableIntegral α a g t := by
  simpa using deformableIntegral_linear_comb α a 1 1 t hf hg

/-- Subtractivity of `deformableIntegral`. -/
theorem deformableIntegral_sub (α a t : ℝ) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.uIcc a t)) (hg : ContinuousOn g (Set.uIcc a t)) :
    deformableIntegral α a (fun x ↦ f x - g x) t =
      deformableIntegral α a f t - deformableIntegral α a g t := by
  simpa [sub_eq_add_neg] using deformableIntegral_linear_comb α a 1 (-1) t hf hg

/-- Scalar multiplication rule for `deformableIntegral`. -/
theorem deformableIntegral_const_mul (α a c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    deformableIntegral α a (fun x ↦ c * f x) t = c * deformableIntegral α a f t := by
  have hmul : (fun x ↦ Real.exp (((1 - α) / α) * x) * (c * f x)) =
      fun x ↦ c * (Real.exp (((1 - α) / α) * x) * f x) := by
    ext x; ring
  simp only [deformableIntegral_apply, hmul, intervalIntegral.integral_const_mul]
  ring

private lemma deformableIntegral_comp_eq_sub_continuous {α₁ α₂ : ℝ} (hα₁ : α₁ ≠ 0)
    (hα₂ : α₂ ≠ 0) (hne : α₁ ≠ α₂) (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    deformableIntegral α₁ a (deformableIntegral α₂ a f) t =
      (1 / ((1 - α₁) * α₂ - (1 - α₂) * α₁)) *
        (α₂ * deformableIntegral α₂ a f t - α₁ * deformableIntegral α₁ a f t) := by
  set I₁ := deformableIntegral α₁ a f
  set I₂ := deformableIntegral α₂ a f
  set Δ : ℝ := (1 - α₁) * α₂ - (1 - α₂) * α₁
  have hΔ_eq : Δ = α₂ - α₁ := by simp only [Δ]; ring
  set G : ℝ → ℝ := fun x ↦ (1 / Δ) * (α₂ * I₂ x - α₁ * I₁ x)
  have hI₁_diff : ∀ x, DeformableDifferentiableAt α₁ I₁ x :=
    fun x ↦ deformableDifferentiableAt_deformableIntegral hα₁ a hf x
  have hI₂_diff₂ : ∀ x, DeformableDifferentiableAt α₂ I₂ x :=
    fun x ↦ deformableDifferentiableAt_deformableIntegral hα₂ a hf x
  have hI₂_diff₁ : ∀ x, DeformableDifferentiableAt α₁ I₂ x :=
    fun x ↦ DifferentiableAt.deformableDifferentiableAt ((hI₂_diff₂ x).differentiableAt hα₂) α₁
  have hG_diff : ∀ x, DeformableDifferentiableAt α₁ G x :=
    fun x ↦ ((hI₂_diff₁ x).const_mul α₂).sub ((hI₁_diff x).const_mul α₁) |>.const_mul (1 / Δ)
  have hG_deriv : ∀ x, deformableDeriv α₁ G x = I₂ x := by
    intro x
    change deformableDeriv α₁ (fun s ↦ (1 / Δ) * (α₂ * I₂ s - α₁ * I₁ s)) x = I₂ x
    rw [deformableDeriv_const_mul (1 / Δ) (((hI₂_diff₁ x).const_mul α₂).sub
        ((hI₁_diff x).const_mul α₁)),
      deformableDeriv_sub ((hI₂_diff₁ x).const_mul α₂) ((hI₁_diff x).const_mul α₁),
      deformableDeriv_const_mul α₂ (hI₂_diff₁ x), deformableDeriv_const_mul α₁ (hI₁_diff x),
      deformableDeriv_eq_of_differentiableAt α₁ ((hI₂_diff₂ x).differentiableAt hα₂),
      deriv_eq_of_deformableDifferentiableAt hα₂ (hI₂_diff₂ x),
      deformableDeriv_deformableIntegral hα₂ a hf x,
      deformableDeriv_deformableIntegral hα₁ a hf x, hΔ_eq]
    have hne' : α₂ - α₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    field_simp [hα₂, hne']
    ring
  have hG_cont : Continuous (deformableDeriv α₁ G) := by
    simpa [funext hG_deriv] using Continuous.deformableIntegral α₂ a hf
  have hFTC := deformableIntegral_deformableDeriv hα₁ a hG_diff hG_cont t
  have hGa : G a = 0 := by simp [G, I₁, I₂]
  have hleft : deformableIntegral α₁ a I₂ t = deformableIntegral α₁ a (deformableDeriv α₁ G) t := by
    congr 1; exact (funext hG_deriv).symm
  rw [hleft, hFTC, hGa, mul_zero, sub_zero]

/-- **Resolvent identity**: for distinct `α₁, α₂ ∈ (0, 1]` and `f` continuous on `Set.uIcc a t`,
`deformableIntegral α₁ a (deformableIntegral α₂ a f) t` reduces to a linear combination of
`deformableIntegral α₂ a f t` and `deformableIntegral α₁ a f t`. -/
theorem deformableIntegral_comp_eq_sub {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioc 0 1)
    (hα₂ : α₂ ∈ Set.Ioc 0 1) (hne : α₁ ≠ α₂) (a t : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.uIcc a t)) :
    deformableIntegral α₁ a (deformableIntegral α₂ a f) t =
      (1 / ((1 - α₁) * α₂ - (1 - α₂) * α₁)) *
        (α₂ * deformableIntegral α₂ a f t - α₁ * deformableIntegral α₁ a f t) := by
  let clamp : ℝ → ℝ := fun x ↦ max (min a t) (min (max a t) x)
  have hclamp_mem : ∀ x, clamp x ∈ Set.uIcc a t := fun x ↦
    ⟨le_max_left _ _, max_le min_le_max (min_le_left _ x)⟩
  have hclamp_eq : ∀ x ∈ Set.uIcc a t, clamp x = x := fun x hx ↦ by
    simp only [clamp, min_eq_right hx.2, max_eq_right hx.1]
  let f_ext : ℝ → ℝ := fun x ↦ f (clamp x)
  have hf_ext_cont : Continuous f_ext :=
    hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
  have hI₂_eq : Set.EqOn (deformableIntegral α₂ a f) (deformableIntegral α₂ a f_ext)
      (Set.uIcc a t) := fun s hs ↦ deformableIntegral_congr fun x hx ↦
    (congrArg f (hclamp_eq x (Set.uIcc_subset_uIcc Set.left_mem_uIcc hs hx))).symm
  have hI₁_eq : deformableIntegral α₁ a f t = deformableIntegral α₁ a f_ext t :=
    deformableIntegral_congr fun x hx ↦ (congrArg f (hclamp_eq x hx)).symm
  rw [deformableIntegral_congr hI₂_eq,
    deformableIntegral_comp_eq_sub_continuous hα₁.1.ne' hα₂.1.ne' hne a hf_ext_cont t,
    hI₁_eq, hI₂_eq Set.right_mem_uIcc]

/-- Variant of `deformableIntegral_comp_eq_sub` in terms of `β₁, β₂` with `α₁ + β₁ = 1` and
`α₂ + β₂ = 1`. -/
theorem deformableIntegral_comp_eq_sub_of_add_eq_one {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Ioc 0 1) (hα₂ : α₂ ∈ Set.Ioc 0 1) (hβ₁ : α₁ + β₁ = 1)
    (hβ₂ : α₂ + β₂ = 1) (hne : α₁ ≠ α₂) (a t : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.uIcc a t)) :
    deformableIntegral α₁ a (deformableIntegral α₂ a f) t =
      (1 / (β₁ * α₂ - β₂ * α₁)) *
        (α₂ * deformableIntegral α₂ a f t - α₁ * deformableIntegral α₁ a f t) := by
  have h1 : 1 - α₁ = β₁ := by linarith
  have h2 : 1 - α₂ = β₂ := by linarith
  simpa [h1, h2] using deformableIntegral_comp_eq_sub hα₁ hα₂ hne a t hf

/-- **Commutativity on `Set.uIcc a t`**: for all `α₁, α₂ ∈ (0, 1]` and `f` continuous on
`Set.uIcc a t`, `deformableIntegral α₁ a` and `deformableIntegral α₂ a` commute at `t`. -/
theorem deformableIntegral_comm_uIcc {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioc 0 1)
    (hα₂ : α₂ ∈ Set.Ioc 0 1) (a t : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.uIcc a t)) :
    deformableIntegral α₁ a (deformableIntegral α₂ a f) t =
      deformableIntegral α₂ a (deformableIntegral α₁ a f) t := by
  by_cases heq : α₁ = α₂
  · subst heq; rfl
  · rw [deformableIntegral_comp_eq_sub hα₁ hα₂ heq a t hf,
      deformableIntegral_comp_eq_sub hα₂ hα₁ (Ne.symm heq) a t hf]
    have h1 : (1 - α₁) * α₂ - (1 - α₂) * α₁ = α₂ - α₁ := by ring
    have h2 : (1 - α₂) * α₁ - (1 - α₁) * α₂ = -(α₂ - α₁) := by ring
    rw [h1, h2, one_div, one_div, inv_neg]
    ring

/-- **Commutativity on `[a, b]`**: for all `α₁, α₂ ∈ (0, 1]` and `f` continuous on `[a, b]`,
`deformableIntegral α₁ a` and `deformableIntegral α₂ a` commute at every `t ∈ [a, b]`. -/
theorem deformableIntegral_comm_Icc {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioc 0 1)
    (hα₂ : α₂ ∈ Set.Ioc 0 1) {a b t : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (ht : t ∈ Set.Icc a b) :
    deformableIntegral α₁ a (deformableIntegral α₂ a f) t =
      deformableIntegral α₂ a (deformableIntegral α₁ a f) t :=
  deformableIntegral_comm_uIcc hα₁ hα₂ a t
    (hf.mono (Set.uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht))

/-- **Global commutativity**: for all `α₁, α₂ ∈ (0, 1]` and continuous `f : ℝ → ℝ`,
`deformableIntegral α₁ a (deformableIntegral α₂ a f) =
deformableIntegral α₂ a (deformableIntegral α₁ a f)`. -/
theorem deformableIntegral_comm {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioc 0 1)
    (hα₂ : α₂ ∈ Set.Ioc 0 1) (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    deformableIntegral α₁ a (deformableIntegral α₂ a f) =
      deformableIntegral α₂ a (deformableIntegral α₁ a f) :=
  funext fun t ↦ deformableIntegral_comm_uIcc hα₁ hα₂ a t hf.continuousOn

end IntegralProperties

/-! ### 4. Deformable Integrals of Elementary Functions -/

section ElementaryIntegrals

private lemma deformableIntegral_eq_of_hasDerivAt {α a : ℝ} (hα : α ≠ 0) {f G G' : ℝ → ℝ}
    (hf : Continuous f) (hG0 : G a = 0) (hG : ∀ x, HasDerivAt G (G' x) x)
    (hEq : ∀ x, (1 - α) * G x + α * G' x = f x) (t : ℝ) :
    deformableIntegral α a f t = G t := by
  have hdef : ∀ x, HasDeformableDerivAt α G (f x) x := fun x ↦ by
    have hd := HasDerivAt.hasDeformableDerivAt (hG x) α
    rwa [hEq x] at hd
  have hderiv : deformableDeriv α G = f := funext fun x ↦ (hdef x).deformableDeriv
  have hcont : Continuous (deformableDeriv α G) := by simpa [hderiv] using hf
  have hFTC := deformableIntegral_deformableDeriv hα a
    (fun x ↦ (hdef x).deformableDifferentiableAt) hcont t
  rw [← hderiv, hFTC, hG0, mul_zero, sub_zero]

/-- **Elementary deformable integral — sine**: for `α ≠ 0`,
`deformableIntegral α a Real.sin t = (1 / (α ^ 2 + (1 - α) ^ 2)) *
((1 - α) * Real.sin t - α * Real.cos t +
Real.exp (((1 - α) / α) * (a - t)) * (α * Real.cos a - (1 - α) * Real.sin a))`. -/
theorem deformableIntegral_sin {α : ℝ} (hα : α ≠ 0) (a t : ℝ) :
    deformableIntegral α a Real.sin t =
      (1 / (α ^ 2 + (1 - α) ^ 2)) *
        ((1 - α) * Real.sin t - α * Real.cos t +
          Real.exp (((1 - α) / α) * (a - t)) * (α * Real.cos a - (1 - α) * Real.sin a)) := by
  have hden : 0 < α ^ 2 + (1 - α) ^ 2 := by nlinarith [sq_nonneg (α - 1 / 2)]
  set c := α * Real.cos a - (1 - α) * Real.sin a
  set G : ℝ → ℝ := fun x ↦ (1 / (α ^ 2 + (1 - α) ^ 2)) *
    ((1 - α) * Real.sin x - α * Real.cos x + Real.exp (((1 - α) / α) * (a - x)) * c)
  have hG0 : G a = 0 := by
    simp only [G, c, sub_self, mul_zero, Real.exp_zero, one_mul]; ring
  have hG : ∀ x, HasDerivAt G ((1 / (α ^ 2 + (1 - α) ^ 2)) *
      ((1 - α) * Real.cos x - α * (-Real.sin x) +
        (-((1 - α) / α) * Real.exp (((1 - α) / α) * (a - x))) * c)) x := fun x ↦
    ((((Real.hasDerivAt_sin x).const_mul (1 - α)).fun_sub
      ((Real.hasDerivAt_cos x).const_mul α)).fun_add
      ((hasDerivAt_exp_sub ((1 - α) / α) a x).mul_const c)).const_mul _
  refine deformableIntegral_eq_of_hasDerivAt hα Real.continuous_sin hG0 hG (fun x ↦ ?_) t
  dsimp only [G]; field_simp [hα, hden.ne']; ring

/-- Variant of `deformableIntegral_sin` in terms of `β` with `α + β = 1`. -/
theorem deformableIntegral_sin_of_add_eq_one {α β : ℝ} (hα : α ≠ 0) (hβ : α + β = 1) (a t : ℝ) :
    deformableIntegral α a Real.sin t =
      (1 / (α ^ 2 + β ^ 2)) *
        (β * Real.sin t - α * Real.cos t +
          Real.exp (β / α * (a - t)) * (α * Real.cos a - β * Real.sin a)) := by
  have h : 1 - α = β := by linarith
  simpa [h] using deformableIntegral_sin hα a t

/-- **Elementary deformable integral — exponential**: for `α ≠ 0`,
`deformableIntegral α a Real.exp t = Real.exp t - Real.exp ((a - (1 - α) * t) / α)`. -/
theorem deformableIntegral_exp {α : ℝ} (hα : α ≠ 0) (a t : ℝ) :
    deformableIntegral α a Real.exp t = Real.exp t - Real.exp ((a - (1 - α) * t) / α) := by
  set G : ℝ → ℝ := fun x ↦ Real.exp x - Real.exp ((a - (1 - α) * x) / α)
  have hG0 : G a = 0 := by
    have ha : (a - (1 - α) * a) / α = a := by field_simp [hα]; ring
    simp only [G, ha, sub_self]
  have hG : ∀ x, HasDerivAt G
      (Real.exp x - (-((1 - α) / α)) * Real.exp ((a - (1 - α) * x) / α)) x := fun x ↦ by
    have hE := hasDerivAt_exp_affine (a / α) (-((1 - α) / α)) x
    have hfeq : (fun s : ℝ ↦ Real.exp (a / α + -((1 - α) / α) * s)) =
        fun s ↦ Real.exp ((a - (1 - α) * s) / α) :=
      funext fun s ↦ congrArg Real.exp (by ring)
    have hdeq : -((1 - α) / α) * Real.exp (a / α + -((1 - α) / α) * x) =
        -((1 - α) / α) * Real.exp ((a - (1 - α) * x) / α) := by
      congr 2; ring
    rw [hfeq, hdeq] at hE
    exact (Real.hasDerivAt_exp x).fun_sub hE
  refine deformableIntegral_eq_of_hasDerivAt hα Real.continuous_exp hG0 hG (fun x ↦ ?_) t
  dsimp only [G]; field_simp [hα]; ring

/-- Variant of `deformableIntegral_exp` in terms of `β` with `α + β = 1`. -/
theorem deformableIntegral_exp_of_add_eq_one {α β : ℝ} (hα : α ≠ 0) (hβ : α + β = 1) (a t : ℝ) :
    deformableIntegral α a Real.exp t = Real.exp t - Real.exp ((a - β * t) / α) := by
  have h : 1 - α = β := by linarith
  simpa [h] using deformableIntegral_exp hα a t

/-- **Elementary deformable integral — constant**: for `α ∈ (0, 1)`,
`deformableIntegral α a (fun _ ↦ c) t =
(c / (1 - α)) * (1 - Real.exp (((1 - α) / α) * (a - t)))`. -/
theorem deformableIntegral_const {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (a c t : ℝ) :
    deformableIntegral α a (fun _ ↦ c) t =
      (c / (1 - α)) * (1 - Real.exp (((1 - α) / α) * (a - t))) := by
  have hα0 : α ≠ 0 := hα.1.ne'
  have hβ0 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  set G : ℝ → ℝ := fun x ↦ (c / (1 - α)) * (1 - Real.exp (((1 - α) / α) * (a - x)))
  have hG0 : G a = 0 := by simp [G]
  have hG : ∀ x, HasDerivAt G
      ((c / (1 - α)) * (0 - (-((1 - α) / α) * Real.exp (((1 - α) / α) * (a - x))))) x :=
    fun x ↦ ((hasDerivAt_const x (1 : ℝ)).fun_sub
      (hasDerivAt_exp_sub ((1 - α) / α) a x)).const_mul (c / (1 - α))
  refine deformableIntegral_eq_of_hasDerivAt hα0 continuous_const hG0 hG (fun x ↦ ?_) t
  dsimp only [G]; field_simp [hα0, hβ0]; ring

/-- Variant of `deformableIntegral_const` in terms of `β` with `α + β = 1`. -/
theorem deformableIntegral_const_of_add_eq_one {α β : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hβ : α + β = 1) (a c t : ℝ) :
    deformableIntegral α a (fun _ ↦ c) t =
      (c / β) * (1 - Real.exp (β / α * (a - t))) := by
  have h : 1 - α = β := by linarith
  simpa [h] using deformableIntegral_const hα a c t

/-- Companion formula at `α = 1` for the deformable integral of a constant. -/
theorem deformableIntegral_one_const (a c t : ℝ) :
    deformableIntegral 1 a (fun _ ↦ c) t = c * (t - a) := by
  simp only [deformableIntegral_one, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- **Elementary deformable integral — monomial `x ^ n`**: for `α ∈ (0, 1)` and `n : ℕ`,
`deformableIntegral α 0 (fun x ↦ x ^ n) t` equals its finite polynomial expansion plus the
exponential correction term. -/
theorem deformableIntegral_zero_pow {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (n : ℕ) (t : ℝ) :
    deformableIntegral α 0 (fun x ↦ x ^ n) t =
      (1 / (1 - α)) *
        ((∑ k ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ k * (Nat.factorial n : ℝ) / (Nat.factorial (n - k) : ℝ)) *
            (α / (1 - α)) ^ k * t ^ (n - k)) +
          (-1 : ℝ) ^ (n + 1) * (Nat.factorial n : ℝ) * (α / (1 - α)) ^ n *
            Real.exp (-(((1 - α) / α) * t))) := by
  have hα0 : α ≠ 0 := hα.1.ne'
  have hβ0 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  let coeff : ℕ → ℝ := fun k ↦
    ((-1 : ℝ) ^ k * (Nat.factorial n : ℝ) / (Nat.factorial (n - k) : ℝ)) * (α / (1 - α)) ^ k
  let S : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.range (n + 1), coeff k * x ^ (n - k)
  let S' : ℝ → ℝ := fun x ↦
    ∑ k ∈ Finset.range (n + 1), coeff k * (((n - k : ℕ) : ℝ) * x ^ (n - k - 1))
  let E : ℝ → ℝ := fun x ↦
    (-1 : ℝ) ^ (n + 1) * (Nat.factorial n : ℝ) * (α / (1 - α)) ^ n *
      Real.exp (-(((1 - α) / α) * x))
  let G : ℝ → ℝ := fun x ↦ (1 / (1 - α)) * (S x + E x)
  have hS0 : S 0 = (-1 : ℝ) ^ n * (Nat.factorial n : ℝ) * (α / (1 - α)) ^ n := by
    dsimp only [S]
    rw [Finset.sum_range_succ]
    have hsum0 : ∑ k ∈ Finset.range n, coeff k * (0 : ℝ) ^ (n - k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)), mul_zero]
    rw [hsum0, zero_add, Nat.sub_self, pow_zero, mul_one]
    simp [coeff]
  have hG0 : G 0 = 0 := by
    dsimp only [G, E]; rw [hS0, mul_zero, neg_zero, Real.exp_zero, mul_one, pow_succ]; ring
  have hS_deriv : ∀ x, HasDerivAt S (S' x) x := fun x ↦ by
    simpa [S, S'] using HasDerivAt.fun_sum fun k _ ↦
      (hasDerivAt_pow (n - k) x).const_mul (coeff k)
  have hE_deriv : ∀ x, HasDerivAt E (-((1 - α) / α) * E x) x := fun x ↦ by
    have hexp := (hasDerivAt_exp_neg_linear ((1 - α) / α) x).const_mul
      ((-1 : ℝ) ^ (n + 1) * (Nat.factorial n : ℝ) * (α / (1 - α)) ^ n)
    convert hexp using 1
    dsimp only [E]; ring
  have hG_deriv : ∀ x, HasDerivAt G ((1 / (1 - α)) * (S' x + (-((1 - α) / α) * E x))) x :=
    fun x ↦ ((hS_deriv x).fun_add (hE_deriv x)).const_mul (1 / (1 - α))
  refine deformableIntegral_eq_of_hasDerivAt hα0 (continuous_pow n) hG0 hG_deriv (fun x ↦ ?_) t
  have hS_cancel : (1 - α) * S x + α * S' x = (1 - α) * x ^ n := by
    have h1 : S x = coeff 0 * x ^ n + ∑ k ∈ Finset.range n, coeff (k + 1) * x ^ (n - (k + 1)) := by
      dsimp only [S]; rw [Finset.sum_range_succ', add_comm, Nat.sub_zero]
    have h2 : S' x = ∑ k ∈ Finset.range n, coeff k * (((n - k : ℕ) : ℝ) * x ^ (n - k - 1)) := by
      dsimp only [S']; rw [Finset.sum_range_succ]; simp
    have hcoeff0 : coeff 0 = 1 := by
      have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      simp only [coeff, pow_zero, one_mul, Nat.sub_zero, div_self hfac, mul_one]
    rw [h1, h2, hcoeff0, one_mul, mul_add, Finset.mul_sum, Finset.mul_sum, add_assoc,
      ← Finset.sum_add_distrib]
    have hzero : ∑ k ∈ Finset.range n,
        ((1 - α) * (coeff (k + 1) * x ^ (n - (k + 1))) +
          α * (coeff k * (((n - k : ℕ) : ℝ) * x ^ (n - k - 1)))) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hklt : k < n := Finset.mem_range.mp hk
      have hsucc : n - k = (n - (k + 1)) + 1 := by omega
      have hfac_eq : (Nat.factorial (n - k) : ℝ) =
          ((n - k : ℕ) : ℝ) * (Nat.factorial (n - (k + 1)) : ℝ) := by
        rw [hsucc, Nat.factorial_succ, Nat.cast_mul]
      have hfac_ne : (Nat.factorial (n - (k + 1)) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hexp_eq : n - (k + 1) = n - k - 1 := by omega
      simp only [coeff, hexp_eq, hfac_eq]
      rw [pow_succ, pow_succ]
      field_simp [hβ0, hfac_ne, hnk_ne]; ring
    rw [hzero, add_zero]
  dsimp only [G]
  have hsplit : (1 - α) * ((1 / (1 - α)) * (S x + E x)) +
      α * ((1 / (1 - α)) * (S' x + -((1 - α) / α) * E x)) =
      (1 / (1 - α)) * (((1 - α) * S x + α * S' x) +
        ((1 - α) * E x + α * (-((1 - α) / α) * E x))) := by ring
  have hE_cancel : (1 - α) * E x + α * (-((1 - α) / α) * E x) = 0 := by
    field_simp [hα0]; ring
  rw [hsplit, hS_cancel, hE_cancel, add_zero]
  field_simp [hβ0]

/-- Variant of `deformableIntegral_zero_pow` in terms of `β` with `α + β = 1`. -/
theorem deformableIntegral_zero_pow_of_add_eq_one {α β : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hβ : α + β = 1) (n : ℕ) (t : ℝ) :
    deformableIntegral α 0 (fun x ↦ x ^ n) t =
      (1 / β) *
        ((∑ k ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ k * (Nat.factorial n : ℝ) / (Nat.factorial (n - k) : ℝ)) *
            (α / β) ^ k * t ^ (n - k)) +
          (-1 : ℝ) ^ (n + 1) * (Nat.factorial n : ℝ) * (α / β) ^ n *
            Real.exp (-(β / α * t))) := by
  have h : 1 - α = β := by linarith
  simpa [h] using deformableIntegral_zero_pow hα n t

/-- Companion formula at `α = 1` for the deformable integral of `x ^ n` from `0` to `t`. -/
theorem deformableIntegral_one_zero_pow (n : ℕ) (t : ℝ) :
    deformableIntegral 1 0 (fun x ↦ x ^ n) t = t ^ (n + 1) / (n + 1) := by
  rw [deformableIntegral_one]; simp

end ElementaryIntegrals

/-! ### 5. Applications to Fractional Differential Equations (Section 5) -/

section FractionalDifferentialEquations

/-- **First-order homogeneous FDE pointwise equivalence**: for `α ∈ (0, 1]`, the equation
`deformableDeriv α y t + P t * y t = 0` at `t` is equivalent to ordinary differentiability at `t`
together with `deriv y t + ((1 - α + P t) / α) * y t = 0`. -/
theorem fde_homogeneous_at_iff {α : ℝ} (hα : α ∈ Set.Ioc 0 1) {P y : ℝ → ℝ} {t : ℝ} :
    (DeformableDifferentiableAt α y t ∧ deformableDeriv α y t + P t * y t = 0) ↔
      (DifferentiableAt ℝ y t ∧ deriv y t + ((1 - α + P t) / α) * y t = 0) := by
  have hα0 : α ≠ 0 := hα.1.ne'
  rw [deformableDifferentiableAt_iff_differentiableAt hα0]
  refine and_congr_right fun hy ↦ ?_
  rw [deformableDeriv_eq_of_differentiableAt α hy]
  constructor <;> intro h
  · field_simp [hα0]; linarith
  · have h' := congrArg (fun z ↦ α * z) h
    field_simp [hα0] at h'
    linarith

private lemma fde_homogeneous_on_iff_exists_const {s : Set ℝ} (hs : IsOpen s)
    (hsc : IsPreconnected s) (hord : s.OrdConnected) {t₀ α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (ht₀ : t₀ ∈ s) {P : ℝ → ℝ} (hP : ContinuousOn P s) {y : ℝ → ℝ} :
    (∀ t ∈ s, DeformableDifferentiableAt α y t ∧ deformableDeriv α y t + P t * y t = 0) ↔
      ∃ C : ℝ, ∀ t ∈ s, y t = C * Real.exp (-(((1 - α) * t + ∫ u in t₀..t, P u) / α)) := by
  set Q : ℝ → ℝ := fun t ↦ ∫ u in t₀..t, P u
  have hQ_deriv : ∀ t ∈ s, HasDerivAt Q (P t) t := fun t ht ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hP.mono (hord.uIcc_subset ht₀ ht)).intervalIntegrable)
      (hP.stronglyMeasurableAtFilter hs t ht) (hP.continuousAt (hs.mem_nhds ht))
  have hlin_p : ∀ t ∈ s,
      HasDerivAt (fun r ↦ ((1 - α) * r + Q r) / α) ((1 - α + P t) / α) t := fun t ht ↦ by
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id t).const_mul (1 - α)).fun_add (hQ_deriv t ht)).div_const α
  constructor
  · intro h
    have hode : ∀ t ∈ s, DifferentiableAt ℝ y t ∧ deriv y t + ((1 - α + P t) / α) * y t = 0 :=
      fun t ht ↦ (fde_homogeneous_at_iff hα).mp (h t ht)
    set F : ℝ → ℝ := fun t ↦ Real.exp (((1 - α) * t + Q t) / α) * y t
    have hF_deriv : ∀ t ∈ s, HasDerivAt F 0 t := fun t ht ↦ by
      have hE := (hlin_p t ht).exp
      rw [mul_comm (Real.exp (((1 - α) * t + Q t) / α))] at hE
      have hmul := hE.fun_mul (hode t ht).1.hasDerivAt
      have hz : ((1 - α + P t) / α) * Real.exp (((1 - α) * t + Q t) / α) * y t +
          Real.exp (((1 - α) * t + Q t) / α) * deriv y t = 0 := by
        calc
          _ = Real.exp (((1 - α) * t + Q t) / α) * (deriv y t + ((1 - α + P t) / α) * y t) := by
              ring
          _ = 0 := by rw [(hode t ht).2, mul_zero]
      rwa [hz] at hmul
    obtain ⟨C, hC⟩ := hs.exists_is_const_of_deriv_eq_zero hsc
      (fun t ht ↦ (hF_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hF_deriv t ht).deriv)
    exact ⟨C, fun t ht ↦ eq_mul_exp_neg_of_exp_mul_eq' (hC t ht)⟩
  · rintro ⟨C, hy⟩ t ht
    set g : ℝ → ℝ := fun r ↦ C * Real.exp (-(((1 - α) * r + Q r) / α))
    have hexp := (hlin_p t ht).fun_neg.exp
    rw [mul_comm (Real.exp (-(((1 - α) * t + Q t) / α)))] at hexp
    have hg_deriv : HasDerivAt g (-((1 - α + P t) / α) * g t) t := by
      simpa only [g, mul_assoc, mul_left_comm, mul_comm] using hexp.const_mul C
    have hy_deriv := hg_deriv.congr_of_eventuallyEq (Filter.eventually_of_mem (hs.mem_nhds ht) hy)
    refine (fde_homogeneous_at_iff hα).mpr ⟨hy_deriv.differentiableAt, ?_⟩
    rw [hy_deriv.deriv, hy t ht]
    dsimp only [g]; ring

/-- **First-order homogeneous FDE general solution on `ℝ`**: for `α ∈ (0, 1]` and continuous `P`,
`y` solves `deformableDeriv α y t + P t * y t = 0` on `ℝ` if and only if
`y t = C * Real.exp (-(((1 - α) * t + ∫ s in (0 : ℝ)..t, P s) / α))` for some constant `C : ℝ`. -/
theorem fde_homogeneous_iff_exists_const {α : ℝ} (hα : α ∈ Set.Ioc 0 1) {P : ℝ → ℝ}
    (hP : Continuous P) {y : ℝ → ℝ} :
    (∀ t, DeformableDifferentiableAt α y t ∧ deformableDeriv α y t + P t * y t = 0) ↔
      ∃ C : ℝ, ∀ t, y t = C * Real.exp (-(((1 - α) * t + ∫ s in (0 : ℝ)..t, P s) / α)) := by
  simpa using fde_homogeneous_on_iff_exists_const isOpen_univ isPreconnected_univ ordConnected_univ
    hα (Set.mem_univ (0 : ℝ)) hP.continuousOn (y := y)

/-- Variant of `fde_homogeneous_iff_exists_const` in terms of `β` with `α + β = 1`. -/
theorem fde_homogeneous_iff_exists_const_of_add_eq_one {α β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hβ : α + β = 1) {P : ℝ → ℝ} (hP : Continuous P) {y : ℝ → ℝ} :
    (∀ t, DeformableDifferentiableAt α y t ∧ deformableDeriv α y t + P t * y t = 0) ↔
      ∃ C : ℝ, ∀ t, y t = C * Real.exp (-((β * t + ∫ s in (0 : ℝ)..t, P s) / α)) := by
  have h : 1 - α = β := by linarith
  simpa [h] using fde_homogeneous_iff_exists_const hα hP

/-- **First-order homogeneous FDE general solution on `(a, b)`**: for `α ∈ (0, 1]`, `t₀ ∈ (a, b)`,
and `P` continuous on `(a, b)`, `y` solves `deformableDeriv α y t + P t * y t = 0` on `(a, b)`
if and only if `y t = C * Real.exp (-(((1 - α) * t + ∫ s in t₀..t, P s) / α))` on `(a, b)` for
some constant `C : ℝ`. -/
theorem fde_homogeneous_Ioo_iff_exists_const {a b t₀ α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (ht₀ : t₀ ∈ Set.Ioo a b) {P : ℝ → ℝ} (hP : ContinuousOn P (Set.Ioo a b)) {y : ℝ → ℝ} :
    (∀ t ∈ Set.Ioo a b,
        DeformableDifferentiableAt α y t ∧ deformableDeriv α y t + P t * y t = 0) ↔
      ∃ C : ℝ, ∀ t ∈ Set.Ioo a b,
        y t = C * Real.exp (-(((1 - α) * t + ∫ s in t₀..t, P s) / α)) :=
  fde_homogeneous_on_iff_exists_const isOpen_Ioo isPreconnected_Ioo ordConnected_Ioo hα ht₀ hP

/-- **Non-homogeneous half-order FDE pointwise equivalence**:
`deformableDeriv (1 / 2) y t + y t = t * Real.exp (-t)` at `t` is equivalent to ordinary
differentiability at `t` together with `deriv y t + 3 * y t = 2 * t * Real.exp (-t)`. -/
theorem fde_half_inhomogeneous_at_iff {y : ℝ → ℝ} {t : ℝ} :
    (DeformableDifferentiableAt (1 / 2) y t ∧
        deformableDeriv (1 / 2) y t + y t = t * Real.exp (-t)) ↔
      (DifferentiableAt ℝ y t ∧ deriv y t + 3 * y t = 2 * t * Real.exp (-t)) := by
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  rw [deformableDifferentiableAt_iff_differentiableAt hhalf]
  refine and_congr_right fun hy ↦ ?_
  rw [deformableDeriv_eq_of_differentiableAt (1 / 2) hy]
  constructor <;> intro h <;> linarith

private lemma hasDerivAt_half_particular (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) * Real.exp (-s)) ((3 / 2 - t) * Real.exp (-t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t := by
    simpa only [id_eq, sub_zero] using (hasDerivAt_id t).fun_sub (hasDerivAt_const t (1 / 2 : ℝ))
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa only [neg_mul, one_mul] using hasDerivAt_exp_neg_linear 1 t
  have hmul := h1.fun_mul h2
  have hval : 1 * Real.exp (-t) + (t - 1 / 2) * (-Real.exp (-t)) = (3 / 2 - t) * Real.exp (-t) := by
    ring
  rwa [hval] at hmul

private lemma fde_half_inhomogeneous_on_iff_exists_const {s : Set ℝ} (hs : IsOpen s)
    (hsc : IsPreconnected s) {y : ℝ → ℝ} :
    (∀ t ∈ s, DeformableDifferentiableAt (1 / 2) y t ∧
        deformableDeriv (1 / 2) y t + y t = t * Real.exp (-t)) ↔
      ∃ C : ℝ, ∀ t ∈ s, y t = C * Real.exp (-3 * t) + (t - 1 / 2) * Real.exp (-t) := by
  let yp : ℝ → ℝ := fun r ↦ (r - 1 / 2) * Real.exp (-r)
  have hyp_ode : ∀ t, (3 / 2 - t) * Real.exp (-t) + 3 * yp t = 2 * t * Real.exp (-t) := fun t ↦ by
    dsimp only [yp]; ring
  constructor
  · intro h
    have hode : ∀ t ∈ s, DifferentiableAt ℝ y t ∧ deriv y t + 3 * y t = 2 * t * Real.exp (-t) :=
      fun t ht ↦ fde_half_inhomogeneous_at_iff.mp (h t ht)
    set F : ℝ → ℝ := fun t ↦ Real.exp (3 * t) * (y t - yp t)
    have hF_deriv : ∀ t ∈ s, HasDerivAt F 0 t := fun t ht ↦ by
      have hmul := (hasDerivAt_exp_linear 3 t).fun_mul
        ((hode t ht).1.hasDerivAt.fun_sub (hasDerivAt_half_particular t))
      have hz : 3 * Real.exp (3 * t) * (y t - yp t) +
          Real.exp (3 * t) * (deriv y t - (3 / 2 - t) * Real.exp (-t)) = 0 := by
        calc
          _ = Real.exp (3 * t) * ((deriv y t + 3 * y t) -
                ((3 / 2 - t) * Real.exp (-t) + 3 * yp t)) := by ring
          _ = 0 := by rw [(hode t ht).2, hyp_ode t, sub_self, mul_zero]
      rwa [hz] at hmul
    obtain ⟨C, hC⟩ := hs.exists_is_const_of_deriv_eq_zero hsc
      (fun t ht ↦ (hF_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hF_deriv t ht).deriv)
    refine ⟨C, fun t ht ↦ ?_⟩
    have hsub := eq_mul_exp_neg_of_exp_mul_eq (hC t ht)
    simpa only [neg_mul] using eq_add_of_sub_eq hsub
  · rintro ⟨C, hy⟩ t ht
    set g : ℝ → ℝ := fun r ↦ C * Real.exp (-3 * r) + (r - 1 / 2) * Real.exp (-r)
    have hC_deriv : HasDerivAt (fun r ↦ C * Real.exp (-3 * r)) (-3 * C * Real.exp (-3 * t)) t := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        (hasDerivAt_exp_linear (-3) t).const_mul C
    have hg_deriv : HasDerivAt g (-3 * C * Real.exp (-3 * t) + (3 / 2 - t) * Real.exp (-t)) t :=
      hC_deriv.fun_add (hasDerivAt_half_particular t)
    have hy_deriv := hg_deriv.congr_of_eventuallyEq (Filter.eventually_of_mem (hs.mem_nhds ht) hy)
    refine fde_half_inhomogeneous_at_iff.mpr ⟨hy_deriv.differentiableAt, ?_⟩
    rw [hy_deriv.deriv, hy t ht]; ring

/-- **Non-homogeneous half-order FDE general solution on `ℝ`**:
`y` solves `deformableDeriv (1 / 2) y t + y t = t * Real.exp (-t)` everywhere on `ℝ` if and only
if `y t = C * Real.exp (-3 * t) + (t - 1 / 2) * Real.exp (-t)` for some constant `C : ℝ`. -/
theorem fde_half_inhomogeneous_iff_exists_const {y : ℝ → ℝ} :
    (∀ t, DeformableDifferentiableAt (1 / 2) y t ∧
        deformableDeriv (1 / 2) y t + y t = t * Real.exp (-t)) ↔
      ∃ C : ℝ, ∀ t, y t = C * Real.exp (-3 * t) + (t - 1 / 2) * Real.exp (-t) := by
  simpa using fde_half_inhomogeneous_on_iff_exists_const isOpen_univ isPreconnected_univ (y := y)

/-- **Non-homogeneous half-order FDE general solution on `(a, b)`**:
`y` solves `deformableDeriv (1 / 2) y t + y t = t * Real.exp (-t)` on `(a, b)` if and only if
`y t = C * Real.exp (-3 * t) + (t - 1 / 2) * Real.exp (-t)` on `(a, b)` for some `C : ℝ`. -/
theorem fde_half_inhomogeneous_Ioo_iff_exists_const {a b : ℝ} {y : ℝ → ℝ} :
    (∀ t ∈ Set.Ioo a b, DeformableDifferentiableAt (1 / 2) y t ∧
        deformableDeriv (1 / 2) y t + y t = t * Real.exp (-t)) ↔
      ∃ C : ℝ, ∀ t ∈ Set.Ioo a b,
        y t = C * Real.exp (-3 * t) + (t - 1 / 2) * Real.exp (-t) :=
  fde_half_inhomogeneous_on_iff_exists_const isOpen_Ioo isPreconnected_Ioo

/-- **Second-order sequential FDE reduction to ordinary ODE**: for `α₁, α₂ ∈ (0, 1]`,
`deformableDeriv α₂ (deformableDeriv α₁ y) t = 0` on `ℝ` is equivalent to `y` and `deriv y`
being differentiable everywhere and satisfying
`α₁ * α₂ * iteratedDeriv 2 y t + (α₁ * (1 - α₂) + α₂ * (1 - α₁)) * deriv y t +
(1 - α₁) * (1 - α₂) * y t = 0`. -/
theorem fde_second_order_iff_ode {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioc 0 1) (hα₂ : α₂ ∈ Set.Ioc 0 1)
    {y : ℝ → ℝ} :
    ((∀ t, DeformableDifferentiableAt α₁ y t) ∧
        ∀ t, DeformableDifferentiableAt α₂ (deformableDeriv α₁ y) t ∧
          deformableDeriv α₂ (deformableDeriv α₁ y) t = 0) ↔
      (Differentiable ℝ y ∧ Differentiable ℝ (deriv y) ∧
        ∀ t, α₁ * α₂ * iteratedDeriv 2 y t + (α₁ * (1 - α₂) + α₂ * (1 - α₁)) * deriv y t +
          (1 - α₁) * (1 - α₂) * y t = 0) := by
  have hα₁0 : α₁ ≠ 0 := hα₁.1.ne'
  have hα₂0 : α₂ ≠ 0 := hα₂.1.ne'
  constructor
  · rintro ⟨hy, hu⟩
    have hy_diff : Differentiable ℝ y := fun t ↦ (hy t).differentiableAt hα₁0
    have hu_diff : Differentiable ℝ (deformableDeriv α₁ y) :=
      fun t ↦ (hu t).1.differentiableAt hα₂0
    have hderiv_eq : deriv y = fun t ↦ α₁⁻¹ * (deformableDeriv α₁ y t - (1 - α₁) * y t) := by
      ext t; rw [deriv_eq_of_deformableDifferentiableAt hα₁0 (hy t)]; field_simp [hα₁0]
    have hderiv_diff : Differentiable ℝ (deriv y) := by
      rw [hderiv_eq]; exact (hu_diff.sub (hy_diff.const_mul (1 - α₁))).const_mul α₁⁻¹
    refine ⟨hy_diff, hderiv_diff, fun t ↦ ?_⟩
    have hcomp := deformableDeriv_comp_deformableDeriv_eq α₂ α₁
      (Eventually.of_forall hy_diff) (hderiv_diff t)
    rw [(hu t).2] at hcomp; linarith [hcomp]
  · rintro ⟨hy_diff, hderiv_diff, hode⟩
    refine ⟨fun t ↦ DifferentiableAt.deformableDifferentiableAt (hy_diff t) α₁, fun t ↦ ⟨?_, ?_⟩⟩
    · have hu_eq : deformableDeriv α₁ y = fun s ↦ (1 - α₁) * y s + α₁ * deriv y s :=
        funext fun s ↦ deformableDeriv_eq_of_differentiableAt α₁ (hy_diff s)
      have hu_diff : DifferentiableAt ℝ (deformableDeriv α₁ y) t := by
        rw [hu_eq]; exact ((hy_diff t).const_mul (1 - α₁)).fun_add ((hderiv_diff t).const_mul α₁)
      exact DifferentiableAt.deformableDifferentiableAt hu_diff α₂
    · have hcomp := deformableDeriv_comp_deformableDeriv_eq α₂ α₁
        (Eventually.of_forall hy_diff) (hderiv_diff t)
      rw [hcomp]; linarith [hode t]

/-- Variant of `fde_second_order_iff_ode` in terms of `β₁, β₂` with `α₁ + β₁ = 1`,
`α₂ + β₂ = 1`. -/
theorem fde_second_order_iff_ode_of_add_eq_one {α₁ β₁ α₂ β₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioc 0 1)
    (hα₂ : α₂ ∈ Set.Ioc 0 1) (hβ₁ : α₁ + β₁ = 1) (hβ₂ : α₂ + β₂ = 1) {y : ℝ → ℝ} :
    ((∀ t, DeformableDifferentiableAt α₁ y t) ∧
        ∀ t, DeformableDifferentiableAt α₂ (deformableDeriv α₁ y) t ∧
          deformableDeriv α₂ (deformableDeriv α₁ y) t = 0) ↔
      (Differentiable ℝ y ∧ Differentiable ℝ (deriv y) ∧
        ∀ t, α₁ * α₂ * iteratedDeriv 2 y t + (α₁ * β₂ + α₂ * β₁) * deriv y t +
          β₁ * β₂ * y t = 0) := by
  have h1 : 1 - α₁ = β₁ := by linarith
  have h2 : 1 - α₂ = β₂ := by linarith
  simpa [h1, h2] using fde_second_order_iff_ode hα₁ hα₂

/-- **Auxiliary equation roots**: for `α₁ > 0` and `α₂ > 0`, the roots of the characteristic
quadratic `α₁ * α₂ * r ^ 2 + (α₁ * (1 - α₂) + α₂ * (1 - α₁)) * r + (1 - α₁) * (1 - α₂) = 0`
are `-((1 - α₁) / α₁)` and `-((1 - α₂) / α₂)`. -/
theorem fde_second_order_aux_roots_iff {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (r : ℝ) :
    α₁ * α₂ * r ^ 2 + (α₁ * (1 - α₂) + α₂ * (1 - α₁)) * r + (1 - α₁) * (1 - α₂) = 0 ↔
      r = -((1 - α₁) / α₁) ∨ r = -((1 - α₂) / α₂) := by
  have hfac : α₁ * α₂ * r ^ 2 + (α₁ * (1 - α₂) + α₂ * (1 - α₁)) * r + (1 - α₁) * (1 - α₂) =
      (α₁ * r + (1 - α₁)) * (α₂ * r + (1 - α₂)) := by ring
  rw [hfac, mul_eq_zero]
  refine or_congr ?_ ?_
  · constructor <;> intro h
    · field_simp [hα₁.ne']; linarith
    · rw [h]; field_simp [hα₁.ne']; ring
  · constructor <;> intro h
    · field_simp [hα₂.ne']; linarith
    · rw [h]; field_simp [hα₂.ne']; ring

/-- Variant of `fde_second_order_aux_roots_iff` in terms of `β₁, β₂` with `α₁ + β₁ = 1`,
`α₂ + β₂ = 1`. -/
theorem fde_second_order_aux_roots_iff_of_add_eq_one {α₁ β₁ α₂ β₂ : ℝ} (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hβ₁ : α₁ + β₁ = 1) (hβ₂ : α₂ + β₂ = 1) (r : ℝ) :
    α₁ * α₂ * r ^ 2 + (α₁ * β₂ + α₂ * β₁) * r + β₁ * β₂ = 0 ↔
      r = -(β₁ / α₁) ∨ r = -(β₂ / α₂) := by
  have h1 : 1 - α₁ = β₁ := by linarith
  have h2 : 1 - α₂ = β₂ := by linarith
  simpa [h1, h2] using fde_second_order_aux_roots_iff hα₁ hα₂ r

/-- For nonzero `α₁, α₂`, the two characteristic roots `-((1 - α₁) / α₁)` and `-((1 - α₂) / α₂)`
are distinct if and only if `α₁ ≠ α₂`. -/
theorem fde_second_order_roots_ne_iff {α₁ α₂ : ℝ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) :
    -((1 - α₁) / α₁) ≠ -((1 - α₂) / α₂) ↔ α₁ ≠ α₂ := by
  refine not_congr ?_
  rw [neg_inj]
  constructor <;> intro h
  · field_simp [hα₁, hα₂] at h; linarith
  · subst h; rfl

private lemma hasDeformableDerivAt_exp_scaled (α c r t : ℝ) :
    HasDeformableDerivAt α (fun s ↦ c * Real.exp (r * s))
      (c * ((1 - α) + α * r) * Real.exp (r * t)) t := by
  have hdef := HasDerivAt.hasDeformableDerivAt ((hasDerivAt_exp_linear r t).const_mul c) α
  have hval : (1 - α) * (c * Real.exp (r * t)) + α * (c * (r * Real.exp (r * t))) =
      c * ((1 - α) + α * r) * Real.exp (r * t) := by ring
  rwa [hval] at hdef

private lemma hasDeformableDerivAt_linear_exp_scaled (α C₁ C₂ : ℝ) (hα : α ≠ 0) (t : ℝ) :
    HasDeformableDerivAt α
      (fun s ↦ (C₁ + C₂ * s) * Real.exp (-(((1 - α) / α) * s)))
      (α * C₂ * Real.exp (-(((1 - α) / α) * t))) t := by
  have hlin1 : HasDerivAt (fun s ↦ C₁ + C₂ * s) C₂ t := by
    simpa only [id_eq, zero_add, mul_one] using
      (hasDerivAt_const t C₁).fun_add ((hasDerivAt_id t).const_mul C₂)
  have hdef := HasDerivAt.hasDeformableDerivAt
    (hlin1.fun_mul (hasDerivAt_exp_neg_linear ((1 - α) / α) t)) α
  have hval : (1 - α) * ((C₁ + C₂ * t) * Real.exp (-(((1 - α) / α) * t))) +
      α * (C₂ * Real.exp (-(((1 - α) / α) * t)) +
        (C₁ + C₂ * t) * (-((1 - α) / α) * Real.exp (-(((1 - α) / α) * t)))) =
      α * C₂ * Real.exp (-(((1 - α) / α) * t)) := by
    field_simp [hα]; ring
  rwa [hval] at hdef

private lemma fde_second_order_distinct_on_iff_exists_const {s : Set ℝ} (hs : IsOpen s)
    (hsc : IsPreconnected s) (hord : s.OrdConnected) {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioc 0 1)
    (hα₂ : α₂ ∈ Set.Ioc 0 1) (hne : α₁ ≠ α₂) {y : ℝ → ℝ} :
    ((∀ t ∈ s, DeformableDifferentiableAt α₁ y t) ∧
        ∀ t ∈ s, DeformableDifferentiableAt α₂ (deformableDeriv α₁ y) t ∧
          deformableDeriv α₂ (deformableDeriv α₁ y) t = 0) ↔
      ∃ C₁ C₂ : ℝ, ∀ t ∈ s,
        y t = C₁ * Real.exp (-(((1 - α₁) / α₁) * t)) +
          C₂ * Real.exp (-(((1 - α₂) / α₂) * t)) := by
  have hα₁0 : α₁ ≠ 0 := hα₁.1.ne'
  have hα₂0 : α₂ ≠ 0 := hα₂.1.ne'
  set μ : ℝ := (1 - α₁) / α₁ - (1 - α₂) / α₂
  have hμ : μ ≠ 0 := fun h ↦
    ((fde_second_order_roots_ne_iff hα₁0 hα₂0).mpr hne) (by linarith)
  constructor
  · rintro ⟨hy, hu⟩
    rcases s.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
    · exact ⟨0, 0, fun _ h ↦ h.elim⟩
    · have hu0 : ∀ t ∈ s, DeformableDifferentiableAt α₂ (deformableDeriv α₁ y) t ∧
          deformableDeriv α₂ (deformableDeriv α₁ y) t + 0 * deformableDeriv α₁ y t = 0 :=
        fun t ht ↦ ⟨(hu t ht).1, by simpa using (hu t ht).2⟩
      obtain ⟨K, hK⟩ := (fde_homogeneous_on_iff_exists_const hs hsc hord hα₂ ht₀
        continuousOn_const).mp hu0
      have hK' : ∀ t ∈ s, deformableDeriv α₁ y t = K * Real.exp (-(((1 - α₂) / α₂) * t)) :=
        fun t ht ↦ by simpa [div_mul_eq_mul_div] using hK t ht
      set F : ℝ → ℝ := fun t ↦
        Real.exp (((1 - α₁) / α₁) * t) * y t - (K / (α₁ * μ)) * Real.exp (μ * t)
      have hF_deriv : ∀ t ∈ s, HasDerivAt F 0 t := fun t ht ↦ by
        have hEμ : HasDerivAt (fun r ↦ (K / (α₁ * μ)) * Real.exp (μ * r))
            ((K / α₁) * Real.exp (μ * t)) t := by
          have hc := (hasDerivAt_exp_linear μ t).const_mul (K / (α₁ * μ))
          have hval : (K / (α₁ * μ)) * (μ * Real.exp (μ * t)) = (K / α₁) * Real.exp (μ * t) := by
            field_simp [hα₁0, hμ]
          rwa [hval] at hc
        have hmul := ((hasDerivAt_exp_linear ((1 - α₁) / α₁) t).fun_mul
          ((hy t ht).differentiableAt hα₁0).hasDerivAt).fun_sub hEμ
        have hprod : Real.exp (((1 - α₁) / α₁) * t) *
            Real.exp (-(((1 - α₂) / α₂) * t)) = Real.exp (μ * t) := by
          rw [← Real.exp_add]; congr 1; simp only [μ]; ring
        have hz : ((1 - α₁) / α₁) * Real.exp (((1 - α₁) / α₁) * t) * y t +
            Real.exp (((1 - α₁) / α₁) * t) * deriv y t - (K / α₁) * Real.exp (μ * t) = 0 := by
          rw [deriv_eq_of_deformableDifferentiableAt hα₁0 (hy t ht), hK' t ht]
          calc
            _ = (K / α₁) * (Real.exp (((1 - α₁) / α₁) * t) *
                  Real.exp (-(((1 - α₂) / α₂) * t))) - (K / α₁) * Real.exp (μ * t) := by
                field_simp [hα₁0]; ring
            _ = 0 := by rw [hprod, sub_self]
        rwa [hz] at hmul
      obtain ⟨C₁, hC₁⟩ := hs.exists_is_const_of_deriv_eq_zero hsc
        (fun t ht ↦ (hF_deriv t ht).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ (hF_deriv t ht).deriv)
      refine ⟨C₁, K / (α₁ * μ), fun t ht ↦ ?_⟩
      have hinv₂ : Real.exp (-(((1 - α₁) / α₁) * t)) * Real.exp (μ * t) =
          Real.exp (-(((1 - α₂) / α₂) * t)) := by
        rw [← Real.exp_add]; congr 1; simp only [μ]; ring
      have hy_eq := eq_mul_exp_neg_of_exp_mul_eq (by linarith [hC₁ t ht] :
        Real.exp (((1 - α₁) / α₁) * t) * y t = C₁ + (K / (α₁ * μ)) * Real.exp (μ * t))
      rw [hy_eq, add_mul, mul_assoc (K / (α₁ * μ)), mul_comm (Real.exp (μ * t)), hinv₂]
  · rintro ⟨C₁, C₂, hy⟩
    set g : ℝ → ℝ := fun r ↦
      C₁ * Real.exp (-(((1 - α₁) / α₁) * r)) + C₂ * Real.exp (-(((1 - α₂) / α₂) * r))
    set u_exp : ℝ → ℝ := fun r ↦
      (C₂ * ((1 - α₁) + α₁ * (-((1 - α₂) / α₂)))) * Real.exp (-(((1 - α₂) / α₂) * r))
    have hg_def : ∀ t, HasDeformableDerivAt α₁ g (u_exp t) t := fun t ↦ by
      have hab := (hasDeformableDerivAt_exp_scaled α₁ C₁ (-((1 - α₁) / α₁)) t).add
        (hasDeformableDerivAt_exp_scaled α₁ C₂ (-((1 - α₂) / α₂)) t)
      convert hab using 1
      · ext r; simp only [g, neg_mul]
      · simp only [u_exp, neg_mul]; field_simp [hα₁0]; ring
    have hy_ev : ∀ t ∈ s, y =ᶠ[𝓝 t] g := fun t ht ↦ Filter.eventually_of_mem (hs.mem_nhds ht) hy
    refine ⟨fun t ht ↦ (hg_def t).deformableDifferentiableAt.congr_of_eventuallyEq
        (hy_ev t ht).symm, fun t ht ↦ ?_⟩
    have hev_u : deformableDeriv α₁ y =ᶠ[𝓝 t] u_exp :=
      Filter.eventually_of_mem (hs.mem_nhds ht) fun r hr ↦ by
        rw [deformableDeriv_congr_of_eventuallyEq (hy_ev r hr), (hg_def r).deformableDeriv]
    have h2 := hasDeformableDerivAt_exp_scaled α₂
      (C₂ * ((1 - α₁) + α₁ * (-((1 - α₂) / α₂)))) (-((1 - α₂) / α₂)) t
    have h2' : HasDeformableDerivAt α₂ u_exp 0 t := by
      convert h2 using 1
      · ext r; simp only [u_exp, neg_mul]
      · field_simp [hα₂0]; ring
    have h2y := h2'.congr_of_eventuallyEq hev_u.symm
    exact ⟨h2y.deformableDifferentiableAt, h2y.deformableDeriv⟩

/-- **Second-order sequential FDE general solution (distinct roots, on `ℝ`)**: for
`α₁, α₂ ∈ (0, 1]` with `α₁ ≠ α₂`, `y` solves `deformableDeriv α₂ (deformableDeriv α₁ y) t = 0`
on `ℝ` if and only if `y t = C₁ * Real.exp (-(((1 - α₁) / α₁) * t)) +
C₂ * Real.exp (-(((1 - α₂) / α₂) * t))` for some constants `C₁, C₂ : ℝ`. -/
theorem fde_second_order_distinct_iff_exists_const {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioc 0 1)
    (hα₂ : α₂ ∈ Set.Ioc 0 1) (hne : α₁ ≠ α₂) {y : ℝ → ℝ} :
    ((∀ t, DeformableDifferentiableAt α₁ y t) ∧
        ∀ t, DeformableDifferentiableAt α₂ (deformableDeriv α₁ y) t ∧
          deformableDeriv α₂ (deformableDeriv α₁ y) t = 0) ↔
      ∃ C₁ C₂ : ℝ, ∀ t,
        y t = C₁ * Real.exp (-(((1 - α₁) / α₁) * t)) +
          C₂ * Real.exp (-(((1 - α₂) / α₂) * t)) := by
  simpa using fde_second_order_distinct_on_iff_exists_const isOpen_univ isPreconnected_univ
    ordConnected_univ hα₁ hα₂ hne (y := y)

/-- Variant of `fde_second_order_distinct_iff_exists_const` in terms of `β₁, β₂` with
`α₁ + β₁ = 1`, `α₂ + β₂ = 1`. -/
theorem fde_second_order_distinct_iff_exists_const_of_add_eq_one {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Ioc 0 1) (hα₂ : α₂ ∈ Set.Ioc 0 1) (hβ₁ : α₁ + β₁ = 1)
    (hβ₂ : α₂ + β₂ = 1) (hne : α₁ ≠ α₂) {y : ℝ → ℝ} :
    ((∀ t, DeformableDifferentiableAt α₁ y t) ∧
        ∀ t, DeformableDifferentiableAt α₂ (deformableDeriv α₁ y) t ∧
          deformableDeriv α₂ (deformableDeriv α₁ y) t = 0) ↔
      ∃ C₁ C₂ : ℝ, ∀ t,
        y t = C₁ * Real.exp (-(β₁ / α₁ * t)) + C₂ * Real.exp (-(β₂ / α₂ * t)) := by
  have h1 : 1 - α₁ = β₁ := by linarith
  have h2 : 1 - α₂ = β₂ := by linarith
  simpa [h1, h2] using fde_second_order_distinct_iff_exists_const hα₁ hα₂ hne

/-- **Second-order sequential FDE general solution (distinct roots, on `(a, b)`)**: for
`α₁, α₂ ∈ (0, 1]` with `α₁ ≠ α₂`, `y` solves `deformableDeriv α₂ (deformableDeriv α₁ y) t = 0`
on `(a, b)` if and only if `y t = C₁ * Real.exp (-(((1 - α₁) / α₁) * t)) +
C₂ * Real.exp (-(((1 - α₂) / α₂) * t))` on `(a, b)` for some `C₁, C₂ : ℝ`. -/
theorem fde_second_order_distinct_Ioo_iff_exists_const {a b α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioc 0 1)
    (hα₂ : α₂ ∈ Set.Ioc 0 1) (hne : α₁ ≠ α₂) {y : ℝ → ℝ} :
    ((∀ t ∈ Set.Ioo a b, DeformableDifferentiableAt α₁ y t) ∧
        ∀ t ∈ Set.Ioo a b, DeformableDifferentiableAt α₂ (deformableDeriv α₁ y) t ∧
          deformableDeriv α₂ (deformableDeriv α₁ y) t = 0) ↔
      ∃ C₁ C₂ : ℝ, ∀ t ∈ Set.Ioo a b,
        y t = C₁ * Real.exp (-(((1 - α₁) / α₁) * t)) +
          C₂ * Real.exp (-(((1 - α₂) / α₂) * t)) :=
  fde_second_order_distinct_on_iff_exists_const isOpen_Ioo isPreconnected_Ioo ordConnected_Ioo
    hα₁ hα₂ hne

private lemma fde_second_order_repeated_on_iff_exists_const {s : Set ℝ} (hs : IsOpen s)
    (hsc : IsPreconnected s) (hord : s.OrdConnected) {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {y : ℝ → ℝ} :
    ((∀ t ∈ s, DeformableDifferentiableAt α y t) ∧
        ∀ t ∈ s, DeformableDifferentiableAt α (deformableDeriv α y) t ∧
          deformableDeriv α (deformableDeriv α y) t = 0) ↔
      ∃ C₁ C₂ : ℝ, ∀ t ∈ s, y t = (C₁ + C₂ * t) * Real.exp (-(((1 - α) / α) * t)) := by
  have hα0 : α ≠ 0 := hα.1.ne'
  constructor
  · rintro ⟨hy, hu⟩
    rcases s.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
    · exact ⟨0, 0, fun _ h ↦ h.elim⟩
    · have hu0 : ∀ t ∈ s, DeformableDifferentiableAt α (deformableDeriv α y) t ∧
          deformableDeriv α (deformableDeriv α y) t + 0 * deformableDeriv α y t = 0 :=
        fun t ht ↦ ⟨(hu t ht).1, by simpa using (hu t ht).2⟩
      obtain ⟨K, hK⟩ := (fde_homogeneous_on_iff_exists_const hs hsc hord hα ht₀
        continuousOn_const).mp hu0
      have hK' : ∀ t ∈ s, deformableDeriv α y t = K * Real.exp (-(((1 - α) / α) * t)) :=
        fun t ht ↦ by simpa [div_mul_eq_mul_div] using hK t ht
      set F : ℝ → ℝ := fun t ↦ Real.exp (((1 - α) / α) * t) * y t - (K / α) * t
      have hF_deriv : ∀ t ∈ s, HasDerivAt F 0 t := fun t ht ↦ by
        have hlin : HasDerivAt (fun r ↦ (K / α) * r) (K / α) t := by
          simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (K / α)
        have hmul := ((hasDerivAt_exp_linear ((1 - α) / α) t).fun_mul
          ((hy t ht).differentiableAt hα0).hasDerivAt).fun_sub hlin
        have hz : ((1 - α) / α) * Real.exp (((1 - α) / α) * t) * y t +
            Real.exp (((1 - α) / α) * t) * deriv y t - K / α = 0 := by
          rw [deriv_eq_of_deformableDifferentiableAt hα0 (hy t ht), hK' t ht]
          calc
            _ = (K / α) * (Real.exp (((1 - α) / α) * t) *
                  Real.exp (-(((1 - α) / α) * t))) - K / α := by field_simp [hα0]; ring
            _ = 0 := by rw [exp_mul_exp_neg, mul_one, sub_self]
        rwa [hz] at hmul
      obtain ⟨C₁, hC₁⟩ := hs.exists_is_const_of_deriv_eq_zero hsc
        (fun t ht ↦ (hF_deriv t ht).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ (hF_deriv t ht).deriv)
      refine ⟨C₁, K / α, fun t ht ↦ ?_⟩
      exact eq_mul_exp_neg_of_exp_mul_eq (by linarith [hC₁ t ht] :
        Real.exp (((1 - α) / α) * t) * y t = C₁ + (K / α) * t)
  · rintro ⟨C₁, C₂, hy⟩
    set g : ℝ → ℝ := fun r ↦ (C₁ + C₂ * r) * Real.exp (-(((1 - α) / α) * r))
    set u_exp : ℝ → ℝ := fun r ↦ (α * C₂) * Real.exp (-(((1 - α) / α) * r))
    have hg_def : ∀ t, HasDeformableDerivAt α g (u_exp t) t :=
      fun t ↦ hasDeformableDerivAt_linear_exp_scaled α C₁ C₂ hα0 t
    have hy_ev : ∀ t ∈ s, y =ᶠ[𝓝 t] g := fun t ht ↦ Filter.eventually_of_mem (hs.mem_nhds ht) hy
    refine ⟨fun t ht ↦ (hg_def t).deformableDifferentiableAt.congr_of_eventuallyEq
        (hy_ev t ht).symm, fun t ht ↦ ?_⟩
    have hev_u : deformableDeriv α y =ᶠ[𝓝 t] u_exp :=
      Filter.eventually_of_mem (hs.mem_nhds ht) fun r hr ↦ by
        rw [deformableDeriv_congr_of_eventuallyEq (hy_ev r hr), (hg_def r).deformableDeriv]
    have h2 := hasDeformableDerivAt_exp_scaled α (α * C₂) (-((1 - α) / α)) t
    have h2' : HasDeformableDerivAt α u_exp 0 t := by
      convert h2 using 1
      · ext r; simp only [u_exp, neg_mul]
      · field_simp [hα0]; ring
    have h2y := h2'.congr_of_eventuallyEq hev_u.symm
    exact ⟨h2y.deformableDifferentiableAt, h2y.deformableDeriv⟩

/-- **Second-order sequential FDE general solution (repeated root, on `ℝ`)**: for `α ∈ (0, 1]`,
`y` solves `deformableDeriv α (deformableDeriv α y) t = 0` on `ℝ` if and only if
`y t = (C₁ + C₂ * t) * Real.exp (-(((1 - α) / α) * t))` for some constants `C₁, C₂ : ℝ`. -/
theorem fde_second_order_repeated_iff_exists_const {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {y : ℝ → ℝ} :
    ((∀ t, DeformableDifferentiableAt α y t) ∧
        ∀ t, DeformableDifferentiableAt α (deformableDeriv α y) t ∧
          deformableDeriv α (deformableDeriv α y) t = 0) ↔
      ∃ C₁ C₂ : ℝ, ∀ t, y t = (C₁ + C₂ * t) * Real.exp (-(((1 - α) / α) * t)) := by
  simpa using fde_second_order_repeated_on_iff_exists_const isOpen_univ isPreconnected_univ
    ordConnected_univ hα (y := y)

/-- Variant of `fde_second_order_repeated_iff_exists_const` in terms of `β` with `α + β = 1`. -/
theorem fde_second_order_repeated_iff_exists_const_of_add_eq_one {α β : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : α + β = 1) {y : ℝ → ℝ} :
    ((∀ t, DeformableDifferentiableAt α y t) ∧
        ∀ t, DeformableDifferentiableAt α (deformableDeriv α y) t ∧
          deformableDeriv α (deformableDeriv α y) t = 0) ↔
      ∃ C₁ C₂ : ℝ, ∀ t, y t = (C₁ + C₂ * t) * Real.exp (-(β / α * t)) := by
  have h : 1 - α = β := by linarith
  simpa [h] using fde_second_order_repeated_iff_exists_const hα

/-- **Second-order sequential FDE general solution (repeated root, on `(a, b)`)**: for
`α ∈ (0, 1]`, `y` solves `deformableDeriv α (deformableDeriv α y) t = 0` on `(a, b)` if and
only if `y t = (C₁ + C₂ * t) * Real.exp (-(((1 - α) / α) * t))` on `(a, b)` for some
`C₁, C₂ : ℝ`. -/
theorem fde_second_order_repeated_Ioo_iff_exists_const {a b α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {y : ℝ → ℝ} :
    ((∀ t ∈ Set.Ioo a b, DeformableDifferentiableAt α y t) ∧
        ∀ t ∈ Set.Ioo a b, DeformableDifferentiableAt α (deformableDeriv α y) t ∧
          deformableDeriv α (deformableDeriv α y) t = 0) ↔
      ∃ C₁ C₂ : ℝ, ∀ t ∈ Set.Ioo a b,
        y t = (C₁ + C₂ * t) * Real.exp (-(((1 - α) / α) * t)) :=
  fde_second_order_repeated_on_iff_exists_const isOpen_Ioo isPreconnected_Ioo ordConnected_Ioo hα

end FractionalDifferentialEquations

end Papers.arxiv_1705_00962
