module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson L. A. de Araujo, Abílio Lemos,
   Alexandre Miranda Alves, Kennedy Martins Pedroso, "Some results on Ricatti Equations, Floquet
   Theory and Applications", arXiv:1705.02373v1, https://arxiv.org/abs/1705.02373v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1705_02373.PlanarFloquet
public import PaperLib.Dynamics.FixedPoints.LeraySchauderIndex

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Periodic Riccati Existence via Schauder Fixed Point and Floquet Multipliers

This module formalizes Section 1 (Proposition 1.2 and Theorem 1.3) and Section 3.1 of Araujo,
Lemos, Alves, and Pedroso (`arXiv:1705.02373v1`), establishing the existence of `T`-periodic
solutions to scalar Riccati equations via the periodic Green's function and the Schauder fixed-point
theorem (derived under standard Lean axioms from `Dynamics.leraySchauderIndex`), together with the
resulting characterization of Floquet multipliers for planar linear periodic systems.

## Main declarations

* `Papers.arxiv_1705_02373.periodicGreen`, `Papers.arxiv_1705_02373.periodicGreenBound`,
  `Papers.arxiv_1705_02373.periodicForcingSol`,
  `Papers.arxiv_1705_02373.periodicForcingBound`: the periodic Green's function `G(t, s)` of
  the linear operator `x ↦ x' - b(t) x`, its uniform bound `M`, the forced linear periodic
  solution `ψ(t) = ∫_0^T G(t, s) c(s) ds`, and its uniform bound `N`.
* `Papers.arxiv_1705_02373.greenIntegralOp`: the smooth periodic Green integral operator
  solving `y' = b(t) y + f(t)` with period `T`.
* `Papers.arxiv_1705_02373.prop1_2_periodic_riccati`: Proposition 1.2 (Mokhtarzadeh–Pournaki–
  Razani), proving existence of a `T`-periodic global solution `x` of
  `x' = c(t) + b(t) x + a(t) x^2` in the closed ball `sup_{0 ≤ t ≤ T} |x(t) - ψ(t)| ≤ N` whenever
  `∫_0^T b(t) dt ≠ 0` and `∫_0^T |a(t)| dt ≤ 1 / (4 M N)`.
* `Papers.arxiv_1705_02373.thm1_3_floquet_multipliers_of_riccati`: Theorem 1.3, deducing a
  `T`-periodic solution `σ` of the associated Riccati equation and the exact Floquet multipliers
  `λ₁ = exp ∫_0^T (p₂₂(t) + p₂₁(t) σ(t)) dt` and `λ₂ = exp ∫_0^T (p₁₁(t) - p₂₁(t) σ(t)) dt` of the
  planar periodic system.

## Source correspondence

- Specification file: `arXiv:1705.02373v1` (`main.tex`, Section 1, lines 298–357, and
  Section 3.1, lines 443–448).
- Periodic Green's function and bounds (Eq. (6), Eq. (9), Eq. (10)):
  `periodicGreen`, `periodicGreenBound`, `periodicForcingSol`, `periodicForcingBound`,
  `greenIntegralOp`.
- Periodic Riccati existence (Proposition 1.2, Eq. (7), Eq. (8)):
  `prop1_2_periodic_riccati`.
- Floquet multipliers from periodic Riccati solution (Theorem 1.3):
  `thm1_3_floquet_multipliers_of_riccati`.

## Formalization notes

None.
-/

public section

open Set Filter Topology Metric MeasureTheory intervalIntegral Polynomial
open scoped Matrix.Norms.Operator

namespace Papers.arxiv_1705_02373

/-! ### 1. Periodic Green's Function and Uniform Bounds -/

/-- The periodic Green's function `G(t, s)` of the first-order periodic operator `x ↦ x' - b(t) x`
on `[0, T]`, defined by `exp(∫_s^t b) / (1 - exp(∫_0^T b))` for `s ≤ t` and
`exp(∫_0^T b) * exp(∫_s^t b) / (1 - exp(∫_0^T b))` for `t < s`. -/
noncomputable def periodicGreen (b : ℝ → ℝ) (T t s : ℝ) : ℝ :=
  if s ≤ t then
    Real.exp (∫ r in s..t, b r) / (1 - Real.exp (∫ r in 0..T, b r))
  else
    (Real.exp (∫ r in 0..T, b r) * Real.exp (∫ r in s..t, b r)) /
      (1 - Real.exp (∫ r in 0..T, b r))

/-- Unfolded piecewise definition of `periodicGreen`. -/
theorem periodicGreen_def (b : ℝ → ℝ) (T t s : ℝ) :
    periodicGreen b T t s =
      if s ≤ t then
        Real.exp (∫ r in s..t, b r) / (1 - Real.exp (∫ r in 0..T, b r))
      else
        (Real.exp (∫ r in 0..T, b r) * Real.exp (∫ r in s..t, b r)) /
          (1 - Real.exp (∫ r in 0..T, b r)) := by rfl

/-- Evaluation of `periodicGreen` in the lower triangle `s ≤ t`. -/
theorem periodicGreen_of_le {b : ℝ → ℝ} {T t s : ℝ} (hst : s ≤ t) :
    periodicGreen b T t s =
      Real.exp (∫ r in s..t, b r) / (1 - Real.exp (∫ r in 0..T, b r)) := by
  rw [periodicGreen_def, ite_eq_left_iff.mpr fun h ↦ absurd hst h]

/-- Evaluation of `periodicGreen` in the strict upper triangle `t < s`. -/
theorem periodicGreen_of_gt {b : ℝ → ℝ} {T t s : ℝ} (hts : t < s) :
    periodicGreen b T t s =
      (Real.exp (∫ r in 0..T, b r) * Real.exp (∫ r in s..t, b r)) /
        (1 - Real.exp (∫ r in 0..T, b r)) := by
  rw [periodicGreen_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hts)]

/-- The uniform bound `M = sup_{0 ≤ t, s ≤ T} |G(t, s)|` of the periodic Green's function. -/
noncomputable def periodicGreenBound (b : ℝ → ℝ) (T : ℝ) : ℝ :=
  sSup (Set.image2 (fun t s ↦ |periodicGreen b T t s|) (Set.Icc 0 T) (Set.Icc 0 T))

/-- Unfolded supremum definition of `periodicGreenBound`. -/
theorem periodicGreenBound_def (b : ℝ → ℝ) (T : ℝ) :
    periodicGreenBound b T =
      sSup (Set.image2 (fun t s ↦ |periodicGreen b T t s|) (Set.Icc 0 T) (Set.Icc 0 T)) := by rfl

/-- The forced `T`-periodic linear solution `ψ(t) = ∫_0^T G(t, s) c(s) ds`. -/
noncomputable def periodicForcingSol (b c : ℝ → ℝ) (T t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..T, periodicGreen b T t s * c s

/-- Unfolded integral definition of `periodicForcingSol`. -/
theorem periodicForcingSol_def (b c : ℝ → ℝ) (T t : ℝ) :
    periodicForcingSol b c T t = ∫ s in (0 : ℝ)..T, periodicGreen b T t s * c s := by rfl

/-- The uniform bound `N = sup_{0 ≤ t ≤ T} |ψ(t)|` of the forced linear solution. -/
noncomputable def periodicForcingBound (b c : ℝ → ℝ) (T : ℝ) : ℝ :=
  sSup ((fun t ↦ |periodicForcingSol b c T t|) '' Set.Icc 0 T)

/-- Unfolded supremum definition of `periodicForcingBound`. -/
theorem periodicForcingBound_def (b c : ℝ → ℝ) (T : ℝ) :
    periodicForcingBound b c T =
      sSup ((fun t ↦ |periodicForcingSol b c T t|) '' Set.Icc 0 T) := by rfl

private lemma continuous_intervalIntegral_prim {b : ℝ → ℝ} (hb : Continuous b) :
    Continuous fun u : ℝ ↦ ∫ r in (0 : ℝ)..u, b r :=
  continuous_iff_continuousAt.mpr fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable 0 t)
      (hb.stronglyMeasurableAtFilter _ _) hb.continuousAt).continuousAt

private lemma intervalIntegral_sub_eq {b : ℝ → ℝ} (hb : Continuous b) (s t : ℝ) :
    ∫ r in s..t, b r = (∫ r in (0 : ℝ)..t, b r) - (∫ r in (0 : ℝ)..s, b r) := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hb.intervalIntegrable (μ := MeasureTheory.volume) 0 s)
    (hb.intervalIntegrable (μ := MeasureTheory.volume) s t)
  linarith

private lemma bddAbove_image2_abs_periodicGreen {b : ℝ → ℝ} (hb : Continuous b) (T : ℝ) :
    BddAbove (Set.image2 (fun t s ↦ |periodicGreen b T t s|) (Set.Icc 0 T) (Set.Icc 0 T)) := by
  let g₁ : ℝ × ℝ → ℝ := fun p ↦
    |Real.exp (∫ r in p.2..p.1, b r) / (1 - Real.exp (∫ r in 0..T, b r))|
  let g₂ : ℝ × ℝ → ℝ := fun p ↦
    |(Real.exp (∫ r in 0..T, b r) * Real.exp (∫ r in p.2..p.1, b r)) /
      (1 - Real.exp (∫ r in 0..T, b r))|
  have hint : Continuous fun p : ℝ × ℝ ↦ ∫ r in p.2..p.1, b r := by
    have heq : (fun p : ℝ × ℝ ↦ ∫ r in p.2..p.1, b r) =
        fun p : ℝ × ℝ ↦ (∫ r in (0 : ℝ)..p.1, b r) - (∫ r in (0 : ℝ)..p.2, b r) := by
      ext p
      exact intervalIntegral_sub_eq hb p.2 p.1
    rw [heq]
    exact ((continuous_intervalIntegral_prim hb).comp continuous_fst).sub
      ((continuous_intervalIntegral_prim hb).comp continuous_snd)
  have hg₁ : Continuous g₁ := by
    dsimp only [g₁]
    fun_prop
  have hg₂ : Continuous g₂ := by
    dsimp only [g₂]
    fun_prop
  have hK : IsCompact (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T) :=
    isCompact_Icc.prod isCompact_Icc
  refine ((hK.image hg₁).union (hK.image hg₂)).bddAbove.mono ?_
  rintro _ ⟨t, ht, s, hs, rfl⟩
  by_cases hst : s ≤ t
  · left
    exact ⟨(t, s), ⟨ht, hs⟩, by simp [g₁, periodicGreen_of_le hst]⟩
  · right
    exact ⟨(t, s), ⟨ht, hs⟩, by simp [g₂, periodicGreen_of_gt (not_le.mp hst)]⟩

/-- Pointwise bound `|periodicGreen b T t s| ≤ periodicGreenBound b T` on `[0, T] × [0, T]`. -/
theorem abs_periodicGreen_le_periodicGreenBound {b : ℝ → ℝ} (hb : Continuous b) {T : ℝ}
    (_hT : 0 ≤ T) {t s : ℝ} (ht : t ∈ Set.Icc 0 T) (hs : s ∈ Set.Icc 0 T) :
    |periodicGreen b T t s| ≤ periodicGreenBound b T :=
  le_csSup (bddAbove_image2_abs_periodicGreen hb T) ⟨t, ht, s, hs, rfl⟩

/-- Positivity `0 < periodicGreenBound b T` whenever `b` is continuous, `0 < T`, and
`∫ r in 0..T, b r ≠ 0`. -/
theorem periodicGreenBound_pos {b : ℝ → ℝ} (hb : Continuous b) {T : ℝ}
    (hT : 0 < T) (hb_int : ∫ r in (0 : ℝ)..T, b r ≠ 0) :
    0 < periodicGreenBound b T := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := left_mem_Icc.mpr hT.le
  have hden : 1 - Real.exp (∫ r in (0 : ℝ)..T, b r) ≠ 0 := by
    rw [sub_ne_zero, ne_comm]
    simpa [Real.exp_eq_one_iff] using hb_int
  have hpos : 0 < |periodicGreen b T 0 0| := by
    rw [periodicGreen_of_le le_rfl, intervalIntegral.integral_same, Real.exp_zero]
    exact abs_pos.mpr (div_ne_zero one_ne_zero hden)
  exact hpos.trans_le (abs_periodicGreen_le_periodicGreenBound hb hT.le h0 h0)

/-! ### 2. Smooth Periodic Green Integral Operator -/

/-- The smooth periodic Green integral operator
`(G_op f)(t) = (exp B(t) / (1 - exp B(T))) *`
`(∫_0^t exp(-B(s)) f(s) ds + exp B(T) ∫_t^T exp(-B(s)) f(s) ds)`,
where `B(u) = ∫_0^u b(r) dr`. -/
noncomputable def greenIntegralOp (b : ℝ → ℝ) (T : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  let B : ℝ → ℝ := fun u ↦ ∫ r in (0 : ℝ)..u, b r
  (Real.exp (B t) / (1 - Real.exp (B T))) *
    ((∫ s in (0 : ℝ)..t, Real.exp (-B s) * f s) +
      Real.exp (B T) * ∫ s in t..T, Real.exp (-B s) * f s)

/-- Unfolded formula for `greenIntegralOp`. -/
theorem greenIntegralOp_def (b : ℝ → ℝ) (T : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    greenIntegralOp b T f t =
      let B : ℝ → ℝ := fun u ↦ ∫ r in (0 : ℝ)..u, b r
      (Real.exp (B t) / (1 - Real.exp (B T))) *
        ((∫ s in (0 : ℝ)..t, Real.exp (-B s) * f s) +
          Real.exp (B T) * ∫ s in t..T, Real.exp (-B s) * f s) := by rfl

private lemma intervalIntegrable_periodicGreen_mul_to {b f : ℝ → ℝ} (hb : Continuous b)
    (hf : Continuous f) (T t a : ℝ) :
    IntervalIntegrable (fun s ↦ periodicGreen b T t s * f s) volume a t := by
  let B : ℝ → ℝ := fun w ↦ ∫ r in (0 : ℝ)..w, b r
  have hB : Continuous B := continuous_intervalIntegral_prim hb
  let C : ℝ := 1 - Real.exp (B T)
  let h₁ : ℝ → ℝ := fun s ↦ (Real.exp (B t - B s) / C) * f s
  let h₂ : ℝ → ℝ := fun s ↦ ((Real.exp (B T) * Real.exp (B t - B s)) / C) * f s
  have hh₁ : Continuous h₁ := by dsimp only [h₁]; fun_prop
  have hh₂ : Continuous h₂ := by dsimp only [h₂]; fun_prop
  rcases le_total a t with hat | hta
  · refine (hh₁.intervalIntegrable (μ := MeasureTheory.volume) a t).congr fun s hs ↦ ?_
    rw [Set.uIoc_of_le hat] at hs
    rw [periodicGreen_of_le hs.2, intervalIntegral_sub_eq hb s t, sub_eq_add_neg, Real.exp_add]
    dsimp only [h₁, B, C]
    rw [sub_eq_add_neg, Real.exp_add]
  · refine ((hh₂.intervalIntegrable (μ := MeasureTheory.volume) t a).congr fun s hs ↦ ?_).symm
    rw [Set.uIoc_of_le hta] at hs
    rw [periodicGreen_of_gt hs.1, intervalIntegral_sub_eq hb s t, sub_eq_add_neg, Real.exp_add]
    dsimp only [h₂, B, C]
    rw [sub_eq_add_neg, Real.exp_add]

private lemma intervalIntegrable_periodicGreen_mul {b f : ℝ → ℝ} (hb : Continuous b)
    (hf : Continuous f) (T t u v : ℝ) :
    IntervalIntegrable (fun s ↦ periodicGreen b T t s * f s) volume u v :=
  (intervalIntegrable_periodicGreen_mul_to hb hf T t u).trans
    (intervalIntegrable_periodicGreen_mul_to hb hf T t v).symm

/-- For `t ∈ [0, T]`, `greenIntegralOp b T f t` coincides with
`∫_0^T periodicGreen b T t s * f s ds`. -/
theorem greenIntegralOp_eq_integral_periodicGreen {b f : ℝ → ℝ} (hb : Continuous b)
    (hf : Continuous f) {T : ℝ} {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    greenIntegralOp b T f t = ∫ s in (0 : ℝ)..T, periodicGreen b T t s * f s := by
  let B : ℝ → ℝ := fun u ↦ ∫ r in (0 : ℝ)..u, b r
  let C : ℝ := 1 - Real.exp (B T)
  have hsplit : ∫ s in (0 : ℝ)..T, periodicGreen b T t s * f s =
      (∫ s in (0 : ℝ)..t, periodicGreen b T t s * f s) +
        (∫ s in t..T, periodicGreen b T t s * f s) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_periodicGreen_mul hb hf T t 0 t)
      (intervalIntegrable_periodicGreen_mul hb hf T t t T)).symm
  have hleft : ∫ s in (0 : ℝ)..t, periodicGreen b T t s * f s =
      (Real.exp (B t) / C) * ∫ s in (0 : ℝ)..t, Real.exp (-B s) * f s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    rw [periodicGreen_of_le hs.2, intervalIntegral_sub_eq hb s t, sub_eq_add_neg, Real.exp_add]
    dsimp only [B, C]
    ring
  have hright : ∫ s in t..T, periodicGreen b T t s * f s =
      (Real.exp (B t) / C) * (Real.exp (B T) * ∫ s in t..T, Real.exp (-B s) * f s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
    rw [Set.uIoc_of_le ht.2] at hs
    rw [periodicGreen_of_gt hs.1, intervalIntegral_sub_eq hb s t, sub_eq_add_neg, Real.exp_add]
    dsimp only [B, C]
    ring
  rw [hsplit, hleft, hright, greenIntegralOp_def]
  dsimp only [B, C]
  ring

/-- Global differentiability of `greenIntegralOp b T f`: at every `t : ℝ`,
`(greenIntegralOp b T f)'(t) = b(t) * greenIntegralOp b T f t + f(t)`. -/
theorem hasDerivAt_greenIntegralOp {b f : ℝ → ℝ} (hb : Continuous b) (hf : Continuous f)
    {T : ℝ} (hb_int : ∫ r in (0 : ℝ)..T, b r ≠ 0) (t : ℝ) :
    HasDerivAt (greenIntegralOp b T f) (b t * greenIntegralOp b T f t + f t) t := by
  let B : ℝ → ℝ := fun u ↦ ∫ r in (0 : ℝ)..u, b r
  let C : ℝ := 1 - Real.exp (B T)
  let h : ℝ → ℝ := fun s ↦ Real.exp (-B s) * f s
  have hC : C ≠ 0 := by
    dsimp only [C, B]
    rw [sub_ne_zero, ne_comm]
    simpa [Real.exp_eq_one_iff] using hb_int
  have hB_cont : Continuous B := continuous_intervalIntegral_prim hb
  have hh_cont : Continuous h := by dsimp only [h]; fun_prop
  have hB_deriv : HasDerivAt B (b t) t :=
    intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable 0 t)
      (hb.stronglyMeasurableAtFilter _ _) hb.continuousAt
  have hI₁ : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, h s) (h t) t :=
    intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 t)
      (hh_cont.stronglyMeasurableAtFilter _ _) hh_cont.continuousAt
  have hI₂ : HasDerivAt (fun u ↦ ∫ s in u..T, h s) (-h t) t :=
    intervalIntegral.integral_hasDerivAt_left (hh_cont.intervalIntegrable t T)
      (hh_cont.stronglyMeasurableAtFilter _ _) hh_cont.continuousAt
  have hpref : HasDerivAt (fun u ↦ Real.exp (B u) / C)
      ((b t * Real.exp (B t)) / C) t := by
    simpa [mul_comm] using (hB_deriv.exp).div_const C
  have hsum : HasDerivAt
      (fun u ↦ (∫ s in (0 : ℝ)..u, h s) + Real.exp (B T) * ∫ s in u..T, h s)
      (h t + Real.exp (B T) * (-h t)) t :=
    hI₁.add (hI₂.const_mul (Real.exp (B T)))
  refine (hpref.mul hsum).congr_deriv ?_
  rw [greenIntegralOp_def]
  change ((b t * Real.exp (B t)) / C) *
      ((∫ s in (0 : ℝ)..t, h s) + Real.exp (B T) * ∫ s in t..T, h s) +
    (Real.exp (B t) / C) * (h t + Real.exp (B T) * (-h t)) =
    b t * ((Real.exp (B t) / C) *
      ((∫ s in (0 : ℝ)..t, h s) + Real.exp (B T) * ∫ s in t..T, h s)) + f t
  have hexp_mul : Real.exp (B t) * Real.exp (-B t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hjump : (Real.exp (B t) / C) * (h t + Real.exp (B T) * (-h t)) = f t := by
    have h1 : (Real.exp (B t) / C) * (h t + Real.exp (B T) * (-h t)) =
        (Real.exp (B t) * Real.exp (-B t)) * f t * (C / C) := by
      dsimp only [h, C]
      ring
    rw [h1, hexp_mul, div_self hC, one_mul, mul_one]
  rw [hjump]
  ring

/-- Periodicity of `greenIntegralOp b T f` when both `b` and `f` are continuous and `T`-periodic. -/
theorem periodic_greenIntegralOp {b f : ℝ → ℝ} {T : ℝ} (hb : Continuous b)
    (hb_per : Function.Periodic b T) (hf : Continuous f) (hf_per : Function.Periodic f T) :
    Function.Periodic (greenIntegralOp b T f) T := by
  intro t
  let B : ℝ → ℝ := fun u ↦ ∫ r in (0 : ℝ)..u, b r
  let h : ℝ → ℝ := fun s ↦ Real.exp (-B s) * f s
  have hB_cont : Continuous B := continuous_intervalIntegral_prim hb
  have hh_cont : Continuous h := by dsimp only [h]; fun_prop
  have hB_shift : ∀ u : ℝ, B (u + T) = B u + B T := by
    intro u
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hb.intervalIntegrable (μ := MeasureTheory.volume) 0 T)
      (hb.intervalIntegrable (μ := MeasureTheory.volume) T (u + T))
    have hcomp := intervalIntegral.integral_comp_add_right b T (a := 0) (b := u)
    have hb_eq : (fun r ↦ b (r + T)) = b := funext hb_per
    rw [zero_add, hb_eq] at hcomp
    dsimp only [B]
    linarith
  have hh_shift : ∀ u : ℝ, h (u + T) = Real.exp (-B T) * h u := by
    intro u
    dsimp only [h]
    rw [hB_shift u, hf_per u, neg_add, Real.exp_add]
    ring
  have hI₁_shift : (∫ s in (0 : ℝ)..(t + T), h s) =
      (∫ s in (0 : ℝ)..t, h s) + (∫ s in t..(t + T), h s) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
      (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) t (t + T))).symm
  have hI₂_shift : (∫ s in (t + T)..T, h s) =
      (∫ s in t..T, h s) - (∫ s in t..(t + T), h s) := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) t (t + T))
      (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) (t + T) T)
    linarith
  have htail : (∫ s in t..(t + T), h s) - (∫ s in t..T, h s) =
      Real.exp (-B T) * (∫ s in (0 : ℝ)..t, h s) := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) t T)
      (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) T (t + T))
    have hcomp := intervalIntegral.integral_comp_add_right h T (a := 0) (b := t)
    have hh_eq : (fun u ↦ h (u + T)) = fun u ↦ Real.exp (-B T) * h u := funext hh_shift
    rw [zero_add, hh_eq, intervalIntegral.integral_const_mul] at hcomp
    linarith
  rw [greenIntegralOp_def, greenIntegralOp_def]
  dsimp only [B, h] at hB_shift hI₁_shift hI₂_shift htail ⊢
  rw [hB_shift t, Real.exp_add, hI₁_shift, hI₂_shift]
  have hcancel : Real.exp (-∫ r in (0 : ℝ)..T, b r) * Real.exp (∫ r in (0 : ℝ)..T, b r) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hcomb :
      ((∫ s in (0 : ℝ)..t, Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s) +
        (∫ s in t..(t + T), Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s)) +
      Real.exp (∫ r in (0 : ℝ)..T, b r) *
        ((∫ s in t..T, Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s) -
          (∫ s in t..(t + T), Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s))
      = Real.exp (-∫ r in (0 : ℝ)..T, b r) *
          ((∫ s in (0 : ℝ)..t, Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s) +
            Real.exp (∫ r in (0 : ℝ)..T, b r) *
              ∫ s in t..T, Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s) := by
    calc
      ((∫ s in (0 : ℝ)..t, Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s) +
        (∫ s in t..(t + T), Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s)) +
      Real.exp (∫ r in (0 : ℝ)..T, b r) *
        ((∫ s in t..T, Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s) -
          (∫ s in t..(t + T), Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s))
        = (∫ s in (0 : ℝ)..t, Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s) +
            (1 - Real.exp (∫ r in (0 : ℝ)..T, b r)) *
              ((∫ s in t..(t + T), Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s) -
                (∫ s in t..T, Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s)) +
            ∫ s in t..T, Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s := by ring
      _ = (∫ s in (0 : ℝ)..t, Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s) +
            (1 - Real.exp (∫ r in (0 : ℝ)..T, b r)) *
              (Real.exp (-∫ r in (0 : ℝ)..T, b r) *
                ∫ s in (0 : ℝ)..t, Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s) +
            ∫ s in t..T, Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s := by rw [htail]
      _ = (1 + (1 - Real.exp (∫ r in (0 : ℝ)..T, b r)) *
            Real.exp (-∫ r in (0 : ℝ)..T, b r)) *
            (∫ s in (0 : ℝ)..t, Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s) +
          ∫ s in t..T, Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s := by ring
      _ = Real.exp (-∫ r in (0 : ℝ)..T, b r) *
            ((∫ s in (0 : ℝ)..t, Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s) +
              Real.exp (∫ r in (0 : ℝ)..T, b r) *
                ∫ s in t..T, Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s) := by
        have hid : 1 + (1 - Real.exp (∫ r in (0 : ℝ)..T, b r)) *
            Real.exp (-∫ r in (0 : ℝ)..T, b r) = Real.exp (-∫ r in (0 : ℝ)..T, b r) := by
          calc
            1 + (1 - Real.exp (∫ r in (0 : ℝ)..T, b r)) *
                Real.exp (-∫ r in (0 : ℝ)..T, b r)
              = Real.exp (-∫ r in (0 : ℝ)..T, b r) +
                  (1 - Real.exp (-∫ r in (0 : ℝ)..T, b r) *
                    Real.exp (∫ r in (0 : ℝ)..T, b r)) := by ring
            _ = Real.exp (-∫ r in (0 : ℝ)..T, b r) := by rw [hcancel]; ring
        rw [hid]
        calc
          Real.exp (-∫ r in (0 : ℝ)..T, b r) *
              (∫ s in (0 : ℝ)..t, Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s) +
            ∫ s in t..T, Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s
            = Real.exp (-∫ r in (0 : ℝ)..T, b r) *
                (∫ s in (0 : ℝ)..t, Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s) +
              (Real.exp (-∫ r in (0 : ℝ)..T, b r) * Real.exp (∫ r in (0 : ℝ)..T, b r)) *
                ∫ s in t..T, Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s := by
              rw [hcancel, one_mul]
          _ = Real.exp (-∫ r in (0 : ℝ)..T, b r) *
                ((∫ s in (0 : ℝ)..t, Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s) +
                  Real.exp (∫ r in (0 : ℝ)..T, b r) *
                    ∫ s in t..T, Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s) := by ring
  rw [hcomb]
  calc
    (Real.exp (∫ r in (0 : ℝ)..t, b r) * Real.exp (∫ r in (0 : ℝ)..T, b r) /
        (1 - Real.exp (∫ r in (0 : ℝ)..T, b r))) *
      (Real.exp (-∫ r in (0 : ℝ)..T, b r) *
        ((∫ s in (0 : ℝ)..t, Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s) +
          Real.exp (∫ r in (0 : ℝ)..T, b r) *
            ∫ s in t..T, Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s))
      = (Real.exp (-∫ r in (0 : ℝ)..T, b r) * Real.exp (∫ r in (0 : ℝ)..T, b r)) *
          ((Real.exp (∫ r in (0 : ℝ)..t, b r) / (1 - Real.exp (∫ r in (0 : ℝ)..T, b r))) *
            ((∫ s in (0 : ℝ)..t, Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s) +
              Real.exp (∫ r in (0 : ℝ)..T, b r) *
                ∫ s in t..T, Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s)) := by ring
    _ = (Real.exp (∫ r in (0 : ℝ)..t, b r) / (1 - Real.exp (∫ r in (0 : ℝ)..T, b r))) *
          ((∫ s in (0 : ℝ)..t, Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s) +
            Real.exp (∫ r in (0 : ℝ)..T, b r) *
              ∫ s in t..T, Real.exp (-∫ r in (0 : ℝ)..s, b r) * f s) := by
      rw [hcancel, one_mul]

/-- Pointwise bound `|periodicForcingSol b c T t| ≤ periodicForcingBound b c T` on `[0, T]`. -/
theorem abs_periodicForcingSol_le_periodicForcingBound {b c : ℝ → ℝ} (hb : Continuous b)
    (hc : Continuous c) {T : ℝ} (_hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |periodicForcingSol b c T t| ≤ periodicForcingBound b c T := by
  have hbdd : BddAbove ((fun u ↦ |periodicForcingSol b c T u|) '' Set.Icc 0 T) := by
    have hcont : Continuous fun u ↦ |greenIntegralOp b T c u| := by
      let B : ℝ → ℝ := fun u ↦ ∫ r in (0 : ℝ)..u, b r
      have hB : Continuous B := continuous_intervalIntegral_prim hb
      have hh : Continuous fun s ↦ Real.exp (-B s) * c s := by dsimp only [B]; fun_prop
      have h1 : Continuous fun u ↦ ∫ s in (0 : ℝ)..u, Real.exp (-B s) * c s :=
        continuous_intervalIntegral_prim hh
      have h2 : Continuous fun u ↦ ∫ s in u..T, Real.exp (-B s) * c s := by
        have heq : (fun u ↦ ∫ s in u..T, Real.exp (-B s) * c s) =
            fun u ↦ (∫ s in (0 : ℝ)..T, Real.exp (-B s) * c s) -
              (∫ s in (0 : ℝ)..u, Real.exp (-B s) * c s) := by
          ext u
          exact intervalIntegral_sub_eq hh u T
        rw [heq]
        fun_prop
      rw [show (fun u ↦ |greenIntegralOp b T c u|) =
          fun u ↦ |(Real.exp (B u) / (1 - Real.exp (B T))) *
            ((∫ s in (0 : ℝ)..u, Real.exp (-B s) * c s) +
              Real.exp (B T) * ∫ s in u..T, Real.exp (-B s) * c s)| from rfl]
      fun_prop
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := T)).image hcont).bddAbove.mono ?_
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨u, hu, ?_⟩
    dsimp only
    rw [periodicForcingSol_def, greenIntegralOp_eq_integral_periodicGreen hb hc hu]
  exact le_csSup hbdd ⟨t, ht, rfl⟩

/-- Nonnegativity `0 ≤ periodicForcingBound b c T` when `b, c` are continuous and `0 ≤ T`. -/
theorem periodicForcingBound_nonneg {b c : ℝ → ℝ} (hb : Continuous b) (hc : Continuous c)
    {T : ℝ} (hT : 0 ≤ T) : 0 ≤ periodicForcingBound b c T :=
  (abs_nonneg _).trans
    (abs_periodicForcingSol_le_periodicForcingBound hb hc hT (left_mem_Icc.mpr hT))

/-- Integral domination `periodicForcingBound b c T ≤ periodicGreenBound b T * ∫_0^T |c(s)| ds`. -/
theorem periodicForcingBound_le {b c : ℝ → ℝ} (hb : Continuous b) (hc : Continuous c)
    {T : ℝ} (hT : 0 ≤ T) :
    periodicForcingBound b c T ≤ periodicGreenBound b T * ∫ s in (0 : ℝ)..T, |c s| := by
  refine csSup_le ⟨|periodicForcingSol b c T 0|, 0, left_mem_Icc.mpr hT, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  rw [periodicForcingSol_def]
  calc
    |∫ s in (0 : ℝ)..T, periodicGreen b T t s * c s|
      ≤ ∫ s in (0 : ℝ)..T, |periodicGreen b T t s * c s| :=
        intervalIntegral.abs_integral_le_integral_abs hT
    _ ≤ ∫ s in (0 : ℝ)..T, periodicGreenBound b T * |c s| := by
        refine intervalIntegral.integral_mono_on hT
          (intervalIntegrable_periodicGreen_mul hb hc T t 0 T).norm
          ((hc.abs.intervalIntegrable (μ := MeasureTheory.volume) 0 T).const_mul _)
          fun s hs ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right
          (abs_periodicGreen_le_periodicGreenBound hb hT ht hs) (abs_nonneg _)
    _ = periodicGreenBound b T * ∫ s in (0 : ℝ)..T, |c s| :=
        intervalIntegral.integral_const_mul _ _

/-! ### 3. Periodic Riccati Operator and Proposition 1.2 (Mokhtarzadeh–Pournaki–Razani) -/

section SchauderPeriodicRiccati

open scoped BoundedContinuousFunction

private noncomputable abbrev PerSpaceS (T : ℝ) : Type := AddCircle T →ᵇ ℝ

private def evalRealS (T : ℝ) (F : PerSpaceS T) (t : ℝ) : ℝ := F (t : AddCircle T)

private lemma continuous_evalRealS (T : ℝ) (F : PerSpaceS T) : Continuous (evalRealS T F) :=
  F.continuous.comp (AddCircle.continuous_mk' T)

private lemma periodic_evalRealS (T : ℝ) (F : PerSpaceS T) :
    Function.Periodic (evalRealS T F) T :=
  fun t ↦ by simp [evalRealS]

private noncomputable def ofPeriodicS (T : ℝ) [Fact (0 < T)] (f : ℝ → ℝ)
    (hf_cont : Continuous f) (hf_per : Function.Periodic f T) : PerSpaceS T :=
  BoundedContinuousFunction.mkOfCompact
    ⟨Quotient.lift f fun x y h ↦ by
      have hxy : -x + y ∈ AddSubgroup.zmultiples T := by
        simpa [QuotientAddGroup.leftRel_apply] using h
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hxy
      have hy : y = x + n • T := by linarith
      rw [hy, hf_per.zsmul n x],
    hf_cont.quotient_lift _⟩

private lemma evalRealS_ofPeriodicS (T : ℝ) [Fact (0 < T)] (f : ℝ → ℝ)
    (hf_cont : Continuous f) (hf_per : Function.Periodic f T) (t : ℝ) :
    evalRealS T (ofPeriodicS T f hf_cont hf_per) t = f t := rfl

private lemma abs_evalRealS_le_norm (T : ℝ) (F : PerSpaceS T) (t : ℝ) :
    |evalRealS T F t| ≤ ‖F‖ :=
  Real.norm_eq_abs _ ▸ F.norm_coe_le_norm (t : AddCircle T)

private lemma norm_le_of_forall_IccS (T : ℝ) [Fact (0 < T)] {F : PerSpaceS T} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ t ∈ Set.Icc (0 : ℝ) T, |evalRealS T F t| ≤ C) : ‖F‖ ≤ C := by
  refine (BoundedContinuousFunction.norm_le hC).mpr fun q ↦ ?_
  have hmem : q ∈ ((↑) : ℝ → AddCircle T) '' Set.Icc (0 : ℝ) (0 + T) := by
    rw [AddCircle.coe_image_Icc_eq T 0]
    exact mem_univ q
  obtain ⟨t, ht, rfl⟩ := hmem
  rw [zero_add] at ht
  rw [Real.norm_eq_abs]
  exact h t ht

private lemma greenIntegralOp_continuous {b f : ℝ → ℝ} {T : ℝ} (hb : Continuous b)
    (hf : Continuous f) : Continuous (greenIntegralOp b T f) := by
  let B : ℝ → ℝ := fun u ↦ ∫ r in (0 : ℝ)..u, b r
  have hB : Continuous B := continuous_intervalIntegral_prim hb
  have hh : Continuous fun s ↦ Real.exp (-B s) * f s := by dsimp only [B]; fun_prop
  have h1 : Continuous fun u ↦ ∫ s in (0 : ℝ)..u, Real.exp (-B s) * f s :=
    continuous_intervalIntegral_prim hh
  have h2 : Continuous fun u ↦ ∫ s in u..T, Real.exp (-B s) * f s := by
    have heq : (fun u ↦ ∫ s in u..T, Real.exp (-B s) * f s) =
        fun u ↦ (∫ s in (0 : ℝ)..T, Real.exp (-B s) * f s) -
          (∫ s in (0 : ℝ)..u, Real.exp (-B s) * f s) := by
      ext u
      exact intervalIntegral_sub_eq hh u T
    rw [heq]
    fun_prop
  rw [show greenIntegralOp b T f =
      fun u ↦ (Real.exp (B u) / (1 - Real.exp (B T))) *
        ((∫ s in (0 : ℝ)..u, Real.exp (-B s) * f s) +
          Real.exp (B T) * ∫ s in u..T, Real.exp (-B s) * f s) from rfl]
  fun_prop

/-- **Proposition 1.2 (Mokhtarzadeh–Pournaki–Razani)**: if `a, b, c : ℝ → ℝ` are continuous and
`T`-periodic (`0 < T`) with `∫_0^T b(t) dt ≠ 0` and
`∫_0^T |a(ξ)| dξ ≤ 1 / (4 * M * N)`, where `M = periodicGreenBound b T` and
`N = periodicForcingBound b c T`, then `x' = c(t) + b(t) x + a(t) x^2` has a global `T`-periodic
solution `x` satisfying `sup_{0 ≤ t ≤ T} |x(t) - periodicForcingSol b c T t| ≤ N`.
When `N = 0`, `c ≡ 0` and `x = 0` is a solution; when `N > 0`, the fixed point is produced by
Schauder's fixed-point theorem (`TauCeti.schauderFixedPoint_closedConvex_continuousOn`) applied
to the Green integral operator `S` on the closed ball `Ω` of radius `N` around `ψ`. -/
theorem prop1_2_periodic_riccati {a b c : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (ha_cont : Continuous a) (hb_cont : Continuous b) (hc_cont : Continuous c)
    (ha_per : Function.Periodic a T) (hb_per : Function.Periodic b T)
    (hc_per : Function.Periodic c T)
    (hb_int : ∫ t in (0 : ℝ)..T, b t ≠ 0)
    (h_small : ∫ ξ in (0 : ℝ)..T, |a ξ| ≤
      1 / (4 * periodicGreenBound b T * periodicForcingBound b c T)) :
    ∃ x : ℝ → ℝ, ODE.IsRiccatiSol c b a x ∧ Function.Periodic x T ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, |x t - periodicForcingSol b c T t| ≤ periodicForcingBound b c T := by
  let M : ℝ := periodicGreenBound b T
  let N : ℝ := periodicForcingBound b c T
  have hM_pos : 0 < M := periodicGreenBound_pos hb_cont hT hb_int
  have hN_nn : 0 ≤ N := periodicForcingBound_nonneg hb_cont hc_cont hT.le
  by_cases hN0 : N = 0
  · let ψ : ℝ → ℝ := greenIntegralOp b T c
    have hψ_cont : Continuous ψ := greenIntegralOp_continuous hb_cont hc_cont
    have hψ_per : Function.Periodic ψ T := periodic_greenIntegralOp hb_cont hb_per hc_cont hc_per
    have hψ_zero_Icc : ∀ t ∈ Set.Icc (0 : ℝ) T, ψ t = 0 := by
      intro t ht
      dsimp only [ψ]
      rw [greenIntegralOp_eq_integral_periodicGreen hb_cont hc_cont ht, ← periodicForcingSol_def]
      have hle : |periodicForcingSol b c T t| ≤ N :=
        abs_periodicForcingSol_le_periodicForcingBound hb_cont hc_cont hT.le ht
      rw [hN0] at hle
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    have hψ_zero : ∀ t : ℝ, ψ t = 0 := by
      intro t
      obtain ⟨s, hs, hst⟩ := hψ_per.exists_mem_Ico hT t 0
      rw [zero_add] at hs
      rw [hst]
      exact hψ_zero_Icc s (Ico_subset_Icc_self hs)
    have hc_zero : ∀ t : ℝ, c t = 0 := by
      intro t
      have hd := hasDerivAt_greenIntegralOp hb_cont hc_cont hb_int t
      have hd0 : HasDerivAt ψ 0 t := by
        simpa only [show ψ = fun _ ↦ (0 : ℝ) from funext hψ_zero] using hasDerivAt_const t (0 : ℝ)
      have heq := hd.unique hd0
      have hψt : greenIntegralOp b T c t = 0 := hψ_zero t
      rw [hψt, mul_zero, zero_add] at heq
      exact heq
    refine ⟨fun _ ↦ 0, ?_, fun _ ↦ rfl, fun t ht ↦ ?_⟩
    · rw [ODE.isRiccatiSol_iff]
      intro t
      simpa [hc_zero t] using hasDerivAt_const t (0 : ℝ)
    · rw [zero_sub, abs_neg, periodicForcingSol_def,
        ← greenIntegralOp_eq_integral_periodicGreen hb_cont hc_cont ht]
      change |ψ t| ≤ N
      rw [hψ_zero t, abs_zero]
      exact hN_nn
  · have hN_pos : 0 < N := lt_of_le_of_ne hN_nn (Ne.symm hN0)
    have hT_fact : Fact (0 < T) := ⟨hT⟩
    let ψ : PerSpaceS T :=
      ofPeriodicS T (greenIntegralOp b T c) (greenIntegralOp_continuous hb_cont hc_cont)
        (periodic_greenIntegralOp hb_cont hb_per hc_cont hc_per)
    let Ω : Set (PerSpaceS T) := Metric.closedBall ψ N
    let S : PerSpaceS T → PerSpaceS T := fun φ ↦
      ofPeriodicS T
        (greenIntegralOp b T fun s ↦ a s * evalRealS T φ s ^ 2 + c s)
        (greenIntegralOp_continuous hb_cont
          ((ha_cont.mul ((continuous_evalRealS T φ).pow 2)).add hc_cont))
        (periodic_greenIntegralOp hb_cont hb_per
          ((ha_cont.mul ((continuous_evalRealS T φ).pow 2)).add hc_cont)
          (fun s ↦ by simp [ha_per s, periodic_evalRealS T φ s, hc_per s]))
    have hψ_norm : ‖ψ‖ ≤ N := by
      refine norm_le_of_forall_IccS T hN_nn fun t ht ↦ ?_
      rw [evalRealS_ofPeriodicS, greenIntegralOp_eq_integral_periodicGreen hb_cont hc_cont ht,
        ← periodicForcingSol_def]
      exact abs_periodicForcingSol_le_periodicForcingBound hb_cont hc_cont hT.le ht
    have hS_maps : MapsTo S Ω Ω := by
      intro φ hφ
      rw [Metric.mem_closedBall, dist_eq_norm] at hφ ⊢
      have hφ_norm : ‖φ‖ ≤ 2 * N := by
        calc ‖φ‖ = ‖(φ - ψ) + ψ‖ := by rw [sub_add_cancel]
          _ ≤ ‖φ - ψ‖ + ‖ψ‖ := norm_add_le _ _
          _ ≤ N + N := add_le_add hφ hψ_norm
          _ = 2 * N := by ring
      refine norm_le_of_forall_IccS T hN_nn fun t ht ↦ ?_
      have hdiff_eq : evalRealS T (S φ - ψ) t =
          ∫ s in (0 : ℝ)..T, periodicGreen b T t s * (a s * evalRealS T φ s ^ 2) := by
        change evalRealS T (S φ) t - evalRealS T ψ t = _
        have hSφ_t : evalRealS T (S φ) t =
            greenIntegralOp b T (fun s ↦ a s * evalRealS T φ s ^ 2 + c s) t := rfl
        have hψ_t : evalRealS T ψ t = greenIntegralOp b T c t := rfl
        have hquad_cont : Continuous fun s ↦ a s * evalRealS T φ s ^ 2 + c s :=
          (ha_cont.mul ((continuous_evalRealS T φ).pow 2)).add hc_cont
        rw [hSφ_t, hψ_t,
          greenIntegralOp_eq_integral_periodicGreen hb_cont hquad_cont ht,
          greenIntegralOp_eq_integral_periodicGreen hb_cont hc_cont ht]
        have hf1 : IntervalIntegrable
            (fun s ↦ periodicGreen b T t s * (a s * evalRealS T φ s ^ 2)) volume 0 T :=
          intervalIntegrable_periodicGreen_mul hb_cont
            (ha_cont.mul ((continuous_evalRealS T φ).pow 2)) T t 0 T
        have hf2 : IntervalIntegrable
            (fun s ↦ periodicGreen b T t s * c s) volume 0 T :=
          intervalIntegrable_periodicGreen_mul hb_cont hc_cont T t 0 T
        have hlin : (fun s ↦ periodicGreen b T t s * (a s * evalRealS T φ s ^ 2 + c s)) =
            (fun s ↦ periodicGreen b T t s * (a s * evalRealS T φ s ^ 2) +
              periodicGreen b T t s * c s) := by
          ext s; ring
        rw [hlin, intervalIntegral.integral_add hf1 hf2]
        ring
      rw [hdiff_eq]
      calc |∫ s in (0 : ℝ)..T, periodicGreen b T t s * (a s * evalRealS T φ s ^ 2)|
          ≤ ∫ s in (0 : ℝ)..T, |periodicGreen b T t s * (a s * evalRealS T φ s ^ 2)| :=
            intervalIntegral.abs_integral_le_integral_abs hT.le
        _ ≤ ∫ s in (0 : ℝ)..T, (M * (2 * N) ^ 2) * |a s| := by
            refine intervalIntegral.integral_mono_on hT.le
              (intervalIntegrable_periodicGreen_mul hb_cont
                (ha_cont.mul ((continuous_evalRealS T φ).pow 2)) T t 0 T).norm
              (ha_cont.abs.intervalIntegrable (0 : ℝ) T |>.const_mul _)
              fun s hs ↦ ?_
            have hG : |periodicGreen b T t s| ≤ M :=
              abs_periodicGreen_le_periodicGreenBound hb_cont hT.le ht hs
            have hφs : |evalRealS T φ s| ^ 2 ≤ (2 * N) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) ((abs_evalRealS_le_norm T φ s).trans hφ_norm) 2
            rw [abs_mul, abs_mul, abs_pow]
            calc |periodicGreen b T t s| * (|a s| * |evalRealS T φ s| ^ 2)
                ≤ M * (|a s| * (2 * N) ^ 2) := by
                  refine mul_le_mul hG (mul_le_mul_of_nonneg_left hφs (abs_nonneg _))
                    (by positivity) hM_pos.le
              _ = (M * (2 * N) ^ 2) * |a s| := by ring
        _ = (M * (2 * N) ^ 2) * ∫ s in (0 : ℝ)..T, |a s| :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (M * (2 * N) ^ 2) * (1 / (4 * M * N)) :=
            mul_le_mul_of_nonneg_left h_small (by positivity)
        _ = N := by
            have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
            rw [mul_pow, h4]
            field_simp [hM_pos.ne', hN_pos.ne']
    have hS_cont : ContinuousOn S Ω := by
      refine Continuous.continuousOn ?_
      rw [Metric.continuous_iff]
      intro φ₀ ε hε
      let Ma : ℝ := ‖ofPeriodicS T a ha_cont ha_per‖
      let K_lip : ℝ := M * T * Ma * (2 * ‖φ₀‖ + 1) + 1
      have hK_lip : 0 < K_lip := by positivity
      refine ⟨min 1 (ε / K_lip), lt_min zero_lt_one (div_pos hε hK_lip), fun φ hφ ↦ ?_⟩
      rw [dist_eq_norm] at hφ ⊢
      have hφ1 : ‖φ - φ₀‖ ≤ 1 := (hφ.trans_le (min_le_left _ _)).le
      have hφ_sum : ‖φ‖ + ‖φ₀‖ ≤ 2 * ‖φ₀‖ + 1 := by
        have htri : ‖φ‖ ≤ ‖φ - φ₀‖ + ‖φ₀‖ := by
          calc ‖φ‖ = ‖(φ - φ₀) + φ₀‖ := by rw [sub_add_cancel]
            _ ≤ ‖φ - φ₀‖ + ‖φ₀‖ := norm_add_le _ _
        linarith
      have hlt_eps : K_lip * ‖φ - φ₀‖ < ε :=
        (mul_lt_mul_of_pos_left (lt_of_lt_of_le hφ (min_le_right _ _)) hK_lip).trans_eq
          (mul_div_cancel₀ ε hK_lip.ne')
      refine (norm_le_of_forall_IccS T (mul_nonneg hK_lip.le (norm_nonneg _))
        fun t ht ↦ ?_).trans_lt hlt_eps
      have hdiff_eq : evalRealS T (S φ - S φ₀) t =
          ∫ s in (0 : ℝ)..T,
            periodicGreen b T t s * (a s * (evalRealS T φ s ^ 2 - evalRealS T φ₀ s ^ 2)) := by
        change evalRealS T (S φ) t - evalRealS T (S φ₀) t = _
        have hSφ_t : evalRealS T (S φ) t =
            greenIntegralOp b T (fun s ↦ a s * evalRealS T φ s ^ 2 + c s) t := rfl
        have hSφ₀_t : evalRealS T (S φ₀) t =
            greenIntegralOp b T (fun s ↦ a s * evalRealS T φ₀ s ^ 2 + c s) t := rfl
        have hqc1 : Continuous fun s ↦ a s * evalRealS T φ s ^ 2 + c s :=
          (ha_cont.mul ((continuous_evalRealS T φ).pow 2)).add hc_cont
        have hqc2 : Continuous fun s ↦ a s * evalRealS T φ₀ s ^ 2 + c s :=
          (ha_cont.mul ((continuous_evalRealS T φ₀).pow 2)).add hc_cont
        rw [hSφ_t, hSφ₀_t,
          greenIntegralOp_eq_integral_periodicGreen hb_cont hqc1 ht,
          greenIntegralOp_eq_integral_periodicGreen hb_cont hqc2 ht,
          ← intervalIntegral.integral_sub
            (intervalIntegrable_periodicGreen_mul hb_cont hqc1 T t 0 T)
            (intervalIntegrable_periodicGreen_mul hb_cont hqc2 T t 0 T)]
        refine intervalIntegral.integral_congr fun s _ ↦ by ring
      rw [hdiff_eq]
      have hpt_bd : ∀ s ∈ Set.Icc (0 : ℝ) T,
          |periodicGreen b T t s * (a s * (evalRealS T φ s ^ 2 - evalRealS T φ₀ s ^ 2))| ≤
            M * Ma * (2 * ‖φ₀‖ + 1) * ‖φ - φ₀‖ := by
        intro s hs
        have hG : |periodicGreen b T t s| ≤ M :=
          abs_periodicGreen_le_periodicGreenBound hb_cont hT.le ht hs
        have ha_le : |a s| ≤ Ma := by
          simpa [evalRealS_ofPeriodicS] using
            abs_evalRealS_le_norm T (ofPeriodicS T a ha_cont ha_per) s
        have hsq : |evalRealS T φ s ^ 2 - evalRealS T φ₀ s ^ 2| ≤
            (2 * ‖φ₀‖ + 1) * ‖φ - φ₀‖ := by
          have hfac : evalRealS T φ s ^ 2 - evalRealS T φ₀ s ^ 2 =
              (evalRealS T φ s + evalRealS T φ₀ s) * (evalRealS T φ s - evalRealS T φ₀ s) := by
            ring
          have hs1 : |evalRealS T φ s + evalRealS T φ₀ s| ≤ 2 * ‖φ₀‖ + 1 :=
            (abs_add_le _ _).trans
              ((add_le_add (abs_evalRealS_le_norm T φ s)
                (abs_evalRealS_le_norm T φ₀ s)).trans hφ_sum)
          have hs2 : |evalRealS T φ s - evalRealS T φ₀ s| ≤ ‖φ - φ₀‖ :=
            abs_evalRealS_le_norm T (φ - φ₀) s
          rw [hfac, abs_mul]
          exact mul_le_mul hs1 hs2 (abs_nonneg _) (by positivity)
        rw [abs_mul, abs_mul]
        calc |periodicGreen b T t s| * (|a s| * |evalRealS T φ s ^ 2 - evalRealS T φ₀ s ^ 2|)
            ≤ M * (Ma * ((2 * ‖φ₀‖ + 1) * ‖φ - φ₀‖)) := by
              refine mul_le_mul hG (mul_le_mul ha_le hsq (abs_nonneg _) (norm_nonneg _))
                (by positivity) hM_pos.le
          _ = M * Ma * (2 * ‖φ₀‖ + 1) * ‖φ - φ₀‖ := by ring
      have hint_le : |∫ s in (0 : ℝ)..T,
            periodicGreen b T t s * (a s * (evalRealS T φ s ^ 2 - evalRealS T φ₀ s ^ 2))| ≤
          (M * Ma * (2 * ‖φ₀‖ + 1) * ‖φ - φ₀‖) * (T - 0) := by
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
          (C := M * Ma * (2 * ‖φ₀‖ + 1) * ‖φ - φ₀‖)
          (f := fun s ↦ periodicGreen b T t s *
            (a s * (evalRealS T φ s ^ 2 - evalRealS T φ₀ s ^ 2)))
          fun s hs ↦ by
            rw [Set.uIoc_of_le hT.le] at hs
            rw [Real.norm_eq_abs]
            exact hpt_bd s ⟨hs.1.le, hs.2⟩
        simpa [Real.norm_eq_abs, abs_of_pos hT] using this
      calc |∫ s in (0 : ℝ)..T,
            periodicGreen b T t s * (a s * (evalRealS T φ s ^ 2 - evalRealS T φ₀ s ^ 2))|
          ≤ (M * Ma * (2 * ‖φ₀‖ + 1) * ‖φ - φ₀‖) * (T - 0) := hint_le
        _ = (M * T * Ma * (2 * ‖φ₀‖ + 1)) * ‖φ - φ₀‖ := by ring
        _ ≤ K_lip * ‖φ - φ₀‖ :=
            mul_le_mul_of_nonneg_right (by dsimp only [K_lip]; linarith) (norm_nonneg _)
    have hS_comp : IsCompact (closure (S '' Ω)) := by
      let B₀ : ℝ := ‖ψ‖ + N
      let Mb : ℝ := ‖ofPeriodicS T b hb_cont hb_per‖
      let Ma : ℝ := ‖ofPeriodicS T a ha_cont ha_per‖
      let Mc : ℝ := ‖ofPeriodicS T c hc_cont hc_per‖
      let K_rhs : ℝ := Ma * (2 * N) ^ 2 + Mc
      have hB₀_nn : 0 ≤ B₀ := by positivity
      have hK_rhs_nn : 0 ≤ K_rhs := by positivity
      refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-B₀) B₀) isCompact_Icc
        (S '' Ω) ?_ ?_
      · rintro _ q ⟨φ, hφ, rfl⟩
        have hmem : q ∈ ((↑) : ℝ → AddCircle T) '' Set.Icc (0 : ℝ) (0 + T) := by
          rw [AddCircle.coe_image_Icc_eq T 0]; exact mem_univ q
        obtain ⟨t, ht, rfl⟩ := hmem
        rw [zero_add] at ht
        have hSφ_mem : S φ ∈ Ω := hS_maps hφ
        rw [Metric.mem_closedBall, dist_eq_norm] at hSφ_mem
        have hnorm : ‖S φ‖ ≤ B₀ := by
          calc ‖S φ‖ = ‖(S φ - ψ) + ψ‖ := by rw [sub_add_cancel]
            _ ≤ ‖S φ - ψ‖ + ‖ψ‖ := norm_add_le _ _
            _ ≤ N + ‖ψ‖ := add_le_add hSφ_mem le_rfl
            _ = B₀ := by dsimp only [B₀]; ring
        exact abs_le.mp ((abs_evalRealS_le_norm T (S φ) t).trans hnorm)
      · intro q₀
        rw [Metric.equicontinuousAt_iff_pair]
        intro ε hε
        obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective q₀
        let L_eq : ℝ := Mb * B₀ + K_rhs + 1
        have hL_eq : 0 < L_eq := by positivity
        let δ : ℝ := ε / (2 * L_eq)
        have hδ : 0 < δ := div_pos hε (by positivity)
        let U : Set (AddCircle T) := ((↑) : ℝ → AddCircle T) '' Metric.ball t₀ δ
        have hU_open : IsOpen U :=
          QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_ball
        refine ⟨U, hU_open.mem_nhds ⟨t₀, Metric.mem_ball_self hδ, rfl⟩, ?_⟩
        rintro q₁ ⟨t₁, ht₁, rfl⟩ q₂ ⟨t₂, ht₂, rfl⟩ ⟨_, φ, hφ, rfl⟩
        have hφ_mem : φ ∈ Ω := hφ
        rw [Metric.mem_closedBall, dist_eq_norm] at hφ_mem
        have hφ_norm : ‖φ‖ ≤ 2 * N := by
          calc ‖φ‖ = ‖(φ - ψ) + ψ‖ := by rw [sub_add_cancel]
            _ ≤ ‖φ - ψ‖ + ‖ψ‖ := norm_add_le _ _
            _ ≤ N + N := add_le_add hφ_mem hψ_norm
            _ = 2 * N := by ring
        have hSφ_mem : S φ ∈ Ω := hS_maps hφ
        rw [Metric.mem_closedBall, dist_eq_norm] at hSφ_mem
        have hSφ_norm : ‖S φ‖ ≤ B₀ := by
          calc ‖S φ‖ = ‖(S φ - ψ) + ψ‖ := by rw [sub_add_cancel]
            _ ≤ ‖S φ - ψ‖ + ‖ψ‖ := norm_add_le _ _
            _ ≤ N + ‖ψ‖ := add_le_add hSφ_mem le_rfl
            _ = B₀ := by dsimp only [B₀]; ring
        let g : ℝ → ℝ := fun s ↦ a s * evalRealS T φ s ^ 2 + c s
        have hg_cont : Continuous g :=
          (ha_cont.mul ((continuous_evalRealS T φ).pow 2)).add hc_cont
        have hg_bd : ∀ s : ℝ, |g s| ≤ K_rhs := fun s ↦ by
          have ha_le : |a s| ≤ Ma := by
            simpa [evalRealS_ofPeriodicS] using
              abs_evalRealS_le_norm T (ofPeriodicS T a ha_cont ha_per) s
          have hc_le : |c s| ≤ Mc := by
            simpa [evalRealS_ofPeriodicS] using
              abs_evalRealS_le_norm T (ofPeriodicS T c hc_cont hc_per) s
          have hφ_sq : |evalRealS T φ s| ^ 2 ≤ (2 * N) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) ((abs_evalRealS_le_norm T φ s).trans hφ_norm) 2
          calc |a s * evalRealS T φ s ^ 2 + c s|
              ≤ |a s * evalRealS T φ s ^ 2| + |c s| := abs_add_le _ _
            _ = |a s| * |evalRealS T φ s| ^ 2 + |c s| := by rw [abs_mul, abs_pow]
            _ ≤ Ma * (2 * N) ^ 2 + Mc :=
                add_le_add (mul_le_mul ha_le hφ_sq (by positivity) (norm_nonneg _)) hc_le
        have hderiv_bd : ∀ s : ℝ, |b s * evalRealS T (S φ) s + g s| ≤ L_eq := fun s ↦ by
          have hb_le : |b s| ≤ Mb := by
            simpa [evalRealS_ofPeriodicS] using
              abs_evalRealS_le_norm T (ofPeriodicS T b hb_cont hb_per) s
          have hS_le : |evalRealS T (S φ) s| ≤ B₀ :=
            (abs_evalRealS_le_norm T (S φ) s).trans hSφ_norm
          calc |b s * evalRealS T (S φ) s + g s|
              ≤ |b s| * |evalRealS T (S φ) s| + |g s| := by
                have h := abs_add_le (b s * evalRealS T (S φ) s) (g s)
                rwa [abs_mul] at h
            _ ≤ Mb * B₀ + K_rhs :=
                add_le_add (mul_le_mul hb_le hS_le (abs_nonneg _) (norm_nonneg _)) (hg_bd s)
            _ ≤ L_eq := by dsimp only [L_eq]; linarith
        have hSφ_eq : evalRealS T (S φ) = greenIntegralOp b T g := rfl
        have hSφ_deriv : ∀ s : ℝ,
            HasDerivAt (evalRealS T (S φ)) (b s * evalRealS T (S φ) s + g s) s := by
          intro s
          rw [hSφ_eq]
          exact hasDerivAt_greenIntegralOp hb_cont hg_cont hb_int s
        have hdiff_le : |evalRealS T (S φ) t₁ - evalRealS T (S φ) t₂| ≤ L_eq * |t₁ - t₂| := by
          simpa [Real.norm_eq_abs] using
            Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
              (f := evalRealS T (S φ)) (f' := fun s ↦ b s * evalRealS T (S φ) s + g s)
              (fun s _ ↦ (hSφ_deriv s).hasDerivWithinAt)
              (fun s _ ↦ by rw [Real.norm_eq_abs]; exact hderiv_bd s)
              convex_univ (mem_univ t₂) (mem_univ t₁)
        rw [Metric.mem_ball, Real.dist_eq] at ht₁ ht₂
        have hdist12 : |t₁ - t₂| < 2 * δ := by
          have htri : |t₁ - t₂| ≤ |t₁ - t₀| + |t₂ - t₀| := by
            simpa [abs_sub_comm] using abs_sub_le t₁ t₀ t₂
          linarith
        change dist ((S φ) (t₁ : AddCircle T)) ((S φ) (t₂ : AddCircle T)) < ε
        rw [Real.dist_eq]
        calc |evalRealS T (S φ) t₁ - evalRealS T (S φ) t₂|
            ≤ L_eq * |t₁ - t₂| := hdiff_le
          _ < L_eq * (2 * δ) := mul_lt_mul_of_pos_left hdist12 hL_eq
          _ = ε := by dsimp only [δ]; field_simp [hL_eq.ne']
    obtain ⟨φ, hφ_mem, hφ_fix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
      Metric.isClosed_closedBall (convex_closedBall ψ N)
      ⟨ψ, Metric.mem_closedBall_self hN_nn⟩ hS_cont hS_maps hS_comp
    have hφ_eq : S φ = φ := hφ_fix.eq
    refine ⟨evalRealS T φ, ?_, periodic_evalRealS T φ, fun t ht ↦ ?_⟩
    · rw [ODE.isRiccatiSol_iff]
      intro t
      let g : ℝ → ℝ := fun s ↦ a s * evalRealS T φ s ^ 2 + c s
      have hg_cont : Continuous g :=
        (ha_cont.mul ((continuous_evalRealS T φ).pow 2)).add hc_cont
      have hd := hasDerivAt_greenIntegralOp hb_cont hg_cont hb_int t
      have hfun_eq : greenIntegralOp b T g = evalRealS T φ := by
        ext s
        calc greenIntegralOp b T g s
            = evalRealS T (S φ) s := (evalRealS_ofPeriodicS T _ _ _ s).symm
          _ = evalRealS T φ s := congrArg (fun F ↦ evalRealS T F s) hφ_eq
      rw [hfun_eq] at hd
      refine hd.congr_deriv ?_
      dsimp only [g]
      ring
    · have hψ_t : evalRealS T ψ t = greenIntegralOp b T c t := rfl
      rw [periodicForcingSol_def, ← greenIntegralOp_eq_integral_periodicGreen hb_cont hc_cont ht,
        ← hψ_t, ← show evalRealS T (φ - ψ) t = evalRealS T φ t - evalRealS T ψ t from rfl]
      rw [Metric.mem_closedBall, dist_eq_norm] at hφ_mem
      exact (abs_evalRealS_le_norm T (φ - ψ) t).trans hφ_mem

end SchauderPeriodicRiccati

/-! ### 4. Theorem 1.3: Floquet Multipliers from Periodic Riccati Solution -/

/-- **Theorem 1.3**: for continuous `T`-periodic coefficients
`p₁₁, p₁₂, p₂₁, p₂₂ : ℝ → ℝ` (`0 < T`) satisfying `(i) ∫_0^T (p₁₁(t) - p₂₂(t)) dt ≠ 0` and
`(ii) ∫_0^T |p₂₁(t)| dt ≤ 1 / (4 * M * N)` (where `M = periodicGreenBound (p₁₁ - p₂₂) T` and
`N = periodicForcingBound (p₁₁ - p₂₂) p₁₂ T`), the associated Riccati equation has a `T`-periodic
solution `σ`, and the Floquet multipliers of the planar periodic linear system are
`lam₁ = exp(∫_0^T (p₂₂(t) + p₂₁(t) σ(t)) dt)` and
`lam₂ = exp(∫_0^T (p₁₁(t) - p₂₁(t) σ(t)) dt)`, factoring the monodromy characteristic
polynomial. -/
theorem thm1_3_floquet_multipliers_of_riccati {p₁₁ p₁₂ p₂₁ p₂₂ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hp₁₁_cont : Continuous p₁₁) (hp₁₂_cont : Continuous p₁₂)
    (hp₂₁_cont : Continuous p₂₁) (hp₂₂_cont : Continuous p₂₂)
    (hp₁₁_per : Function.Periodic p₁₁ T) (hp₁₂_per : Function.Periodic p₁₂ T)
    (hp₂₁_per : Function.Periodic p₂₁ T) (hp₂₂_per : Function.Periodic p₂₂ T)
    (h_mean : ∫ t in (0 : ℝ)..T, (p₁₁ t - p₂₂ t) ≠ 0)
    (h_small : ∫ t in (0 : ℝ)..T, |p₂₁ t| ≤
      1 / (4 * periodicGreenBound (assocRiccatiB p₁₁ p₂₂) T *
        periodicForcingBound (assocRiccatiB p₁₁ p₂₂) (assocRiccatiC p₁₂) T)) :
    ∃ σ : ℝ → ℝ, IsAssocRiccatiSol p₁₁ p₁₂ p₂₁ p₂₂ σ ∧ Function.Periodic σ T ∧
      let lam₁ : ℝ := Real.exp (∫ t in (0 : ℝ)..T, (p₂₂ t + p₂₁ t * σ t))
      let lam₂ : ℝ := Real.exp (∫ t in (0 : ℝ)..T, (p₁₁ t - p₂₁ t * σ t))
      (Polynomial.X - Polynomial.C (lam₁ : ℂ)) * (Polynomial.X - Polynomial.C (lam₂ : ℂ)) =
        ((TauCeti.monodromyOp (planarMatrix p₁₁ p₁₂ p₂₁ p₂₂) T 0).map
          Complex.ofReal).charpoly := by
  have ha_cont : Continuous (assocRiccatiA p₂₁) := hp₂₁_cont.neg
  have hb_cont : Continuous (assocRiccatiB p₁₁ p₂₂) := hp₁₁_cont.sub hp₂₂_cont
  have hc_cont : Continuous (assocRiccatiC p₁₂) := hp₁₂_cont
  have ha_per : Function.Periodic (assocRiccatiA p₂₁) T := fun t ↦ by
    simp [assocRiccatiA_def, hp₂₁_per t]
  have hb_per : Function.Periodic (assocRiccatiB p₁₁ p₂₂) T := fun t ↦ by
    simp [assocRiccatiB_def, hp₁₁_per t, hp₂₂_per t]
  have hc_per : Function.Periodic (assocRiccatiC p₁₂) T := hp₁₂_per
  have h_small' : ∫ ξ in (0 : ℝ)..T, |assocRiccatiA p₂₁ ξ| ≤
      1 / (4 * periodicGreenBound (assocRiccatiB p₁₁ p₂₂) T *
        periodicForcingBound (assocRiccatiB p₁₁ p₂₂) (assocRiccatiC p₁₂) T) := by
    simpa [assocRiccatiA_def, abs_neg] using h_small
  obtain ⟨σ, hσ_sol, hσ_per, _⟩ := prop1_2_periodic_riccati hT ha_cont hb_cont hc_cont
    ha_per hb_per hc_per h_mean h_small'
  have hσ_assoc : IsAssocRiccatiSol p₁₁ p₁₂ p₂₁ p₂₂ σ := hσ_sol
  refine ⟨σ, hσ_assoc, hσ_per, ?_⟩
  dsimp only
  set lam₁ : ℝ := Real.exp (∫ t in (0 : ℝ)..T, (p₂₂ t + p₂₁ t * σ t))
  set lam₂ : ℝ := Real.exp (∫ t in (0 : ℝ)..T, (p₁₁ t - p₂₁ t * σ t))
  have hσ_cont : Continuous σ := hσ_assoc.continuous
  have hprod_real : lam₁ * lam₂ = Real.exp (∫ t in (0 : ℝ)..T, (p₁₁ t + p₂₂ t)) := by
    simp only [lam₁, lam₂, ← Real.exp_add]
    congr 1
    have hadd := intervalIntegral.integral_add (μ := volume)
      (f := fun t ↦ p₂₂ t + p₂₁ t * σ t) (g := fun t ↦ p₁₁ t - p₂₁ t * σ t)
      ((hp₂₂_cont.add (hp₂₁_cont.mul hσ_cont)).intervalIntegrable (0 : ℝ) T)
      ((hp₁₁_cont.sub (hp₂₁_cont.mul hσ_cont)).intervalIntegrable (0 : ℝ) T)
    rw [← hadd]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  let P := planarMatrix p₁₁ p₁₂ p₂₁ p₂₂
  have hP_cont : Continuous P := continuous_planarMatrix hp₁₁_cont hp₁₂_cont hp₂₁_cont hp₂₂_cont
  have hP_per : Function.Periodic P T :=
    periodic_planarMatrix hp₁₁_per hp₁₂_per hp₂₁_per hp₂₂_per
  have hmult1 : IsFloquetMultiplier p₁₁ p₁₂ p₂₁ p₂₂ T (lam₁ : ℂ) := by
    have hp3 := prop1_1_part3 hp₁₁_cont hp₁₂_cont hp₂₁_cont hp₂₂_cont hT zero_lt_one
      hp₂₁_per hp₂₂_per hσ_assoc (by simpa using hσ_per)
    have hmult' := hp3.2
    rw [Nat.cast_one, one_mul] at hmult'
    have hexp_eq : Real.exp (T * (T⁻¹ * ∫ s in (0 : ℝ)..T, (p₂₁ s * σ s + p₂₂ s))) = lam₁ := by
      rw [mul_inv_cancel_left₀ hT.ne']
      simp only [lam₁]
      congr 1
      exact intervalIntegral.integral_congr fun s _ ↦ add_comm _ _
    rwa [hexp_eq] at hmult'
  let tr : ℂ := ((TauCeti.monodromyOp P T 0).map Complex.ofReal).trace
  let det : ℂ := ((TauCeti.monodromyOp P T 0).map Complex.ofReal).det
  have heval1 : (lam₁ : ℂ) ^ 2 - tr * (lam₁ : ℂ) + det = 0 := by
    have h := isFloquetMultiplier_iff.mp hmult1
    rw [Matrix.charpoly_fin_two] at h
    simpa [tr, det] using h
  have hdet_eq : det = (lam₁ : ℂ) * (lam₂ : ℂ) := by
    have hdet_map : det = Complex.ofReal (TauCeti.monodromyOp P T 0).det := by
      simp [det, Matrix.det_fin_two]
    rw [hdet_map, TauCeti.det_monodromyOp_eq_exp_integral_trace hP_cont hP_per 0]
    simp only [P, trace_planarMatrix]
    rw [← Complex.ofReal_mul, hprod_real]
  have hlam1_ne : (lam₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have htr_eq : tr = (lam₁ : ℂ) + (lam₂ : ℂ) := by
    have hdiff : ((lam₁ : ℂ) + (lam₂ : ℂ) - tr) * (lam₁ : ℂ) = 0 := by
      linear_combination heval1 - hdet_eq
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hlam1_ne)).symm
  rw [Matrix.charpoly_fin_two]
  change
    (Polynomial.X - Polynomial.C (lam₁ : ℂ)) * (Polynomial.X - Polynomial.C (lam₂ : ℂ)) =
      Polynomial.X ^ 2 - Polynomial.C tr * Polynomial.X + Polynomial.C det
  rw [htr_eq, hdet_eq, map_add, map_mul]
  ring

end Papers.arxiv_1705_02373
