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

public import Papers.arxiv_1705_02373.OrthogonalRiccati

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Floquet Multipliers of Planar Periodic Linear Systems via Orthogonal Riccati Solutions

This module formalizes Theorem 1.5 of Araujo, Lemos, Alves, and Pedroso (`arXiv:1705.02373v1`),
proved under standard Lean axioms, together with a counterexample to the literal diagonal-integral
formula and a sharp amended theorem.

## Main declarations

* `Papers.arxiv_1705_02373.thm1_5_counterexample`: counterexample refuting the literal statement
  of Theorem 1.5, showing that `exp(∫_0^T p₂₂(t) dt)` need not be a Floquet multiplier even for
  small periodic forcing `p₁₂(t) = (1 / 100) cos t` whenever `∫_0^T p₂₁(t) σ(t) dt ≠ 0`.
* `Papers.arxiv_1705_02373.thm1_5_repaired`: sharp amended version of Theorem 1.5 giving exact
  Floquet multipliers in terms of a periodic associated Riccati solution `σ`, two-sided
  exponential bounds, and exact reduction when `∫_0^T p₂₁(t) σ(t) dt = 0`.

## Source correspondence

- Specification file: `arXiv:1705.02373v1` (`main.tex`, Section 1, lines 378–393;
  Section 3, Subsection 3.3, lines 556–586).
- Theorem 1.5: `thm1_5_counterexample`, `thm1_5_repaired`.

## Formalization notes

- **Theorem 1.5 / Subsection 3.3**: because Theorem 1.5 deduces orthogonality
  `∫_0^T p₂₁(t) σ(t) dt = 0` from Theorem 1.4, `exp(∫_0^T p₁₁)` and `exp(∫_0^T p₂₂)` can fail to
  be Floquet multipliers even for small forcing (`thm1_5_counterexample`). Under
  `|p₁₂(t)| < b₀ ^ 2 / (4 * A)`, the true multipliers are `exp(∫_0^T (p₂₂ + p₂₁ σ))` and
  `exp(∫_0^T (p₁₁ - p₂₁ σ))`, satisfying two-sided bounds and reducing to the paper's formulas
  when `∫_0^T p₂₁ σ = 0` (`thm1_5_repaired`).
-/

public section

open Set Filter Topology MeasureTheory intervalIntegral Polynomial
open scoped Matrix Matrix.Norms.Operator

namespace Papers.arxiv_1705_02373

/-! ### 1. Counterexample for Theorem 1.5 -/

private lemma integral_abs_cos_two_pi :
    ∫ t in (0 : ℝ)..(2 * Real.pi), |Real.cos t| = 4 := by
  have h1 : ∫ t in (0 : ℝ)..(Real.pi / 2), |Real.cos t| = 1 := by
    have heq : EqOn (fun t ↦ |Real.cos t|) Real.cos (Set.uIcc 0 (Real.pi / 2)) := by
      intro t ht
      rw [Set.uIcc_of_le (by positivity)] at ht
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩)
    rw [intervalIntegral.integral_congr heq, integral_cos, Real.sin_pi_div_two, Real.sin_zero,
      sub_zero]
  have h2 : ∫ t in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos t| = 2 := by
    have heq : EqOn (fun t ↦ |Real.cos t|) (fun t ↦ -Real.cos t)
        (Set.uIcc (Real.pi / 2) (3 * Real.pi / 2)) := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
      have hcos_neg : Real.cos t ≤ 0 := by
        have hsin : Real.cos t = -Real.sin (t - Real.pi / 2) := by
          rw [Real.sin_sub_pi_div_two, neg_neg]
        rw [hsin, neg_nonpos]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
      exact abs_of_nonpos hcos_neg
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_neg, integral_cos]
    have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    rw [hsin3, Real.sin_pi_div_two]
    norm_num
  have h3 : ∫ t in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos t| = 1 := by
    have heq : EqOn (fun t ↦ |Real.cos t|) Real.cos
        (Set.uIcc (3 * Real.pi / 2) (2 * Real.pi)) := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
      have hcos_pos : 0 ≤ Real.cos t := by
        rw [← Real.cos_sub_two_pi]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2, Real.pi_pos]⟩
      exact abs_of_nonneg hcos_pos
    rw [intervalIntegral.integral_congr heq, integral_cos, Real.sin_two_pi]
    have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    rw [hsin3]
    norm_num
  have hadj1 :
      (∫ t in (0 : ℝ)..(Real.pi / 2), |Real.cos t|) +
        (∫ t in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos t|) =
      ∫ t in (0 : ℝ)..(3 * Real.pi / 2), |Real.cos t| :=
    intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_cos.abs.intervalIntegrable 0 (Real.pi / 2))
      (Real.continuous_cos.abs.intervalIntegrable (Real.pi / 2) (3 * Real.pi / 2))
  have hadj2 :
      (∫ t in (0 : ℝ)..(3 * Real.pi / 2), |Real.cos t|) +
        (∫ t in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos t|) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), |Real.cos t| :=
    intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_cos.abs.intervalIntegrable 0 (3 * Real.pi / 2))
      (Real.continuous_cos.abs.intervalIntegrable (3 * Real.pi / 2) (2 * Real.pi))
  linarith

private lemma integral_min_two_pi :
    ∫ t in (0 : ℝ)..(2 * Real.pi), min t (2 * Real.pi - t) = Real.pi ^ 2 := by
  have h1 : ∫ t in (0 : ℝ)..Real.pi, min t (2 * Real.pi - t) = Real.pi ^ 2 / 2 := by
    have heq : EqOn (fun t ↦ min t (2 * Real.pi - t)) (fun t ↦ t) (Set.uIcc 0 Real.pi) := by
      intro t ht
      rw [Set.uIcc_of_le Real.pi_pos.le] at ht
      exact min_eq_left (by linarith [ht.2])
    rw [intervalIntegral.integral_congr heq, integral_id]
    ring
  have h2 : ∫ t in Real.pi..(2 * Real.pi), min t (2 * Real.pi - t) = Real.pi ^ 2 / 2 := by
    have heq : EqOn (fun t ↦ min t (2 * Real.pi - t)) (fun t ↦ 2 * Real.pi - t)
        (Set.uIcc Real.pi (2 * Real.pi)) := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
      exact min_eq_right (by linarith [ht.1])
    rw [intervalIntegral.integral_congr heq,
      intervalIntegral.integral_sub (μ := volume) (f := fun _ : ℝ ↦ 2 * Real.pi)
        (g := fun t : ℝ ↦ t)
        (continuous_const.intervalIntegrable Real.pi (2 * Real.pi))
        (continuous_id.intervalIntegrable Real.pi (2 * Real.pi)),
      intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]
    ring
  have hadj :
      (∫ t in (0 : ℝ)..Real.pi, min t (2 * Real.pi - t)) +
        (∫ t in Real.pi..(2 * Real.pi), min t (2 * Real.pi - t)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), min t (2 * Real.pi - t) :=
    intervalIntegral.integral_add_adjacent_intervals
      ((continuous_id.min (continuous_const.sub continuous_id)).intervalIntegrable 0 Real.pi)
      ((continuous_id.min (continuous_const.sub continuous_id)).intervalIntegrable Real.pi
        (2 * Real.pi))
  linarith

/-- **Counterexample to literal Theorem 1.5**:
for `T = 2π`, `p₁₁(t) = 1 / (2π)`, `p₁₂(t) = (1 / 100) cos t`, `p₂₁(t) = -sin t`, `p₂₂(t) = 0`,
`A = 1`, `b₀ = 1 / (2π)`, all hypotheses `(i)` and `(ii)` of Theorem 1.5 hold, yet
`lam₂ := exp(∫_0^{2π} p₂₂(t) dt) = 1` is not a Floquet multiplier of the planar system. -/
theorem thm1_5_counterexample :
    let T : ℝ := 2 * Real.pi
    let p₁₁ : ℝ → ℝ := fun _ ↦ 1 / (2 * Real.pi)
    let p₁₂ : ℝ → ℝ := fun t ↦ (1 / 100) * Real.cos t
    let p₂₁ : ℝ → ℝ := fun t ↦ -Real.sin t
    let p₂₂ : ℝ → ℝ := fun _ ↦ 0
    let A : ℝ := 1
    let b₀ : ℝ := 1 / (2 * Real.pi)
    0 < T ∧
      Continuous p₁₁ ∧ Continuous p₁₂ ∧ Continuous p₂₁ ∧ Continuous p₂₂ ∧
      Function.Periodic p₁₁ T ∧ Function.Periodic p₁₂ T ∧
      Function.Periodic p₂₁ T ∧ Function.Periodic p₂₂ T ∧
      (∫ t in (0 : ℝ)..T, p₂₁ t = 0) ∧ (∫ t in (0 : ℝ)..T, p₁₂ t = 0) ∧
      (∀ t, |p₂₁ t| ≤ A) ∧ 0 < A ∧ 0 < b₀ ∧
      (∀ t, b₀ ≤ p₁₁ t - p₂₂ t) ∧
      let lam₂ : ℝ := Real.exp (∫ t in (0 : ℝ)..T, p₂₂ t)
      lam₂ = 1 ∧ ¬ IsFloquetMultiplier p₁₁ p₁₂ p₂₁ p₂₂ T (lam₂ : ℂ) := by
  dsimp only
  have hT : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨hT, continuous_const, continuous_const.mul Real.continuous_cos,
    Real.continuous_sin.neg, continuous_const,
    fun _ ↦ rfl, fun t ↦ by simp [Real.cos_add_two_pi],
    fun t ↦ by simp [Real.sin_add_two_pi], fun _ ↦ rfl,
    by simp, ?_, fun t ↦ by simpa using Real.abs_sin_le_one t, zero_lt_one, by positivity,
    fun _ ↦ by simp, ?_⟩
  · rw [intervalIntegral.integral_const_mul]; simp
  · have hlam₂ : Real.exp (∫ t in (0 : ℝ)..(2 * Real.pi), (0 : ℝ)) = 1 := by simp
    refine ⟨hlam₂, ?_⟩
    rw [hlam₂, Complex.ofReal_one, isFloquetMultiplier_iff]
    intro hchar
    let T : ℝ := 2 * Real.pi
    let P := planarMatrix (fun _ ↦ 1 / T) (fun t ↦ (1 / 100) * Real.cos t)
      (fun t ↦ -Real.sin t) (fun _ ↦ 0)
    have hP_cont : Continuous P := continuous_planarMatrix continuous_const
      (continuous_const.mul Real.continuous_cos) Real.continuous_sin.neg continuous_const
    have hP_per : Function.Periodic P T := periodic_planarMatrix (fun _ ↦ rfl)
      (fun t ↦ by simp [T, Real.cos_add_two_pi])
      (fun t ↦ by simp [T, Real.sin_add_two_pi]) (fun _ ↦ rfl)
    have hquad : (1 : ℝ) ^ 2 - (TauCeti.dysonSeriesLeft P T).trace * 1 +
        (TauCeti.dysonSeriesLeft P T).det = 0 := by
      have hchar' := hchar
      rw [TauCeti.monodromyOp_zero_right, Matrix.charpoly_fin_two] at hchar'
      simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, one_pow,
        mul_one] at hchar'
      have htr_map : ((TauCeti.dysonSeriesLeft P T).map Complex.ofReal).trace =
          Complex.ofReal (TauCeti.dysonSeriesLeft P T).trace := by
        simp [Matrix.trace_fin_two]
      have hdet_map : ((TauCeti.dysonSeriesLeft P T).map Complex.ofReal).det =
          Complex.ofReal (TauCeti.dysonSeriesLeft P T).det := by
        simp [Matrix.det_fin_two]
      rw [htr_map, hdet_map] at hchar'
      exact Complex.ofReal_injective (by simpa using hchar')
    have hdet0 :
        (TauCeti.dysonSeriesLeft P T - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
      have hp := TauCeti.Matrix.det_smul_sub_smul_one_fin_two (TauCeti.dysonSeriesLeft P T) 1 1
      simp only [one_smul, one_pow, one_mul] at hp
      rw [one_smul, hp]
      linarith
    obtain ⟨w, hw0, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have heig : TauCeti.dysonSeriesLeft P T *ᵥ w = (1 : ℝ) • w := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hMw
      exact hMw
    obtain ⟨x, hx_ne, hx_deriv, hx_per⟩ :=
      (TauCeti.exists_ne_zero_hasDerivAt_mulVec_and_add_eq_smul_iff hP_cont hP_per 1).mpr
        ⟨w, hw0, heig⟩
    let u : ℝ → ℝ := fun t ↦ x t 0
    let v : ℝ → ℝ := fun t ↦ x t 1
    let α : ℝ := 1 / T
    let ε : ℝ := 1 / 100
    have hsol : IsPlanarLinearSol (fun _ ↦ α) (fun t ↦ ε * Real.cos t)
        (fun t ↦ -Real.sin t) (fun _ ↦ 0) u v := by
      refine isPlanarLinearSol_iff_hasDerivAt_mulVec.mpr fun t ↦ ?_
      have hx_eq : (fun s (i : Fin 2) ↦ if i = 0 then u s else v s) = x := by
        ext s i
        fin_cases i <;> rfl
      rw [hx_eq]
      exact hx_deriv t
    have hu_per : Function.Periodic u T := fun t ↦ by simpa [u] using congrFun (hx_per t) 0
    have hv_per : Function.Periodic v T := fun t ↦ by simpa [v] using congrFun (hx_per t) 1
    have hu_deriv : ∀ t : ℝ, HasDerivAt u (α * u t + ε * Real.cos t * v t) t :=
      fun t ↦ (hsol t).1
    have hv_deriv : ∀ t : ℝ, HasDerivAt v (-Real.sin t * u t) t := fun t ↦ by
      simpa using (hsol t).2
    have hu_cont : Continuous u := continuous_iff_continuousAt.mpr
      fun t ↦ (hu_deriv t).continuousAt
    have hv_cont : Continuous v := continuous_iff_continuousAt.mpr
      fun t ↦ (hv_deriv t).continuousAt
    have hsin_u : ∫ t in (0 : ℝ)..T, Real.sin t * u t = 0 := by
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f' := fun t ↦ -Real.sin t * u t) (fun t _ ↦ hv_deriv t)
        ((Real.continuous_sin.neg.mul hu_cont).intervalIntegrable 0 T)
      have hvT : v T = v 0 := by simpa using hv_per 0
      rw [hvT, sub_self] at hint
      simp only [neg_mul, intervalIntegral.integral_neg] at hint
      linarith
    have hibp_cos : ∫ t in (0 : ℝ)..T, (α * u t + ε * Real.cos t * v t) * Real.cos t =
        ∫ t in (0 : ℝ)..T, Real.sin t * u t := by
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := Real.cos) (u' := fun t ↦ -Real.sin t) (v := u)
        (v' := fun t ↦ α * u t + ε * Real.cos t * v t)
        (fun t _ ↦ Real.hasDerivAt_cos t) (fun t _ ↦ hu_deriv t)
        (Real.continuous_sin.neg.intervalIntegrable 0 T)
        (((continuous_const.mul hu_cont).add
          ((continuous_const.mul Real.continuous_cos).mul hv_cont)).intervalIntegrable 0 T)
      have huT : u T = u 0 := by simpa using hu_per 0
      have hcosT : Real.cos T = Real.cos 0 := by simp [T]
      have hcomm : (∫ t in (0 : ℝ)..T, Real.cos t * (α * u t + ε * Real.cos t * v t)) =
          ∫ t in (0 : ℝ)..T, (α * u t + ε * Real.cos t * v t) * Real.cos t := by
        refine intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
      rw [← hcomm, h, hcosT, huT, sub_self, zero_sub]
      have hneg : (∫ t in (0 : ℝ)..T, (-Real.sin t) * u t) =
          -(∫ t in (0 : ℝ)..T, Real.sin t * u t) := by
        simp only [neg_mul, intervalIntegral.integral_neg]
      rw [hneg, neg_neg]
    have hibp_sin : ∫ t in (0 : ℝ)..T, (α * u t + ε * Real.cos t * v t) * Real.sin t =
        -(∫ t in (0 : ℝ)..T, u t * Real.cos t) := by
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := Real.sin) (u' := Real.cos) (v := u)
        (v' := fun t ↦ α * u t + ε * Real.cos t * v t)
        (fun t _ ↦ Real.hasDerivAt_sin t) (fun t _ ↦ hu_deriv t)
        (Real.continuous_cos.intervalIntegrable 0 T)
        (((continuous_const.mul hu_cont).add
          ((continuous_const.mul Real.continuous_cos).mul hv_cont)).intervalIntegrable 0 T)
      have huT : u T = u 0 := by simpa using hu_per 0
      have hsinT : Real.sin T = Real.sin 0 := by simp [T]
      have hcomm : (∫ t in (0 : ℝ)..T, Real.sin t * (α * u t + ε * Real.cos t * v t)) =
          ∫ t in (0 : ℝ)..T, (α * u t + ε * Real.cos t * v t) * Real.sin t := by
        refine intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
      rw [← hcomm, h, hsinT, huT, sub_self, zero_sub]
      congr 1
      exact intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
    have horth_v : ∫ t in (0 : ℝ)..T, Real.cos t * v t * (Real.cos t - α * Real.sin t) = 0 := by
      have hid : ∀ t : ℝ,
          ε * (Real.cos t * v t * (Real.cos t - α * Real.sin t)) =
            (α * u t + ε * Real.cos t * v t) * Real.cos t -
            α * ((α * u t + ε * Real.cos t * v t) * Real.sin t) -
            α * (u t * Real.cos t) +
            α ^ 2 * (Real.sin t * u t) := fun _ ↦ by ring
      have hint_eq := intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := T)
        fun t _ ↦ hid t
      rw [intervalIntegral.integral_const_mul] at hint_eq
      have h1 : IntervalIntegrable (fun t ↦ (α * u t + ε * Real.cos t * v t) * Real.cos t)
          volume 0 T :=
        (((continuous_const.mul hu_cont).add
          ((continuous_const.mul Real.continuous_cos).mul hv_cont)).mul
          Real.continuous_cos).intervalIntegrable _ _
      have h2 :
          IntervalIntegrable (fun t ↦ α * ((α * u t + ε * Real.cos t * v t) * Real.sin t))
            volume 0 T :=
        (continuous_const.mul (((continuous_const.mul hu_cont).add
          ((continuous_const.mul Real.continuous_cos).mul hv_cont)).mul
          Real.continuous_sin)).intervalIntegrable _ _
      have h3 : IntervalIntegrable (fun t ↦ α * (u t * Real.cos t)) volume 0 T :=
        (continuous_const.mul (hu_cont.mul Real.continuous_cos)).intervalIntegrable _ _
      have h4 : IntervalIntegrable (fun t ↦ α ^ 2 * (Real.sin t * u t)) volume 0 T :=
        (continuous_const.mul (Real.continuous_sin.mul hu_cont)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add ((h1.sub h2).sub h3) h4,
        intervalIntegral.integral_sub (h1.sub h2) h3,
        intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        hibp_cos, hibp_sin, hsin_u] at hint_eq
      have hzero_rhs : 0 - α * -(∫ t in (0 : ℝ)..T, u t * Real.cos t) -
          α * (∫ t in (0 : ℝ)..T, u t * Real.cos t) + α ^ 2 * 0 = 0 := by ring
      rw [hzero_rhs] at hint_eq
      exact (mul_eq_zero.mp hint_eq).resolve_left (by norm_num [ε])
    obtain ⟨t_u, ht_u, hmax_u⟩ := isCompact_Icc.exists_isMaxOn
      ⟨0, left_mem_Icc.mpr hT.le⟩ hu_cont.abs.continuousOn
    let Mu : ℝ := |u t_u|
    have hMu_nonneg : 0 ≤ Mu := abs_nonneg _
    have hu_le_Mu : ∀ t ∈ Set.Icc (0 : ℝ) T, |u t| ≤ Mu := fun t ht ↦ hmax_u ht
    have hv_diff_bound : ∀ t ∈ Set.Icc (0 : ℝ) T, |v t - v 0| ≤ min t (T - t) * Mu := by
      intro t ht
      rw [min_mul_of_nonneg _ _ hMu_nonneg]
      refine le_min ?_ ?_
      · have hint : v t - v 0 = ∫ s in (0 : ℝ)..t, (-Real.sin s * u s) :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f' := fun s ↦ -Real.sin s * u s) (fun s _ ↦ hv_deriv s)
            ((Real.continuous_sin.neg.mul hu_cont).intervalIntegrable 0 t)).symm
        rw [hint]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := Mu)
          (a := (0 : ℝ)) (b := t) (f := fun s ↦ -Real.sin s * u s) fun s hs ↦ by
            rw [Set.uIoc_of_le ht.1] at hs
            rw [Real.norm_eq_abs, abs_mul, abs_neg]
            calc |Real.sin s| * |u s| ≤ 1 * Mu :=
                  mul_le_mul (Real.abs_sin_le_one s)
                    (hu_le_Mu s ⟨hs.1.le, hs.2.trans ht.2⟩) (abs_nonneg _) zero_le_one
              _ = Mu := one_mul _
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hle
        rwa [mul_comm]
      · have hint : v T - v t = ∫ s in t..T, (-Real.sin s * u s) :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f' := fun s ↦ -Real.sin s * u s) (fun s _ ↦ hv_deriv s)
            ((Real.continuous_sin.neg.mul hu_cont).intervalIntegrable t T)).symm
        have hvT : v T = v 0 := by simpa using hv_per 0
        rw [hvT] at hint
        rw [← abs_neg (v t - v 0), neg_sub, hint]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := Mu)
          (a := t) (b := T) (f := fun s ↦ -Real.sin s * u s) fun s hs ↦ by
            rw [Set.uIoc_of_le ht.2] at hs
            rw [Real.norm_eq_abs, abs_mul, abs_neg]
            calc |Real.sin s| * |u s| ≤ 1 * Mu :=
                  mul_le_mul (Real.abs_sin_le_one s)
                    (hu_le_Mu s ⟨ht.1.trans hs.1.le, hs.2⟩) (abs_nonneg _) zero_le_one
              _ = Mu := one_mul _
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hle
        rwa [mul_comm]
    let Mv : ℝ := |v 0| + 4 * Mu
    have hv_le_Mv : ∀ t ∈ Set.Icc (0 : ℝ) T, |v t| ≤ Mv := by
      intro t ht
      have hmin : min t (T - t) ≤ 4 := by
        have hhalf : min t (T - t) ≤ Real.pi := by
          rcases le_total t Real.pi with hle | hge
          · exact (min_le_left _ _).trans hle
          · exact (min_le_right _ _).trans (by simp only [T]; linarith)
        exact hhalf.trans Real.pi_le_four
      calc |v t| = |(v t - v 0) + v 0| := by ring_nf
        _ ≤ |v t - v 0| + |v 0| := abs_add_le _ _
        _ ≤ min t (T - t) * Mu + |v 0| := add_le_add_left (hv_diff_bound t ht) _
        _ ≤ 4 * Mu + |v 0| := add_le_add_left (mul_le_mul_of_nonneg_right hmin hMu_nonneg) _
        _ = Mv := add_comm _ _
    have hMu_le : Mu ≤ (2 / 25) * Mv := by
      let g : ℝ → ℝ := fun s ↦ ε * Real.cos s * v s * Real.exp (-α * s)
      have hg_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ u s * Real.exp (-α * s)) (g t) t := by
        intro t
        have he : HasDerivAt (fun s ↦ Real.exp (-α * s)) (Real.exp (-α * t) * (-α)) t :=
          (((hasDerivAt_id t).const_mul (-α)).exp).congr_deriv (by simp)
        refine ((hu_deriv t).mul he).congr_deriv ?_
        simp only [g]; ring
      have hg_cont : Continuous g :=
        (((continuous_const.mul Real.continuous_cos).mul hv_cont).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      have h0T : u 0 * (1 - Real.exp (-1)) = -(∫ s in (0 : ℝ)..T, g s) := by
        have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f' := g) (fun s _ ↦ hg_deriv s) (hg_cont.intervalIntegrable 0 T)
        have huT : u T = u 0 := by simpa using hu_per 0
        have haT : -α * T = -1 := by simp only [α, T]; field_simp [Real.pi_ne_zero]
        rw [huT, haT, mul_zero, Real.exp_zero, mul_one] at hint
        linarith
      have hMu_pt : ∀ t ∈ Set.Icc (0 : ℝ) T, |u t| ≤ (2 / 25) * Mv := by
        intro t ht
        have h0t : u t * Real.exp (-α * t) - u 0 = ∫ s in (0 : ℝ)..t, g s := by
          have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f' := g) (fun s _ ↦ hg_deriv s) (hg_cont.intervalIntegrable 0 t)
          rw [mul_zero, Real.exp_zero, mul_one] at hint
          exact hint.symm
        have hsplit : (∫ s in (0 : ℝ)..T, g s) =
            (∫ s in (0 : ℝ)..t, g s) + (∫ s in t..T, g s) :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable 0 t) (hg_cont.intervalIntegrable t T)).symm
        have hcomb : (1 - Real.exp (-1)) * u t =
            -(∫ s in (0 : ℝ)..t, Real.exp (α * (t - s) - 1) * (ε * Real.cos s * v s)) -
            (∫ s in t..T, Real.exp (α * (t - s)) * (ε * Real.cos s * v s)) := by
          have h1 : (1 - Real.exp (-1)) * (u t * Real.exp (-α * t)) =
              -(Real.exp (-1) * ∫ s in (0 : ℝ)..t, g s) - (∫ s in t..T, g s) := by
            have hsum_rem : (∫ s in (0 : ℝ)..T, g s) - (∫ s in (0 : ℝ)..t, g s) =
                ∫ s in t..T, g s := by linarith [hsplit]
            calc (1 - Real.exp (-1)) * (u t * Real.exp (-α * t))
                = (1 - Real.exp (-1)) * (u 0 + ∫ s in (0 : ℝ)..t, g s) := by rw [← h0t]; ring
              _ = u 0 * (1 - Real.exp (-1)) + (1 - Real.exp (-1)) * ∫ s in (0 : ℝ)..t, g s := by
                  ring
              _ = -(∫ s in (0 : ℝ)..T, g s) + (1 - Real.exp (-1)) * ∫ s in (0 : ℝ)..t, g s := by
                  rw [h0T]
              _ = -(Real.exp (-1) * ∫ s in (0 : ℝ)..t, g s) -
                    ((∫ s in (0 : ℝ)..T, g s) - ∫ s in (0 : ℝ)..t, g s) := by ring
              _ = -(Real.exp (-1) * ∫ s in (0 : ℝ)..t, g s) - ∫ s in t..T, g s := by
                  rw [hsum_rem]
          have h2 := congrArg (· * Real.exp (α * t)) h1
          have hexp_cancel : u t * Real.exp (-α * t) * Real.exp (α * t) = u t := by
            rw [mul_assoc, ← Real.exp_add]; simp
          have hint_a : (Real.exp (-1) * ∫ s in (0 : ℝ)..t, g s) * Real.exp (α * t) =
              ∫ s in (0 : ℝ)..t, Real.exp (α * (t - s) - 1) * (ε * Real.cos s * v s) := by
            rw [mul_comm (Real.exp (-1) * ∫ s in (0 : ℝ)..t, g s) (Real.exp (α * t)),
              ← mul_assoc, ← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun s _ ↦ ?_
            simp only [g]
            have hexp : Real.exp (α * t) * Real.exp (-1) * Real.exp (-α * s) =
                Real.exp (α * (t - s) - 1) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc (Real.exp (α * t) * Real.exp (-1)) * (ε * Real.cos s * v s * Real.exp (-α * s))
                = (Real.exp (α * t) * Real.exp (-1) * Real.exp (-α * s)) *
                    (ε * Real.cos s * v s) := by ring
              _ = Real.exp (α * (t - s) - 1) * (ε * Real.cos s * v s) := by rw [hexp]
          have hint_b : (∫ s in t..T, g s) * Real.exp (α * t) =
              ∫ s in t..T, Real.exp (α * (t - s)) * (ε * Real.cos s * v s) := by
            rw [mul_comm, ← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun s _ ↦ ?_
            simp only [g]
            have hexp : Real.exp (α * t) * Real.exp (-α * s) = Real.exp (α * (t - s)) := by
              rw [← Real.exp_add]; congr 1; ring
            calc Real.exp (α * t) * (ε * Real.cos s * v s * Real.exp (-α * s))
                = (Real.exp (α * t) * Real.exp (-α * s)) * (ε * Real.cos s * v s) := by ring
              _ = Real.exp (α * (t - s)) * (ε * Real.cos s * v s) := by rw [hexp]
          calc (1 - Real.exp (-1)) * u t
              = (1 - Real.exp (-1)) * (u t * Real.exp (-α * t)) * Real.exp (α * t) := by
                rw [mul_assoc, hexp_cancel]
            _ = (-(Real.exp (-1) * ∫ s in (0 : ℝ)..t, g s) - (∫ s in t..T, g s)) *
                  Real.exp (α * t) := h2
            _ = -(∫ s in (0 : ℝ)..t, Real.exp (α * (t - s) - 1) * (ε * Real.cos s * v s)) -
                  (∫ s in t..T, Real.exp (α * (t - s)) * (ε * Real.cos s * v s)) := by
                rw [sub_mul, neg_mul, hint_a, hint_b]
        have hdom : ∀ s ∈ Set.Icc (0 : ℝ) T,
            |ε * Real.cos s * v s| ≤ (1 / 100 * Mv) * |Real.cos s| := by
          intro s hs
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num [ε] : 0 < ε)]
          calc ε * |Real.cos s| * |v s| ≤ ε * |Real.cos s| * Mv :=
                mul_le_mul_of_nonneg_left (hv_le_Mv s hs) (by positivity)
            _ = (1 / 100 * Mv) * |Real.cos s| := by simp only [ε]; ring
        have hint1 : |∫ s in (0 : ℝ)..t, Real.exp (α * (t - s) - 1) * (ε * Real.cos s * v s)| ≤
            ∫ s in (0 : ℝ)..t, (1 / 100 * Mv) * |Real.cos s| := by
          refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
          have hint_abs1 :
              IntervalIntegrable
                (fun s ↦ |Real.exp (α * (t - s) - 1) * (ε * Real.cos s * v s)|) volume 0 t :=
            ((Real.continuous_exp.comp ((continuous_const.mul
              (continuous_const.sub continuous_id)).sub continuous_const)).mul
              ((continuous_const.mul Real.continuous_cos).mul hv_cont)).abs.intervalIntegrable 0 t
          refine intervalIntegral.integral_mono_on (μ := volume) ht.1 hint_abs1
            ((continuous_const.mul Real.continuous_cos.abs).intervalIntegrable 0 t) fun s hs ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have hexp_le : Real.exp (α * (t - s) - 1) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have hts : t - s ≤ T := by linarith [hs.1, ht.2]
            have ha : α * (t - s) ≤ α * T :=
              mul_le_mul_of_nonneg_left hts (by positivity)
            have haT : α * T = 1 := by simp only [α, T]; field_simp [Real.pi_ne_zero]
            linarith
          calc Real.exp (α * (t - s) - 1) * |ε * Real.cos s * v s|
              ≤ 1 * ((1 / 100 * Mv) * |Real.cos s|) :=
                mul_le_mul hexp_le (hdom s ⟨hs.1, hs.2.trans ht.2⟩) (abs_nonneg _) zero_le_one
            _ = (1 / 100 * Mv) * |Real.cos s| := one_mul _
        have hint2 : |∫ s in t..T, Real.exp (α * (t - s)) * (ε * Real.cos s * v s)| ≤
            ∫ s in t..T, (1 / 100 * Mv) * |Real.cos s| := by
          refine (intervalIntegral.abs_integral_le_integral_abs ht.2).trans ?_
          have hint_abs2 :
              IntervalIntegrable
                (fun s ↦ |Real.exp (α * (t - s)) * (ε * Real.cos s * v s)|) volume t T :=
            ((Real.continuous_exp.comp (continuous_const.mul
              (continuous_const.sub continuous_id))).mul
              ((continuous_const.mul Real.continuous_cos).mul hv_cont)).abs.intervalIntegrable t T
          refine intervalIntegral.integral_mono_on (μ := volume) ht.2 hint_abs2
            ((continuous_const.mul Real.continuous_cos.abs).intervalIntegrable t T) fun s hs ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have hexp_le : Real.exp (α * (t - s)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hs.1)
          calc Real.exp (α * (t - s)) * |ε * Real.cos s * v s|
              ≤ 1 * ((1 / 100 * Mv) * |Real.cos s|) :=
                mul_le_mul hexp_le (hdom s ⟨ht.1.trans hs.1, hs.2⟩) (abs_nonneg _) zero_le_one
            _ = (1 / 100 * Mv) * |Real.cos s| := one_mul _
        have hsum_cos : (∫ s in (0 : ℝ)..t, (1 / 100 * Mv) * |Real.cos s|) +
            (∫ s in t..T, (1 / 100 * Mv) * |Real.cos s|) = (1 / 25) * Mv := by
          have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (f := fun s ↦ (1 / 100 * Mv) * |Real.cos s|)
            (((continuous_const (y := 1 / 100 * Mv)).mul Real.continuous_cos.abs).intervalIntegrable
              0 t)
            (((continuous_const (y := 1 / 100 * Mv)).mul Real.continuous_cos.abs).intervalIntegrable
              t T)
          rw [hadj, intervalIntegral.integral_const_mul, integral_abs_cos_two_pi]
          ring
        have h1_sub_exp : (1 / 2 : ℝ) < 1 - Real.exp (-1) := by
          have he2 : (2 : ℝ) < Real.exp 1 := by
            linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
          rw [Real.exp_neg]
          have hinv : (Real.exp 1)⁻¹ < 1 / 2 := by
            rw [one_div]
            exact inv_strictAnti₀ zero_lt_two he2
          linarith
        have hprod_le : (1 / 2 : ℝ) * |u t| ≤ (1 / 25) * Mv := by
          calc (1 / 2 : ℝ) * |u t| ≤ (1 - Real.exp (-1)) * |u t| :=
                mul_le_mul_of_nonneg_right h1_sub_exp.le (abs_nonneg _)
            _ = |(1 - Real.exp (-1)) * u t| := by
                rw [abs_mul, abs_of_pos (by linarith [h1_sub_exp] : 0 < 1 - Real.exp (-1))]
            _ ≤ |∫ s in (0 : ℝ)..t, Real.exp (α * (t - s) - 1) * (ε * Real.cos s * v s)| +
                  |∫ s in t..T, Real.exp (α * (t - s)) * (ε * Real.cos s * v s)| := by
                rw [hcomb, ← abs_neg]
                have hneg_eq : -(-(∫ s in (0 : ℝ)..t, Real.exp (α * (t - s) - 1) *
                    (ε * Real.cos s * v s)) -
                    (∫ s in t..T, Real.exp (α * (t - s)) * (ε * Real.cos s * v s))) =
                    (∫ s in (0 : ℝ)..t, Real.exp (α * (t - s) - 1) * (ε * Real.cos s * v s)) +
                    (∫ s in t..T, Real.exp (α * (t - s)) * (ε * Real.cos s * v s)) := by ring
                rw [hneg_eq]
                exact abs_add_le _ _
            _ ≤ (1 / 25) * Mv := by linarith
        linarith
      exact hMu_pt t_u ht_u
    have hMu_v0 : Mu ≤ (2 / 17) * |v 0| := by
      have : Mu ≤ (2 / 25) * (|v 0| + 4 * Mu) := hMu_le
      linarith
    have hcos_sq_int : ∫ t in (0 : ℝ)..T, Real.cos t ^ 2 = Real.pi := by
      have h2cos : ∀ t : ℝ, Real.cos t ^ 2 = 1 / 2 + (1 / 2) * Real.cos (2 * t) := fun t ↦ by
        rw [Real.cos_two_mul]; ring
      have hadd_cos := intervalIntegral.integral_add (μ := volume)
        (f := fun _ : ℝ ↦ (1 / 2 : ℝ)) (g := fun t ↦ (1 / 2) * Real.cos (2 * t))
        (continuous_const.intervalIntegrable (0 : ℝ) T)
        ((continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).intervalIntegrable (0 : ℝ) T)
      rw [intervalIntegral.integral_congr fun t _ ↦ h2cos t, hadd_cos,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
      have hcos2_zero : ∫ t in (0 : ℝ)..T, Real.cos (2 * t) = 0 := by
        have h := intervalIntegral.integral_comp_mul_left (fun s ↦ Real.cos s)
          (two_ne_zero : (2 : ℝ) ≠ 0) (a := 0) (b := T)
        simp only [mul_zero, integral_cos, Real.sin_zero, sub_zero] at h
        have hsin4 : Real.sin (2 * T) = 0 := by
          have h4 : 2 * T = 0 + ((2 : ℕ) : ℝ) * (2 * Real.pi) := by simp only [T]; ring
          rw [h4, Real.sin_periodic.nat_mul 2 0, Real.sin_zero]
        rw [hsin4, smul_zero] at h
        exact h
      rw [hcos2_zero]
      simp only [T, sub_zero, smul_eq_mul, mul_zero, add_zero]
      ring
    have hcos_sin_int : ∫ t in (0 : ℝ)..T, Real.cos t * Real.sin t = 0 := by
      have hd :
          ∀ t : ℝ, HasDerivAt (fun s ↦ (1 / 2) * Real.sin s ^ 2) (Real.cos t * Real.sin t) t := by
        intro t
        refine ((Real.hasDerivAt_sin t).pow 2 |>.const_mul (1 / 2)).congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
        ((Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable 0 T)]
      simp [T]
    have hv0_eq : v 0 * Real.pi =
        -(∫ t in (0 : ℝ)..T, Real.cos t * (v t - v 0) * (Real.cos t - α * Real.sin t)) := by
      have hsplit : ∀ t : ℝ,
          Real.cos t * v t * (Real.cos t - α * Real.sin t) =
            v 0 * (Real.cos t ^ 2 - α * (Real.cos t * Real.sin t)) +
            Real.cos t * (v t - v 0) * (Real.cos t - α * Real.sin t) := fun _ ↦ by ring
      have hint := intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := T)
        fun t _ ↦ hsplit t
      rw [horth_v, intervalIntegral.integral_add (μ := volume)
        (f := fun t ↦ v 0 * (Real.cos t ^ 2 - α * (Real.cos t * Real.sin t)))
        (g := fun t ↦ Real.cos t * (v t - v 0) * (Real.cos t - α * Real.sin t))
        ((continuous_const.mul ((Real.continuous_cos.pow 2).sub
          (continuous_const.mul
            (Real.continuous_cos.mul Real.continuous_sin)))).intervalIntegrable _ _)
        (((Real.continuous_cos.mul (hv_cont.sub continuous_const)).mul
          (Real.continuous_cos.sub
            (continuous_const.mul Real.continuous_sin))).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (μ := volume)
          (f := fun t ↦ Real.cos t ^ 2)
          (g := fun t ↦ α * (Real.cos t * Real.sin t))
          ((Real.continuous_cos.pow 2).intervalIntegrable _ _)
          ((continuous_const.mul
            (Real.continuous_cos.mul Real.continuous_sin)).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, hcos_sq_int, hcos_sin_int] at hint
      simp only [mul_zero, sub_zero] at hint
      linarith
    have hv0_bound : |v 0| * Real.pi ≤ (20 / 34) * (|v 0| * Real.pi) := by
      have htrig : ∀ t : ℝ, |Real.cos t - α * Real.sin t| ≤ 5 / 4 := by
        intro t
        have ha_le : α ≤ 1 / 4 := by
          simp only [α, T]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith [Real.two_le_pi]
        calc |Real.cos t - α * Real.sin t| ≤ |Real.cos t| + |α * Real.sin t| := abs_sub _ _
          _ ≤ 1 + α * 1 := by
              rw [abs_mul, abs_of_pos (by positivity : 0 < α)]
              exact add_le_add (Real.abs_cos_le_one t)
                (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t) (by positivity))
          _ ≤ 5 / 4 := by linarith
      have hint_abs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hT.le
        (f := fun t ↦ Real.cos t * (v t - v 0) * (Real.cos t - α * Real.sin t))
      have hint_mono := intervalIntegral.integral_mono_on (μ := volume) hT.le
        (f := fun t ↦ |Real.cos t * (v t - v 0) * (Real.cos t - α * Real.sin t)|)
        (g := fun t ↦ ((5 / 4) * Mu) * min t (T - t))
        (((Real.continuous_cos.mul (hv_cont.sub (continuous_const (y := v 0)))).mul
          (Real.continuous_cos.sub
            ((continuous_const (y := α)).mul Real.continuous_sin))).abs.intervalIntegrable 0 T)
        (((continuous_const (y := (5 / 4) * Mu)).mul
          (continuous_id.min ((continuous_const (y := T)).sub continuous_id))).intervalIntegrable
          0 T)
        (fun t ht ↦ by
          rw [abs_mul, abs_mul]
          calc |Real.cos t| * |v t - v 0| * |Real.cos t - α * Real.sin t|
              ≤ 1 * (min t (T - t) * Mu) * (5 / 4) := by
                refine mul_le_mul (mul_le_mul (Real.abs_cos_le_one t) (hv_diff_bound t ht)
                  (abs_nonneg _) zero_le_one) (htrig t) (abs_nonneg _)
                  (mul_nonneg zero_le_one (mul_nonneg (le_min ht.1 (sub_nonneg.mpr ht.2))
                    hMu_nonneg))
            _ = ((5 / 4) * Mu) * min t (T - t) := by ring)
      rw [intervalIntegral.integral_const_mul, integral_min_two_pi] at hint_mono
      have hlhs : |v 0| * Real.pi =
          |∫ t in (0 : ℝ)..T, Real.cos t * (v t - v 0) * (Real.cos t - α * Real.sin t)| := by
        rw [← abs_of_pos Real.pi_pos, ← abs_mul, hv0_eq, abs_neg]
      have hint_chain :
          |∫ t in (0 : ℝ)..T, Real.cos t * (v t - v 0) * (Real.cos t - α * Real.sin t)| ≤
            (20 / 34) * (|v 0| * Real.pi) :=
        calc |∫ t in (0 : ℝ)..T, Real.cos t * (v t - v 0) * (Real.cos t - α * Real.sin t)|
            ≤ ((5 / 4) * Mu) * Real.pi ^ 2 := hint_abs.trans hint_mono
          _ ≤ ((5 / 4) * ((2 / 17) * |v 0|)) * (4 * Real.pi) := by
              have hpi2 : Real.pi ^ 2 ≤ 4 * Real.pi := by
                nlinarith [Real.pi_pos, Real.pi_le_four]
              exact mul_le_mul (mul_le_mul_of_nonneg_left hMu_v0 (by positivity)) hpi2
                (sq_nonneg Real.pi) (by positivity)
          _ = (20 / 34) * (|v 0| * Real.pi) := by ring
      linarith [hlhs, hint_chain]
    have hv0_zero : v 0 = 0 := by
      have hnonneg : 0 ≤ |v 0| * Real.pi := mul_nonneg (abs_nonneg _) Real.pi_pos.le
      have hprod0 : |v 0| * Real.pi = 0 := by linarith
      exact abs_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_right Real.pi_ne_zero)
    have hMu_zero : Mu = 0 :=
      le_antisymm (by rw [hv0_zero, abs_zero, mul_zero] at hMu_v0; exact hMu_v0) hMu_nonneg
    have hu_all0 : ∀ t : ℝ, u t = 0 := by
      intro t
      obtain ⟨s, hs, hst⟩ := hu_per.exists_mem_Ico hT t 0
      rw [zero_add] at hs
      rw [hst]
      have habs0 : |u s| ≤ 0 := hMu_zero ▸ hu_le_Mu s (Ico_subset_Icc_self hs)
      exact abs_eq_zero.mp (le_antisymm habs0 (abs_nonneg _))
    have hv_all0 : ∀ t : ℝ, v t = 0 := by
      intro t
      obtain ⟨s, hs, hst⟩ := hv_per.exists_mem_Ico hT t 0
      rw [zero_add] at hs
      rw [hst]
      have hdiff0 : |v s - v 0| ≤ 0 := by
        calc |v s - v 0| ≤ min s (T - s) * Mu := hv_diff_bound s (Ico_subset_Icc_self hs)
          _ = 0 := by rw [hMu_zero, mul_zero]
      have hvs : v s = v 0 := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hdiff0 (abs_nonneg _)))
      rw [hvs, hv0_zero]
    apply hx_ne
    ext t i
    fin_cases i
    · exact hu_all0 t
    · exact hv_all0 t

/-! ### 2. Repaired Theorem 1.5 -/

/-- **Repaired Theorem 1.5**:
given `0 < T`, continuous `T`-periodic coefficients `p₁₁, p₁₂, p₂₁, p₂₂ : ℝ → ℝ`, `0 < A`,
`0 < b₀` with `∫_0^T p₂₁(t) dt = 0`, `∫_0^T p₁₂(t) dt = 0`, `|p₂₁(t)| ≤ A`, `b₀ ≤ p₁₁(t) - p₂₂(t)`,
and the sharp forcing bound `|p₁₂(t)| < b₀ ^ 2 / (4 * A)` on `[0, T]`, there exists a global
`T`-periodic solution `σ` of the associated Riccati equation with `|σ(t)| ≤ b₀ / (2 * A)` on
`[0, T]` such that:
1. `lam₁ := exp(∫_0^T (p₂₂(t) + p₂₁(t) σ(t)) dt)` and
   `lam₂ := exp(∫_0^T (p₁₁(t) - p₂₁(t) σ(t)) dt)` are the exact Floquet multipliers of the planar
   system (factoring the monodromy characteristic polynomial),
2. `lam₁` and `lam₂` satisfy two-sided exponential bounds controlled by
   `(b₀ / (2 * A)) * ∫_0^T |p₂₁(t)| dt`, and
3. whenever `∫_0^T p₂₁(t) σ(t) dt = 0` (in particular whenever `p₂₁ ≡ 0` or `p₁₂ ≡ 0`),
   `lam₁ = exp(∫_0^T p₂₂(t) dt)` and `lam₂ = exp(∫_0^T p₁₁(t) dt)`. -/
theorem thm1_5_repaired {T A b₀ : ℝ} {p₁₁ p₁₂ p₂₁ p₂₂ : ℝ → ℝ}
    (hT : 0 < T)
    (hp₁₁_cont : Continuous p₁₁) (hp₁₂_cont : Continuous p₁₂)
    (hp₂₁_cont : Continuous p₂₁) (hp₂₂_cont : Continuous p₂₂)
    (hp₁₁_per : Function.Periodic p₁₁ T) (hp₁₂_per : Function.Periodic p₁₂ T)
    (hp₂₁_per : Function.Periodic p₂₁ T) (hp₂₂_per : Function.Periodic p₂₂ T)
    (hA : 0 < A) (hb₀ : 0 < b₀)
    (hp₂₁_mean : ∫ t in (0 : ℝ)..T, p₂₁ t = 0)
    (hp₁₂_mean : ∫ t in (0 : ℝ)..T, p₁₂ t = 0)
    (hp₂₁_bd : ∀ t, |p₂₁ t| ≤ A)
    (hdiag_bd : ∀ t, b₀ ≤ p₁₁ t - p₂₂ t)
    (hp₁₂_bd : ∀ t ∈ Set.Icc (0 : ℝ) T, |p₁₂ t| < b₀ ^ 2 / (4 * A)) :
    ∃ σ : ℝ → ℝ, IsAssocRiccatiSol p₁₁ p₁₂ p₂₁ p₂₂ σ ∧ Function.Periodic σ T ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, |σ t| ≤ b₀ / (2 * A)) ∧
      let lam₁ : ℝ := Real.exp (∫ t in (0 : ℝ)..T, (p₂₂ t + p₂₁ t * σ t))
      let lam₂ : ℝ := Real.exp (∫ t in (0 : ℝ)..T, (p₁₁ t - p₂₁ t * σ t))
      (Polynomial.X - Polynomial.C (lam₁ : ℂ)) * (Polynomial.X - Polynomial.C (lam₂ : ℂ)) =
        ((TauCeti.monodromyOp (planarMatrix p₁₁ p₁₂ p₂₁ p₂₂) T 0).map
          Complex.ofReal).charpoly ∧
      (Real.exp ((∫ t in (0 : ℝ)..T, p₂₂ t) - (b₀ / (2 * A)) * ∫ t in (0 : ℝ)..T, |p₂₁ t|) ≤
        lam₁ ∧
        lam₁ ≤ Real.exp ((∫ t in (0 : ℝ)..T, p₂₂ t) +
          (b₀ / (2 * A)) * ∫ t in (0 : ℝ)..T, |p₂₁ t|)) ∧
      (Real.exp ((∫ t in (0 : ℝ)..T, p₁₁ t) - (b₀ / (2 * A)) * ∫ t in (0 : ℝ)..T, |p₂₁ t|) ≤
        lam₂ ∧
        lam₂ ≤ Real.exp ((∫ t in (0 : ℝ)..T, p₁₁ t) +
          (b₀ / (2 * A)) * ∫ t in (0 : ℝ)..T, |p₂₁ t|)) ∧
      ((∫ t in (0 : ℝ)..T, p₂₁ t * σ t = 0) →
        lam₁ = Real.exp (∫ t in (0 : ℝ)..T, p₂₂ t) ∧
          lam₂ = Real.exp (∫ t in (0 : ℝ)..T, p₁₁ t)) ∧
      (((∀ t, p₂₁ t = 0) ∨ (∀ t, p₁₂ t = 0)) →
        lam₁ = Real.exp (∫ t in (0 : ℝ)..T, p₂₂ t) ∧
          lam₂ = Real.exp (∫ t in (0 : ℝ)..T, p₁₁ t)) := by
  have _ := hp₂₁_mean
  obtain ⟨σ, hσ_sol, hσ_per, hσ_bd, _, hσ_orth⟩ := thm1_4_repaired_mawhin
    hT hp₂₁_cont.neg (hp₁₁_cont.sub hp₂₂_cont) hp₁₂_cont
    (fun t ↦ by simp [hp₂₁_per t]) (fun t ↦ by simp [hp₁₁_per t, hp₂₂_per t]) hp₁₂_per
    hA hb₀ (fun t ↦ by simpa using hp₂₁_bd t) hdiag_bd hp₁₂_mean hp₁₂_bd
  have hσ_assoc : IsAssocRiccatiSol p₁₁ p₁₂ p₂₁ p₂₂ σ := hσ_sol
  refine ⟨σ, hσ_assoc, hσ_per, hσ_bd, ?_⟩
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
  have hcharpoly :
      (Polynomial.X - Polynomial.C (lam₁ : ℂ)) * (Polynomial.X - Polynomial.C (lam₂ : ℂ)) =
        ((TauCeti.monodromyOp (planarMatrix p₁₁ p₁₂ p₂₁ p₂₂) T 0).map
          Complex.ofReal).charpoly := by
    let P := planarMatrix p₁₁ p₁₂ p₂₁ p₂₂
    have hP_cont : Continuous P :=
      continuous_planarMatrix hp₁₁_cont hp₁₂_cont hp₂₁_cont hp₂₂_cont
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
  have hcross_bound :
      -((b₀ / (2 * A)) * ∫ t in (0 : ℝ)..T, |p₂₁ t|) ≤ ∫ t in (0 : ℝ)..T, p₂₁ t * σ t ∧
        ∫ t in (0 : ℝ)..T, p₂₁ t * σ t ≤ (b₀ / (2 * A)) * ∫ t in (0 : ℝ)..T, |p₂₁ t| := by
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) T,
        -((b₀ / (2 * A)) * |p₂₁ t|) ≤ p₂₁ t * σ t ∧
          p₂₁ t * σ t ≤ (b₀ / (2 * A)) * |p₂₁ t| := by
      intro t ht
      have habs : |p₂₁ t * σ t| ≤ (b₀ / (2 * A)) * |p₂₁ t| := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hσ_bd t ht) (abs_nonneg _)
      exact abs_le.mp habs
    have h1 := intervalIntegral.integral_mono_on (μ := volume) hT.le
      (f := fun t ↦ -((b₀ / (2 * A)) * |p₂₁ t|)) (g := fun t ↦ p₂₁ t * σ t)
      ((continuous_const.mul hp₂₁_cont.abs).neg.intervalIntegrable (0 : ℝ) T)
      ((hp₂₁_cont.mul hσ_cont).intervalIntegrable (0 : ℝ) T) fun t ht ↦ (hpt t ht).1
    have h2 := intervalIntegral.integral_mono_on (μ := volume) hT.le
      (f := fun t ↦ p₂₁ t * σ t) (g := fun t ↦ (b₀ / (2 * A)) * |p₂₁ t|)
      ((hp₂₁_cont.mul hσ_cont).intervalIntegrable (0 : ℝ) T)
      ((continuous_const.mul hp₂₁_cont.abs).intervalIntegrable (0 : ℝ) T) fun t ht ↦ (hpt t ht).2
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at h1
    rw [intervalIntegral.integral_const_mul] at h2
    exact ⟨h1, h2⟩
  have hlam1_bd :
      Real.exp ((∫ t in (0 : ℝ)..T, p₂₂ t) - (b₀ / (2 * A)) * ∫ t in (0 : ℝ)..T, |p₂₁ t|) ≤
        lam₁ ∧
      lam₁ ≤ Real.exp ((∫ t in (0 : ℝ)..T, p₂₂ t) +
        (b₀ / (2 * A)) * ∫ t in (0 : ℝ)..T, |p₂₁ t|) := by
    have hint_eq : ∫ t in (0 : ℝ)..T, (p₂₂ t + p₂₁ t * σ t) =
        (∫ t in (0 : ℝ)..T, p₂₂ t) + (∫ t in (0 : ℝ)..T, p₂₁ t * σ t) :=
      intervalIntegral.integral_add (μ := volume)
        (f := p₂₂) (g := fun t ↦ p₂₁ t * σ t)
        (hp₂₂_cont.intervalIntegrable (0 : ℝ) T)
        ((hp₂₁_cont.mul hσ_cont).intervalIntegrable (0 : ℝ) T)
    simp only [lam₁, hint_eq]
    exact ⟨Real.exp_le_exp.mpr (by linarith [hcross_bound.1]),
      Real.exp_le_exp.mpr (by linarith [hcross_bound.2])⟩
  have hlam2_bd :
      Real.exp ((∫ t in (0 : ℝ)..T, p₁₁ t) - (b₀ / (2 * A)) * ∫ t in (0 : ℝ)..T, |p₂₁ t|) ≤
        lam₂ ∧
      lam₂ ≤ Real.exp ((∫ t in (0 : ℝ)..T, p₁₁ t) +
        (b₀ / (2 * A)) * ∫ t in (0 : ℝ)..T, |p₂₁ t|) := by
    have hint_eq : ∫ t in (0 : ℝ)..T, (p₁₁ t - p₂₁ t * σ t) =
        (∫ t in (0 : ℝ)..T, p₁₁ t) - (∫ t in (0 : ℝ)..T, p₂₁ t * σ t) :=
      intervalIntegral.integral_sub (μ := volume)
        (f := p₁₁) (g := fun t ↦ p₂₁ t * σ t)
        (hp₁₁_cont.intervalIntegrable (0 : ℝ) T)
        ((hp₂₁_cont.mul hσ_cont).intervalIntegrable (0 : ℝ) T)
    simp only [lam₂, hint_eq]
    exact ⟨Real.exp_le_exp.mpr (by linarith [hcross_bound.2]),
      Real.exp_le_exp.mpr (by linarith [hcross_bound.1])⟩
  have hexact : (∫ t in (0 : ℝ)..T, p₂₁ t * σ t = 0) →
      lam₁ = Real.exp (∫ t in (0 : ℝ)..T, p₂₂ t) ∧
        lam₂ = Real.exp (∫ t in (0 : ℝ)..T, p₁₁ t) := by
    intro horth
    have h1 : ∫ t in (0 : ℝ)..T, (p₂₂ t + p₂₁ t * σ t) = ∫ t in (0 : ℝ)..T, p₂₂ t := by
      rw [intervalIntegral.integral_add (μ := volume)
        (f := p₂₂) (g := fun t ↦ p₂₁ t * σ t)
        (hp₂₂_cont.intervalIntegrable (0 : ℝ) T)
        ((hp₂₁_cont.mul hσ_cont).intervalIntegrable (0 : ℝ) T), horth, add_zero]
    have h2 : ∫ t in (0 : ℝ)..T, (p₁₁ t - p₂₁ t * σ t) = ∫ t in (0 : ℝ)..T, p₁₁ t := by
      rw [intervalIntegral.integral_sub (μ := volume)
        (f := p₁₁) (g := fun t ↦ p₂₁ t * σ t)
        (hp₁₁_cont.intervalIntegrable (0 : ℝ) T)
        ((hp₂₁_cont.mul hσ_cont).intervalIntegrable (0 : ℝ) T), horth, sub_zero]
    exact ⟨by simp only [lam₁, h1], by simp only [lam₂, h2]⟩
  refine ⟨hcharpoly, hlam1_bd, hlam2_bd, hexact, fun hcase ↦ hexact ?_⟩
  have hneg_orth : ∫ t in (0 : ℝ)..T, (-p₂₁ t) * σ t = 0 := by
    apply hσ_orth
    rcases hcase with hp21 | hp12
    · exact Or.inl fun t ↦ by simp [hp21 t]
    · exact Or.inr hp12
  simp only [neg_mul, intervalIntegral.integral_neg, neg_eq_zero] at hneg_orth
  exact hneg_orth

end Papers.arxiv_1705_02373
