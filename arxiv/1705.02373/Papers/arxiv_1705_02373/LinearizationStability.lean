module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson L. A. de Araujo, Abílio Lemos,
   Alexandre Miranda Alves, Kennedy Martins Pedroso, "Some results on Ricatti Equations, Floquet
   Theory and Applications", arXiv:1705.02373v3, https://arxiv.org/abs/1705.02373. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1705_02373.NonautStability

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Stability and Instability by First-Order Linearization

This module formalizes (under standard Lean axioms) Theorem 4.2 of Araujo, Lemos, Alves, and
Pedroso (`arXiv:1705.02373v3`) on uniform asymptotic stability and Floquet instability of
nonlinearly perturbed systems `X' = A(t)X + F(t, X)` with `‖F(t, X)‖ = o(‖X‖)`.

## Main declarations

* `Papers.arxiv_1705_02373.thm4_2_uniform_asymptotic_stability`: if `X = 0` of `X' = A(t)X` is
  uniformly asymptotically stable on `[0, ∞)` and `F` is jointly continuous, locally Lipschitz on
  `Metric.ball 0 r`, and `‖F(t, X)‖ = o(‖X‖)` uniformly in `t`, then `X = 0` of
  `X' = A(t)X + F(t, X)` is uniformly asymptotically stable on `[0, ∞)` (including forward global
  continuation and finite-horizon bounds).
* `Papers.arxiv_1705_02373.thm4_2_instability_counterexample`: planar counterexample showing that
  instability of `X = 0` for `X' = A(t)X` alone does not imply instability of `X' = A(t)X + F(t, X)`
  when all Floquet multipliers lie on the unit circle (`A = !![0, 1; 0, 0]`,
  `F(t, (x, y)) = (0, -x^3 - y^3)`).
* `Papers.arxiv_1705_02373.thm4_2_instability_repaired`: sharp repaired instability theorem — if
  `A(t)` is continuous and `T`-periodic and possesses a Floquet multiplier `λ` with `‖λ‖ > 1`, and
  `F` is jointly continuous, locally Lipschitz on `Metric.ball 0 r`, and `‖F(t, X)‖ = o(‖X‖)`
  uniformly in `t`, then `X = 0` of `X' = A(t)X + F(t, X)` is unstable at `0`.

## Source correspondence

- Source file: `arXiv:1705.02373v3` (`main.tex`, Section 4, lines 604–622).
- Theorem 4.2: `thm4_2_uniform_asymptotic_stability`, `thm4_2_instability_counterexample`,
  `thm4_2_instability_repaired`.

## Formalization notes

- **Theorem 4.2, second statement (`main.tex:619–620`)**: The compiled manuscript states that if
  `X = 0` of `X' = A(t)X` is unstable, then `X = 0` of `X' = A(t)X + F(t, X)` is also unstable
  whenever `F(t, X) = o(|X|)`. For `A = !![0, 1; 0, 0]` (`n = 2`) and
  `F(t, (x, y)) = (0, -x^3 - y^3)`, `V(x, y) = x^4 / 4 + y^2 / 2` satisfies `V'(t) = -y(t)^4 ≤ 0`,
  making `X = 0` Lyapunov stable for the nonlinear system. Instability transfers when the periodic
  linearization possesses a Floquet multiplier with `|λ| > 1`; see
  `thm4_2_instability_counterexample` and `thm4_2_instability_repaired`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Polynomial Real Set Topology
open scoped Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_1705_02373

/-! ### 1. Counterexample to Unconditioned Instability by Linearization -/

/-- **Counterexample to the literal instability statement in Theorem 4.2.** For `A = !![0, 1; 0, 0]`
(`n = 2`) and `F(t, (x, y)) = (0, -x^3 - y^3)`, the trivial solution of `X' = A X` is unstable,
whereas the Lyapunov function `V(x, y) = (1 / 4) x^4 + (1 / 2) y^2` satisfies `V'(t) = -y(t)^4 ≤ 0`,
so the trivial solution of `X' = A X + F(t, X)` is Lyapunov stable. -/
theorem thm4_2_instability_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let F : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ x ↦ WithLp.toLp 2 ![0, -(x 0) ^ 3 - (x 1) ^ 3]
    Continuous (fun _ : ℝ ↦ A) ∧ Function.Periodic (fun _ : ℝ ↦ A) 1 ∧
      Continuous (Function.uncurry F) ∧
      (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ‖F t x - F t y‖ ≤ 6 * ‖x - y‖) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
        ‖x‖ < δ → ‖F t x‖ ≤ ε * ‖x‖) ∧
      IsUnstableNonaut (linearField (fun _ ↦ A)) 0 ∧
      IsLyapunovStableNonaut (fun t x ↦ linearField (fun _ ↦ A) t x + F t x) 0 := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  let F : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ x ↦ WithLp.toLp 2 ![0, -(x 0) ^ 3 - (x 1) ^ 3]
  have hF_cont : Continuous (Function.uncurry F) := by
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
    have hc0 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 0 :=
      (continuous_apply (0 : Fin 2)).comp (e.continuous.comp continuous_snd)
    have hc1 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 1 :=
      (continuous_apply (1 : Fin 2)).comp (e.continuous.comp continuous_snd)
    refine e.symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_const
    · dsimp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      fun_prop
  have hF_lip : ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖F t x - F t y‖ ≤ 6 * ‖x - y‖ := by
    intro t x hx y hy
    rw [mem_ball_zero_iff] at hx hy
    have hx0 : |x 0| ≤ 1 :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0 : |x 0| ≤ ‖x‖).trans hx.le
    have hx1 : |x 1| ≤ 1 :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1 : |x 1| ≤ ‖x‖).trans hx.le
    have hy0 : |y 0| ≤ 1 :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0 : |y 0| ≤ ‖y‖).trans hy.le
    have hy1 : |y 1| ≤ 1 :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 1 : |y 1| ≤ ‖y‖).trans hy.le
    have hcube (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a ^ 3 - b ^ 3| ≤ 3 * |a - b| := by
      have hfac : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
      rw [hfac, abs_mul]
      have hquad : |a ^ 2 + a * b + b ^ 2| ≤ 3 := by
        calc |a ^ 2 + a * b + b ^ 2|
            ≤ |a ^ 2 + a * b| + |b ^ 2| := abs_add_le _ _
          _ ≤ (|a ^ 2| + |a * b|) + |b ^ 2| := add_le_add_left (abs_add_le _ _) _
          _ = |a| ^ 2 + |a| * |b| + |b| ^ 2 := by rw [abs_pow, abs_mul, abs_pow]
          _ ≤ 1 ^ 2 + 1 * 1 + 1 ^ 2 := by nlinarith [abs_nonneg a, abs_nonneg b]
          _ = 3 := by norm_num
      nlinarith [abs_nonneg (a - b)]
    have hd0 : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
    have hd1 : |x 1 - y 1| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
    have hnorm : ‖F 0 x - F 0 y‖ = |(-(x 0) ^ 3 - (x 1) ^ 3) - (-(y 0) ^ 3 - (y 1) ^ 3)| := by
      rw [EuclideanSpace.norm_eq]
      simp [F, Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
    rw [show F t x - F t y = F 0 x - F 0 y from rfl, hnorm]
    have hsub : (-(x 0) ^ 3 - (x 1) ^ 3) - (-(y 0) ^ 3 - (y 1) ^ 3) =
        (-(x 0 ^ 3 - y 0 ^ 3)) + (-(x 1 ^ 3 - y 1 ^ 3)) := by ring
    rw [hsub]
    calc |(-(x 0 ^ 3 - y 0 ^ 3)) + (-(x 1 ^ 3 - y 1 ^ 3))|
        ≤ |-(x 0 ^ 3 - y 0 ^ 3)| + |-(x 1 ^ 3 - y 1 ^ 3)| := abs_add_le _ _
      _ = |x 0 ^ 3 - y 0 ^ 3| + |x 1 ^ 3 - y 1 ^ 3| := by rw [abs_neg, abs_neg]
      _ ≤ 3 * |x 0 - y 0| + 3 * |x 1 - y 1| :=
          add_le_add (hcube _ _ hx0 hy0) (hcube _ _ hx1 hy1)
      _ ≤ 3 * ‖x - y‖ + 3 * ‖x - y‖ := by gcongr
      _ = 6 * ‖x - y‖ := by ring
  refine ⟨continuous_const, fun _ ↦ rfl, hF_cont, hF_lip, ?_, ?_, ?_⟩
  · intro ε hε
    refine ⟨min 1 (Real.sqrt (ε / 2)), lt_min zero_lt_one (Real.sqrt_pos.2 (half_pos hε)),
      fun _ x hx ↦ ?_⟩
    have hxs : ‖x‖ < Real.sqrt (ε / 2) := hx.trans_le (min_le_right _ _)
    have hxsq : ‖x‖ ^ 2 ≤ ε / 2 := by
      rw [← Real.sq_sqrt (half_pos hε).le]
      exact sq_le_sq.2 (by
        rw [abs_of_nonneg (norm_nonneg x), abs_of_nonneg (Real.sqrt_nonneg _)]
        exact hxs.le)
    have h0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    have h1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
    have hnorm : ‖F 0 x‖ = |-(x 0) ^ 3 - (x 1) ^ 3| := by
      rw [EuclideanSpace.norm_eq]
      simp [F, Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
    change ‖F 0 x‖ ≤ ε * ‖x‖
    rw [hnorm]
    calc |-(x 0) ^ 3 - (x 1) ^ 3|
        ≤ |x 0| ^ 3 + |x 1| ^ 3 := by
          have htri := abs_add_le (-(x 0) ^ 3) (-(x 1) ^ 3)
          simpa [sub_eq_add_neg, abs_pow] using htri
      _ ≤ ‖x‖ ^ 3 + ‖x‖ ^ 3 := add_le_add (pow_le_pow_left₀ (abs_nonneg _) h0 3)
          (pow_le_pow_left₀ (abs_nonneg _) h1 3)
      _ = 2 * ‖x‖ ^ 2 * ‖x‖ := by ring
      _ ≤ 2 * (ε / 2) * ‖x‖ := by gcongr
      _ = ε * ‖x‖ := by ring
  · intro hstab
    obtain ⟨δ, hδ, _, hbound⟩ := hstab 1 zero_lt_one
    let X : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (δ / 2) * t else δ / 2)
    have hsol : IsNonautSolOn (linearField (fun _ ↦ A)) X (Set.Icc 0 (4 / δ)) := by
      intro t _
      have hd0 : HasDerivAt (fun s ↦ (δ / 2) * s) (δ / 2) t := by
        simpa using (hasDerivAt_id t).const_mul (δ / 2)
      have hd1 : HasDerivAt (fun _ : ℝ ↦ δ / 2) 0 t := hasDerivAt_const t (δ / 2)
      have hvec : HasDerivAt (fun s : ℝ ↦ fun i : Fin 2 ↦ if i = 0 then (δ / 2) * s else δ / 2)
          (fun i : Fin 2 ↦ if i = 0 then δ / 2 else 0) t := by
        rw [hasDerivAt_iff_hasFDerivAt]
        have hpi : HasFDerivAt (fun s : ℝ ↦ fun i : Fin 2 ↦ if i = 0 then (δ / 2) * s else δ / 2)
            (ContinuousLinearMap.pi fun i : Fin 2 ↦
              ContinuousLinearMap.toSpanSingleton ℝ (if i = 0 then δ / 2 else 0)) t := by
          rw [hasFDerivAt_pi]
          intro i
          fin_cases i
          · exact hd0.hasFDerivAt
          · exact hd1.hasFDerivAt
        refine hpi.congr_fderiv (ContinuousLinearMap.ext fun r ↦ funext fun i ↦ ?_)
        fin_cases i <;> simp
      have hlin : (fun i : Fin 2 ↦ if i = 0 then δ / 2 else 0) = A *ᵥ (X t).ofLp := by
        ext i; fin_cases i <;> simp [A, X, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [linearField_apply, ← hlin]
      exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt
        t hvec).hasDerivWithinAt
    have hX0 : ‖X 0‖ < δ := by
      rw [EuclideanSpace.norm_eq]
      simp [X, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, abs_of_pos (half_pos hδ)]
      linarith
    have hlt := hbound (4 / δ) (by positivity) X hsol hX0 (4 / δ) ⟨by positivity, le_rfl⟩
    have hge : 1 ≤ ‖X (4 / δ)‖ := by
      have h0 : |X (4 / δ) 0| ≤ ‖X (4 / δ)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X (4 / δ)) 0
      have hval : (X (4 / δ)).ofLp 0 = 2 := by
        change (if (0 : Fin 2) = 0 then (δ / 2) * (4 / δ) else δ / 2) = 2
        simp only [↓reduceIte]
        field_simp [hδ.ne']
        norm_num
      rw [hval] at h0
      norm_num at h0
      linarith
    linarith
  · intro ε hε
    let m : ℝ := min (ε / 2) (1 / 4)
    have hm_pos : 0 < m := lt_min (half_pos hε) (by norm_num)
    have hm_le_quarter : m ≤ 1 / 4 := min_le_right _ _
    have hm_le_one : m ≤ 1 := hm_le_quarter.trans (by norm_num)
    have hm_le_eps : m ≤ ε / 2 := min_le_left _ _
    let δ : ℝ := min (m / 2) (m ^ 2 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hm_pos) (half_pos (sq_pos_of_pos hm_pos))
    have hIcc_bound {b : ℝ} (hb : 0 ≤ b) {X : ℝ → EuclideanSpace ℝ (Fin 2)}
        (hX : IsNonautSolOn (fun t x ↦ linearField (fun _ ↦ A) t x + F t x) X (Set.Icc 0 b))
        (hX0 : ‖X 0‖ < δ) : ∀ t ∈ Set.Icc 0 b, ‖X t‖ < 2 * m := by
      intro t ht
      let V : ℝ → ℝ := fun s ↦ (1 / 4) * (X s 0) ^ 4 + (1 / 2) * (X s 1) ^ 2
      have hV_deriv :
          ∀ s ∈ Set.Icc (0 : ℝ) b, HasDerivWithinAt V (-(X s 1) ^ 4) (Set.Icc 0 b) s := by
        intro s hs
        have hXs := hX s hs
        have hp :=
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).hasFDerivAt.comp_hasDerivWithinAt
            s hXs
        have h0 : HasDerivWithinAt (fun τ ↦ X τ 0) (X s 1) (Set.Icc 0 b) s :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
            |>.comp_hasDerivWithinAt s hp).congr_deriv
              (by simp [A, F, dotProduct, Fin.sum_univ_two])
        have h1 : HasDerivWithinAt (fun τ ↦ X τ 1) (-(X s 0) ^ 3 - (X s 1) ^ 3) (Set.Icc 0 b) s :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
            |>.comp_hasDerivWithinAt s hp).congr_deriv
              (by simp [A, F, dotProduct, Fin.sum_univ_two])
        refine (((h0.pow 4).const_mul (1 / 4)).add ((h1.pow 2).const_mul (1 / 2))).congr_deriv ?_
        ring
      have hV_anti : AntitoneOn V (Set.Icc 0 b) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 b)
          (fun s hs ↦ (hV_deriv s hs).continuousWithinAt)
          (fun s hs ↦ (hV_deriv s (interior_subset hs)).mono interior_subset)
          (fun s _ ↦ by
            have hnonneg : 0 ≤ (X s 1) ^ 4 := by positivity
            linarith)
      have hVt : V t ≤ V 0 := hV_anti ⟨le_rfl, hb⟩ ht ht.1
      have hX00_le : |X 0 0| ≤ ‖X 0‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X 0) 0
      have hX01_le : |X 0 1| ≤ ‖X 0‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X 0) 1
      have hX00 : |X 0 0| < m / 2 := hX00_le.trans_lt (hX0.trans_le (min_le_left _ _))
      have hX01 : |X 0 1| < m ^ 2 / 2 := hX01_le.trans_lt (hX0.trans_le (min_le_right _ _))
      have hV0 : V 0 < (1 / 4) * m ^ 4 := by
        have hp0 : (X 0 0) ^ 4 < (m / 2) ^ 4 := by
          have h' : |X 0 0| ^ 4 < (m / 2) ^ 4 := pow_lt_pow_left₀ hX00 (abs_nonneg _) (by decide)
          rwa [← abs_pow, abs_of_nonneg (by positivity)] at h'
        have hp1 : (X 0 1) ^ 2 < (m ^ 2 / 2) ^ 2 := by
          have h' : |X 0 1| ^ 2 < (m ^ 2 / 2) ^ 2 :=
            pow_lt_pow_left₀ hX01 (abs_nonneg _) (by decide)
          rwa [← abs_pow, abs_of_nonneg (sq_nonneg _)] at h'
        dsimp [V]
        nlinarith [sq_nonneg (m ^ 2)]
      have hVt_lt : V t < (1 / 4) * m ^ 4 := hVt.trans_lt hV0
      have hXt0_sq : (X t 0) ^ 2 < m ^ 2 := by
        have h4 : (X t 0) ^ 4 < m ^ 4 := by
          dsimp [V] at hVt_lt
          nlinarith [sq_nonneg (X t 1)]
        nlinarith [sq_nonneg (X t 0), sq_nonneg m]
      have hXt1_sq : (X t 1) ^ 2 < m ^ 2 := by
        have h2 : (X t 1) ^ 2 < (1 / 2) * m ^ 4 := by
          dsimp [V] at hVt_lt
          nlinarith [sq_nonneg ((X t 0) ^ 2)]
        have hm2 : m ^ 2 ≤ 1 := by nlinarith
        have hm4 : m ^ 4 ≤ m ^ 2 := by nlinarith [sq_nonneg m]
        nlinarith [sq_nonneg m]
      have hnorm_sq : ‖X t‖ ^ 2 < (2 * m) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        nlinarith
      exact (abs_lt_of_sq_lt_sq' hnorm_sq (by positivity)).2
    refine ⟨δ, hδ_pos, fun x₀ hx₀ ↦ ?_,
      fun b hb X hX hX0 t ht ↦ (hIcc_bound hb hX hX0 t ht).trans_le (by linarith)⟩
    have hx₀_lt : ‖x₀‖ < 3 / 4 := hx₀.trans_le ((min_le_left _ _).trans (by linarith))
    obtain ⟨X, hX_sol, hX0, _⟩ := exists_global_sol_of_local_lip_and_stay
      (A := fun _ : ℝ ↦ A) (F := F) (r := 1) (L := 6) (R := 3 / 4)
      continuous_const hF_cont hF_lip (by norm_num) (by norm_num) hx₀_lt
      (fun b hb X hX hXs _ u hu ↦ (hIcc_bound hb hX (by rwa [hXs]) u hu).trans (by linarith))
    exact ⟨X, hX_sol, hX0, fun t ht ↦
      (hIcc_bound ht (hX_sol.mono fun _ hu ↦ hu.1) (by rwa [hX0]) t ⟨ht, le_rfl⟩).trans_le
        (by linarith)⟩

/-! ### 2. Uniform Asymptotic Stability by Linearization (Theorem 4.2, Part 1) -/

private lemma exists_exp_decay_of_uas {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : Continuous A) (hlin : IsUniformlyAsymptoticallyStableNonaut (linearField A) 0) :
    ∃ C ≥ 1, ∃ α > 0, ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      ∀ x : EuclideanSpace ℝ (Fin n), ‖propCLM A t s x‖ ≤ C * Real.exp (-α * (t - s)) * ‖x‖ := by
  obtain ⟨δu, hδu, hstab⟩ := hlin.1 1 zero_lt_one
  let M : ℝ := 2 / δu
  have hM_pos : 0 < M := by positivity
  have hunif {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin n)) :
      ‖propCLM A t s x‖ ≤ M * ‖x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
      let y : EuclideanSpace ℝ (Fin n) := (δu / (2 * ‖x‖)) • x
      have hy : ‖y‖ < δu := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        calc δu / (2 * ‖x‖) * ‖x‖ = δu / 2 := by field_simp [hx_pos.ne']
          _ < δu := by linarith
      have hsol := (hstab s hs).2 t hst (fun τ ↦ propCLM A τ s y) (isNonautSolOn_propCLM hA s y _)
        (by rwa [propCLM_self hA s]) t ⟨hst, le_rfl⟩
      have hlin_y : propCLM A t s y = (δu / (2 * ‖x‖)) • propCLM A t s x := map_smul _ _ _
      rw [hlin_y, norm_smul, Real.norm_of_nonneg (by positivity)] at hsol
      have hdiv := (div_le_iff₀ (show 0 < 2 * ‖x‖ by positivity)).1
        (by simpa [div_mul_eq_mul_div] using hsol.le)
      dsimp only [M]
      rw [div_mul_eq_mul_div, le_div_iff₀ hδu]
      simpa [mul_comm] using hdiv
  obtain ⟨δ₀, hδ₀, _, hattr⟩ := hlin.2
  obtain ⟨τ, _, hτ⟩ := hattr (δ₀ / 4) (by positivity)
  have hhalf {s t : ℝ} (hs : 0 ≤ s) (hst : s + τ ≤ t) (x : EuclideanSpace ℝ (Fin n)) :
      ‖propCLM A t s x‖ ≤ (1 / 2) * ‖x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
      let y : EuclideanSpace ℝ (Fin n) := (δ₀ / (2 * ‖x‖)) • x
      have hy : ‖y‖ < δ₀ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        calc δ₀ / (2 * ‖x‖) * ‖x‖ = δ₀ / 2 := by field_simp [hx_pos.ne']
          _ < δ₀ := by linarith
      have hsol := hτ s hs t hst (fun u ↦ propCLM A u s y) (isNonautSolOn_propCLM hA s y _)
        (by rwa [propCLM_self hA s]) t ⟨hst, le_rfl⟩
      have hlin_y : propCLM A t s y = (δ₀ / (2 * ‖x‖)) • propCLM A t s x := map_smul _ _ _
      rw [hlin_y, norm_smul, Real.norm_of_nonneg (by positivity)] at hsol
      have hdiv := (div_le_iff₀ (show 0 < 2 * ‖x‖ by positivity)).1
        (by simpa [div_mul_eq_mul_div] using hsol.le)
      have hcancel : δ₀ * ‖propCLM A t s x‖ ≤ δ₀ * ((1 / 2) * ‖x‖) := by
        have h1 : δ₀ * ‖propCLM A t s x‖ ≤ (δ₀ / 4) * (2 * ‖x‖) := hdiv
        linarith
      exact le_of_mul_le_mul_left hcancel hδ₀
  let Tstep : ℝ := max τ 1
  have hTstep_pos : 0 < Tstep := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hTstep_ge : τ ≤ Tstep := le_max_left _ _
  have hiter (k : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hk : s + (k : ℝ) * Tstep ≤ t)
      (x : EuclideanSpace ℝ (Fin n)) :
      ‖propCLM A t s x‖ ≤ M * (1 / 2) ^ k * ‖x‖ := by
    induction k generalizing s x with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero] at hk
      simpa using hunif hs hk x
    | succ k ih =>
      have hk' : (s + Tstep) + (k : ℝ) * Tstep ≤ t := by push_cast at hk; linarith
      rw [← propCLM_comp hA t (s + Tstep) s x]
      calc ‖propCLM A t (s + Tstep) (propCLM A (s + Tstep) s x)‖
          ≤ M * (1 / 2) ^ k * ‖propCLM A (s + Tstep) s x‖ := ih (by linarith) hk' _
        _ ≤ M * (1 / 2) ^ k * ((1 / 2) * ‖x‖) :=
            mul_le_mul_of_nonneg_left (hhalf hs (by linarith) x) (by positivity)
        _ = M * (1 / 2) ^ (k + 1) * ‖x‖ := by ring
  let α : ℝ := Real.log 2 / Tstep
  have hα_pos : 0 < α := div_pos (Real.log_pos (by norm_num)) hTstep_pos
  let C : ℝ := max (2 * M) 1
  refine ⟨C, le_max_right _ _, α, hα_pos, fun {s t} hs hst x ↦ ?_⟩
  obtain ⟨r, hr, hts⟩ := floor_nat_decomp (sub_nonneg.2 hst) hTstep_pos
  set k : ℕ := ⌊(t - s) / Tstep⌋.toNat
  have hk_le : s + (k : ℝ) * Tstep ≤ t := by linarith [hr.1]
  have hexp_half : (1 / 2 : ℝ) ^ k ≤ 2 * Real.exp (-α * (t - s)) := by
    calc (1 / 2 : ℝ) ^ k
        = (Real.exp (-Real.log 2)) ^ k := by
            rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      _ = Real.exp ((k : ℝ) * -Real.log 2) := (Real.exp_nat_mul _ k).symm
      _ ≤ Real.exp (Real.log 2 + (-α * (t - s))) := by
          rw [Real.exp_le_exp]
          have hmul : α * (t - s) = ((k : ℝ) + r / Tstep) * Real.log 2 := by
            dsimp only [α]; rw [hts]; field_simp [hTstep_pos.ne']
          have hr_le1 : r / Tstep ≤ 1 := (div_le_one hTstep_pos).2 hr.2
          nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      _ = 2 * Real.exp (-α * (t - s)) := by rw [Real.exp_add, Real.exp_log (by norm_num)]
  calc ‖propCLM A t s x‖
      ≤ M * (1 / 2) ^ k * ‖x‖ := hiter k hs hk_le x
    _ ≤ M * (2 * Real.exp (-α * (t - s))) * ‖x‖ := by gcongr
    _ = (2 * M) * Real.exp (-α * (t - s)) * ‖x‖ := by ring
    _ ≤ C * Real.exp (-α * (t - s)) * ‖x‖ := by
        have hC_ge : 2 * M ≤ C := le_max_left _ _; gcongr

/-- **Theorem 4.2 (Uniform asymptotic stability by linearization).** If `A` is continuous, `F` is
jointly continuous and locally Lipschitz in `X` uniformly in `t` on `Metric.ball 0 r` (`0 < r`)
with `‖F t x‖ = o(‖x‖)` uniformly in `t`, and `X = 0` of `X' = A(t)X` is uniformly asymptotically
stable on `[0, ∞)`, then `X = 0` of `X' = A(t)X + F(t, X)` is uniformly asymptotically stable on
`[0, ∞)` (including forward global continuation from small initial data and finite-horizon
stability and attractivity bounds). -/
theorem thm4_2_uniform_asymptotic_stability {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_cont : Continuous (Function.uncurry F))
    {r L : ℝ} (hr : 0 < r)
    (hF_lip : ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    (hF_small : ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      ‖x‖ < δ → ‖F t x‖ ≤ ε * ‖x‖)
    (hlin : IsUniformlyAsymptoticallyStableNonaut (linearField A) 0) :
    IsUniformlyAsymptoticallyStableNonaut (fun t x ↦ linearField A t x + F t x) 0 := by
  obtain ⟨C, hC_ge1, α, hα_pos, hdecay⟩ := exists_exp_decay_of_uas hA hlin
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge1
  let η : ℝ := α / (2 * C)
  obtain ⟨δ₁, hδ₁, hη⟩ := hF_small η (by positivity)
  let ρ : ℝ := min r δ₁
  have hρ_pos : 0 < ρ := lt_min hr hδ₁
  let δ_basin : ℝ := ρ / (2 * C)
  have hδ_basin : 0 < δ_basin := by positivity
  have hIcc_bound {s b : ℝ} (hs : 0 ≤ s) (hsb : s ≤ b) {X : ℝ → EuclideanSpace ℝ (Fin n)}
      (hX : IsNonautSolOn (fun t x ↦ linearField A t x + F t x) X (Set.Icc s b))
      (hb_ball : ∀ u ∈ Set.Icc s b, ‖X u‖ ≤ ρ / 2) :
      ∀ t ∈ Set.Icc s b, ‖X t‖ ≤ C * ‖X s‖ * Real.exp (-(α / 2) * (t - s)) := by
    have hX_cont : ContinuousOn X (Set.Icc s b) :=
      fun u hu ↦ (hX u hu).continuousWithinAt
    have hg_cont : ContinuousOn (fun u ↦ F u (X u)) (Set.Icc s b) :=
      hF_cont.comp_continuousOn (continuousOn_id.prodMk hX_cont)
    have hduh := duhamel_on_Icc hA hsb hg_cont hX_cont hX
    let φ : ℝ → ℝ := fun u ↦ Real.exp (α * (u - s)) * ‖X u‖
    have hφ_cont : ContinuousOn φ (Set.Icc s b) :=
      (by fun_prop : Continuous fun u ↦ Real.exp (α * (u - s))).continuousOn.mul hX_cont.norm
    let ψ : ℝ → ℝ := fun t ↦ C * ‖X s‖ + ∫ u in s..t, (C * η) * φ u
    have hφ_le_ψ {t : ℝ} (ht : t ∈ Set.Icc s b) : φ t ≤ ψ t := by
      have hcont_int1 : ContinuousOn (fun u ↦ C * Real.exp (-α * (t - u)) * (η * ‖X u‖))
          (Set.Icc s t) :=
        ((by fun_prop : Continuous fun u ↦ C * Real.exp (-α * (t - u))).continuousOn).mul
          (continuousOn_const.mul (hX_cont.norm.mono (Set.Icc_subset_Icc_right ht.2)))
      have hint_norm :
          ‖∫ u in s..t, propCLM A t u (F u (X u))‖ ≤
            ∫ u in s..t, C * Real.exp (-α * (t - u)) * (η * ‖X u‖) := by
        refine intervalIntegral.norm_integral_le_of_norm_le ht.1
          (Eventually.of_forall fun u hu ↦ ?_) (hcont_int1.intervalIntegrable_of_Icc ht.1)
        have hu_mem : u ∈ Set.Icc s b := ⟨hu.1.le, hu.2.trans ht.2⟩
        have hXu_lt : ‖X u‖ < δ₁ := by
          have := hb_ball u hu_mem
          have : ρ ≤ δ₁ := min_le_right _ _
          linarith
        exact (hdecay (hs.trans hu.1.le) hu.2 _).trans
          (mul_le_mul_of_nonneg_left (hη u (X u) hXu_lt) (by positivity))
      have hXt_norm : ‖X t‖ ≤
          C * Real.exp (-α * (t - s)) * ‖X s‖ +
            ∫ u in s..t, C * Real.exp (-α * (t - u)) * (η * ‖X u‖) := by
        rw [hduh t ht]
        exact (norm_add_le _ _).trans (add_le_add (hdecay hs ht.1 (X s)) hint_norm)
      have hmul := mul_le_mul_of_nonneg_left hXt_norm (Real.exp_pos (α * (t - s))).le
      have hfirst : Real.exp (α * (t - s)) * (C * Real.exp (-α * (t - s)) * ‖X s‖) =
          C * ‖X s‖ := by
        calc Real.exp (α * (t - s)) * (C * Real.exp (-α * (t - s)) * ‖X s‖)
            = C * (Real.exp (α * (t - s)) * Real.exp (-α * (t - s))) * ‖X s‖ := by ring
          _ = C * ‖X s‖ := by
              rw [← Real.exp_add, show α * (t - s) + -α * (t - s) = 0 by ring, Real.exp_zero,
                mul_one]
      rw [mul_add, hfirst, ← intervalIntegral.integral_const_mul] at hmul
      dsimp only [ψ]
      refine hmul.trans (add_le_add_right (intervalIntegral.integral_mono_on ht.1
        ((hcont_int1.const_mul (Real.exp (α * (t - s)))).intervalIntegrable_of_Icc ht.1)
        (((hφ_cont.mono (Set.Icc_subset_Icc_right ht.2)).const_mul
          (C * η)).intervalIntegrable_of_Icc ht.1)
        fun u hu ↦ ?_) _)
      have hre : Real.exp (α * (t - s)) * (C * Real.exp (-α * (t - u)) * (η * ‖X u‖)) =
          (C * η) * φ u := by
        dsimp only [φ]
        calc Real.exp (α * (t - s)) * (C * Real.exp (-α * (t - u)) * (η * ‖X u‖))
            = (C * η) * ((Real.exp (α * (t - s)) * Real.exp (-α * (t - u))) * ‖X u‖) := by ring
          _ = (C * η) * (Real.exp (α * (u - s)) * ‖X u‖) := by
              rw [← Real.exp_add, show α * (t - s) + -α * (t - u) = α * (u - s) by ring]
      exact hre.le
    let g_int : ℝ → ℝ := fun u ↦ (C * η) * φ (projIcc s b hsb u)
    have hg_int_cont : Continuous g_int :=
      continuous_const.mul (hφ_cont.comp_continuous
        (continuous_subtype_val.comp (continuous_projIcc (h := hsb)))
        fun u ↦ (projIcc s b hsb u).2)
    let ψExt : ℝ → ℝ := fun t ↦ C * ‖X s‖ + ∫ u in s..t, g_int u
    have hψ_eq {t : ℝ} (ht : t ∈ Set.Icc s b) : ψ t = ψExt t := by
      dsimp only [ψ, ψExt]; congr 1
      exact intervalIntegral.integral_congr fun u hu ↦ by
        simp [g_int, projIcc_of_mem hsb (uIcc_subset_Icc ⟨le_rfl, hsb⟩ ht hu)]
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := ψExt) (a := s) (b := b)
      (t₀ := s) (δ := C * ‖X s‖) (K := C * η) (ε := 0) ⟨le_rfl, hsb⟩
      (continuous_const.add (intervalIntegral.continuous_primitive
        (fun a c ↦ hg_int_cont.intervalIntegrable a c) s)).continuousOn
      (fun u hu ↦ by
        have hd := (hg_int_cont.integral_hasStrictDerivAt s u).hasDerivAt.const_add (C * ‖X s‖)
        have hval : g_int u = (C * η) * φ u := by
          simp [g_int, projIcc_of_mem hsb (Set.Ioo_subset_Icc_self hu)]
        rw [hval] at hd
        exact hd)
      (by
        simp only [ψExt, intervalIntegral.integral_same, add_zero,
          Real.norm_of_nonneg (mul_nonneg hC_pos.le (norm_nonneg (X s))), le_rfl])
      (fun u hu ↦ by
        rw [add_zero, Real.norm_of_nonneg (mul_nonneg (by positivity)
          (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))]
        have hu_mem : u ∈ Set.Icc s b := Set.Ioo_subset_Icc_self hu
        have hnn : 0 ≤ ψExt u := by
          rw [← hψ_eq hu_mem]
          exact (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)).trans (hφ_le_ψ hu_mem)
        rw [Real.norm_of_nonneg hnn, ← hψ_eq hu_mem]
        exact mul_le_mul_of_nonneg_left (hφ_le_ψ hu_mem) (by positivity))
    intro t ht
    have hgr_t := hgr t ht
    rw [gronwallBound_ε0, ← hψ_eq ht,
      Real.norm_of_nonneg ((mul_nonneg (Real.exp_pos _).le (norm_nonneg _)).trans (hφ_le_ψ ht))]
      at hgr_t
    have hCη : C * η = α / 2 := by dsimp only [η]; field_simp [hC_pos.ne']
    rw [hCη] at hgr_t
    have hphi := (hφ_le_ψ ht).trans hgr_t
    dsimp only [φ] at hphi
    have hmul2 := mul_le_mul_of_nonneg_left hphi (Real.exp_pos (-(α * (t - s)))).le
    rw [abs_of_nonneg (sub_nonneg.2 ht.1), ← mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul, ← mul_assoc, mul_comm (Real.exp (-(α * (t - s)))) (C * ‖X s‖),
      mul_assoc, ← Real.exp_add,
      show -(α * (t - s)) + α / 2 * (t - s) = -(α / 2) * (t - s) by ring] at hmul2
    exact hmul2
  have hexp_bound_Icc {s b : ℝ} (hs : 0 ≤ s) (hsb : s ≤ b) {X : ℝ → EuclideanSpace ℝ (Fin n)}
      (hX : IsNonautSolOn (fun t x ↦ linearField A t x + F t x) X (Set.Icc s b))
      (hXs : ‖X s‖ < δ_basin) :
      ∀ t ∈ Set.Icc s b, ‖X t‖ ≤ C * ‖X s‖ * Real.exp (-(α / 2) * (t - s)) := by
    have hstay : ∀ t ∈ Set.Icc s b, ‖X t‖ ≤ ρ / 2 := by
      intro t₁ ht₁
      by_contra hgt; push Not at hgt
      let S_exit : Set ℝ := {t ∈ Set.Icc s t₁ | ρ / 2 ≤ ‖X t‖}
      have hX_cont : ContinuousOn X (Set.Icc s t₁) :=
        fun u hu ↦ (hX u ⟨hu.1, hu.2.trans ht₁.2⟩).continuousWithinAt.mono
          (Set.Icc_subset_Icc_right ht₁.2)
      have hS_closed : IsClosed S_exit :=
        hX_cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hS_ne : S_exit.Nonempty := ⟨t₁, ⟨ht₁.1, le_rfl⟩, hgt.le⟩
      have hS_bdd : BddBelow S_exit := ⟨s, fun _ hu ↦ hu.1.1⟩
      let tstar := sInf S_exit
      have htstar_mem : tstar ∈ S_exit := hS_closed.csInf_mem hS_ne hS_bdd
      have hb_ball : ∀ u ∈ Set.Icc s tstar, ‖X u‖ ≤ ρ / 2 := by
        intro u hu
        rcases eq_or_lt_of_le hu.2 with rfl | hlt
        · by_cases hus : tstar = s
          · rw [hus]
            have hC_ge : 2 ≤ 2 * C := by linarith
            have hdb_le : δ_basin ≤ ρ / 2 := div_le_div_of_nonneg_left hρ_pos.le zero_lt_two hC_ge
            linarith
          · have hlt_s : s < tstar := lt_of_le_of_ne htstar_mem.1.1 (Ne.symm hus)
            refine ContinuousWithinAt.closure_le (by rwa [closure_Ioo hlt_s.ne])
              ((hX_cont.norm tstar htstar_mem.1).mono
                (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right htstar_mem.1.2)))
              continuousWithinAt_const fun v hv ↦ ?_
            by_contra hge; push Not at hge
            exact notMem_of_lt_csInf hv.2 hS_bdd
              ⟨⟨hv.1.le, hv.2.le.trans htstar_mem.1.2⟩, hge.le⟩
        · by_contra hge; push Not at hge
          exact notMem_of_lt_csInf hlt hS_bdd ⟨⟨hu.1, hu.2.trans htstar_mem.1.2⟩, hge.le⟩
      have hbd := hIcc_bound hs htstar_mem.1.1
        (hX.mono (Set.Icc_subset_Icc_right (htstar_mem.1.2.trans ht₁.2))) hb_ball tstar
        ⟨htstar_mem.1.1, le_rfl⟩
      have hexp_le1 : Real.exp (-(α / 2) * (tstar - s)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [htstar_mem.1.1])
      have hlt_half : C * ‖X s‖ * Real.exp (-(α / 2) * (tstar - s)) < ρ / 2 := by
        calc C * ‖X s‖ * Real.exp (-(α / 2) * (tstar - s))
            ≤ C * ‖X s‖ * 1 := by gcongr
          _ < C * δ_basin := by rw [mul_one]; exact mul_lt_mul_of_pos_left hXs hC_pos
          _ = ρ / 2 := by dsimp only [δ_basin]; field_simp [hC_pos.ne']
      linarith [htstar_mem.2]
    exact hIcc_bound hs hsb hX hstay
  have hex_global {s : ℝ} (hs : 0 ≤ s) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ‖x₀‖ < δ_basin) :
      ∃ X : ℝ → EuclideanSpace ℝ (Fin n),
        IsNonautSolOn (fun t x ↦ linearField A t x + F t x) X (Set.Ici s) ∧ X s = x₀ := by
    have hR_lt : ρ / 2 < r := lt_of_lt_of_le (half_lt_self hρ_pos) (min_le_left r δ₁)
    have hx₀_R : ‖x₀‖ < ρ / 2 := hx₀.trans_le
      (div_le_div_of_nonneg_left hρ_pos.le zero_lt_two (by linarith))
    obtain ⟨X, hX_sol, hX0, _⟩ := exists_global_sol_of_local_lip_and_stay hA hF_cont hF_lip
      (half_pos hρ_pos) hR_lt hx₀_R (fun b hb X hX hXs hle u hu ↦ by
        have hbd := hIcc_bound hs hb hX hle u hu
        have hexp_le1 : Real.exp (-(α / 2) * (u - s)) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [hu.1])
        calc ‖X u‖
            ≤ C * ‖X s‖ * Real.exp (-(α / 2) * (u - s)) := hbd
          _ ≤ C * ‖X s‖ * 1 := by gcongr
          _ < C * δ_basin := by
              rw [mul_one, hXs]; exact mul_lt_mul_of_pos_left hx₀ hC_pos
          _ = ρ / 2 := by dsimp only [δ_basin]; field_simp [hC_pos.ne'])
    exact ⟨X, hX_sol, hX0⟩
  refine ⟨fun ε hε ↦ ?_, δ_basin, hδ_basin, fun s hs x₀ hx₀ ↦ hex_global hs hx₀, fun ε hε ↦ ?_⟩
  · have hstep_eps {s b : ℝ} (hs : 0 ≤ s) (hsb : s ≤ b) {X : ℝ → EuclideanSpace ℝ (Fin n)}
        (hX : IsNonautSolOn (fun t x ↦ linearField A t x + F t x) X (Set.Icc s b))
        (hXs : ‖X s‖ < min δ_basin (ε / C)) {t : ℝ} (ht : t ∈ Set.Icc s b) : ‖X t‖ < ε := by
      have hbd := hexp_bound_Icc hs hsb hX (hXs.trans_le (min_le_left _ _)) t ht
      have hexp_le1 : Real.exp (-(α / 2) * (t - s)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [ht.1])
      calc ‖X t‖
          ≤ C * ‖X s‖ * Real.exp (-(α / 2) * (t - s)) := hbd
        _ ≤ C * ‖X s‖ * 1 := by gcongr
        _ < C * (ε / C) := by
            rw [mul_one]; exact mul_lt_mul_of_pos_left (hXs.trans_le (min_le_right _ _)) hC_pos
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    refine ⟨min δ_basin (ε / C), lt_min hδ_basin (div_pos hε hC_pos),
      fun s hs ↦ ⟨fun x₀ hx₀ ↦ ?_, fun b hsb X hX hXs t ht ↦ hstep_eps hs hsb hX hXs ht⟩⟩
    obtain ⟨X, hX_sol, hX0⟩ := hex_global hs (hx₀.trans_le (min_le_left _ _))
    exact ⟨X, hX_sol, hX0, fun t ht ↦
      hstep_eps hs ht (hX_sol.mono fun _ hu ↦ hu.1) (by rwa [hX0]) ⟨ht, le_rfl⟩⟩
  · let M_log : ℝ := C * δ_basin / ε + 1
    have hM_log : 0 < M_log := by positivity
    let τ : ℝ := max 0 ((2 / α) * Real.log M_log)
    refine ⟨τ, le_max_left _ _, fun s hs b hb X hX hXs t ht ↦ ?_⟩
    have hτ_nn : 0 ≤ τ := le_max_left _ _
    have hts : 0 ≤ t - s := by linarith [ht.1]
    have hbd := hexp_bound_Icc hs (by linarith) hX hXs t ⟨by linarith [ht.1], ht.2⟩
    have hexp_le : Real.exp (-(α / 2) * (t - s)) ≤ M_log⁻¹ := by
      rw [show -(α / 2) * (t - s) = -((α / 2) * (t - s)) by ring, Real.exp_neg,
        inv_le_inv₀ (Real.exp_pos _) hM_log, ← Real.exp_log hM_log, Real.exp_le_exp]
      have hts_ge : (2 / α) * Real.log M_log ≤ t - s := by
        linarith [ht.1, le_max_right (0 : ℝ) ((2 / α) * Real.log M_log)]
      have := mul_le_mul_of_nonneg_left hts_ge (half_pos hα_pos).le
      have hcancel : α / 2 * (2 / α * Real.log M_log) = Real.log M_log := by field_simp [hα_pos.ne']
      linarith
    calc ‖X t‖
        ≤ C * ‖X s‖ * Real.exp (-(α / 2) * (t - s)) := hbd
      _ ≤ C * δ_basin * M_log⁻¹ := by gcongr
      _ < ε := by
          rw [mul_inv_lt_iff₀ hM_log]; dsimp only [M_log]
          nlinarith [div_mul_cancel₀ (C * δ_basin) hε.ne']

/-! ### 3. Instability from an Unstable Floquet Multiplier (Theorem 4.2, Part 2) -/

private lemma exists_upperTriangular_conj :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ),
      ∃ S : Matrix (Fin n) (Fin n) ℂ, IsUnit S ∧
        (∀ i j : Fin n, j < i → (S⁻¹ * M * S) i j = 0) ∧
        (∀ (m : ℕ) (h : n = m + 1) (i : Fin n),
          ‖(S⁻¹ * M * S) i i‖ ≤ ‖(S⁻¹ * M * S) (h ▸ Fin.last m) (h ▸ Fin.last m)‖)
  | 0, _ => ⟨1, isUnit_one, fun i ↦ Fin.elim0 i, fun _ h ↦ Nat.noConfusion h⟩
  | n + 1, M => by
    have hcard : M.charpoly.roots.card = n + 1 := by
      rw [Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits M.charpoly),
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hroots_ne : M.charpoly.roots.toFinset.Nonempty := by
      rw [Multiset.toFinset_nonempty, ← Multiset.card_pos, hcard]
      exact Nat.succ_pos n
    obtain ⟨μ, hμ_mem, hμ_min⟩ :=
      Finset.exists_min_image M.charpoly.roots.toFinset (fun z : ℂ ↦ ‖z‖) hroots_ne
    have hμ : M.charpoly.eval μ = 0 :=
      (Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).1 (Multiset.mem_toFinset.1 hμ_mem)
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2
      ((Matrix.eval_charpoly M μ).symm.trans hμ)
    have heig : M *ᵥ v = μ • v :=
      (sub_eq_zero.1 (by simpa [Matrix.sub_mulVec, Matrix.scalar_apply] using hv0)).symm
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (n + 1), v i₀ ≠ 0 := Function.ne_iff.1 hv_ne
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
    let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun i j ↦ if j = 0 then v i else if i = σ j then 1 else 0
    have hP_unit : IsUnit P := by
      let P' := P.submatrix σ id
      have hP'_lt : ∀ i j : Fin (n + 1), i < j → P' i j = 0 := fun i j hij ↦ by
        simp [P', P, Fin.ne_zero_of_lt hij, σ.injective.ne hij.ne]
      have hP'_det : P'.det = v i₀ := by
        rw [Matrix.det_of_isLowerTriangular P' hP'_lt, Fin.prod_univ_succ]
        have hrest : ∏ x : Fin n, P' x.succ x.succ = 1 :=
          Finset.prod_eq_one fun x _ ↦ by simp [P', P, Fin.succ_ne_zero]
        rw [hrest, mul_one]
        simp [P', P, σ]
      have hperm := Matrix.det_permute σ P
      exact (Matrix.isUnit_iff_isUnit_det P).2 (Ne.isUnit fun h0 ↦
        hi₀ (by
          rw [show P.submatrix σ id = P' from rfl, hP'_det, h0, mul_zero] at hperm
          exact hperm))
    have hP_col0 : P *ᵥ Pi.single 0 1 = v := by ext i; simp [P, Matrix.mulVec_single]
    have hPinv_col0 : (P⁻¹ * M * P) *ᵥ Pi.single 0 1 = μ • Pi.single 0 1 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP_col0, heig, Matrix.mulVec_smul,
        ← hP_col0, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det P).1 hP_unit), Matrix.one_mulVec]
    let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ (P⁻¹ * M * P) i.succ j.succ
    obtain ⟨Q, hQ_unit, hQ_ut, hQ_max⟩ := exists_upperTriangular_conj B
    let R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun i j ↦ Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.cases 0 (fun j' ↦ Q i' j') j) i
    let Rinv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun i j ↦ Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.cases 0 (fun j' ↦ Q⁻¹ i' j') j) i
    have hQ_det : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQ_unit
    have hRRinv : R * Rinv = 1 := by
      ext i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [R, Rinv, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [R, Rinv, Matrix.mul_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero j').symm]
      · simp [R, Rinv, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero]
      · have hmul : (R * Rinv) i'.succ j'.succ = (Q * Q⁻¹) i' j' := by
          simp [R, Rinv, Matrix.mul_apply, Fin.sum_univ_succ]
        rw [hmul, Matrix.mul_nonsing_inv Q hQ_det]
        by_cases hij' : i' = j' <;> simp [Matrix.one_apply, hij']
    have hRinvR : Rinv * R = 1 := by
      ext i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [R, Rinv, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [R, Rinv, Matrix.mul_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero j').symm]
      · simp [R, Rinv, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero]
      · have hmul : (Rinv * R) i'.succ j'.succ = (Q⁻¹ * Q) i' j' := by
          simp [R, Rinv, Matrix.mul_apply, Fin.sum_univ_succ]
        rw [hmul, Matrix.nonsing_inv_mul Q hQ_det]
        by_cases hij' : i' = j' <;> simp [Matrix.one_apply, hij']
    have hPR_unit : IsUnit (P * R) := hP_unit.mul ⟨⟨R, Rinv, hRRinv, hRinvR⟩, rfl⟩
    have hPR_ut : ∀ i j : Fin (n + 1), j < i → ((P * R)⁻¹ * M * (P * R)) i j = 0 := by
      intro i j hij
      rw [Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hRinvR,
        show Rinv * P⁻¹ * M * (P * R) = Rinv * (P⁻¹ * M * P) * R by simp only [Matrix.mul_assoc]]
      revert hij
      refine Fin.cases (fun hij ↦ absurd hij (Fin.not_lt_zero j)) (fun i' ↦ ?_) i
      refine Fin.cases (fun _ ↦ ?_) (fun j' hij ↦ ?_) j
      · have hcol0 : (Rinv * (P⁻¹ * M * P) * R) i'.succ 0 =
            ∑ x : Fin n, Q⁻¹ i' x * ((P⁻¹ * M * P) *ᵥ Pi.single 0 1) x.succ := by
          simp [R, Rinv, Matrix.mul_apply, Matrix.mulVec_single, Fin.sum_univ_succ]
        rw [hcol0, hPinv_col0]
        simp
      · have hblock : (Rinv * (P⁻¹ * M * P) * R) i'.succ j'.succ = (Q⁻¹ * B * Q) i' j' := by
          simp only [Rinv, R, B, Matrix.mul_apply, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero,
            Fin.sum_univ_succ, zero_mul, mul_zero, zero_add]
        rw [hblock, hQ_ut i' j' (Fin.succ_lt_succ_iff.1 hij)]
    have hmax_n : ∀ i : Fin (n + 1),
        ‖((P * R)⁻¹ * M * (P * R)) i i‖ ≤
          ‖((P * R)⁻¹ * M * (P * R)) (Fin.last n) (Fin.last n)‖ := by
      let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (P * R)⁻¹ * M * (P * R)
      have hU00 : U 0 0 = μ := by
        dsimp only [U]
        rw [Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hRinvR,
          show Rinv * P⁻¹ * M * (P * R) = Rinv * (P⁻¹ * M * P) * R by simp only [Matrix.mul_assoc]]
        have h00 : (Rinv * (P⁻¹ * M * P) * R) 0 0 = ((P⁻¹ * M * P) *ᵥ Pi.single 0 1) 0 := by
          simp [R, Rinv, Matrix.mul_apply, Matrix.mulVec_single, Fin.sum_univ_succ]
        rw [h00, hPinv_col0]
        simp
      have hUblock (i' j' : Fin n) : U i'.succ j'.succ = (Q⁻¹ * B * Q) i' j' := by
        dsimp only [U]
        rw [Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hRinvR,
          show Rinv * P⁻¹ * M * (P * R) = Rinv * (P⁻¹ * M * P) * R by simp only [Matrix.mul_assoc]]
        simp only [Rinv, R, B, Matrix.mul_apply, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero,
          Fin.sum_univ_succ, zero_mul, mul_zero, zero_add]
      intro i
      by_cases hn0 : n = 0
      · subst hn0; fin_cases i; exact le_rfl
      · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        have hm1 : n = m' + 1 := hm'
        have hlast_eq : (Fin.last n : Fin (n + 1)) = (hm1.symm ▸ Fin.last m').succ := by
          subst hm1; rfl
        have hU_cp : U.charpoly = M.charpoly := by
          have hdetPR : IsUnit (P * R).det := (Matrix.isUnit_iff_isUnit_det (P * R)).1 hPR_unit
          dsimp only [U]
          rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetPR,
            Matrix.one_mul]
        have hlast_root : M.charpoly.eval (U (Fin.last n) (Fin.last n)) = 0 := by
          rw [← hU_cp, Matrix.eval_charpoly]
          have hsub : ∀ a b : Fin (n + 1), b < a →
              (Matrix.scalar (Fin (n + 1)) (U (Fin.last n) (Fin.last n)) - U) a b = 0 :=
            fun a b hab ↦ by
              simp only [Matrix.sub_apply, Matrix.scalar_apply,
                Matrix.diagonal_apply_ne _ (ne_of_gt hab), zero_sub, neg_eq_zero]
              exact hPR_ut a b hab
          rw [Matrix.det_of_isUpperTriangular hsub, Finset.prod_eq_zero_iff]
          exact ⟨Fin.last n, Finset.mem_univ _, by simp⟩
        change ‖U i i‖ ≤ ‖U (Fin.last n) (Fin.last n)‖
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · rw [hU00]
          exact hμ_min _ (Multiset.mem_toFinset.2
            ((Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).2 hlast_root))
        · rw [hUblock, hlast_eq, hUblock]
          exact hQ_max m' hm1 i'
    refine ⟨P * R, hPR_unit, hPR_ut, fun m hm i ↦ ?_⟩
    obtain rfl : m = n := (Nat.succ_inj.1 hm).symm
    exact hmax_n i

private lemma exists_weighted_unstable_proj {m : ℕ}
    (Mc : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) {lam : ℂ}
    (hlam : Mc.charpoly.eval lam = 0) (hlam_gt : 1 < ‖lam‖) :
    ∃ (Λ Λ_lo c_w δs gap : ℝ) (S U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
      (y₀ : Fin (m + 1) → ℝ)
      (W_pos W_neg : (Fin (m + 1) → ℂ) → ℝ),
      1 < Λ ∧ 1 ≤ Λ_lo ∧ Λ_lo < Λ ∧ 0 < c_w ∧ c_w ≤ 1 ∧ 0 < δs ∧ δs ≤ 1 ∧
      0 < gap ∧ gap ≤ Λ - Λ_lo ∧ gap ≤ Λ - 1 ∧
      IsUnit S.det ∧ U = S⁻¹ * Mc * S ∧
      (∀ v : Fin (m + 1) → ℂ, 0 ≤ W_pos v ∧ 0 ≤ W_neg v) ∧
      (∀ v : Fin (m + 1) → ℂ,
        δs ^ m * ‖v‖ ≤ W_pos v + W_neg v ∧
          W_pos v + W_neg v ≤ ((m + 1 : ℕ) : ℝ) * ‖v‖) ∧
      (∀ v₁ v₂ : Fin (m + 1) → ℂ,
        W_pos (v₁ + v₂) ≤ W_pos v₁ + W_pos v₂ ∧ W_neg (v₁ + v₂) ≤ W_neg v₁ + W_neg v₂) ∧
      (∀ (c : ℝ) (v : Fin (m + 1) → ℂ),
        0 ≤ c → W_pos (c • v) = c * W_pos v ∧ W_neg (c • v) = c * W_neg v) ∧
      (∀ v : Fin (m + 1) → ℂ, W_pos (-v) = W_pos v ∧ W_neg (-v) = W_neg v) ∧
      (∀ v : Fin (m + 1) → ℂ,
        Λ * W_pos v - (c_w * gap / 16) * (W_pos v + W_neg v) ≤ W_pos (U *ᵥ v)) ∧
      (∀ v : Fin (m + 1) → ℂ,
        W_neg (U *ᵥ v) ≤ Λ_lo * W_neg v + (c_w * gap / 16) * (W_pos v + W_neg v)) ∧
      (let z₀ : Fin (m + 1) → ℂ := S⁻¹ *ᵥ fun i ↦ (y₀ i : ℂ)
       0 < W_pos z₀ ∧ c_w * W_neg z₀ ≤ (1 / 2) * W_pos z₀) := by
  obtain ⟨S, hS_unit, hS_ut, hS_max⟩ := exists_upperTriangular_conj Mc
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).1 hS_unit
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := S⁻¹ * Mc * S
  have hU_cp : U.charpoly = Mc.charpoly := by
    dsimp only [U]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv S hS_det, Matrix.one_mul]
  have hlam_U : U.charpoly.eval lam = 0 := hU_cp.symm ▸ hlam
  have hsub_ut : ∀ i j : Fin (m + 1), j < i → (Matrix.scalar (Fin (m + 1)) lam - U) i j = 0 :=
    fun i j hij ↦ by
      simp only [Matrix.sub_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply_ne _ (ne_of_gt hij), zero_sub, neg_eq_zero]
      exact hS_ut i j hij
  rw [Matrix.eval_charpoly, Matrix.det_of_isUpperTriangular hsub_ut, Finset.prod_eq_zero_iff]
    at hlam_U
  obtain ⟨i₀, _, hi₀⟩ := hlam_U
  have hi₀_eq : U i₀ i₀ = lam := by
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq, sub_eq_zero] at hi₀
    exact hi₀.symm
  let istar : Fin (m + 1) := Fin.last m
  let Λ : ℝ := ‖U istar istar‖
  have hdiag_le_Λ (i : Fin (m + 1)) : ‖U i i‖ ≤ Λ := hS_max m rfl i
  have hΛ_gt : 1 < Λ := lt_of_lt_of_le hlam_gt (hi₀_eq ▸ hdiag_le_Λ i₀)
  let I_pos : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ ‖U i i‖ = Λ
  let I_neg : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ ‖U i i‖ < Λ
  have histar_pos : istar ∈ I_pos := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  have hsum_split (f : Fin (m + 1) → ℝ) :
      ∑ i ∈ I_pos, f i + ∑ i ∈ I_neg, f i = ∑ i : Fin (m + 1), f i := by
    have hcompl : I_neg = Finset.univ.filter fun i ↦ ¬ ‖U i i‖ = Λ := by
      ext i
      simp only [I_neg, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ne_of_lt, fun hne ↦ lt_of_le_of_ne (hdiag_le_Λ i) hne⟩
    rw [hcompl]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ ‖U i i‖ = Λ) f
  let Λ_lo : ℝ := Finset.fold max 1 (fun i : Fin (m + 1) ↦ ‖U i i‖) I_neg
  have hΛ_lo_ge1 : 1 ≤ Λ_lo := by
    dsimp only [Λ_lo]
    induction I_neg using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact ih.trans (le_max_right _ _)
  have hΛ_lo_diag {i : Fin (m + 1)} (hi : i ∈ I_neg) : ‖U i i‖ ≤ Λ_lo := by
    dsimp only [Λ_lo]
    have hfold : ∀ (s : Finset (Fin (m + 1))), i ∈ s →
        ‖U i i‖ ≤ Finset.fold max 1 (fun j : Fin (m + 1) ↦ ‖U j j‖) s := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp at hs
      | @insert a t ha ih =>
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.1 hs with rfl | ht
        · exact le_max_left _ _
        · exact (ih ht).trans (le_max_right _ _)
    exact hfold I_neg hi
  have hΛ_lo_lt : Λ_lo < Λ := by
    dsimp only [Λ_lo]
    have hfold : ∀ (s : Finset (Fin (m + 1))), (∀ x ∈ s, ‖U x x‖ < Λ) →
        Finset.fold max 1 (fun j : Fin (m + 1) ↦ ‖U j j‖) s < Λ := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simpa using hΛ_gt
      | @insert a t ha ih =>
        rw [Finset.fold_insert ha]
        exact max_lt (hs a (Finset.mem_insert_self a t))
          (ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx))
    exact hfold I_neg fun x hx ↦ (Finset.mem_filter.1 hx).2
  have hex_col : ∃ j₀ : Fin (m + 1), S⁻¹ istar j₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hmul1 : (S⁻¹ * S) istar istar = 1 := by
      rw [Matrix.nonsing_inv_mul S hS_det, Matrix.one_apply_eq]
    simp only [Matrix.mul_apply, hall, zero_mul, Finset.sum_const_zero] at hmul1
    exact zero_ne_one hmul1
  obtain ⟨j₀, hj₀⟩ := hex_col
  let y₀ : Fin (m + 1) → ℝ := Pi.single j₀ 1
  let z₀ : Fin (m + 1) → ℂ := S⁻¹ *ᵥ fun i ↦ (y₀ i : ℂ)
  have hz₀_istar : z₀ istar = S⁻¹ istar j₀ := by
    have hyC : (fun i ↦ (y₀ i : ℂ)) = Pi.single j₀ (1 : ℂ) := by
      ext i; by_cases hi : i = j₀ <;> simp [y₀, hi]
    simp [z₀, hyC, Matrix.mulVec_single]
  let α₀ : ℝ := ‖z₀ istar‖
  have hα₀_pos : 0 < α₀ := by dsimp only [α₀]; rw [hz₀_istar]; exact norm_pos_iff.2 hj₀
  let c_w : ℝ := min 1 (α₀ / (2 * (∑ i : Fin (m + 1), ‖z₀ i‖ + 1)))
  have hc_w_pos : 0 < c_w := lt_min zero_lt_one (by positivity)
  let Usum : ℝ := ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ‖U i j‖
  let gap : ℝ := min (Λ - Λ_lo) (Λ - 1)
  have hgap_pos : 0 < gap := lt_min (sub_pos.2 hΛ_lo_lt) (sub_pos.2 hΛ_gt)
  let δs : ℝ := min 1 ((c_w * gap) / (16 * (((m + 1 : ℕ) : ℝ) + 1) * (Usum + 1)))
  have hδs_pos : 0 < δs := lt_min zero_lt_one (by positivity)
  have hδs_le1 : δs ≤ 1 := min_le_left _ _
  let W_pos : (Fin (m + 1) → ℂ) → ℝ := fun v ↦ ∑ i ∈ I_pos, δs ^ (m - (i : ℕ)) * ‖v i‖
  let W_neg : (Fin (m + 1) → ℂ) → ℝ := fun v ↦ ∑ i ∈ I_neg, δs ^ (m - (i : ℕ)) * ‖v i‖
  have hW_nonneg (v : Fin (m + 1) → ℂ) : 0 ≤ W_pos v ∧ 0 ≤ W_neg v :=
    ⟨Finset.sum_nonneg fun _ _ ↦ by positivity, Finset.sum_nonneg fun _ _ ↦ by positivity⟩
  have hW_norm (v : Fin (m + 1) → ℂ) :
      δs ^ m * ‖v‖ ≤ W_pos v + W_neg v ∧ W_pos v + W_neg v ≤ ((m + 1 : ℕ) : ℝ) * ‖v‖ := by
    rw [hsum_split]
    refine ⟨?_, ?_⟩
    · obtain ⟨imax, _, himax⟩ :=
        Finset.exists_max_image Finset.univ (fun i : Fin (m + 1) ↦ ‖v i‖)
          ⟨istar, Finset.mem_univ _⟩
      have hv_eq : ‖v‖ = ‖v imax‖ := by
        refine le_antisymm ?_ (norm_le_pi_norm v imax)
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        exact fun i ↦ himax i (Finset.mem_univ _)
      rw [hv_eq]
      have hpow_le : δs ^ m ≤ δs ^ (m - (imax : ℕ)) :=
        pow_le_pow_of_le_one hδs_pos.le hδs_le1 (Nat.sub_le m imax)
      exact (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)).trans
        (Finset.single_le_sum (f := fun i : Fin (m + 1) ↦ δs ^ (m - (i : ℕ)) * ‖v i‖)
          (fun i _ ↦ by positivity) (Finset.mem_univ imax))
    · calc ∑ i : Fin (m + 1), δs ^ (m - (i : ℕ)) * ‖v i‖
          ≤ ∑ _ : Fin (m + 1), ‖v‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hpow1 : δs ^ (m - (i : ℕ)) ≤ 1 := pow_le_one₀ hδs_pos.le hδs_le1
            calc δs ^ (m - (i : ℕ)) * ‖v i‖ ≤ 1 * ‖v‖ :=
                  mul_le_mul hpow1 (norm_le_pi_norm v i) (norm_nonneg _) zero_le_one
              _ = ‖v‖ := one_mul _
        _ = ((m + 1 : ℕ) : ℝ) * ‖v‖ := by simp
  have hoff_step (i : Fin (m + 1)) (v : Fin (m + 1) → ℂ) :
      δs ^ (m - (i : ℕ)) * ∑ j ∈ Finset.univ.erase i, ‖U i j‖ * ‖v j‖ ≤
        δs * Usum * (W_pos v + W_neg v) := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.univ.erase i, δs ^ (m - (i : ℕ)) * (‖U i j‖ * ‖v j‖)
        ≤ ∑ j ∈ Finset.univ.erase i, δs * ‖U i j‖ * (W_pos v + W_neg v) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          by_cases hlt : j < i
          · have hU0 : U i j = 0 := hS_ut i j hlt
            rw [hU0, norm_zero]
            simp
          · have hgt : i < j := lt_of_le_of_ne (not_lt.1 hlt) hne
            have hsub_eq : m - (i : ℕ) = ((j : ℕ) - (i : ℕ)) + (m - (j : ℕ)) := by
              have hj_le : (j : ℕ) ≤ m := Nat.lt_succ_iff.1 j.isLt
              omega
            have hpow_le : δs ^ (m - (i : ℕ)) ≤ δs * δs ^ (m - (j : ℕ)) := by
              rw [hsub_eq, pow_add]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc δs ^ ((j : ℕ) - (i : ℕ)) ≤ δs ^ 1 :=
                    pow_le_pow_of_le_one hδs_pos.le hδs_le1 (by omega)
                _ = δs := pow_one _
            have hterm_le : δs ^ (m - (j : ℕ)) * ‖v j‖ ≤ W_pos v + W_neg v := by
              rw [hsum_split]
              exact Finset.single_le_sum (f := fun k : Fin (m + 1) ↦ δs ^ (m - (k : ℕ)) * ‖v k‖)
                (fun k _ ↦ by positivity) (Finset.mem_univ j)
            calc δs ^ (m - (i : ℕ)) * (‖U i j‖ * ‖v j‖)
                = ‖U i j‖ * (δs ^ (m - (i : ℕ)) * ‖v j‖) := by ring
              _ ≤ ‖U i j‖ * ((δs * δs ^ (m - (j : ℕ))) * ‖v j‖) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)) (norm_nonneg _)
              _ = δs * ‖U i j‖ * (δs ^ (m - (j : ℕ)) * ‖v j‖) := by ring
              _ ≤ δs * ‖U i j‖ * (W_pos v + W_neg v) :=
                  mul_le_mul_of_nonneg_left hterm_le (by positivity)
      _ ≤ ∑ j : Fin (m + 1), δs * ‖U i j‖ * (W_pos v + W_neg v) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ ↦ by positivity)
      _ = δs * (∑ j : Fin (m + 1), ‖U i j‖) * (W_pos v + W_neg v) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ δs * Usum * (W_pos v + W_neg v) := by
          gcongr
          exact Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (Finset.mem_univ i)
  have herr_le : ((m + 1 : ℕ) : ℝ) * δs * Usum ≤ c_w * gap / 16 := by
    have h1 : δs ≤ (c_w * gap) / (16 * (((m + 1 : ℕ) : ℝ) + 1) * (Usum + 1)) := min_le_right _ _
    have hden_pos : 0 < 16 * (((m + 1 : ℕ) : ℝ) + 1) * (Usum + 1) := by positivity
    have h2 : (((m + 1 : ℕ) : ℝ) + 1) * (Usum + 1) * δs ≤ c_w * gap / 16 := by
      have hmul := (le_div_iff₀ hden_pos).1 h1
      linarith
    have hm_le : ((m + 1 : ℕ) : ℝ) * Usum ≤ (((m + 1 : ℕ) : ℝ) + 1) * (Usum + 1) := by
      nlinarith [show (0 : ℝ) ≤ Usum from Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _]
    have h3 : ((m + 1 : ℕ) : ℝ) * δs * Usum ≤ (((m + 1 : ℕ) : ℝ) + 1) * (Usum + 1) * δs := by
      have := mul_le_mul_of_nonneg_right hm_le hδs_pos.le
      linarith
    exact h3.trans h2
  have hW_pos_step (v : Fin (m + 1) → ℂ) :
      Λ * W_pos v - (c_w * gap / 16) * (W_pos v + W_neg v) ≤ W_pos (U *ᵥ v) := by
    have hsum_ge : Λ * W_pos v - ((m + 1 : ℕ) : ℝ) * δs * Usum * (W_pos v + W_neg v) ≤
        W_pos (U *ᵥ v) := by
      have hterm (i : Fin (m + 1)) (hi : i ∈ I_pos) :
          Λ * (δs ^ (m - (i : ℕ)) * ‖v i‖) - δs * Usum * (W_pos v + W_neg v) ≤
            δs ^ (m - (i : ℕ)) * ‖(U *ᵥ v) i‖ := by
        have hsplit : (U *ᵥ v) i = U i i * v i + ∑ j ∈ Finset.univ.erase i, U i j * v j := by
          simp only [Matrix.mulVec, dotProduct]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have htri := norm_sub_norm_le (U i i * v i) (-∑ j ∈ Finset.univ.erase i, U i j * v j)
        rw [sub_neg_eq_add, norm_neg, ← hsplit, norm_mul, (Finset.mem_filter.1 hi).2] at htri
        have hoff1 : ‖∑ j ∈ Finset.univ.erase i, U i j * v j‖ ≤
            ∑ j ∈ Finset.univ.erase i, ‖U i j‖ * ‖v j‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_mul _ _)
        have htri' : Λ * ‖v i‖ - ∑ j ∈ Finset.univ.erase i, ‖U i j‖ * ‖v j‖ ≤ ‖(U *ᵥ v) i‖ := by
          linarith
        have hmul := mul_le_mul_of_nonneg_left htri' (show 0 ≤ δs ^ (m - (i : ℕ)) by positivity)
        rw [mul_sub] at hmul
        have hoff2 := hoff_step i v
        linarith [show δs ^ (m - (i : ℕ)) * (Λ * ‖v i‖) = Λ * (δs ^ (m - (i : ℕ)) * ‖v i‖) by ring]
      calc Λ * W_pos v - ((m + 1 : ℕ) : ℝ) * δs * Usum * (W_pos v + W_neg v)
          ≤ Λ * W_pos v - (I_pos.card : ℝ) * (δs * Usum * (W_pos v + W_neg v)) := by
            have hcard_le : (I_pos.card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
              exact_mod_cast (Finset.card_le_univ I_pos).trans (by simp)
            have := mul_le_mul_of_nonneg_right hcard_le
              (show 0 ≤ δs * Usum * (W_pos v + W_neg v) by positivity)
            linarith
        _ = ∑ i ∈ I_pos,
              (Λ * (δs ^ (m - (i : ℕ)) * ‖v i‖) - δs * Usum * (W_pos v + W_neg v)) := by
            simp [W_pos, Finset.sum_sub_distrib, Finset.mul_sum]
        _ ≤ ∑ i ∈ I_pos, δs ^ (m - (i : ℕ)) * ‖(U *ᵥ v) i‖ :=
            Finset.sum_le_sum hterm
    have hmul_err := mul_le_mul_of_nonneg_right herr_le (add_nonneg (hW_nonneg v).1 (hW_nonneg v).2)
    linarith
  have hW_neg_step (v : Fin (m + 1) → ℂ) :
      W_neg (U *ᵥ v) ≤ Λ_lo * W_neg v + (c_w * gap / 16) * (W_pos v + W_neg v) := by
    have hsum_le : W_neg (U *ᵥ v) ≤
        Λ_lo * W_neg v + ((m + 1 : ℕ) : ℝ) * δs * Usum * (W_pos v + W_neg v) := by
      have hterm (i : Fin (m + 1)) (hi : i ∈ I_neg) :
          δs ^ (m - (i : ℕ)) * ‖(U *ᵥ v) i‖ ≤
            Λ_lo * (δs ^ (m - (i : ℕ)) * ‖v i‖) + δs * Usum * (W_pos v + W_neg v) := by
        have hsplit : (U *ᵥ v) i = U i i * v i + ∑ j ∈ Finset.univ.erase i, U i j * v j := by
          simp only [Matrix.mulVec, dotProduct]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have htri : ‖(U *ᵥ v) i‖ ≤ Λ_lo * ‖v i‖ + ∑ j ∈ Finset.univ.erase i, ‖U i j‖ * ‖v j‖ := by
          rw [hsplit]
          calc ‖U i i * v i + ∑ j ∈ Finset.univ.erase i, U i j * v j‖
              ≤ ‖U i i‖ * ‖v i‖ + ∑ j ∈ Finset.univ.erase i, ‖U i j‖ * ‖v j‖ := by
                rw [← norm_mul]
                exact (norm_add_le _ _).trans (add_le_add_right
                  ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_mul _ _)) _)
            _ ≤ Λ_lo * ‖v i‖ + ∑ j ∈ Finset.univ.erase i, ‖U i j‖ * ‖v j‖ :=
                add_le_add_left (mul_le_mul_of_nonneg_right (hΛ_lo_diag hi) (norm_nonneg _))
                  (∑ j ∈ Finset.univ.erase i, ‖U i j‖ * ‖v j‖)
        have hmul := mul_le_mul_of_nonneg_left htri (show 0 ≤ δs ^ (m - (i : ℕ)) by positivity)
        rw [mul_add] at hmul
        have hoff2 := hoff_step i v
        linarith [show δs ^ (m - (i : ℕ)) * (Λ_lo * ‖v i‖) = Λ_lo * (δs ^ (m - (i : ℕ)) * ‖v i‖) by
          ring]
      calc W_neg (U *ᵥ v)
          ≤ ∑ i ∈ I_neg,
              (Λ_lo * (δs ^ (m - (i : ℕ)) * ‖v i‖) + δs * Usum * (W_pos v + W_neg v)) :=
            Finset.sum_le_sum hterm
        _ = Λ_lo * W_neg v + (I_neg.card : ℝ) * (δs * Usum * (W_pos v + W_neg v)) := by
            simp [W_neg, Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ Λ_lo * W_neg v + ((m + 1 : ℕ) : ℝ) * δs * Usum * (W_pos v + W_neg v) := by
            have hcard_le : (I_neg.card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
              exact_mod_cast (Finset.card_le_univ I_neg).trans (by simp)
            have := mul_le_mul_of_nonneg_right hcard_le
              (show 0 ≤ δs * Usum * (W_pos v + W_neg v) by positivity)
            linarith
    have hmul_err := mul_le_mul_of_nonneg_right herr_le (add_nonneg (hW_nonneg v).1 (hW_nonneg v).2)
    linarith
  have hW_pos_z₀ : α₀ ≤ W_pos z₀ := by
    have h1 : δs ^ (m - (istar : ℕ)) * ‖z₀ istar‖ ≤ W_pos z₀ :=
      Finset.single_le_sum (f := fun i : Fin (m + 1) ↦ δs ^ (m - (i : ℕ)) * ‖z₀ i‖)
        (fun i _ ↦ by positivity) histar_pos
    have hsub0 : m - (istar : ℕ) = 0 := by simp [istar]
    rwa [hsub0, pow_zero, one_mul] at h1
  have hW_neg_z₀ : c_w * W_neg z₀ ≤ (1 / 2) * W_pos z₀ := by
    have hneg_le : W_neg z₀ ≤ ∑ i : Fin (m + 1), ‖z₀ i‖ + 1 := by
      have h1 : W_neg z₀ ≤ W_pos z₀ + W_neg z₀ := by linarith [(hW_nonneg z₀).1]
      rw [hsum_split] at h1
      calc W_neg z₀ ≤ ∑ i : Fin (m + 1), δs ^ (m - (i : ℕ)) * ‖z₀ i‖ := h1
        _ ≤ ∑ i : Fin (m + 1), ‖z₀ i‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hpow1 : δs ^ (m - (i : ℕ)) ≤ 1 := pow_le_one₀ hδs_pos.le hδs_le1
            nlinarith [norm_nonneg (z₀ i)]
        _ ≤ ∑ i : Fin (m + 1), ‖z₀ i‖ + 1 := by linarith
    have hc1 : c_w ≤ α₀ / (2 * (∑ i : Fin (m + 1), ‖z₀ i‖ + 1)) := min_le_right _ _
    have hden_pos : 0 < ∑ i : Fin (m + 1), ‖z₀ i‖ + 1 := by positivity
    calc c_w * W_neg z₀
        ≤ (α₀ / (2 * (∑ i : Fin (m + 1), ‖z₀ i‖ + 1))) * (∑ i : Fin (m + 1), ‖z₀ i‖ + 1) :=
          mul_le_mul hc1 hneg_le (hW_nonneg z₀).2 (by positivity)
      _ = α₀ / 2 := by field_simp [hden_pos.ne']
      _ ≤ (1 / 2) * W_pos z₀ := by linarith
  have hW_add (v₁ v₂ : Fin (m + 1) → ℂ) :
      W_pos (v₁ + v₂) ≤ W_pos v₁ + W_pos v₂ ∧ W_neg (v₁ + v₂) ≤ W_neg v₁ + W_neg v₂ := by
    refine ⟨?_, ?_⟩
    · simp only [W_pos, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        have h := mul_le_mul_of_nonneg_left (norm_add_le (v₁ i) (v₂ i))
          (show 0 ≤ δs ^ (m - (i : ℕ)) by positivity)
        simpa only [Pi.add_apply, mul_add] using h
    · simp only [W_neg, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        have h := mul_le_mul_of_nonneg_left (norm_add_le (v₁ i) (v₂ i))
          (show 0 ≤ δs ^ (m - (i : ℕ)) by positivity)
        simpa only [Pi.add_apply, mul_add] using h
  have hW_smul (c : ℝ) (v : Fin (m + 1) → ℂ) (hc : 0 ≤ c) :
      W_pos (c • v) = c * W_pos v ∧ W_neg (c • v) = c * W_neg v := by
    refine ⟨?_, ?_⟩ <;> {
      simp only [W_pos, W_neg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hc]
      ring }
  have hW_neg_inv (v : Fin (m + 1) → ℂ) : W_pos (-v) = W_pos v ∧ W_neg (-v) = W_neg v :=
    ⟨Finset.sum_congr rfl fun _ _ ↦ by simp, Finset.sum_congr rfl fun _ _ ↦ by simp⟩
  exact ⟨Λ, Λ_lo, c_w, δs, gap, S, U, y₀, W_pos, W_neg, hΛ_gt, hΛ_lo_ge1, hΛ_lo_lt, hc_w_pos,
    min_le_left _ _, hδs_pos, hδs_le1, hgap_pos, min_le_left _ _, min_le_right _ _, hS_det, rfl,
    hW_nonneg, hW_norm, hW_add, hW_smul, hW_neg_inv, hW_pos_step, hW_neg_step,
    hα₀_pos.trans_le hW_pos_z₀, hW_neg_z₀⟩

private lemma one_step_weighted_growth
    {Λ Λ_lo c_w gap wp wp1 wn wn1 : ℝ}
    (_hΛ_gt : 1 < Λ) (_hΛ_lo_ge1 : 1 ≤ Λ_lo) (_hΛ_lo_lt : Λ_lo < Λ)
    (hc_w_pos : 0 < c_w) (hc_w_le1 : c_w ≤ 1)
    (_hgap_pos : 0 < gap) (hgap_lo : gap ≤ Λ - Λ_lo) (_hgap_one : gap ≤ Λ - 1)
    (hwp_nn : 0 ≤ wp) (_hwn_nn : 0 ≤ wn)
    (hcone : c_w * wn ≤ (1 / 2) * wp)
    (hwp1 : Λ * wp - (c_w * gap / 8) * (wp + wn) ≤ wp1)
    (hwn1 : wn1 ≤ Λ_lo * wn + (c_w * gap / 8) * (wp + wn)) :
    c_w * wn1 ≤ (1 / 2) * wp1 ∧ ((Λ + 1) / 2) * wp ≤ wp1 := by
  have htot_le : wp + wn ≤ (2 / c_w) * wp := by
    have hwn_le : wn ≤ (1 / (2 * c_w)) * wp := by
      have h1 : wn ≤ ((1 / 2) * wp) / c_w := (le_div_iff₀ hc_w_pos).2 (by linarith)
      calc wn ≤ ((1 / 2) * wp) / c_w := h1
        _ = (1 / (2 * c_w)) * wp := by ring
    have h12 : 1 + 1 / (2 * c_w) ≤ 2 / c_w := by
      rw [le_div_iff₀ hc_w_pos, add_mul, one_mul, mul_comm (1 / (2 * c_w)) c_w,
        ← mul_div_assoc, mul_one]
      have hhalf : c_w / (2 * c_w) = 1 / 2 := by field_simp [hc_w_pos.ne']
      rw [hhalf]
      linarith
    calc wp + wn ≤ wp + (1 / (2 * c_w)) * wp := by linarith
      _ = (1 + 1 / (2 * c_w)) * wp := by ring
      _ ≤ (2 / c_w) * wp := mul_le_mul_of_nonneg_right h12 hwp_nn
  have herr_le : (c_w * gap / 8) * (wp + wn) ≤ (gap / 4) * wp := by
    calc (c_w * gap / 8) * (wp + wn)
        ≤ (c_w * gap / 8) * ((2 / c_w) * wp) :=
          mul_le_mul_of_nonneg_left htot_le (by positivity)
      _ = (gap / 4) * wp := by field_simp [hc_w_pos.ne']; ring
  have hwp1_ge : (Λ - gap / 4) * wp ≤ wp1 := by linarith
  refine ⟨?_, ?_⟩
  · have hwn1_le : c_w * wn1 ≤ ((Λ_lo + gap / 2) / 2) * wp := by
      have hmul := mul_le_mul_of_nonneg_left hwn1 hc_w_pos.le
      have hcw_err : c_w * ((c_w * gap / 8) * (wp + wn)) ≤ (gap / 4) * wp := by
        nlinarith [mul_le_mul_of_nonneg_right hc_w_le1 (show 0 ≤ (c_w * gap / 8) * (wp + wn) by
          positivity)]
      have hlo_mul : c_w * (Λ_lo * wn) ≤ (Λ_lo / 2) * wp := by
        nlinarith [mul_le_mul_of_nonneg_left hcone (show 0 ≤ Λ_lo by linarith)]
      linarith
    have hmid : (Λ_lo + gap / 2) / 2 ≤ (Λ - gap / 4) / 2 := by linarith
    have := mul_le_mul_of_nonneg_right hmid hwp_nn
    linarith
  · have hmid : (Λ + 1) / 2 ≤ Λ - gap / 4 := by linarith
    have := mul_le_mul_of_nonneg_right hmid hwp_nn
    linarith

private lemma period_step_duhamel_bound {n : ℕ} (hn : 0 < n)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    {T : ℝ} (hT : 0 < T) (hper : Function.Periodic A T)
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_cont : Continuous (Function.uncurry F))
    {r L : ℝ} (hr : 0 < r)
    (hF_lip : ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    (hF_small : ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      ‖x‖ < δ → ‖F t x‖ ≤ ε * ‖x‖)
    {CA CΦ γ δη : ℝ}
    (hCA : ∀ t ∈ Set.Icc 0 T, ‖A t‖ ≤ CA)
    (hCΦ : ∀ s ∈ Set.Icc 0 T, ‖TauCeti.linearPropagator A T s‖ ≤ CΦ)
    (hγ_nn : 0 ≤ γ) (hδη : 0 < δη)
    {S' : Matrix (Fin n) (Fin n) ℂ} (hS'_det : IsUnit S'.det)
    (hF_η : ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      ‖x‖ < δη →
        ‖F t x‖ ≤
          (γ / (T * (Real.sqrt n * max CΦ 0 + 1) *
            Real.exp ((Real.sqrt n * max CA 0 + max L 0) * T) *
            (Real.sqrt n * (‖S'‖ + 1) * (‖S'⁻¹‖ + 1)))) * ‖x‖)
    {X : ℝ → EuclideanSpace ℝ (Fin n)}
    (hX_sol : IsNonautSolOn (fun t x ↦ linearField A t x + F t x) X (Set.Ici 0))
    (hX_ball : ∀ t ≥ 0, ‖X t‖ < r)
    (hX_stay : ∀ t ≥ 0,
      ‖X t‖ < δη / (2 * Real.exp ((Real.sqrt n * max CA 0 + max L 0) * T)))
    (k : ℕ) :
    let Mc : Matrix (Fin n) (Fin n) ℂ := (TauCeti.monodromyOp A T 0).map Complex.ofReal
    let U' : Matrix (Fin n) (Fin n) ℂ := S'⁻¹ * Mc * S'
    let zk : Fin n → ℂ := S'⁻¹ *ᵥ fun i ↦ ((X ((k : ℝ) * T) i : ℝ) : ℂ)
    let zk1 : Fin n → ℂ := S'⁻¹ *ᵥ fun i ↦ ((X (((k + 1 : ℕ) : ℝ) * T) i : ℝ) : ℂ)
    ∃ rz : Fin n → ℂ, zk1 = U' *ᵥ zk + rz ∧ ‖rz‖ ≤ γ * ‖zk‖ := by
  dsimp only
  let M : Matrix (Fin n) (Fin n) ℝ := TauCeti.monodromyOp A T 0
  let Mc : Matrix (Fin n) (Fin n) ℂ := M.map Complex.ofReal
  let U' : Matrix (Fin n) (Fin n) ℂ := S'⁻¹ * Mc * S'
  let Ltot : ℝ := Real.sqrt n * max CA 0 + max L 0
  have hLtot_nn : 0 ≤ Ltot := by positivity
  let C_gron : ℝ := Real.exp (Ltot * T)
  have hC_gron_pos : 0 < C_gron := Real.exp_pos _
  let MΦ : ℝ := Real.sqrt n * max CΦ 0 + 1
  have hMΦ_pos : 0 < MΦ := by positivity
  let C_conv : ℝ := Real.sqrt n * (‖S'‖ + 1) * (‖S'⁻¹‖ + 1)
  have hC_conv_pos : 0 < C_conv := by positivity
  let η_small : ℝ := γ / (T * MΦ * C_gron * C_conv)
  let sk : ℝ := (k : ℝ) * T; let sk1 : ℝ := ((k + 1 : ℕ) : ℝ) * T
  have hsk_le : sk ≤ sk1 := by dsimp only [sk, sk1]; push_cast; linarith
  have hsub_Ici : Set.Icc sk sk1 ⊆ Set.Ici (0 : ℝ) := fun u hu ↦
    (by dsimp only [sk]; positivity : 0 ≤ sk).trans hu.1
  have hX_cont : ContinuousOn X (Set.Icc sk sk1) :=
    fun u hu ↦ (hX_sol u (hsub_Ici hu)).continuousWithinAt.mono hsub_Ici
  have hF_zero (t : ℝ) : F t 0 = 0 := by
    rw [← norm_le_zero_iff]; by_contra hpos; push Not at hpos
    obtain ⟨δ0, hδ0_pos, h0⟩ := hF_small 1 zero_lt_one
    have h1 := h0 t 0 (by simp [hδ0_pos])
    simp only [norm_zero, mul_zero, norm_le_zero_iff] at h1
    rw [h1, norm_zero] at hpos; exact lt_irrefl 0 hpos
  have hper_nat (m : ℕ) (x : ℝ) : A (x + (m : ℝ) * T) = A x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show x + ((m + 1 : ℕ) : ℝ) * T = (x + (m : ℝ) * T) + T by push_cast; ring, hper, ih]
  have hgr_step : ∀ u ∈ Set.Icc sk sk1, ‖X u‖ ≤ C_gron * ‖X sk‖ := by
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := X) (a := sk) (b := sk1)
      (t₀ := sk) (δ := ‖X sk‖) (K := Ltot) (ε := 0) ⟨le_rfl, hsk_le⟩ hX_cont
      (fun u hu ↦ ((hX_sol u (hsub_Ici (Set.Ioo_subset_Icc_self hu))).mono hsub_Ici).hasDerivAt
        (Icc_mem_nhds hu.1 hu.2)) le_rfl (fun u hu ↦ by
        rw [add_zero]
        let u₀ : ℝ := u - sk
        have hu₀_mem : u₀ ∈ Set.Icc 0 T := ⟨sub_nonneg.2 hu.1.le, by
          dsimp only [u₀, sk, sk1] at hu ⊢; push_cast at hu; ring_nf at hu ⊢; linarith [hu.2]⟩
        have hAu : A u = A u₀ := by
          rw [show u = u₀ + (k : ℝ) * T by dsimp only [u₀, sk]; ring]; exact hper_nat k u₀
        have hL_le : Real.sqrt n * ‖A u₀‖ + max L 0 ≤ Ltot :=
          add_le_add_left (mul_le_mul_of_nonneg_left
            ((hCA u₀ hu₀_mem).trans (le_max_left _ _)) (Real.sqrt_nonneg n)) _
        have hXu_mem : X u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r := by
          rw [mem_ball_zero_iff]
          exact hX_ball u (hsub_Ici (Set.Ioo_subset_Icc_self hu))
        have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball 0 r := by
          simpa using hr
        calc ‖linearField A u (X u) + F u (X u)‖
            ≤ ‖linearField A u (X u)‖ + ‖F u (X u) - F u 0‖ := by
              rw [hF_zero, sub_zero]; exact norm_add_le _ _
          _ ≤ Real.sqrt n * ‖A u‖ * ‖X u‖ + max L 0 * ‖X u‖ := by
              rw [linearField_apply]
              refine add_le_add (norm_toLp_mulVec_le (A u) (X u)) ?_
              simpa [sub_zero] using (hF_lip u (X u) hXu_mem 0 h0_mem).trans
                (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
          _ = (Real.sqrt n * ‖A u₀‖ + max L 0) * ‖X u‖ := by rw [hAu]; ring
          _ ≤ Ltot * ‖X u‖ := mul_le_mul_of_nonneg_right hL_le (norm_nonneg _))
    intro u hu
    have h1 := hgr u hu; rw [gronwallBound_ε0] at h1
    calc ‖X u‖ ≤ ‖X sk‖ * Real.exp (Ltot * |u - sk|) := h1
      _ ≤ ‖X sk‖ * Real.exp (Ltot * T) := by
          gcongr; rw [abs_of_nonneg (sub_nonneg.2 hu.1)]
          dsimp only [sk, sk1] at hu; push_cast at hu; ring_nf at hu ⊢; linarith [hu.2]
      _ = C_gron * ‖X sk‖ := by dsimp only [C_gron]; ring
  have hduh := duhamel_on_Icc hA hsk_le (hF_cont.comp_continuousOn (continuousOn_id.prodMk hX_cont))
    hX_cont (fun u hu ↦ (hX_sol u (hsub_Ici hu)).mono hsub_Ici) sk1 ⟨hsk_le, le_rfl⟩
  let Rem : EuclideanSpace ℝ (Fin n) := ∫ u in sk..sk1, propCLM A sk1 u (F u (X u))
  have hRem_norm : ‖Rem‖ ≤ (γ / C_conv) * ‖X sk‖ := by
    have hint : ‖Rem‖ ≤ ∫ u in sk..sk1, MΦ * (η_small * (C_gron * ‖X sk‖)) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hsk_le
        (Eventually.of_forall fun u hu ↦ ?_) intervalIntegrable_const
      let u₀ : ℝ := u - sk
      have hu₀_mem : u₀ ∈ Set.Icc 0 T := ⟨sub_nonneg.2 hu.1.le, by
        dsimp only [u₀, sk, sk1] at hu ⊢; push_cast at hu; ring_nf at hu ⊢; linarith [hu.2]⟩
      have hprop_le : ‖TauCeti.linearPropagator A sk1 u‖ ≤ max CΦ 0 := by
        rw [show sk1 = T + (k : ℝ) * T by dsimp only [sk1]; push_cast; ring,
          show u = u₀ + (k : ℝ) * T by dsimp only [u₀, sk]; ring,
          linearPropagator_shift_nat_mul hA hper T u₀ k]
        exact (hCΦ u₀ hu₀_mem).trans (le_max_left _ _)
      have hXu_lt : ‖X u‖ < δη := by
        have h1 := (hgr_step u ⟨hu.1.le, hu.2⟩).trans_lt
          (mul_lt_mul_of_pos_left (hX_stay sk (by dsimp only [sk]; positivity)) hC_gron_pos)
        have hhalf : C_gron * (δη / (2 * C_gron)) = δη / 2 := by field_simp [hC_gron_pos.ne']
        dsimp only [C_gron, Ltot] at hhalf h1; linarith
      calc ‖propCLM A sk1 u (F u (X u))‖
          ≤ Real.sqrt n * ‖TauCeti.linearPropagator A sk1 u‖ * ‖F u (X u)‖ :=
            norm_propCLM_apply_le A sk1 u _
        _ ≤ MΦ * (η_small * ‖X u‖) := by
            have hM_ge : Real.sqrt n * ‖TauCeti.linearPropagator A sk1 u‖ ≤ MΦ := by
              dsimp only [MΦ]; linarith [mul_le_mul_of_nonneg_left hprop_le (Real.sqrt_nonneg n)]
            exact mul_le_mul hM_ge (hF_η u (X u) hXu_lt) (norm_nonneg _) hMΦ_pos.le
        _ ≤ MΦ * (η_small * (C_gron * ‖X sk‖)) := by gcongr; exact hgr_step u ⟨hu.1.le, hu.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show sk1 - sk = T by dsimp only [sk, sk1]; push_cast; ring] at hint
    refine hint.trans_eq ?_; dsimp only [η_small]
    field_simp [hT.ne', hMΦ_pos.ne', hC_gron_pos.ne', hC_conv_pos.ne']
  have hmon_shift : TauCeti.linearPropagator A sk1 sk = M := by
    rw [show sk1 = (0 + T) + (k : ℝ) * T by dsimp only [sk1]; push_cast; ring,
      show sk = 0 + (k : ℝ) * T by dsimp only [sk]; ring,
      linearPropagator_shift_nat_mul hA hper (0 + T) 0 k, ← TauCeti.monodromyOp_def]
  let zk : Fin n → ℂ := S'⁻¹ *ᵥ fun i ↦ ((X sk i : ℝ) : ℂ)
  let rz : Fin n → ℂ := S'⁻¹ *ᵥ fun i ↦ ((Rem i : ℝ) : ℂ)
  refine ⟨rz, ?_, ?_⟩
  · let xkC : Fin n → ℂ := fun j ↦ ((X sk j : ℝ) : ℂ)
    have hduhC : (fun j ↦ ((X sk1 j : ℝ) : ℂ)) = Mc *ᵥ xkC + fun j ↦ ((Rem j : ℝ) : ℂ) := by
      ext j; have hc := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ (x j : ℂ)) hduh
      simpa [Rem, xkC, Mc, propCLM_apply, hmon_shift, Matrix.mulVec, dotProduct] using hc
    calc S'⁻¹ *ᵥ (fun j ↦ ((X sk1 j : ℝ) : ℂ))
        = S'⁻¹ *ᵥ (Mc *ᵥ xkC + fun j ↦ ((Rem j : ℝ) : ℂ)) := by rw [hduhC]
      _ = S'⁻¹ *ᵥ (Mc *ᵥ xkC) + rz := Matrix.mulVec_add _ _ _
      _ = (S'⁻¹ * Mc) *ᵥ xkC + rz := by rw [Matrix.mulVec_mulVec]
      _ = (S'⁻¹ * Mc) *ᵥ ((S' * S'⁻¹) *ᵥ xkC) + rz := by
          rw [Matrix.mul_nonsing_inv S' hS'_det, Matrix.one_mulVec]
      _ = ((S'⁻¹ * Mc) * (S' * S'⁻¹)) *ᵥ xkC + rz := by rw [Matrix.mulVec_mulVec]
      _ = ((S'⁻¹ * Mc * S') * S'⁻¹) *ᵥ xkC + rz := by simp only [Matrix.mul_assoc]
      _ = (S'⁻¹ * Mc * S') *ᵥ (S'⁻¹ *ᵥ xkC) + rz := by rw [← Matrix.mulVec_mulVec]
      _ = U' *ᵥ zk + rz := rfl
  · have hxk_le : ‖X sk‖ ≤ Real.sqrt n * (‖S'‖ + 1) * ‖zk‖ := by
      have hxkC_eq : (fun j ↦ ((X sk j : ℝ) : ℂ)) = S' *ᵥ zk := by
        dsimp only [zk]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S' hS'_det, Matrix.one_mulVec]
      have hpi_x : ‖(X sk).ofLp‖ ≤ (‖S'‖ + 1) * ‖zk‖ := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
        have hc : ‖(S' *ᵥ zk) i‖ ≤ ‖S'‖ * ‖zk‖ :=
          (norm_le_pi_norm (S' *ᵥ zk) i).trans (Matrix.linfty_opNorm_mulVec S' zk)
        have hi_eq : ‖(X sk).ofLp i‖ = ‖(S' *ᵥ zk) i‖ := by
          simpa [Complex.norm_real] using congrArg norm (congrFun hxkC_eq i)
        rw [hi_eq]; nlinarith [norm_nonneg zk]
      exact (norm_toLp_le (X sk).ofLp).trans
        ((mul_le_mul_of_nonneg_left hpi_x (Real.sqrt_nonneg n)).trans_eq (by ring))
    have hrz_le : ‖rz‖ ≤ (‖S'⁻¹‖ + 1) * ‖Rem‖ := by
      have hpi_r : ‖fun i ↦ ((Rem i : ℝ) : ℂ)‖ ≤ ‖Rem‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg Rem)).2 fun i ↦ by
          simpa [Complex.norm_real] using PiLp.norm_apply_le Rem i
      exact (Matrix.linfty_opNorm_mulVec S'⁻¹ _).trans
        (mul_le_mul (by linarith) hpi_r (norm_nonneg _) (by positivity))
    calc ‖rz‖ ≤ (‖S'⁻¹‖ + 1) * ((γ / C_conv) * (Real.sqrt n * (‖S'‖ + 1) * ‖zk‖)) :=
          hrz_le.trans (mul_le_mul_of_nonneg_left
            (hRem_norm.trans (mul_le_mul_of_nonneg_left hxk_le (by positivity))) (by positivity))
      _ = γ * ‖zk‖ := by
          have hsq_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hn)).ne'
          dsimp only [C_conv]; field_simp [hC_conv_pos.ne', hsq_ne]

/-- **Repaired Theorem 4.2 (Instability from an unstable Floquet multiplier).** If `A` is
continuous and `T`-periodic (`0 < T`) and possesses a Floquet multiplier `λ : ℂ` with `1 < ‖λ‖`,
and `F` is jointly continuous, locally Lipschitz in `X` uniformly in `t` on `Metric.ball 0 r`
(`0 < r`), and satisfies `‖F t x‖ = o(‖x‖)` uniformly in `t`, then the trivial solution `X = 0` of
`X' = A(t)X + F(t, X)` is unstable at `0`. -/
theorem thm4_2_instability_repaired {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    {T : ℝ} (hT : 0 < T) (hper : Function.Periodic A T)
    {lam : ℂ} (hlam : IsFloquetMultiplierN A T lam) (hlam_gt : 1 < ‖lam‖)
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_cont : Continuous (Function.uncurry F))
    {r L : ℝ} (hr : 0 < r)
    (hF_lip : ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    (hF_small : ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      ‖x‖ < δ → ‖F t x‖ ≤ ε * ‖x‖) :
    IsUnstableNonaut (fun t x ↦ linearField A t x + F t x) 0 := by
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst hn
    rw [isFloquetMultiplierN_def, Matrix.charpoly_isEmpty, eval_one] at hlam
    exact one_ne_zero hlam
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  subst hm_eq
  let Mc : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    (TauCeti.monodromyOp A T 0).map Complex.ofReal
  have hlam_Mc : Mc.charpoly.eval lam = 0 := hlam
  obtain ⟨Λ, Λ_lo, c_w, δs, gap, S', U', y₀, W_pos, W_neg, hΛ_gt, hΛ_lo_ge1, hΛ_lo_lt, hc_w_pos,
    hc_w_le1, hδs_pos, hδs_le1, hgap_pos, hgap_lo, hgap_one, hS'_det, hU'_eq, hW_nn, hW_norm,
    hW_add, hW_smul, hW_neg_inv, hW_pos_step, hW_neg_step, hW_pos_z₀, hW_neg_z₀⟩ :=
    exists_weighted_unstable_proj Mc hlam_Mc hlam_gt
  let z₀ : Fin (m + 1) → ℂ := S'⁻¹ *ᵥ fun i ↦ (y₀ i : ℂ)
  obtain ⟨CA, hCA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (hA.continuousOn (s := Set.Icc 0 T))
  obtain ⟨CΦ, hCΦ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (f := fun s : ℝ ↦ TauCeti.linearPropagator A T s)
    (((TauCeti.continuous_linearPropagator hA).comp
      (continuous_const.prodMk continuous_id)).continuousOn)
  let Ltot : ℝ := Real.sqrt (m + 1) * max CA 0 + max L 0
  let C_gron : ℝ := Real.exp (Ltot * T)
  have hC_gron_pos : 0 < C_gron := Real.exp_pos _
  let MΦ : ℝ := Real.sqrt (m + 1) * max CΦ 0 + 1
  have hMΦ_pos : 0 < MΦ := by positivity
  let γ : ℝ := c_w * gap * δs ^ m / (16 * (((m + 1 : ℕ) : ℝ) + 1))
  have hγ_pos : 0 < γ := by positivity
  let C_conv : ℝ := Real.sqrt (m + 1) * (‖S'‖ + 1) * (‖S'⁻¹‖ + 1)
  have hC_conv_pos : 0 < C_conv := by positivity
  let η_small : ℝ := γ / (T * MΦ * C_gron * C_conv)
  obtain ⟨δη, hδη, hF_η⟩ := hF_small η_small (by positivity)
  intro hstab
  let ε : ℝ := min (r / 2) (δη / (2 * C_gron))
  obtain ⟨δ, hδ, hex_glob, _⟩ := hstab ε (lt_min (half_pos hr) (by positivity))
  let scale : ℝ := δ / (2 * (‖(WithLp.toLp 2 y₀ : EuclideanSpace ℝ (Fin (m + 1)))‖ + 1))
  have hscale_pos : 0 < scale := by positivity
  let x_init : EuclideanSpace ℝ (Fin (m + 1)) := scale • WithLp.toLp 2 y₀
  have hx_init_lt : ‖x_init‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg hscale_pos.le]
    have hden_pos : 0 < ‖(WithLp.toLp 2 y₀ : EuclideanSpace ℝ (Fin (m + 1)))‖ + 1 := by
      positivity
    calc scale * ‖(WithLp.toLp 2 y₀ : EuclideanSpace ℝ (Fin (m + 1)))‖
        ≤ scale * (‖(WithLp.toLp 2 y₀ : EuclideanSpace ℝ (Fin (m + 1)))‖ + 1) := by
          gcongr; linarith
      _ = δ / 2 := by dsimp only [scale]; field_simp [hden_pos.ne']
      _ < δ := by linarith
  obtain ⟨X, hX_sol, hX0_eq, hX_stay⟩ := hex_glob x_init hx_init_lt
  have hX_ball : ∀ t ≥ 0, ‖X t‖ < r := fun t ht ↦
    (hX_stay t ht).trans_le ((min_le_left _ _).trans (half_le_self hr.le))
  have hX_stay_η : ∀ t ≥ 0, ‖X t‖ < δη / (2 * C_gron) := fun t ht ↦
    (hX_stay t ht).trans_le (min_le_right _ _)
  let z : ℕ → Fin (m + 1) → ℂ := fun k ↦ S'⁻¹ *ᵥ fun i ↦ ((X ((k : ℝ) * T) i : ℝ) : ℂ)
  let μ : ℝ := (Λ + 1) / 2
  have hμ_gt : 1 < μ := by dsimp only [μ]; linarith
  have hstep_W (k : ℕ) (hcone : c_w * W_neg (z k) ≤ (1 / 2) * W_pos (z k)) :
      c_w * W_neg (z (k + 1)) ≤ (1 / 2) * W_pos (z (k + 1)) ∧
        μ * W_pos (z k) ≤ W_pos (z (k + 1)) := by
    obtain ⟨rz, hz_step, hrz_norm⟩ := period_step_duhamel_bound (Nat.succ_pos m) hA hT hper
      hF_cont hr hF_lip hF_small (by simpa using hCA) (by simpa using hCΦ) hγ_pos.le hδη hS'_det
      (by simpa [Nat.cast_add, Nat.cast_one] using hF_η) hX_sol hX_ball
      (by simpa [Nat.cast_add, Nat.cast_one] using hX_stay_η) k
    have hz_step' : z (k + 1) = U' *ᵥ z k + rz := by simpa [z, hU'_eq, Mc] using hz_step
    have hrz_tot : W_pos rz + W_neg rz ≤ (c_w * gap / 16) * (W_pos (z k) + W_neg (z k)) := by
      have hγ_le : ((m + 1 : ℕ) : ℝ) * γ ≤ (c_w * gap / 16) * δs ^ m := by
        dsimp only [γ]
        have hm1 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by linarith
        calc ((m + 1 : ℕ) : ℝ) * (c_w * gap * δs ^ m / (16 * (((m + 1 : ℕ) : ℝ) + 1)))
            ≤ (((m + 1 : ℕ) : ℝ) + 1) * (c_w * gap * δs ^ m / (16 * (((m + 1 : ℕ) : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_right hm1 (by positivity)
          _ = (c_w * gap / 16) * δs ^ m := by
              have hne : (((m + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
              field_simp [hne]
      calc W_pos rz + W_neg rz ≤ ((m + 1 : ℕ) : ℝ) * ‖rz‖ := (hW_norm rz).2
        _ ≤ ((m + 1 : ℕ) : ℝ) * (γ * ‖z k‖) := mul_le_mul_of_nonneg_left hrz_norm (by positivity)
        _ = (((m + 1 : ℕ) : ℝ) * γ) * ‖z k‖ := by ring
        _ ≤ ((c_w * gap / 16) * δs ^ m) * ‖z k‖ := mul_le_mul_of_nonneg_right hγ_le (norm_nonneg _)
        _ = (c_w * gap / 16) * (δs ^ m * ‖z k‖) := by ring
        _ ≤ (c_w * gap / 16) * (W_pos (z k) + W_neg (z k)) :=
            mul_le_mul_of_nonneg_left (hW_norm (z k)).1 (by positivity)
    have hwp1 : Λ * W_pos (z k) - (c_w * gap / 8) * (W_pos (z k) + W_neg (z k)) ≤
        W_pos (z (k + 1)) := by
      have hadd := (hW_add (z (k + 1)) (-rz)).1
      have heq : z (k + 1) + -rz = U' *ᵥ z k := by rw [hz_step']; ring
      rw [heq, (hW_neg_inv rz).1] at hadd
      have hpos_rz : W_pos rz ≤ (c_w * gap / 16) * (W_pos (z k) + W_neg (z k)) := by
        linarith [(hW_nn rz).2]
      linarith [hW_pos_step (z k)]
    have hwn1 : W_neg (z (k + 1)) ≤
        Λ_lo * W_neg (z k) + (c_w * gap / 8) * (W_pos (z k) + W_neg (z k)) := by
      have hneg_rz : W_neg rz ≤ (c_w * gap / 16) * (W_pos (z k) + W_neg (z k)) := by
        linarith [(hW_nn rz).1]
      have hadd := (hW_add (U' *ᵥ z k) rz).2
      rw [← hz_step'] at hadd
      linarith [hW_neg_step (z k)]
    exact one_step_weighted_growth hΛ_gt hΛ_lo_ge1 hΛ_lo_lt hc_w_pos hc_w_le1 hgap_pos
      hgap_lo hgap_one (hW_nn (z k)).1 (hW_nn (z k)).2 hcone hwp1 hwn1
  have hz_init : z 0 = scale • z₀ := by
    ext i
    have hvec : (fun j : Fin (m + 1) ↦ ((X (0 : ℝ) j : ℝ) : ℂ)) =
        (scale : ℂ) • fun j : Fin (m + 1) ↦ (y₀ j : ℂ) := by
      ext j; simp [hX0_eq, x_init, Complex.ofReal_mul]
    simp only [z, Nat.cast_zero, zero_mul, z₀, hvec, Matrix.mulVec_smul, Pi.smul_apply,
      smul_eq_mul, Complex.real_smul]
  have hW_init : c_w * W_neg (z 0) ≤ (1 / 2) * W_pos (z 0) ∧
      scale * W_pos z₀ ≤ W_pos (z 0) := by
    rw [hz_init, (hW_smul scale z₀ hscale_pos.le).1, (hW_smul scale z₀ hscale_pos.le).2]
    exact ⟨by nlinarith, le_rfl⟩
  have hW_grow (k : ℕ) : c_w * W_neg (z k) ≤ (1 / 2) * W_pos (z k) ∧
      μ ^ k * (scale * W_pos z₀) ≤ W_pos (z k) := by
    induction k with
    | zero => simpa using hW_init
    | succ k ih =>
      obtain ⟨hcone, hstep⟩ := hstep_W k ih.1
      exact ⟨hcone, (show μ ^ (k + 1) * (scale * W_pos z₀) =
        μ * (μ ^ k * (scale * W_pos z₀)) by rw [pow_succ']; ring).symm ▸
          (mul_le_mul_of_nonneg_left ih.2 (by linarith)).trans hstep⟩
  let B_z : ℝ := ((m + 1 : ℕ) : ℝ) * ((‖S'⁻¹‖ + 1) * (ε + 1))
  obtain ⟨K_big, hK_big⟩ := pow_unbounded_of_one_lt ((B_z + 1) / (scale * W_pos z₀) + 1) hμ_gt
  have hzk_le : ‖z K_big‖ ≤ (‖S'⁻¹‖ + 1) * (ε + 1) := by
    have hX_lt : ‖X ((K_big : ℝ) * T)‖ < ε := hX_stay _ (by positivity)
    have hpi_x : ‖fun i ↦ ((X ((K_big : ℝ) * T) i : ℝ) : ℂ)‖ ≤ ε :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ by
        simpa [Complex.norm_real] using
          (PiLp.norm_apply_le (X ((K_big : ℝ) * T)) i).trans hX_lt.le
    calc ‖z K_big‖ ≤ ‖S'⁻¹‖ * ‖fun i ↦ ((X ((K_big : ℝ) * T) i : ℝ) : ℂ)‖ :=
          Matrix.linfty_opNorm_mulVec S'⁻¹ _
      _ ≤ ‖S'⁻¹‖ * ε := mul_le_mul_of_nonneg_left hpi_x (norm_nonneg _)
      _ ≤ (‖S'⁻¹‖ + 1) * (ε + 1) := by nlinarith [norm_nonneg S'⁻¹, show 0 ≤ ε by positivity]
  have hW_le_B : W_pos (z K_big) ≤ B_z :=
    (show W_pos (z K_big) ≤ W_pos (z K_big) + W_neg (z K_big) by
      linarith [(hW_nn (z K_big)).2]).trans ((hW_norm (z K_big)).2.trans
        (mul_le_mul_of_nonneg_left hzk_le (by positivity)))
  have hgrow_K := (hW_grow K_big).2
  have hm_big : B_z < μ ^ K_big * (scale * W_pos z₀) := by
    have h1 : B_z + 1 < μ ^ K_big * (scale * W_pos z₀) :=
      (div_lt_iff₀ (show 0 < scale * W_pos z₀ by positivity)).1 (by linarith)
    linarith
  linarith

end Papers.arxiv_1705_02373
