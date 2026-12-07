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

public import Papers.arxiv_1705_02373.CholeraSystem

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Stability of the Disease-Free Equilibrium in the Periodic Cholera–Phage Model

This module completes the formalization (under standard Lean axioms) of Section 5 of Araujo, Lemos,
Alves, and Pedroso (`arXiv:1705.02373v3`, lines 788–845), proving Lemma 5.1, Theorem 5.2, and an
explicit non-constant positive `2π`-periodic non-vacuity witness.

## Main declarations

* `Papers.arxiv_1705_02373.choleraMax`, `Papers.arxiv_1705_02373.choleraMin`,
  `Papers.arxiv_1705_02373.choleraGreenBound`, `Papers.arxiv_1705_02373.choleraForcingBound`:
  seasonal extrema `A = max_{0 ≤ t ≤ T} d(t)`, `E = max_{0 ≤ t ≤ T} e(t)`,
  `m₁ = min_{0 ≤ t ≤ T} m(t)` (Eqs. (30)–(32)) and Riccati bounds `M, N`.
* `Papers.arxiv_1705_02373.cholera_lemma_5_1`: Lemma 5.1, proving uniform asymptotic stability of
  the `2 × 2` infected–vibrio subsystem Eq. (29) via Proposition 1.2 (`prop1_2_periodic_riccati`),
  Proctor's correspondence (`prop1_1_part3`), and Theorem 4.1(ii) (`thm4_1_part2`).
* `Papers.arxiv_1705_02373.cholera_thm_5_2`: Theorem 5.2, establishing uniform asymptotic stability
  (including forward global continuation and finite-horizon bounds) of the translated system
  Eq. (26) at `0` and of the original cholera–phage system Eq. (25) at `E₀ = (H, 0, 0, 0)`.
* `Papers.arxiv_1705_02373.cholera_nonvacuity_witness`: explicit non-constant positive
  `2π`-periodic seasonal parameter witness jointly satisfying all hypotheses of Lemma 5.1 and
  Theorem 5.2.

## Source correspondence

- Specification file: `arXiv:1705.02373v3` (`main.tex`, Section 5, lines 788–845).
- Parameter bounds (Eqs. (30)–(34)): `choleraMax`, `choleraMin`, `choleraGreenBound`,
  `choleraForcingBound`.
- Lemma 5.1: `cholera_lemma_5_1`.
- Theorem 5.2: `cholera_thm_5_2`.

## Formalization notes

None.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Polynomial Real Set Topology
open scoped Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_1705_02373

/-! ### 1. Seasonal Bounds, Lemma 5.1, and Theorem 5.2 -/

/-- Maximum value `max_{0 ≤ t ≤ T} f(t)` of a coefficient function on `[0, T]`. -/
noncomputable def choleraMax (f : ℝ → ℝ) (T : ℝ) : ℝ := sSup (f '' Set.Icc 0 T)

/-- Unfolded supremum formula for `choleraMax`. -/
theorem choleraMax_def (f : ℝ → ℝ) (T : ℝ) : choleraMax f T = sSup (f '' Set.Icc 0 T) := by rfl

/-- Minimum value `min_{0 ≤ t ≤ T} f(t)` of a coefficient function on `[0, T]`. -/
noncomputable def choleraMin (f : ℝ → ℝ) (T : ℝ) : ℝ := sInf (f '' Set.Icc 0 T)

/-- Unfolded infimum formula for `choleraMin`. -/
theorem choleraMin_def (f : ℝ → ℝ) (T : ℝ) : choleraMin f T = sInf (f '' Set.Icc 0 T) := by rfl

/-- Periodic Green's bound `M` for the associated Riccati equation of Eq. (29). -/
noncomputable def choleraGreenBound (r : ℝ) (m : ℝ → ℝ) (T : ℝ) : ℝ :=
  periodicGreenBound (assocRiccatiB (fun _ ↦ -r) (fun t ↦ -m t)) T

/-- Unfolded definition of `choleraGreenBound`. -/
theorem choleraGreenBound_def (r : ℝ) (m : ℝ → ℝ) (T : ℝ) :
    choleraGreenBound r m T =
      periodicGreenBound (assocRiccatiB (fun _ ↦ -r) (fun t ↦ -m t)) T := by rfl

/-- Periodic forcing bound `N` for the associated Riccati equation of Eq. (29). -/
noncomputable def choleraForcingBound (H r K : ℝ) (d m : ℝ → ℝ) (T : ℝ) : ℝ :=
  periodicForcingBound (assocRiccatiB (fun _ ↦ -r) (fun t ↦ -m t))
    (assocRiccatiC (fun t ↦ d t * H / K)) T

/-- Unfolded definition of `choleraForcingBound`. -/
theorem choleraForcingBound_def (H r K : ℝ) (d m : ℝ → ℝ) (T : ℝ) :
    choleraForcingBound H r K d m T =
      periodicForcingBound (assocRiccatiB (fun _ ↦ -r) (fun t ↦ -m t))
        (assocRiccatiC (fun t ↦ d t * H / K)) T := by rfl

private lemma le_choleraMax_of_mem {f : ℝ → ℝ} (hf : Continuous f) {T t : ℝ}
    (ht : t ∈ Set.Icc 0 T) : f t ≤ choleraMax f T :=
  le_csSup ((isCompact_Icc (a := (0 : ℝ)) (b := T)).image hf).bddAbove ⟨t, ht, rfl⟩

private lemma choleraMin_le_of_mem {f : ℝ → ℝ} (hf : Continuous f) {T t : ℝ}
    (ht : t ∈ Set.Icc 0 T) : choleraMin f T ≤ f t :=
  csInf_le ((isCompact_Icc (a := (0 : ℝ)) (b := T)).image hf).bddBelow ⟨t, ht, rfl⟩

/-- **Lemma 5.1**: for continuous, `T`-periodic seasonal parameters `d, e, m`
(`0 < T`, `0 < H`, `0 < K`, `0 < r`, with `d, e > 0`, and `m > 0` implied automatically by
Eq. (33)) satisfying Eq. (33), Eq. (34), and
`r ≠ (1 / T) * ∫_0^T m(t) dt`, the trivial solution of the `2 × 2` infected–vibrio subsystem
Eq. (29) is uniformly asymptotically stable on `[0, ∞)`. -/
theorem cholera_lemma_5_1 {H r K T : ℝ} {d e m : ℝ → ℝ}
    (hT : 0 < T) (hH : 0 < H) (hK : 0 < K) (hr : 0 < r)
    (hd_cont : Continuous d) (he_cont : Continuous e) (hm_cont : Continuous m)
    (hd_per : Function.Periodic d T) (he_per : Function.Periodic e T)
    (hm_per : Function.Periodic m T)
    (hd_pos : ∀ t : ℝ, 0 < d t) (he_pos : ∀ t : ℝ, 0 < e t)
    (h_cond1 : 2 * choleraMax e T * choleraGreenBound r m T * choleraMax d T * T * (H / K) <
      min (choleraMin m T) r)
    (h_cond2 : ∫ t in (0 : ℝ)..T, e t ≤
      1 / (4 * choleraGreenBound r m T * choleraForcingBound H r K d m T))
    (h_mean : r ≠ (1 / T) * ∫ t in (0 : ℝ)..T, m t) :
    IsUniformlyAsymptoticallyStableNonaut (linearField (choleraSubsystemMatrix H r K d e m)) 0 := by
  let p₁₁ : ℝ → ℝ := fun _ ↦ -r
  let p₁₂ : ℝ → ℝ := fun t ↦ d t * H / K
  let p₂₁ : ℝ → ℝ := e
  let p₂₂ : ℝ → ℝ := fun t ↦ -m t
  have hp₁₂_cont : Continuous p₁₂ := (hd_cont.mul continuous_const).div_const K
  have hp₁₂_per : Function.Periodic p₁₂ T := fun t ↦ by simp [p₁₂, hd_per t]
  let b : ℝ → ℝ := assocRiccatiB p₁₁ p₂₂
  let c : ℝ → ℝ := assocRiccatiC p₁₂
  let M : ℝ := periodicGreenBound b T
  let N : ℝ := periodicForcingBound b c T
  have hb_cont : Continuous b := continuous_const.sub hm_cont.neg
  have hb_per : Function.Periodic b T := fun t ↦ by simp [b, assocRiccatiB_def, p₁₁, p₂₂, hm_per t]
  have hb_int : ∫ t in (0 : ℝ)..T, b t ≠ 0 := by
    have hsub := intervalIntegral.integral_sub
      (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := T) (c := -r))
      (hm_cont.neg.intervalIntegrable (0 : ℝ) T)
    have heq : ∫ t in (0 : ℝ)..T, b t = -(T * r) + ∫ t in (0 : ℝ)..T, m t := by
      simpa [b, assocRiccatiB_def, p₁₁, p₂₂, intervalIntegral.integral_neg, sub_neg_eq_add]
        using hsub
    rw [heq]; intro h0; apply h_mean
    have hm_eq : ∫ t in (0 : ℝ)..T, m t = T * r := by linarith
    rw [hm_eq]; field_simp [hT.ne']
  have h_small : ∫ ξ in (0 : ℝ)..T, |assocRiccatiA p₂₁ ξ| ≤ 1 / (4 * M * N) := by
    have heq : ∫ ξ in (0 : ℝ)..T, |assocRiccatiA p₂₁ ξ| = ∫ t in (0 : ℝ)..T, e t :=
      intervalIntegral.integral_congr fun t _ ↦ by
        change |-p₂₁ t| = e t; rw [abs_neg, abs_of_pos (he_pos t)]
    simpa only [heq, M, N, choleraGreenBound_def, choleraForcingBound_def] using h_cond2
  obtain ⟨σ, hσ_sol, hσ_per, hσ_bd⟩ := prop1_2_periodic_riccati hT
    he_cont.neg hb_cont hp₁₂_cont (fun t ↦ by simp [he_per t])
    hb_per hp₁₂_per hb_int h_small
  have hσ_cont : Continuous σ := hσ_sol.continuous
  let lam₁ : ℝ := Real.exp (∫ t in (0 : ℝ)..T, (p₂₂ t + p₂₁ t * σ t))
  let lam₂ : ℝ := Real.exp (∫ t in (0 : ℝ)..T, (p₁₁ t - p₂₁ t * σ t))
  have hmult1 : IsFloquetMultiplier p₁₁ p₁₂ p₂₁ p₂₂ T (lam₁ : ℂ) := by
    have hp3 := (prop1_1_part3 continuous_const hp₁₂_cont he_cont hm_cont.neg hT zero_lt_one
      he_per (fun t ↦ by change -m (t + T) = -m t; rw [hm_per t])
      hσ_sol (by simpa using hσ_per)).2
    rw [Nat.cast_one, one_mul, mul_inv_cancel_left₀ hT.ne'] at hp3
    change IsFloquetMultiplier p₁₁ p₁₂ p₂₁ p₂₂ T
      (Real.exp (∫ s in (0 : ℝ)..T, (p₂₁ s * σ s + p₂₂ s))) at hp3
    have hexp_eq : Real.exp (∫ s in (0 : ℝ)..T, (p₂₁ s * σ s + p₂₂ s)) = lam₁ := by
      simp only [lam₁]; congr 1; exact intervalIntegral.integral_congr fun s _ ↦ add_comm _ _
    rwa [hexp_eq] at hp3
  have hpoly : (Polynomial.X - Polynomial.C (lam₁ : ℂ)) *
      (Polynomial.X - Polynomial.C (lam₂ : ℂ)) =
      ((TauCeti.monodromyOp (choleraSubsystemMatrix H r K d e m) T 0).map
        Complex.ofReal).charpoly := by
    let P := planarMatrix p₁₁ p₁₂ p₂₁ p₂₂
    have hP_cont : Continuous P :=
      continuous_planarMatrix continuous_const hp₁₂_cont he_cont hm_cont.neg
    have hP_per : Function.Periodic P T := periodic_planarMatrix (fun _ ↦ rfl) hp₁₂_per he_per
      (fun t ↦ by change -m (t + T) = -m t; rw [hm_per t])
    let tr : ℂ := ((TauCeti.monodromyOp P T 0).map Complex.ofReal).trace
    let det : ℂ := ((TauCeti.monodromyOp P T 0).map Complex.ofReal).det
    have heval1 : (lam₁ : ℂ) ^ 2 - tr * (lam₁ : ℂ) + det = 0 := by
      have h := isFloquetMultiplier_iff.mp hmult1
      rw [Matrix.charpoly_fin_two] at h; simpa [tr, det] using h
    have hprod_real : lam₁ * lam₂ = Real.exp (∫ t in (0 : ℝ)..T, (p₁₁ t + p₂₂ t)) := by
      simp only [lam₁, lam₂, ← Real.exp_add]; congr 1
      have hadd := intervalIntegral.integral_add
        (f := fun t ↦ p₂₂ t + p₂₁ t * σ t) (g := fun t ↦ p₁₁ t - p₂₁ t * σ t)
        ((hm_cont.neg.add (he_cont.mul hσ_cont)).intervalIntegrable (0 : ℝ) T)
        ((continuous_const.sub (he_cont.mul hσ_cont)).intervalIntegrable (μ := volume) (0 : ℝ) T)
      rw [← hadd]; exact intervalIntegral.integral_congr fun t _ ↦ by ring
    have hdet_eq : det = (lam₁ : ℂ) * (lam₂ : ℂ) := by
      have hdet_map : det = Complex.ofReal (TauCeti.monodromyOp P T 0).det := by
        simp [det, Matrix.det_fin_two]
      rw [hdet_map, TauCeti.det_monodromyOp_eq_exp_integral_trace hP_cont hP_per 0]
      simp only [P, trace_planarMatrix]
      rw [← Complex.ofReal_mul, hprod_real]
    have htr_eq : tr = (lam₁ : ℂ) + (lam₂ : ℂ) := by
      have hdiff : ((lam₁ : ℂ) + (lam₂ : ℂ) - tr) * (lam₁ : ℂ) = 0 := by
        linear_combination heval1 - hdet_eq
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right
        (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)))).symm
    have hsub_eq : choleraSubsystemMatrix H r K d e m = P :=
      funext fun t ↦ choleraSubsystemMatrix_def H r K d e m t
    rw [hsub_eq]
    change (Polynomial.X - Polynomial.C (lam₁ : ℂ)) * (Polynomial.X - Polynomial.C (lam₂ : ℂ)) =
      ((TauCeti.monodromyOp P T 0).map Complex.ofReal).charpoly
    rw [Matrix.charpoly_fin_two]
    change (Polynomial.X - Polynomial.C (lam₁ : ℂ)) * (Polynomial.X - Polynomial.C (lam₂ : ℂ)) =
      Polynomial.X ^ 2 - Polynomial.C tr * Polynomial.X + Polynomial.C det
    rw [htr_eq, hdet_eq, map_add, map_mul]; ring
  have hM_nn : 0 ≤ M := (periodicGreenBound_pos hb_cont hT hb_int).le
  have hN_le : N ≤ M * choleraMax d T * T * (H / K) := by
    have hint_c : ∫ s in (0 : ℝ)..T, |c s| ≤ choleraMax d T * T * (H / K) := by
      calc ∫ s in (0 : ℝ)..T, |c s|
          ≤ ∫ _ in (0 : ℝ)..T, choleraMax d T * (H / K) := by
            refine intervalIntegral.integral_mono_on hT.le
              (hp₁₂_cont.abs.intervalIntegrable (0 : ℝ) T) intervalIntegrable_const fun s hs ↦ ?_
            have hcs : 0 ≤ c s := div_nonneg (mul_nonneg (hd_pos s).le hH.le) hK.le
            rw [abs_of_nonneg hcs]
            change d s * H / K ≤ choleraMax d T * (H / K)
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_right (le_choleraMax_of_mem hd_cont hs) (by positivity)
        _ = choleraMax d T * T * (H / K) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
    calc N ≤ M * ∫ s in (0 : ℝ)..T, |c s| := periodicForcingBound_le hb_cont hp₁₂_cont hT.le
      _ ≤ M * (choleraMax d T * T * (H / K)) := mul_le_mul_of_nonneg_left hint_c hM_nn
      _ = M * choleraMax d T * T * (H / K) := by ring
  let Bbound : ℝ := 2 * choleraMax e T * M * choleraMax d T * T * (H / K)
  have hBbound_lt_m1 : Bbound < choleraMin m T :=
    lt_of_lt_of_le (by simpa [Bbound, M, choleraGreenBound_def] using h_cond1) (min_le_left _ _)
  have hBbound_lt_r : Bbound < r :=
    lt_of_lt_of_le (by simpa [Bbound, M, choleraGreenBound_def] using h_cond1) (min_le_right _ _)
  have hprod_bd : ∀ t ∈ Set.Icc (0 : ℝ) T, |e t * σ t| ≤ Bbound := fun t ht ↦ by
    have hσ_le : |σ t| ≤ 2 * M * choleraMax d T * T * (H / K) := by
      calc |σ t| ≤ |σ t - periodicForcingSol b c T t| + |periodicForcingSol b c T t| := by
            simpa [sub_add_cancel] using abs_add_le (σ t - periodicForcingSol b c T t)
              (periodicForcingSol b c T t)
        _ ≤ N + N := add_le_add (hσ_bd t ht)
            (abs_periodicForcingSol_le_periodicForcingBound hb_cont hp₁₂_cont hT.le ht)
        _ = 2 * N := by ring
        _ ≤ 2 * (M * choleraMax d T * T * (H / K)) := mul_le_mul_of_nonneg_left hN_le (by norm_num)
        _ = 2 * M * choleraMax d T * T * (H / K) := by ring
    have hA_nn : 0 ≤ choleraMax d T :=
      (hd_pos 0).le.trans (le_choleraMax_of_mem hd_cont (left_mem_Icc.mpr hT.le))
    have hE_nn : 0 ≤ choleraMax e T :=
      (he_pos 0).le.trans (le_choleraMax_of_mem he_cont (left_mem_Icc.mpr hT.le))
    rw [abs_mul, abs_of_pos (he_pos t)]
    calc e t * |σ t| ≤ choleraMax e T * (2 * M * choleraMax d T * T * (H / K)) :=
          mul_le_mul (le_choleraMax_of_mem he_cont ht) hσ_le (abs_nonneg _) hE_nn
      _ = Bbound := by dsimp only [Bbound]; ring
  have hI1_neg : ∫ t in (0 : ℝ)..T, (p₂₂ t + p₂₁ t * σ t) < 0 := by
    let δm : ℝ := choleraMin m T - Bbound
    have hδm : 0 < δm := sub_pos.mpr hBbound_lt_m1
    have hint := intervalIntegral.integral_mono_on hT.le
      ((hm_cont.neg.add (he_cont.mul hσ_cont)).intervalIntegrable (0 : ℝ) T)
      (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := T) (c := -δm)) fun t ht ↦ by
        have hm1 := choleraMin_le_of_mem hm_cont ht
        have hprod := (abs_le.mp (hprod_bd t ht)).2
        change -m t + e t * σ t ≤ -δm; dsimp only [δm]; linarith
    change ∫ u in (0 : ℝ)..T, (p₂₂ u + p₂₁ u * σ u) ≤ ∫ u in (0 : ℝ)..T, -δm at hint
    have hc_neg : ∫ _ in (0 : ℝ)..T, (-δm : ℝ) = T * (-δm) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    linarith [mul_neg_of_pos_of_neg hT (neg_lt_zero.mpr hδm)]
  have hI2_neg : ∫ t in (0 : ℝ)..T, (p₁₁ t - p₂₁ t * σ t) < 0 := by
    let δr : ℝ := r - Bbound
    have hδr : 0 < δr := sub_pos.mpr hBbound_lt_r
    have hint := intervalIntegral.integral_mono_on hT.le
      ((continuous_const.sub (he_cont.mul hσ_cont)).intervalIntegrable (μ := volume) (0 : ℝ) T)
      (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := T) (c := -δr)) fun t ht ↦ by
        have hprod := (abs_le.mp (hprod_bd t ht)).1
        change -r - e t * σ t ≤ -δr; dsimp only [δr]; linarith
    change ∫ u in (0 : ℝ)..T, (p₁₁ u - p₂₁ u * σ u) ≤ ∫ u in (0 : ℝ)..T, -δr at hint
    have hc_neg : ∫ _ in (0 : ℝ)..T, (-δr : ℝ) = T * (-δr) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    linarith [mul_neg_of_pos_of_neg hT (neg_lt_zero.mpr hδr)]
  refine (thm4_1_part2 (continuous_choleraSubsystemMatrix hd_cont he_cont hm_cont) hT
    (periodic_choleraSubsystemMatrix hd_per he_per hm_per)).mpr fun lam hlam ↦ ?_
  rw [isFloquetMultiplierN_iff, ← hpoly, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C,
    mul_eq_zero, sub_eq_zero, sub_eq_zero] at hlam
  rcases hlam with rfl | rfl
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr hI1_neg
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr hI2_neg

/-- **Theorem 5.2**: under Eqs. (33)–(34) and `r ≠ (1 / T) * ∫_0^T m(t) dt` for positive biological
constants `H, n, r, ν, K, Ktilde > 0` and continuous `T`-periodic seasonal rates `d, e, m`
(`d, e > 0`, with `m > 0` implied by Eq. (33)), the trivial solution `(0, 0, 0, 0)` of the
translated system Eq. (26) is uniformly asymptotically stable on `[0, ∞)` and the disease-free
equilibrium `E₀ = (H, 0, 0, 0)` of Eq. (25) is uniformly asymptotically stable on `[0, ∞)`
(including forward global continuation from small initial data near `E₀` and finite-horizon
stability and uniform attractivity bounds on `[s, b]`). -/
theorem cholera_thm_5_2 {H n r ν K Ktilde δ κ ξ T : ℝ} {d e m : ℝ → ℝ}
    (hT : 0 < T) (hH : 0 < H) (hn : 0 < n) (hr : 0 < r) (hν : 0 < ν)
    (hK : 0 < K) (hKtilde : 0 < Ktilde)
    (hd_cont : Continuous d) (he_cont : Continuous e) (hm_cont : Continuous m)
    (hd_per : Function.Periodic d T) (he_per : Function.Periodic e T)
    (hm_per : Function.Periodic m T)
    (hd_pos : ∀ t : ℝ, 0 < d t) (he_pos : ∀ t : ℝ, 0 < e t)
    (h_cond1 : 2 * choleraMax e T * choleraGreenBound r m T * choleraMax d T * T * (H / K) <
      min (choleraMin m T) r)
    (h_cond2 : ∫ t in (0 : ℝ)..T, e t ≤
      1 / (4 * choleraGreenBound r m T * choleraForcingBound H r K d m T))
    (h_mean : r ≠ (1 / T) * ∫ t in (0 : ℝ)..T, m t) :
    IsUniformlyAsymptoticallyStableNonaut
      (choleraTranslatedField H n r ν K Ktilde δ κ d e m ξ) 0 ∧
    (∀ ε > 0, ∃ ρ > 0, ∀ s ≥ 0,
      (∀ X₀ : EuclideanSpace ℝ (Fin 4), ‖X₀ - choleraDFE H‖ < ρ →
        ∃ X : ℝ → EuclideanSpace ℝ (Fin 4),
          IsNonautSolOn (choleraField H n r ν K Ktilde δ κ ξ d e m) X (Set.Ici s) ∧
            X s = X₀ ∧ ∀ t ≥ s, ‖X t - choleraDFE H‖ < ε) ∧
      (∀ b ≥ s, ∀ X : ℝ → EuclideanSpace ℝ (Fin 4),
        IsNonautSolOn (choleraField H n r ν K Ktilde δ κ ξ d e m) X (Set.Icc s b) →
          ‖X s - choleraDFE H‖ < ρ → ∀ t ∈ Set.Icc s b, ‖X t - choleraDFE H‖ < ε)) ∧
    (∃ ρ₀ > 0,
      (∀ s ≥ 0, ∀ X₀ : EuclideanSpace ℝ (Fin 4), ‖X₀ - choleraDFE H‖ < ρ₀ →
        ∃ X : ℝ → EuclideanSpace ℝ (Fin 4),
          IsNonautSolOn (choleraField H n r ν K Ktilde δ κ ξ d e m) X (Set.Ici s) ∧ X s = X₀) ∧
      ∀ ε > 0, ∃ τ ≥ 0, ∀ s ≥ 0, ∀ b ≥ s + τ, ∀ X : ℝ → EuclideanSpace ℝ (Fin 4),
        IsNonautSolOn (choleraField H n r ν K Ktilde δ κ ξ d e m) X (Set.Icc s b) →
          ‖X s - choleraDFE H‖ < ρ₀ → ∀ t ∈ Set.Icc (s + τ) b, ‖X t - choleraDFE H‖ < ε) := by
  have huas_trans := cholera_uas_of_subsystem_uas (δ := δ) (κ := κ) (ξ := ξ)
    hT hH hn hν hK hKtilde hd_cont he_cont hm_cont hd_per he_per hm_per
    (cholera_lemma_5_1 hT hH hK hr hd_cont he_cont hm_cont hd_per he_per hm_per
      hd_pos he_pos h_cond1 h_cond2 h_mean)
  refine ⟨huas_trans, fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨ρ, hρ, hstab⟩ := huas_trans.1 ε hε
    refine ⟨ρ, hρ, fun s hs ↦ ⟨fun X₀ hX₀ ↦ ?_, fun b hsb X hX hXs t ht ↦ ?_⟩⟩
    · rw [← norm_choleraTranslate_eq_norm_sub_dfe] at hX₀
      obtain ⟨Y, hY_sol, hYs, hY_lt⟩ := (hstab s hs).1 (choleraTranslate H X₀) hX₀
      refine ⟨fun u ↦ choleraTranslate H (Y u),
        isNonautSolOn_choleraField_iff_translated.mpr
          (by simpa [choleraTranslate_invol] using hY_sol),
        by simp [hYs], fun t ht ↦ ?_⟩
      rw [← norm_choleraTranslate_eq_norm_sub_dfe, choleraTranslate_invol]
      exact hY_lt t ht
    · rw [← norm_choleraTranslate_eq_norm_sub_dfe] at hXs ⊢
      exact (hstab s hs).2 b hsb (fun u ↦ choleraTranslate H (X u))
        (isNonautSolOn_choleraField_iff_translated.mp hX) hXs t ht
  · obtain ⟨ρ₀, hρ₀, hglob, hattr⟩ := huas_trans.2
    refine ⟨ρ₀, hρ₀, fun s hs X₀ hX₀ ↦ ?_, fun ε hε ↦ ?_⟩
    · rw [← norm_choleraTranslate_eq_norm_sub_dfe] at hX₀
      obtain ⟨Y, hY_sol, hYs⟩ := hglob s hs (choleraTranslate H X₀) hX₀
      exact ⟨fun u ↦ choleraTranslate H (Y u),
        isNonautSolOn_choleraField_iff_translated.mpr
          (by simpa [choleraTranslate_invol] using hY_sol),
        by simp [hYs]⟩
    · obtain ⟨τ, hτ, hlag⟩ := hattr ε hε
      refine ⟨τ, hτ, fun s hs b hb X hX hXs t ht ↦ ?_⟩
      rw [← norm_choleraTranslate_eq_norm_sub_dfe] at hXs ⊢
      exact hlag s hs b hb (fun u ↦ choleraTranslate H (X u))
        (isNonautSolOn_choleraField_iff_translated.mp hX) hXs t ht

/-! ### 2. Non-Vacuity Witness on Non-Constant Positive Seasonal Parameters -/

/-- **Intended-domain non-vacuity witness**: for `H = 1, n = 1, r = 2, ν = 1, K = 1, Ktilde = 1`,
`δ = κ = ξ = 1`, `T = 2π`, and the non-constant positive `2π`-periodic rates
`d(t) = 1 + (1 / 10) cos t`, `e(t) = (1 / 10000) (1 + (1 / 10) cos t)`, and
`m(t) = 1 + (1 / 10) cos t`, all hypotheses of Lemma 5.1 and Theorem 5.2 hold jointly, yielding
both subsystem and full disease-free equilibrium uniform asymptotic stability. -/
theorem cholera_nonvacuity_witness :
    let T : ℝ := 2 * Real.pi
    let H : ℝ := 1
    let n : ℝ := 1
    let r : ℝ := 2
    let ν : ℝ := 1
    let K : ℝ := 1
    let Ktilde : ℝ := 1
    let δ : ℝ := 1
    let κ : ℝ := 1
    let ξ : ℝ := 1
    let d : ℝ → ℝ := fun t ↦ 1 + (1 / 10) * Real.cos t
    let e : ℝ → ℝ := fun t ↦ (1 / 10000) * (1 + (1 / 10) * Real.cos t)
    let m : ℝ → ℝ := fun t ↦ 1 + (1 / 10) * Real.cos t
    d 0 ≠ d Real.pi ∧ e 0 ≠ e Real.pi ∧ m 0 ≠ m Real.pi ∧
    2 * choleraMax e T * choleraGreenBound r m T * choleraMax d T * T * (H / K) <
      min (choleraMin m T) r ∧
    ∫ t in (0 : ℝ)..T, e t ≤
      1 / (4 * choleraGreenBound r m T * choleraForcingBound H r K d m T) ∧
    r ≠ (1 / T) * ∫ t in (0 : ℝ)..T, m t ∧
    IsUniformlyAsymptoticallyStableNonaut (linearField (choleraSubsystemMatrix H r K d e m)) 0 ∧
    IsUniformlyAsymptoticallyStableNonaut
      (choleraTranslatedField H n r ν K Ktilde δ κ d e m ξ) 0 := by
  dsimp only
  let T : ℝ := 2 * Real.pi
  let d : ℝ → ℝ := fun t ↦ 1 + (1 / 10) * Real.cos t
  let e : ℝ → ℝ := fun t ↦ (1 / 10000) * (1 + (1 / 10) * Real.cos t)
  let m : ℝ → ℝ := fun t ↦ 1 + (1 / 10) * Real.cos t
  have hT : 0 < T := by dsimp [T]; positivity
  have hd_cont : Continuous d := continuous_const.add (continuous_const.mul Real.continuous_cos)
  have he_cont : Continuous e := continuous_const.mul hd_cont
  have hd_per : Function.Periodic d T := fun t ↦ by simp [d, T, Real.cos_add_two_pi]
  have he_per : Function.Periodic e T := fun t ↦ by simp [e, T, Real.cos_add_two_pi]
  have hd_bounds : ∀ t : ℝ, 9 / 10 ≤ d t ∧ d t ≤ 11 / 10 := fun t ↦ by
    have h := abs_le.mp (Real.abs_cos_le_one t)
    dsimp [d]; constructor <;> linarith
  have hd_pos : ∀ t : ℝ, 0 < d t := fun t ↦ by linarith [(hd_bounds t).1]
  have he_pos : ∀ t : ℝ, 0 < e t := fun t ↦ by
    have h1 := (hd_bounds t).1; dsimp [d] at h1; dsimp [e]; linarith
  have hA_le : choleraMax d T ≤ 11 / 10 :=
    csSup_le ⟨d 0, 0, left_mem_Icc.mpr hT.le, rfl⟩ fun _ ⟨t, _, ht⟩ ↦ ht ▸ (hd_bounds t).2
  have hA_nn : 0 ≤ choleraMax d T :=
    (hd_pos 0).le.trans (le_choleraMax_of_mem hd_cont (left_mem_Icc.mpr hT.le))
  have hE_le : choleraMax e T ≤ 11 / 100000 :=
    csSup_le ⟨e 0, 0, left_mem_Icc.mpr hT.le, rfl⟩ fun _ ⟨t, _, ht⟩ ↦ by
      have h2 := (hd_bounds t).2; dsimp [d] at h2; rw [← ht]; dsimp [e]; linarith
  have hE_nn : 0 ≤ choleraMax e T :=
    (he_pos 0).le.trans (le_choleraMax_of_mem he_cont (left_mem_Icc.mpr hT.le))
  have hm1_ge : 9 / 10 ≤ choleraMin m T :=
    le_csInf ⟨m 0, 0, left_mem_Icc.mpr hT.le, rfl⟩ fun _ ⟨t, _, ht⟩ ↦ ht ▸ (hd_bounds t).1
  have hm_int : ∫ t in (0 : ℝ)..T, m t = T := by
    have hcos : ∫ t in (0 : ℝ)..T, Real.cos t = 0 := by
      rw [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_zero]
    have hadd := intervalIntegral.integral_add
      (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ (1 / 10 : ℝ) * Real.cos t)
      (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := T) (c := (1 : ℝ)))
      ((Real.continuous_cos.const_mul (1 / 10 : ℝ)).intervalIntegrable (0 : ℝ) T)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
      intervalIntegral.integral_const_mul, hcos, mul_zero, add_zero] at hadd
    exact hadd
  have h_mean : (2 : ℝ) ≠ (1 / T) * ∫ t in (0 : ℝ)..T, m t := by
    rw [hm_int]; have h1 : (1 / T) * T = 1 := one_div_mul_cancel hT.ne'; linarith
  have he_int : ∫ t in (0 : ℝ)..T, e t = T / 10000 := by
    change ∫ t in (0 : ℝ)..T, (1 / 10000) * m t = T / 10000
    rw [intervalIntegral.integral_const_mul, hm_int]; ring
  let b : ℝ → ℝ := assocRiccatiB (fun _ ↦ (-2 : ℝ)) (fun t ↦ -m t)
  let c : ℝ → ℝ := assocRiccatiC (fun t ↦ d t * 1 / 1)
  have hb_cont : Continuous b := continuous_const.sub hd_cont.neg
  have hc_cont : Continuous c := (hd_cont.mul continuous_const).div_const 1
  have hb_le0 : ∀ t : ℝ, b t ≤ -(9 / 10) := fun t ↦ by
    change -2 - -m t ≤ -(9 / 10); linarith [(hd_bounds t).2]
  have hb_int : ∫ t in (0 : ℝ)..T, b t = -T := by
    have hsub := intervalIntegral.integral_sub
      (f := fun _ : ℝ ↦ (-2 : ℝ)) (g := fun t : ℝ ↦ -d t)
      (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := T) (c := (-2 : ℝ)))
      (hd_cont.neg.intervalIntegrable (0 : ℝ) T)
    change ∫ t in (0 : ℝ)..T, (-2 - -d t) = -T
    rw [hsub, intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_neg]
    have hd_int : ∫ t in (0 : ℝ)..T, d t = T := hm_int
    rw [hd_int]; ring
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hexp_T : 7 < Real.exp T := by
    have h1 := Real.add_one_lt_exp hT.ne'; dsimp [T] at h1 ⊢; linarith
  have hexp_negT : Real.exp (-T) < 1 / 7 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; norm_num; exact hexp_T
  have hden_gt : 6 / 7 < 1 - Real.exp (-T) := by linarith
  have hden_lt : 1 - Real.exp (-T) < 1 := by linarith [Real.exp_pos (-T)]
  have hG_bd : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, |periodicGreen b T t s| ≤ 2 := by
    intro t ht s hs
    have hint_le0 {u v : ℝ} (huv : u ≤ v) : ∫ r in u..v, b r ≤ 0 := by
      simpa using intervalIntegral.integral_mono_on huv (hb_cont.intervalIntegrable u v)
        intervalIntegrable_const fun w _ ↦ (hb_le0 w).trans (by norm_num : -(9 / 10 : ℝ) ≤ 0)
    by_cases hst : s ≤ t
    · rw [periodicGreen_of_le hst, hb_int, abs_div, abs_of_pos (Real.exp_pos _),
        abs_of_pos (by linarith)]
      calc Real.exp (∫ r in s..t, b r) / (1 - Real.exp (-T))
          ≤ 1 / (6 / 7) :=
            div_le_div₀ zero_le_one (Real.exp_le_one_iff.2 (hint_le0 hst)) (by norm_num) hden_gt.le
        _ ≤ 2 := by norm_num
    · have hts : t < s := not_le.mp hst
      rw [periodicGreen_of_gt hts, hb_int]
      have hint_sum : (-T) + ∫ r in s..t, b r ≤ 0 := by
        have hsum := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hb_cont.intervalIntegrable 0 t) (hb_cont.intervalIntegrable t s)
        have hsum2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hb_cont.intervalIntegrable 0 s) (hb_cont.intervalIntegrable s T)
        have hsym : ∫ r in s..t, b r = -∫ r in t..s, b r := intervalIntegral.integral_symm t s
        linarith [hb_int, hint_le0 ht.1, hint_le0 hs.2]
      have hexp1 : Real.exp (-T) * Real.exp (∫ r in s..t, b r) ≤ 1 := by
        rw [← Real.exp_add]; exact Real.exp_le_one_iff.2 hint_sum
      rw [abs_div, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)), abs_of_pos (by linarith)]
      calc Real.exp (-T) * Real.exp (∫ r in s..t, b r) / (1 - Real.exp (-T))
          ≤ 1 / (6 / 7) := div_le_div₀ zero_le_one hexp1 (by norm_num) hden_gt.le
        _ ≤ 2 := by norm_num
  have hM_le : choleraGreenBound 2 m T ≤ 2 := by
    rw [choleraGreenBound_def, periodicGreenBound_def]
    refine csSup_le (Set.Nonempty.image2 ⟨0, left_mem_Icc.mpr hT.le⟩ ⟨0, left_mem_Icc.mpr hT.le⟩) ?_
    rintro _ ⟨t, ht, s, hs, rfl⟩; exact hG_bd t ht s hs
  have hM_pos : 0 < choleraGreenBound 2 m T := by
    rw [choleraGreenBound_def]
    exact periodicGreenBound_pos hb_cont hT (by rw [hb_int]; exact neg_ne_zero.mpr hT.ne')
  have hN_pos : 0 < choleraForcingBound 1 2 1 d m T := by
    rw [choleraForcingBound_def]
    have h0 := abs_periodicForcingSol_le_periodicForcingBound hb_cont hc_cont hT.le
      (left_mem_Icc.mpr hT.le)
    have hsol_pos : 0 < periodicForcingSol b c T 0 := by
      rw [periodicForcingSol_def,
        ← greenIntegralOp_eq_integral_periodicGreen hb_cont hc_cont (left_mem_Icc.mpr hT.le),
        greenIntegralOp_def]
      dsimp only
      rw [intervalIntegral.integral_same, intervalIntegral.integral_same, Real.exp_zero,
        zero_add, hb_int]
      have hint_pos : 0 < ∫ s in (0 : ℝ)..T, Real.exp (-∫ r in (0 : ℝ)..s, b r) * c s := by
        have hprim : Continuous fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, b r :=
          continuous_iff_continuousAt.mpr fun t ↦
            (intervalIntegral.integral_hasDerivAt_right (hb_cont.intervalIntegrable 0 t)
              (hb_cont.stronglyMeasurableAtFilter _ _) hb_cont.continuousAt).continuousAt
        have hcont_int : Continuous fun s : ℝ ↦ Real.exp (-∫ r in (0 : ℝ)..s, b r) * c s := by
          fun_prop
        have hm := intervalIntegral.integral_mono_on hT.le
          (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := T) (c := (9 / 10 : ℝ)))
          (hcont_int.intervalIntegrable (0 : ℝ) T) fun s hs ↦ by
            have hBs : ∫ r in (0 : ℝ)..s, b r ≤ 0 := by
              simpa using intervalIntegral.integral_mono_on hs.1 (hb_cont.intervalIntegrable 0 s)
                intervalIntegrable_const fun u _ ↦
                  (hb_le0 u).trans (by norm_num : -(9 / 10 : ℝ) ≤ 0)
            have hexp1 : 1 ≤ Real.exp (-∫ r in (0 : ℝ)..s, b r) := Real.one_le_exp (by linarith)
            have hcs : 9 / 10 ≤ c s := by simpa [c, assocRiccatiC_def] using (hd_bounds s).1
            nlinarith
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
        linarith [mul_pos hT (show (0 : ℝ) < 9 / 10 by norm_num)]
      exact mul_pos (div_pos zero_lt_one (by linarith)) (mul_pos (Real.exp_pos _) hint_pos)
    exact hsol_pos.trans_le ((le_abs_self _).trans h0)
  have hN_le : choleraForcingBound 1 2 1 d m T ≤ 18 := by
    change periodicForcingBound b c T ≤ 18
    have hint_c : ∫ s in (0 : ℝ)..T, |c s| ≤ 9 := by
      have hm := intervalIntegral.integral_mono_on hT.le
        (hc_cont.abs.intervalIntegrable (0 : ℝ) T)
        (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := T) (c := (11 / 10 : ℝ)))
        fun s _ ↦ by
          have hcs : 0 ≤ c s := by change 0 ≤ d s * 1 / 1; linarith [(hd_bounds s).1]
          rw [abs_of_nonneg hcs]
          change d s * 1 / 1 ≤ 11 / 10; linarith [(hd_bounds s).2]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
      dsimp [T] at hm; linarith
    calc periodicForcingBound b c T ≤ periodicGreenBound b T * ∫ s in (0 : ℝ)..T, |c s| :=
          periodicForcingBound_le hb_cont hc_cont hT.le
      _ ≤ 2 * 9 := mul_le_mul hM_le hint_c (intervalIntegral.integral_nonneg hT.le fun _ _ ↦
          abs_nonneg _) zero_le_two
      _ = 18 := by norm_num
  have h_cond1 : 2 * choleraMax e T * choleraGreenBound 2 m T * choleraMax d T * T * (1 / 1) <
      min (choleraMin m T) 2 := by
    have hT_lt : T < 8 := by dsimp [T]; linarith
    have hprod : 2 * choleraMax e T * choleraGreenBound 2 m T * choleraMax d T * T * (1 / 1) ≤
        2 * (11 / 100000) * 2 * (11 / 10) * 8 * (1 / 1) := by gcongr
    have hmin : (9 / 10 : ℝ) ≤ min (choleraMin m T) 2 := le_min hm1_ge (by norm_num)
    linarith
  have h_cond2 : ∫ t in (0 : ℝ)..T, e t ≤
      1 / (4 * choleraGreenBound 2 m T * choleraForcingBound 1 2 1 d m T) := by
    have hT_lt : T < 8 := by dsimp [T]; linarith
    have hden : 4 * choleraGreenBound 2 m T * choleraForcingBound 1 2 1 d m T ≤ 4 * 2 * 18 := by
      gcongr
    have h1 : ∫ t in (0 : ℝ)..T, e t ≤ 1 / 144 := by rw [he_int]; linarith
    have h2 : (1 : ℝ) / (4 * 2 * 18) ≤
        1 / (4 * choleraGreenBound 2 m T * choleraForcingBound 1 2 1 d m T) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) hden
    linarith
  have hne : d 0 ≠ d Real.pi ∧ e 0 ≠ e Real.pi ∧ m 0 ≠ m Real.pi := by
    dsimp [d, e, m]; simp only [Real.cos_zero, Real.cos_pi]; refine ⟨?_, ?_, ?_⟩ <;> norm_num
  exact ⟨hne.1, hne.2.1, hne.2.2, h_cond1, h_cond2, h_mean,
    cholera_lemma_5_1 hT zero_lt_one zero_lt_one zero_lt_two hd_cont he_cont hd_cont
      hd_per he_per hd_per hd_pos he_pos h_cond1 h_cond2 h_mean,
    (cholera_thm_5_2 hT zero_lt_one zero_lt_one zero_lt_two zero_lt_one zero_lt_one zero_lt_one
      hd_cont he_cont hd_cont hd_per he_per hd_per hd_pos he_pos h_cond1 h_cond2 h_mean).1⟩

end Papers.arxiv_1705_02373
