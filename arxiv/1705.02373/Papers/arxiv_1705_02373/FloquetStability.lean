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
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Floquet Multiplier Stability Criteria for Planar Periodic Linear Systems

This module formalizes (under standard Lean axioms) Theorem 4.1 of Araujo, Lemos, Alves, and
Pedroso (`arXiv:1705.02373v3`), giving necessary and sufficient conditions in terms of Floquet
multipliers for uniform stability and uniform asymptotic stability of planar periodic linear
systems `X' = A(t)X`.

## Main declarations

* `Papers.arxiv_1705_02373.thm4_1_part1_counterexample`: counterexample to the literal
  algebraic-multiplicity condition in Theorem 4.1(i) (`A(t) = 0`, where `λ = 1` has algebraic
  multiplicity `2 ≠ 1` yet `X' = 0` is uniformly stable).
* `Papers.arxiv_1705_02373.thm4_1_part1_repaired`: sharp repaired Theorem 4.1(i) — a planar
  periodic linear system is uniformly stable on `[0, ∞)` if and only if every Floquet multiplier
  satisfies `‖λ‖ ≤ 1` and every Floquet multiplier with `‖λ‖ = 1` is semisimple.
* `Papers.arxiv_1705_02373.thm4_1_part2`: Theorem 4.1(ii) — a planar periodic linear system is
  uniformly asymptotically stable on `[0, ∞)` if and only if every Floquet multiplier satisfies
  `‖λ‖ < 1`.

## Source correspondence

- Source file: `arXiv:1705.02373v3` (`main.tex`, Section 4, lines 594–602).
- Theorem 4.1: `thm4_1_part1_counterexample`, `thm4_1_part1_repaired`, `thm4_1_part2`.

## Formalization notes

- **Theorem 4.1(i) (`main.tex:598`)**: The compiled manuscript states that a planar periodic linear
  system is uniformly stable if and only if all Floquet multipliers satisfy `|λ| ≤ 1` and those
  with `|λ| = 1` have multiplicity `1`. For `A(t) = 0` (`n = 2`, `T = 1`), `X' = 0` is uniformly
  stable, whereas its unique Floquet multiplier `λ = 1` has characteristic polynomial `(X - 1)^2`
  (algebraic multiplicity `2`, not `1`). The sharp condition is that every Floquet multiplier with
  `|λ| = 1` be semisimple; see `thm4_1_part1_counterexample` and `thm4_1_part1_repaired`.
-/

@[expose] public section

open Filter Function Metric Polynomial Real Set Topology
open scoped Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_1705_02373

/-! ### 1. Counterexample to Literal Algebraic Multiplicity in Theorem 4.1(i) -/

/-- **Counterexample to the literal multiplicity-`1` condition in Theorem 4.1(i).** For `A(t) = 0`
(`n = 2`, `T = 1`), the system `X' = 0` is uniformly stable on `[0, ∞)`, yet its unique Floquet
multiplier `λ = 1` satisfies `‖λ‖ = 1` and has characteristic polynomial `(X - 1)^2` (algebraic
multiplicity `2 ≠ 1`). -/
theorem thm4_1_part1_counterexample :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    Continuous A ∧ Function.Periodic A 1 ∧ IsUniformlyStableNonaut (linearField A) 0 ∧
      ∃ lam : ℂ, IsFloquetMultiplierN A 1 lam ∧ ‖lam‖ = 1 ∧
        Polynomial.rootMultiplicity lam
          ((TauCeti.monodromyOp A 1 0).map Complex.ofReal).charpoly ≠ 1 := by
  dsimp only
  have hm : ((TauCeti.monodromyOp (fun _ : ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) 1 0).map
      Complex.ofReal) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [TauCeti.monodromyOp_zero_right, TauCeti.dysonSeriesLeft_const, NormedSpace.exp_zero]
  refine ⟨continuous_const, fun _ ↦ rfl, ?_, 1, ?_, by simp, ?_⟩
  · intro ε hε
    refine ⟨ε, hε, fun s _ ↦ ⟨fun x₀ hx₀ ↦ ?_, fun b _ X hX hXs t ht ↦ ?_⟩⟩
    · refine ⟨fun _ ↦ x₀, fun t _ ↦ ?_, rfl, fun _ _ ↦ hx₀⟩
      simpa [linearField_apply] using (hasDerivAt_const t x₀).hasDerivWithinAt
    · have hprop := eq_propCLM_of_isNonautSolOn_Icc
        (continuous_const (y := (0 : Matrix (Fin 2) (Fin 2) ℝ))) ht hX
      have h1 : TauCeti.linearPropagator (fun _ : ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) t s = 1 := by
        rw [TauCeti.linearPropagator_const, smul_zero, NormedSpace.exp_zero]
      have hXt : X t = X s := by
        rw [hprop, propCLM_apply, h1, Matrix.one_mulVec]
      rwa [hXt]
  · simp [isFloquetMultiplierN_iff, Matrix.charpoly_fin_two]
    norm_num
  · have hcp : (1 : Matrix (Fin 2) (Fin 2) ℂ).charpoly = (X - C (1 : ℂ)) ^ 2 := by
      rw [Matrix.charpoly_fin_two]
      simp only [Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, Matrix.det_one, map_ofNat,
        map_one]
      ring
    rw [hm, hcp, Polynomial.rootMultiplicity_X_sub_C_pow]
    norm_num

/-! ### 2. Monodromy Power Asymptotics and Spectral Dichotomy -/

private lemma bounded_monodromy_pow_iff_uniformlyStable {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic A T) :
    IsUniformlyStableNonaut (linearField A) 0 ↔
      ∃ B > 0, ∀ k : ℕ, ‖TauCeti.monodromyOp A T 0 ^ k‖ ≤ B := by
  constructor
  · intro hstab
    obtain ⟨δ, hδ, hbound⟩ := hstab 1 zero_lt_one
    refine ⟨(n : ℝ) * (2 / δ) + 1, by positivity, fun k ↦ ?_⟩
    rw [Matrix.linfty_opNorm_def]
    have hsup : Finset.univ.sup (fun i ↦ ∑ j : Fin n, ‖(TauCeti.monodromyOp A T 0 ^ k) i j‖₊) ≤
        ⟨(n : ℝ) * (2 / δ) + 1, by positivity⟩ := by
      refine Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.1 ?_
      push_cast
      calc ∑ j : Fin n, ‖(TauCeti.monodromyOp A T 0 ^ k) i j‖
          ≤ ∑ _ : Fin n, (2 / δ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            let x₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single j (δ / 2))
            have hx₀ : ‖x₀‖ < δ := by
              rw [EuclideanSpace.norm_eq, Finset.sum_eq_single j (fun b _ hb ↦ by simp [x₀, hb])
                (fun h ↦ absurd (Finset.mem_univ j) h)]
              simp only [x₀, Pi.single_eq_same, Real.norm_eq_abs,
                abs_of_pos (half_pos hδ), Real.sqrt_sq (half_pos hδ).le]
              linarith
            have hsol := (hbound 0 le_rfl).2 (k * T) (by positivity) (fun t ↦ propCLM A t 0 x₀)
              (isNonautSolOn_propCLM hA 0 x₀ _) (by rwa [propCLM_self hA 0]) (k * T)
              ⟨by positivity, le_rfl⟩
            have hcomp : |(propCLM A (k * T) 0 x₀) i| ≤ ‖propCLM A (k * T) 0 x₀‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (propCLM A (k * T) 0 x₀) i
            have hval : (propCLM A (k * T) 0 x₀) i =
                (TauCeti.monodromyOp A T 0 ^ k) i j * (δ / 2) := by
              rw [propCLM_apply, show (k : ℝ) * T = 0 + (k : ℝ) * T by ring,
                ← TauCeti.monodromyOp_natCast_mul hA hper k 0, TauCeti.monodromyOp_def, zero_add]
              simp only [x₀, Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply,
                op_smul_eq_smul, smul_eq_mul]
              ring
            rw [hval, abs_mul, abs_of_pos (half_pos hδ), ← Real.norm_eq_abs] at hcomp
            have hlt1 : ‖(TauCeti.monodromyOp A T 0 ^ k) i j‖ * (δ / 2) < 1 :=
              hcomp.trans_lt hsol
            rw [le_div_iff₀ hδ]
            linarith
        _ = (n : ℝ) * (2 / δ) := by simp
        _ ≤ (n : ℝ) * (2 / δ) + 1 := by linarith
    exact_mod_cast hsup
  · rintro ⟨B, hB, hpow⟩ ε hε
    obtain ⟨C, hC, hprop⟩ := exists_period_propagator_bound hA hT hper
    let K := Real.sqrt n * C * B + 1
    have hK : 0 < K := by positivity
    have hprop_lt {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {x₀ : EuclideanSpace ℝ (Fin n)}
        (hx₀ : ‖x₀‖ < ε / K) : ‖propCLM A t s x₀‖ < ε := by
      have hle := (norm_propCLM_apply_le A t s x₀).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((hprop hs hst).trans
            (mul_le_mul_of_nonneg_left (hpow _) hC.le)) (Real.sqrt_nonneg n)) (norm_nonneg _))
      calc ‖propCLM A t s x₀‖
          ≤ Real.sqrt n * (C * B) * ‖x₀‖ := hle
        _ ≤ K * ‖x₀‖ := by
            have hK_ge : Real.sqrt n * (C * B) ≤ K := by dsimp [K]; linarith
            gcongr
        _ < K * (ε / K) := mul_lt_mul_of_pos_left hx₀ hK
        _ = ε := mul_div_cancel₀ ε hK.ne'
    refine ⟨ε / K, div_pos hε hK, fun s hs ↦ ⟨fun x₀ hx₀ ↦ ?_, fun b _ X hX hXs t ht ↦ ?_⟩⟩
    · exact ⟨fun τ ↦ propCLM A τ s x₀, isNonautSolOn_propCLM hA s x₀ _, propCLM_self hA s x₀,
        fun t ht ↦ hprop_lt hs ht hx₀⟩
    · rw [eq_propCLM_of_isNonautSolOn_Icc hA ht hX]
      exact hprop_lt hs ht.1 hXs

private lemma tendsto_monodromy_pow_iff_uniformlyAsymptoticallyStable {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic A T) :
    IsUniformlyAsymptoticallyStableNonaut (linearField A) 0 ↔
      Tendsto (fun k : ℕ ↦ ‖TauCeti.monodromyOp A T 0 ^ k‖) atTop (𝓝 0) := by
  let M := TauCeti.monodromyOp A T 0
  constructor
  · rintro ⟨_, δ₀, hδ₀, _, hattr⟩
    obtain ⟨τ, _, hτ⟩ := hattr (δ₀ / 4) (by positivity)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (τ / T)
    let N := max N₀ 1
    have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hNT : τ ≤ (N : ℝ) * T := by
      have h1 : τ / T < (N : ℝ) := hN₀.trans_le (Nat.cast_le.2 (le_max_left _ _))
      exact ((div_lt_iff₀ hT).1 h1).le
    have hstep (m : ℕ) (v : Fin n → ℝ) :
        ‖(WithLp.toLp 2 ((M ^ ((m + 1) * N)) *ᵥ v) : EuclideanSpace ℝ (Fin n))‖ ≤
          (1 / 2) * ‖(WithLp.toLp 2 ((M ^ (m * N)) *ᵥ v) : EuclideanSpace ℝ (Fin n))‖ := by
      let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((M ^ (m * N)) *ᵥ v)
      by_cases hy : y = 0
      · have hy0 : (M ^ (m * N)) *ᵥ v = 0 := by
          simpa [y] using congrArg WithLp.ofLp hy
        have hsucc : (M ^ ((m + 1) * N)) *ᵥ v = 0 := by
          rw [show (m + 1) * N = N + m * N by ring, pow_add, ← Matrix.mulVec_mulVec, hy0,
            Matrix.mulVec_zero]
        simp [hsucc]
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
        let x₀ : EuclideanSpace ℝ (Fin n) := (δ₀ / (2 * ‖y‖)) • y
        have hx₀ : ‖x₀‖ < δ₀ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          calc δ₀ / (2 * ‖y‖) * ‖y‖ = δ₀ / 2 := by field_simp [hy_pos.ne']
            _ < δ₀ := by linarith
        let s : ℝ := ((m * N : ℕ) : ℝ) * T
        have hsol := hτ s (by positivity) (s + (N : ℝ) * T) (by linarith)
          (fun t ↦ propCLM A t s x₀) (isNonautSolOn_propCLM hA s x₀ _)
          (by rwa [propCLM_self hA s]) (s + (N : ℝ) * T) ⟨by linarith, le_rfl⟩
        have hprop_eq : propCLM A (s + (N : ℝ) * T) s x₀ =
            (δ₀ / (2 * ‖y‖)) •
              (WithLp.toLp 2 ((M ^ ((m + 1) * N)) *ᵥ v) : EuclideanSpace ℝ (Fin n)) := by
          have hmon : TauCeti.linearPropagator A (s + (N : ℝ) * T) s = M ^ N := by
            rw [← TauCeti.monodromyOp_def, TauCeti.monodromyOp_natCast_mul hA hper N s]
            dsimp only [s]
            have hshift :
                TauCeti.monodromyOp A T (((m * N : ℕ) : ℝ) * T) = M := by
              rw [TauCeti.monodromyOp_def,
                show ((m * N : ℕ) : ℝ) * T + T = (0 + T) + ((m * N : ℕ) : ℝ) * T by ring,
                show TauCeti.linearPropagator A ((0 + T) + ((m * N : ℕ) : ℝ) * T)
                    (((m * N : ℕ) : ℝ) * T) =
                  TauCeti.linearPropagator A ((0 + T) + ((m * N : ℕ) : ℝ) * T)
                    (0 + ((m * N : ℕ) : ℝ) * T) by simp only [zero_add],
                linearPropagator_shift_nat_mul hA hper (0 + T) 0 (m * N), zero_add,
                show TauCeti.linearPropagator A T 0 = TauCeti.linearPropagator A (0 + T) 0 by
                  simp only [zero_add],
                ← TauCeti.monodromyOp_def]
            rw [hshift]
          ext i
          simp [propCLM_apply, hmon, x₀, y, show (m + 1) * N = N + m * N by ring, pow_add,
            ← Matrix.mulVec_mulVec]
        rw [hprop_eq, norm_smul, Real.norm_of_nonneg (by positivity)] at hsol
        have hmul : δ₀ / (2 * ‖y‖) *
            ‖(WithLp.toLp 2 ((M ^ ((m + 1) * N)) *ᵥ v) : EuclideanSpace ℝ (Fin n))‖ ≤
            δ₀ / 4 := hsol.le
        have hdiv := (div_le_iff₀ (show 0 < 2 * ‖y‖ by positivity)).1
          (by simpa [div_mul_eq_mul_div] using hmul)
        nlinarith [div_mul_cancel₀ δ₀ (show (4 : ℝ) ≠ 0 by norm_num)]
    have hpow_m (m : ℕ) (v : Fin n → ℝ) :
        ‖(WithLp.toLp 2 ((M ^ (m * N)) *ᵥ v) : EuclideanSpace ℝ (Fin n))‖ ≤
          (1 / 2) ^ m * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ := by
      induction m with
      | zero => simp
      | succ m ih =>
        calc ‖(WithLp.toLp 2 ((M ^ ((m + 1) * N)) *ᵥ v) : EuclideanSpace ℝ (Fin n))‖
            ≤ (1 / 2) * ‖(WithLp.toLp 2 ((M ^ (m * N)) *ᵥ v) : EuclideanSpace ℝ (Fin n))‖ :=
              hstep m v
          _ ≤ (1 / 2) * ((1 / 2) ^ m * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (1 / 2) ^ (m + 1) * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ := by ring
    let R_rem := (Finset.range N).sup' ⟨0, Finset.mem_range.2 hN_pos⟩ (fun r ↦ ‖M ^ r‖)
    have hR_rem (r : ℕ) (hr : r < N) : ‖M ^ r‖ ≤ R_rem :=
      Finset.le_sup' (fun r ↦ ‖M ^ r‖) (Finset.mem_range.2 hr)
    have hR_nonneg : 0 ≤ R_rem := (norm_nonneg (M ^ 0)).trans (hR_rem 0 hN_pos)
    have hk_bound (k : ℕ) : ‖M ^ k‖ ≤ ((n : ℝ) * R_rem) * (1 / 2) ^ (k / N) := by
      have hk_eq : k = (k / N) * N + k % N := (Nat.div_add_mod' k N).symm
      have hdiv_bound : ‖M ^ ((k / N) * N)‖ ≤ (n : ℝ) * (1 / 2) ^ (k / N) := by
        rw [Matrix.linfty_opNorm_def]
        have hsup : Finset.univ.sup (fun i ↦ ∑ j : Fin n, ‖(M ^ ((k / N) * N)) i j‖₊) ≤
            ⟨(n : ℝ) * (1 / 2) ^ (k / N), by positivity⟩ := by
          refine Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.1 ?_
          push_cast
          calc ∑ j : Fin n, ‖(M ^ ((k / N) * N)) i j‖
              ≤ ∑ _ : Fin n, (1 / 2 : ℝ) ^ (k / N) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                have hcomp : |(WithLp.toLp 2 ((M ^ ((k / N) * N)) *ᵥ (Pi.single j 1)) :
                    EuclideanSpace ℝ (Fin n)) i| ≤
                    ‖(WithLp.toLp 2 ((M ^ ((k / N) * N)) *ᵥ (Pi.single j 1)) :
                      EuclideanSpace ℝ (Fin n))‖ := by
                  simpa [Real.norm_eq_abs] using
                    PiLp.norm_apply_le (WithLp.toLp 2 ((M ^ ((k / N) * N)) *ᵥ (Pi.single j 1))) i
                have hsingle : ‖(WithLp.toLp 2 (Pi.single j (1 : ℝ)) :
                    EuclideanSpace ℝ (Fin n))‖ = 1 := by
                  rw [EuclideanSpace.norm_eq, Finset.sum_eq_single j
                    (fun b _ hb ↦ by simp [hb]) (fun h ↦ absurd (Finset.mem_univ j) h)]
                  simp
                have hle := hcomp.trans ((hpow_m (k / N) (Pi.single j 1)).trans_eq (by
                  rw [hsingle, mul_one]))
                simpa [Matrix.mulVec_single, Real.norm_eq_abs] using hle
            _ = (n : ℝ) * (1 / 2) ^ (k / N) := by simp
        exact_mod_cast hsup
      calc ‖M ^ k‖ = ‖M ^ ((k / N) * N + k % N)‖ := by rw [← hk_eq]
        _ = ‖M ^ ((k / N) * N) * M ^ (k % N)‖ := by rw [pow_add]
        _ ≤ ‖M ^ ((k / N) * N)‖ * ‖M ^ (k % N)‖ := norm_mul_le _ _
        _ ≤ ((n : ℝ) * (1 / 2) ^ (k / N)) * R_rem :=
            mul_le_mul hdiv_bound (hR_rem (k % N) (Nat.mod_lt k hN_pos)) (norm_nonneg _)
              (by positivity)
        _ = ((n : ℝ) * R_rem) * (1 / 2) ^ (k / N) := by ring
    refine squeeze_zero (fun k ↦ norm_nonneg (M ^ k)) hk_bound ?_
    have ht_div : Tendsto (fun k : ℕ ↦ k / N) atTop atTop :=
      tendsto_atTop_atTop.2 fun b ↦ ⟨b * N, fun k hk ↦ (Nat.le_div_iff_mul_le hN_pos).2 hk⟩
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp ht_div).const_mul ((n : ℝ) * R_rem)
  · intro hlim
    have hbdd : ∃ B > 0, ∀ k : ℕ, ‖M ^ k‖ ≤ B := by
      obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.1 hlim 1 zero_lt_one
      let B₀ := (Finset.range (K₀ + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ K₀)⟩
        (fun k ↦ ‖M ^ k‖)
      have hB₀ : 0 ≤ B₀ := (norm_nonneg (M ^ 0)).trans
        (Finset.le_sup' (fun k ↦ ‖M ^ k‖) (Finset.mem_range.2 (Nat.zero_lt_succ K₀)))
      refine ⟨max B₀ 1 + 1, by positivity, fun k ↦ ?_⟩
      by_cases hk : k ≤ K₀
      · exact (Finset.le_sup' (fun k ↦ ‖M ^ k‖)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hk))).trans (by linarith [le_max_left B₀ 1])
      · have hlt := hK₀ k (Nat.le_of_not_le hk)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
        linarith [le_max_right B₀ 1]
    refine ⟨(bounded_monodromy_pow_iff_uniformlyStable hA hT hper).2 hbdd, 1, zero_lt_one,
      fun s _ x₀ _ ↦ ⟨fun τ ↦ propCLM A τ s x₀, isNonautSolOn_propCLM hA s x₀ _,
        propCLM_self hA s x₀⟩,
      fun ε hε ↦ ?_⟩
    obtain ⟨C, hC, hprop⟩ := exists_period_propagator_bound hA hT hper
    let den := Real.sqrt n * max C 1 + 1
    have hden : 0 < den := by positivity
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hlim (ε / den) (div_pos hε hden)
    refine ⟨(K : ℝ) * T, by positivity, fun s hs b _ X hX hXs t ht ↦ ?_⟩
    have hts : s ≤ t := by linarith [ht.1, show 0 ≤ (K : ℝ) * T by positivity]
    have hXt := eq_propCLM_of_isNonautSolOn_Icc hA ⟨hts, ht.2⟩ hX
    have hk_ge : K ≤ ⌊(t - s) / T⌋.toNat := by
      have hdiv : (K : ℝ) ≤ (t - s) / T := (le_div_iff₀ hT).2 (by linarith [ht.1])
      have hfl_nn : (0 : ℤ) ≤ ⌊(t - s) / T⌋ :=
        Int.floor_nonneg.2 (le_trans (Nat.cast_nonneg K) hdiv)
      exact (Int.le_toNat hfl_nn).2 (Int.le_floor.2 hdiv)
    have hMk : ‖M ^ ⌊(t - s) / T⌋.toNat‖ < ε / den := by
      have hlt := hK ⌊(t - s) / T⌋.toNat hk_ge
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    have hle := (norm_propCLM_apply_le A t s (X s)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hprop hs hts) (Real.sqrt_nonneg n)) (norm_nonneg _))
    rw [hXt]
    calc ‖propCLM A t s (X s)‖
        ≤ Real.sqrt n * (C * ‖M ^ ⌊(t - s) / T⌋.toNat‖) * ‖X s‖ := hle
      _ ≤ den * ‖M ^ ⌊(t - s) / T⌋.toNat‖ * 1 := by
          have hC1 : C ≤ max C 1 := le_max_left _ _
          have hden_ge : Real.sqrt n * max C 1 ≤ den := by dsimp [den]; linarith
          have hmul1 : Real.sqrt n * (C * ‖M ^ ⌊(t - s) / T⌋.toNat‖) ≤
              den * ‖M ^ ⌊(t - s) / T⌋.toNat‖ := by
            calc Real.sqrt n * (C * ‖M ^ ⌊(t - s) / T⌋.toNat‖)
                = (Real.sqrt n * C) * ‖M ^ ⌊(t - s) / T⌋.toNat‖ := by ring
              _ ≤ den * ‖M ^ ⌊(t - s) / T⌋.toNat‖ :=
                  mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hC1
                    (Real.sqrt_nonneg n)).trans hden_ge) (norm_nonneg _)
          exact mul_le_mul hmul1 hXs.le (norm_nonneg _) (by positivity)
      _ < den * (ε / den) * 1 := by
          rw [mul_one, mul_one]; exact mul_lt_mul_of_pos_left hMk hden
      _ = ε := by rw [mul_one, mul_div_cancel₀ ε hden.ne']

private lemma norm_matrix_map_ofReal {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖M.map Complex.ofReal‖ = ‖M‖ := by
  simp [Matrix.linfty_opNorm_def]

private lemma tendsto_natCast_mul_pow_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖z‖ ^ k) atTop (𝓝 0) := by
  let r : ℝ := (‖z‖ + 1) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith [norm_nonneg z]
  have hr_lt1 : r < 1 := by dsimp only [r]; linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / (1 - ‖z‖))
  let N := max N₀ 1
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hratio {k : ℕ} (hk : N ≤ k) : ((k : ℝ) + 1) * ‖z‖ ≤ r * (k : ℝ) := by
    have hkN : (N₀ : ℝ) ≤ k := Nat.cast_le.2 (le_trans (le_max_left _ _) hk)
    have h1z : 0 < 1 - ‖z‖ := sub_pos.2 hz
    have h2 : 2 < (k : ℝ) * (1 - ‖z‖) := (div_lt_iff₀ h1z).1 (hN₀.trans_le hkN)
    dsimp only [r]
    nlinarith [norm_nonneg z]
  let C_tail : ℝ := ((N : ℝ) * ‖z‖ ^ N) / r ^ N
  have htail (m : ℕ) : ((N + m : ℕ) : ℝ) * ‖z‖ ^ (N + m) ≤ C_tail * r ^ (N + m) := by
    induction m with
    | zero =>
      simp only [Nat.add_zero, C_tail]
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hr_pos.ne')]
    | succ m ih =>
      rw [show N + (m + 1) = (N + m) + 1 by ring, Nat.cast_add_one, pow_succ, pow_succ]
      calc (((N + m : ℕ) : ℝ) + 1) * (‖z‖ ^ (N + m) * ‖z‖)
          = ((((N + m : ℕ) : ℝ) + 1) * ‖z‖) * ‖z‖ ^ (N + m) := by ring
        _ ≤ (r * ((N + m : ℕ) : ℝ)) * ‖z‖ ^ (N + m) :=
            mul_le_mul_of_nonneg_right (hratio (by omega)) (by positivity)
        _ = r * (((N + m : ℕ) : ℝ) * ‖z‖ ^ (N + m)) := by ring
        _ ≤ r * (C_tail * r ^ (N + m)) := mul_le_mul_of_nonneg_left ih hr_pos.le
        _ = C_tail * (r ^ (N + m) * r) := by ring
  let C_head := (Finset.range N).sup' ⟨0, Finset.mem_range.2 hN_pos⟩
    (fun k ↦ ((k : ℝ) * ‖z‖ ^ k) / r ^ k)
  let C_all := max C_tail (max C_head 0)
  have hk_le (k : ℕ) : (k : ℝ) * ‖z‖ ^ k ≤ C_all * r ^ k := by
    by_cases hk : k < N
    · have hmem : ((k : ℝ) * ‖z‖ ^ k) / r ^ k ≤ C_head :=
        Finset.le_sup' (f := fun j : ℕ ↦ ((j : ℝ) * ‖z‖ ^ j) / r ^ j) (Finset.mem_range.2 hk)
      have h1 : (k : ℝ) * ‖z‖ ^ k ≤ C_head * r ^ k :=
        (div_le_iff₀ (pow_pos hr_pos k)).1 hmem
      exact h1.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.1 hk)
      exact (htail m).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  refine squeeze_zero (fun k ↦ by positivity) hk_le ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1).const_mul C_all

private lemma fin_two_charpoly_factor (Mc : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ lam₁ lam₂ : ℂ, Mc.charpoly = (X - C lam₁) * (X - C lam₂) ∧
      (Mc - lam₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (Mc - lam₂ • 1) = 0 := by
  have hdeg : Mc.charpoly.degree ≠ 0 := by
    rw [Matrix.charpoly_degree_eq_dim]; decide
  obtain ⟨lam₁, hlam₁⟩ := IsAlgClosed.exists_root Mc.charpoly hdeg
  let lam₂ : ℂ := Mc.trace - lam₁
  have hcp := Matrix.charpoly_fin_two Mc
  have heval : lam₁ ^ 2 - Mc.trace * lam₁ + Mc.det = 0 := by
    have h0 := hlam₁
    rw [IsRoot, hcp] at h0
    simpa [eval_add, eval_sub, eval_X, eval_mul, eval_C] using h0
  have hdet : Mc.det = lam₁ * lam₂ := by
    dsimp only [lam₂]
    linear_combination heval
  have hfac : Mc.charpoly = (X - C lam₁) * (X - C lam₂) := by
    rw [hcp, hdet]
    simp only [lam₂, map_sub, map_mul]
    ring
  have hch : (Mc - lam₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (Mc - lam₂ • 1) = 0 := by
    have hae := Matrix.aeval_self_charpoly Mc
    rw [hfac, map_mul, map_sub, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.aeval_C] at hae
    have halg (c : ℂ) : algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) c = c • 1 := by
      rw [Algebra.algebraMap_eq_smul_one]
    rwa [halg lam₁, halg lam₂] at hae
  exact ⟨lam₁, lam₂, hfac, hch⟩

private lemma fin_two_complex_pow_bounded_iff {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsUnit M) :
    (∃ B > 0, ∀ k : ℕ, ‖M ^ k‖ ≤ B) ↔
      (∀ lam : ℂ, (M.map Complex.ofReal).charpoly.eval lam = 0 → ‖lam‖ ≤ 1) ∧
        (∀ lam : ℂ, (M.map Complex.ofReal).charpoly.eval lam = 0 → ‖lam‖ = 1 →
          IsSemisimpleEigenvalue M lam) := by
  let Mc : Matrix (Fin 2) (Fin 2) ℂ := M.map Complex.ofReal
  have hMc_det : Mc.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det Mc).1 (hM.map Complex.ofRealHom.mapMatrix)).ne_zero
  obtain ⟨lam₁, lam₂, hfac, hch⟩ := fin_two_charpoly_factor Mc
  have hroot (lam : ℂ) : Mc.charpoly.eval lam = 0 ↔ lam = lam₁ ∨ lam = lam₂ := by
    rw [hfac, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C, mul_eq_zero, sub_eq_zero,
      sub_eq_zero]
  have hnorm_pow (k : ℕ) : ‖Mc ^ k‖ = ‖M ^ k‖ := by
    have hmp : (M ^ k).map Complex.ofReal = Mc ^ k :=
      Complex.ofRealHom.mapMatrix.map_pow M k
    rw [← hmp, norm_matrix_map_ofReal]
  by_cases heq : lam₁ = lam₂
  · subst heq
    have hlam₁_ne : lam₁ ≠ 0 := fun h0 ↦ hMc_det (by
      have hcp := Matrix.charpoly_fin_two Mc
      rw [hfac, h0] at hcp
      exact (by simpa using congrArg (fun p : ℂ[X] ↦ p.eval 0) hcp : (0 : ℂ) = Mc.det).symm)
    let N : Matrix (Fin 2) (Fin 2) ℂ := Mc - lam₁ • 1
    have hN2 : N * N = 0 := hch
    have hpow_nilp (k : ℕ) : Mc ^ k = lam₁ ^ k • 1 + ((k : ℂ) * lam₁ ^ (k - 1)) • N := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, show Mc = lam₁ • 1 + N by simp [N]]
        have hstep_alg : (lam₁ ^ k • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
              ((k : ℂ) * lam₁ ^ (k - 1)) • N) * (lam₁ • 1 + N) =
            (lam₁ ^ k * lam₁) • 1 + (lam₁ ^ k + (k : ℂ) * lam₁ ^ (k - 1) * lam₁) • N := by
          simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
            hN2, smul_zero, add_zero, smul_smul, add_smul, add_assoc]
          rw [mul_comm lam₁ ((k : ℂ) * lam₁ ^ (k - 1)), mul_comm lam₁ (lam₁ ^ k),
            add_comm (((k : ℂ) * lam₁ ^ (k - 1) * lam₁) • N)]
        rw [hstep_alg, ← pow_succ, Nat.add_sub_cancel]
        congr 2
        cases k with
        | zero => simp
        | succ m =>
          rw [Nat.add_sub_cancel]
          push_cast
          rw [mul_assoc, ← pow_succ]
          ring
    constructor
    · rintro ⟨B, hB, hpow⟩
      have hle1 : ‖lam₁‖ ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (B + 1) hgt
        have hk := hpow K
        rw [← hnorm_pow, hpow_nilp K] at hk
        by_cases hN0 : N = 0
        · rw [hN0, smul_zero, add_zero, norm_smul, norm_one, mul_one, norm_pow] at hk
          linarith
        · have hN_pos : 0 < ‖N‖ := norm_pos_iff.2 hN0
          obtain ⟨M_idx, hM_idx⟩ := exists_nat_gt ((B + 1 + ‖lam₁‖) / ‖N‖ + 1)
          let k := max K M_idx
          have hk' := hpow (k + 1)
          rw [← hnorm_pow, hpow_nilp (k + 1), Nat.add_sub_cancel, add_comm] at hk'
          have htri := norm_sub_norm_le ((((k + 1 : ℕ) : ℂ) * lam₁ ^ k) • N)
            (-(lam₁ ^ (k + 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))
          rw [sub_neg_eq_add, norm_neg, norm_smul, norm_smul, norm_one, mul_one,
            norm_mul, Complex.norm_natCast, norm_pow, norm_pow] at htri
          have h1pow : 1 ≤ ‖lam₁‖ ^ k := one_le_pow₀ hgt.le
          have hfactor : ((k + 1 : ℕ) : ℝ) * ‖lam₁‖ ^ k * ‖N‖ - ‖lam₁‖ ^ (k + 1) =
              ‖lam₁‖ ^ k * (((k + 1 : ℕ) : ℝ) * ‖N‖ - ‖lam₁‖) := by rw [pow_succ]; ring
          have hm1 : (B + 1 + ‖lam₁‖) / ‖N‖ < (k + 1 : ℕ) := by
            have hk_ge : (M_idx : ℝ) ≤ k := Nat.cast_le.2 (le_max_right K M_idx)
            have : (k : ℝ) < (k + 1 : ℕ) := by push_cast; linarith
            linarith
          have hm2 : B + 1 < ((k + 1 : ℕ) : ℝ) * ‖N‖ - ‖lam₁‖ := by
            have := (div_lt_iff₀ hN_pos).1 hm1; linarith
          nlinarith
      refine ⟨fun lam hlam ↦ (hroot lam).1 hlam |>.elim (· ▸ hle1) (· ▸ hle1),
        fun lam hlam hnorm1 ↦ ?_⟩
      have hlam_eq : lam = lam₁ := ((hroot lam).1 hlam).elim id id
      rw [hlam_eq] at hnorm1 ⊢
      have hN0 : N = 0 := by
        by_contra hN_ne
        have hN_pos : 0 < ‖N‖ := norm_pos_iff.2 hN_ne
        obtain ⟨k, hk⟩ := exists_nat_gt ((B + 2) / ‖N‖)
        have hpk := hpow (k + 1)
        rw [← hnorm_pow, hpow_nilp (k + 1), Nat.add_sub_cancel, add_comm] at hpk
        have htri := norm_sub_norm_le ((((k + 1 : ℕ) : ℂ) * lam₁ ^ k) • N)
          (-(lam₁ ^ (k + 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))
        rw [sub_neg_eq_add, norm_neg, norm_smul, norm_smul, norm_one, mul_one,
          norm_mul, Complex.norm_natCast, norm_pow, norm_pow, hnorm1, one_pow, one_pow,
          mul_one] at htri
        have hm1 : (B + 2) / ‖N‖ < (k + 1 : ℕ) := by
          have : (k : ℝ) < (k + 1 : ℕ) := by push_cast; linarith
          linarith
        have hm2 : B + 2 < ((k + 1 : ℕ) : ℝ) * ‖N‖ := (div_lt_iff₀ hN_pos).1 hm1
        linarith
      rw [isSemisimpleEigenvalue_iff,
        show Mc - lam₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) = N from rfl, hN0]
      simp
    · rintro ⟨hle1, hss⟩
      have h1 : ‖lam₁‖ ≤ 1 := hle1 lam₁ ((hroot lam₁).2 (Or.inl rfl))
      rcases lt_or_eq_of_le h1 with hlt | heq1
      · have hlim := tendsto_natCast_mul_pow_of_norm_lt_one (z := lam₁) hlt
        obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.1 hlim 1 zero_lt_one
        let B₀ := (Finset.range (K₀ + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ K₀)⟩
          (fun j ↦ (j : ℝ) * ‖lam₁‖ ^ j)
        have hB₀ : 0 ≤ B₀ :=
          (by simp : (0 : ℝ) ≤ (0 : ℕ) * ‖lam₁‖ ^ 0).trans
            (Finset.le_sup' (f := fun j : ℕ ↦ (j : ℝ) * ‖lam₁‖ ^ j)
              (Finset.mem_range.2 (Nat.zero_lt_succ K₀)))
        let B_seq := max B₀ 1
        have hseq_le (j : ℕ) : (j : ℝ) * ‖lam₁‖ ^ j ≤ B_seq := by
          by_cases hj : j ≤ K₀
          · exact (Finset.le_sup' (f := fun j : ℕ ↦ (j : ℝ) * ‖lam₁‖ ^ j)
              (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).trans (le_max_left _ _)
          · have hlt_j := hK₀ j (Nat.le_of_not_le hj)
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt_j
            exact hlt_j.le.trans (le_max_right _ _)
        let C_coeff := max 1 (B_seq / ‖lam₁‖)
        refine ⟨1 + C_coeff * ‖N‖ + 1, by positivity, fun k ↦ ?_⟩
        rw [← hnorm_pow, hpow_nilp k]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_one, mul_one, norm_pow, norm_smul, norm_mul, Complex.norm_natCast,
          norm_pow]
        have hpow1 : ‖lam₁‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hlt.le
        have hkn : (k : ℝ) * ‖lam₁‖ ^ (k - 1) ≤ C_coeff := by
          cases k with
          | zero => simp [C_coeff]
          | succ m =>
            rw [Nat.add_sub_cancel]
            by_cases hlam0 : lam₁ = 0
            · subst hlam0
              cases m with
              | zero => simp [C_coeff]
              | succ m' => simp [C_coeff]
            · have hlp : 0 < ‖lam₁‖ := norm_pos_iff.2 hlam0
              have hdiv : ((m + 1 : ℕ) : ℝ) * ‖lam₁‖ ^ m ≤ B_seq / ‖lam₁‖ := by
                rw [le_div_iff₀ hlp]
                calc ((m + 1 : ℕ) : ℝ) * ‖lam₁‖ ^ m * ‖lam₁‖
                    = ((m + 1 : ℕ) : ℝ) * ‖lam₁‖ ^ (m + 1) := by rw [pow_succ]; ring
                  _ ≤ B_seq := hseq_le (m + 1)
              exact hdiv.trans (le_max_right _ _)
        have hN_term : (k : ℝ) * ‖lam₁‖ ^ (k - 1) * ‖N‖ ≤ C_coeff * ‖N‖ :=
          mul_le_mul_of_nonneg_right hkn (norm_nonneg N)
        linarith
      · have hss1 : IsSemisimpleEigenvalue M lam₁ := hss lam₁ ((hroot lam₁).2 (Or.inl rfl)) heq1
        have hN0 : N = 0 := by
          ext i j
          have hker_eq : LinearMap.ker (N.mulVecLin ^ 2) = LinearMap.ker N.mulVecLin := hss1
          have hmem2 : Pi.single j (1 : ℂ) ∈ LinearMap.ker (N.mulVecLin ^ 2) := by
            rw [LinearMap.mem_ker, sq, mul_apply_eq_comp, Matrix.mulVecLin_apply,
              Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hN2, Matrix.zero_mulVec]
          rw [hker_eq, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem2
          simpa [Matrix.mulVec_single] using congrFun hmem2 i
        refine ⟨2, by norm_num, fun k ↦ ?_⟩
        rw [← hnorm_pow, hpow_nilp k, hN0, smul_zero, add_zero, norm_smul, norm_pow, heq1,
          one_pow, one_mul, norm_one]
        norm_num
  · have hd : lam₁ - lam₂ ≠ 0 := sub_ne_zero.2 heq
    let P₁ : Matrix (Fin 2) (Fin 2) ℂ := (lam₁ - lam₂)⁻¹ • (Mc - lam₂ • 1)
    let P₂ : Matrix (Fin 2) (Fin 2) ℂ := (lam₂ - lam₁)⁻¹ • (Mc - lam₁ • 1)
    have hcomm : (Mc - lam₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (Mc - lam₁ • 1) = 0 := by
      have ha : (Mc - lam₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (Mc - lam₁ • 1) =
          Mc * Mc - lam₁ • Mc - lam₂ • Mc + (lam₂ * lam₁) • 1 := by
        rw [sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, one_mul, mul_one, one_mul, smul_smul]
        abel
      have hb : (Mc - lam₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (Mc - lam₂ • 1) =
          Mc * Mc - lam₁ • Mc - lam₂ • Mc + (lam₂ * lam₁) • 1 := by
        rw [sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, one_mul, mul_one, one_mul, smul_smul, mul_comm lam₁ lam₂]
        abel
      rw [ha, ← hb, hch]
    have hP_sum : P₁ + P₂ = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [P₁, P₂] <;> field_simp [hd] <;> ring
    have hP12 : P₁ * P₂ = 0 := by
      calc P₁ * P₂ = (lam₁ - lam₂)⁻¹ • ((Mc - lam₂ • 1) * P₂) := Matrix.smul_mul _ _ _
        _ = (lam₁ - lam₂)⁻¹ • ((lam₂ - lam₁)⁻¹ • ((Mc - lam₂ • 1) * (Mc - lam₁ • 1))) := by
            dsimp only [P₂]; rw [Matrix.mul_smul]
        _ = 0 := by rw [hcomm, smul_zero, smul_zero]
    have hP21 : P₂ * P₁ = 0 := by
      calc P₂ * P₁ = (lam₂ - lam₁)⁻¹ • ((Mc - lam₁ • 1) * P₁) := Matrix.smul_mul _ _ _
        _ = (lam₂ - lam₁)⁻¹ • ((lam₁ - lam₂)⁻¹ • ((Mc - lam₁ • 1) * (Mc - lam₂ • 1))) := by
            dsimp only [P₁]; rw [Matrix.mul_smul]
        _ = 0 := by rw [hch, smul_zero, smul_zero]
    have hMcP1 : Mc * P₁ = lam₁ • P₁ := by
      have h0 : (Mc - lam₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * P₁ = 0 := by
        calc (Mc - lam₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * P₁
            = (lam₁ - lam₂)⁻¹ • ((Mc - lam₁ • 1) * (Mc - lam₂ • 1)) := by
                dsimp only [P₁]; exact Matrix.mul_smul _ _ _
          _ = 0 := by rw [hch, smul_zero]
      rw [sub_mul, Matrix.smul_mul, one_mul, sub_eq_zero] at h0
      exact h0
    have hMcP2 : Mc * P₂ = lam₂ • P₂ := by
      have h0 : (Mc - lam₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * P₂ = 0 := by
        calc (Mc - lam₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * P₂
            = (lam₂ - lam₁)⁻¹ • ((Mc - lam₂ • 1) * (Mc - lam₁ • 1)) := by
                dsimp only [P₂]; exact Matrix.mul_smul _ _ _
          _ = 0 := by rw [hcomm, smul_zero]
      rw [sub_mul, Matrix.smul_mul, one_mul, sub_eq_zero] at h0
      exact h0
    have hpow_diag2 (k : ℕ) : Mc ^ k = lam₁ ^ k • P₁ + lam₂ ^ k • P₂ := by
      induction k with
      | zero => simpa using hP_sum.symm
      | succ k ih =>
        have ht1 : Mc * (lam₁ ^ k • P₁) = lam₁ ^ (k + 1) • P₁ := by
          rw [Matrix.mul_smul, hMcP1, smul_smul, ← pow_succ]
        have ht2 : Mc * (lam₂ ^ k • P₂) = lam₂ ^ (k + 1) • P₂ := by
          rw [Matrix.mul_smul, hMcP2, smul_smul, ← pow_succ]
        calc Mc ^ (k + 1) = Mc * (lam₁ ^ k • P₁ + lam₂ ^ k • P₂) := by rw [pow_succ', ih]
          _ = Mc * (lam₁ ^ k • P₁) + Mc * (lam₂ ^ k • P₂) := mul_add _ _ _
          _ = lam₁ ^ (k + 1) • P₁ + lam₂ ^ (k + 1) • P₂ := by rw [ht1, ht2]
    have hP1_ne : P₁ ≠ 0 := by
      intro h0
      have hMc2 : Mc = lam₂ • 1 := by
        have h1 := congrArg ((lam₁ - lam₂) • ·) h0
        dsimp only [P₁] at h1
        rw [smul_smul, mul_inv_cancel₀ hd, one_smul, smul_zero, sub_eq_zero] at h1
        exact h1
      have heval1 := (hroot lam₁).2 (Or.inl rfl)
      rw [Matrix.eval_charpoly, hMc2] at heval1
      have hm : Matrix.scalar (Fin 2) lam₁ - lam₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          (lam₁ - lam₂) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hm, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, sq, mul_eq_zero,
        or_self] at heval1
      exact hd heval1
    have hP2_ne : P₂ ≠ 0 := by
      intro h0
      have hMc1 : Mc = lam₁ • 1 := by
        have h1 := congrArg ((lam₂ - lam₁) • ·) h0
        dsimp only [P₂] at h1
        rw [smul_smul, mul_inv_cancel₀ (sub_ne_zero.2 (Ne.symm heq)), one_smul, smul_zero,
          sub_eq_zero] at h1
        exact h1
      have heval2 := (hroot lam₂).2 (Or.inr rfl)
      rw [Matrix.eval_charpoly, hMc1] at heval2
      have hm : Matrix.scalar (Fin 2) lam₂ - lam₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          (lam₂ - lam₁) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hm, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, sq, mul_eq_zero,
        or_self] at heval2
      exact sub_ne_zero.2 (Ne.symm heq) heval2
    have hP1_sq : P₁ * P₁ = P₁ := by
      calc P₁ * P₁ = P₁ * (P₁ + P₂) := by rw [mul_add, hP12, add_zero]
        _ = P₁ := by rw [hP_sum, mul_one]
    have hP2_sq : P₂ * P₂ = P₂ := by
      calc P₂ * P₂ = P₂ * (P₁ + P₂) := by rw [mul_add, hP21, zero_add]
        _ = P₂ := by rw [hP_sum, mul_one]
    have hpow_P1 (k : ℕ) : Mc ^ k * P₁ = lam₁ ^ k • P₁ := by
      calc Mc ^ k * P₁ = (lam₁ ^ k • P₁ + lam₂ ^ k • P₂) * P₁ := by rw [hpow_diag2 k]
        _ = (lam₁ ^ k • P₁) * P₁ + (lam₂ ^ k • P₂) * P₁ := add_mul _ _ _
        _ = lam₁ ^ k • (P₁ * P₁) + lam₂ ^ k • (P₂ * P₁) := by
            rw [Matrix.smul_mul (lam₁ ^ k) P₁ P₁, Matrix.smul_mul (lam₂ ^ k) P₂ P₁]
        _ = lam₁ ^ k • P₁ := by rw [hP1_sq, hP21, smul_zero, add_zero]
    have hpow_P2 (k : ℕ) : Mc ^ k * P₂ = lam₂ ^ k • P₂ := by
      calc Mc ^ k * P₂ = (lam₁ ^ k • P₁ + lam₂ ^ k • P₂) * P₂ := by rw [hpow_diag2 k]
        _ = (lam₁ ^ k • P₁) * P₂ + (lam₂ ^ k • P₂) * P₂ := add_mul _ _ _
        _ = lam₁ ^ k • (P₁ * P₂) + lam₂ ^ k • (P₂ * P₂) := by
            rw [Matrix.smul_mul (lam₁ ^ k) P₁ P₂, Matrix.smul_mul (lam₂ ^ k) P₂ P₂]
        _ = lam₂ ^ k • P₂ := by rw [hP12, hP2_sq, smul_zero, zero_add]
    have hss_all (lam : ℂ) (hlam : Mc.charpoly.eval lam = 0) : IsSemisimpleEigenvalue M lam := by
      have hd2 : lam₂ - lam₁ ≠ 0 := sub_ne_zero.2 (Ne.symm heq)
      rcases (hroot lam).1 hlam with h | h
      · rw [h]
        have hfac1 : Mc - lam₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) = (lam₂ - lam₁) • P₂ := by
          ext i j
          simp only [P₂, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          fin_cases i <;> fin_cases j <;> simp <;> field_simp [hd2]
        change LinearMap.ker ((Mc - lam₁ • 1).mulVecLin ^ 2) =
          LinearMap.ker (Mc - lam₁ • 1).mulVecLin
        ext v
        simp only [LinearMap.mem_ker, sq, mul_apply_eq_comp, Matrix.mulVecLin_apply, hfac1,
          Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
        rw [smul_eq_zero_iff_right hd2, Matrix.smul_mul, hP2_sq, Matrix.smul_mulVec,
          smul_eq_zero_iff_right hd2]
      · rw [h]
        have hfac2 : Mc - lam₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ) = (lam₁ - lam₂) • P₁ := by
          ext i j
          simp only [P₁, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          fin_cases i <;> fin_cases j <;> simp <;> field_simp [hd]
        change LinearMap.ker ((Mc - lam₂ • 1).mulVecLin ^ 2) =
          LinearMap.ker (Mc - lam₂ • 1).mulVecLin
        ext v
        simp only [LinearMap.mem_ker, sq, mul_apply_eq_comp, Matrix.mulVecLin_apply, hfac2,
          Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
        rw [smul_eq_zero_iff_right hd, Matrix.smul_mul, hP1_sq, Matrix.smul_mulVec,
          smul_eq_zero_iff_right hd]
    constructor
    · rintro ⟨B, hB, hpow⟩
      refine ⟨fun lam hlam ↦ ?_, fun lam hlam _ ↦ hss_all lam hlam⟩
      rcases (hroot lam).1 hlam with h | h
      · rw [h]
        by_contra hgt; push Not at hgt
        obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (B + 1) hgt
        have hk := hpow K
        have h1 : ‖lam₁‖ ^ K * ‖P₁‖ ≤ ‖M ^ K‖ * ‖P₁‖ := by
          rw [← norm_pow, ← norm_smul, ← hpow_P1 K, ← hnorm_pow]; exact norm_mul_le _ _
        have hleB := le_of_mul_le_mul_right
          (h1.trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))) (norm_pos_iff.2 hP1_ne)
        linarith
      · rw [h]
        by_contra hgt; push Not at hgt
        obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (B + 1) hgt
        have hk := hpow K
        have h2 : ‖lam₂‖ ^ K * ‖P₂‖ ≤ ‖M ^ K‖ * ‖P₂‖ := by
          rw [← norm_pow, ← norm_smul, ← hpow_P2 K, ← hnorm_pow]; exact norm_mul_le _ _
        have hleB := le_of_mul_le_mul_right
          (h2.trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))) (norm_pos_iff.2 hP2_ne)
        linarith
    · rintro ⟨hle_all, _⟩
      have h1 : ‖lam₁‖ ≤ 1 := hle_all lam₁ ((hroot lam₁).2 (Or.inl rfl))
      have h2 : ‖lam₂‖ ≤ 1 := hle_all lam₂ ((hroot lam₂).2 (Or.inr rfl))
      refine ⟨‖P₁‖ + ‖P₂‖ + 1, by positivity, fun k ↦ ?_⟩
      rw [← hnorm_pow, hpow_diag2 k]
      have hn1 : ‖lam₁ ^ k • P₁‖ ≤ ‖P₁‖ := by
        rw [norm_smul, norm_pow]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h1)
      have hn2 : ‖lam₂ ^ k • P₂‖ ≤ ‖P₂‖ := by
        rw [norm_smul, norm_pow]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h2)
      exact (norm_add_le _ _).trans (by linarith)

private lemma fin_two_complex_pow_tendsto_zero_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Tendsto (fun k : ℕ ↦ ‖M ^ k‖) atTop (𝓝 0) ↔
      ∀ lam : ℂ, (M.map Complex.ofReal).charpoly.eval lam = 0 → ‖lam‖ < 1 := by
  let Mc : Matrix (Fin 2) (Fin 2) ℂ := M.map Complex.ofReal
  obtain ⟨lam₁, lam₂, hfac, hch⟩ := fin_two_charpoly_factor Mc
  have hroot (lam : ℂ) : Mc.charpoly.eval lam = 0 ↔ lam = lam₁ ∨ lam = lam₂ := by
    rw [hfac, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C, mul_eq_zero, sub_eq_zero,
      sub_eq_zero]
  have hnorm_pow (k : ℕ) : ‖Mc ^ k‖ = ‖M ^ k‖ := by
    have hmp : (M ^ k).map Complex.ofReal = Mc ^ k :=
      Complex.ofRealHom.mapMatrix.map_pow M k
    rw [← hmp, norm_matrix_map_ofReal]
  by_cases heq : lam₁ = lam₂
  · subst heq
    let N : Matrix (Fin 2) (Fin 2) ℂ := Mc - lam₁ • 1
    have hN2 : N * N = 0 := hch
    have hpow_nilp (k : ℕ) : Mc ^ k = lam₁ ^ k • 1 + ((k : ℂ) * lam₁ ^ (k - 1)) • N := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, show Mc = lam₁ • 1 + N by simp [N]]
        have hstep_alg : (lam₁ ^ k • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
              ((k : ℂ) * lam₁ ^ (k - 1)) • N) * (lam₁ • 1 + N) =
            (lam₁ ^ k * lam₁) • 1 + (lam₁ ^ k + (k : ℂ) * lam₁ ^ (k - 1) * lam₁) • N := by
          simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
            hN2, smul_zero, add_zero, smul_smul, add_smul, add_assoc]
          rw [mul_comm lam₁ ((k : ℂ) * lam₁ ^ (k - 1)), mul_comm lam₁ (lam₁ ^ k),
            add_comm (((k : ℂ) * lam₁ ^ (k - 1) * lam₁) • N)]
        rw [hstep_alg, ← pow_succ, Nat.add_sub_cancel]
        congr 2
        cases k with
        | zero => simp
        | succ m =>
          rw [Nat.add_sub_cancel]
          push_cast
          rw [mul_assoc, ← pow_succ]
          ring
    constructor
    · intro hlim lam hlam
      have hlam_eq : lam = lam₁ := ((hroot lam).1 hlam).elim id id
      rw [hlam_eq]
      by_contra hge; push Not at hge
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hlim 1 zero_lt_one
      by_cases hN0 : N = 0
      · have hk := hK (K + 1) (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← hnorm_pow,
          hpow_nilp (K + 1), hN0, smul_zero, add_zero, norm_smul, norm_one, mul_one,
          norm_pow] at hk
        linarith [one_le_pow₀ (n := K + 1) hge]
      · have hN_pos : 0 < ‖N‖ := norm_pos_iff.2 hN0
        obtain ⟨M_idx, hM_idx⟩ := exists_nat_gt ((1 + ‖lam₁‖) / ‖N‖ + 1)
        let k := max K M_idx
        have hk' := hK (k + 1) (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← hnorm_pow,
          hpow_nilp (k + 1), Nat.add_sub_cancel, add_comm] at hk'
        have htri' := norm_sub_norm_le ((((k + 1 : ℕ) : ℂ) * lam₁ ^ k) • N)
          (-(lam₁ ^ (k + 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))
        rw [sub_neg_eq_add, norm_neg, norm_smul, norm_smul, norm_one, mul_one,
          norm_mul, Complex.norm_natCast, norm_pow, norm_pow] at htri'
        have h1pow : 1 ≤ ‖lam₁‖ ^ k := one_le_pow₀ hge
        have hfactor : ((k + 1 : ℕ) : ℝ) * ‖lam₁‖ ^ k * ‖N‖ - ‖lam₁‖ ^ (k + 1) =
            ‖lam₁‖ ^ k * (((k + 1 : ℕ) : ℝ) * ‖N‖ - ‖lam₁‖) := by rw [pow_succ]; ring
        have hm1 : (1 + ‖lam₁‖) / ‖N‖ < (k + 1 : ℕ) := by
          have hk_ge : (M_idx : ℝ) ≤ k := Nat.cast_le.2 (le_max_right K M_idx)
          have : (k : ℝ) < (k + 1 : ℕ) := by push_cast; linarith
          linarith
        have hm2 : 1 < ((k + 1 : ℕ) : ℝ) * ‖N‖ - ‖lam₁‖ := by
          have := (div_lt_iff₀ hN_pos).1 hm1; linarith
        nlinarith
    · intro hlt_all
      have hlt1 : ‖lam₁‖ < 1 := hlt_all lam₁ ((hroot lam₁).2 (Or.inl rfl))
      by_cases hlam0 : lam₁ = 0
      · subst hlam0
        exact tendsto_atTop_of_eventually_const (i₀ := 2) fun k hk ↦ by
          rw [← hnorm_pow, hpow_nilp k]; simp [show k ≠ 0 by omega, show k - 1 ≠ 0 by omega]
      · have hlam_pos : 0 < ‖lam₁‖ := norm_pos_iff.2 hlam0
        have hbound (k : ℕ) : ‖M ^ (k + 1)‖ ≤
            ‖lam₁‖ ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * ‖lam₁‖ ^ k * ‖N‖ := by
          rw [← hnorm_pow, hpow_nilp (k + 1), Nat.add_sub_cancel]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_pow, norm_one, mul_one, norm_smul, norm_mul, Complex.norm_natCast,
            norm_pow]
        have ht1 : Tendsto (fun k : ℕ ↦ ‖lam₁‖ ^ (k + 1)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt1).comp
            (tendsto_add_atTop_nat 1)
        have ht2 : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖lam₁‖ ^ k * ‖N‖) atTop (𝓝 0) := by
          have hsc := (tendsto_natCast_mul_pow_of_norm_lt_one (z := lam₁) hlt1).comp
            (tendsto_add_atTop_nat 1)
          rw [show (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖lam₁‖ ^ k * ‖N‖) =
              fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) * ‖lam₁‖ ^ (k + 1)) * (‖N‖ / ‖lam₁‖) by
            ext k; rw [pow_succ]; field_simp [hlam_pos.ne']]
          simpa using hsc.mul_const (‖N‖ / ‖lam₁‖)
        exact (tendsto_add_atTop_iff_nat 1).1
          (squeeze_zero (fun k ↦ norm_nonneg _) hbound (by simpa using ht1.add ht2))
  · have hd : lam₁ - lam₂ ≠ 0 := sub_ne_zero.2 heq
    let P₁ : Matrix (Fin 2) (Fin 2) ℂ := (lam₁ - lam₂)⁻¹ • (Mc - lam₂ • 1)
    let P₂ : Matrix (Fin 2) (Fin 2) ℂ := (lam₂ - lam₁)⁻¹ • (Mc - lam₁ • 1)
    have hcomm : (Mc - lam₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (Mc - lam₁ • 1) = 0 := by
      have ha : (Mc - lam₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (Mc - lam₁ • 1) =
          Mc * Mc - lam₁ • Mc - lam₂ • Mc + (lam₂ * lam₁) • 1 := by
        rw [sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, one_mul, mul_one, one_mul, smul_smul]
        abel
      have hb : (Mc - lam₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (Mc - lam₂ • 1) =
          Mc * Mc - lam₁ • Mc - lam₂ • Mc + (lam₂ * lam₁) • 1 := by
        rw [sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, one_mul, mul_one, one_mul, smul_smul, mul_comm lam₁ lam₂]
        abel
      rw [ha, ← hb, hch]
    have hP_sum : P₁ + P₂ = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [P₁, P₂] <;> field_simp [hd] <;> ring
    have hP12 : P₁ * P₂ = 0 := by
      calc P₁ * P₂ = (lam₁ - lam₂)⁻¹ • ((Mc - lam₂ • 1) * P₂) := Matrix.smul_mul _ _ _
        _ = (lam₁ - lam₂)⁻¹ • ((lam₂ - lam₁)⁻¹ • ((Mc - lam₂ • 1) * (Mc - lam₁ • 1))) := by
            dsimp only [P₂]; rw [Matrix.mul_smul]
        _ = 0 := by rw [hcomm, smul_zero, smul_zero]
    have hP21 : P₂ * P₁ = 0 := by
      calc P₂ * P₁ = (lam₂ - lam₁)⁻¹ • ((Mc - lam₁ • 1) * P₁) := Matrix.smul_mul _ _ _
        _ = (lam₂ - lam₁)⁻¹ • ((lam₁ - lam₂)⁻¹ • ((Mc - lam₁ • 1) * (Mc - lam₂ • 1))) := by
            dsimp only [P₁]; rw [Matrix.mul_smul]
        _ = 0 := by rw [hch, smul_zero, smul_zero]
    have hMcP1 : Mc * P₁ = lam₁ • P₁ := by
      have h0 : (Mc - lam₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * P₁ = 0 := by
        calc (Mc - lam₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * P₁
            = (lam₁ - lam₂)⁻¹ • ((Mc - lam₁ • 1) * (Mc - lam₂ • 1)) := by
                dsimp only [P₁]; exact Matrix.mul_smul _ _ _
          _ = 0 := by rw [hch, smul_zero]
      rw [sub_mul, Matrix.smul_mul, one_mul, sub_eq_zero] at h0
      exact h0
    have hMcP2 : Mc * P₂ = lam₂ • P₂ := by
      have h0 : (Mc - lam₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * P₂ = 0 := by
        calc (Mc - lam₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * P₂
            = (lam₂ - lam₁)⁻¹ • ((Mc - lam₂ • 1) * (Mc - lam₁ • 1)) := by
                dsimp only [P₂]; exact Matrix.mul_smul _ _ _
          _ = 0 := by rw [hcomm, smul_zero]
      rw [sub_mul, Matrix.smul_mul, one_mul, sub_eq_zero] at h0
      exact h0
    have hpow_diag2 (k : ℕ) : Mc ^ k = lam₁ ^ k • P₁ + lam₂ ^ k • P₂ := by
      induction k with
      | zero => simpa using hP_sum.symm
      | succ k ih =>
        have ht1 : Mc * (lam₁ ^ k • P₁) = lam₁ ^ (k + 1) • P₁ := by
          rw [Matrix.mul_smul, hMcP1, smul_smul, ← pow_succ]
        have ht2 : Mc * (lam₂ ^ k • P₂) = lam₂ ^ (k + 1) • P₂ := by
          rw [Matrix.mul_smul, hMcP2, smul_smul, ← pow_succ]
        calc Mc ^ (k + 1) = Mc * (lam₁ ^ k • P₁ + lam₂ ^ k • P₂) := by rw [pow_succ', ih]
          _ = Mc * (lam₁ ^ k • P₁) + Mc * (lam₂ ^ k • P₂) := mul_add _ _ _
          _ = lam₁ ^ (k + 1) • P₁ + lam₂ ^ (k + 1) • P₂ := by rw [ht1, ht2]
    have hP1_ne : P₁ ≠ 0 := by
      intro h0
      have hMc2 : Mc = lam₂ • 1 := by
        have h1 := congrArg ((lam₁ - lam₂) • ·) h0
        dsimp only [P₁] at h1
        rw [smul_smul, mul_inv_cancel₀ hd, one_smul, smul_zero, sub_eq_zero] at h1
        exact h1
      have heval1 := (hroot lam₁).2 (Or.inl rfl)
      rw [Matrix.eval_charpoly, hMc2] at heval1
      have hm : Matrix.scalar (Fin 2) lam₁ - lam₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          (lam₁ - lam₂) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hm, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, sq, mul_eq_zero,
        or_self] at heval1
      exact hd heval1
    have hP2_ne : P₂ ≠ 0 := by
      intro h0
      have hMc1 : Mc = lam₁ • 1 := by
        have h1 := congrArg ((lam₂ - lam₁) • ·) h0
        dsimp only [P₂] at h1
        rw [smul_smul, mul_inv_cancel₀ (sub_ne_zero.2 (Ne.symm heq)), one_smul, smul_zero,
          sub_eq_zero] at h1
        exact h1
      have heval2 := (hroot lam₂).2 (Or.inr rfl)
      rw [Matrix.eval_charpoly, hMc1] at heval2
      have hm : Matrix.scalar (Fin 2) lam₂ - lam₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          (lam₂ - lam₁) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hm, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, sq, mul_eq_zero,
        or_self] at heval2
      exact sub_ne_zero.2 (Ne.symm heq) heval2
    have hpow_P1 (k : ℕ) : Mc ^ k * P₁ = lam₁ ^ k • P₁ := by
      have hsq : P₁ * P₁ = P₁ := by
        calc P₁ * P₁ = P₁ * (P₁ + P₂) := by rw [mul_add, hP12, add_zero]
          _ = P₁ := by rw [hP_sum, mul_one]
      calc Mc ^ k * P₁ = (lam₁ ^ k • P₁ + lam₂ ^ k • P₂) * P₁ := by rw [hpow_diag2 k]
        _ = (lam₁ ^ k • P₁) * P₁ + (lam₂ ^ k • P₂) * P₁ := add_mul _ _ _
        _ = lam₁ ^ k • (P₁ * P₁) + lam₂ ^ k • (P₂ * P₁) := by
            rw [Matrix.smul_mul (lam₁ ^ k) P₁ P₁, Matrix.smul_mul (lam₂ ^ k) P₂ P₁]
        _ = lam₁ ^ k • P₁ := by rw [hsq, hP21, smul_zero, add_zero]
    have hpow_P2 (k : ℕ) : Mc ^ k * P₂ = lam₂ ^ k • P₂ := by
      have hsq : P₂ * P₂ = P₂ := by
        calc P₂ * P₂ = P₂ * (P₁ + P₂) := by rw [mul_add, hP21, zero_add]
          _ = P₂ := by rw [hP_sum, mul_one]
      calc Mc ^ k * P₂ = (lam₁ ^ k • P₁ + lam₂ ^ k • P₂) * P₂ := by rw [hpow_diag2 k]
        _ = (lam₁ ^ k • P₁) * P₂ + (lam₂ ^ k • P₂) * P₂ := add_mul _ _ _
        _ = lam₁ ^ k • (P₁ * P₂) + lam₂ ^ k • (P₂ * P₂) := by
            rw [Matrix.smul_mul (lam₁ ^ k) P₁ P₂, Matrix.smul_mul (lam₂ ^ k) P₂ P₂]
        _ = lam₂ ^ k • P₂ := by rw [hP12, hsq, smul_zero, zero_add]
    constructor
    · intro hlim lam hlam
      rcases (hroot lam).1 hlam with h | h
      · rw [h]
        by_contra hgt; push Not at hgt
        obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hlim 1 zero_lt_one
        have hk := hK K le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk
        have h1 : ‖lam₁‖ ^ K * ‖P₁‖ ≤ ‖M ^ K‖ * ‖P₁‖ := by
          rw [← norm_pow, ← norm_smul, ← hpow_P1 K, ← hnorm_pow]; exact norm_mul_le _ _
        have hle1 := le_of_mul_le_mul_right h1 (norm_pos_iff.2 hP1_ne)
        linarith [one_le_pow₀ (n := K) hgt]
      · rw [h]
        by_contra hgt; push Not at hgt
        obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hlim 1 zero_lt_one
        have hk := hK K le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk
        have h2 : ‖lam₂‖ ^ K * ‖P₂‖ ≤ ‖M ^ K‖ * ‖P₂‖ := by
          rw [← norm_pow, ← norm_smul, ← hpow_P2 K, ← hnorm_pow]; exact norm_mul_le _ _
        have hle2 := le_of_mul_le_mul_right h2 (norm_pos_iff.2 hP2_ne)
        linarith [one_le_pow₀ (n := K) hgt]
    · intro hlt_all
      have h1 : ‖lam₁‖ < 1 := hlt_all lam₁ ((hroot lam₁).2 (Or.inl rfl))
      have h2 : ‖lam₂‖ < 1 := hlt_all lam₂ ((hroot lam₂).2 (Or.inr rfl))
      have hbound (k : ℕ) : ‖M ^ k‖ ≤ ‖lam₁‖ ^ k * ‖P₁‖ + ‖lam₂‖ ^ k * ‖P₂‖ := by
        rw [← hnorm_pow, hpow_diag2 k]
        exact (norm_add_le _ _).trans (by simp [norm_smul, norm_pow])
      have ht1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h1).mul_const ‖P₁‖
      have ht2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h2).mul_const ‖P₂‖
      exact squeeze_zero (fun k ↦ norm_nonneg _) hbound (by simpa using ht1.add ht2)

/-! ### 3. Main Floquet Multiplier Stability Theorems (Theorem 4.1) -/

/-- **Repaired Theorem 4.1(i): Uniform stability criterion for planar periodic linear systems.**
For a continuous `T`-periodic matrix path `A : ℝ → Matrix (Fin 2) (Fin 2) ℝ` (`0 < T`), the
trivial solution of `X' = A(t)X` is uniformly stable on `[0, ∞)` if and only if every Floquet
multiplier `λ : ℂ` satisfies `‖λ‖ ≤ 1` and every Floquet multiplier with `‖λ‖ = 1` is a
semisimple eigenvalue of `TauCeti.monodromyOp A T 0`. -/
theorem thm4_1_part1_repaired {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hA : Continuous A)
    {T : ℝ} (hT : 0 < T) (hper : Function.Periodic A T) :
    IsUniformlyStableNonaut (linearField A) 0 ↔
      (∀ lam : ℂ, IsFloquetMultiplierN A T lam → ‖lam‖ ≤ 1) ∧
        (∀ lam : ℂ, IsFloquetMultiplierN A T lam → ‖lam‖ = 1 →
          IsSemisimpleEigenvalue (TauCeti.monodromyOp A T 0) lam) :=
  (bounded_monodromy_pow_iff_uniformlyStable hA hT hper).trans
    (fin_two_complex_pow_bounded_iff (TauCeti.isUnit_monodromyOp hA T 0))

/-- **Theorem 4.1(ii): Uniform asymptotic stability criterion for planar periodic linear systems.**
For a continuous `T`-periodic matrix path `A : ℝ → Matrix (Fin 2) (Fin 2) ℝ` (`0 < T`), the
trivial solution of `X' = A(t)X` is uniformly asymptotically stable on `[0, ∞)` if and only if
every Floquet multiplier `λ : ℂ` satisfies `‖λ‖ < 1`. -/
theorem thm4_1_part2 {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hA : Continuous A)
    {T : ℝ} (hT : 0 < T) (hper : Function.Periodic A T) :
    IsUniformlyAsymptoticallyStableNonaut (linearField A) 0 ↔
      ∀ lam : ℂ, IsFloquetMultiplierN A T lam → ‖lam‖ < 1 :=
  (tendsto_monodromy_pow_iff_uniformlyAsymptoticallyStable hA hT hper).trans
    (fin_two_complex_pow_tendsto_zero_iff (TauCeti.monodromyOp A T 0))

end Papers.arxiv_1705_02373
