module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu You, "Approximation and bounds for the
   Wallis ratio", arXiv:1712.02107v1, https://arxiv.org/abs/1712.02107. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1712_02107.Defs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs

import Papers.arxiv_1712_02107.MorticiLemma
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Multiple-Correction Asymptotic Expansion and Theorem 1

Section 2 and Theorem 1 of Xu You's *Approximation and bounds for the Wallis ratio*
(`arXiv:1712.02107v1`), proved under standard Lean axioms: null convergence of `u0..u3`,
10th-order expansion of `u0 n - u0 (n + 1)`, Mortici-lemma characterization of `(cfA1..cfB3)`
across Steps 1–4, leading asymptotics of `u0..u3`, and `theorem_1` (`O(n⁻⁹)` relative error).

## Main declarations

* `tendsto_u0_zero`, `tendsto_u1Param_zero`, `tendsto_u1_zero`, `tendsto_u2Param_zero`,
  `tendsto_u2_zero`, `tendsto_u3Param_zero`, `tendsto_u3_zero`, `u0_sub_u0_succ_expansion`.
* `tendsto_rpow_four_mul_u0_sub_succ`, `tendsto_rpow_three_mul_u0`, `u0_isBigO`,
  `u1Param_sub_u1Param_succ_expansion`, `u1Param_fastest_iff`, `tendsto_rpow_six_mul_u1_sub_succ`,
  `tendsto_rpow_five_mul_u1`, `u1_isBigO`.
* `u2Param_fastest_iff`, `tendsto_rpow_eight_mul_u2_sub_succ`, `tendsto_rpow_seven_mul_u2`,
  `u2_isBigO`, `u3Param_fastest_iff`, `tendsto_rpow_ten_mul_u3_sub_succ`,
  `tendsto_rpow_nine_mul_u3`, `u3_isBigO`, `theorem_1`,
  `wallisRatio_sub_sigmaApprox_div_isBigO`, `tendsto_rpow_nine_mul_relErr_sigmaApprox`.

## Source correspondence

`main.tex` (`arXiv:1712.02107v1`): Section 2 (`tendsto_u0_zero`–`u3_isBigO`); Section 1,
Theorem 1 (`theorem_1`–`tendsto_rpow_nine_mul_relErr_sigmaApprox`).
-/

public section

namespace Papers.arxiv_1712_02107

open Filter Asymptotics
open scoped Topology

/-! ### Section 1: Null convergence of remainder sequences -/

private lemma wallisRatio_eq_stirling_div_sqrt {n : ℕ} (hn : 1 ≤ n) :
    wallisRatio n = (Stirling.stirlingSeq (2 * n) / Stirling.stirlingSeq n ^ 2) / Real.sqrt n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [wallisRatio_eq_factorial_ratio, Stirling.stirlingSeq, Stirling.stirlingSeq,
    show Real.sqrt (2 * ((2 * n : ℕ) : ℝ)) = 2 * Real.sqrt (n : ℝ) by
      rw [show (2 * ((2 * n : ℕ) : ℝ)) = (2 : ℝ) ^ 2 * (n : ℝ) by push_cast; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)],
    show (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n) =
        (2 : ℝ) ^ (2 * n) * ((n : ℝ) / Real.exp 1) ^ (2 * n) by
      rw [show ((2 * n : ℕ) : ℝ) / Real.exp 1 = 2 * ((n : ℝ) / Real.exp 1) by push_cast; ring,
        mul_pow],
    div_pow (n.factorial : ℝ), mul_pow,
    show (((n : ℝ) / Real.exp 1) ^ n) ^ 2 = ((n : ℝ) / Real.exp 1) ^ (2 * n) by
      rw [← pow_mul, mul_comm n 2], Real.sq_sqrt (by positivity)]
  field_simp [(Real.sqrt_pos.mpr hn_pos).ne', (by positivity : (2 : ℝ) ^ (2 * n) ≠ 0),
    (by positivity : ((n : ℝ) / Real.exp 1) ^ (2 * n) ≠ 0),
    (by positivity : (n.factorial : ℝ) ^ 2 ≠ 0)]; simp [Real.sq_sqrt hn_pos.le]

/-- Convergence of the initial remainder sequence `u0 n → 0` as `n → ∞`. -/
theorem tendsto_u0_zero : Filter.Tendsto u0 Filter.atTop (nhds 0) := by
  have hu0_eq : ∀ᶠ n : ℕ in atTop, u0 n =
      Real.log (Stirling.stirlingSeq (2 * n) / Stirling.stirlingSeq n ^ 2) -
        Real.log (Real.sqrt (Real.exp 1 / Real.pi)) -
        ((n : ℝ) + 1 / 3) * Real.log (1 - 1 / (2 * ((n : ℝ) + 1 / 3))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hst_n := lt_of_lt_of_le (Real.sqrt_pos.mpr Real.pi_pos)
      (Stirling.sqrt_pi_le_stirlingSeq (Nat.ne_of_gt hn))
    have hst_2n := lt_of_lt_of_le (Real.sqrt_pos.mpr Real.pi_pos)
      (Stirling.sqrt_pi_le_stirlingSeq (by omega : 2 * n ≠ 0))
    rw [u0_def, show Real.log (wallisRatio n) =
        Real.log (Stirling.stirlingSeq (2 * n) / Stirling.stirlingSeq n ^ 2) -
          Real.log (Real.sqrt (n : ℝ)) by
        rw [wallisRatio_eq_stirling_div_sqrt hn,
          Real.log_div (by positivity) (Real.sqrt_pos.mpr hn_pos).ne'],
      show (1 / 2 : ℝ) * Real.log (1 / (n : ℝ)) = -Real.log (Real.sqrt (n : ℝ)) by
        rw [Real.log_div one_ne_zero hn_pos.ne', Real.log_one, zero_sub,
          Real.sqrt_eq_rpow, Real.log_rpow hn_pos]; ring]; ring
  have hst_ratio : Tendsto (fun n : ℕ ↦ Stirling.stirlingSeq (2 * n) / Stirling.stirlingSeq n ^ 2)
      atTop (nhds (1 / Real.sqrt Real.pi)) := by
    rw [← show Real.sqrt Real.pi / Real.sqrt Real.pi ^ 2 = 1 / Real.sqrt Real.pi by
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']]
    exact (Stirling.tendsto_stirlingSeq_sqrt_pi.comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hn ↦ by omega⟩)).div
      (Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2)
      (pow_ne_zero 2 (Real.sqrt_pos.mpr Real.pi_pos).ne')
  have hconst : Real.log (Real.sqrt (Real.exp 1 / Real.pi)) =
      1 / 2 + Real.log (1 / Real.sqrt Real.pi) := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow (div_pos (Real.exp_pos 1) Real.pi_pos),
      Real.log_div (Real.exp_pos 1).ne' Real.pi_pos.ne', Real.log_exp,
      Real.log_div one_ne_zero (Real.sqrt_pos.mpr Real.pi_pos).ne', Real.log_one, zero_sub,
      Real.sqrt_eq_rpow, Real.log_rpow Real.pi_pos]; ring
  have hlog_mid : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) + 1 / 3) * Real.log (1 - 1 / (2 * ((n : ℝ) + 1 / 3))))
      atTop (nhds (-1 / 2)) :=
    ((Real.tendsto_mul_log_one_add_div_atTop (-1 / 2)).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 / 3 : ℝ))))).congr
      fun n ↦ by
        simp only [Function.comp_apply]; congr 2
        field_simp [show (n : ℝ) + 1 / 3 ≠ 0 by positivity]; ring
  have hsub := (((Real.continuousAt_log (div_pos one_pos
    (Real.sqrt_pos.mpr Real.pi_pos)).ne').tendsto.comp hst_ratio).sub
    (tendsto_const_nhds (x := Real.log (Real.sqrt (Real.exp 1 / Real.pi))))).sub hlog_mid
  rw [show Real.log (1 / Real.sqrt Real.pi) - Real.log (Real.sqrt (Real.exp 1 / Real.pi)) -
    (-1 / 2) = 0 by rw [hconst]; ring] at hsub
  exact hsub.congr' (hu0_eq.mono fun _ h ↦ h.symm)

private lemma tendsto_const_div_add_tendsto_zero {r : ℕ → ℝ} (hr : Tendsto r atTop (nhds 0))
    (a b : ℝ) : Tendsto (fun n : ℕ ↦ a / ((n : ℝ) + b + r n)) atTop (nhds 0) :=
  ((tendsto_const_nhds (x := a)).div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add ((tendsto_const_nhds (x := b)).add hr))).congr
    fun _ ↦ by simp [add_assoc]

private lemma tendsto_div_add_const_zero (a b : ℝ) :
    Tendsto (fun n : ℕ ↦ a / ((n : ℝ) + b)) atTop (nhds 0) := by
  simpa using tendsto_const_div_add_tendsto_zero tendsto_const_nhds a b
private lemma tendsto_inv_sq_zero : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide) |>.comp tendsto_natCast_atTop_atTop)
private lemma tendsto_u_sub_zero {cf : ℕ → ℝ} (h : Tendsto cf atTop (nhds 0)) :
    Tendsto (fun n ↦ u0 n - cf n) atTop (nhds 0) := by simpa using tendsto_u0_zero.sub h

/-- Convergence `u1Param a₁ b₁ n → 0` for arbitrary parameters `a₁, b₁ : ℝ`. -/
theorem tendsto_u1Param_zero (a₁ b₁ : ℝ) :
    Filter.Tendsto (u1Param a₁ b₁) Filter.atTop (nhds 0) :=
  tendsto_u_sub_zero (by simpa [cf1Param_def, mul_zero] using
    tendsto_inv_sq_zero.mul (tendsto_div_add_const_zero a₁ b₁))

/-- Convergence `u1 n → 0`. -/
theorem tendsto_u1_zero : Filter.Tendsto u1 Filter.atTop (nhds 0) := tendsto_u1Param_zero cfA1 cfB1

/-- Convergence `u2Param a₂ b₂ n → 0` for arbitrary parameters `a₂, b₂ : ℝ`. -/
theorem tendsto_u2Param_zero (a₂ b₂ : ℝ) :
    Filter.Tendsto (u2Param a₂ b₂) Filter.atTop (nhds 0) :=
  tendsto_u_sub_zero (by
    simpa [cf2Param_def, mul_zero] using tendsto_inv_sq_zero.mul
      (tendsto_const_div_add_tendsto_zero (tendsto_div_add_const_zero a₂ b₂) cfA1 cfB1))

/-- Convergence `u2 n → 0`. -/
theorem tendsto_u2_zero : Filter.Tendsto u2 Filter.atTop (nhds 0) := tendsto_u2Param_zero cfA2 cfB2

/-- Convergence `u3Param a₃ b₃ n → 0` for arbitrary parameters `a₃, b₃ : ℝ`. -/
theorem tendsto_u3Param_zero (a₃ b₃ : ℝ) :
    Filter.Tendsto (u3Param a₃ b₃) Filter.atTop (nhds 0) :=
  tendsto_u_sub_zero (by
    simpa [cf3Param_def, mul_zero] using tendsto_inv_sq_zero.mul
      (tendsto_const_div_add_tendsto_zero (tendsto_const_div_add_tendsto_zero
        (tendsto_div_add_const_zero a₃ b₃) cfA2 cfB2) cfA1 cfB1))

/-- Convergence `u3 n → 0`. -/
theorem tendsto_u3_zero : Filter.Tendsto u3 Filter.atTop (nhds 0) := tendsto_u3Param_zero cfA3 cfB3

/-! ### General asymptotic power and coefficient-extraction helpers -/

private lemma inv_natCast_tendsto_zero : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
private lemma inv_natCast_isBigO_one : (fun n : ℕ ↦ (n : ℝ)⁻¹) =O[atTop] (fun _ ↦ (1 : ℝ)) :=
  inv_natCast_tendsto_zero.isBigO_one ℝ
private lemma inv_natCast_isBigO_pow_of_le {p q : ℕ} (hpq : q ≤ p) :
    (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ p) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ q) := IsBigO.of_bound 1 (by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hinv_nn : 0 ≤ (n : ℝ)⁻¹ := by positivity
  rw [Real.norm_of_nonneg (pow_nonneg hinv_nn _), Real.norm_of_nonneg (pow_nonneg hinv_nn _),
    one_mul]
  exact pow_le_pow_of_le_one hinv_nn (inv_le_one_of_one_le₀ (by exact_mod_cast hn)) hpq)
private lemma inv_natCast_pow_eventuallyEq_rpow (k : ℕ) :
    (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ k) =ᶠ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ))) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.rpow_neg (Nat.cast_pos.mpr hn).le, Real.rpow_natCast, inv_pow]
private lemma rpow_neg_natCast_isBigO_iff {f : ℕ → ℝ} (k : ℕ) :
    f =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ))) ↔ f =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ k) :=
  isBigO_congr (EventuallyEq.refl _ _) (inv_natCast_pow_eventuallyEq_rpow k).symm
private lemma tendsto_rpow_mul_of_sub_isBigO {f : ℕ → ℝ} {m : ℕ} {c : ℝ}
    (h : (fun n : ℕ ↦ f n - c * (n : ℝ)⁻¹ ^ m) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (m + 1))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (m : ℝ) * f n) atTop (nhds c) := by
  have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (m : ℝ) * (f n - c * (n : ℝ)⁻¹ ^ m))
      atTop (nhds 0) :=
    ((isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ (m : ℝ)) atTop).mul h).trans_tendsto
      (inv_natCast_tendsto_zero.congr' (by
        filter_upwards [eventually_ge_atTop 1] with n hn
        rw [Real.rpow_natCast, pow_succ, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ (Nat.cast_pos.mpr hn).ne', one_pow, one_mul]))
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (m : ℝ) * f n - c) atTop (nhds 0) :=
    h0.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [Real.rpow_natCast]; simp only [inv_pow]; field_simp [(Nat.cast_pos.mpr hn).ne'])
  simpa using hlim.add (tendsto_const_nhds (x := c))
private lemma eq_zero_of_add_isBigO {f : ℕ → ℝ} {k : ℕ} {c₁ c₂ : ℝ}
    (hexp : (fun n : ℕ ↦ f n - (c₁ * (n : ℝ)⁻¹ ^ k + c₂ * (n : ℝ)⁻¹ ^ (k + 1))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (k + 2)))
    (hf : f =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (k + 2))) : c₁ = 0 ∧ c₂ = 0 := by
  have hlin : (fun n : ℕ ↦ c₁ * (n : ℝ)⁻¹ ^ k + c₂ * (n : ℝ)⁻¹ ^ (k + 1)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (k + 2)) := by simpa using hf.sub hexp
  have hc1_bigO : (fun n : ℕ ↦ c₁ + c₂ * (n : ℝ)⁻¹) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 2) := by
    refine ((isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ k) atTop).mul hlin).congr' ?_ ?_ <;>
    · filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [inv_pow]; field_simp [(Nat.cast_pos.mpr hn).ne']; ring
  have hc1_zero : c₁ = 0 := tendsto_nhds_unique (by
    simpa using (tendsto_const_nhds (x := c₁)).add
      ((tendsto_const_nhds (x := c₂)).mul inv_natCast_tendsto_zero))
    (hc1_bigO.trans_tendsto (by simpa using inv_natCast_tendsto_zero.pow 2))
  have hc2_bigO : (fun _ : ℕ ↦ c₂) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
    simp only [hc1_zero, zero_mul, zero_add] at hlin
    refine ((isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ (k + 1)) atTop).mul hlin).congr' ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [inv_pow]; field_simp [(Nat.cast_pos.mpr hn).ne']
    · filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [inv_pow]; field_simp [(Nat.cast_pos.mpr hn).ne']; ring
  exact ⟨hc1_zero, tendsto_nhds_unique tendsto_const_nhds
    (hc2_bigO.trans_tendsto inv_natCast_tendsto_zero)⟩
private lemma fastest_iff_of_expansion {f : ℕ → ℝ} {k : ℕ} {c₁ c₂ : ℝ}
    (hexp : (fun n : ℕ ↦ f n - (c₁ * (n : ℝ)⁻¹ ^ k + c₂ * (n : ℝ)⁻¹ ^ (k + 1))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (k + 2))) :
    f =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) ↔ c₁ = 0 ∧ c₂ = 0 := by
  rw [rpow_neg_natCast_isBigO_iff (k + 2)]
  exact ⟨eq_zero_of_add_isBigO hexp, fun ⟨h1, h2⟩ ↦ by simpa [h1, h2] using hexp⟩

/-! ### Integer polynomial algebra and 10th-order expansion of `u0` -/

private noncomputable def zEval (p : List ℤ) (x : ℝ) : ℝ :=
  match p with | [] => 0 | a :: rest => (a : ℝ) + x * zEval rest x
@[simp] private lemma zEval_nil (x : ℝ) : zEval [] x = 0 := rfl
@[simp] private lemma zEval_cons (a : ℤ) (p : List ℤ) (x : ℝ) :
    zEval (a :: p) x = (a : ℝ) + x * zEval p x := rfl
private def zAdd : List ℤ → List ℤ → List ℤ
  | [], q => q | p, [] => p | a :: p, b :: q => (a + b) :: zAdd p q
private lemma zEval_add (p q : List ℤ) (x : ℝ) : zEval (zAdd p q) x = zEval p x + zEval q x := by
  induction p generalizing q with | nil => simp [zAdd] | cons a p ih =>
    cases q with | nil => simp [zAdd] | cons b q => simp [zAdd, ih]; ring
private def zScale (c : ℤ) : List ℤ → List ℤ := List.map (c * ·)
private lemma zEval_scale (c : ℤ) (p : List ℤ) (x : ℝ) :
    zEval (zScale c p) x = (c : ℝ) * zEval p x := by
  induction p with | nil => simp [zScale] | cons a p ih =>
    simp only [zScale, List.map_cons, zEval_cons, Int.cast_mul] at ih ⊢; rw [ih]; ring
private def zSub (p q : List ℤ) : List ℤ := zAdd p (zScale (-1) q)
private lemma zEval_sub (p q : List ℤ) (x : ℝ) : zEval (zSub p q) x = zEval p x - zEval q x := by
  simp [zSub, zEval_add, zEval_scale, sub_eq_add_neg]
private def zMul : List ℤ → List ℤ → List ℤ
  | [], _ => [] | a :: p, q => zAdd (zScale a q) (0 :: zMul p q)
private lemma zEval_mul (p q : List ℤ) (x : ℝ) : zEval (zMul p q) x = zEval p x * zEval q x := by
  induction p with | nil => simp [zMul] | cons a p ih =>
    simp only [zMul, zEval_add, zEval_scale, zEval_cons, Int.cast_zero, zero_add, ih]; ring
private def zMulT (d : ℕ) (p q : List ℤ) : List ℤ := (zMul p q).take d
private def zPowT (d : ℕ) (p : List ℤ) : ℕ → List ℤ
  | 0 => [1].take d | k + 1 => zMulT d p (zPowT d p k)
private def zGeom (a c : ℤ) : ℕ → List ℤ
  | 0 => [] | m + 1 => a :: zScale c (zGeom a c m)
private lemma zEval_zGeom (a c : ℤ) (m : ℕ) (x : ℝ) :
    zEval (zGeom a c m) x = (a : ℝ) * ∑ k ∈ Finset.range m, ((c : ℝ) * x) ^ k := by
  induction m with | zero => simp [zGeom] | succ m ih =>
    rw [zGeom, zEval_cons, zEval_scale, ih, Finset.sum_range_succ', pow_zero]
    simp_rw [pow_succ', ← Finset.mul_sum]; ring
private lemma zEval_eq_take_add_drop (d : ℕ) (p : List ℤ) (x : ℝ) :
    zEval p x = zEval (p.take d) x + x ^ d * zEval (p.drop d) x := by
  induction d generalizing p with | zero => simp | succ d ih =>
    cases p with | nil => simp | cons a p =>
      simp only [List.take_succ_cons, List.drop_succ_cons, zEval_cons]; rw [ih p, pow_succ']; ring
private lemma zEval_tail_of_headD (p : List ℤ) (h : p.headD 0 = 0) (x : ℝ) :
    zEval p x = x * zEval p.tail x := by
  cases p with | nil => simp | cons a p => simp only [List.headD_cons] at h; simp [h]
private lemma zEval_isBigO_one {x : ℕ → ℝ} (hx : x =O[atTop] (fun _ ↦ (1 : ℝ))) (p : List ℤ) :
    (fun n ↦ zEval p (x n)) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
  induction p with | nil => exact isBigO_zero _ _ | cons a p ih =>
    simpa [zEval_cons] using (isBigO_const_one ℝ (a : ℝ) atTop).add (by simpa using hx.mul ih)
private noncomputable def invSix (n : ℕ) : ℝ := (6 * (n : ℝ))⁻¹
private lemma invSix_isBigO_inv : invSix =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) :=
  IsBigO.of_bound (1 / 6) (Eventually.of_forall fun n ↦ by
    rw [invSix, mul_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 6⁻¹)]; norm_num)
private lemma invSix_isBigO_one : invSix =O[atTop] (fun _ ↦ (1 : ℝ)) :=
  invSix_isBigO_inv.trans inv_natCast_isBigO_one
private lemma zEval_sub_take_isBigO (d : ℕ) (p : List ℤ) :
    (fun n : ℕ ↦ zEval p (invSix n) - zEval (p.take d) (invSix n)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ d) := by
  have h : (fun n : ℕ ↦ zEval p (invSix n) - zEval (p.take d) (invSix n)) =
      fun n ↦ invSix n ^ d * zEval (p.drop d) (invSix n) := by
    ext n; linarith [zEval_eq_take_add_drop d p (invSix n)]
  rw [h]; simpa using (invSix_isBigO_inv.pow d).mul (zEval_isBigO_one invSix_isBigO_one _)
private lemma pow_sub_zPowT_isBigO {u : ℕ → ℝ} {p : List ℤ} {d : ℕ} (hd : 1 ≤ d)
    (hu1 : u =O[atTop] (fun _ ↦ (1 : ℝ)))
    (hup : (fun n : ℕ ↦ u n - zEval p (invSix n)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ d))
    (k : ℕ) :
    (fun n : ℕ ↦ u n ^ k - zEval (zPowT d p k) (invSix n)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ d) := by
  induction k with
  | zero =>
    rcases d with _ | m
    · omega
    · simp only [pow_zero, zPowT, List.take_succ_cons, List.take_nil, zEval_cons, Int.cast_one,
        zEval_nil, mul_zero, add_zero, sub_self]; exact isBigO_zero _ _
  | succ k ih =>
    have ht1 : (fun n : ℕ ↦ u n * (u n ^ k - zEval (zPowT d p k) (invSix n))) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ d) := by simpa using hu1.mul ih
    have ht2 : (fun n : ℕ ↦ (u n - zEval p (invSix n)) *
        zEval (zPowT d p k) (invSix n)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ d) := by
      simpa using hup.mul (zEval_isBigO_one invSix_isBigO_one _)
    have h1 : (fun n : ℕ ↦ u n ^ (k + 1) - zEval p (invSix n) * zEval (zPowT d p k) (invSix n))
        =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ d) :=
      (ht1.add ht2).congr' (Eventually.of_forall fun _ ↦ by dsimp only; rw [pow_succ']; ring)
        (EventuallyEq.refl _ _)
    have h2 : (fun n : ℕ ↦ zEval p (invSix n) * zEval (zPowT d p k) (invSix n) -
        zEval (zPowT d p (k + 1)) (invSix n)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ d) := by
      simpa [zPowT, zMulT, zEval_mul] using zEval_sub_take_isBigO d (zMul p (zPowT d p k))
    simpa using h1.add h2
private lemma log_one_sub_add_sum_isBigO {u : ℕ → ℝ}
    (hu : u =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹)) (m : ℕ) :
    (fun n : ℕ ↦ Real.log (1 - u n) +
      ∑ i ∈ Finset.range m, u n ^ (i + 1) / ((i : ℝ) + 1)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (m + 1)) := by
  have hu_abs : Tendsto (fun n ↦ |u n|) atTop (nhds 0) := by
    simpa [Real.norm_eq_abs] using (hu.trans_tendsto inv_natCast_tendsto_zero).norm
  refine (IsBigO.of_bound 2 ?_).trans (hu.pow (m + 1))
  filter_upwards [hu_abs.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
  have hb := Real.abs_log_sub_add_sum_range_le (lt_of_le_of_lt hn (by norm_num)) m
  have hi : (1 - |u n|)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  rw [add_comm, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  calc |∑ i ∈ Finset.range m, u n ^ (i + 1) / ((i : ℝ) + 1) + Real.log (1 - u n)|
      ≤ |u n| ^ (m + 1) / (1 - |u n|) := by simpa [add_comm] using hb
    _ ≤ 2 * |u n| ^ (m + 1) := by
        rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul_of_nonneg_right hi (by positivity)
private lemma one_add_inv_sub_geom_bound {r : ℝ} (hr0 : 0 ≤ r) (m : ℕ) :
    |(1 + r)⁻¹ - ∑ k ∈ Finset.range m, (-r) ^ k| ≤ r ^ m := by
  have h1r : 1 + r ≠ 0 := by linarith
  have hgeom : (1 + r) * ∑ k ∈ Finset.range m, (-r) ^ k = 1 - (-r) ^ m := by
    induction m with | zero => simp | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  rw [show (1 + r)⁻¹ - ∑ k ∈ Finset.range m, (-r) ^ k = (-r) ^ m / (1 + r) by
      rw [eq_div_iff h1r, sub_mul, inv_mul_cancel₀ h1r, mul_comm _ (1 + r), hgeom]; ring,
    abs_div, abs_pow, abs_neg, abs_of_nonneg hr0, abs_of_nonneg (by linarith)]
  exact div_le_self (pow_nonneg hr0 _) (by linarith)
private def zA11 : List ℤ := 0 :: zGeom 3 (-2) 11
private def zB11 : List ℤ := 0 :: zGeom 3 (-8) 11
private def zNegLog (p : List ℤ) : List ℤ :=
  (List.range 11).foldl
    (fun acc (i : ℕ) ↦ zAdd acc (zScale (27720 / ((i : ℤ) + 1)) (zPowT 12 p (i + 1)))) []
private def zPolyA : List ℤ := (zAdd (zNegLog zA11).tail (zScale 2 (zNegLog zA11))).take 11
private def zPolyB : List ℤ := (zAdd (zNegLog zB11).tail (zScale 8 (zNegLog zB11))).take 11
private def zLog1p (c mult : ℤ) : List ℤ :=
  0 :: (List.range 10).map
    (fun (i : ℕ) ↦ mult * (27720 / ((i : ℤ) + 1)) * (-1 : ℤ) ^ i * c ^ (i + 1))
private def zU0Diff : List ℤ := zAdd (zSub (zLog1p 6 3) (zLog1p 3 6)) (zSub zPolyA zPolyB)
private lemma zU0Diff_eq : zU0Diff = [0, 0, 0, 0, 4490640, -54486432, 489479760,
    -3909422880, 29537933040, -216903300768, 1569292767504] := by decide
private lemma zNegLog_head (p : List ℤ) (hp : p = zA11 ∨ p = zB11) :
    (zNegLog p).headD 0 = 0 := by rcases hp with rfl | rfl <;> decide
private lemma mod_27720_of_lt {i : ℕ} (hi : i < 11) : (27720 : ℤ) % ((i : ℤ) + 1) = 0 := by
  interval_cases i <;> decide
private lemma div_27720_cast {i : ℕ} (hi : (27720 : ℤ) % ((i : ℤ) + 1) = 0) :
    ((27720 / ((i : ℤ) + 1) : ℤ) : ℝ) = (27720 : ℝ) / ((i : ℝ) + 1) :=
  eq_div_of_mul_eq (by positivity)
    (by exact_mod_cast Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hi))
private lemma zEval_zNegLog_aux (p : List ℤ) (l : List ℕ)
    (hl : ∀ i ∈ l, (27720 : ℤ) % ((i : ℤ) + 1) = 0) (acc : List ℤ) (x : ℝ) :
    zEval (l.foldl
      (fun a (i : ℕ) ↦ zAdd a (zScale (27720 / ((i : ℤ) + 1)) (zPowT 12 p (i + 1)))) acc) x =
      zEval acc x + (l.map fun (i : ℕ) ↦
        (27720 : ℝ) / ((i : ℝ) + 1) * zEval (zPowT 12 p (i + 1)) x).sum := by
  induction l generalizing acc with | nil => simp | cons i l ih =>
    rw [List.foldl_cons, ih (fun j hj ↦ hl j (by simp [hj])), List.map_cons, List.sum_cons,
      zEval_add, zEval_scale, div_27720_cast (hl i (by simp))]; ring
private lemma zEval_zNegLog_eq (p : List ℤ) (x : ℝ) :
    zEval (zNegLog p) x =
      ∑ i ∈ Finset.range 11, (27720 : ℝ) / ((i : ℝ) + 1) * zEval (zPowT 12 p (i + 1)) x := by
  have hsum : ∀ (m : ℕ) (f : ℕ → ℝ), ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
    intro m f; induction m with | zero => simp | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, ih, Finset.sum_range_succ]
  rw [zNegLog, zEval_zNegLog_aux p (List.range 11)
    (fun i hi ↦ mod_27720_of_lt (List.mem_range.mp hi)) [] x, zEval_nil, zero_add, hsum]
private lemma isBigO_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ℕ → ℝ)
    (h : ∀ i ∈ s, f i =O[atTop] g) : (fun n ↦ ∑ i ∈ s, f i n) =O[atTop] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact isBigO_zero _ _
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
private lemma zEval_negLog_sub_isBigO {u : ℕ → ℝ} {p : List ℤ}
    (hu : u =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹))
    (hup : (fun n : ℕ ↦ u n - zEval p (invSix n)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 12)) :
    (fun n : ℕ ↦ (27720 : ℝ) * (-Real.log (1 - u n)) - zEval (zNegLog p) (invSix n)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 12) := by
  have hlog : (fun n : ℕ ↦ (27720 : ℝ) * (-Real.log (1 - u n)) -
      ∑ i ∈ Finset.range 11, (27720 : ℝ) / ((i : ℝ) + 1) * u n ^ (i + 1)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 12) := by
    refine ((log_one_sub_add_sum_isBigO hu 11).const_mul_left (-27720 : ℝ)).congr'
      (Eventually.of_forall fun n ↦ ?_) (EventuallyEq.refl _ _)
    dsimp only; rw [mul_add, Finset.mul_sum]
    have hsum : ∑ i ∈ Finset.range 11, (-27720 : ℝ) * (u n ^ (i + 1) / ((i : ℝ) + 1)) =
        -∑ i ∈ Finset.range 11, (27720 : ℝ) / ((i : ℝ) + 1) * u n ^ (i + 1) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [hsum]
  have hpow : (fun n : ℕ ↦ (∑ i ∈ Finset.range 11, (27720 : ℝ) / ((i : ℝ) + 1) * u n ^ (i + 1)) -
      zEval (zNegLog p) (invSix n)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 12) :=
    (isBigO_finset_sum (Finset.range 11)
      (fun i n ↦ (27720 : ℝ) / ((i : ℝ) + 1) *
        (u n ^ (i + 1) - zEval (zPowT 12 p (i + 1)) (invSix n))) (fun n ↦ (n : ℝ)⁻¹ ^ 12)
      fun i _ ↦ (pow_sub_zPowT_isBigO (by norm_num) (hu.trans inv_natCast_isBigO_one) hup
        (i + 1)).const_mul_left _).congr'
      (Eventually.of_forall fun n ↦ by
        simp only [zEval_zNegLog_eq, ← Finset.sum_sub_distrib, ← mul_sub])
      (EventuallyEq.refl _ _)
  simpa using hlog.add hpow
private lemma zEval_append_singleton (p : List ℤ) (b : ℤ) (x : ℝ) :
    zEval (p ++ [b]) x = zEval p x + (b : ℝ) * x ^ p.length := by
  induction p with | nil => simp | cons a p ih =>
    simp only [List.cons_append, zEval_cons, ih, List.length_cons, pow_succ']; ring
private lemma zEval_map_range (m : ℕ) (f : ℕ → ℤ) (x : ℝ) :
    zEval ((List.range m).map f) x = ∑ i ∈ Finset.range m, (f i : ℝ) * x ^ i := by
  induction m with | zero => simp | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, zEval_append_singleton, ih,
      List.length_map, List.length_range, Finset.sum_range_succ]
private lemma zEval_zLog1p_eq (c mult : ℤ) (x : ℝ) :
    zEval (zLog1p c mult) x = ∑ i ∈ Finset.range 10,
      ((mult : ℝ) * (27720 : ℝ) / ((i : ℝ) + 1)) * (-1 : ℝ) ^ i * ((c : ℝ) * x) ^ (i + 1) := by
  rw [zLog1p, zEval_cons, Int.cast_zero, zero_add, zEval_map_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi10 : i < 10 := Finset.mem_range.mp hi
  push_cast; rw [div_27720_cast (mod_27720_of_lt (by omega)), pow_succ', mul_pow]; ring
private lemma term_isBigO (c : ℝ) {p q : ℕ} (hpq : q ≤ p) :
    (fun n : ℕ ↦ c * (n : ℝ)⁻¹ ^ p) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ q) :=
  (inv_natCast_isBigO_pow_of_le hpq).const_mul_left c
private noncomputable def uAB (r : ℝ) (n : ℕ) : ℝ := ((n : ℝ)⁻¹ / 2) / (1 + r * (n : ℝ)⁻¹ / 3)
private lemma uAB_isBigO (r : ℝ) (hr : 0 ≤ r) : uAB r =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) :=
  IsBigO.of_bound (1 / 2) (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hden : 1 ≤ 1 + r * (n : ℝ)⁻¹ / 3 := by
      linarith [show (0 : ℝ) ≤ r * (n : ℝ)⁻¹ / 3 by positivity]
    rw [uAB, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), div_eq_mul_inv, mul_comm ((n : ℝ)⁻¹ / 2)]
    exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hden) (by positivity)).trans_eq
      (by ring))
private lemma uAB_sub_isBigO (c : ℤ) (hc : 0 ≤ c) :
    (fun n : ℕ ↦ uAB (c : ℝ) n - zEval (0 :: zGeom 3 (-2 * c) 11) (invSix n)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 12) := by
  have hc_nn : (0 : ℝ) ≤ c := by exact_mod_cast hc
  refine IsBigO.of_bound ((c : ℝ) ^ 11 / (2 * 3 ^ 11)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsix : (6 : ℝ) * invSix n = (n : ℝ)⁻¹ := by
    rw [invSix, mul_inv]; field_simp [(Nat.cast_pos.mpr hn).ne']
  rw [uAB, show zEval (0 :: zGeom 3 (-2 * c) 11) (invSix n) =
      ((n : ℝ)⁻¹ / 2) * ∑ k ∈ Finset.range 11, (-((c : ℝ) * (n : ℝ)⁻¹ / 3)) ^ k by
      rw [zEval_cons, Int.cast_zero, zero_add, zEval_zGeom, ← mul_assoc, mul_comm (invSix n),
        show ((3 : ℤ) : ℝ) * invSix n = (n : ℝ)⁻¹ / 2 by push_cast; rw [← hsix]; ring,
        show ((-2 * c : ℤ) : ℝ) * invSix n = -((c : ℝ) * (n : ℝ)⁻¹ / 3) by
          push_cast; rw [← hsix]; ring],
    div_eq_mul_inv, ← mul_sub, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹ / 2), abs_pow,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
  exact (mul_le_mul_of_nonneg_left (one_add_inv_sub_geom_bound
    (r := (c : ℝ) * (n : ℝ)⁻¹ / 3) (by positivity) 11) (by positivity)).trans_eq (by ring)
private lemma mul_shift_negLog_sub_isBigO {u : ℕ → ℝ} {p : List ℤ}
    (hp : p = zA11 ∨ p = zB11) (c : ℤ) (hu : u =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹))
    (hup : (fun n : ℕ ↦ u n - zEval p (invSix n)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 12)) :
    (fun n : ℕ ↦ (166320 : ℝ) * (-((n : ℝ) + (c : ℝ) / 6) * Real.log (1 - u n)) -
      zEval ((zAdd (zNegLog p).tail (zScale c (zNegLog p))).take 11) (invSix n)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 11) := by
  have hlin : (fun n : ℕ ↦ (6 * (n : ℝ) + c)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    ((isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).const_mul_left 6).add (IsBigO.of_bound |(c : ℝ)| (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        show |(n : ℝ)| = (n : ℝ) from abs_of_nonneg (Nat.cast_nonneg n)]
      exact le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast hn)))
  have hmul : (fun n : ℕ ↦ (6 * (n : ℝ) + c) *
      ((27720 : ℝ) * (-Real.log (1 - u n)) - zEval (zNegLog p) (invSix n))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 11) :=
    (hlin.mul (zEval_negLog_sub_isBigO hu hup)).congr' (EventuallyEq.refl _ _) (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [pow_succ']; field_simp [(Nat.cast_pos.mpr hn).ne'])
  have hid : ∀ᶠ n : ℕ in atTop,
      (6 * (n : ℝ) + c) * ((27720 : ℝ) * (-Real.log (1 - u n)) - zEval (zNegLog p) (invSix n)) =
        (166320 : ℝ) * (-((n : ℝ) + (c : ℝ) / 6) * Real.log (1 - u n)) -
          zEval (zAdd (zNegLog p).tail (zScale c (zNegLog p))) (invSix n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h6n : 6 * (n : ℝ) * invSix n = 1 := by rw [invSix]; field_simp [(Nat.cast_pos.mpr hn).ne']
    rw [zEval_add, zEval_scale, zEval_tail_of_headD (zNegLog p) (zNegLog_head p hp) (invSix n)]
    linear_combination -zEval (zNegLog p).tail (invSix n) * h6n
  simpa using (hmul.congr' hid (EventuallyEq.refl _ _)).add
    (zEval_sub_take_isBigO 11 (zAdd (zNegLog p).tail (zScale c (zNegLog p))))
private lemma u0_sub_u0_succ_eq_log {n : ℕ} (hn : 1 ≤ n) :
    u0 n - u0 (n + 1) =
      (1 / 2 : ℝ) * Real.log (1 - (-(n : ℝ)⁻¹)) - Real.log (1 - (-(n : ℝ)⁻¹ / 2)) -
        ((n : ℝ) + 1 / 3) * Real.log (1 - uAB 1 n) +
        ((n : ℝ) + 4 / 3) * Real.log (1 - uAB 4 n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1t : (1 : ℝ) - (-(n : ℝ)⁻¹) = ((n : ℝ) + 1) / (n : ℝ) := by field_simp [hn_pos.ne']; ring
  have h2t : (1 : ℝ) - (-(n : ℝ)⁻¹ / 2) = (2 * (n : ℝ) + 1) / (2 * (n : ℝ)) := by
    field_simp [hn_pos.ne']; ring
  have hl1 : Real.log ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1)) =
      Real.log (1 - (-(n : ℝ)⁻¹)) - Real.log (1 - (-(n : ℝ)⁻¹ / 2)) := by
    rw [h1t, h2t, ← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp [hn_pos.ne']
  have hl2 : (1 / 2 : ℝ) * Real.log (1 / ((n : ℝ) + 1)) - (1 / 2 : ℝ) * Real.log (1 / (n : ℝ)) =
      -(1 / 2 : ℝ) * Real.log (1 - (-(n : ℝ)⁻¹)) := by
    rw [Real.log_div one_ne_zero (by positivity), Real.log_div one_ne_zero hn_pos.ne', h1t,
      Real.log_div (by positivity) hn_pos.ne']; ring
  rw [u0_sub_u0_succ hn,
    show 1 / (2 * ((n : ℝ) + 1 / 3)) = uAB 1 n by rw [uAB]; field_simp [hn_pos.ne'],
    show 1 / (2 * ((n : ℝ) + 4 / 3)) = uAB 4 n by rw [uAB]; field_simp [hn_pos.ne']]
  linarith [hl1, hl2]
private lemma zLog1p_sub_isBigO (c mult : ℤ) (r : ℝ) (hr : (c : ℝ) / 6 = r) :
    (fun n : ℕ ↦ (mult : ℝ) * (27720 : ℝ) * Real.log (1 - (-(r * (n : ℝ)⁻¹))) -
      zEval (zLog1p c mult) (invSix n)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 11) := by
  have hu : (fun n : ℕ ↦ -(r * (n : ℝ)⁻¹)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) :=
    ((isBigO_refl (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop).const_mul_left r).neg_left
  refine ((log_one_sub_add_sum_isBigO hu 10).const_mul_left ((mult : ℝ) * 27720)).congr' ?_
    (EventuallyEq.refl _ _)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hcx : (c : ℝ) * invSix n = r * (n : ℝ)⁻¹ := by
    rw [← hr, invSix, mul_inv]; field_simp [(Nat.cast_pos.mpr hn).ne']
  rw [zEval_zLog1p_eq, mul_add, Finset.mul_sum, show ∑ i ∈ Finset.range 10,
      ((mult : ℝ) * 27720) * ((-(r * (n : ℝ)⁻¹)) ^ (i + 1) / ((i : ℝ) + 1)) =
      -∑ i ∈ Finset.range 10, ((mult : ℝ) * 27720 / ((i : ℝ) + 1)) * (-1 : ℝ) ^ i *
        ((c : ℝ) * invSix n) ^ (i + 1) by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hcx, neg_pow, pow_succ (-1 : ℝ) i]; ring]; ring

/-- Tenth-order asymptotic expansion of `u0 n - u0 (n + 1)` in `(n : ℝ)⁻¹`. -/
theorem u0_sub_u0_succ_expansion :
    (fun n : ℕ ↦ u0 n - u0 (n + 1) -
      ((1 / 48 : ℝ) * (n : ℝ)⁻¹ ^ 4 - (91 / 2160 : ℝ) * (n : ℝ)⁻¹ ^ 5 +
        (109 / 1728 : ℝ) * (n : ℝ)⁻¹ ^ 6 - (3047 / 36288 : ℝ) * (n : ℝ)⁻¹ ^ 7 +
        (19733 / 186624 : ℝ) * (n : ℝ)⁻¹ ^ 8 - (13417 / 103680 : ℝ) * (n : ℝ)⁻¹ ^ 9 +
        (582431 / 3732480 : ℝ) * (n : ℝ)⁻¹ ^ 10)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 11) := by
  have h1 : (fun n : ℕ ↦ (166320 : ℝ) * ((1 / 2 : ℝ) * Real.log (1 - (-(n : ℝ)⁻¹))) -
      zEval (zLog1p 6 3) (invSix n)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 11) :=
    (zLog1p_sub_isBigO 6 3 1 (by norm_num)).congr' (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [show ((3 : ℤ) : ℝ) * 27720 = 166320 * (1 / 2 : ℝ) by norm_num, one_mul,
        mul_assoc]) (EventuallyEq.refl _ _)
  have h2 : (fun n : ℕ ↦ (166320 : ℝ) * Real.log (1 - (-(n : ℝ)⁻¹ / 2)) -
      zEval (zLog1p 3 6) (invSix n)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 11) :=
    (zLog1p_sub_isBigO 3 6 (1 / 2) (by norm_num)).congr' (Eventually.of_forall fun n ↦ by
      dsimp only; rw [show ((6 : ℤ) : ℝ) * 27720 = 166320 by norm_num,
        show -(1 / 2 * (n : ℝ)⁻¹) = -(n : ℝ)⁻¹ / 2 by ring]) (EventuallyEq.refl _ _)
  have hA : (fun n : ℕ ↦ (166320 : ℝ) * (-((n : ℝ) + 1 / 3) * Real.log (1 - uAB 1 n)) -
      zEval zPolyA (invSix n)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 11) :=
    (mul_shift_negLog_sub_isBigO (Or.inl rfl) 2 (uAB_isBigO 1 (by norm_num))
      (by simpa [zA11] using uAB_sub_isBigO 1 (by norm_num))).congr'
      (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [show ((2 : ℤ) : ℝ) / 6 = 1 / 3 by norm_num, zPolyA])
      (EventuallyEq.refl _ _)
  have hB : (fun n : ℕ ↦ (166320 : ℝ) * (-((n : ℝ) + 4 / 3) * Real.log (1 - uAB 4 n)) -
      zEval zPolyB (invSix n)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 11) :=
    (mul_shift_negLog_sub_isBigO (Or.inr rfl) 8 (uAB_isBigO 4 (by norm_num))
      (by simpa [zB11] using uAB_sub_isBigO 4 (by norm_num))).congr'
      (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [show ((8 : ℤ) : ℝ) / 6 = 4 / 3 by norm_num, zPolyB])
      (EventuallyEq.refl _ _)
  refine (((h1.sub h2).add (hA.sub hB)).const_mul_left (1 / 166320 : ℝ)).congr' ?_
    (EventuallyEq.refl _ _)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hz : zEval zU0Diff (invSix n) / 166320 =
      (1 / 48 : ℝ) * (n : ℝ)⁻¹ ^ 4 - (91 / 2160 : ℝ) * (n : ℝ)⁻¹ ^ 5 +
        (109 / 1728 : ℝ) * (n : ℝ)⁻¹ ^ 6 - (3047 / 36288 : ℝ) * (n : ℝ)⁻¹ ^ 7 +
        (19733 / 186624 : ℝ) * (n : ℝ)⁻¹ ^ 8 - (13417 / 103680 : ℝ) * (n : ℝ)⁻¹ ^ 9 +
        (582431 / 3732480 : ℝ) * (n : ℝ)⁻¹ ^ 10 := by
    rw [zU0Diff_eq, show invSix n = 6⁻¹ * (n : ℝ)⁻¹ by rw [invSix, mul_inv]]
    simp only [zEval_cons, zEval_nil, mul_zero, add_zero]; ring_nf
  have hp : zEval (zLog1p 6 3) (invSix n) - zEval (zLog1p 3 6) (invSix n) +
      (zEval zPolyA (invSix n) - zEval zPolyB (invSix n)) = zEval zU0Diff (invSix n) := by
    rw [zU0Diff, zEval_add, zEval_sub, zEval_sub]
  rw [u0_sub_u0_succ_eq_log hn, ← hz]; linarith [hp]

private lemma step_mortici_rpow {u : ℕ → ℝ} {m : ℕ} (hm : 2 ≤ m) {c cdiv : ℝ}
    (hcdiv : c / ((m : ℝ) - 1) = cdiv) (hu0 : Tendsto u atTop (nhds 0))
    (hexp : (fun n : ℕ ↦ u n - u (n + 1) - c * (n : ℝ)⁻¹ ^ m) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (m + 1))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (m : ℝ) * (u n - u (n + 1))) atTop (nhds c) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((m - 1 : ℕ) : ℝ) * u n) atTop (nhds cdiv) ∧
    u =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-((m - 1 : ℕ) : ℝ))) := by
  have hsub := tendsto_rpow_mul_of_sub_isBigO hexp
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hu_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((m - 1 : ℕ) : ℝ) * u n) atTop (nhds cdiv) := by
    subst hcdiv
    exact (mortici_tendsto hm1 hu0 hsub).congr' (Eventually.of_forall fun _ ↦ by rw [hcast])
  have hdiff : (fun n : ℕ ↦ u n - u (n + 1)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(m : ℝ))) := by
    rw [rpow_neg_natCast_isBigO_iff m]
    exact ((hexp.trans (inv_natCast_isBigO_pow_of_le (Nat.le_succ m))).add
      (term_isBigO c le_rfl)).congr' (Eventually.of_forall fun _ ↦ by dsimp only; ring)
      (EventuallyEq.refl _ _)
  exact ⟨hsub, hu_lim, by simpa [← hcast] using mortici_isBigO_of_diff hm1 hu0 hdiff⟩

/-! ### Step 1: Initial remainder sequence `u0` -/

private lemma u0_sub_u0_succ_order5 :
    (fun n : ℕ ↦ u0 n - u0 (n + 1) - (1 / 48 : ℝ) * (n : ℝ)⁻¹ ^ 4) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 5) :=
  ((u0_sub_u0_succ_expansion.trans (inv_natCast_isBigO_pow_of_le (by norm_num))).add
    ((((((term_isBigO (-(91 / 2160)) (p := 5) (q := 5) le_rfl).add
      (term_isBigO (109 / 1728) (p := 6) (by norm_num))).sub
      (term_isBigO (3047 / 36288) (p := 7) (by norm_num))).add
      (term_isBigO (19733 / 186624) (p := 8) (by norm_num))).sub
      (term_isBigO (13417 / 103680) (p := 9) (by norm_num))).add
      (term_isBigO (582431 / 3732480) (p := 10) (by norm_num)))).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; ring) (EventuallyEq.refl _ _)

/-- Limit `n ^ 4 * (u0 n - u0 (n + 1)) → 1 / 48`. -/
theorem tendsto_rpow_four_mul_u0_sub_succ :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (4 : ℝ) * (u0 n - u0 (n + 1)))
      Filter.atTop (nhds (1 / 48)) := tendsto_rpow_mul_of_sub_isBigO u0_sub_u0_succ_order5

/-- Limit `n ^ 3 * u0 n → 1 / 144`. -/
theorem tendsto_rpow_three_mul_u0 :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 : ℝ) * u0 n) Filter.atTop (nhds (1 / 144)) :=
  (step_mortici_rpow (m := 4) (by norm_num) (by norm_num)
    tendsto_u0_zero u0_sub_u0_succ_order5).2.1

/-- Asymptotic bound `u0 n = O(n ^ (-3))`. -/
theorem u0_isBigO : u0 =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-3 : ℝ)) := by
  simpa [show (-((4 - 1 : ℕ) : ℝ)) = (-3 : ℝ) by norm_num] using
    (step_mortici_rpow (m := 4) (by norm_num) rfl tendsto_u0_zero u0_sub_u0_succ_order5).2.2

/-! ### Rational-difference expansion and continued-fraction difference helpers -/

private lemma pow_bigO_pow_of_le {a b : ℕ} (hab : a ≤ b) :
    (fun n : ℕ ↦ (n : ℝ) ^ a) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ b) := IsBigO.of_bound 1 (by
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), one_mul]; exact pow_le_pow_right₀ (by exact_mod_cast hn) hab)
private lemma succ_pow_isBigO (K : ℕ) :
    (fun n : ℕ ↦ ((n : ℝ) + 1) ^ K) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ K) := IsBigO.of_bound (2 ^ K)
  (by filter_upwards [eventually_ge_atTop 1] with n hn
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity), ← mul_pow]
      exact pow_le_pow_left₀ (by positivity)
        (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]) K)
private lemma pow_sub_succ_pow_isBigO (K : ℕ) :
    (fun n : ℕ ↦ (n : ℝ) ^ K - ((n : ℝ) + 1) ^ K) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ K / (n : ℝ)) := by
  induction K with | zero => simp only [pow_zero, sub_self]; exact isBigO_zero _ _ | succ K ih =>
    have h1 : (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) ^ K - ((n : ℝ) + 1) ^ K)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (K + 1) / (n : ℝ)) :=
      ((isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul ih).congr' (EventuallyEq.refl _ _)
        (by filter_upwards [eventually_ge_atTop 1] with n _
            rw [pow_succ (n : ℝ), mul_div_assoc', mul_comm (n : ℝ) ((n : ℝ) ^ K)])
    have h2 : (fun n : ℕ ↦ ((n : ℝ) + 1) ^ K) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (K + 1) / (n : ℝ)) :=
      (succ_pow_isBigO K).congr' (EventuallyEq.refl _ _)
        (by filter_upwards [eventually_ge_atTop 1] with n hn
            rw [pow_succ (n : ℝ), mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hn).ne'])
    exact (h1.sub h2).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; rw [pow_succ', pow_succ']; ring)
      (EventuallyEq.refl _ _)
private lemma term_natCast_isBigO (c : ℝ) {a K : ℕ} (haK : a ≤ K) :
    (fun n : ℕ ↦ c * (n : ℝ) ^ a) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ K) :=
  (pow_bigO_pow_of_le haK).const_mul_left c
private lemma term_natCast_diff_isBigO (c : ℝ) {a K : ℕ} (haK : a ≤ K) :
    (fun n : ℕ ↦ c * (n : ℝ) ^ a - c * ((n : ℝ) + 1) ^ a) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ K / (n : ℝ)) :=
  (((pow_sub_succ_pow_isBigO a).const_mul_left c).trans
    (((pow_bigO_pow_of_le haK).mul (isBigO_refl (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop)).congr'
      (Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv])
      (Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv]))).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; ring) (EventuallyEq.refl _ _)
private lemma inv_sub_succ_order2 :
    (fun n : ℕ ↦ (n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹ - ((n : ℝ)⁻¹ ^ 2 - (n : ℝ)⁻¹ ^ 3)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 4) := IsBigO.of_bound 1 (by
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [show (n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹ - ((n : ℝ)⁻¹ ^ 2 - (n : ℝ)⁻¹ ^ 3) =
        1 / ((n : ℝ) ^ 3 * ((n : ℝ) + 1)) by
      simp only [inv_pow]
      field_simp [(Nat.cast_pos.mpr hn).ne', show (n : ℝ) + 1 ≠ 0 by positivity]; ring,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_one, abs_of_nonneg (by positivity), abs_pow,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹), inv_pow, one_mul, one_div]
  exact inv_anti₀ (by positivity)
    (by rw [show (4 : ℕ) = 3 + 1 by norm_num, pow_add, pow_one]; gcongr; linarith))
private lemma inv_sub_succ_order1 :
    (fun n : ℕ ↦ (n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹ - (n : ℝ)⁻¹ ^ 2) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 3) :=
  ((inv_sub_succ_order2.trans (inv_natCast_isBigO_pow_of_le (by norm_num))).add
    (term_isBigO (-1 : ℝ) le_rfl)).congr' (Eventually.of_forall fun _ ↦ by dsimp only; ring)
    (EventuallyEq.refl _ _)
private lemma inv_pow_sub_succ_order1 (k : ℕ) :
    (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ k - ((n : ℝ) + 1)⁻¹ ^ k - (k : ℝ) * (n : ℝ)⁻¹ ^ (k + 1)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (k + 2)) := by
  induction k with
  | zero => simp only [pow_zero, sub_self, Nat.cast_zero, zero_mul]; exact isBigO_zero _ _
  | succ k ih =>
    have hk : (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ k - ((n : ℝ) + 1)⁻¹ ^ k) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (k + 1)) :=
      ((ih.trans (inv_natCast_isBigO_pow_of_le (Nat.le_succ _))).add
        (term_isBigO (k : ℝ) le_rfl)).congr' (Eventually.of_forall fun _ ↦ by dsimp only; ring)
        (EventuallyEq.refl _ _)
    have h11 : (fun n : ℕ ↦ (n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 2) :=
      ((inv_sub_succ_order1.trans (inv_natCast_isBigO_pow_of_le (by norm_num))).add
        (term_isBigO (1 : ℝ) le_rfl)).congr' (Eventually.of_forall fun _ ↦ by dsimp only; ring)
        (EventuallyEq.refl _ _)
    have t1 : (fun n : ℕ ↦ (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ ^ k - ((n : ℝ) + 1)⁻¹ ^ k -
        (k : ℝ) * (n : ℝ)⁻¹ ^ (k + 1))) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (k + 3)) :=
      ((isBigO_refl (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop).mul ih).congr' (EventuallyEq.refl _ _)
        (Eventually.of_forall fun _ ↦ by dsimp only; rw [pow_succ']; ring)
    have t2 : (fun n : ℕ ↦ ((n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹ - (n : ℝ)⁻¹ ^ 2) * (n : ℝ)⁻¹ ^ k)
        =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (k + 3)) :=
      (inv_sub_succ_order1.mul (isBigO_refl (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ k) atTop)).congr'
        (EventuallyEq.refl _ _)
        (Eventually.of_forall fun _ ↦ by dsimp only; rw [← pow_add]; ring_nf)
    have t3 : (fun n : ℕ ↦ ((n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹) *
        ((n : ℝ)⁻¹ ^ k - ((n : ℝ) + 1)⁻¹ ^ k)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (k + 3)) :=
      (h11.mul hk).congr' (EventuallyEq.refl _ _) (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [← pow_add, show 2 + (k + 1) = k + 3 by omega])
    exact ((t1.add t2).sub t3).congr' (Eventually.of_forall fun _ ↦ by
      dsimp only; push_cast; rw [pow_succ', pow_succ', pow_succ']; ring) (EventuallyEq.refl _ _)
private lemma inv_pow_sub_succ_isBigO (k : ℕ) :
    (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ k - ((n : ℝ) + 1)⁻¹ ^ k) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (k + 1)) :=
  (((inv_pow_sub_succ_order1 k).trans (inv_natCast_isBigO_pow_of_le (Nat.le_succ _))).add
    (term_isBigO (k : ℝ) le_rfl)).congr' (Eventually.of_forall fun _ ↦ by dsimp only; ring)
    (EventuallyEq.refl _ _)
private lemma inv_pow_sub_succ_order2 (k : ℕ) :
    (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ k - ((n : ℝ) + 1)⁻¹ ^ k -
      ((k : ℝ) * (n : ℝ)⁻¹ ^ (k + 1) - (k : ℝ) * ((k : ℝ) + 1) / 2 * (n : ℝ)⁻¹ ^ (k + 2)))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (k + 3)) := by
  induction k with
  | zero =>
    simp only [pow_zero, sub_self, Nat.cast_zero, zero_mul, zero_div]; exact isBigO_zero _ _
  | succ k ih =>
    have t1 : (fun n : ℕ ↦ (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ ^ k - ((n : ℝ) + 1)⁻¹ ^ k -
        ((k : ℝ) * (n : ℝ)⁻¹ ^ (k + 1) -
          (k : ℝ) * ((k : ℝ) + 1) / 2 * (n : ℝ)⁻¹ ^ (k + 2)))) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (k + 4)) :=
      ((isBigO_refl (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop).mul ih).congr' (EventuallyEq.refl _ _)
        (Eventually.of_forall fun _ ↦ by dsimp only; rw [pow_succ']; ring)
    have t2 : (fun n : ℕ ↦ ((n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹ - ((n : ℝ)⁻¹ ^ 2 - (n : ℝ)⁻¹ ^ 3)) *
        (n : ℝ)⁻¹ ^ k) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (k + 4)) :=
      (inv_sub_succ_order2.mul (isBigO_refl (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ k) atTop)).congr'
        (EventuallyEq.refl _ _)
        (Eventually.of_forall fun _ ↦ by dsimp only; rw [← pow_add, Nat.add_comm 4 k])
    have t3 : (fun n : ℕ ↦ ((n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹ - (n : ℝ)⁻¹ ^ 2) *
        ((n : ℝ)⁻¹ ^ k - ((n : ℝ) + 1)⁻¹ ^ k)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (k + 4)) :=
      (inv_sub_succ_order1.mul (inv_pow_sub_succ_isBigO k)).congr' (EventuallyEq.refl _ _)
        (Eventually.of_forall fun _ ↦ by
          dsimp only; rw [← pow_add, show 3 + (k + 1) = k + 4 by omega])
    have t4 : (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ)⁻¹ ^ k - ((n : ℝ) + 1)⁻¹ ^ k -
        (k : ℝ) * (n : ℝ)⁻¹ ^ (k + 1))) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (k + 4)) :=
      ((isBigO_refl (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 2) atTop).mul
        (inv_pow_sub_succ_order1 k)).congr' (EventuallyEq.refl _ _) (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [← pow_add, show 2 + (k + 2) = k + 4 by omega])
    exact (((t1.add t2).sub t3).sub t4).congr' (Eventually.of_forall fun _ ↦ by
      dsimp only; push_cast; rw [pow_succ', pow_succ', pow_succ', pow_succ']; ring)
      (EventuallyEq.refl _ _)
private lemma natPow_mul_invPow_isBigO {f g : ℕ → ℝ} {a b c : ℕ} (h : a + c = b)
    (hf : f =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ a))
    (hg : g =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ b)) :
    (fun n : ℕ ↦ f n * g n) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ c) :=
  (hf.mul hg).congr' (EventuallyEq.refl _ _) (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [inv_pow]; field_simp [(Nat.cast_pos.mpr hn).ne']; rw [← pow_add, h])
private lemma poly_dom_lower_bound {D S : ℕ → ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hD : ∀ n, D n = (n : ℝ) ^ M + S n) (hS : S =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (M - 1))) :
    (∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) * (n : ℝ) ^ M ≤ |D n|) ∧ (∀ᶠ n : ℕ in atTop, D n ≠ 0) := by
  have hr : (fun n : ℕ ↦ S n / (n : ℝ) ^ M) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
    simpa [div_eq_mul_inv, inv_pow, pow_one] using
      natPow_mul_invPow_isBigO (a := M - 1) (b := M) (c := 1) (by omega) hS (isBigO_refl _ _)
  have hlim : Tendsto (fun n : ℕ ↦ |S n| / (n : ℝ) ^ M) atTop (nhds 0) := by
    simpa [Real.norm_eq_abs] using (hr.trans_tendsto inv_natCast_tendsto_zero).norm
  have hlow : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) * (n : ℝ) ^ M ≤ |D n| := by
    filter_upwards [hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
      eventually_ge_atTop 1] with n hn hge
    have hle := (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hge) M)).mp hn
    have htri := abs_sub_abs_le_abs_sub ((n : ℝ) ^ M) (-S n)
    rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ M), abs_neg, sub_neg_eq_add, ← hD n] at htri
    linarith
  refine ⟨hlow, ?_⟩
  filter_upwards [hlow, eventually_ge_atTop 1] with n hdn _ h0
  rw [h0, abs_zero] at hdn; linarith [show (0 : ℝ) < (1 / 2 : ℝ) * (n : ℝ) ^ M by positivity]
private lemma rat_diff_isBigO {P D S : ℕ → ℝ} {K M : ℕ} (hKM : K < M)
    (hD : ∀ n, D n = (n : ℝ) ^ M + S n) (hS : S =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (M - 1)))
    (hP : P =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ K))
    (hdP : (fun n : ℕ ↦ P n - P (n + 1)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ K / (n : ℝ))) :
    (fun n ↦ P n / D n - P (n + 1) / D (n + 1)) =O[atTop] (fun n ↦ (n : ℝ)⁻¹ ^ (M + 1 - K)) := by
  obtain ⟨hD_low, hD_ne⟩ := poly_dom_lower_bound (by omega : 1 ≤ M) hD hS
  have hD_inv : (fun n ↦ (D n)⁻¹) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ M) := IsBigO.of_bound 2 (by
    filter_upwards [hD_low, eventually_ge_atTop 1] with n hdn _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹), inv_pow]
    exact (inv_anti₀ (by positivity) hdn).trans_eq (by ring))
  let A : ℕ → ℝ := fun n ↦ -(P n * S n) / (D n * (n : ℝ) ^ M)
  have hA : A =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (M + 1 - K)) := by
    have hD2 : (fun n : ℕ ↦ (D n)⁻¹ * (n : ℝ)⁻¹ ^ M) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (2 * M)) :=
      (hD_inv.mul (isBigO_refl _ _)).congr' (EventuallyEq.refl _ _)
        (Eventually.of_forall fun _ ↦ by dsimp only; rw [← pow_add, two_mul])
    have hPS : (fun n : ℕ ↦ -(P n * S n)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (K + (M - 1))) :=
      (hP.mul hS).neg_left.congr' (EventuallyEq.refl _ _)
        (Eventually.of_forall fun _ ↦ by dsimp only; rw [← pow_add])
    exact (natPow_mul_invPow_isBigO (by omega) hPS hD2).congr' (Eventually.of_forall fun _ ↦ by
      simp only [A, div_eq_mul_inv, inv_pow, mul_inv_rev]; ring) (EventuallyEq.refl _ _)
  have hA1 : (fun n ↦ A (n + 1)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (M + 1 - K)) :=
    (hA.comp_tendsto (tendsto_add_atTop_nat 1)).trans (IsBigO.of_bound 1 (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [Function.comp_apply, Nat.cast_add, Nat.cast_one, Real.norm_eq_abs, Real.norm_eq_abs,
        one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (Nat.cast_pos.mpr hn) (by linarith)) _))
  have hB1 : (fun n : ℕ ↦ (P n - P (n + 1)) / (n : ℝ) ^ M) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (M + 1 - K)) :=
    (hdP.mul (isBigO_refl (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ M) atTop)).congr'
      (Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv, inv_pow]) (by
        filter_upwards [eventually_ge_atTop 1] with n hn
        simp only [inv_pow]; field_simp [(Nat.cast_pos.mpr hn).ne']
        rw [← pow_add, show K + (M + 1 - K) = M + 1 by omega, pow_succ]; ring)
  have hB2 := natPow_mul_invPow_isBigO (a := K) (b := M + 1) (c := M + 1 - K) (by omega)
    ((hP.comp_tendsto (tendsto_add_atTop_nat 1)).trans
      (by simpa [Function.comp_def] using succ_pow_isBigO K)) (inv_pow_sub_succ_isBigO M)
  refine ((hA.sub hA1).add (hB1.add hB2)).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [hD_ne, (tendsto_add_atTop_nat 1).eventually hD_ne,
    eventually_ge_atTop 1] with n hd hd1 hn
  have hne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have h1 : P n / D n - P n / (n : ℝ) ^ M = A n := by
    dsimp only [A]; field_simp [hd, hne]; rw [hD n]; ring
  have h2 : P (n + 1) / D (n + 1) - P (n + 1) / ((n : ℝ) + 1) ^ M = A (n + 1) := by
    dsimp only [A]; push_cast; field_simp [hd1, (by positivity : (n : ℝ) + 1 ≠ 0)]
    rw [hD (n + 1)]; push_cast; ring
  have h3 : P n / (n : ℝ) ^ M - P (n + 1) / ((n : ℝ) + 1) ^ M =
      (P n - P (n + 1)) / (n : ℝ) ^ M + P (n + 1) * ((n : ℝ)⁻¹ ^ M - ((n : ℝ) + 1)⁻¹ ^ M) := by
    simp only [inv_pow]; field_simp [hne, (by positivity : (n : ℝ) + 1 ≠ 0)]; ring
  dsimp only [Function.comp_def]; linarith [h1, h2, h3]
private lemma zEval_natCast_isBigO (q : List ℤ) :
    (fun n : ℕ ↦ zEval q (n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (q.length - 1)) := by
  induction q with
  | nil => simp only [zEval_nil, List.length_nil, Nat.zero_sub, pow_zero]; exact isBigO_zero _ _
  | cons a q ih =>
    have h1 := (isBigO_const_one ℝ (a : ℝ) atTop).trans
      (by simpa using pow_bigO_pow_of_le (Nat.zero_le ((a :: q).length - 1)))
    have h2 : (fun n : ℕ ↦ (n : ℝ) * zEval q (n : ℝ)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ ((a :: q).length - 1)) := by
      cases q with | nil => simp only [zEval_nil, mul_zero]; exact isBigO_zero _ _ | cons b q =>
        refine ((isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul ih).congr'
          (EventuallyEq.refl _ _) (Eventually.of_forall fun _ ↦ by
            dsimp only; rw [List.length_cons, List.length_cons, Nat.add_sub_cancel,
              Nat.add_sub_cancel, ← pow_succ']; simp [List.length_cons])
    simpa [zEval_cons] using h1.add h2
private lemma zEval_lower_bound (p : List ℤ) (c : ℤ) (hc : 0 < c) (d : ℕ) (hd : 1 ≤ d)
    (hp : p.length = d + 1) (hlast : p.drop d = [c]) :
    ∀ᶠ n : ℕ in atTop, ((c : ℝ) / 2) * (n : ℝ) ^ d ≤ zEval p (n : ℝ) := by
  have hbig := (zEval_natCast_isBigO (p.take d)).trans
    (pow_bigO_pow_of_le (b := d - 1) (by rw [List.length_take, hp]; omega))
  have hr : (fun n : ℕ ↦ zEval (p.take d) (n : ℝ) / (n : ℝ) ^ d) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
    simpa [div_eq_mul_inv, inv_pow, pow_one] using
      natPow_mul_invPow_isBigO (a := d - 1) (b := d) (c := 1) (by omega) hbig (isBigO_refl _ _)
  have hr0 : Tendsto (fun n : ℕ ↦ |zEval (p.take d) (n : ℝ)| / (n : ℝ) ^ d) atTop (nhds 0) := by
    simpa [Real.norm_eq_abs] using (hr.trans_tendsto inv_natCast_tendsto_zero).norm
  filter_upwards [hr0.eventually_le_const (half_pos (Int.cast_pos.mpr hc)),
    eventually_ge_atTop 1] with n hle hge
  have h1 := (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hge) d)).mp hle
  have hdec : zEval p (n : ℝ) = zEval (p.take d) (n : ℝ) + (c : ℝ) * (n : ℝ) ^ d := by
    rw [zEval_eq_take_add_drop d p, hlast]; simp [mul_comm]
  linarith [neg_le_of_abs_le h1]
private def zAllZero (p : List ℤ) : Bool := p.all (· == 0)
private lemma zEval_of_allZero (p : List ℤ) (hp : zAllZero p = true) (x : ℝ) : zEval p x = 0 := by
  induction p with | nil => simp | cons a p ih =>
    simp only [zAllZero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hp
    rw [zEval_cons, hp.1, Int.cast_zero, zero_add, ih hp.2, mul_zero]
private def zPow : List ℤ → ℕ → List ℤ
  | _, 0 => [1] | p, k + 1 => zMul p (zPow p k)
private lemma zEval_pow (p : List ℤ) (k : ℕ) (x : ℝ) : zEval (zPow p k) x = zEval p x ^ k := by
  induction k with | zero => simp [zPow] | succ k ih => simp [zPow, zEval_mul, ih, pow_succ']
private lemma rational_cf_diff_expansion {f : ℕ → ℝ}
    {num numShift psi1 psi2 T_rev : List ℤ} {M : ℝ} (hM : M ≠ 0)
    {m d_psi : ℕ} (hd : 1 ≤ d_psi) {c_psi : ℤ} (hc_psi : 0 < c_psi)
    (hf : ∀ᶠ n : ℕ in atTop, f n = zEval num (n : ℝ) / (M * (n : ℝ) ^ 2 * zEval psi1 (n : ℝ)))
    (hf1 : ∀ᶠ n : ℕ in atTop,
      f (n + 1) = zEval numShift (n : ℝ) / (M * ((n : ℝ) + 1) ^ 2 * zEval psi2 (n : ℝ)))
    (h1len : psi1.length = d_psi + 1) (h1last : psi1.drop d_psi = [c_psi])
    (h2len : psi2.length = d_psi + 1) (h2last : psi2.drop d_psi = [c_psi])
    (hres : zAllZero ((zSub
      (zMul (zPow [0, 1] m)
        (zSub (zMul num (zMul [1, 2, 1] psi2)) (zMul numShift (zMul [0, 0, 1] psi1))))
      (zMul T_rev (zMul [0, 0, 1] (zMul [1, 2, 1] (zMul psi1 psi2))))).drop
      (4 + 2 * d_psi)) = true) :
    (fun n : ℕ ↦ f n - f (n + 1) - zEval T_rev (n : ℝ) / (M * (n : ℝ) ^ m)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (m + 1)) := by
  let L := zMul (zPow [0, 1] m)
    (zSub (zMul num (zMul [1, 2, 1] psi2)) (zMul numShift (zMul [0, 0, 1] psi1)))
  let D := zMul [0, 0, 1] (zMul [1, 2, 1] (zMul psi1 psi2))
  let res := zSub L (zMul T_rev D)
  have hrO : (fun n : ℕ ↦ zEval res (n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (3 + 2 * d_psi)) := by
    have hev : ∀ n : ℕ, zEval res (n : ℝ) = zEval (res.take (4 + 2 * d_psi)) (n : ℝ) := fun n ↦ by
      have h0 := zEval_eq_take_add_drop (4 + 2 * d_psi) res (n : ℝ)
      rw [zEval_of_allZero _ hres] at h0; linarith
    simp_rw [hev]; exact (zEval_natCast_isBigO _).trans (pow_bigO_pow_of_le (by
      rw [List.length_take]; exact Nat.le_trans (Nat.sub_le_sub_right (Nat.min_le_left _ _) 1)
        (by omega)))
  have hl1 := zEval_lower_bound psi1 c_psi hc_psi d_psi hd h1len h1last
  have hl2 := zEval_lower_bound psi2 c_psi hc_psi d_psi hd h2len h2last
  have hc_pos : (0 : ℝ) < c_psi := Int.cast_pos.mpr hc_psi
  have hDn_eq : ∀ n : ℕ, zEval D (n : ℝ) =
      (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * zEval psi1 (n : ℝ) * zEval psi2 (n : ℝ) := fun n ↦ by
    simp only [D, zEval_mul, zEval_cons, zEval_nil]; ring
  have hD_inv : (fun n : ℕ ↦ (zEval D (n : ℝ))⁻¹) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (4 + 2 * d_psi)) := IsBigO.of_bound (4 / (c_psi : ℝ) ^ 2) (by
    filter_upwards [hl1, hl2, eventually_ge_atTop 1] with n hn1 hn2 hge
    have hlow : ((c_psi : ℝ) ^ 2 / 4) * (n : ℝ) ^ (4 + 2 * d_psi) ≤ zEval D (n : ℝ) := by
      have hp1_nn : 0 ≤ zEval psi1 (n : ℝ) := le_trans (by positivity) hn1
      have hp2_nn : 0 ≤ zEval psi2 (n : ℝ) := le_trans (by positivity) hn2
      have h2 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hge; nlinarith
      calc ((c_psi : ℝ) ^ 2 / 4) * (n : ℝ) ^ (4 + 2 * d_psi)
          = (n : ℝ) ^ 4 * (((c_psi : ℝ) / 2) * (n : ℝ) ^ d_psi) *
              (((c_psi : ℝ) / 2) * (n : ℝ) ^ d_psi) := by
            rw [show 4 + 2 * d_psi = 4 + d_psi + d_psi by omega, pow_add, pow_add]; ring
        _ ≤ _ := by rw [hDn_eq]; gcongr
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv,
      abs_of_pos (lt_of_lt_of_le (by positivity) hlow), abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹), inv_pow]
    exact (inv_anti₀ (by positivity) hlow).trans_eq (by ring))
  have hDm : (fun n : ℕ ↦ (zEval D (n : ℝ))⁻¹ * (n : ℝ)⁻¹ ^ m) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (4 + 2 * d_psi + m)) :=
    (hD_inv.mul (isBigO_refl _ _)).congr' (EventuallyEq.refl _ _)
      (Eventually.of_forall fun _ ↦ by dsimp only; rw [← pow_add])
  refine ((natPow_mul_invPow_isBigO (by omega) hrO hDm).const_mul_left (M⁻¹)).congr' ?_
    (EventuallyEq.refl _ _)
  filter_upwards [hf, hf1, hl1, hl2, eventually_ge_atTop 1] with n hfn hfn1 hn1 hn2 hge
  have hp1 : zEval psi1 (n : ℝ) ≠ 0 := (lt_of_lt_of_le (by positivity) hn1).ne'
  have hp2 : zEval psi2 (n : ℝ) ≠ 0 := (lt_of_lt_of_le (by positivity) hn2).ne'
  rw [hfn, hfn1, show zEval res (n : ℝ) = (n : ℝ) ^ m *
      (zEval num (n : ℝ) * (((n : ℝ) + 1) ^ 2 * zEval psi2 (n : ℝ)) -
        zEval numShift (n : ℝ) * ((n : ℝ) ^ 2 * zEval psi1 (n : ℝ))) -
      zEval T_rev (n : ℝ) * zEval D (n : ℝ) by
    simp only [res, L, zEval_sub, zEval_mul, zEval_pow, zEval_cons, zEval_nil]; ring, hDn_eq]
  simp only [inv_pow]
  field_simp [hM, (Nat.cast_pos.mpr hge).ne', hp1, hp2,
    show zEval D (n : ℝ) ≠ 0 by rw [hDn_eq]; positivity]
private lemma cf_step_rem_diff_isBigO {d : ℕ} (hd : 2 ≤ d) (coeff C : ℝ) {S : ℕ → ℝ}
    (hS : S =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (d - 2)))
    (hdS : (fun n : ℕ ↦ S n - S (n + 1)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (d - 2) / (n : ℝ))) :
    (fun n : ℕ ↦
      (coeff / ((n : ℝ) ^ d + C * (n : ℝ) ^ (d - 1) + S n) -
        (coeff * (n : ℝ)⁻¹ ^ d - coeff * C * (n : ℝ)⁻¹ ^ (d + 1))) -
      (coeff / (((n : ℝ) + 1) ^ d + C * ((n : ℝ) + 1) ^ (d - 1) + S (n + 1)) -
        (coeff * ((n : ℝ) + 1)⁻¹ ^ d - coeff * C * ((n : ℝ) + 1)⁻¹ ^ (d + 1)))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (d + 3)) := by
  let D : ℕ → ℝ := fun n ↦ (n : ℝ) ^ d + C * (n : ℝ) ^ (d - 1) + S n
  let P : ℕ → ℝ := fun n ↦ coeff * (C ^ 2 * (n : ℝ) ^ (d - 1) + C * S n - (n : ℝ) * S n)
  let D_tot : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (d + 1) * D n
  let S_tot : ℕ → ℝ := fun n ↦ C * (n : ℝ) ^ (2 * d) + (n : ℝ) ^ (d + 1) * S n
  have hD_ne := (poly_dom_lower_bound (by omega : 1 ≤ d) (D := D) (fun _ ↦ by dsimp [D]; ring)
    (((isBigO_refl _ _).const_mul_left C).add (hS.trans (pow_bigO_pow_of_le (by omega))))).2
  have hS_tot : S_tot =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (2 * d + 1 - 1)) := by
    have h2 : (fun n : ℕ ↦ (n : ℝ) ^ (d + 1) * S n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (2 * d)) :=
      (((isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ (d + 1)) atTop).mul hS).congr'
        (EventuallyEq.refl _ _) (Eventually.of_forall fun _ ↦ by dsimp only; rw [← pow_add])).trans
        (pow_bigO_pow_of_le (by omega))
    simpa [S_tot, show 2 * d + 1 - 1 = 2 * d by omega] using
      ((isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ (2 * d)) atTop).const_mul_left C).add h2
  have hP : P =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (d - 1)) :=
    ((((isBigO_refl _ _).const_mul_left (C ^ 2)).add
      ((hS.const_mul_left C).trans (pow_bigO_pow_of_le (by omega)))).sub
      (((isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul hS).congr' (EventuallyEq.refl _ _)
        (Eventually.of_forall fun _ ↦ by
          dsimp only; rw [← pow_succ', show d - 2 + 1 = d - 1 by omega]))).const_mul_left coeff
  have hdP : (fun n : ℕ ↦ P n - P (n + 1)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (d - 1) / (n : ℝ)) := by
    have hp : ∀ n : ℕ, (n : ℝ) ^ (d - 1) = (n : ℝ) ^ (d - 2) * (n : ℝ) := fun _ ↦ by
      rw [← pow_succ, show d - 2 + 1 = d - 1 by omega]
    have hdiv : (fun n : ℕ ↦ (n : ℝ) ^ (d - 2) / (n : ℝ)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (d - 1) / (n : ℝ)) :=
      ((pow_bigO_pow_of_le (a := d - 2) (b := d - 1) (by omega)).mul
        (isBigO_refl (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop)).congr'
        (Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv])
        (Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv])
    have ha : (fun n : ℕ ↦ (n : ℝ) * (S n - S (n + 1))) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (d - 1) / (n : ℝ)) :=
      ((isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul hdS).congr' (EventuallyEq.refl _ _)
        (by filter_upwards [eventually_ge_atTop 1] with n hn
            rw [hp n]; field_simp [(Nat.cast_pos.mpr hn).ne'])
    have hb : (fun n : ℕ ↦ S (n + 1)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (d - 1) / (n : ℝ)) :=
      ((hS.comp_tendsto (tendsto_add_atTop_nat 1)).trans
        (by simpa [Function.comp_def] using succ_pow_isBigO (d - 2))).congr'
        (EventuallyEq.refl _ _) (by
          filter_upwards [eventually_ge_atTop 1] with n hn
          rw [hp n]; field_simp [(Nat.cast_pos.mpr hn).ne'])
    have hsub : (fun n : ℕ ↦ (n : ℝ) * S n - ((n : ℝ) + 1) * S (n + 1)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (d - 1) / (n : ℝ)) :=
      (ha.sub hb).congr' (Eventually.of_forall fun _ ↦ by dsimp only; ring) (EventuallyEq.refl _ _)
    exact (((((pow_sub_succ_pow_isBigO (d - 1)).const_mul_left (C ^ 2)).add
      ((hdS.const_mul_left C).trans hdiv)).sub hsub).const_mul_left coeff).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only [P]; push_cast; ring) (EventuallyEq.refl _ _)
  have hD_tot : ∀ n, D_tot n = (n : ℝ) ^ (2 * d + 1) + S_tot n := fun n ↦ by
    dsimp only [D_tot, D, S_tot]
    rw [mul_add, mul_add, mul_left_comm ((n : ℝ) ^ (d + 1)) C, ← pow_add, ← pow_add,
      show d + 1 + d = 2 * d + 1 by omega, show d + 1 + (d - 1) = 2 * d by omega]; ring
  refine (rat_diff_isBigO (K := d - 1) (M := 2 * d + 1) (by omega) hD_tot hS_tot hP hdP).congr' ?_
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [show 2 * d + 1 + 1 - (d - 1) = d + 3 by omega])
  filter_upwards [hD_ne, (tendsto_add_atTop_nat 1).eventually hD_ne,
    eventually_ge_atTop 1] with n hd0 hd1 hn
  have hid : ∀ (x s : ℝ), x ≠ 0 → x ^ d + C * x ^ (d - 1) + s ≠ 0 →
      (coeff * (C ^ 2 * x ^ (d - 1) + C * s - x * s)) /
          (x ^ (d + 1) * (x ^ d + C * x ^ (d - 1) + s)) =
        coeff / (x ^ d + C * x ^ (d - 1) + s) - (coeff * x⁻¹ ^ d - coeff * C * x⁻¹ ^ (d + 1)) := by
    intro x s hx hdx; simp only [inv_pow, ← div_eq_mul_inv]
    have hxd : x ^ d = x * x ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
    have hx1 : x ^ (d + 1) = x ^ 2 * x ^ (d - 1) := by
      rw [← pow_add, show 2 + (d - 1) = d + 1 by omega]
    have hu_ne : x ^ (d - 1) ≠ 0 := pow_ne_zero _ hx
    rw [hxd] at hdx; rw [hx1, hxd,
      div_sub_div _ _ (mul_ne_zero hx hu_ne) (mul_ne_zero (pow_ne_zero 2 hx) hu_ne),
      div_sub_div _ _ hdx (mul_ne_zero (mul_ne_zero hx hu_ne)
        (mul_ne_zero (pow_ne_zero 2 hx) hu_ne)),
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx) hu_ne) hdx)
        (mul_ne_zero hdx
          (mul_ne_zero (mul_ne_zero hx hu_ne) (mul_ne_zero (pow_ne_zero 2 hx) hu_ne)))]; ring
  dsimp only [P, D_tot, D]; push_cast
  rw [hid (n : ℝ) (S n) (Nat.cast_pos.mpr hn).ne' hd0,
    hid ((n : ℝ) + 1) (S (n + 1)) (by positivity) (by simpa [D] using hd1)]
private lemma cf_step_diff_isBigO {d : ℕ} (hd : 2 ≤ d) (coeff C : ℝ) {S : ℕ → ℝ}
    (hS : S =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (d - 2)))
    (hdS : (fun n : ℕ ↦ S n - S (n + 1)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (d - 2) / (n : ℝ))) :
    (fun n : ℕ ↦
      coeff / ((n : ℝ) ^ d + C * (n : ℝ) ^ (d - 1) + S n) -
      coeff / (((n : ℝ) + 1) ^ d + C * ((n : ℝ) + 1) ^ (d - 1) + S (n + 1)) -
      (coeff * (d : ℝ) * (n : ℝ)⁻¹ ^ (d + 1) -
        coeff * ((d : ℝ) * ((d : ℝ) + 1) / 2 + C * ((d : ℝ) + 1)) * (n : ℝ)⁻¹ ^ (d + 2))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (d + 3)) :=
  ((((inv_pow_sub_succ_order2 d).const_mul_left coeff).add
    ((inv_pow_sub_succ_order1 (d + 1)).const_mul_left (-(coeff * C)))).add
    (cf_step_rem_diff_isBigO hd coeff C hS hdS)).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; push_cast; ring) (EventuallyEq.refl _ _)

/-! ### Step 2: Parameters `(a₁, b₁)` and sequence `u1` -/

/-- Asymptotic expansion of `u1Param a₁ b₁ n - u1Param a₁ b₁ (n + 1)` to order `n⁻¹ ^ 5`. -/
theorem u1Param_sub_u1Param_succ_expansion (a₁ b₁ : ℝ) :
    (fun n : ℕ ↦ u1Param a₁ b₁ n - u1Param a₁ b₁ (n + 1) -
      ((1 / 48 - 3 * a₁) * (n : ℝ)⁻¹ ^ 4 + (-91 / 2160 + a₁ * (6 + 4 * b₁)) * (n : ℝ)⁻¹ ^ 5))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 6) := by
  have hu0_6 : (fun n : ℕ ↦ u0 n - u0 (n + 1) -
      ((1 / 48 : ℝ) * (n : ℝ)⁻¹ ^ 4 - (91 / 2160 : ℝ) * (n : ℝ)⁻¹ ^ 5)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 6) :=
    ((u0_sub_u0_succ_expansion.trans (inv_natCast_isBigO_pow_of_le (by norm_num))).add
      (((((term_isBigO (109 / 1728) (p := 6) le_rfl).sub
        (term_isBigO (3047 / 36288) (p := 7) (by norm_num))).add
        (term_isBigO (19733 / 186624) (p := 8) (by norm_num))).sub
        (term_isBigO (13417 / 103680) (p := 9) (by norm_num))).add
        (term_isBigO (582431 / 3732480) (p := 10) (by norm_num)))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) (EventuallyEq.refl _ _)
  have hcf : (fun n : ℕ ↦ cf1Param a₁ b₁ n - cf1Param a₁ b₁ (n + 1) -
      (3 * a₁ * (n : ℝ)⁻¹ ^ 4 - a₁ * (6 + 4 * b₁) * (n : ℝ)⁻¹ ^ 5)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 6) := by
    refine (cf_step_diff_isBigO (d := 3) (by norm_num) a₁ b₁ (S := fun _ ↦ 0)
      (isBigO_zero _ _) (by simp only [sub_zero]; exact isBigO_zero _ _)).congr' ?_
      (EventuallyEq.refl _ _)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (|b₁| + 1),
      eventually_ge_atTop 1] with n hnb hn
    have hb0 : 0 < (n : ℝ) + b₁ := by linarith [neg_abs_le b₁]
    rw [cf1Param_def, cf1Param_def]; push_cast; simp only [inv_pow]
    field_simp [(Nat.cast_pos.mpr hn).ne', (by positivity : (n : ℝ) + 1 ≠ 0), hb0.ne',
      (by linarith : 0 < (n : ℝ) + 1 + b₁).ne']; ring
  exact (hu0_6.sub hcf).congr'
    (Eventually.of_forall fun _ ↦ by simp only [u1Param_def]; push_cast; ring)
    (EventuallyEq.refl _ _)

/-- Characterization of the optimal parameters `(cfA1, cfB1)` for `u1Param`. -/
theorem u1Param_fastest_iff (a₁ b₁ : ℝ) :
    (fun n : ℕ ↦ u1Param a₁ b₁ n - u1Param a₁ b₁ (n + 1)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-6 : ℝ)) ↔ a₁ = cfA1 ∧ b₁ = cfB1 := by
  have h := fastest_iff_of_expansion (k := 4) (u1Param_sub_u1Param_succ_expansion a₁ b₁)
  rw [show -((4 + 2 : ℕ) : ℝ) = (-6 : ℝ) by norm_num] at h; rw [h, cfA1_def, cfB1_def]
  exact ⟨(fun ⟨h1, h2⟩ ↦ by
    have ha : a₁ = 1 / 144 := by linarith
    rw [ha] at h2; exact ⟨ha, by linarith⟩), by rintro ⟨rfl, rfl⟩; norm_num⟩

private lemma cf1_diff_expansion :
    (fun n : ℕ ↦ cf1 (n : ℝ) - cf1 ((n + 1 : ℕ) : ℝ) -
      ((1 / 48 : ℝ) * (n : ℝ)⁻¹ ^ 4 - (91 / 2160 : ℝ) * (n : ℝ)⁻¹ ^ 5 +
        (7321 / 103680 : ℝ) * (n : ℝ)⁻¹ ^ 6 - (552151 / 5184000 : ℝ) * (n : ℝ)⁻¹ ^ 7)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 8) := by
  have hf : ∀ᶠ n : ℕ in atTop, cf1 (n : ℝ) =
      zEval [2160000] (n : ℝ) / ((5184000 : ℝ) * (n : ℝ) ^ 2 * zEval [1, 60] (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [cf1_def, cf1Param_def, cfA1_def, cfB1_def]; simp [zEval]
    field_simp [(Nat.cast_pos.mpr hn).ne', show 60 * (n : ℝ) + 1 ≠ 0 by positivity]; ring
  have hf1 : ∀ᶠ n : ℕ in atTop, cf1 ((n + 1 : ℕ) : ℝ) =
      zEval [2160000] (n : ℝ) / ((5184000 : ℝ) * ((n : ℝ) + 1) ^ 2 * zEval [61, 60] (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [cf1_def, cf1Param_def, cfA1_def, cfB1_def]; simp [zEval]
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity, show 60 * (n : ℝ) + 61 ≠ 0 by positivity]; ring
  refine (rational_cf_diff_expansion (f := fun n : ℕ ↦ cf1 (n : ℝ)) (M := (5184000 : ℝ))
    (by norm_num) (m := 7) (d_psi := 1) (by norm_num) (c_psi := 60) (by norm_num)
    hf hf1 rfl rfl rfl rfl (by decide)
    (T_rev := [-552151, 366050, -218400, 108000])).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [zEval_cons, zEval_nil, mul_zero, add_zero, inv_pow]
  field_simp [(Nat.cast_pos.mpr hn).ne']; ring
private lemma u1_sub_u1_succ_order7 :
    (fun n : ℕ ↦ u1 n - u1 (n + 1) -
      ((-781 / 103680 : ℝ) * (n : ℝ)⁻¹ ^ 6 + (818057 / 36288000 : ℝ) * (n : ℝ)⁻¹ ^ 7)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 8) := by
  have hu0_8 : (fun n : ℕ ↦ u0 n - u0 (n + 1) -
      ((1 / 48 : ℝ) * (n : ℝ)⁻¹ ^ 4 - (91 / 2160 : ℝ) * (n : ℝ)⁻¹ ^ 5 +
        (109 / 1728 : ℝ) * (n : ℝ)⁻¹ ^ 6 - (3047 / 36288 : ℝ) * (n : ℝ)⁻¹ ^ 7)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 8) :=
    ((u0_sub_u0_succ_expansion.trans (inv_natCast_isBigO_pow_of_le (by norm_num))).add
      (((term_isBigO (19733 / 186624) (p := 8) le_rfl).sub
        (term_isBigO (13417 / 103680) (p := 9) (by norm_num))).add
        (term_isBigO (582431 / 3732480) (p := 10) (by norm_num)))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) (EventuallyEq.refl _ _)
  exact (hu0_8.sub cf1_diff_expansion).congr'
    (Eventually.of_forall fun _ ↦ by simp only [u1_def, u1Param_def, ← cf1_def]; ring)
    (EventuallyEq.refl _ _)
private lemma u1_sub_u1_succ_order6 :
    (fun n : ℕ ↦ u1 n - u1 (n + 1) - (-781 / 103680 : ℝ) * (n : ℝ)⁻¹ ^ 6) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 7) :=
  ((u1_sub_u1_succ_order7.trans (inv_natCast_isBigO_pow_of_le (by norm_num))).add
    (term_isBigO (818057 / 36288000) (p := 7) le_rfl)).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; ring) (EventuallyEq.refl _ _)

/-- Limit `n ^ 6 * (u1 n - u1 (n + 1)) → -781 / 103680`. -/
theorem tendsto_rpow_six_mul_u1_sub_succ :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (6 : ℝ) * (u1 n - u1 (n + 1)))
      Filter.atTop (nhds (-781 / 103680)) := tendsto_rpow_mul_of_sub_isBigO u1_sub_u1_succ_order6

/-- Limit `n ^ 5 * u1 n → -781 / 518400`. -/
theorem tendsto_rpow_five_mul_u1 :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (5 : ℝ) * u1 n) Filter.atTop (nhds (-781 / 518400)) :=
  (step_mortici_rpow (m := 6) (by norm_num) (by norm_num)
    tendsto_u1_zero u1_sub_u1_succ_order6).2.1

/-- Asymptotic bound `u1 n = O(n ^ (-5))`. -/
theorem u1_isBigO : u1 =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℝ)) := by
  simpa [show (-((6 - 1 : ℕ) : ℝ)) = (-5 : ℝ) by norm_num] using
    (step_mortici_rpow (m := 6) (by norm_num) rfl tendsto_u1_zero u1_sub_u1_succ_order6).2.2

/-! ### Step 3: Parameters `(a₂, b₂)` and sequence `u2` -/

private lemma u2Param_sub_u2Param_succ_expansion (a₂ b₂ : ℝ) :
    (fun n : ℕ ↦ u2Param a₂ b₂ n - u2Param a₂ b₂ (n + 1) -
      ((-781 / 103680 + (5 / 144) * a₂) * (n : ℝ)⁻¹ ^ 6 +
        (818057 / 36288000 - (1 / 144) * a₂ * (76 / 5 + 6 * b₂)) * (n : ℝ)⁻¹ ^ 7)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 8) := by
  let coeff : ℝ := -(cfA1 * a₂); let C2 : ℝ := 2 * cfB1 + b₂
  let c3 : ℝ := cfB1 ^ 2 + 2 * cfB1 * b₂ + a₂; let c2 : ℝ := cfB1 * (cfB1 * b₂ + a₂)
  let s2 : ℕ → ℝ := fun n ↦ c3 * (n : ℝ) ^ 3 + c2 * (n : ℝ) ^ 2
  have hs2 : s2 =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (5 - 2)) :=
    (term_natCast_isBigO _ (by norm_num)).add (term_natCast_isBigO _ (by norm_num))
  have hds2 : (fun n : ℕ ↦ s2 n - s2 (n + 1)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (5 - 2) / (n : ℝ)) :=
    ((term_natCast_diff_isBigO c3 (a := 3) (K := 3) le_rfl).add
      (term_natCast_diff_isBigO c2 (a := 2) (K := 3) (by norm_num))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only [s2]; push_cast; ring) (EventuallyEq.refl _ _)
  have hid : ∀ (x : ℝ), |a₂| + |b₂| + 2 ≤ x →
      cf2Param a₂ b₂ x - cf1 x = coeff / (x ^ 5 + C2 * x ^ 4 + (c3 * x ^ 3 + c2 * x ^ 2)) := by
    intro x hx
    have hxb : (0 : ℝ) < x + b₂ := by linarith [neg_abs_le b₂, abs_nonneg a₂]
    have hxb1 : x + cfB1 ≠ 0 := by rw [cfB1_def]; linarith [abs_nonneg a₂, abs_nonneg b₂]
    have hq : 0 < (x + cfB1) * (x + b₂) + a₂ := by
      have h1 : |a₂| + 2 ≤ x + b₂ := by linarith [neg_abs_le b₂]
      have h2 : 1 < x + cfB1 := by rw [cfB1_def]; linarith [abs_nonneg a₂, abs_nonneg b₂]
      nlinarith [neg_abs_le a₂]
    have hx0 : x ≠ 0 := by linarith [abs_nonneg a₂, abs_nonneg b₂]
    have hc2 : cf2Param a₂ b₂ x = cfA1 * (x + b₂) / (x ^ 2 * ((x + cfB1) * (x + b₂) + a₂)) := by
      rw [cf2Param_def, show x + cfB1 + a₂ / (x + b₂) = ((x + cfB1) * (x + b₂) + a₂) / (x + b₂) by
        field_simp [hxb.ne'], div_div_eq_mul_div, one_div, inv_mul_eq_div, div_div]; ring
    have hc1 : cf1 x = cfA1 / (x ^ 2 * (x + cfB1)) := by
      rw [cf1_def, cf1Param_def, one_div, inv_mul_eq_div, div_div]; ring
    rw [hc2, hc1, show x ^ 5 + C2 * x ^ 4 + (c3 * x ^ 3 + c2 * x ^ 2) =
        x ^ 2 * (x + cfB1) * ((x + cfB1) * (x + b₂) + a₂) by dsimp [C2, c3, c2]; ring,
      div_sub_div _ _ (mul_ne_zero (pow_ne_zero 2 hx0) hq.ne')
        (mul_ne_zero (pow_ne_zero 2 hx0) hxb1), div_eq_div_iff
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx0) hq.ne') (mul_ne_zero (pow_ne_zero 2 hx0) hxb1))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx0) hxb1) hq.ne')]; dsimp [coeff]; ring
  have hcf : (fun n : ℕ ↦ (cf2Param a₂ b₂ n - cf1 n) - (cf2Param a₂ b₂ (n + 1) - cf1 (n + 1)) -
      (-(5 / 144 : ℝ) * a₂ * (n : ℝ)⁻¹ ^ 6 +
        (1 / 144 : ℝ) * a₂ * (76 / 5 + 6 * b₂) * (n : ℝ)⁻¹ ^ 7)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 8) := by
    refine (cf_step_diff_isBigO (d := 5) (by norm_num) coeff C2 hs2 hds2).congr' ?_
      (EventuallyEq.refl _ _)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (|a₂| + |b₂| + 2)] with n hn
    have h0 := hid (n : ℝ) hn; have h1 := hid ((n : ℝ) + 1) (by linarith)
    simp only [coeff, C2, c3, c2, s2, cfA1_def, cfB1_def, inv_pow] at h0 h1 ⊢
    push_cast at h0 h1 ⊢; rw [h0, h1]; ring
  exact (u1_sub_u1_succ_order7.sub hcf).congr' (Eventually.of_forall fun _ ↦ by
    simp only [u2Param_def, u1_def, u1Param_def, ← cf1_def]; push_cast; ring)
    (EventuallyEq.refl _ _)

/-- Characterization of the optimal parameters `(cfA2, cfB2)` for `u2Param`. -/
theorem u2Param_fastest_iff (a₂ b₂ : ℝ) :
    (fun n : ℕ ↦ u2Param a₂ b₂ n - u2Param a₂ b₂ (n + 1)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-8 : ℝ)) ↔ a₂ = cfA2 ∧ b₂ = cfB2 := by
  have h := fastest_iff_of_expansion (k := 6) (u2Param_sub_u2Param_succ_expansion a₂ b₂)
  rw [show -((6 + 2 : ℕ) : ℝ) = (-8 : ℝ) by norm_num] at h; rw [h, cfA2_def, cfB2_def]
  exact ⟨(fun ⟨h1, h2⟩ ↦ by
    have ha : a₂ = 781 / 3600 := by linarith
    rw [ha] at h2; exact ⟨ha, by linarith⟩), by rintro ⟨rfl, rfl⟩; norm_num⟩

private lemma cf2_diff_expansion :
    (fun n : ℕ ↦ cf2 (n : ℝ) - cf2 ((n + 1 : ℕ) : ℝ) -
      ((1 / 48 : ℝ) * (n : ℝ)⁻¹ ^ 4 - (91 / 2160 : ℝ) * (n : ℝ)⁻¹ ^ 5 +
        (109 / 1728 : ℝ) * (n : ℝ)⁻¹ ^ 6 - (3047 / 36288 : ℝ) * (n : ℝ)⁻¹ ^ 7 +
        (7946311 / 79708860 : ℝ) * (n : ℝ)⁻¹ ^ 8 -
        (2565916242667 / 24403026906720 : ℝ) * (n : ℝ)⁻¹ ^ 9)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 10) := by
  let num : List ℤ := [-657204018381603, 16676418512379780]
  let numS : List ℤ := [16019214493998177, 16676418512379780]
  let psi1 : List ℤ := [10642, -1119, 49203]; let psi2 : List ℤ := [58726, 97287, 49203]
  let Trev : List ℤ := [-5131832485334, 4865558010544, -4098105323235,
    3078622607445, -2056180970844, 1016792787780]
  have hf : ∀ᶠ n : ℕ in atTop, cf2 (n : ℝ) =
      zEval num (n : ℝ) / ((48806053813440 : ℝ) * (n : ℝ) ^ 2 * zEval psi1 (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [cf2_eq_div_psi1Two (Nat.cast_pos.mpr hn).ne'
      (by rw [cfB2_def]; linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]),
      show zEval psi1 (n : ℝ) = psi1Two (n : ℝ) by simp [psi1, psi1Two_def]; ring]
    simp only [num, zEval_cons, zEval_nil, mul_zero, add_zero]
    field_simp [(Nat.cast_pos.mpr hn).ne', (psi1Two_pos _).ne']; ring
  have hf1 : ∀ᶠ n : ℕ in atTop, cf2 ((n + 1 : ℕ) : ℝ) = zEval numS (n : ℝ) /
      ((48806053813440 : ℝ) * ((n : ℝ) + 1) ^ 2 * zEval psi2 (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [Nat.cast_add, Nat.cast_one, cf2_eq_div_psi1Two (by positivity) (by rw [cfB2_def]; linarith),
      ← psi2Two_eq, show zEval psi2 (n : ℝ) = psi2Two (n : ℝ) by simp [psi2, psi2Two_def]; ring]
    simp only [numS, zEval_cons, zEval_nil, mul_zero, add_zero]
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity, (psi2Two_pos _).ne']; ring
  refine (rational_cf_diff_expansion (f := fun n : ℕ ↦ cf2 (n : ℝ)) (M := (48806053813440 : ℝ))
    (by norm_num) (m := 9) (d_psi := 2) (by norm_num) (c_psi := 49203) (by norm_num)
    hf hf1 rfl rfl rfl rfl (by decide) (T_rev := Trev)).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Trev, zEval_cons, zEval_nil, mul_zero, add_zero, inv_pow]
  field_simp [(Nat.cast_pos.mpr hn).ne']; ring
private lemma u2_sub_u2_succ_order9 :
    (fun n : ℕ ↦ u2 n - u2 (n + 1) -
      ((10279217 / 1700455680 : ℝ) * (n : ℝ)⁻¹ ^ 8 -
        (4736204935783 / 195224215253760 : ℝ) * (n : ℝ)⁻¹ ^ 9)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 10) := by
  have hu0_10 : (fun n : ℕ ↦ u0 n - u0 (n + 1) -
      ((1 / 48 : ℝ) * (n : ℝ)⁻¹ ^ 4 - (91 / 2160 : ℝ) * (n : ℝ)⁻¹ ^ 5 +
        (109 / 1728 : ℝ) * (n : ℝ)⁻¹ ^ 6 - (3047 / 36288 : ℝ) * (n : ℝ)⁻¹ ^ 7 +
        (19733 / 186624 : ℝ) * (n : ℝ)⁻¹ ^ 8 - (13417 / 103680 : ℝ) * (n : ℝ)⁻¹ ^ 9)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 10) :=
    ((u0_sub_u0_succ_expansion.trans (inv_natCast_isBigO_pow_of_le (by norm_num))).add
      (term_isBigO (582431 / 3732480) (p := 10) le_rfl)).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) (EventuallyEq.refl _ _)
  exact (hu0_10.sub cf2_diff_expansion).congr'
    (Eventually.of_forall fun _ ↦ by simp only [u2_def, u2Param_def, ← cf2_def]; ring)
    (EventuallyEq.refl _ _)
private lemma u2_sub_u2_succ_order8 :
    (fun n : ℕ ↦ u2 n - u2 (n + 1) - (10279217 / 1700455680 : ℝ) * (n : ℝ)⁻¹ ^ 8) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 9) :=
  ((u2_sub_u2_succ_order9.trans (inv_natCast_isBigO_pow_of_le (by norm_num))).add
    (term_isBigO (-(4736204935783 / 195224215253760)) (p := 9) le_rfl)).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; ring) (EventuallyEq.refl _ _)

/-- Limit `n ^ 8 * (u2 n - u2 (n + 1)) → 10279217 / 1700455680`. -/
theorem tendsto_rpow_eight_mul_u2_sub_succ :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (8 : ℝ) * (u2 n - u2 (n + 1)))
      Filter.atTop (nhds (10279217 / 1700455680)) :=
  tendsto_rpow_mul_of_sub_isBigO u2_sub_u2_succ_order8

/-- Limit `n ^ 7 * u2 n → 10279217 / 11903189760`. -/
theorem tendsto_rpow_seven_mul_u2 :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (7 : ℝ) * u2 n)
      Filter.atTop (nhds (10279217 / 11903189760)) :=
  (step_mortici_rpow (m := 8) (by norm_num) (by norm_num)
    tendsto_u2_zero u2_sub_u2_succ_order8).2.1

/-- Asymptotic bound `u2 n = O(n ^ (-7))`. -/
theorem u2_isBigO : u2 =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-7 : ℝ)) := by
  simpa [show (-((8 - 1 : ℕ) : ℝ)) = (-7 : ℝ) by norm_num] using
    (step_mortici_rpow (m := 8) (by norm_num) rfl tendsto_u2_zero u2_sub_u2_succ_order8).2.2

/-! ### Step 4: Parameters `(a₃, b₃)`, sequence `u3`, and Theorem 1 -/

private lemma u3Param_sub_u3Param_succ_expansion (a₃ b₃ : ℝ) :
    (fun n : ℕ ↦ u3Param a₃ b₃ n - u3Param a₃ b₃ (n + 1) -
      ((10279217 / 1700455680 - (5467 / 518400) * a₃) * (n : ℝ)⁻¹ ^ 8 +
        (-4736204935783 / 195224215253760 +
          (781 / 518400) * a₃ * (453260 / 16401 + 8 * b₃)) * (n : ℝ)⁻¹ ^ 9)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 10) := by
  let q1 : ℝ := cfB1 + cfB2; let q0 : ℝ := cfB1 * cfB2 + cfA2; let coeff : ℝ := cfA1 * cfA2 * a₃
  let C3 : ℝ := 2 * q1 + b₃; let c5 : ℝ := q1 ^ 2 + 2 * q0 + 2 * q1 * b₃ + a₃
  let c4 : ℝ := 2 * q1 * q0 + q1 ^ 2 * b₃ + 2 * q0 * b₃ + a₃ * (q1 + cfB1)
  let c3 : ℝ := q0 ^ 2 + 2 * q1 * q0 * b₃ + a₃ * (q0 + cfB1 * q1)
  let c2 : ℝ := q0 ^ 2 * b₃ + a₃ * cfB1 * q0
  let s3 : ℕ → ℝ := fun n ↦
    c5 * (n : ℝ) ^ 5 + c4 * (n : ℝ) ^ 4 + c3 * (n : ℝ) ^ 3 + c2 * (n : ℝ) ^ 2
  have hs3 : s3 =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (7 - 2)) :=
    (((term_natCast_isBigO _ (a := 5) (by norm_num)).add (term_natCast_isBigO _ (a := 4)
      (by norm_num))).add (term_natCast_isBigO _ (a := 3) (by norm_num))).add
      (term_natCast_isBigO _ (a := 2) (by norm_num))
  have hds3 : (fun n : ℕ ↦ s3 n - s3 (n + 1)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (7 - 2) / (n : ℝ)) :=
    ((((term_natCast_diff_isBigO c5 (a := 5) (K := 5) le_rfl).add
      (term_natCast_diff_isBigO c4 (a := 4) (K := 5) (by norm_num))).add
      (term_natCast_diff_isBigO c3 (a := 3) (K := 5) (by norm_num))).add
      (term_natCast_diff_isBigO c2 (a := 2) (K := 5) (by norm_num))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only [s3]; push_cast; ring) (EventuallyEq.refl _ _)
  have hid : ∀ (x : ℝ), |a₃| + |b₃| + 4 ≤ x →
      cf3Param a₃ b₃ x - cf2 x =
        coeff / (x ^ 7 + C3 * x ^ 6 + (c5 * x ^ 5 + c4 * x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2)) := by
    intro x hx
    have hxb2 : (0 : ℝ) < x + cfB2 := by rw [cfB2_def]; linarith [abs_nonneg a₃, abs_nonneg b₃]
    have hxb3 : (0 : ℝ) < x + b₃ := by linarith [neg_abs_le b₃, abs_nonneg a₃]
    have hxb1 : (0 : ℝ) < x + cfB1 := by rw [cfB1_def]; linarith [abs_nonneg a₃, abs_nonneg b₃]
    have hq2 : 0 < (x + cfB1) * (x + cfB2) + cfA2 := by rw [cfA2_def]; linarith [mul_pos hxb1 hxb2]
    have hq3 : 0 < (x + cfB2) * (x + b₃) + a₃ := by
      have h1 : |a₃| + 4 ≤ x + b₃ := by linarith [neg_abs_le b₃]
      have h2 : 3 < x + cfB2 := by rw [cfB2_def]; linarith [abs_nonneg a₃, abs_nonneg b₃]
      nlinarith [neg_abs_le a₃]
    have htot : 0 < ((x + cfB1) * (x + cfB2) + cfA2) * (x + b₃) + a₃ * (x + cfB1) := by
      rw [show ((x + cfB1) * (x + cfB2) + cfA2) * (x + b₃) + a₃ * (x + cfB1) =
        (x + cfB1) * ((x + cfB2) * (x + b₃) + a₃) + cfA2 * (x + b₃) by ring, cfA2_def]; positivity
    have hx0 : x ≠ 0 := by linarith [abs_nonneg a₃, abs_nonneg b₃]
    have hc3_eq : cf3Param a₃ b₃ x = cfA1 * ((x + cfB2) * (x + b₃) + a₃) /
        (x ^ 2 * (((x + cfB1) * (x + cfB2) + cfA2) * (x + b₃) + a₃ * (x + cfB1))) := by
      rw [cf3Param_def, show x + cfB2 + a₃ / (x + b₃) =
          ((x + cfB2) * (x + b₃) + a₃) / (x + b₃) by field_simp [hxb3.ne'],
        div_div_eq_mul_div, add_div' _ _ _ hq3.ne', div_div_eq_mul_div, one_div,
        inv_mul_eq_div, div_div]; ring
    have hc2_eq : cf2 x = cfA1 * (x + cfB2) / (x ^ 2 * ((x + cfB1) * (x + cfB2) + cfA2)) := by
      rw [cf2_def, cf2Param_def, show x + cfB1 + cfA2 / (x + cfB2) =
        ((x + cfB1) * (x + cfB2) + cfA2) / (x + cfB2) by field_simp [hxb2.ne'],
        div_div_eq_mul_div, one_div, inv_mul_eq_div, div_div]; ring
    rw [hc3_eq, hc2_eq,
      show x ^ 7 + C3 * x ^ 6 + (c5 * x ^ 5 + c4 * x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2) =
        x ^ 2 * ((x + cfB1) * (x + cfB2) + cfA2) *
          (((x + cfB1) * (x + cfB2) + cfA2) * (x + b₃) + a₃ * (x + cfB1)) by
        dsimp [C3, c5, c4, c3, c2, q1, q0]; ring,
      div_sub_div _ _ (mul_ne_zero (pow_ne_zero 2 hx0) htot.ne')
        (mul_ne_zero (pow_ne_zero 2 hx0) hq2.ne'), div_eq_div_iff
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx0) htot.ne')
        (mul_ne_zero (pow_ne_zero 2 hx0) hq2.ne'))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx0) hq2.ne') htot.ne')]; dsimp [coeff]; ring
  have hcf : (fun n : ℕ ↦ (cf3Param a₃ b₃ n - cf2 n) - (cf3Param a₃ b₃ (n + 1) - cf2 (n + 1)) -
      ((5467 / 518400 : ℝ) * a₃ * (n : ℝ)⁻¹ ^ 8 -
        (781 / 518400 : ℝ) * a₃ * (453260 / 16401 + 8 * b₃) * (n : ℝ)⁻¹ ^ 9)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 10) := by
    refine (cf_step_diff_isBigO (d := 7) (by norm_num) coeff C3 hs3 hds3).congr' ?_
      (EventuallyEq.refl _ _)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (|a₃| + |b₃| + 4)] with n hn
    have h0 := hid (n : ℝ) hn; have h1 := hid ((n : ℝ) + 1) (by linarith)
    simp only [coeff, C3, c5, c4, c3, c2, q1, q0, s3, cfA1_def, cfB1_def, cfA2_def, cfB2_def,
      inv_pow] at h0 h1 ⊢
    push_cast at h0 h1 ⊢; rw [h0, h1]; ring
  exact (u2_sub_u2_succ_order9.sub hcf).congr' (Eventually.of_forall fun _ ↦ by
    simp only [u3Param_def, u2_def, u2Param_def, ← cf2_def]; push_cast; ring)
    (EventuallyEq.refl _ _)

/-- Characterization of the optimal parameters `(cfA3, cfB3)` for `u3Param`. -/
theorem u3Param_fastest_iff (a₃ b₃ : ℝ) :
    (fun n : ℕ ↦ u3Param a₃ b₃ n - u3Param a₃ b₃ (n + 1)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-10 : ℝ)) ↔ a₃ = cfA3 ∧ b₃ = cfB3 := by
  have h := fastest_iff_of_expansion (k := 8) (u3Param_sub_u3Param_succ_expansion a₃ b₃)
  rw [show -((8 + 2 : ℕ) : ℝ) = (-10 : ℝ) by norm_num] at h; rw [h, cfA3_def, cfB3_def]
  exact ⟨(fun ⟨h1, h2⟩ ↦ by
    have ha : a₃ = 51396085 / 89664267 := by linarith
    rw [ha] at h2; exact ⟨ha, by linarith⟩), by rintro ⟨rfl, rfl⟩; norm_num⟩

private lemma cf3_diff_expansion :
    (fun n : ℕ ↦ cf3 (n : ℝ) - cf3 ((n + 1 : ℕ) : ℝ) -
      ((1 / 48 : ℝ) * (n : ℝ)⁻¹ ^ 4 - (91 / 2160 : ℝ) * (n : ℝ)⁻¹ ^ 5 +
        (109 / 1728 : ℝ) * (n : ℝ)⁻¹ ^ 6 - (3047 / 36288 : ℝ) * (n : ℝ)⁻¹ ^ 7 +
        (19733 / 186624 : ℝ) * (n : ℝ)⁻¹ ^ 8 - (13417 / 103680 : ℝ) * (n : ℝ)⁻¹ ^ 9 +
        (4895411196240991 / 30079705944637440 : ℝ) * (n : ℝ)⁻¹ ^ 10)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 11) := by
  let num : List ℤ :=
    [617878703905392777958656, 19173135069880970959872, 1082185386453913812295680]
  let numS : List ℤ :=
    [1719237225429187561214208, 2183543907977708595551232, 1082185386453913812295680]
  let psi1 : List ℤ := [113505180, 4083418255, 178132605, 5180725368]
  let psi2 : List ℤ := [9555781408, 19981859569, 15720308709, 5180725368]
  let Trev : List ℤ := [4895411196240991, -3892548366697536, 3180527892476480,
    -2525707231407360, 1897388858776320, -1267246870815744, 626660540513280]
  have hf : ∀ᶠ n : ℕ in atTop, cf3 (n : ℝ) =
      zEval num (n : ℝ) / ((30079705944637440 : ℝ) * (n : ℝ) ^ 2 * zEval psi1 (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [cf3_eq_div_psi1Three (Nat.cast_pos.mpr hn).ne' (by rw [cfB3_def]; positivity),
      show zEval psi1 (n : ℝ) = psi1Three (n : ℝ) by simp [psi1, psi1Three_def]; ring]
    simp only [num, zEval_cons, zEval_nil, mul_zero, add_zero]
    field_simp [(Nat.cast_pos.mpr hn).ne', (psi1Three_pos (Nat.cast_nonneg n)).ne']; ring
  have hf1 : ∀ᶠ n : ℕ in atTop, cf3 ((n + 1 : ℕ) : ℝ) = zEval numS (n : ℝ) /
      ((30079705944637440 : ℝ) * ((n : ℝ) + 1) ^ 2 * zEval psi2 (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [Nat.cast_add, Nat.cast_one,
      cf3_eq_div_psi1Three (by positivity) (by rw [cfB3_def]; positivity), ← psi2Three_eq,
      show zEval psi2 (n : ℝ) = psi2Three (n : ℝ) by simp [psi2, psi2Three_def]; ring]
    simp only [numS, zEval_cons, zEval_nil, mul_zero, add_zero]
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity, (psi2Three_pos (Nat.cast_nonneg n)).ne']; ring
  refine (rational_cf_diff_expansion (f := fun n : ℕ ↦ cf3 (n : ℝ)) (M := (30079705944637440 : ℝ))
    (by norm_num) (m := 10) (d_psi := 3) (by norm_num) (c_psi := 5180725368) (by norm_num)
    hf hf1 rfl rfl rfl rfl (by decide) (T_rev := Trev)).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Trev, zEval_cons, zEval_nil, mul_zero, add_zero, inv_pow]
  field_simp [(Nat.cast_pos.mpr hn).ne']; ring
private lemma u3_sub_u3_succ_order10 :
    (fun n : ℕ ↦ u3 n - u3 (n + 1) - (-7468683007549 / 1114063183134720 : ℝ) * (n : ℝ)⁻¹ ^ 10)
      =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 11) :=
  (u0_sub_u0_succ_expansion.sub cf3_diff_expansion).congr'
    (Eventually.of_forall fun _ ↦ by simp only [u3_def, u3Param_def, ← cf3_def]; ring)
    (EventuallyEq.refl _ _)

/-- Limit `n ^ 10 * (u3 n - u3 (n + 1)) → -7468683007549 / 1114063183134720`. -/
theorem tendsto_rpow_ten_mul_u3_sub_succ :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (10 : ℝ) * (u3 n - u3 (n + 1)))
      Filter.atTop (nhds (-7468683007549 / 1114063183134720)) :=
  tendsto_rpow_mul_of_sub_isBigO u3_sub_u3_succ_order10

/-- Limit `n ^ 9 * u3 n → -7468683007549 / 10026568648212480`. -/
theorem tendsto_rpow_nine_mul_u3 :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (9 : ℝ) * u3 n)
      Filter.atTop (nhds (-7468683007549 / 10026568648212480)) :=
  (step_mortici_rpow (m := 10) (by norm_num) (by norm_num)
    tendsto_u3_zero u3_sub_u3_succ_order10).2.1

/-- Asymptotic bound `u3 n = O(n ^ (-9))`. -/
theorem u3_isBigO : u3 =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-9 : ℝ)) := by
  simpa [show (-((10 - 1 : ℕ) : ℝ)) = (-9 : ℝ) by norm_num] using
    (step_mortici_rpow (m := 10) (by norm_num) rfl tendsto_u3_zero u3_sub_u3_succ_order10).2.2

private lemma relErr_eq_exp_u3_sub_one :
    ∀ᶠ n : ℕ in atTop, (wallisRatio n - sigmaApprox n) / sigmaApprox n = Real.exp (u3 n) - 1 := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hs : sigmaApprox n ≠ 0 :=
    (sigmaApprox_pos (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])).ne'
  rw [wallisRatio_eq_sigmaApprox_mul_exp_u3 hn]; field_simp [hs]
private lemma exp_sub_one_bounds {x : ℝ} (hle : x ≤ 1 / 2) :
    |Real.exp x - 1| ≤ 2 * |x| ∧ 0 ≤ Real.exp x - 1 - x ∧ Real.exp x - 1 - x ≤ 2 * x ^ 2 := by
  have h1x : 0 < 1 - x := by linarith
  have hexp : Real.exp x ≤ (1 - x)⁻¹ := by
    rw [le_inv_comm₀ (Real.exp_pos _) h1x, ← Real.exp_neg]; linarith [Real.add_one_le_exp (-x)]
  have hinv : (1 - x)⁻¹ ≤ 2 := (inv_le_comm₀ h1x (by norm_num)).mpr (by linarith)
  refine ⟨?_, by linarith [Real.add_one_le_exp x], by
    have : (1 - x)⁻¹ - 1 - x = x ^ 2 * (1 - x)⁻¹ := by field_simp [h1x.ne']; ring
    linarith [sub_le_sub_right hexp (1 + x), mul_le_mul_of_nonneg_left hinv (sq_nonneg x)]⟩
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg (by linarith [Real.add_one_le_exp x]), abs_of_nonneg hx]
    have : Real.exp x - 1 ≤ x * (1 - x)⁻¹ :=
      (sub_le_sub_right hexp 1).trans_eq (by field_simp [h1x.ne']; ring)
    linarith [mul_le_mul_of_nonneg_left hinv hx]
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith : x ≤ 0))),
      abs_of_neg (not_le.mp hx)]; linarith [Real.add_one_le_exp x]

/-- Asymptotic equivalence `wallisRatio ~[Filter.atTop] sigmaApprox`. -/
theorem theorem_1 : wallisRatio ~[Filter.atTop] fun n : ℕ ↦ sigmaApprox n := by
  rw [isEquivalent_iff_exists_eq_mul]
  refine ⟨fun n ↦ Real.exp (u3 n), ((Real.continuous_exp.tendsto 0).comp tendsto_u3_zero).congr'
    (Eventually.of_forall fun _ ↦ rfl) |>.trans (by rw [Real.exp_zero]), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa [Pi.mul_apply, mul_comm] using wallisRatio_eq_sigmaApprox_mul_exp_u3 hn

/-- Relative error bound `(wallisRatio n - sigmaApprox n) / sigmaApprox n = O(n ^ (-9))`. -/
theorem wallisRatio_sub_sigmaApprox_div_isBigO :
    (fun n : ℕ ↦ (wallisRatio n - sigmaApprox n) / sigmaApprox n) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-9 : ℝ)) := by
  have h1 : (fun n : ℕ ↦ Real.exp (u3 n) - 1) =O[atTop] u3 := IsBigO.of_bound 2 (by
    filter_upwards [tendsto_u3_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
    simpa [Real.norm_eq_abs] using (exp_sub_one_bounds hn).1)
  exact (h1.trans u3_isBigO).congr' (relErr_eq_exp_u3_sub_one.mono fun _ h ↦ h.symm)
    (EventuallyEq.refl _ _)

/-- Exact leading relative-error limit
`n ^ 9 * ((wallisRatio n - sigmaApprox n) / sigmaApprox n) → -7468683007549 / 10026568648212480`. -/
theorem tendsto_rpow_nine_mul_relErr_sigmaApprox :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (9 : ℝ) * ((wallisRatio n - sigmaApprox n) / sigmaApprox n))
      Filter.atTop (nhds (-7468683007549 / 10026568648212480)) := by
  have hquad : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (9 : ℝ) * (Real.exp (u3 n) - 1 - u3 n))
      atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) ^ (9 : ℝ) * u3 n) * u3 n) atTop (nhds 0) := by
      simpa using ((tendsto_rpow_nine_mul_u3.const_mul 2).mul tendsto_u3_zero)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun n ↦
        mul_nonneg (by positivity) (by linarith [Real.add_one_le_exp (u3 n)])) ?_
    filter_upwards [tendsto_u3_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
    exact (mul_le_mul_of_nonneg_left (exp_sub_one_bounds hn).2.2 (by positivity)).trans_eq (by ring)
  have hlim := tendsto_rpow_nine_mul_u3.add hquad
  rw [add_zero] at hlim; refine hlim.congr' ?_
  filter_upwards [relErr_eq_exp_u3_sub_one] with n hn; rw [hn]; ring

end Papers.arxiv_1712_02107
