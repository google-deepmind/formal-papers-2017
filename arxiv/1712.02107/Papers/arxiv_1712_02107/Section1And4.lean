module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu You, "Approximation and bounds for the
   Wallis ratio", arXiv:1712.02107v1, https://arxiv.org/abs/1712.02107. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_1712_02107.Defs

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Cited Wallis Inequalities and Section 4 Comparison Asymptotics

This module formalizes the cited double inequalities and asymptotic equivalences from Section 1
and the relative-error comparison asymptotics from Section 4 of Xu You's *Approximation and bounds
for the Wallis ratio* (`arXiv:1712.02107v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1712_02107.chen_qi_ineq`,
  `Papers.arxiv_1712_02107.chen_qi_lower_sharp`,
  `Papers.arxiv_1712_02107.chen_qi_upper_sharp`: the Chen–Qi double inequality for the Wallis
  ratio on `1 ≤ n` and best-possible constant theorems for `4 / π - 1` and `1 / 4`.
* `Papers.arxiv_1712_02107.guo_xu_qi_ineq`,
  `Papers.arxiv_1712_02107.guo_xu_qi_lower_sharp`,
  `Papers.arxiv_1712_02107.guo_xu_qi_upper_sharp`: the Guo–Xu–Qi double inequality for the
  Wallis ratio on `2 ≤ n` and best-possible constant theorems for `√(e / π)` and `4 / 3`.
* `Papers.arxiv_1712_02107.wallisRatio_isEquivalent_chi`,
  `Papers.arxiv_1712_02107.wallisRatio_isEquivalent_gammaApprox`,
  `Papers.arxiv_1712_02107.wallisRatio_isEquivalent_alphaApprox`,
  `Papers.arxiv_1712_02107.wallisRatio_isEquivalent_betaApprox`: asymptotic equivalences of
  `wallisRatio` with the Guo–Xu–Qi, Qi–Mortici (`gammaApprox` and `betaApprox`), and Chen–Qi
  (`alphaApprox`) comparison formulas.
* `Papers.arxiv_1712_02107.relErr_alphaApprox_tendsto`,
  `Papers.arxiv_1712_02107.relErr_alphaApprox_isBigO`: exact `n ^ (-2 : ℝ)` relative-error
  asymptotics for `alphaApprox`.
* `Papers.arxiv_1712_02107.relErr_betaApprox_tendsto`,
  `Papers.arxiv_1712_02107.relErr_betaApprox_isBigO`: exact `n ^ (-6 : ℝ)` relative-error
  asymptotics for `betaApprox`.

## Source correspondence

* Section 1 (`main.tex`):
  - Eq. (1.1): `chen_qi_ineq`, `chen_qi_lower_sharp`, `chen_qi_upper_sharp`.
  - Eq. (1.2): `guo_xu_qi_ineq`, `guo_xu_qi_lower_sharp`, `guo_xu_qi_upper_sharp`.
  - Eq. (1.3): `wallisRatio_isEquivalent_chi`.
  - Eq. (1.4): `wallisRatio_isEquivalent_gammaApprox`.
* Section 4 (`main.tex`):
  - Eq. (4.2): `wallisRatio_isEquivalent_alphaApprox`, `relErr_alphaApprox_tendsto`,
    `relErr_alphaApprox_isBigO`.
  - Eq. (4.3): `wallisRatio_isEquivalent_betaApprox`, `relErr_betaApprox_tendsto`,
    `relErr_betaApprox_isBigO`.
  - Eq. (4.4): `wallisRatio_isEquivalent_gammaApprox`.
-/

public section

namespace Papers.arxiv_1712_02107

open Asymptotics Filter Topology
open scoped Nat

/-! ### Chen–Qi double inequality -/

private noncomputable def chenQiSeq (c : ℝ) (n : ℕ) : ℝ :=
  wallisRatio n ^ 2 * Real.pi * ((n : ℝ) + c)

private lemma wallisRatio_sq_mul_wallisW (n : ℕ) :
    wallisRatio n ^ 2 * (Real.Wallis.W n * (2 * (n : ℝ) + 1)) = 1 := by
  rw [wallisRatio_eq_factorial_ratio, Real.Wallis.W_eq_factorial_ratio]
  have h2n_ne : ((2 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow2 : ((2 : ℝ) ^ (2 * n)) ^ 2 = (2 : ℝ) ^ (4 * n) := by
    rw [← pow_mul, show 2 * n * 2 = 4 * n by ring]
  have hpow2_ne : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
  have h2n1_ne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  rw [div_pow, mul_pow, hpow2, ← pow_mul, show 2 * 2 = 4 by norm_num]
  field_simp [h2n_ne, hn_ne, hpow2_ne, h2n1_ne]

private lemma chenQiSeq_eq_wallisW (c : ℝ) (n : ℕ) :
    chenQiSeq c n =
      (Real.pi / (2 * Real.Wallis.W n)) * ((2 * ((n : ℝ) + c)) / (2 * (n : ℝ) + 1)) := by
  have hW_ne : Real.Wallis.W n ≠ 0 := (Real.Wallis.W_pos n).ne'
  have h2n1_ne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have h1 := wallisRatio_sq_mul_wallisW n
  rw [chenQiSeq]
  calc
    wallisRatio n ^ 2 * Real.pi * ((n : ℝ) + c)
        = (wallisRatio n ^ 2 * (Real.Wallis.W n * (2 * (n : ℝ) + 1))) *
            (Real.pi / (2 * Real.Wallis.W n)) * ((2 * ((n : ℝ) + c)) / (2 * (n : ℝ) + 1)) := by
          field_simp [hW_ne, h2n1_ne]
    _ = (Real.pi / (2 * Real.Wallis.W n)) * ((2 * ((n : ℝ) + c)) / (2 * (n : ℝ) + 1)) := by
          rw [h1, one_mul]

private lemma chenQiSeq_tendsto (c : ℝ) :
    Tendsto (chenQiSeq c) atTop (𝓝 1) := by
  have hW : Tendsto (fun n : ℕ ↦ Real.pi / (2 * Real.Wallis.W n)) atTop (𝓝 1) := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have h2W : Tendsto (fun n : ℕ ↦ 2 * Real.Wallis.W n) atTop (𝓝 Real.pi) := by
      have h := (tendsto_const_nhds (x := (2 : ℝ))).mul Real.Wallis.tendsto_W_nhds_pi_div_two
      simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using h
    have hdiv : Tendsto (fun n : ℕ ↦ Real.pi / (2 * Real.Wallis.W n)) atTop
        (𝓝 (Real.pi / Real.pi)) := (tendsto_const_nhds (x := Real.pi)).div h2W hpi_ne
    simpa [div_self hpi_ne] using hdiv
  have hrat : Tendsto (fun n : ℕ ↦ (2 * ((n : ℝ) + c)) / (2 * (n : ℝ) + 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hnum : Tendsto (fun n : ℕ ↦ 2 + 2 * c * (n : ℝ)⁻¹) atTop (𝓝 2) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
    have hden : Tendsto (fun n : ℕ ↦ 2 + (n : ℝ)⁻¹) atTop (𝓝 2) := by
      simpa using tendsto_const_nhds.add hinv
    have hdiv : Tendsto (fun n : ℕ ↦ (2 + 2 * c * (n : ℝ)⁻¹) / (2 + (n : ℝ)⁻¹))
        atTop (𝓝 (2 / 2)) := hnum.div hden (by norm_num)
    rw [div_self two_ne_zero] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    field_simp [hn_pos.ne']
  have hprod := hW.mul hrat
  rw [one_mul] at hprod
  exact hprod.congr fun n ↦ (chenQiSeq_eq_wallisW c n).symm

private lemma chenQiSeq_succ_sub (c : ℝ) (n : ℕ) :
    chenQiSeq c (n + 1) - chenQiSeq c n =
      wallisRatio n ^ 2 * Real.pi *
        (((n : ℝ) + 1) - (4 * (n : ℝ) + 3) * c) / (2 * (n : ℝ) + 2) ^ 2 := by
  rw [chenQiSeq, chenQiSeq, wallisRatio_succ]
  push_cast
  have hden_ne : (2 * (n : ℝ) + 2) ^ 2 ≠ 0 := by positivity
  field_simp [hden_ne]
  ring

private lemma chenQiSeq_le_one_of_step_nonneg {c : ℝ}
    (hstep : ∀ k : ℕ, chenQiSeq c k ≤ chenQiSeq c (k + 1)) (n : ℕ) :
    chenQiSeq c n ≤ 1 := by
  have hmono : ∀ d : ℕ, chenQiSeq c n ≤ chenQiSeq c (d + n) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.succ_add]
      exact ih.trans (hstep (d + n))
  have hlim : Tendsto (fun d : ℕ ↦ chenQiSeq c (d + n)) atTop (𝓝 1) :=
    (chenQiSeq_tendsto c).comp (tendsto_add_atTop_nat n)
  exact ge_of_tendsto hlim (Eventually.of_forall hmono)

private lemma one_le_chenQiSeq_of_step_nonpos {c : ℝ}
    (hstep : ∀ k : ℕ, 2 ≤ k → chenQiSeq c (k + 1) ≤ chenQiSeq c k) {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ chenQiSeq c n := by
  have hanti : ∀ d : ℕ, chenQiSeq c (d + n) ≤ chenQiSeq c n := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.succ_add]
      exact (hstep (d + n) (by omega)).trans ih
  have hlim : Tendsto (fun d : ℕ ↦ chenQiSeq c (d + n)) atTop (𝓝 1) :=
    (chenQiSeq_tendsto c).comp (tendsto_add_atTop_nat n)
  exact le_of_tendsto hlim (Eventually.of_forall hanti)

/-- **Chen–Qi double inequality** for the Wallis ratio (`1 ≤ n`):
`(π * (n + 4 / π - 1))⁻¹/² ≤ W(n) ≤ (π * (n + 1 / 4))⁻¹/²`. -/
theorem chen_qi_ineq {n : ℕ} (hn : 1 ≤ n) :
    1 / Real.sqrt (Real.pi * ((n : ℝ) + 4 / Real.pi - 1)) ≤ wallisRatio n ∧
      wallisRatio n ≤ 1 / Real.sqrt (Real.pi * ((n : ℝ) + 1 / 4)) := by
  have hW_pos : 0 < wallisRatio n := wallisRatio_pos n
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlower : 1 / Real.sqrt (Real.pi * ((n : ℝ) + 4 / Real.pi - 1)) ≤ wallisRatio n := by
    have h4pi : 1 < 4 / Real.pi := (one_lt_div hpi_pos).mpr Real.pi_lt_four
    have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hrad_pos : 0 < Real.pi * ((n : ℝ) + 4 / Real.pi - 1) := by nlinarith
    have hchen_ge1 : 1 ≤ chenQiSeq (4 / Real.pi - 1) n := by
      rcases eq_or_lt_of_le hn with rfl | hn2
      · rw [chenQiSeq, wallisRatio_one]
        norm_num
        field_simp [hpi_pos.ne']
        norm_num
      · refine one_le_chenQiSeq_of_step_nonpos (fun k hk ↦ ?_) hn2
        rw [← sub_nonpos, chenQiSeq_succ_sub]
        have hk_ge2 : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk
        have hpi14 : 14 * Real.pi < 44 := by linarith [Real.pi_lt_d4]
        have hpi5 : 5 * Real.pi - 16 < 0 := by linarith [Real.pi_lt_d4]
        have hnum_pi : ((5 * (k : ℝ) + 4) * Real.pi - (16 * (k : ℝ) + 12)) < 0 := by
          have hid : (5 * (k : ℝ) + 4) * Real.pi - (16 * (k : ℝ) + 12) =
              (5 * Real.pi - 16) * ((k : ℝ) - 2) + (14 * Real.pi - 44) := by ring
          nlinarith
        have hlin : ((k : ℝ) + 1) - (4 * (k : ℝ) + 3) * (4 / Real.pi - 1) < 0 := by
          have hid : ((k : ℝ) + 1) - (4 * (k : ℝ) + 3) * (4 / Real.pi - 1) =
              ((5 * (k : ℝ) + 4) * Real.pi - (16 * (k : ℝ) + 12)) / Real.pi := by
            field_simp [hpi_pos.ne']
            ring
          rw [hid]
          exact div_neg_of_neg_of_pos hnum_pi hpi_pos
        have hden_pos : 0 < (2 * (k : ℝ) + 2) ^ 2 := by positivity
        have hfac_pos : 0 < wallisRatio k ^ 2 * Real.pi :=
          mul_pos (sq_pos_of_pos (wallisRatio_pos k)) hpi_pos
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hfac_pos.le hlin.le)
          hden_pos.le
    have hsq : (1 / Real.sqrt (Real.pi * ((n : ℝ) + 4 / Real.pi - 1))) ^ 2 ≤
        wallisRatio n ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hrad_pos.le, div_le_iff₀ hrad_pos]
      simpa [chenQiSeq, mul_assoc, add_sub_assoc] using hchen_ge1
    exact le_of_sq_le_sq hsq hW_pos.le
  have hupper : wallisRatio n ≤ 1 / Real.sqrt (Real.pi * ((n : ℝ) + 1 / 4)) := by
    have hn_ge0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hrad_pos : 0 < Real.pi * ((n : ℝ) + 1 / 4) := by positivity
    have hchen_le1 : chenQiSeq (1 / 4) n ≤ 1 := by
      refine chenQiSeq_le_one_of_step_nonneg (fun k ↦ ?_) n
      rw [← sub_nonneg, chenQiSeq_succ_sub]
      have hlin : ((k : ℝ) + 1) - (4 * (k : ℝ) + 3) * (1 / 4 : ℝ) = 1 / 4 := by ring
      rw [hlin]
      positivity
    have hsq : wallisRatio n ^ 2 ≤ (1 / Real.sqrt (Real.pi * ((n : ℝ) + 1 / 4))) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hrad_pos.le, le_div_iff₀ hrad_pos]
      simpa [chenQiSeq, mul_assoc] using hchen_le1
    exact le_of_sq_le_sq hsq (div_nonneg zero_le_one (Real.sqrt_nonneg _))
  exact ⟨hlower, hupper⟩

/-! ### Robbins remainder identity for `wallisRatio` and Guo–Xu–Qi inequality -/

private lemma log_wallisRatio_eq_robbinsRem {n : ℕ} (hn : 1 ≤ n) :
    Real.log (wallisRatio n) =
      -(1 / 2 : ℝ) * Real.log (Real.pi * (n : ℝ)) +
        (Real.robbinsRem (2 * n) - 2 * Real.robbinsRem n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2n_pos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by positivity
  have hfac_n_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hfac_2n_pos : (0 : ℝ) < ((2 * n)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (2 * n))
  have hpow2_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
  have hW_log : Real.log (wallisRatio n) =
      Real.log ((2 * n)! : ℝ) - ((2 * n : ℕ) * Real.log 2 + 2 * Real.log (n ! : ℝ)) := by
    rw [wallisRatio_eq_factorial_ratio,
      Real.log_div hfac_2n_pos.ne' (mul_pos hpow2_pos (sq_pos_of_pos hfac_n_pos)).ne',
      Real.log_mul hpow2_pos.ne' (sq_pos_of_pos hfac_n_pos).ne', Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hR2n : Real.log ((2 * n)! : ℝ) =
      ((2 * n : ℕ) : ℝ) * Real.log ((2 * n : ℕ) : ℝ) - ((2 * n : ℕ) : ℝ) +
        Real.log (2 * Real.pi * ((2 * n : ℕ) : ℝ)) / 2 + Real.robbinsRem (2 * n) := by
    rw [Real.robbinsRem_def]
    ring
  have hRn : Real.log (n ! : ℝ) =
      (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) +
        Real.log (2 * Real.pi * (n : ℝ)) / 2 + Real.robbinsRem n := by
    rw [Real.robbinsRem_def]
    ring
  have hlog2n : Real.log ((2 * n : ℕ) : ℝ) = Real.log 2 + Real.log (n : ℝ) := by
    push_cast
    exact Real.log_mul two_ne_zero hn_pos.ne'
  have hlog4pin : Real.log (2 * Real.pi * ((2 * n : ℕ) : ℝ)) =
      2 * Real.log 2 + Real.log (Real.pi * (n : ℝ)) := by
    have hmul : 2 * Real.pi * ((2 * n : ℕ) : ℝ) = (2 : ℝ) ^ 2 * (Real.pi * (n : ℝ)) := by
      push_cast; ring
    rw [hmul, Real.log_mul (by norm_num) (mul_pos Real.pi_pos hn_pos).ne', Real.log_pow]
    push_cast
    ring
  have hlog2pin : Real.log (2 * Real.pi * (n : ℝ)) =
      Real.log 2 + Real.log (Real.pi * (n : ℝ)) := by
    rw [mul_assoc]
    exact Real.log_mul two_ne_zero (mul_pos Real.pi_pos hn_pos).ne'
  rw [hW_log, hR2n, hRn, hlog2n, hlog4pin, hlog2pin]
  push_cast
  ring

private lemma neg_log_one_sub_le_div {x : ℝ} (hx1 : x < 1) :
    -Real.log (1 - x) ≤ x / (1 - x) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
  rw [Real.log_inv] at hle
  have hid : (1 - x)⁻¹ - 1 = x / (1 - x) := by
    field_simp [h1x.ne']
    ring
  linarith

private lemma exp_three_fourths_lt : Real.exp (3 / 4 : ℝ) < (4 / 3 : ℝ) * Real.sqrt Real.pi := by
  have hpow_lhs : Real.exp (3 / 4 : ℝ) ^ 4 < 27 := by
    have h4 : Real.exp (3 / 4 : ℝ) ^ 4 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      norm_num
    rw [h4]
    have hexp3 : Real.exp 1 ^ 3 < 3 ^ 3 := by
      gcongr
      exact Real.exp_one_lt_three
    linarith [show (3 : ℝ) ^ 3 = 27 by norm_num]
  have hpow_rhs : 27 < ((4 / 3 : ℝ) * Real.sqrt Real.pi) ^ 4 := by
    have h4 : ((4 / 3 : ℝ) * Real.sqrt Real.pi) ^ 4 = (256 / 81 : ℝ) * Real.pi ^ 2 := by
      rw [mul_pow, show (Real.sqrt Real.pi) ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 by ring,
        Real.sq_sqrt Real.pi_pos.le]
      ring
    rw [h4]
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by
      nlinarith [Real.pi_gt_three]
    nlinarith
  have hlt4 : Real.exp (3 / 4 : ℝ) ^ 4 < ((4 / 3 : ℝ) * Real.sqrt Real.pi) ^ 4 :=
    hpow_lhs.trans hpow_rhs
  exact lt_of_pow_lt_pow_left₀ 4 (by positivity) hlt4

/-- **Guo–Xu–Qi double inequality** for the Wallis ratio (`2 ≤ n`):
`√(e / π) * (1 - 1 / (2n)) ^ n * √(n - 1) / n < W(n)` and
`W(n) ≤ (4 / 3) * (1 - 1 / (2n)) ^ n * √(n - 1) / n`. -/
theorem guo_xu_qi_ineq {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt (Real.exp 1 / Real.pi) * (1 - 1 / (2 * (n : ℝ))) ^ n *
        (Real.sqrt ((n : ℝ) - 1) / (n : ℝ)) < wallisRatio n ∧
      wallisRatio n ≤ (4 / 3 : ℝ) * (1 - 1 / (2 * (n : ℝ))) ^ n *
        (Real.sqrt ((n : ℝ) - 1) / (n : ℝ)) := by
  have hn_ge2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have h1_pos : 0 < 1 - 1 / (2 * (n : ℝ)) := by
    have : 1 / (2 * (n : ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have h1n_pos : 0 < 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by linarith)
    linarith
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
  have hW_pos : 0 < wallisRatio n := wallisRatio_pos n
  have hlog_sqrt_n : Real.log (Real.sqrt ((n : ℝ) - 1) / (n : ℝ)) =
      -(1 / 2 : ℝ) * Real.log (n : ℝ) + (1 / 2 : ℝ) * Real.log (1 - 1 / (n : ℝ)) := by
    have hdiv : ((n : ℝ) - 1) / (n : ℝ) = 1 - 1 / (n : ℝ) := by
      field_simp [hn_pos.ne']
    rw [Real.log_div (Real.sqrt_pos.mpr hn1_pos).ne' hn_pos.ne', Real.log_sqrt hn1_pos.le,
      ← hdiv, Real.log_div hn1_pos.ne' hn_pos.ne']
    ring
  have hlog_pi_n : Real.log (Real.pi * (n : ℝ)) = Real.log Real.pi + Real.log (n : ℝ) :=
    Real.log_mul Real.pi_pos.ne' hn_pos.ne'
  have hlower : Real.sqrt (Real.exp 1 / Real.pi) * (1 - 1 / (2 * (n : ℝ))) ^ n *
      (Real.sqrt ((n : ℝ) - 1) / (n : ℝ)) < wallisRatio n := by
    have hchi_pos : 0 < Real.sqrt (Real.exp 1 / Real.pi) * (1 - 1 / (2 * (n : ℝ))) ^ n *
        (Real.sqrt ((n : ℝ) - 1) / (n : ℝ)) := by positivity
    rw [← Real.log_lt_log_iff hchi_pos hW_pos]
    have hlog_chi : Real.log (Real.sqrt (Real.exp 1 / Real.pi) * (1 - 1 / (2 * (n : ℝ))) ^ n *
        (Real.sqrt ((n : ℝ) - 1) / (n : ℝ))) =
        1 / 2 - 1 / 2 * Real.log Real.pi + (n : ℝ) * Real.log (1 - 1 / (2 * (n : ℝ))) -
          1 / 2 * Real.log (n : ℝ) + 1 / 2 * Real.log (1 - 1 / (n : ℝ)) := by
      rw [Real.log_mul (mul_pos (Real.sqrt_pos.mpr (div_pos (Real.exp_pos 1) Real.pi_pos))
          (pow_pos h1_pos n)).ne' (div_pos (Real.sqrt_pos.mpr hn1_pos) hn_pos).ne',
        Real.log_mul (Real.sqrt_pos.mpr (div_pos (Real.exp_pos 1) Real.pi_pos)).ne'
          (pow_pos h1_pos n).ne',
        Real.log_sqrt (div_pos (Real.exp_pos 1) Real.pi_pos).le,
        Real.log_div (Real.exp_pos 1).ne' Real.pi_pos.ne', Real.log_exp, Real.log_pow,
        hlog_sqrt_n]
      ring
    have hrob_lo : 0 < Real.robbinsRem (2 * n) :=
      lt_trans (by positivity) (Real.one_div_twelve_mul_add_one_lt_robbinsRem (by omega))
    have hrob_hi : Real.robbinsRem n < 1 / (12 * (n : ℝ)) :=
      Real.robbinsRem_lt_one_div_twelve_mul (by omega)
    have hrob_diff : -(1 / (6 * (n : ℝ))) < Real.robbinsRem (2 * n) - 2 * Real.robbinsRem n := by
      have hid : 2 * (1 / (12 * (n : ℝ))) = 1 / (6 * (n : ℝ)) := by ring
      linarith
    have hlog1 : Real.log (1 - 1 / (2 * (n : ℝ))) ≤ -(1 / (2 * (n : ℝ))) := by
      linarith [Real.log_le_sub_one_of_pos h1_pos]
    have hlog2 : Real.log (1 - 1 / (n : ℝ)) ≤ -(1 / (n : ℝ)) := by
      linarith [Real.log_le_sub_one_of_pos h1n_pos]
    have hmul1 : (n : ℝ) * Real.log (1 - 1 / (2 * (n : ℝ))) ≤ -(1 / 2) := by
      have h := mul_le_mul_of_nonneg_left hlog1 hn_pos.le
      have hid : (n : ℝ) * (-(1 / (2 * (n : ℝ)))) = -(1 / 2) := by field_simp [hn_pos.ne']
      linarith
    have hchi_sum : 1 / 2 + (n : ℝ) * Real.log (1 - 1 / (2 * (n : ℝ))) +
        1 / 2 * Real.log (1 - 1 / (n : ℝ)) ≤ -(1 / (2 * (n : ℝ))) := by
      have hid : 1 / 2 * (-(1 / (n : ℝ))) = -(1 / (2 * (n : ℝ))) := by ring
      linarith
    have hgap : -(1 / (2 * (n : ℝ))) < -(1 / (6 * (n : ℝ))) := by
      have hpos : 0 < 1 / (3 * (n : ℝ)) := by positivity
      have hid : -(1 / (6 * (n : ℝ))) - (-(1 / (2 * (n : ℝ)))) = 1 / (3 * (n : ℝ)) := by
        field_simp [hn_pos.ne']; ring
      linarith
    rw [hlog_chi, log_wallisRatio_eq_robbinsRem (by omega), hlog_pi_n]
    have hmain : 1 / 2 - 1 / 2 * Real.log Real.pi + (n : ℝ) * Real.log (1 - 1 / (2 * (n : ℝ))) -
        1 / 2 * Real.log (n : ℝ) + 1 / 2 * Real.log (1 - 1 / (n : ℝ)) =
        -(1 / 2 : ℝ) * (Real.log Real.pi + Real.log (n : ℝ)) +
          (1 / 2 + (n : ℝ) * Real.log (1 - 1 / (2 * (n : ℝ))) +
            1 / 2 * Real.log (1 - 1 / (n : ℝ))) := by ring
    rw [hmain]
    linarith
  have hupper : wallisRatio n ≤ (4 / 3 : ℝ) * (1 - 1 / (2 * (n : ℝ))) ^ n *
      (Real.sqrt ((n : ℝ) - 1) / (n : ℝ)) := by
    rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | hn4
    · rw [wallisRatio_two]
      norm_num
    · have hW3 : wallisRatio 3 = 5 / 16 := by
        change wallisRatio (2 + 1) = 5 / 16
        rw [wallisRatio_succ, wallisRatio_two]
        norm_num
      rw [hW3]
      norm_num
      have hsq : (5 / 16 : ℝ) ^ 2 ≤ (125 / 162 * (Real.sqrt 2 / 3)) ^ 2 := by
        simp only [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      exact le_of_sq_le_sq hsq (by positivity)
    · have hn_ge4 : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn4
      have hrhs_pos : 0 < (4 / 3 : ℝ) * (1 - 1 / (2 * (n : ℝ))) ^ n *
          (Real.sqrt ((n : ℝ) - 1) / (n : ℝ)) := by positivity
      rw [← Real.log_le_log_iff hW_pos hrhs_pos]
      have hlog_rhs : Real.log ((4 / 3 : ℝ) * (1 - 1 / (2 * (n : ℝ))) ^ n *
          (Real.sqrt ((n : ℝ) - 1) / (n : ℝ))) =
          Real.log (4 / 3) + (n : ℝ) * Real.log (1 - 1 / (2 * (n : ℝ))) -
            1 / 2 * Real.log (n : ℝ) + 1 / 2 * Real.log (1 - 1 / (n : ℝ)) := by
        rw [Real.log_mul (mul_pos (by norm_num) (pow_pos h1_pos n)).ne'
            (div_pos (Real.sqrt_pos.mpr hn1_pos) hn_pos).ne',
          Real.log_mul (by norm_num) (pow_pos h1_pos n).ne', Real.log_pow, hlog_sqrt_n]
        ring
      have hrob2n : Real.robbinsRem (2 * n) < 1 / (24 * (n : ℝ)) := by
        have h := Real.robbinsRem_lt_one_div_twelve_mul (n := 2 * n) (by omega)
        have hid : 1 / (12 * ((2 * n : ℕ) : ℝ)) = 1 / (24 * (n : ℝ)) := by
          push_cast; ring
        linarith
      have hrob_pos : 0 < Real.robbinsRem n :=
        lt_trans (by positivity) (Real.one_div_twelve_mul_add_one_lt_robbinsRem (by omega))
      have hrob24 : Real.robbinsRem (2 * n) - 2 * Real.robbinsRem n < 1 / 96 := by
        have h96 : 1 / (24 * (n : ℝ)) ≤ 1 / 96 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      have hlog1_neg : -Real.log (1 - 1 / (2 * (n : ℝ))) ≤ 1 / (2 * (n : ℝ) - 1) := by
        have h := neg_log_one_sub_le_div ((div_lt_one (by positivity)).mpr (by linarith) :
          1 / (2 * (n : ℝ)) < 1)
        have hid : (1 / (2 * (n : ℝ))) / (1 - 1 / (2 * (n : ℝ))) = 1 / (2 * (n : ℝ) - 1) := by
          field_simp [hn_pos.ne']
        linarith
      have hmul1_neg : -(n : ℝ) * Real.log (1 - 1 / (2 * (n : ℝ))) ≤ 4 / 7 := by
        have h1 : (n : ℝ) * (-Real.log (1 - 1 / (2 * (n : ℝ)))) ≤
            (n : ℝ) * (1 / (2 * (n : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hlog1_neg hn_pos.le
        have hid1 : -(n : ℝ) * Real.log (1 - 1 / (2 * (n : ℝ))) =
            (n : ℝ) * (-Real.log (1 - 1 / (2 * (n : ℝ)))) := by ring
        have hid2 : (n : ℝ) * (1 / (2 * (n : ℝ) - 1)) = (n : ℝ) / (2 * (n : ℝ) - 1) := by ring
        have h2 : (n : ℝ) / (2 * (n : ℝ) - 1) ≤ 4 / 7 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
        linarith
      have hlog2_neg : -Real.log (1 - 1 / (n : ℝ)) ≤ 1 / ((n : ℝ) - 1) := by
        have h := neg_log_one_sub_le_div ((div_lt_one hn_pos).mpr (by linarith) :
          1 / (n : ℝ) < 1)
        have hid : (1 / (n : ℝ)) / (1 - 1 / (n : ℝ)) = 1 / ((n : ℝ) - 1) := by
          field_simp [hn_pos.ne']
        linarith
      have hmul2_neg : -(1 / 2 : ℝ) * Real.log (1 - 1 / (n : ℝ)) ≤ 1 / 6 := by
        have hid1 : 1 / 2 * (1 / ((n : ℝ) - 1)) = 1 / (2 * ((n : ℝ) - 1)) := by
          rw [one_div_mul_one_div]
        have h1 : -(1 / 2 : ℝ) * Real.log (1 - 1 / (n : ℝ)) ≤ 1 / (2 * ((n : ℝ) - 1)) := by
          linarith
        have h2 : 1 / (2 * ((n : ℝ) - 1)) ≤ 1 / 6 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      have hconst : (3 / 4 : ℝ) < Real.log (4 / 3) + 1 / 2 * Real.log Real.pi := by
        have hexp := (Real.log_lt_log_iff (Real.exp_pos _) (by positivity)).mpr exp_three_fourths_lt
        rw [Real.log_exp, Real.log_mul (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos).ne',
          Real.log_sqrt Real.pi_pos.le] at hexp
        linarith
      rw [log_wallisRatio_eq_robbinsRem (by omega), hlog_pi_n, hlog_rhs]
      have hlin : -(1 / 2 : ℝ) * (Real.log Real.pi + Real.log (n : ℝ)) +
          (Real.robbinsRem (2 * n) - 2 * Real.robbinsRem n) ≤
          Real.log (4 / 3) + (n : ℝ) * Real.log (1 - 1 / (2 * (n : ℝ))) -
            1 / 2 * Real.log (n : ℝ) + 1 / 2 * Real.log (1 - 1 / (n : ℝ)) := by
        have hid : -(1 / 2 : ℝ) * (Real.log Real.pi + Real.log (n : ℝ)) =
            -(1 / 2 : ℝ) * Real.log Real.pi - 1 / 2 * Real.log (n : ℝ) := by ring
        rw [hid]
        linarith
      exact hlin
  exact ⟨hlower, hupper⟩

/-! ### Asymptotic equivalences and Section 4 relative-error rates -/

private lemma isEquivalent_of_log_sub_tendsto_zero {f g : ℕ → ℝ}
    (hf : ∀ᶠ n in atTop, 0 < f n) (hg : ∀ᶠ n in atTop, 0 < g n)
    (hlog : Tendsto (fun n ↦ Real.log (f n) - Real.log (g n)) atTop (𝓝 0)) :
    f ~[atTop] g := by
  refine isEquivalent_of_tendsto_one ?_
  have hexp : Tendsto (fun n ↦ Real.exp (Real.log (f n) - Real.log (g n))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hlog
  refine hexp.congr' ?_
  filter_upwards [hf, hg] with n hfn hgn
  rw [Pi.div_apply, Real.exp_sub, Real.exp_log hfn, Real.exp_log hgn]

private lemma tendsto_robbinsRem_zero :
    Tendsto Real.robbinsRem atTop (𝓝 0) := by
  have hbd : Tendsto (fun n : ℕ ↦ 1 / (12 * (n : ℝ))) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ ↦ 12 * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 12)
    exact ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h).congr fun _ ↦ rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (lt_trans (by positivity) (Real.one_div_twelve_mul_add_one_lt_robbinsRem hn)).le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (Real.robbinsRem_lt_one_div_twelve_mul hn).le

private lemma tendsto_mul_log_one_sub_half_inv :
    Tendsto (fun x : ℝ ↦ x * Real.log (1 - 1 / (2 * x)) + 1 / 2) atTop (𝓝 0) := by
  have hbd : Tendsto (fun x : ℝ ↦ -(1 / (2 * (2 * x - 1)))) atTop (𝓝 0) := by
    have hden : Tendsto (fun x : ℝ ↦ 2 * (2 * x - 1)) atTop atTop := by
      have h1 : Tendsto (fun x : ℝ ↦ 2 * x + (-1 : ℝ)) atTop atTop :=
        ((tendsto_id (α := ℝ)).const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
      have h2 := h1.const_mul_atTop (zero_lt_two : (0 : ℝ) < 2)
      exact h2.congr fun x ↦ by ring
    simpa only [neg_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden).neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbd tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlt1 : 1 / (2 * x) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hneg := neg_log_one_sub_le_div hlt1
    have hid : (1 / (2 * x)) / (1 - 1 / (2 * x)) = 1 / (2 * x - 1) := by
      field_simp [hx_pos.ne']
    rw [hid] at hneg
    have hmul : x * (-Real.log (1 - 1 / (2 * x))) ≤ x * (1 / (2 * x - 1)) :=
      mul_le_mul_of_nonneg_left hneg hx_pos.le
    have hne : 2 * x - 1 ≠ 0 := by linarith
    have hid2 : x * (1 / (2 * x - 1)) - 1 / 2 = 1 / (2 * (2 * x - 1)) := by
      rw [mul_one_div, div_sub_div _ _ hne two_ne_zero]
      ring
    linarith
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have h1x : 0 < 1 - 1 / (2 * x) := by
      have : 1 / (2 * x) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    have hle := Real.log_le_sub_one_of_pos h1x
    have hlog_le : Real.log (1 - 1 / (2 * x)) ≤ -(1 / (2 * x)) := by linarith
    have hmul : x * Real.log (1 - 1 / (2 * x)) ≤ x * (-(1 / (2 * x))) :=
      mul_le_mul_of_nonneg_left hlog_le hx_pos.le
    have hid : x * (-(1 / (2 * x))) = -(1 / 2) := by field_simp [hx_pos.ne']
    linarith

/-- Guo–Xu–Qi asymptotic equivalence for the Wallis ratio. -/
theorem wallisRatio_isEquivalent_chi :
    wallisRatio ~[atTop]
      (fun n : ℕ ↦ Real.sqrt (Real.exp 1 / Real.pi) * (1 - 1 / (2 * (n : ℝ))) ^ n *
        (Real.sqrt ((n : ℝ) - 1) / (n : ℝ))) := by
  refine isEquivalent_of_log_sub_tendsto_zero (Eventually.of_forall wallisRatio_pos) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_ge2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
    have h1_pos : 0 < 1 - 1 / (2 * (n : ℝ)) := by
      have : 1 / (2 * (n : ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    positivity
  · have hrob : Tendsto (fun n : ℕ ↦ Real.robbinsRem (2 * n) - 2 * Real.robbinsRem n)
        atTop (𝓝 0) := by
      have h2 : Tendsto (fun n : ℕ ↦ Real.robbinsRem (2 * n)) atTop (𝓝 0) :=
        tendsto_robbinsRem_zero.comp (tendsto_id.const_mul_atTop' zero_lt_two)
      simpa using h2.sub (tendsto_robbinsRem_zero.const_mul 2)
    have hchi1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (1 - 1 / (2 * (n : ℝ))) + 1 / 2)
        atTop (𝓝 0) :=
      tendsto_mul_log_one_sub_half_inv.comp tendsto_natCast_atTop_atTop
    have hchi2 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * Real.log (1 - 1 / (n : ℝ)))
        atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa using (Real.continuousAt_log one_ne_zero).tendsto.comp hinv |>.const_mul (1 / 2 : ℝ)
    have hcomb := (hrob.sub hchi1).sub hchi2
    simp only [sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_ge2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
    have h1_pos : 0 < 1 - 1 / (2 * (n : ℝ)) := by
      have : 1 / (2 * (n : ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    have hdiv : ((n : ℝ) - 1) / (n : ℝ) = 1 - 1 / (n : ℝ) := by field_simp [hn_pos.ne']
    have hlog_sqrt_n : Real.log (Real.sqrt ((n : ℝ) - 1) / (n : ℝ)) =
        -(1 / 2 : ℝ) * Real.log (n : ℝ) + (1 / 2 : ℝ) * Real.log (1 - 1 / (n : ℝ)) := by
      rw [Real.log_div (Real.sqrt_pos.mpr hn1_pos).ne' hn_pos.ne', Real.log_sqrt hn1_pos.le,
        ← hdiv, Real.log_div hn1_pos.ne' hn_pos.ne']
      ring
    have hlog_chi : Real.log (Real.sqrt (Real.exp 1 / Real.pi) * (1 - 1 / (2 * (n : ℝ))) ^ n *
        (Real.sqrt ((n : ℝ) - 1) / (n : ℝ))) =
        1 / 2 - 1 / 2 * Real.log Real.pi + (n : ℝ) * Real.log (1 - 1 / (2 * (n : ℝ))) -
          1 / 2 * Real.log (n : ℝ) + 1 / 2 * Real.log (1 - 1 / (n : ℝ)) := by
      rw [Real.log_mul (mul_pos (Real.sqrt_pos.mpr (div_pos (Real.exp_pos 1) Real.pi_pos))
          (pow_pos h1_pos n)).ne' (div_pos (Real.sqrt_pos.mpr hn1_pos) hn_pos).ne',
        Real.log_mul (Real.sqrt_pos.mpr (div_pos (Real.exp_pos 1) Real.pi_pos)).ne'
          (pow_pos h1_pos n).ne',
        Real.log_sqrt (div_pos (Real.exp_pos 1) Real.pi_pos).le,
        Real.log_div (Real.exp_pos 1).ne' Real.pi_pos.ne', Real.log_exp, Real.log_pow,
        hlog_sqrt_n]
      ring
    rw [log_wallisRatio_eq_robbinsRem (by omega),
      Real.log_mul Real.pi_pos.ne' hn_pos.ne', hlog_chi]
    ring

/-- Qi–Mortici asymptotic equivalence for `gammaApprox`. -/
theorem wallisRatio_isEquivalent_gammaApprox :
    wallisRatio ~[atTop] (fun n : ℕ ↦ gammaApprox (n : ℝ)) := by
  refine isEquivalent_of_log_sub_tendsto_zero (Eventually.of_forall wallisRatio_pos) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    exact gammaApprox_pos (by linarith)
  · have hrob : Tendsto (fun n : ℕ ↦ Real.robbinsRem (2 * n) - 2 * Real.robbinsRem n)
        atTop (𝓝 0) := by
      have h2 : Tendsto (fun n : ℕ ↦ Real.robbinsRem (2 * n)) atTop (𝓝 0) :=
        tendsto_robbinsRem_zero.comp (tendsto_id.const_mul_atTop' zero_lt_two)
      simpa using h2.sub (tendsto_robbinsRem_zero.const_mul 2)
    have hshift : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1 / 3) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hgam : Tendsto
        (fun n : ℕ ↦ ((n : ℝ) + 1 / 3) * Real.log (1 - 1 / (2 * ((n : ℝ) + 1 / 3))) + 1 / 2)
        atTop (𝓝 0) :=
      tendsto_mul_log_one_sub_half_inv.comp hshift
    have hcomb := hrob.sub hgam
    rw [sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have h1_pos : 0 < 1 - 1 / (2 * ((n : ℝ) + 1 / 3)) := by
      have : 1 / (2 * ((n : ℝ) + 1 / 3)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    have hsqrt_pos : 0 < Real.sqrt (Real.exp 1 / Real.pi) :=
      Real.sqrt_pos.mpr (div_pos (Real.exp_pos 1) Real.pi_pos)
    have hrpow_pos : 0 < (1 - 1 / (2 * ((n : ℝ) + 1 / 3))) ^ ((n : ℝ) + 1 / 3) :=
      Real.rpow_pos_of_pos h1_pos _
    have hlog_gam : Real.log (gammaApprox (n : ℝ)) =
        1 / 2 - 1 / 2 * Real.log Real.pi +
          ((n : ℝ) + 1 / 3) * Real.log (1 - 1 / (2 * ((n : ℝ) + 1 / 3))) -
          1 / 2 * Real.log (n : ℝ) := by
      rw [gammaApprox_def, Real.log_mul (mul_pos hsqrt_pos hrpow_pos).ne'
          (div_pos zero_lt_one (Real.sqrt_pos.mpr hn_pos)).ne',
        Real.log_mul hsqrt_pos.ne' hrpow_pos.ne',
        Real.log_sqrt (div_pos (Real.exp_pos 1) Real.pi_pos).le,
        Real.log_div (Real.exp_pos 1).ne' Real.pi_pos.ne', Real.log_exp,
        Real.log_rpow h1_pos, Real.log_div one_ne_zero (Real.sqrt_pos.mpr hn_pos).ne',
        Real.log_one, Real.log_sqrt hn_pos.le]
      ring
    rw [log_wallisRatio_eq_robbinsRem hn, Real.log_mul Real.pi_pos.ne' hn_pos.ne', hlog_gam]
    ring

private lemma tendsto_and_isBigO_relErr_of_log_ratio {g : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (hg_pos : ∀ᶠ n in atTop, 0 < g n)
    (hlog : ∃ C : ℝ, ∀ᶠ n in atTop,
      |Real.log (wallisRatio n) - Real.log (g n) - c / (n : ℝ) ^ k| ≤ C / (n : ℝ) ^ (k + 1)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (k : ℝ) * ((wallisRatio n - g n) / wallisRatio n))
        atTop (𝓝 c) ∧
      (fun n : ℕ ↦ (wallisRatio n - g n) / wallisRatio n) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ))) := by
  obtain ⟨C, hC⟩ := hlog
  let R : ℕ → ℝ := fun n ↦ Real.log (wallisRatio n) - Real.log (g n)
  have hR_bound : ∀ᶠ n in atTop, |R n| ≤ (|c| + |C|) / (n : ℝ) ^ k := by
    filter_upwards [eventually_ge_atTop 1, hC] with n hn hCn
    have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have hpow_le : (n : ℝ) ^ k ≤ (n : ℝ) ^ (k + 1) :=
      pow_le_pow_right₀ hn_ge1 (Nat.le_succ k)
    have htri : |R n| ≤ |R n - c / (n : ℝ) ^ k| + |c / (n : ℝ) ^ k| := by
      calc
        |R n| = |(R n - c / (n : ℝ) ^ k) + c / (n : ℝ) ^ k| := by ring_nf
        _ ≤ |R n - c / (n : ℝ) ^ k| + |c / (n : ℝ) ^ k| := abs_add_le _ _
    have hC_le : C / (n : ℝ) ^ (k + 1) ≤ |C| / (n : ℝ) ^ k := by
      calc
        C / (n : ℝ) ^ (k + 1) ≤ |C| / (n : ℝ) ^ (k + 1) :=
          div_le_div_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ |C| / (n : ℝ) ^ k :=
          div_le_div_of_nonneg_left (abs_nonneg C) (by positivity) hpow_le
    have hc_abs : |c / (n : ℝ) ^ k| = |c| / (n : ℝ) ^ k := by
      rw [abs_div, abs_of_pos (pow_pos hn_pos k)]
    linarith [show |C| / (n : ℝ) ^ k + |c| / (n : ℝ) ^ k = (|c| + |C|) / (n : ℝ) ^ k by ring]
  have hR_zero : Tendsto R atTop (𝓝 0) := by
    have hbd : Tendsto (fun n : ℕ ↦ (|c| + |C|) / (n : ℝ) ^ k) atTop (𝓝 0) := by
      have hpow_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k) atTop atTop :=
        (tendsto_pow_atTop (by omega : k ≠ 0)).comp tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hpow_top
    exact squeeze_zero_norm' hR_bound hbd
  have hR_le1 : ∀ᶠ n in atTop, |-R n| ≤ 1 := by
    filter_upwards [hR_zero.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    rw [abs_neg]
    exact hn.le
  have hE_bound : ∀ᶠ n in atTop,
      |(wallisRatio n - g n) / wallisRatio n - c / (n : ℝ) ^ k| ≤
        (C + (|c| + |C|) ^ 2) / (n : ℝ) ^ (k + 1) := by
    filter_upwards [eventually_ge_atTop 1, hg_pos, hC, hR_bound, hR_le1] with
        n hn hgn hCn hRn hR1
    have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have hW_pos : 0 < wallisRatio n := wallisRatio_pos n
    have hE_eq : (wallisRatio n - g n) / wallisRatio n = 1 - Real.exp (-R n) := by
      have hexp : Real.exp (-R n) = g n / wallisRatio n := by
        dsimp [R]
        rw [neg_sub, Real.exp_sub, Real.exp_log hgn, Real.exp_log hW_pos]
      rw [hexp, sub_div, div_self hW_pos.ne']
    have hexp_err := Real.abs_exp_sub_one_sub_id_le hR1
    have hR2 : (-R n) ^ 2 ≤ (|c| + |C|) ^ 2 / (n : ℝ) ^ (k + 1) := by
      have hsq : (-R n) ^ 2 ≤ ((|c| + |C|) / (n : ℝ) ^ k) ^ 2 := by
        rw [neg_sq, ← sq_abs (R n)]
        exact pow_le_pow_left₀ (abs_nonneg _) hRn 2
      have hpow2 : (n : ℝ) ^ (k + 1) ≤ (n : ℝ) ^ (2 * k) :=
        pow_le_pow_right₀ hn_ge1 (by omega)
      calc
        (-R n) ^ 2 ≤ ((|c| + |C|) / (n : ℝ) ^ k) ^ 2 := hsq
        _ = (|c| + |C|) ^ 2 / (n : ℝ) ^ (2 * k) := by
          rw [div_pow, ← pow_mul, mul_comm k 2]
        _ ≤ (|c| + |C|) ^ 2 / (n : ℝ) ^ (k + 1) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hpow2
    have htri : |(1 - Real.exp (-R n)) - c / (n : ℝ) ^ k| ≤
        |R n - c / (n : ℝ) ^ k| + |Real.exp (-R n) - 1 - (-R n)| := by
      calc
        |(1 - Real.exp (-R n)) - c / (n : ℝ) ^ k|
            = |(R n - c / (n : ℝ) ^ k) - (Real.exp (-R n) - 1 - (-R n))| := by ring_nf
        _ ≤ |R n - c / (n : ℝ) ^ k| + |Real.exp (-R n) - 1 - (-R n)| := abs_sub _ _
    rw [hE_eq]
    linarith [show C / (n : ℝ) ^ (k + 1) + (|c| + |C|) ^ 2 / (n : ℝ) ^ (k + 1) =
      (C + (|c| + |C|) ^ 2) / (n : ℝ) ^ (k + 1) by ring]
  have hmul_bound : ∀ᶠ n : ℕ in atTop,
      |(n : ℝ) ^ (k : ℝ) * ((wallisRatio n - g n) / wallisRatio n) - c| ≤
        (C + (|c| + |C|) ^ 2) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1, hE_bound] with n hn hEn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpow_k : (n : ℝ) ^ (k : ℝ) = (n : ℝ) ^ k := Real.rpow_natCast (n : ℝ) k
    have hpow_pos : 0 < (n : ℝ) ^ k := pow_pos hn_pos k
    have hid : (n : ℝ) ^ (k : ℝ) * ((wallisRatio n - g n) / wallisRatio n) - c =
        (n : ℝ) ^ k * ((wallisRatio n - g n) / wallisRatio n - c / (n : ℝ) ^ k) := by
      rw [hpow_k]
      field_simp [hpow_pos.ne']
    rw [hid, abs_mul, abs_of_pos hpow_pos]
    calc
      (n : ℝ) ^ k * |(wallisRatio n - g n) / wallisRatio n - c / (n : ℝ) ^ k|
          ≤ (n : ℝ) ^ k * ((C + (|c| + |C|) ^ 2) / (n : ℝ) ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left hEn hpow_pos.le
      _ = (C + (|c| + |C|) ^ 2) / (n : ℝ) := by
        field_simp [hn_pos.ne', hpow_pos.ne']
        rw [pow_succ]
        ring
  have htend : Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (k : ℝ) * ((wallisRatio n - g n) / wallisRatio n))
      atTop (𝓝 c) := by
    have hbd : Tendsto (fun n : ℕ ↦ (C + (|c| + |C|) ^ 2) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hmul_bound hbd)
  have hbigO : (fun n : ℕ ↦ (wallisRatio n - g n) / wallisRatio n) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ))) := by
    refine IsBigO.of_bound (|c| + 1) ?_
    have hle : ∀ᶠ n : ℕ in atTop,
        |(n : ℝ) ^ (k : ℝ) * ((wallisRatio n - g n) / wallisRatio n)| ≤ |c| + 1 := by
      filter_upwards [htend.eventually (Metric.ball_mem_nhds c zero_lt_one)] with n hn
      rw [Real.dist_eq] at hn
      linarith [abs_sub_abs_le_abs_sub
        ((n : ℝ) ^ (k : ℝ) * ((wallisRatio n - g n) / wallisRatio n)) c]
    filter_upwards [eventually_ge_atTop 1, hle] with n hn hle_n
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpow_pos : 0 < (n : ℝ) ^ (k : ℝ) := Real.rpow_pos_of_pos hn_pos k
    have hneg_pow : (n : ℝ) ^ (-(k : ℝ)) = ((n : ℝ) ^ (k : ℝ))⁻¹ :=
      Real.rpow_neg hn_pos.le k
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn_pos _),
      hneg_pow, ← div_eq_mul_inv, le_div_iff₀ hpow_pos, mul_comm]
    simpa [abs_mul, abs_of_pos hpow_pos] using hle_n
  exact ⟨htend, hbigO⟩

private lemma robbinsRem_diff_order_three {n : ℕ} (hn : 1 ≤ n) :
    |(Real.robbinsRem (2 * n) - 2 * Real.robbinsRem n) - (-1 / (8 * (n : ℝ)))| ≤
      (1 / 2880 + 1 / 180 : ℝ) / (n : ℝ) ^ 3 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2n_pos : (0 : ℝ) < (2 * n : ℕ) := by positivity
  have hb4 : (bernoulli 4 : ℝ) = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
    norm_num
  have h1 := Real.abs_binetMu_sub_sum_le h2n_pos 1
  have h2 := Real.abs_binetMu_sub_sum_le hn_pos 1
  simp only [Finset.sum_range_one, mul_zero, zero_add, mul_one, pow_one, Nat.reduceMul,
    Nat.reduceAdd, Nat.cast_zero, Nat.cast_one, bernoulli_two, Rat.cast_inv, Rat.cast_ofNat,
    hb4] at h1 h2
  rw [← Real.robbinsRem_eq_binetMu (by omega : 1 ≤ 2 * n)] at h1
  rw [← Real.robbinsRem_eq_binetMu hn] at h2
  have h1' : |Real.robbinsRem (2 * n) - 1 / (24 * (n : ℝ))| ≤ (1 / 2880 : ℝ) / (n : ℝ) ^ 3 := by
    calc
      |Real.robbinsRem (2 * n) - 1 / (24 * (n : ℝ))|
          = |Real.robbinsRem (2 * n) - (6 : ℝ)⁻¹ / (2 * ((2 * n : ℕ) : ℝ))| := by
            congr 2; push_cast; ring
      _ ≤ |(-1 / 30 : ℝ)| / (2 * (1 + 1) * (2 + 1) * ((2 * n : ℕ) : ℝ) ^ 3) := h1
      _ = (1 / 2880 : ℝ) / (n : ℝ) ^ 3 := by
            rw [abs_of_neg (by norm_num : (-1 / 30 : ℝ) < 0)]; push_cast; ring
  have h2' : |Real.robbinsRem n - 1 / (12 * (n : ℝ))| ≤ (1 / 360 : ℝ) / (n : ℝ) ^ 3 := by
    calc
      |Real.robbinsRem n - 1 / (12 * (n : ℝ))|
          = |Real.robbinsRem n - (6 : ℝ)⁻¹ / (2 * (n : ℝ))| := by
            congr 2; ring
      _ ≤ |(-1 / 30 : ℝ)| / (2 * (1 + 1) * (2 + 1) * (n : ℝ) ^ 3) := h2
      _ = (1 / 360 : ℝ) / (n : ℝ) ^ 3 := by
            rw [abs_of_neg (by norm_num : (-1 / 30 : ℝ) < 0)]; ring
  have hid : (Real.robbinsRem (2 * n) - 2 * Real.robbinsRem n) - (-1 / (8 * (n : ℝ))) =
      (Real.robbinsRem (2 * n) - 1 / (24 * (n : ℝ))) -
        2 * (Real.robbinsRem n - 1 / (12 * (n : ℝ))) := by
    field_simp [hn_pos.ne']
    ring
  rw [hid]
  have htri : |(Real.robbinsRem (2 * n) - 1 / (24 * (n : ℝ))) -
      2 * (Real.robbinsRem n - 1 / (12 * (n : ℝ)))| ≤
      |Real.robbinsRem (2 * n) - 1 / (24 * (n : ℝ))| +
        2 * |Real.robbinsRem n - 1 / (12 * (n : ℝ))| := by
    have h := abs_sub (Real.robbinsRem (2 * n) - 1 / (24 * (n : ℝ)))
      (2 * (Real.robbinsRem n - 1 / (12 * (n : ℝ))))
    rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith [show (1 / 2880 : ℝ) / (n : ℝ) ^ 3 + 2 * ((1 / 360 : ℝ) / (n : ℝ) ^ 3) =
    (1 / 2880 + 1 / 180 : ℝ) / (n : ℝ) ^ 3 by ring]

private lemma alphaApprox_relErr_pair :
    Tendsto
        (fun n : ℕ ↦ (n : ℝ) ^ (2 : ℝ) * ((wallisRatio n - alphaApprox (n : ℝ)) / wallisRatio n))
        atTop (nhds (-1 / 64)) ∧
      (fun n : ℕ ↦ (wallisRatio n - alphaApprox (n : ℝ)) / wallisRatio n) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) := by
  refine tendsto_and_isBigO_relErr_of_log_ratio (k := 2) (c := -1 / 64) (by decide) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    rw [alphaApprox_def]
    exact div_pos zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  · refine ⟨1 / 2880 + 1 / 180 + 1 / 96, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have hlog_alpha : Real.log (alphaApprox (n : ℝ)) =
        -(1 / 2 : ℝ) * Real.log (Real.pi * (n : ℝ)) -
          (1 / 2 : ℝ) * Real.log (1 + 1 / (4 * (n : ℝ))) := by
      have hfac : Real.pi * ((n : ℝ) + 1 / 4) =
          (Real.pi * (n : ℝ)) * (1 + 1 / (4 * (n : ℝ))) := by
        field_simp [hn_pos.ne']
      rw [alphaApprox_def, Real.log_div one_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne',
        Real.log_one, Real.log_sqrt (by positivity), hfac,
        Real.log_mul (mul_pos Real.pi_pos hn_pos).ne' (by positivity)]
      ring
    have hx_abs : |-(1 / (4 * (n : ℝ)))| < 1 := by
      rw [abs_neg, abs_of_pos (by positivity)]
      exact (div_lt_one (by positivity)).mpr (by linarith)
    have hlog_series := Real.abs_log_sub_add_sum_range_le hx_abs 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add] at hlog_series
    have hseries_bd : |1 / 2 * Real.log (1 + 1 / (4 * (n : ℝ))) -
        (1 / (8 * (n : ℝ)) - 1 / (64 * (n : ℝ) ^ 2))| ≤ (1 / 96 : ℝ) / (n : ℝ) ^ 3 := by
      have hsub : 1 - (-(1 / (4 * (n : ℝ)))) = 1 + 1 / (4 * (n : ℝ)) := by ring
      have hsum : (-(1 / (4 * (n : ℝ)))) ^ (0 + 1) / ((0 : ℕ) + 1 : ℝ) +
          (-(1 / (4 * (n : ℝ)))) ^ (1 + 1) / ((1 : ℕ) + 1 : ℝ) =
          -(1 / (4 * (n : ℝ))) + 1 / (32 * (n : ℝ) ^ 2) := by ring
      have hden_ge : (3 / 4 : ℝ) ≤ 1 - |-(1 / (4 * (n : ℝ)))| := by
        rw [abs_neg, abs_of_pos (by positivity)]
        have : 1 / (4 * (n : ℝ)) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      have hrhs_le : |-(1 / (4 * (n : ℝ)))| ^ (2 + 1) / (1 - |-(1 / (4 * (n : ℝ)))|) ≤
          (1 / 48 : ℝ) / (n : ℝ) ^ 3 := by
        rw [abs_neg, abs_of_pos (by positivity)]
        rw [abs_neg, abs_of_pos (by positivity)] at hden_ge
        have hnum : (1 / (4 * (n : ℝ))) ^ 3 = (1 / 64 : ℝ) / (n : ℝ) ^ 3 := by ring
        calc
          (1 / (4 * (n : ℝ))) ^ (2 + 1) / (1 - 1 / (4 * (n : ℝ)))
              = ((1 / 64 : ℝ) / (n : ℝ) ^ 3) / (1 - 1 / (4 * (n : ℝ))) := by
                rw [show (2 + 1 : ℕ) = 3 by rfl, hnum]
          _ ≤ ((1 / 64 : ℝ) / (n : ℝ) ^ 3) / (3 / 4) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
          _ = (1 / 48 : ℝ) / (n : ℝ) ^ 3 := by ring
      rw [hsub, hsum] at hlog_series
      have h12 : |1 / 2 * Real.log (1 + 1 / (4 * (n : ℝ))) -
          (1 / (8 * (n : ℝ)) - 1 / (64 * (n : ℝ) ^ 2))| =
          1 / 2 * |-(1 / (4 * (n : ℝ))) + 1 / (32 * (n : ℝ) ^ 2) +
            Real.log (1 + 1 / (4 * (n : ℝ)))| := by
        have hid : 1 / 2 * Real.log (1 + 1 / (4 * (n : ℝ))) -
            (1 / (8 * (n : ℝ)) - 1 / (64 * (n : ℝ) ^ 2)) =
            1 / 2 * (-(1 / (4 * (n : ℝ))) + 1 / (32 * (n : ℝ) ^ 2) +
              Real.log (1 + 1 / (4 * (n : ℝ)))) := by ring
        rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      rw [h12]
      linarith [show 1 / 2 * ((1 / 48 : ℝ) / (n : ℝ) ^ 3) = (1 / 96 : ℝ) / (n : ℝ) ^ 3 by ring]
    have hrob := robbinsRem_diff_order_three hn
    have hdiff_eq : Real.log (wallisRatio n) - Real.log (alphaApprox (n : ℝ)) -
        (-1 / 64 : ℝ) / (n : ℝ) ^ 2 =
        ((Real.robbinsRem (2 * n) - 2 * Real.robbinsRem n) - (-1 / (8 * (n : ℝ)))) +
          (1 / 2 * Real.log (1 + 1 / (4 * (n : ℝ))) -
            (1 / (8 * (n : ℝ)) - 1 / (64 * (n : ℝ) ^ 2))) := by
      rw [log_wallisRatio_eq_robbinsRem hn, hlog_alpha]
      ring
    rw [hdiff_eq]
    have htri := abs_add_le
      ((Real.robbinsRem (2 * n) - 2 * Real.robbinsRem n) - (-1 / (8 * (n : ℝ))))
      (1 / 2 * Real.log (1 + 1 / (4 * (n : ℝ))) - (1 / (8 * (n : ℝ)) - 1 / (64 * (n : ℝ) ^ 2)))
    linarith [show (1 / 2880 + 1 / 180 : ℝ) / (n : ℝ) ^ 3 + (1 / 96 : ℝ) / (n : ℝ) ^ 3 =
      (1 / 2880 + 1 / 180 + 1 / 96 : ℝ) / (n : ℝ) ^ (2 + 1) by ring]

/-- Exact `n ^ (-2 : ℝ)` relative-error limit for `alphaApprox`. -/
theorem relErr_alphaApprox_tendsto :
    Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ) ^ (2 : ℝ) * ((wallisRatio n - alphaApprox (n : ℝ)) / wallisRatio n))
        Filter.atTop (nhds (-1 / 64)) :=
  alphaApprox_relErr_pair.1

/-- Relative-error `O(n ^ (-2 : ℝ))` bound for `alphaApprox`. -/
theorem relErr_alphaApprox_isBigO :
    (fun n : ℕ ↦ (wallisRatio n - alphaApprox (n : ℝ)) / wallisRatio n) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) :=
  alphaApprox_relErr_pair.2

/-- Chen–Qi asymptotic equivalence for `alphaApprox`. -/
theorem wallisRatio_isEquivalent_alphaApprox :
    wallisRatio ~[Filter.atTop] (fun n : ℕ ↦ alphaApprox (n : ℝ)) := by
  have hrpow_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have herr_zero :
      Tendsto (fun n : ℕ ↦ (wallisRatio n - alphaApprox (n : ℝ)) / wallisRatio n)
        atTop (𝓝 0) :=
    relErr_alphaApprox_isBigO.trans_tendsto hrpow_zero
  have hdiv : Tendsto (fun n : ℕ ↦ alphaApprox (n : ℝ) / wallisRatio n) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub herr_zero
    rw [sub_zero] at h1
    refine h1.congr fun n ↦ ?_
    have hW_ne : wallisRatio n ≠ 0 := (wallisRatio_pos n).ne'
    field_simp [hW_ne]
    ring
  exact (isEquivalent_of_tendsto_one hdiv).symm

private lemma bernoulli_six : (bernoulli 6 : ℝ) = 1 / 42 := by
  have hb6 : bernoulli 6 = 1 / 42 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide)]
    have h := sum_bernoulli' 7
    have hc2 : Nat.choose 7 2 = 21 := by decide
    have hc4 : Nat.choose 7 4 = 35 := by decide
    have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, h5,
      hc2, hc4] at h
    norm_num at h
    linarith
  simpa using congrArg (Rat.cast : ℚ → ℝ) hb6

private lemma robbinsRem_diff_order_seven {n : ℕ} (hn : 1 ≤ n) :
    |(Real.robbinsRem (2 * n) - 2 * Real.robbinsRem n) -
        (-1 / (8 * (n : ℝ)) + 1 / (192 * (n : ℝ) ^ 3) - 1 / (640 * (n : ℝ) ^ 5))| ≤
      (|(bernoulli 8 : ℝ)| / 56 * (1 / 128 + 2)) / (n : ℝ) ^ 7 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2n_pos : (0 : ℝ) < (2 * n : ℕ) := by positivity
  have hb4 : (bernoulli 4 : ℝ) = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
    norm_num
  have hb6 := bernoulli_six
  have h1 := Real.abs_binetMu_sub_sum_le h2n_pos 3
  have h2 := Real.abs_binetMu_sub_sum_le hn_pos 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    mul_zero, mul_one, pow_one, Nat.reduceAdd, Nat.reduceMul, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, bernoulli_two, Rat.cast_inv, Rat.cast_ofNat, hb4, hb6] at h1 h2
  rw [← Real.robbinsRem_eq_binetMu (by omega : 1 ≤ 2 * n)] at h1
  rw [← Real.robbinsRem_eq_binetMu hn] at h2
  have h1' : |Real.robbinsRem (2 * n) -
      (1 / (24 * (n : ℝ)) - 1 / (2880 * (n : ℝ) ^ 3) + 1 / (40320 * (n : ℝ) ^ 5))| ≤
      (|(bernoulli 8 : ℝ)| / 56 * (1 / 128)) / (n : ℝ) ^ 7 := by
    calc
      |Real.robbinsRem (2 * n) -
          (1 / (24 * (n : ℝ)) - 1 / (2880 * (n : ℝ) ^ 3) + 1 / (40320 * (n : ℝ) ^ 5))|
          = |Real.robbinsRem (2 * n) -
              ((6 : ℝ)⁻¹ / (2 * ((2 * n : ℕ) : ℝ)) +
                (-1 / 30 : ℝ) / (2 * (1 + 1) * (2 + 1) * ((2 * n : ℕ) : ℝ) ^ 3) +
                (1 / 42 : ℝ) / (2 * (2 + 1) * (2 * 2 + 1) * ((2 * n : ℕ) : ℝ) ^ 5))| := by
            congr 2; push_cast; ring
      _ ≤ |(bernoulli 8 : ℝ)| / (2 * (3 + 1) * (2 * 3 + 1) * ((2 * n : ℕ) : ℝ) ^ 7) := h1
      _ = (|(bernoulli 8 : ℝ)| / 56 * (1 / 128)) / (n : ℝ) ^ 7 := by push_cast; ring
  have h2' : |Real.robbinsRem n -
      (1 / (12 * (n : ℝ)) - 1 / (360 * (n : ℝ) ^ 3) + 1 / (1260 * (n : ℝ) ^ 5))| ≤
      (|(bernoulli 8 : ℝ)| / 56) / (n : ℝ) ^ 7 := by
    calc
      |Real.robbinsRem n -
          (1 / (12 * (n : ℝ)) - 1 / (360 * (n : ℝ) ^ 3) + 1 / (1260 * (n : ℝ) ^ 5))|
          = |Real.robbinsRem n -
              ((6 : ℝ)⁻¹ / (2 * (n : ℝ)) +
                (-1 / 30 : ℝ) / (2 * (1 + 1) * (2 + 1) * (n : ℝ) ^ 3) +
                (1 / 42 : ℝ) / (2 * (2 + 1) * (2 * 2 + 1) * (n : ℝ) ^ 5))| := by
            congr 2; ring
      _ ≤ |(bernoulli 8 : ℝ)| / (2 * (3 + 1) * (2 * 3 + 1) * (n : ℝ) ^ 7) := h2
      _ = (|(bernoulli 8 : ℝ)| / 56) / (n : ℝ) ^ 7 := by ring
  have hid : (Real.robbinsRem (2 * n) - 2 * Real.robbinsRem n) -
      (-1 / (8 * (n : ℝ)) + 1 / (192 * (n : ℝ) ^ 3) - 1 / (640 * (n : ℝ) ^ 5)) =
      (Real.robbinsRem (2 * n) -
        (1 / (24 * (n : ℝ)) - 1 / (2880 * (n : ℝ) ^ 3) + 1 / (40320 * (n : ℝ) ^ 5))) -
        2 * (Real.robbinsRem n -
          (1 / (12 * (n : ℝ)) - 1 / (360 * (n : ℝ) ^ 3) + 1 / (1260 * (n : ℝ) ^ 5))) := by
    field_simp [hn_pos.ne']
    ring
  rw [hid]
  have htri : |(Real.robbinsRem (2 * n) -
        (1 / (24 * (n : ℝ)) - 1 / (2880 * (n : ℝ) ^ 3) + 1 / (40320 * (n : ℝ) ^ 5))) -
      2 * (Real.robbinsRem n -
        (1 / (12 * (n : ℝ)) - 1 / (360 * (n : ℝ) ^ 3) + 1 / (1260 * (n : ℝ) ^ 5)))| ≤
      |Real.robbinsRem (2 * n) -
        (1 / (24 * (n : ℝ)) - 1 / (2880 * (n : ℝ) ^ 3) + 1 / (40320 * (n : ℝ) ^ 5))| +
        2 * |Real.robbinsRem n -
          (1 / (12 * (n : ℝ)) - 1 / (360 * (n : ℝ) ^ 3) + 1 / (1260 * (n : ℝ) ^ 5))| := by
    have h := abs_sub
      (Real.robbinsRem (2 * n) -
        (1 / (24 * (n : ℝ)) - 1 / (2880 * (n : ℝ) ^ 3) + 1 / (40320 * (n : ℝ) ^ 5)))
      (2 * (Real.robbinsRem n -
        (1 / (12 * (n : ℝ)) - 1 / (360 * (n : ℝ) ^ 3) + 1 / (1260 * (n : ℝ) ^ 5))))
    rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith [show (|(bernoulli 8 : ℝ)| / 56 * (1 / 128)) / (n : ℝ) ^ 7 +
      2 * ((|(bernoulli 8 : ℝ)| / 56) / (n : ℝ) ^ 7) =
    (|(bernoulli 8 : ℝ)| / 56 * (1 / 128 + 2)) / (n : ℝ) ^ 7 by ring]

private lemma betaApprox_relErr_pair :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (6 : ℝ) * ((wallisRatio n - betaApprox n) / wallisRatio n))
        atTop (nhds (1 / 896)) ∧
      (fun n : ℕ ↦ (wallisRatio n - betaApprox n) / wallisRatio n) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-6 : ℝ)) := by
  refine tendsto_and_isBigO_relErr_of_log_ratio (k := 6) (c := 1 / 896) (by decide) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have h1_pos : 0 < 1 - 1 / (2 * (n : ℝ)) := by
      have : 1 / (2 * (n : ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    rw [betaApprox_def]
    positivity
  · refine ⟨|(bernoulli 8 : ℝ)| / 56 * (1 / 128 + 2) + 1 / 128, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have h1_pos : 0 < 1 - 1 / (2 * (n : ℝ)) := by
      have : 1 / (2 * (n : ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    have hsqrt_pos : 0 < Real.sqrt (Real.exp 1 / Real.pi) :=
      Real.sqrt_pos.mpr (div_pos (Real.exp_pos 1) Real.pi_pos)
    have hlog_beta : Real.log (betaApprox n) =
        1 / 2 - 1 / 2 * Real.log Real.pi + (n : ℝ) * Real.log (1 - 1 / (2 * (n : ℝ))) -
          1 / 2 * Real.log (n : ℝ) +
          (1 / (24 * (n : ℝ) ^ 2) + 1 / (48 * (n : ℝ) ^ 3) + 1 / (160 * (n : ℝ) ^ 4) +
            1 / (960 * (n : ℝ) ^ 5)) := by
      rw [betaApprox_def, Real.log_mul (mul_pos (mul_pos hsqrt_pos (pow_pos h1_pos n))
            (Real.sqrt_pos.mpr (div_pos zero_lt_one hn_pos))).ne' (Real.exp_ne_zero _),
        Real.log_mul (mul_pos hsqrt_pos (pow_pos h1_pos n)).ne'
            (Real.sqrt_pos.mpr (div_pos zero_lt_one hn_pos)).ne',
        Real.log_mul hsqrt_pos.ne' (pow_pos h1_pos n).ne',
        Real.log_sqrt (div_pos (Real.exp_pos 1) Real.pi_pos).le,
        Real.log_div (Real.exp_pos 1).ne' Real.pi_pos.ne', Real.log_exp, Real.log_pow,
        Real.log_sqrt (div_pos zero_lt_one hn_pos).le, Real.log_div one_ne_zero hn_pos.ne',
        Real.log_one, Real.log_exp]
      ring
    have hx_abs : |1 / (2 * (n : ℝ))| < 1 := by
      rw [abs_of_pos (by positivity)]
      exact (div_lt_one (by positivity)).mpr (by linarith)
    have hlog_series := Real.abs_log_sub_add_sum_range_le hx_abs 7
    have hsum7 : (n : ℝ) * (∑ i ∈ Finset.range 7, (1 / (2 * (n : ℝ))) ^ (i + 1) / (i + 1)) =
        1 / 2 + 1 / (8 * (n : ℝ)) + 1 / (24 * (n : ℝ) ^ 2) + 1 / (64 * (n : ℝ) ^ 3) +
          1 / (160 * (n : ℝ) ^ 4) + 1 / (384 * (n : ℝ) ^ 5) + 1 / (896 * (n : ℝ) ^ 6) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        div_pow, one_pow]
      field_simp [hn_pos.ne']
      ring
    have hseries_bd : |-(1 / 2 + (n : ℝ) * Real.log (1 - 1 / (2 * (n : ℝ)))) -
        (1 / (8 * (n : ℝ)) + 1 / (24 * (n : ℝ) ^ 2) + 1 / (64 * (n : ℝ) ^ 3) +
          1 / (160 * (n : ℝ) ^ 4) + 1 / (384 * (n : ℝ) ^ 5) + 1 / (896 * (n : ℝ) ^ 6))| ≤
        (1 / 128 : ℝ) / (n : ℝ) ^ 7 := by
      have hid : -(1 / 2 + (n : ℝ) * Real.log (1 - 1 / (2 * (n : ℝ)))) -
          (1 / (8 * (n : ℝ)) + 1 / (24 * (n : ℝ) ^ 2) + 1 / (64 * (n : ℝ) ^ 3) +
            1 / (160 * (n : ℝ) ^ 4) + 1 / (384 * (n : ℝ) ^ 5) + 1 / (896 * (n : ℝ) ^ 6)) =
          -((n : ℝ) * ((∑ i ∈ Finset.range 7, (1 / (2 * (n : ℝ))) ^ (i + 1) / (i + 1)) +
            Real.log (1 - 1 / (2 * (n : ℝ))))) := by
        rw [mul_add, hsum7]
        ring
      have hden_ge : (1 / 2 : ℝ) ≤ 1 - |1 / (2 * (n : ℝ))| := by
        rw [abs_of_pos (by positivity)]
        have : 1 / (2 * (n : ℝ)) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      have hrhs_le : |1 / (2 * (n : ℝ))| ^ (7 + 1) / (1 - |1 / (2 * (n : ℝ))|) ≤
          (1 / 128 : ℝ) / (n : ℝ) ^ 8 := by
        rw [abs_of_pos (by positivity)]
        rw [abs_of_pos (by positivity)] at hden_ge
        have hnum : (1 / (2 * (n : ℝ))) ^ 8 = (1 / 256 : ℝ) / (n : ℝ) ^ 8 := by ring
        calc
          (1 / (2 * (n : ℝ))) ^ (7 + 1) / (1 - 1 / (2 * (n : ℝ)))
              = ((1 / 256 : ℝ) / (n : ℝ) ^ 8) / (1 - 1 / (2 * (n : ℝ))) := by
                rw [show (7 + 1 : ℕ) = 8 by rfl, hnum]
          _ ≤ ((1 / 256 : ℝ) / (n : ℝ) ^ 8) / (1 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
          _ = (1 / 128 : ℝ) / (n : ℝ) ^ 8 := by ring
      rw [hid, abs_neg, abs_mul, abs_of_pos hn_pos]
      calc
        (n : ℝ) * |(∑ i ∈ Finset.range 7, (1 / (2 * (n : ℝ))) ^ (i + 1) / (i + 1)) +
            Real.log (1 - 1 / (2 * (n : ℝ)))|
            ≤ (n : ℝ) * ((1 / 128 : ℝ) / (n : ℝ) ^ 8) :=
          mul_le_mul_of_nonneg_left (hlog_series.trans hrhs_le) hn_pos.le
        _ = (1 / 128 : ℝ) / (n : ℝ) ^ 7 := by
          rw [show (8 : ℕ) = 1 + 7 by rfl, pow_add, pow_one]
          field_simp [hn_pos.ne']
    have hrob := robbinsRem_diff_order_seven hn
    have hdiff_eq : Real.log (wallisRatio n) - Real.log (betaApprox n) -
        (1 / 896 : ℝ) / (n : ℝ) ^ 6 =
        ((Real.robbinsRem (2 * n) - 2 * Real.robbinsRem n) -
          (-1 / (8 * (n : ℝ)) + 1 / (192 * (n : ℝ) ^ 3) - 1 / (640 * (n : ℝ) ^ 5))) +
          (-(1 / 2 + (n : ℝ) * Real.log (1 - 1 / (2 * (n : ℝ)))) -
            (1 / (8 * (n : ℝ)) + 1 / (24 * (n : ℝ) ^ 2) + 1 / (64 * (n : ℝ) ^ 3) +
              1 / (160 * (n : ℝ) ^ 4) + 1 / (384 * (n : ℝ) ^ 5) + 1 / (896 * (n : ℝ) ^ 6))) := by
      rw [log_wallisRatio_eq_robbinsRem hn, Real.log_mul Real.pi_pos.ne' hn_pos.ne', hlog_beta]
      field_simp [hn_pos.ne']
      ring
    rw [hdiff_eq]
    have htri := abs_add_le
      ((Real.robbinsRem (2 * n) - 2 * Real.robbinsRem n) -
        (-1 / (8 * (n : ℝ)) + 1 / (192 * (n : ℝ) ^ 3) - 1 / (640 * (n : ℝ) ^ 5)))
      (-(1 / 2 + (n : ℝ) * Real.log (1 - 1 / (2 * (n : ℝ)))) -
        (1 / (8 * (n : ℝ)) + 1 / (24 * (n : ℝ) ^ 2) + 1 / (64 * (n : ℝ) ^ 3) +
          1 / (160 * (n : ℝ) ^ 4) + 1 / (384 * (n : ℝ) ^ 5) + 1 / (896 * (n : ℝ) ^ 6)))
    linarith [show (|(bernoulli 8 : ℝ)| / 56 * (1 / 128 + 2)) / (n : ℝ) ^ 7 +
        (1 / 128 : ℝ) / (n : ℝ) ^ 7 =
      (|(bernoulli 8 : ℝ)| / 56 * (1 / 128 + 2) + 1 / 128) / (n : ℝ) ^ (6 + 1) by ring]

/-- Exact `n ^ (-6 : ℝ)` relative-error limit for `betaApprox`. -/
theorem relErr_betaApprox_tendsto :
    Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ) ^ (6 : ℝ) * ((wallisRatio n - betaApprox n) / wallisRatio n))
        Filter.atTop (nhds (1 / 896)) :=
  betaApprox_relErr_pair.1

/-- Relative-error `O(n ^ (-6 : ℝ))` bound for `betaApprox`. -/
theorem relErr_betaApprox_isBigO :
    (fun n : ℕ ↦ (wallisRatio n - betaApprox n) / wallisRatio n) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-6 : ℝ)) :=
  betaApprox_relErr_pair.2

/-- Qi–Mortici asymptotic equivalence for `betaApprox`. -/
theorem wallisRatio_isEquivalent_betaApprox :
    wallisRatio ~[Filter.atTop] betaApprox := by
  have hrpow_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-6 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 6)).comp tendsto_natCast_atTop_atTop
  have herr_zero :
      Tendsto (fun n : ℕ ↦ (wallisRatio n - betaApprox n) / wallisRatio n)
        atTop (𝓝 0) :=
    relErr_betaApprox_isBigO.trans_tendsto hrpow_zero
  have hdiv : Tendsto (fun n : ℕ ↦ betaApprox n / wallisRatio n) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub herr_zero
    rw [sub_zero] at h1
    refine h1.congr fun n ↦ ?_
    have hW_ne : wallisRatio n ≠ 0 := (wallisRatio_pos n).ne'
    field_simp [hW_ne]
    ring
  exact (isEquivalent_of_tendsto_one hdiv).symm

/-! ### Best-possible constants for the Chen–Qi and Guo–Xu–Qi inequalities -/

/-- Best-possible constant `4 / π - 1` in the Chen–Qi lower bound (`1 ≤ n`). -/
theorem chen_qi_lower_sharp {c : ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → 1 / Real.sqrt (Real.pi * ((n : ℝ) + c)) ≤ wallisRatio n) :
    4 / Real.pi - 1 ≤ c := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rcases lt_or_ge (-1) c with hc | hc
  · have h1 := h 1 le_rfl
    rw [Nat.cast_one, wallisRatio_one] at h1
    have hrad_pos : 0 < Real.pi * (1 + c) := mul_pos hpi_pos (by linarith)
    have hsqrt_pos : 0 < Real.sqrt (Real.pi * (1 + c)) := Real.sqrt_pos.mpr hrad_pos
    have h2_le : 2 ≤ Real.sqrt (Real.pi * (1 + c)) := by
      have hdiv := (div_le_div_iff₀ hsqrt_pos (by norm_num : (0 : ℝ) < 2)).mp h1
      linarith
    have hsq : (4 : ℝ) ≤ Real.pi * (1 + c) := by
      have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2_le 2
      rw [Real.sq_sqrt hrad_pos.le] at hpow
      linarith
    have hdiv : 4 / Real.pi ≤ 1 + c := (div_le_iff₀' hpi_pos).mpr hsq
    linarith
  · exfalso
    set m : ℕ := Nat.floor (-c) + 1
    have hm_ge2 : 2 ≤ m := by
      have hfl : 1 ≤ Nat.floor (-c) := Nat.le_floor (by push_cast; linarith)
      dsimp [m]
      omega
    have hm_le : (m : ℝ) + c ≤ 1 := by
      have hfl : (Nat.floor (-c) : ℝ) ≤ -c := Nat.floor_le (by linarith)
      dsimp [m]
      push_cast
      linarith
    have hm_pos : 0 < (m : ℝ) + c := by
      have hfl : -c < (Nat.floor (-c) : ℝ) + 1 := Nat.lt_floor_add_one (-c)
      dsimp [m]
      push_cast
      linarith
    have hrad_lt : Real.pi * ((m : ℝ) + c) < 4 := by
      have hle : Real.pi * ((m : ℝ) + c) ≤ Real.pi := by nlinarith
      exact hle.trans_lt Real.pi_lt_four
    have h2_eq : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt_lt : Real.sqrt (Real.pi * ((m : ℝ) + c)) < 2 := by
      rw [h2_eq]
      exact Real.sqrt_lt_sqrt (mul_pos hpi_pos hm_pos).le hrad_lt
    have hsqrt_pos : 0 < Real.sqrt (Real.pi * ((m : ℝ) + c)) :=
      Real.sqrt_pos.mpr (mul_pos hpi_pos hm_pos)
    have hlow : 1 / 2 < 1 / Real.sqrt (Real.pi * ((m : ℝ) + c)) :=
      one_div_lt_one_div_of_lt hsqrt_pos hsqrt_lt
    have hup := (chen_qi_ineq (by omega : 1 ≤ m)).2
    have hm_ge2_r : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm_ge2
    have h4_lt : (4 : ℝ) < Real.pi * ((m : ℝ) + 1 / 4) := by
      nlinarith [Real.pi_gt_three]
    have h2_lt : 2 < Real.sqrt (Real.pi * ((m : ℝ) + 1 / 4)) := by
      rw [h2_eq]
      exact Real.sqrt_lt_sqrt (by norm_num) h4_lt
    have hhigh : 1 / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 4)) < 1 / 2 :=
      one_div_lt_one_div_of_lt (by norm_num) h2_lt
    have hm_ineq := h m (by omega)
    linarith

/-- Best-possible constant `1 / 4` in the Chen–Qi upper bound (`1 ≤ n`). -/
theorem chen_qi_upper_sharp {c : ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → wallisRatio n ≤ 1 / Real.sqrt (Real.pi * ((n : ℝ) + c))) :
    c ≤ 1 / 4 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hrob_lim :
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (Real.robbinsRem (2 * n) - 2 * Real.robbinsRem n))
        atTop (𝓝 (-1 / 8)) := by
    have hbd : ∀ᶠ n : ℕ in atTop,
        |(n : ℝ) * (Real.robbinsRem (2 * n) - 2 * Real.robbinsRem n) - (-1 / 8 : ℝ)| ≤
          (1 / 2880 + 1 / 180 : ℝ) / (n : ℝ) ^ 2 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h3 := robbinsRem_diff_order_three hn
      have hid : (n : ℝ) * (Real.robbinsRem (2 * n) - 2 * Real.robbinsRem n) - (-1 / 8 : ℝ) =
          (n : ℝ) *
            ((Real.robbinsRem (2 * n) - 2 * Real.robbinsRem n) - (-1 / (8 * (n : ℝ)))) := by
        field_simp [hn_pos.ne']
      rw [hid, abs_mul, abs_of_pos hn_pos]
      calc
        (n : ℝ) * |(Real.robbinsRem (2 * n) - 2 * Real.robbinsRem n) - (-1 / (8 * (n : ℝ)))|
            ≤ (n : ℝ) * ((1 / 2880 + 1 / 180 : ℝ) / (n : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left h3 hn_pos.le
        _ = (1 / 2880 + 1 / 180 : ℝ) / (n : ℝ) ^ 2 := by
          field_simp [hn_pos.ne']
    have hzero : Tendsto (fun n : ℕ ↦ (1 / 2880 + 1 / 180 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hpow
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd hzero)
  have hlog_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (1 + c / (n : ℝ))) atTop (𝓝 c) :=
    (Real.tendsto_mul_log_one_add_div_atTop c).comp tendsto_natCast_atTop_atTop
  have hsum_lim :
      Tendsto
        (fun n : ℕ ↦
          2 * ((n : ℝ) * (Real.robbinsRem (2 * n) - 2 * Real.robbinsRem n)) +
            (n : ℝ) * Real.log (1 + c / (n : ℝ)))
        atTop (𝓝 (2 * (-1 / 8 : ℝ) + c)) :=
    (hrob_lim.const_mul 2).add hlog_lim
  have hle0 : ∀ᶠ n : ℕ in atTop,
      2 * ((n : ℝ) * (Real.robbinsRem (2 * n) - 2 * Real.robbinsRem n)) +
        (n : ℝ) * Real.log (1 + c / (n : ℝ)) ≤ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hW_pos : 0 < wallisRatio n := wallisRatio_pos n
    have hn_ineq := h n hn
    have hsqrt_pos : 0 < Real.sqrt (Real.pi * ((n : ℝ) + c)) :=
      one_div_pos.mp (hW_pos.trans_le hn_ineq)
    have hrad_pos : 0 < Real.pi * ((n : ℝ) + c) := Real.sqrt_pos.mp hsqrt_pos
    have hnc_pos : 0 < (n : ℝ) + c := pos_of_mul_pos_right hrad_pos hpi_pos.le
    have h1cn_pos : 0 < 1 + c / (n : ℝ) := by
      have hid : 1 + c / (n : ℝ) = ((n : ℝ) + c) / (n : ℝ) := by field_simp [hn_pos.ne']
      rw [hid]
      exact div_pos hnc_pos hn_pos
    have hsq : wallisRatio n ^ 2 ≤ 1 / (Real.pi * ((n : ℝ) + c)) := by
      have hpow := pow_le_pow_left₀ hW_pos.le hn_ineq 2
      rw [div_pow, one_pow, Real.sq_sqrt hrad_pos.le] at hpow
      exact hpow
    have hmul_le : wallisRatio n ^ 2 * (Real.pi * ((n : ℝ) + c)) ≤ 1 :=
      (le_div_iff₀ hrad_pos).mp hsq
    have hfac : wallisRatio n ^ 2 * (Real.pi * ((n : ℝ) + c)) =
        wallisRatio n ^ 2 * ((Real.pi * (n : ℝ)) * (1 + c / (n : ℝ))) := by
      field_simp [hn_pos.ne']
    rw [hfac] at hmul_le
    have hlog_le :
        Real.log (wallisRatio n ^ 2 * ((Real.pi * (n : ℝ)) * (1 + c / (n : ℝ)))) ≤ 0 := by
      rw [← Real.log_one]
      exact Real.log_le_log (by positivity) hmul_le
    rw [Real.log_mul (pow_pos hW_pos 2).ne' (mul_pos (mul_pos hpi_pos hn_pos) h1cn_pos).ne',
      Real.log_pow, Nat.cast_ofNat, Real.log_mul (mul_pos hpi_pos hn_pos).ne' h1cn_pos.ne',
      log_wallisRatio_eq_robbinsRem hn] at hlog_le
    have hid_log :
        2 * (-(1 / 2 : ℝ) * Real.log (Real.pi * (n : ℝ)) +
            (Real.robbinsRem (2 * n) - 2 * Real.robbinsRem n)) +
          (Real.log (Real.pi * (n : ℝ)) + Real.log (1 + c / (n : ℝ))) =
          2 * (Real.robbinsRem (2 * n) - 2 * Real.robbinsRem n) + Real.log (1 + c / (n : ℝ)) := by
      ring
    rw [hid_log] at hlog_le
    have hmul_n := mul_nonpos_of_nonneg_of_nonpos hn_pos.le hlog_le
    linarith
  have hlim_le := le_of_tendsto hsum_lim hle0
  linarith

/-- Best-possible lower constant `√(e / π)` in the Guo–Xu–Qi double inequality (`2 ≤ n`). -/
theorem guo_xu_qi_lower_sharp {c : ℝ}
    (h : ∀ n : ℕ, 2 ≤ n →
      c * (1 - 1 / (2 * (n : ℝ))) ^ n * (Real.sqrt ((n : ℝ) - 1) / (n : ℝ)) < wallisRatio n) :
    c ≤ Real.sqrt (Real.exp 1 / Real.pi) := by
  have hK_pos : 0 < Real.sqrt (Real.exp 1 / Real.pi) :=
    Real.sqrt_pos.mpr (div_pos (Real.exp_pos 1) Real.pi_pos)
  have hfactor_pos : ∀ {n : ℕ}, 2 ≤ n →
      0 < (1 - 1 / (2 * (n : ℝ))) ^ n * (Real.sqrt ((n : ℝ) - 1) / (n : ℝ)) := by
    intro n hn
    have hn_ge2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
    have h1_pos : 0 < 1 - 1 / (2 * (n : ℝ)) := by
      have : 1 / (2 * (n : ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    positivity
  have hnz : ∀ᶠ n : ℕ in atTop,
      Real.sqrt (Real.exp 1 / Real.pi) * (1 - 1 / (2 * (n : ℝ))) ^ n *
        (Real.sqrt ((n : ℝ) - 1) / (n : ℝ)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hf := hfactor_pos hn
    rw [mul_assoc]
    exact (mul_pos hK_pos hf).ne'
  have htend1 :
      Tendsto
        (fun n : ℕ ↦
          wallisRatio n /
            (Real.sqrt (Real.exp 1 / Real.pi) * (1 - 1 / (2 * (n : ℝ))) ^ n *
              (Real.sqrt ((n : ℝ) - 1) / (n : ℝ))))
        atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hnz).mp wallisRatio_isEquivalent_chi
  have htendK :
      Tendsto
        (fun n : ℕ ↦
          wallisRatio n /
            ((1 - 1 / (2 * (n : ℝ))) ^ n * (Real.sqrt ((n : ℝ) - 1) / (n : ℝ))))
        atTop (𝓝 (Real.sqrt (Real.exp 1 / Real.pi))) := by
    have hmul := htend1.const_mul (Real.sqrt (Real.exp 1 / Real.pi))
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hfac_ne :
        ((1 - 1 / (2 * (n : ℝ))) ^ n * (Real.sqrt ((n : ℝ) - 1) / (n : ℝ))) ≠ 0 :=
      (hfactor_pos hn).ne'
    have hK_ne : Real.sqrt (Real.exp 1 / Real.pi) ≠ 0 := hK_pos.ne'
    rw [mul_assoc]
    field_simp [hK_ne, hfac_ne]
  have hle : ∀ᶠ n : ℕ in atTop,
      c ≤ wallisRatio n /
        ((1 - 1 / (2 * (n : ℝ))) ^ n * (Real.sqrt ((n : ℝ) - 1) / (n : ℝ))) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlt := h n hn
    rw [mul_assoc] at hlt
    exact ((lt_div_iff₀ (hfactor_pos hn)).mpr hlt).le
  exact ge_of_tendsto htendK hle

/-- Best-possible upper constant `4 / 3` in the Guo–Xu–Qi double inequality (`2 ≤ n`). -/
theorem guo_xu_qi_upper_sharp {c : ℝ}
    (h : ∀ n : ℕ, 2 ≤ n →
      wallisRatio n ≤ c * (1 - 1 / (2 * (n : ℝ))) ^ n * (Real.sqrt ((n : ℝ) - 1) / (n : ℝ))) :
    4 / 3 ≤ c := by
  have h2 := h 2 (by norm_num)
  rw [wallisRatio_two] at h2
  norm_num at h2
  linarith

end Papers.arxiv_1712_02107
