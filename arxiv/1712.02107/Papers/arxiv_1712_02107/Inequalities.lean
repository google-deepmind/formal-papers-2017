module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu You, "Approximation and bounds for the
   Wallis ratio", arXiv:1712.02107v1, https://arxiv.org/abs/1712.02107. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_1712_02107.Defs

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_1712_02107.Asymptotics
import Papers.arxiv_1712_02107.ConvexityAnalysis
import Papers.arxiv_1712_02107.Section1And4

/-!
# Section 3 Double Inequalities and Section 4 Comparison Asymptotics

This module completes the formalization of Xu You's *Approximation and bounds for the Wallis
ratio* (`arXiv:1712.02107v1`) under standard Lean axioms by deriving the sign properties of the
Section 3 remainder sequences and continuous extensions, establishing the two-sided continued
fraction bounds (including the expanded form), and proving the Section 4 relative-error limits and
strict asymptotic hierarchy comparing $\sigma(n)$ against $\alpha(n)$, $\gamma(n)$, and
$\beta(n)$.

## Main declarations

* Remainder and continuous-extension signs for `1 ≤ n`: `u2_pos_of_one_le`, `u3_neg_of_one_le`,
  `fCont_pos_of_one_le`, `gCont_neg_of_one_le`.
* Continued-fraction double inequalities: `wallisRatio_bounds_of_one_le`, `theorem_2`,
  `theorem_2_explicit`.
* Relative-error limits and bounds for `gammaApprox` and `sigmaApprox`:
  `relErr_gammaApprox_tendsto`, `relErr_gammaApprox_isBigO`, `relErr_sigmaApprox_tendsto`,
  `relErr_sigmaApprox_isBigO`.
* Asymptotic dominance of `sigmaApprox` over `alphaApprox`, `gammaApprox`, and `betaApprox`:
  `relErr_sigmaApprox_isLittleO_alphaApprox`, `relErr_sigmaApprox_isLittleO_gammaApprox`,
  `relErr_sigmaApprox_isLittleO_betaApprox`.

## Source correspondence

* Section 3 (`main.tex`): `u2_pos_of_one_le`, `u3_neg_of_one_le`, `fCont_pos_of_one_le`,
  `gCont_neg_of_one_le`.
* Section 1 (`main.tex`), Theorem 2 and Eq. (1.6): `wallisRatio_bounds_of_one_le`, `theorem_2`,
  `theorem_2_explicit`.
* Section 4 (`main.tex`) and Table 1: `relErr_gammaApprox_tendsto`, `relErr_gammaApprox_isBigO`,
  `relErr_sigmaApprox_tendsto`, `relErr_sigmaApprox_isBigO`,
  `relErr_sigmaApprox_isLittleO_alphaApprox`, `relErr_sigmaApprox_isLittleO_gammaApprox`,
  `relErr_sigmaApprox_isLittleO_betaApprox`.
-/

public section

namespace Papers.arxiv_1712_02107

open Asymptotics Filter

/-! ### Section 3 remainder and continuous-extension signs -/

/-- Strict positivity `0 < u2 n` for every `1 ≤ n`. -/
theorem u2_pos_of_one_le {n : ℕ} (hn : 1 ≤ n) : 0 < u2 n := by
  have hstep : u2 (n + 1) < u2 n := u2_succ_lt_u2 hn
  have hle : ∀ᶠ m : ℕ in atTop, u2 m ≤ u2 (n + 1) := by
    filter_upwards [eventually_gt_atTop (n + 1)] with m hm
    exact (strictAnti_u2_of_one_le (by change 1 ≤ n + 1; omega)
      (by change 1 ≤ m; omega) hm).le
  have hnn : 0 ≤ u2 (n + 1) := le_of_tendsto tendsto_u2_zero hle
  linarith

/-- Strict negativity `u3 n < 0` for every `1 ≤ n`. -/
theorem u3_neg_of_one_le {n : ℕ} (hn : 1 ≤ n) : u3 n < 0 := by
  have hstep : u3 n < u3 (n + 1) := u3_lt_u3_succ hn
  have hle : ∀ᶠ m : ℕ in atTop, u3 (n + 1) ≤ u3 m := by
    filter_upwards [eventually_gt_atTop (n + 1)] with m hm
    exact (strictMono_u3_of_one_le (by change 1 ≤ n + 1; omega)
      (by change 1 ≤ m; omega) hm).le
  have hnp : u3 (n + 1) ≤ 0 := ge_of_tendsto tendsto_u3_zero hle
  linarith

/-- Strict positivity `0 < fCont (n : ℝ)` for every `1 ≤ n`. -/
theorem fCont_pos_of_one_le {n : ℕ} (hn : 1 ≤ n) : 0 < fCont (n : ℝ) := by
  rw [fCont_natCast hn]
  exact u2_pos_of_one_le hn

/-- Strict negativity `gCont (n : ℝ) < 0` for every `1 ≤ n`. -/
theorem gCont_neg_of_one_le {n : ℕ} (hn : 1 ≤ n) : gCont (n : ℝ) < 0 := by
  rw [gCont_natCast hn]
  exact u3_neg_of_one_le hn

/-! ### Continued-fraction double inequalities -/

/-- Two-sided continued-fraction bounds for the Wallis ratio valid for every `1 ≤ n`:
`gammaApprox n * exp (cf2 n) < W(n) < sigmaApprox n`. -/
theorem wallisRatio_bounds_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    gammaApprox (n : ℝ) * Real.exp (cf2 (n : ℝ)) < wallisRatio n ∧
      wallisRatio n < sigmaApprox (n : ℝ) := by
  have hgt : (1 / 6 : ℝ) < (n : ℝ) := by
    linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
  have hgamma : 0 < gammaApprox (n : ℝ) := gammaApprox_pos hgt
  have hsigma : 0 < sigmaApprox (n : ℝ) := sigmaApprox_pos hgt
  refine ⟨?_, ?_⟩
  · have hpre : 0 < gammaApprox (n : ℝ) * Real.exp (cf2 (n : ℝ)) :=
      mul_pos hgamma (Real.exp_pos _)
    have hexp : 1 < Real.exp (u2 n) := Real.one_lt_exp_iff.mpr (u2_pos_of_one_le hn)
    calc
      gammaApprox (n : ℝ) * Real.exp (cf2 (n : ℝ))
          = gammaApprox (n : ℝ) * Real.exp (cf2 (n : ℝ)) * 1 := (mul_one _).symm
      _ < gammaApprox (n : ℝ) * Real.exp (cf2 (n : ℝ)) * Real.exp (u2 n) :=
        mul_lt_mul_of_pos_left hexp hpre
      _ = wallisRatio n := (wallisRatio_eq_gammaApprox_mul_exp_cf2_mul_exp_u2 hn).symm
  · have hexp : Real.exp (u3 n) < 1 := Real.exp_lt_one_iff.mpr (u3_neg_of_one_le hn)
    calc
      wallisRatio n = sigmaApprox (n : ℝ) * Real.exp (u3 n) :=
        wallisRatio_eq_sigmaApprox_mul_exp_u3 hn
      _ < sigmaApprox (n : ℝ) * 1 := mul_lt_mul_of_pos_left hexp hsigma
      _ = sigmaApprox (n : ℝ) := mul_one _

/-- Two-sided continued-fraction bounds for the Wallis ratio for every `1 < n`:
`gammaApprox n * exp (cf2 n) < W(n) < sigmaApprox n`. -/
theorem theorem_2 {n : ℕ} (hn : 1 < n) :
    gammaApprox (n : ℝ) * Real.exp (cf2 (n : ℝ)) < wallisRatio n ∧
      wallisRatio n < sigmaApprox (n : ℝ) :=
  wallisRatio_bounds_of_one_le hn.le

/-- Expanded continued-fraction double inequality for the Wallis ratio for every `1 < n`. -/
theorem theorem_2_explicit {n : ℕ} (hn : 1 < n) :
    Real.sqrt (Real.exp 1 / Real.pi) *
          (1 - 1 / (2 * ((n : ℝ) + 1 / 3))) ^ ((n : ℝ) + 1 / 3) *
          (1 / Real.sqrt (n : ℝ)) *
          Real.exp
            ((1 / (n : ℝ) ^ 2) *
              ((1 / 144 : ℝ) /
                ((n : ℝ) + 1 / 60 + (781 / 3600) / ((n : ℝ) + (-4309 / 109340))))) <
        wallisRatio n ∧
      wallisRatio n <
        Real.sqrt (Real.exp 1 / Real.pi) *
          (1 - 1 / (2 * ((n : ℝ) + 1 / 3))) ^ ((n : ℝ) + 1 / 3) *
          (1 / Real.sqrt (n : ℝ)) *
          Real.exp
            ((1 / (n : ℝ) ^ 2) *
              ((1 / 144 : ℝ) /
                ((n : ℝ) + 1 / 60 +
                  (781 / 3600) /
                    ((n : ℝ) + (-4309 / 109340) +
                      (51396085 / 89664267) /
                        ((n : ℝ) + 25682346121 / 449571834712))))) := by
  have h := theorem_2 hn
  rw [sigmaApprox_def, gammaApprox_def, cf2_def, cf2Param_def, cf3_def, cf3Param_def,
    cfA1_def, cfB1_def, cfA2_def, cfB2_def, cfA3_def, cfB3_def] at h
  exact h

/-! ### Section 4 relative-error limits and asymptotic hierarchy -/

private lemma exp_sub_one_sub_id_bounds {x : ℝ} (hle : x ≤ 1 / 2) :
    0 ≤ Real.exp x - 1 - x ∧ Real.exp x - 1 - x ≤ 2 * x ^ 2 := by
  have h1x : 0 < 1 - x := by linarith
  have hexp : Real.exp x ≤ (1 - x)⁻¹ := by
    rw [le_inv_comm₀ (Real.exp_pos _) h1x, ← Real.exp_neg]
    linarith [Real.add_one_le_exp (-x)]
  have hinv : (1 - x)⁻¹ ≤ 2 := (inv_le_comm₀ h1x (by norm_num)).mpr (by linarith)
  refine ⟨by linarith [Real.add_one_le_exp x], ?_⟩
  have hid : (1 - x)⁻¹ - 1 - x = x ^ 2 * (1 - x)⁻¹ := by
    field_simp [h1x.ne']
    ring
  linarith [sub_le_sub_right hexp (1 + x), mul_le_mul_of_nonneg_left hinv (sq_nonneg x)]

private lemma isBigO_rpow_neg_of_tendsto_rpow_mul {f : ℕ → ℝ} {k c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * f n) atTop (nhds c)) :
    f =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-k)) := by
  have hb : (fun n : ℕ ↦ (n : ℝ) ^ k * f n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    h.isBigO_one ℝ
  have hmul := (isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ (-k)) atTop).mul hb
  refine hmul.congr' ?_ (Eventually.of_forall fun _ ↦ mul_one _)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← mul_assoc, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, one_mul]

private lemma isLittleO_of_tendsto_rpow_mul {f g : ℕ → ℝ} {p q a b : ℝ}
    (hqp : q < p) (hb : b ≠ 0)
    (hf : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p * f n) atTop (nhds a))
    (hg : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ q * g n) atTop (nhds b)) :
    f =o[atTop] g := by
  have hne : ∀ᶠ n : ℕ in atTop, g n ≠ 0 := by
    filter_upwards [hg.eventually_ne hb] with n hn hgn
    apply hn
    simp [hgn]
  refine isLittleO_of_tendsto' (hne.mono fun _ hgn h0 ↦ absurd h0 hgn) ?_
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(p - q))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hqp)).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (-(p - q)) * (((n : ℝ) ^ p * f n) / ((n : ℝ) ^ q * g n)))
      atTop (nhds (0 * (a / b))) :=
    hrpow.mul (hf.div hg hb)
  rw [zero_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow_eq : (n : ℝ) ^ (-(p - q)) * (n : ℝ) ^ p / (n : ℝ) ^ q = 1 := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_sub hn_pos]
    simp
  rw [← mul_div_assoc, ← mul_assoc, ← div_mul_div_comm, hpow_eq, one_mul]

/-- Exact leading relative-error limit
`n ^ 3 * ((W(n) - gammaApprox n) / W(n)) → 1 / 144`. -/
theorem relErr_gammaApprox_tendsto :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (3 : ℝ) * ((wallisRatio n - gammaApprox (n : ℝ)) / wallisRatio n))
      Filter.atTop (nhds (1 / 144)) := by
  have hquad : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 : ℝ) * (Real.exp (-u0 n) - 1 - (-u0 n)))
      atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) ^ (3 : ℝ) * u0 n) * u0 n)
        atTop (nhds (2 * (1 / 144) * 0)) :=
      ((tendsto_rpow_three_mul_u0.const_mul 2).mul tendsto_u0_zero)
    rw [mul_zero] at h0
    have hneg_zero : Tendsto (fun n : ℕ ↦ -u0 n) atTop (nhds 0) := by
      simpa using tendsto_u0_zero.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun n ↦
        mul_nonneg (by positivity) (by linarith [Real.add_one_le_exp (-u0 n)])) ?_
    filter_upwards [hneg_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
    exact (mul_le_mul_of_nonneg_left (exp_sub_one_sub_id_bounds hn).2
      (by positivity)).trans_eq (by ring)
  have hlim := tendsto_rpow_three_mul_u0.sub hquad
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hgt : (1 / 6 : ℝ) < (n : ℝ) := by
    linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
  have hgamma : gammaApprox (n : ℝ) ≠ 0 := (gammaApprox_pos hgt).ne'
  have hexp : Real.exp (u0 n) ≠ 0 := (Real.exp_pos _).ne'
  have herr : (wallisRatio n - gammaApprox (n : ℝ)) / wallisRatio n =
      u0 n - (Real.exp (-u0 n) - 1 - (-u0 n)) := by
    rw [wallisRatio_eq_gammaApprox_mul_exp_u0 hn, Real.exp_neg]
    field_simp [hgamma, hexp]
    ring
  rw [herr]
  ring

/-- Relative-error `O(n ^ (-3 : ℝ))` bound for `gammaApprox`. -/
theorem relErr_gammaApprox_isBigO :
    (fun n : ℕ ↦ (wallisRatio n - gammaApprox (n : ℝ)) / wallisRatio n) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-3 : ℝ)) :=
  isBigO_rpow_neg_of_tendsto_rpow_mul relErr_gammaApprox_tendsto

/-- Exact leading relative-error limit
`n ^ 9 * ((W(n) - sigmaApprox n) / W(n)) → -7468683007549 / 10026568648212480`. -/
theorem relErr_sigmaApprox_tendsto :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (9 : ℝ) * ((wallisRatio n - sigmaApprox (n : ℝ)) / wallisRatio n))
      Filter.atTop (nhds (-7468683007549 / 10026568648212480)) := by
  have hratio : Tendsto (fun n : ℕ ↦ sigmaApprox (n : ℝ) / wallisRatio n) atTop (nhds 1) :=
    (isEquivalent_iff_tendsto_one
      (Eventually.of_forall fun n ↦ (wallisRatio_pos n).ne')).mp theorem_1.symm
  have hprod := tendsto_rpow_nine_mul_relErr_sigmaApprox.mul hratio
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hgt : (1 / 6 : ℝ) < (n : ℝ) := by
    linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
  have hsigma : sigmaApprox (n : ℝ) ≠ 0 := (sigmaApprox_pos hgt).ne'
  have hW : wallisRatio n ≠ 0 := (wallisRatio_pos n).ne'
  field_simp [hsigma, hW]

/-- Relative-error `O(n ^ (-9 : ℝ))` bound for `sigmaApprox`. -/
theorem relErr_sigmaApprox_isBigO :
    (fun n : ℕ ↦ (wallisRatio n - sigmaApprox (n : ℝ)) / wallisRatio n) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-9 : ℝ)) :=
  isBigO_rpow_neg_of_tendsto_rpow_mul relErr_sigmaApprox_tendsto

/-- Strict asymptotic superiority of `sigmaApprox` over `alphaApprox`: the relative error of
`sigmaApprox` is `o` of the relative error of `alphaApprox`. -/
theorem relErr_sigmaApprox_isLittleO_alphaApprox :
    (fun n : ℕ ↦ (wallisRatio n - sigmaApprox (n : ℝ)) / wallisRatio n) =o[Filter.atTop]
      (fun n : ℕ ↦ (wallisRatio n - alphaApprox (n : ℝ)) / wallisRatio n) :=
  isLittleO_of_tendsto_rpow_mul (by norm_num) (by norm_num)
    relErr_sigmaApprox_tendsto relErr_alphaApprox_tendsto

/-- Strict asymptotic superiority of `sigmaApprox` over `gammaApprox`: the relative error of
`sigmaApprox` is `o` of the relative error of `gammaApprox`. -/
theorem relErr_sigmaApprox_isLittleO_gammaApprox :
    (fun n : ℕ ↦ (wallisRatio n - sigmaApprox (n : ℝ)) / wallisRatio n) =o[Filter.atTop]
      (fun n : ℕ ↦ (wallisRatio n - gammaApprox (n : ℝ)) / wallisRatio n) :=
  isLittleO_of_tendsto_rpow_mul (by norm_num) (by norm_num)
    relErr_sigmaApprox_tendsto relErr_gammaApprox_tendsto

/-- Strict asymptotic superiority of `sigmaApprox` over `betaApprox`: the relative error of
`sigmaApprox` is `o` of the relative error of `betaApprox`. -/
theorem relErr_sigmaApprox_isLittleO_betaApprox :
    (fun n : ℕ ↦ (wallisRatio n - sigmaApprox (n : ℝ)) / wallisRatio n) =o[Filter.atTop]
      (fun n : ℕ ↦ (wallisRatio n - betaApprox n) / wallisRatio n) :=
  isLittleO_of_tendsto_rpow_mul (by norm_num) (by norm_num)
    relErr_sigmaApprox_tendsto relErr_betaApprox_tendsto

end Papers.arxiv_1712_02107
