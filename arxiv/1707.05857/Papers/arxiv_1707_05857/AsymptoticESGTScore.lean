module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Niyazi Cankaya, Olcay Arslan, "On
   the Robustness and Asymptotic Properties for Maximum Likelihood Estimators of Parameters in
   Exponential Power and its Scale Mixture Form Distributions", arXiv:1707.05857 (v1),
   https://arxiv.org/abs/1707.05857. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1707_05857.AsymptoticESGTFisher

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# ESt Score Vector, Off-Seam Hessian, and Global Differentiability

This module re-exports `Papers.arxiv_1707_05857.AsymptoticESGTFisher` and establishes the
score vector (`logLikScore_estParamDensity`), global $C^1$ differentiability across the seam
(`differentiableAt_log_estParamDensity`), and off-seam Hessian (`logLikHessian_estParamDensity`)
for the exponential Student-t family `ESt(θ, σ, ε, ν)` (`arXiv:1707.05857v1`, Section 4.2).
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology BigOperators

namespace Papers.arxiv_1707_05857
/-! ### 3. ESt Score Vector and Global $C^1$ Differentiability -/

lemma isOpen_estParamSpace : IsOpen estParamSpace :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)

private lemma log_estParamDensity_eq {ν : ℝ} (hν : 0 < ν)
    {τ : EuclideanSpace ℝ (Fin 3)} (hτ : τ ∈ estParamSpace) (x : ℝ) :
    Real.log (estParamDensity ν τ x) = estSingleLogLik (τ 0) (τ 1) (τ 2) ν x := by
  rw [estParamDensity_def, ← estSingleLogLik_eq_log_pdf hτ.1 hτ.2 hν]

/-- Global $C^1$ differentiability of `τ ↦ Real.log (estParamDensity ν τ x)` on `estParamSpace`
for `0 < ν` and every `x : ℝ` (including across the seam `τ 0 = x`). -/
theorem differentiableAt_log_estParamDensity {ν : ℝ} (hν : 0 < ν)
    {τ : EuclideanSpace ℝ (Fin 3)} (hτ : τ ∈ estParamSpace) (x : ℝ) :
    DifferentiableAt ℝ (fun τ' ↦ Real.log (estParamDensity ν τ' x)) τ := by
  by_cases hx : x = τ 0
  · subst hx
    let smin : ℝ := min (1 - τ 2) (1 + τ 2) / 2
    have hsmin_pos : 0 < smin := by
      dsimp [smin]
      exact div_pos (lt_min (by linarith [hτ.2.2]) (by linarith [hτ.2.1])) two_pos
    let U : Set (EuclideanSpace ℝ (Fin 3)) :=
      {τ' | τ 1 / 2 < τ' 1 ∧ τ' 2 ∈ Ioo (-1) 1 ∧ smin < 1 - |τ' 2|}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).inter
        ((isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).inter
          (isOpen_lt continuous_const (continuous_const.sub (_root_.continuous_abs.comp
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))))
    have hτ_U : τ ∈ U := by
      refine ⟨half_lt_self hτ.1, hτ.2, ?_⟩
      have h21 := hτ.2.1
      have h22 := hτ.2.2
      dsimp [smin]
      rw [div_lt_iff₀ two_pos, min_lt_iff]
      cases abs_cases (τ 2) <;> [left; right] <;> linarith
    have hq_diff : HasFDerivAt (𝕜 := ℝ) (fun τ' : EuclideanSpace ℝ (Fin 3) ↦
        (τ 0 - τ' 0) ^ 2 / (ν * skewScaleFactor (τ' 2) (τ 0 - τ' 0) ^ 2 * τ' 1 ^ 2))
        (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) τ := by
      rw [hasFDerivAt_iff_tendsto]
      have hlim : Tendsto (fun τ' : EuclideanSpace ℝ (Fin 3) ↦
          (ν * smin ^ 2 * (τ 1 / 2) ^ 2)⁻¹ * ‖τ' - τ‖) (𝓝 τ) (𝓝 0) := by
        have h0 : Tendsto (fun τ' : EuclideanSpace ℝ (Fin 3) ↦
            (ν * smin ^ 2 * (τ 1 / 2) ^ 2)⁻¹ * ‖τ' - τ‖) (𝓝 τ)
            (𝓝 ((ν * smin ^ 2 * (τ 1 / 2) ^ 2)⁻¹ * ‖τ - τ‖)) :=
          (((continuous_id : Continuous (fun z : EuclideanSpace ℝ (Fin 3) ↦ z)).sub
            (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin 3) ↦ τ))).norm.tendsto
            τ).const_mul ((ν * smin ^ 2 * (τ 1 / 2) ^ 2)⁻¹)
        rwa [sub_self, norm_zero, mul_zero] at h0
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [hU_open.mem_nhds hτ_U] with τ' hτ'
      have hσ_pos : 0 < τ 1 := hτ.1
      have hσ'_pos : 0 < τ' 1 := lt_trans (half_pos hσ_pos) hτ'.1
      have hs_ge : smin ≤ skewScaleFactor (τ' 2) (τ 0 - τ' 0) := by
        have h1 : 1 - |τ' 2| ≤ skewScaleFactor (τ' 2) (τ 0 - τ' 0) := by
          rw [skewScaleFactor_def]
          have : Real.sign (τ 0 - τ' 0) * τ' 2 ≤ |τ' 2| := by
            rcases lt_trichotomy (τ 0 - τ' 0) 0 with h1 | h2 | h3
            · rw [Real.sign_of_neg h1]; linarith [neg_le_abs (τ' 2)]
            · rw [h2, Real.sign_zero, zero_mul]; exact abs_nonneg _
            · rw [Real.sign_of_pos h3, one_mul]; exact le_abs_self _
          linarith
        linarith [hτ'.2.2]
      have hs'_pos : 0 < skewScaleFactor (τ' 2) (τ 0 - τ' 0) :=
        lt_of_lt_of_le hsmin_pos hs_ge
      have hden'_pos : 0 < ν * skewScaleFactor (τ' 2) (τ 0 - τ' 0) ^ 2 * τ' 1 ^ 2 := by
        positivity
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        sub_zero, zero_apply, Real.norm_eq_abs]
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hden'_pos.le),
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
          (div_nonneg (sq_nonneg _) hden'_pos.le))]
      have hcoord : (τ 0 - τ' 0) ^ 2 ≤ ‖τ' - τ‖ ^ 2 := by
        rw [← sq_abs, abs_sub_comm]
        exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (τ' - τ) 0) 2
      have hden_ge : ν * smin ^ 2 * (τ 1 / 2) ^ 2 ≤
          ν * skewScaleFactor (τ' 2) (τ 0 - τ' 0) ^ 2 * τ' 1 ^ 2 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsmin_pos.le hs_ge 2) hν.le)
          (pow_le_pow_left₀ (by linarith [hτ.1]) hτ'.1.le 2) (sq_nonneg _) (by positivity)
      calc
        ‖τ' - τ‖⁻¹ * ((τ 0 - τ' 0) ^ 2 /
            (ν * skewScaleFactor (τ' 2) (τ 0 - τ' 0) ^ 2 * τ' 1 ^ 2))
            ≤ ‖τ' - τ‖⁻¹ * (‖τ' - τ‖ ^ 2 / (ν * smin ^ 2 * (τ 1 / 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            ((div_le_div_of_nonneg_right hcoord (by positivity)).trans
              (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_ge))
            (inv_nonneg.mpr (norm_nonneg _))
        _ = (ν * smin ^ 2 * (τ 1 / 2) ^ 2)⁻¹ * (‖τ' - τ‖⁻¹ * ‖τ' - τ‖ ^ 2) := by ring
        _ ≤ (ν * smin ^ 2 * (τ 1 / 2) ^ 2)⁻¹ * ‖τ' - τ‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          by_cases h0 : ‖τ' - τ‖ = 0
          · simp [h0]
          · rw [sq, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
    let C : ℝ := Real.log (estNormalizingConst ν)
    have hlog1 : HasFDerivAt (fun τ' : EuclideanSpace ℝ (Fin 3) ↦ Real.log (τ' 1))
        ((τ 1)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) τ := by
      have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := τ)
      simpa [Function.comp_def] using (Real.hasDerivAt_log hτ.1.ne').comp_hasFDerivAt τ hp1
    have hlog2 := ((hasFDerivAt_const (x := τ) (1 : ℝ)).add hq_diff).log (by norm_num)
    have htot := ((hasFDerivAt_const (x := τ) C).sub hlog1).sub (hlog2.const_mul ((ν + 1) / 2))
    have hev : (fun τ' ↦ Real.log (estParamDensity ν τ' (τ 0))) =ᶠ[𝓝 τ]
        fun τ' : EuclideanSpace ℝ (Fin 3) ↦
          C - Real.log (τ' 1) - ((ν + 1) / 2) *
            Real.log (1 + (τ 0 - τ' 0) ^ 2 /
              (ν * skewScaleFactor (τ' 2) (τ 0 - τ' 0) ^ 2 * τ' 1 ^ 2)) := by
      filter_upwards [isOpen_estParamSpace.mem_nhds hτ] with τ' hτ'
      rw [log_estParamDensity_eq hν hτ', estSingleLogLik_def]
      have hc_pos : 0 < estNormalizingConst ν := estNormalizingConst_pos hν
      have hlog_eq : Real.log (Real.Gamma ((ν + 1) / 2) /
          (√(ν * Real.pi) * τ' 1 * Real.Gamma (ν / 2))) = C - Real.log (τ' 1) := by
        rw [← Real.log_div hc_pos.ne' hτ'.1.ne']
        congr 1; dsimp [C, estNormalizingConst_def]; ring
      rw [hlog_eq]
    exact (htot.congr_of_eventuallyEq hev).differentiableAt
  · let sgn : ℝ := Real.sign (x - τ 0)
    let U : Set (EuclideanSpace ℝ (Fin 3)) :=
      {τ' | 0 < τ' 1 ∧ τ' 2 ∈ Ioo (-1) 1 ∧ 0 < sgn * (x - τ' 0)}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).inter
        ((isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).inter
          (isOpen_lt continuous_const (continuous_const.mul
            (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous))))
    have hτ_U : τ ∈ U := by
      refine ⟨hτ.1, hτ.2, ?_⟩
      dsimp [sgn]
      rcases (sub_ne_zero.mpr hx).lt_or_gt with hneg | hpos
      · rw [Real.sign_of_neg hneg]; linarith
      · rw [Real.sign_of_pos hpos]; linarith
    have hsgn_eq : ∀ τ' ∈ U, Real.sign (x - τ' 0) = sgn := fun τ' hτ' ↦ by
      have hpos : 0 < sgn * (x - τ' 0) := hτ'.2.2
      dsimp [sgn] at hpos ⊢
      rcases (sub_ne_zero.mpr hx).lt_or_gt with hneg | hpos₀
      · rw [Real.sign_of_neg hneg] at hpos ⊢; exact Real.sign_of_neg (by linarith)
      · rw [Real.sign_of_pos hpos₀] at hpos ⊢; exact Real.sign_of_pos (by linarith)
    let C : ℝ := Real.log (estNormalizingConst ν)
    let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun τ' ↦
      C - Real.log (τ' 1) - ((ν + 1) / 2) *
        Real.log (1 + (x - τ' 0) ^ 2 / (ν * (1 - sgn * τ' 2) ^ 2 * τ' 1 ^ 2))
    have hg_diff : DifferentiableAt ℝ g τ := by
      have hp0 : DifferentiableAt ℝ (fun τ' : EuclideanSpace ℝ (Fin 3) ↦ τ' 0) τ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt
      have hp1 : DifferentiableAt ℝ (fun τ' : EuclideanSpace ℝ (Fin 3) ↦ τ' 1) τ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt
      have hp2 : DifferentiableAt ℝ (fun τ' : EuclideanSpace ℝ (Fin 3) ↦ τ' 2) τ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt
      have hs_ne : 1 - sgn * τ 2 ≠ 0 := by
        have : 0 < 1 - sgn * τ 2 := by
          rw [← hsgn_eq τ hτ_U]; exact skewScaleFactor_pos hτ.2 _
        exact this.ne'
      have hden_ne : ν * (1 - sgn * τ 2) ^ 2 * τ 1 ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero hν.ne' (pow_ne_zero 2 hs_ne)) (pow_ne_zero 2 hτ.1.ne')
      have harg_ne : 1 + (x - τ 0) ^ 2 / (ν * (1 - sgn * τ 2) ^ 2 * τ 1 ^ 2) ≠ 0 := by
        have : 0 < 1 - sgn * τ 2 := by rw [← hsgn_eq τ hτ_U]; exact skewScaleFactor_pos hτ.2 _
        positivity
      have hnum : DifferentiableAt ℝ (fun τ' : EuclideanSpace ℝ (Fin 3) ↦ (x - τ' 0) ^ 2) τ :=
        ((differentiableAt_const x).sub hp0).pow 2
      have hden : DifferentiableAt ℝ
          (fun τ' : EuclideanSpace ℝ (Fin 3) ↦ ν * (1 - sgn * τ' 2) ^ 2 * τ' 1 ^ 2) τ :=
        ((differentiableAt_const ν).mul
          (((differentiableAt_const (1 : ℝ)).sub ((differentiableAt_const sgn).mul hp2)).pow 2)).mul
          (hp1.pow 2)
      have harg : DifferentiableAt ℝ (fun τ' : EuclideanSpace ℝ (Fin 3) ↦
          1 + (x - τ' 0) ^ 2 / (ν * (1 - sgn * τ' 2) ^ 2 * τ' 1 ^ 2)) τ :=
        (differentiableAt_const (1 : ℝ)).add (hnum.mul (hden.inv hden_ne))
      exact ((differentiableAt_const C).sub (hp1.log hτ.1.ne')).sub
        ((harg.log harg_ne).const_mul ((ν + 1) / 2))
    have hev : (fun τ' ↦ Real.log (estParamDensity ν τ' x)) =ᶠ[𝓝 τ] g := by
      filter_upwards [hU_open.mem_nhds hτ_U] with τ' hτ'
      rw [log_estParamDensity_eq hν ⟨hτ'.1, hτ'.2.1⟩, estSingleLogLik_def]
      have hc_pos : 0 < estNormalizingConst ν := estNormalizingConst_pos hν
      have hlog_eq : Real.log (Real.Gamma ((ν + 1) / 2) /
          (√(ν * Real.pi) * τ' 1 * Real.Gamma (ν / 2))) = C - Real.log (τ' 1) := by
        rw [← Real.log_div hc_pos.ne' hτ'.1.ne']
        congr 1; dsimp [C, estNormalizingConst_def]; ring
      have hskew_eq : skewScaleFactor (τ' 2) (x - τ' 0) = 1 - sgn * τ' 2 := by
        rw [skewScaleFactor_def, hsgn_eq τ' hτ', mul_comm]
      dsimp [g]; rw [hlog_eq, hskew_eq]
    exact hg_diff.congr_of_eventuallyEq hev

/-- Closed-form ESt score vector components on `estParamSpace` for `0 < ν` and all `x : ℝ`. -/
theorem logLikScore_estParamDensity {ν : ℝ} (hν : 0 < ν)
    {τ : EuclideanSpace ℝ (Fin 3)} (hτ : τ ∈ estParamSpace) (x : ℝ) :
    logLikScore (estParamDensity ν) τ x 0 =
      estWeight ν (τ 0) (τ 1) (τ 2) x * (x - τ 0) / τ 1 ^ 2 ∧
    logLikScore (estParamDensity ν) τ x 1 =
      -1 / τ 1 + estWeight ν (τ 0) (τ 1) (τ 2) x * (x - τ 0) ^ 2 / τ 1 ^ 3 ∧
    logLikScore (estParamDensity ν) τ x 2 =
      -(estWeight ν (τ 0) (τ 1) (τ 2) x * (x - τ 0) ^ 2 * Real.sign (x - τ 0) /
        (τ 1 ^ 2 * skewScaleFactor (τ 2) (x - τ 0))) := by
  have hscore_eq (j : Fin 3) :
      logLikScore (estParamDensity ν) τ x j =
        deriv (fun t : ℝ ↦ Real.log (estParamDensity ν (τ + t • coordBasis j) x)) 0 := by
    have hd := differentiableAt_log_estParamDensity hν hτ x
    have hline : HasDerivAt (fun t : ℝ ↦ τ + t • coordBasis j) (coordBasis j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (coordBasis j)).const_add τ
    have hd0 : HasFDerivAt (fun τ' ↦ Real.log (estParamDensity ν τ' x))
        (fderiv ℝ (fun τ' ↦ Real.log (estParamDensity ν τ' x)) τ) (τ + (0 : ℝ) • coordBasis j) := by
      simpa using hd.hasFDerivAt
    simpa [Function.comp_def, logLikScore_apply, partialDeriv₁_apply] using
      (hd0.comp_hasDerivAt (0 : ℝ) hline).deriv.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hscore_eq 0]
    have hev : (fun t : ℝ ↦ Real.log (estParamDensity ν (τ + t • coordBasis 0) x)) =ᶠ[𝓝 0]
        fun t : ℝ ↦ estSingleLogLik (τ 0 + t) (τ 1) (τ 2) ν x := by
      filter_upwards with t
      have h0 : (τ + t • coordBasis (0 : Fin 3)) (0 : Fin 3) = τ 0 + t := by simp
      have h1 : (τ + t • coordBasis (0 : Fin 3)) (1 : Fin 3) = τ 1 := by simp
      have h2 : (τ + t • coordBasis (0 : Fin 3)) (2 : Fin 3) = τ 2 := by simp
      rw [log_estParamDensity_eq hν ⟨by simpa [h1] using hτ.1, by simpa [h2] using hτ.2⟩,
        h0, h1, h2]
    by_cases hx : x = τ 0
    · subst hx
      have hd : HasDerivAt (fun t ↦ estSingleLogLik t (τ 1) (τ 2) ν (τ 0)) 0 (τ 0) := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        let smin : ℝ := min (1 - τ 2) (1 + τ 2)
        have hsmin_pos : 0 < smin := lt_min (by linarith [hτ.2.2]) (by linarith [hτ.2.1])
        let C : ℝ := ((ν + 1) / 2) / (ν * smin ^ 2 * τ 1 ^ 2)
        have hlim : Tendsto (fun t : ℝ ↦ C * |t|) (𝓝[≠] 0) (𝓝 0) := by
          simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds |>.const_mul C
        refine squeeze_zero_norm' ?_ hlim
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
        simp only [smul_eq_mul, estSingleLogLik_def, sub_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_div, add_zero, Real.log_one, mul_zero, sub_zero,
          Real.norm_eq_abs, abs_mul, abs_inv]
        have hsub : Real.log (Real.Gamma ((ν + 1) / 2) /
              (√(ν * Real.pi) * τ 1 * Real.Gamma (ν / 2))) -
            ((ν + 1) / 2) *
              Real.log (1 + (τ 0 - (τ 0 + t)) ^ 2 /
                (ν * skewScaleFactor (τ 2) (τ 0 - (τ 0 + t)) ^ 2 * τ 1 ^ 2)) -
            Real.log (Real.Gamma ((ν + 1) / 2) /
              (√(ν * Real.pi) * τ 1 * Real.Gamma (ν / 2))) =
            -(((ν + 1) / 2) *
              Real.log (1 + t ^ 2 / (ν * skewScaleFactor (τ 2) (-t) ^ 2 * τ 1 ^ 2))) := by
          rw [show τ 0 - (τ 0 + t) = -t by ring, neg_sq]; ring
        rw [hsub, abs_neg]
        have hs_ge : smin ≤ skewScaleFactor (τ 2) (-t) := by
          rcases lt_trichotomy (-t) 0 with h1 | h2 | h3
          · rw [skewScaleFactor_of_neg h1]; exact min_le_right _ _
          · exact False.elim (ht (neg_eq_zero.mp h2))
          · rw [skewScaleFactor_of_pos h3]; exact min_le_left _ _
        have hu_nn : 0 ≤ t ^ 2 / (ν * skewScaleFactor (τ 2) (-t) ^ 2 * τ 1 ^ 2) := by
          have := hτ.1; positivity
        have hlog_le : Real.log (1 + t ^ 2 / (ν * skewScaleFactor (τ 2) (-t) ^ 2 * τ 1 ^ 2)) ≤
            t ^ 2 / (ν * skewScaleFactor (τ 2) (-t) ^ 2 * τ 1 ^ 2) := by
          linarith [Real.log_le_sub_one_of_pos (by positivity :
            0 < 1 + t ^ 2 / (ν * skewScaleFactor (τ 2) (-t) ^ 2 * τ 1 ^ 2))]
        have hden_ge : ν * smin ^ 2 * τ 1 ^ 2 ≤ ν * skewScaleFactor (τ 2) (-t) ^ 2 * τ 1 ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsmin_pos.le hs_ge 2) hν.le) (sq_nonneg _)
        rw [abs_of_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))]
        calc
          |t|⁻¹ * (((ν + 1) / 2) *
              Real.log (1 + t ^ 2 / (ν * skewScaleFactor (τ 2) (-t) ^ 2 * τ 1 ^ 2)))
              ≤ |t|⁻¹ * (((ν + 1) / 2) *
                  (t ^ 2 / (ν * skewScaleFactor (τ 2) (-t) ^ 2 * τ 1 ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le (by positivity))
              (inv_nonneg.mpr (abs_nonneg _))
          _ ≤ |t|⁻¹ * (((ν + 1) / 2) * (t ^ 2 / (ν * smin ^ 2 * τ 1 ^ 2))) := by
            have hτ1 : 0 < τ 1 := hτ.1
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
                hden_ge) (by positivity)) (inv_nonneg.mpr (abs_nonneg _))
          _ = C * (|t|⁻¹ * |t| ^ 2) := by dsimp [C]; rw [sq_abs]; ring
          _ = C * |t| := by
            rw [sq, ← mul_assoc, ← mul_assoc, mul_assoc C,
              inv_mul_cancel₀ (abs_ne_zero.mpr ht), mul_one]
      have hline : HasDerivAt (fun t : ℝ ↦ τ 0 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (τ 0)
      have hd' : HasDerivAt (fun t ↦ estSingleLogLik t (τ 1) (τ 2) ν (τ 0)) 0 (τ 0 + 0) := by
        simpa using hd
      have hd0 : HasDerivAt (fun t ↦ estSingleLogLik (τ 0 + t) (τ 1) (τ 2) ν (τ 0)) 0 0 :=
        (hd'.comp (0 : ℝ) hline).congr_deriv (zero_mul 1)
      rw [(hd0.congr_of_eventuallyEq hev).deriv]; simp
    · have hd := hasDerivAt_estSingleLogLik_theta (θ := τ 0) (σ := τ 1) (ε := τ 2) (ν := ν)
        hτ.1 hτ.2 hν hx
      have hline : HasDerivAt (fun t : ℝ ↦ τ 0 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (τ 0)
      have hd' : HasDerivAt (fun t ↦ estSingleLogLik t (τ 1) (τ 2) ν x)
          (estWeight ν (τ 0) (τ 1) (τ 2) x * (x - τ 0) / τ 1 ^ 2) (τ 0 + 0) := by
        simpa using hd
      have hd0 := (hd'.comp (0 : ℝ) hline).congr_deriv (mul_one _)
      rw [(hd0.congr_of_eventuallyEq hev).deriv]
  · rw [hscore_eq 1]
    have hev : (fun t : ℝ ↦ Real.log (estParamDensity ν (τ + t • coordBasis 1) x)) =ᶠ[𝓝 0]
        fun t : ℝ ↦ estSingleLogLik (τ 0) (τ 1 + t) (τ 2) ν x := by
      filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr hτ.1)] with t (ht : -τ 1 < t)
      have h0 : (τ + t • coordBasis (1 : Fin 3)) (0 : Fin 3) = τ 0 := by simp
      have h1 : (τ + t • coordBasis (1 : Fin 3)) (1 : Fin 3) = τ 1 + t := by simp
      have h2 : (τ + t • coordBasis (1 : Fin 3)) (2 : Fin 3) = τ 2 := by simp
      rw [log_estParamDensity_eq hν ⟨by simpa [h1] using (by linarith : 0 < τ 1 + t),
        by simpa [h2] using hτ.2⟩, h0, h1, h2]
    have hd := hasDerivAt_estSingleLogLik_sigma (θ := τ 0) (σ := τ 1) (ε := τ 2) (ν := ν)
      hτ.1 hτ.2 hν x
    have hline : HasDerivAt (fun t : ℝ ↦ τ 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (τ 1)
    have hd' : HasDerivAt (fun r ↦ estSingleLogLik (τ 0) r (τ 2) ν x)
        (-1 / τ 1 + estWeight ν (τ 0) (τ 1) (τ 2) x * (x - τ 0) ^ 2 / τ 1 ^ 3) (τ 1 + 0) := by
      simpa using hd
    have hd0 := (hd'.comp (0 : ℝ) hline).congr_deriv (mul_one _)
    rw [(hd0.congr_of_eventuallyEq hev).deriv]
  · rw [hscore_eq 2]
    have hev : (fun t : ℝ ↦ Real.log (estParamDensity ν (τ + t • coordBasis 2) x)) =ᶠ[𝓝 0]
        fun t : ℝ ↦ estSingleLogLik (τ 0) (τ 1) (τ 2 + t) ν x := by
      filter_upwards [Ioo_mem_nhds (by linarith [hτ.2.1] : -1 - τ 2 < 0)
        (by linarith [hτ.2.2] : (0 : ℝ) < 1 - τ 2)] with t ht
      have h0 : (τ + t • coordBasis (2 : Fin 3)) (0 : Fin 3) = τ 0 := by simp
      have h1 : (τ + t • coordBasis (2 : Fin 3)) (1 : Fin 3) = τ 1 := by simp
      have h2 : (τ + t • coordBasis (2 : Fin 3)) (2 : Fin 3) = τ 2 + t := by simp
      rw [log_estParamDensity_eq hν ⟨by simpa [h1] using hτ.1,
        by simpa [h2] using (⟨by linarith [ht.1], by linarith [ht.2]⟩ : τ 2 + t ∈ Ioo (-1) 1)⟩,
        h0, h1, h2]
    have hd := hasDerivAt_estSingleLogLik_eps (θ := τ 0) (σ := τ 1) (ε := τ 2) (ν := ν)
      hτ.1 hτ.2 hν x
    have hline : HasDerivAt (fun t : ℝ ↦ τ 2 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (τ 2)
    have hd' : HasDerivAt (fun e ↦ estSingleLogLik (τ 0) (τ 1) e ν x)
        (-(estWeight ν (τ 0) (τ 1) (τ 2) x * (x - τ 0) ^ 2 * Real.sign (x - τ 0) /
          (τ 1 ^ 2 * skewScaleFactor (τ 2) (x - τ 0)))) (τ 2 + 0) := by
      simpa using hd
    have hd0 := (hd'.comp (0 : ℝ) hline).congr_deriv (mul_one _)
    rw [(hd0.congr_of_eventuallyEq hev).deriv]

/-! ### 4. ESt Off-Seam Hessian and Fisher Information / Bartlett Identity -/

private lemma hasDerivAt_estWeight_theta {ν θ σ ε x : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hν : 0 < ν) (hx : x ≠ θ) :
    HasDerivAt (fun t ↦ estWeight ν t σ ε x)
      (2 * estWeight ν θ σ ε x ^ 2 * (x - θ) / ((ν + 1) * σ ^ 2)) θ := by
  let s := skewScaleFactor ε (x - θ)
  have hs_pos : 0 < s := skewScaleFactor_pos hε _
  let D : ℝ → ℝ := fun t ↦ ν * s ^ 2 + ((x - t) / σ) ^ 2
  have hD_pos : 0 < D θ := by dsimp [D]; positivity
  have hD_deriv : HasDerivAt D (2 * ((x - θ) / σ) * (-1 / σ)) θ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (x - t) / σ) (-1 / σ) θ := by
      have hsub : HasDerivAt (fun t : ℝ ↦ x - t) (-1) θ := by
        simpa using (hasDerivAt_id θ).const_sub x
      exact (hsub.div_const σ).congr_deriv (by ring)
    have hpow : HasDerivAt (fun t : ℝ ↦ ((x - t) / σ) ^ 2)
        (2 * ((x - θ) / σ) * (-1 / σ)) θ := by
      refine (h1.fun_pow 2).congr_deriv ?_
      norm_num
    exact ((hasDerivAt_const θ (ν * s ^ 2)).fun_add hpow).congr_deriv (zero_add _)
  have hinv : HasDerivAt (fun t ↦ (ν + 1) * (D t)⁻¹)
      ((ν + 1) * (-(2 * ((x - θ) / σ) * (-1 / σ)) / D θ ^ 2)) θ :=
    (hD_deriv.inv hD_pos.ne').const_mul (ν + 1)
  have hev : (fun t ↦ estWeight ν t σ ε x) =ᶠ[𝓝 θ] fun t ↦ (ν + 1) * (D t)⁻¹ := by
    rcases hx.lt_or_gt with hlt | hgt
    · filter_upwards [Ioi_mem_nhds hlt] with t (ht : x < t)
      have hs_eq : skewScaleFactor ε (x - t) = s := by
        dsimp [s]
        rw [skewScaleFactor_of_neg (sub_neg.mpr ht), skewScaleFactor_of_neg (sub_neg.mpr hlt)]
      simp only [estWeight_def, D, hs_eq, div_eq_mul_inv]
    · filter_upwards [Iio_mem_nhds hgt] with t (ht : t < x)
      have hs_eq : skewScaleFactor ε (x - t) = s := by
        dsimp [s]
        rw [skewScaleFactor_of_pos (sub_pos.mpr ht), skewScaleFactor_of_pos (sub_pos.mpr hgt)]
      simp only [estWeight_def, D, hs_eq, div_eq_mul_inv]
  refine (hinv.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [estWeight_def]
  have hD_ne : D θ ≠ 0 := hD_pos.ne'
  dsimp [D, s] at hD_ne ⊢
  field_simp [hσ.ne', hD_ne, (by linarith : ν + 1 ≠ 0)]

private lemma hasDerivAt_estWeight_sigma {ν θ σ ε x : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hν : 0 < ν) :
    HasDerivAt (fun r ↦ estWeight ν θ r ε x)
      (2 * estWeight ν θ σ ε x ^ 2 * (x - θ) ^ 2 / ((ν + 1) * σ ^ 3)) σ := by
  let s := skewScaleFactor ε (x - θ)
  have hs_pos : 0 < s := skewScaleFactor_pos hε _
  let D : ℝ → ℝ := fun r ↦ ν * s ^ 2 + (x - θ) ^ 2 * r ^ (-2 : ℤ)
  have hD_pos : 0 < D σ := by dsimp [D]; positivity
  have hD_deriv : HasDerivAt D ((x - θ) ^ 2 * ((-2 : ℤ) * σ ^ (-3 : ℤ))) σ := by
    have hz : HasDerivAt (fun r : ℝ ↦ r ^ (-2 : ℤ)) ((-2 : ℤ) * σ ^ (-3 : ℤ)) σ := by
      refine (hasDerivAt_zpow (-2) σ (Or.inl hσ.ne')).congr_deriv ?_
      norm_num
    exact ((hasDerivAt_const σ (ν * s ^ 2)).fun_add
      (hz.const_mul ((x - θ) ^ 2))).congr_deriv (zero_add _)
  have hinv : HasDerivAt (fun r ↦ (ν + 1) * (D r)⁻¹)
      ((ν + 1) * (-((x - θ) ^ 2 * ((-2 : ℤ) * σ ^ (-3 : ℤ))) / D σ ^ 2)) σ :=
    (hD_deriv.inv hD_pos.ne').const_mul (ν + 1)
  have hev : (fun r ↦ estWeight ν θ r ε x) =ᶠ[𝓝 σ] fun r ↦ (ν + 1) * (D r)⁻¹ := by
    filter_upwards [Ioi_mem_nhds hσ] with r (hr : 0 < r)
    simp only [estWeight_def, D, s, div_eq_mul_inv]
    have hz2 : r ^ (-2 : ℤ) = (r ^ 2)⁻¹ := by rw [_root_.zpow_neg, _root_.zpow_two, sq]
    rw [hz2]; ring
  refine (hinv.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [estWeight_def]
  have hz2 : σ ^ (-2 : ℤ) = (σ ^ 2)⁻¹ := by rw [_root_.zpow_neg, _root_.zpow_two, sq]
  have hz3 : σ ^ (-3 : ℤ) = (σ ^ 3)⁻¹ := by
    rw [_root_.zpow_neg, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast]
  have hD_ne : D σ ≠ 0 := hD_pos.ne'
  dsimp [D, s] at hD_ne ⊢
  rw [hz2] at hD_ne ⊢; rw [hz3]
  field_simp [hσ.ne', hD_ne, (by linarith : ν + 1 ≠ 0)]; ring

private lemma hasDerivAt_estWeight_eps {ν θ σ ε x : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hν : 0 < ν) :
    HasDerivAt (fun e ↦ estWeight ν θ σ e x)
      (2 * ν * estWeight ν θ σ ε x ^ 2 * skewScaleFactor ε (x - θ) * Real.sign (x - θ) /
        (ν + 1)) ε := by
  let sgn := Real.sign (x - θ)
  let s : ℝ → ℝ := fun e ↦ 1 - sgn * e
  have hs_pos : 0 < s ε := skewScaleFactor_pos hε _
  let D : ℝ → ℝ := fun e ↦ ν * (s e) ^ 2 + ((x - θ) / σ) ^ 2
  have hD_pos : 0 < D ε := by dsimp [D]; positivity
  have hs_deriv : HasDerivAt s (-sgn) ε := by
    have h := (hasDerivAt_const ε (1 : ℝ)).fun_sub ((hasDerivAt_id ε).const_mul sgn)
    exact h.congr_deriv (by ring)
  have hD_deriv : HasDerivAt D (ν * (2 * (s ε) * (-sgn))) ε := by
    have hsq : HasDerivAt (fun e ↦ (s e) ^ 2) (2 * s ε * (-sgn)) ε := by
      refine (hs_deriv.fun_pow 2).congr_deriv ?_
      norm_num
    exact ((hsq.const_mul ν).fun_add
      (hasDerivAt_const ε (((x - θ) / σ) ^ 2))).congr_deriv (add_zero _)
  have hinv : HasDerivAt (fun e ↦ (ν + 1) * (D e)⁻¹)
      ((ν + 1) * (-(ν * (2 * s ε * (-sgn))) / D ε ^ 2)) ε :=
    (hD_deriv.inv hD_pos.ne').const_mul (ν + 1)
  have hev : (fun e ↦ estWeight ν θ σ e x) =ᶠ[𝓝 ε] fun e ↦ (ν + 1) * (D e)⁻¹ := by
    filter_upwards with e
    simp only [estWeight_def, D, s, sgn, skewScaleFactor_def, div_eq_mul_inv]
  refine (hinv.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [estWeight_def]
  have hD_ne : D ε ≠ 0 := hD_pos.ne'
  dsimp [D, s, sgn] at hD_ne ⊢
  rw [skewScaleFactor_def]
  field_simp [hσ.ne', hD_ne, (by linarith : ν + 1 ≠ 0)]

/-- Exact off-seam second-order log-likelihood Hessian `logLikHessian (estParamDensity ν) τ x j k`
for `0 < ν`, `τ ∈ estParamSpace`, and `x ≠ τ 0`. -/
theorem logLikHessian_estParamDensity {ν : ℝ} (hν : 0 < ν)
    {τ : EuclideanSpace ℝ (Fin 3)} (hτ : τ ∈ estParamSpace) {x : ℝ} (hx : x ≠ τ 0) :
    let w := estWeight ν (τ 0) (τ 1) (τ 2) x
    let s := skewScaleFactor (τ 2) (x - τ 0)
    let sgn := Real.sign (x - τ 0)
    logLikHessian (estParamDensity ν) τ x 0 0 =
      2 * w ^ 2 * (x - τ 0) ^ 2 / ((ν + 1) * τ 1 ^ 4) - w / τ 1 ^ 2 ∧
    logLikHessian (estParamDensity ν) τ x 0 1 =
      2 * w ^ 2 * (x - τ 0) ^ 3 / ((ν + 1) * τ 1 ^ 5) - 2 * w * (x - τ 0) / τ 1 ^ 3 ∧
    logLikHessian (estParamDensity ν) τ x 0 2 =
      2 * ν * w ^ 2 * s * sgn * (x - τ 0) / ((ν + 1) * τ 1 ^ 2) ∧
    logLikHessian (estParamDensity ν) τ x 1 0 =
      2 * w ^ 2 * (x - τ 0) ^ 3 / ((ν + 1) * τ 1 ^ 5) - 2 * w * (x - τ 0) / τ 1 ^ 3 ∧
    logLikHessian (estParamDensity ν) τ x 1 1 =
      1 / τ 1 ^ 2 + 2 * w ^ 2 * (x - τ 0) ^ 4 / ((ν + 1) * τ 1 ^ 6) -
        3 * w * (x - τ 0) ^ 2 / τ 1 ^ 4 ∧
    logLikHessian (estParamDensity ν) τ x 1 2 =
      2 * ν * w ^ 2 * s * sgn * (x - τ 0) ^ 2 / ((ν + 1) * τ 1 ^ 3) ∧
    logLikHessian (estParamDensity ν) τ x 2 0 =
      2 * ν * w ^ 2 * s * sgn * (x - τ 0) / ((ν + 1) * τ 1 ^ 2) ∧
    logLikHessian (estParamDensity ν) τ x 2 1 =
      2 * ν * w ^ 2 * s * sgn * (x - τ 0) ^ 2 / ((ν + 1) * τ 1 ^ 3) ∧
    logLikHessian (estParamDensity ν) τ x 2 2 =
      -(2 * ν * w ^ 2 * sgn ^ 2 * (x - τ 0) ^ 2 / ((ν + 1) * τ 1 ^ 2) +
        w * (x - τ 0) ^ 2 * sgn ^ 2 / (τ 1 ^ 2 * s ^ 2)) := by
  intro w s sgn
  have hopen : IsOpen {τ' ∈ estParamSpace | τ' 0 ≠ x} :=
    isOpen_estParamSpace.inter
      (isOpen_ne.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)
  have hmem : τ ∈ {τ' ∈ estParamSpace | τ' 0 ≠ x} := ⟨hτ, Ne.symm hx⟩
  have hhess_eq (j k : Fin 3) :
      logLikHessian (estParamDensity ν) τ x j k =
        deriv (fun t : ℝ ↦ logLikScore (estParamDensity ν) (τ + t • coordBasis k) x j) 0 := by
    have hdiff_off : ∀ τ' ∈ {τ' ∈ estParamSpace | τ' 0 ≠ x},
        DifferentiableAt ℝ (fun z ↦ logLikScore (estParamDensity ν) z x j) τ' := by
      intro τ' hτ'
      have hcd : ContDiffOn ℝ 2 (fun z : EuclideanSpace ℝ (Fin 3) ↦
          Real.log (estParamDensity ν z x)) {z ∈ estParamSpace | z 0 ≠ x} := by
        intro z hz
        rcases hz with ⟨⟨hσz, hεz⟩, hxz⟩
        let sz : ℝ := Real.sign (x - z 0)
        let Uz : Set (EuclideanSpace ℝ (Fin 3)) :=
          {u | 0 < u 1 ∧ u 2 ∈ Ioo (-1) 1 ∧ 0 < sz * (x - u 0)}
        have hUz_open : IsOpen Uz :=
          (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).inter
            ((isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).inter
              (isOpen_lt continuous_const (continuous_const.mul
                (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous))))
        have hz_Uz : z ∈ Uz := by
          refine ⟨hσz, hεz, ?_⟩
          dsimp [sz]
          rcases (sub_ne_zero.mpr hxz.symm).lt_or_gt with hneg | hpos
          · rw [Real.sign_of_neg hneg]; linarith
          · rw [Real.sign_of_pos hpos]; linarith
        have hsz_eq : ∀ u ∈ Uz, Real.sign (x - u 0) = sz := fun u hu ↦ by
          have hpos : 0 < sz * (x - u 0) := hu.2.2
          dsimp [sz] at hpos ⊢
          rcases (sub_ne_zero.mpr hxz.symm).lt_or_gt with hneg | hpos₀
          · rw [Real.sign_of_neg hneg] at hpos ⊢; exact Real.sign_of_neg (by linarith)
          · rw [Real.sign_of_pos hpos₀] at hpos ⊢; exact Real.sign_of_pos (by linarith)
        let C : ℝ := Real.log (estNormalizingConst ν)
        let gz : EuclideanSpace ℝ (Fin 3) → ℝ := fun u ↦
          C - Real.log (u 1) - ((ν + 1) / 2) *
            Real.log (1 + (x - u 0) ^ 2 / (ν * (1 - sz * u 2) ^ 2 * u 1 ^ 2))
        have hgz_cd : ContDiffOn ℝ 2 gz Uz := by
          have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff (n := (2 : WithTop ℕ∞))
          have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff (n := (2 : WithTop ℕ∞))
          have hp2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff (n := (2 : WithTop ℕ∞))
          have hden_ne : ∀ u ∈ Uz, ν * (1 - sz * u 2) ^ 2 * u 1 ^ 2 ≠ 0 := fun u hu ↦ by
            have hs0 : 0 < 1 - sz * u 2 := by
              rw [← hsz_eq u hu]; exact skewScaleFactor_pos hu.2.1 _
            have h10 : 0 < u 1 := hu.1
            positivity
          have harg_ne : ∀ u ∈ Uz,
              1 + (x - u 0) ^ 2 / (ν * (1 - sz * u 2) ^ 2 * u 1 ^ 2) ≠ 0 := fun u hu ↦ by
            have hs0 : 0 < 1 - sz * u 2 := by
              rw [← hsz_eq u hu]; exact skewScaleFactor_pos hu.2.1 _
            have h10 : 0 < u 1 := hu.1
            positivity
          have hquot : ContDiffOn ℝ 2
              (fun u : EuclideanSpace ℝ (Fin 3) ↦
                (x - u 0) ^ 2 / (ν * (1 - sz * u 2) ^ 2 * u 1 ^ 2)) Uz :=
            ((contDiff_const.sub hp0).pow 2).contDiffOn.div
              ((contDiff_const.mul ((contDiff_const.sub (contDiff_const.mul hp2)).pow 2)).mul
                (hp1.pow 2)).contDiffOn hden_ne
          have hlog_term : ContDiffOn ℝ 2
              (fun u : EuclideanSpace ℝ (Fin 3) ↦
                ((ν + 1) / 2) *
                  Real.log (1 + (x - u 0) ^ 2 / (ν * (1 - sz * u 2) ^ 2 * u 1 ^ 2))) Uz :=
            contDiff_const.contDiffOn.mul ((contDiff_const.contDiffOn.add hquot).log harg_ne)
          exact (contDiff_const.contDiffOn.sub
            (hp1.contDiffOn.log fun (u : EuclideanSpace ℝ (Fin 3)) (hu : u ∈ Uz) ↦ hu.1.ne')).sub
            hlog_term
        have heq_Uz : EqOn (fun u ↦ Real.log (estParamDensity ν u x)) gz Uz := fun u hu ↦ by
          dsimp
          rw [log_estParamDensity_eq hν ⟨hu.1, hu.2.1⟩, estSingleLogLik_def]
          have hc_pos : 0 < estNormalizingConst ν := estNormalizingConst_pos hν
          have hlog_eq : Real.log (Real.Gamma ((ν + 1) / 2) /
              (√(ν * Real.pi) * u 1 * Real.Gamma (ν / 2))) = C - Real.log (u 1) := by
            rw [← Real.log_div hc_pos.ne' hu.1.ne']
            congr 1; dsimp [C, estNormalizingConst_def]; ring
          have hskew_eq : skewScaleFactor (u 2) (x - u 0) = 1 - sz * u 2 := by
            rw [skewScaleFactor_def, hsz_eq u hu, mul_comm]
          dsimp [gz]; rw [hlog_eq, hskew_eq]
        exact ((hgz_cd z hz_Uz).congr (fun y hy ↦ heq_Uz hy) (heq_Uz hz_Uz)).contDiffAt
          (hUz_open.mem_nhds hz_Uz) |>.contDiffWithinAt
      have hfderiv := ((hcd.fderiv_of_isOpen hopen (by norm_num)).differentiableOn
        one_ne_zero).differentiableAt (hopen.mem_nhds hτ')
      have hcomp := (ContinuousLinearMap.apply ℝ ℝ (coordBasis j)).differentiableAt.comp τ' hfderiv
      exact hcomp.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun z ↦ by
        rw [logLikScore_apply, partialDeriv₁_apply]; rfl))
    have hd := hdiff_off τ hmem
    have hline : HasDerivAt (fun t : ℝ ↦ τ + t • coordBasis k) (coordBasis k) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (coordBasis k)).const_add τ
    have hd0 : HasFDerivAt (fun z ↦ logLikScore (estParamDensity ν) z x j)
        (fderiv ℝ (fun z ↦ logLikScore (estParamDensity ν) z x j) τ)
        (τ + (0 : ℝ) • coordBasis k) := by
      simpa using hd.hasFDerivAt
    have hfn : partialDeriv₁ (fun τ' ↦ Real.log (estParamDensity ν τ' x)) j =
        fun z ↦ logLikScore (estParamDensity ν) z x j :=
      funext fun z ↦ by rw [logLikScore_apply]
    rw [logLikHessian_apply, partialDeriv₂_apply, hfn]
    exact (hd0.comp_hasDerivAt (0 : ℝ) hline).deriv.symm
  have hs_pos : 0 < s := skewScaleFactor_pos hτ.2 _
  have hν1 : ν + 1 ≠ 0 := by linarith
  have hw_t := hasDerivAt_estWeight_theta (θ := τ 0) (σ := τ 1) (ε := τ 2) (ν := ν) (x := x)
    hτ.1 hτ.2 hν hx
  have hw_s := hasDerivAt_estWeight_sigma (θ := τ 0) (σ := τ 1) (ε := τ 2) (ν := ν) (x := x)
    hτ.1 hτ.2 hν
  have hw_e := hasDerivAt_estWeight_eps (θ := τ 0) (σ := τ 1) (ε := τ 2) (ν := ν) (x := x)
    hτ.1 hτ.2 hν
  have hline0 : HasDerivAt (fun t : ℝ ↦ (τ 0 : ℝ) + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (τ 0 : ℝ)
  have hline1 : HasDerivAt (fun t : ℝ ↦ (τ 1 : ℝ) + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (τ 1 : ℝ)
  have hline2 : HasDerivAt (fun t : ℝ ↦ (τ 2 : ℝ) + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (τ 2 : ℝ)
  have hw_t' : HasDerivAt (fun t : ℝ ↦ estWeight ν (τ 0 + t) (τ 1) (τ 2) x)
      (2 * w ^ 2 * (x - τ 0) / ((ν + 1) * τ 1 ^ 2)) 0 := by
    have h := HasDerivAt.comp (0 : ℝ) (by simpa only [add_zero] using hw_t) hline0
    simpa [w, Function.comp_def] using h
  have hw_s' : HasDerivAt (fun t : ℝ ↦ estWeight ν (τ 0) (τ 1 + t) (τ 2) x)
      (2 * w ^ 2 * (x - τ 0) ^ 2 / ((ν + 1) * τ 1 ^ 3)) 0 := by
    have h := HasDerivAt.comp (0 : ℝ) (by simpa only [add_zero] using hw_s) hline1
    simpa [w, Function.comp_def] using h
  have hw_e' : HasDerivAt (fun t : ℝ ↦ estWeight ν (τ 0) (τ 1) (τ 2 + t) x)
      (2 * ν * w ^ 2 * s * sgn / (ν + 1)) 0 := by
    have h := HasDerivAt.comp (0 : ℝ) (by simpa only [add_zero] using hw_e) hline2
    simpa [w, s, sgn, Function.comp_def] using h
  have hev0 : ∀ᶠ t : ℝ in 𝓝 0, τ + t • coordBasis 0 ∈ estParamSpace := by
    filter_upwards with t
    exact ⟨by simpa using hτ.1, by simpa using hτ.2⟩
  have hev1 : ∀ᶠ t : ℝ in 𝓝 0, τ + t • coordBasis 1 ∈ estParamSpace := by
    filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr hτ.1)] with t (ht : -τ 1 < t)
    exact ⟨by simp; linarith, by simpa using hτ.2⟩
  have hev2 : ∀ᶠ t : ℝ in 𝓝 0, τ + t • coordBasis 2 ∈ estParamSpace := by
    filter_upwards [Ioo_mem_nhds (by linarith [hτ.2.1] : -1 - τ 2 < 0)
      (by linarith [hτ.2.2] : (0 : ℝ) < 1 - τ 2)] with t ht
    exact ⟨by simpa using hτ.1, by
      simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, coordBasis_apply, ↓reduceIte,
        smul_eq_mul, mul_one, mem_Ioo]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (0, 0)
    rw [hhess_eq 0 0]
    have hd2 : HasDerivAt (fun t : ℝ ↦ x - (τ 0 + t)) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) x).fun_sub hline0
    have hd := (hw_t'.fun_mul hd2).div_const (τ 1 ^ 2)
    have hev : (fun t : ℝ ↦ logLikScore (estParamDensity ν) (τ + t • coordBasis 0) x 0) =ᶠ[𝓝 0]
        fun t : ℝ ↦ estWeight ν (τ 0 + t) (τ 1) (τ 2) x * (x - (τ 0 + t)) / τ 1 ^ 2 := by
      filter_upwards [hev0] with t ht
      rw [(logLikScore_estParamDensity hν ht x).1]; simp
    rw [(hd.congr_of_eventuallyEq hev).deriv]; dsimp [w]
    simp only [add_zero]; field_simp [hτ.1.ne', hν1]; ring
  · -- (0, 1)
    rw [hhess_eq 0 1]
    have hd1 := hw_s'.mul_const (x - τ 0)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (τ 1 + t) ^ 2) (2 * τ 1 ^ 1 * 1) 0 := by
      simpa using hline1.fun_pow 2
    have hd := hd1.fun_div hd2 (by simpa using pow_ne_zero 2 hτ.1.ne')
    have hev : (fun t : ℝ ↦ logLikScore (estParamDensity ν) (τ + t • coordBasis 1) x 0) =ᶠ[𝓝 0]
        fun t : ℝ ↦ estWeight ν (τ 0) (τ 1 + t) (τ 2) x * (x - τ 0) / (τ 1 + t) ^ 2 := by
      filter_upwards [hev1] with t ht
      rw [(logLikScore_estParamDensity hν ht x).1]; simp
    rw [(hd.congr_of_eventuallyEq hev).deriv]; dsimp [w]
    simp only [add_zero]; field_simp [hτ.1.ne', hν1]
  · -- (0, 2)
    rw [hhess_eq 0 2]
    have hd := (hw_e'.mul_const (x - τ 0)).div_const (τ 1 ^ 2)
    have hev : (fun t : ℝ ↦ logLikScore (estParamDensity ν) (τ + t • coordBasis 2) x 0) =ᶠ[𝓝 0]
        fun t : ℝ ↦ estWeight ν (τ 0) (τ 1) (τ 2 + t) x * (x - τ 0) / τ 1 ^ 2 := by
      filter_upwards [hev2] with t ht
      rw [(logLikScore_estParamDensity hν ht x).1]; simp
    rw [(hd.congr_of_eventuallyEq hev).deriv]; dsimp [w, s, sgn]
    field_simp [hτ.1.ne', hν1]
  · -- (1, 0)
    rw [hhess_eq 1 0]
    have hd2 : HasDerivAt (fun t : ℝ ↦ (x - (τ 0 + t)) ^ 2) (2 * (x - τ 0) ^ 1 * (-1)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ x - (τ 0 + t)) (-1) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) x).fun_sub hline0
      simpa using hlin.fun_pow 2
    have hd := (hasDerivAt_const (0 : ℝ) (-1 / τ 1)).fun_add
      ((hw_t'.fun_mul hd2).div_const (τ 1 ^ 3))
    have hev : (fun t : ℝ ↦ logLikScore (estParamDensity ν) (τ + t • coordBasis 0) x 1) =ᶠ[𝓝 0]
        fun t : ℝ ↦ -1 / τ 1 +
          estWeight ν (τ 0 + t) (τ 1) (τ 2) x * (x - (τ 0 + t)) ^ 2 / τ 1 ^ 3 := by
      filter_upwards [hev0] with t ht
      rw [(logLikScore_estParamDensity hν ht x).2.1]; simp
    rw [(hd.congr_of_eventuallyEq hev).deriv]; dsimp [w]
    simp only [add_zero]; field_simp [hτ.1.ne', hν1]; ring
  · -- (1, 1)
    rw [hhess_eq 1 1]
    have hd0 : HasDerivAt (fun t : ℝ ↦ -1 / (τ 1 + t)) (1 / τ 1 ^ 2) 0 := by
      have h1_line : HasDerivAt (fun t : ℝ ↦ τ 1 + t) 1 0 := hline1
      have h := (h1_line.inv (by simpa using hτ.1.ne')).neg
      have hev0' : (fun t : ℝ ↦ -1 / (τ 1 + t)) =ᶠ[𝓝 0] -(fun t : ℝ ↦ (τ 1 + t)⁻¹) :=
        Filter.EventuallyEq.of_eq (funext fun t ↦ by dsimp; ring)
      refine (h.congr_of_eventuallyEq hev0').congr_deriv ?_
      simp only [add_zero]; field_simp [hτ.1.ne']
    have hd1 := hw_s'.mul_const ((x - τ 0) ^ 2)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (τ 1 + t) ^ 3) (3 * τ 1 ^ 2 * 1) 0 := by
      simpa using hline1.fun_pow 3
    have hd := hd0.fun_add (hd1.fun_div hd2 (by simpa using pow_ne_zero 3 hτ.1.ne'))
    have hev : (fun t : ℝ ↦ logLikScore (estParamDensity ν) (τ + t • coordBasis 1) x 1) =ᶠ[𝓝 0]
        fun t : ℝ ↦ -1 / (τ 1 + t) +
          estWeight ν (τ 0) (τ 1 + t) (τ 2) x * (x - τ 0) ^ 2 / (τ 1 + t) ^ 3 := by
      filter_upwards [hev1] with t ht
      rw [(logLikScore_estParamDensity hν ht x).2.1]; simp
    rw [(hd.congr_of_eventuallyEq hev).deriv]; dsimp [w]
    simp only [add_zero]; field_simp [hτ.1.ne', hν1]; ring
  · -- (1, 2)
    rw [hhess_eq 1 2]
    have hd := (hasDerivAt_const (0 : ℝ) (-1 / τ 1)).fun_add
      ((hw_e'.mul_const ((x - τ 0) ^ 2)).div_const (τ 1 ^ 3))
    have hev : (fun t : ℝ ↦ logLikScore (estParamDensity ν) (τ + t • coordBasis 2) x 1) =ᶠ[𝓝 0]
        fun t : ℝ ↦ -1 / τ 1 +
          estWeight ν (τ 0) (τ 1) (τ 2 + t) x * (x - τ 0) ^ 2 / τ 1 ^ 3 := by
      filter_upwards [hev2] with t ht
      rw [(logLikScore_estParamDensity hν ht x).2.1]; simp
    rw [(hd.congr_of_eventuallyEq hev).deriv]; dsimp [w, s, sgn]
    field_simp [hτ.1.ne', hν1]; ring
  · -- (2, 0)
    rw [hhess_eq 2 0]
    have hd2 : HasDerivAt (fun t : ℝ ↦ (x - (τ 0 + t)) ^ 2 * sgn)
        (2 * (x - τ 0) ^ 1 * (-1) * sgn) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ x - (τ 0 + t)) (-1) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) x).fun_sub hline0
      simpa using (hlin.fun_pow 2).mul_const sgn
    have hd := ((hw_t'.fun_mul hd2).div_const (τ 1 ^ 2 * s)).fun_neg
    have hev : (fun t : ℝ ↦ logLikScore (estParamDensity ν) (τ + t • coordBasis 0) x 2) =ᶠ[𝓝 0]
        fun t : ℝ ↦ -(estWeight ν (τ 0 + t) (τ 1) (τ 2) x * ((x - (τ 0 + t)) ^ 2 * sgn) /
          (τ 1 ^ 2 * s)) := by
      rcases (sub_ne_zero.mpr hx).lt_or_gt with hneg | hpos
      · have hopen_neg : IsOpen {t : ℝ | x - (τ 0 + t) < 0} :=
          isOpen_lt (continuous_const.sub (continuous_const.add continuous_id)) continuous_const
        filter_upwards [hev0, hopen_neg.mem_nhds (by simpa using hneg)] with t ht
            (ht' : x - (τ 0 + t) < 0)
        rw [(logLikScore_estParamDensity hν ht x).2.2]
        have h1 : Real.sign (x - (τ 0 + t)) = sgn := by
          dsimp [sgn]; rw [Real.sign_of_neg ht', Real.sign_of_neg hneg]
        have h2 : skewScaleFactor (τ 2) (x - (τ 0 + t)) = s := by
          dsimp [s]; rw [skewScaleFactor_of_neg ht', skewScaleFactor_of_neg hneg]
        simp [h1, h2, mul_assoc]
      · have hopen_pos : IsOpen {t : ℝ | 0 < x - (τ 0 + t)} :=
          isOpen_lt continuous_const (continuous_const.sub (continuous_const.add continuous_id))
        filter_upwards [hev0, hopen_pos.mem_nhds (by simpa using hpos)] with t ht
            (ht' : 0 < x - (τ 0 + t))
        rw [(logLikScore_estParamDensity hν ht x).2.2]
        have h1 : Real.sign (x - (τ 0 + t)) = sgn := by
          dsimp [sgn]; rw [Real.sign_of_pos ht', Real.sign_of_pos hpos]
        have h2 : skewScaleFactor (τ 2) (x - (τ 0 + t)) = s := by
          dsimp [s]; rw [skewScaleFactor_of_pos ht', skewScaleFactor_of_pos hpos]
        simp [h1, h2, mul_assoc]
    rw [(hd.congr_of_eventuallyEq hev).deriv]
    have hD_rel : w * (ν * s ^ 2 + ((x - τ 0) / τ 1) ^ 2) = ν + 1 := by
      dsimp [w, s]; rw [estWeight_def]; field_simp [hτ.1.ne', hs_pos.ne', hν.ne']
    have h1 : w * (ν * s ^ 2 * τ 1 ^ 2 + (x - τ 0) ^ 2) = (ν + 1) * τ 1 ^ 2 := by
      have := congrArg (· * τ 1 ^ 2) hD_rel
      field_simp [hτ.1.ne'] at this ⊢; linarith
    dsimp [w] at h1 ⊢
    simp only [add_zero]
    field_simp [hτ.1.ne', hs_pos.ne', hν1]
    have h20_calc :
        -(estWeight ν (τ 0) (τ 1) (τ 2) x * sgn *
            (estWeight ν (τ 0) (τ 1) (τ 2) x * (x - τ 0) ^ 2 - (ν + 1) * τ 1 ^ 2)) =
          estWeight ν (τ 0) (τ 1) (τ 2) x ^ 2 * sgn * ν * τ 1 ^ 2 * s ^ 2 := by
      calc
        -(estWeight ν (τ 0) (τ 1) (τ 2) x * sgn *
            (estWeight ν (τ 0) (τ 1) (τ 2) x * (x - τ 0) ^ 2 - (ν + 1) * τ 1 ^ 2))
            = sgn * estWeight ν (τ 0) (τ 1) (τ 2) x *
                ((ν + 1) * τ 1 ^ 2 - estWeight ν (τ 0) (τ 1) (τ 2) x * (x - τ 0) ^ 2) := by ring
        _ = sgn * estWeight ν (τ 0) (τ 1) (τ 2) x *
                (estWeight ν (τ 0) (τ 1) (τ 2) x * ν * s ^ 2 * τ 1 ^ 2) := by
            congr 1; linarith [h1]
        _ = estWeight ν (τ 0) (τ 1) (τ 2) x ^ 2 * sgn * ν * τ 1 ^ 2 * s ^ 2 := by ring
    linarith [h20_calc]
  · -- (2, 1)
    rw [hhess_eq 2 1]
    have hd1 := hw_s'.mul_const ((x - τ 0) ^ 2 * sgn)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (τ 1 + t) ^ 2 * s) (2 * τ 1 ^ 1 * 1 * s) 0 := by
      simpa using (hline1.fun_pow 2).mul_const s
    have hden21 : (τ 1 + 0) ^ 2 * s ≠ 0 := by
      simp only [add_zero]; exact mul_ne_zero (pow_ne_zero 2 hτ.1.ne') hs_pos.ne'
    have hd := (hd1.fun_div hd2 hden21).fun_neg
    have hev : (fun t : ℝ ↦ logLikScore (estParamDensity ν) (τ + t • coordBasis 1) x 2) =ᶠ[𝓝 0]
        fun t : ℝ ↦ -(estWeight ν (τ 0) (τ 1 + t) (τ 2) x * ((x - τ 0) ^ 2 * sgn) /
          ((τ 1 + t) ^ 2 * s)) := by
      filter_upwards [hev1] with t ht
      rw [(logLikScore_estParamDensity hν ht x).2.2]; simp [s, sgn, mul_assoc]
    rw [(hd.congr_of_eventuallyEq hev).deriv]
    have hD_rel : w * (ν * s ^ 2 + ((x - τ 0) / τ 1) ^ 2) = ν + 1 := by
      dsimp [w, s]; rw [estWeight_def]; field_simp [hτ.1.ne', hs_pos.ne', hν.ne']
    have h1 : w * (ν * s ^ 2 * τ 1 ^ 2 + (x - τ 0) ^ 2) = (ν + 1) * τ 1 ^ 2 := by
      have := congrArg (· * τ 1 ^ 2) hD_rel
      field_simp [hτ.1.ne'] at this ⊢; linarith
    dsimp [w] at h1 ⊢
    simp only [add_zero]
    field_simp [hτ.1.ne', hs_pos.ne', hν1]
    have h21_calc :
        -(estWeight ν (τ 0) (τ 1) (τ 2) x * sgn *
            (estWeight ν (τ 0) (τ 1) (τ 2) x * (x - τ 0) ^ 2 - (ν + 1) * τ 1 ^ 2)) =
          estWeight ν (τ 0) (τ 1) (τ 2) x ^ 2 * ν * τ 1 ^ 2 * sgn * s ^ 2 := by
      calc
        -(estWeight ν (τ 0) (τ 1) (τ 2) x * sgn *
            (estWeight ν (τ 0) (τ 1) (τ 2) x * (x - τ 0) ^ 2 - (ν + 1) * τ 1 ^ 2))
            = sgn * estWeight ν (τ 0) (τ 1) (τ 2) x *
                ((ν + 1) * τ 1 ^ 2 - estWeight ν (τ 0) (τ 1) (τ 2) x * (x - τ 0) ^ 2) := by ring
        _ = sgn * estWeight ν (τ 0) (τ 1) (τ 2) x *
                (estWeight ν (τ 0) (τ 1) (τ 2) x * ν * s ^ 2 * τ 1 ^ 2) := by
            congr 1; linarith [h1]
        _ = estWeight ν (τ 0) (τ 1) (τ 2) x ^ 2 * ν * τ 1 ^ 2 * sgn * s ^ 2 := by ring
    linarith [h21_calc]
  · -- (2, 2)
    rw [hhess_eq 2 2]
    have hd1 := hw_e'.mul_const ((x - τ 0) ^ 2 * sgn)
    have hs_line : HasDerivAt (fun t : ℝ ↦ 1 - sgn * (τ 2 + t)) (-sgn) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hline2.const_mul sgn)
      exact h.congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t : ℝ ↦ τ 1 ^ 2 * (1 - sgn * (τ 2 + t))) (τ 1 ^ 2 * (-sgn)) 0 :=
      hs_line.const_mul (τ 1 ^ 2)
    have hs_eq : 1 - sgn * τ 2 = s := by dsimp [s, sgn]; rw [skewScaleFactor_def]
    have hden22 : τ 1 ^ 2 * (1 - sgn * (τ 2 + 0)) ≠ 0 := by
      rw [add_zero, hs_eq]; exact mul_ne_zero (pow_ne_zero 2 hτ.1.ne') hs_pos.ne'
    have hd := (hd1.fun_div hd2 hden22).fun_neg
    have hev : (fun t : ℝ ↦ logLikScore (estParamDensity ν) (τ + t • coordBasis 2) x 2) =ᶠ[𝓝 0]
        fun t : ℝ ↦ -(estWeight ν (τ 0) (τ 1) (τ 2 + t) x * ((x - τ 0) ^ 2 * sgn) /
          (τ 1 ^ 2 * (1 - sgn * (τ 2 + t)))) := by
      filter_upwards [hev2] with t ht
      rw [(logLikScore_estParamDensity hν ht x).2.2]
      simp [sgn, skewScaleFactor_def, mul_assoc]
    rw [(hd.congr_of_eventuallyEq hev).deriv]; dsimp [w]
    simp only [add_zero]; rw [hs_eq]
    field_simp [hτ.1.ne', hs_pos.ne', hν1]
    ring


/-- Normalized quadratic denominator
$1 + (x - \theta)^2 / (\nu (1 - \mathrm{sign}(x - \theta)\varepsilon)^2 \sigma^2)$ appearing in the
density and weight of $\mathrm{ESt}(x; \theta, \sigma, \varepsilon, \nu)$. -/
def estQuadForm (θ σ ε ν x : ℝ) : ℝ :=
  1 + (x - θ) ^ 2 / (ν * skewScaleFactor ε (x - θ) ^ 2 * σ ^ 2)

/-- Unfolding identity for `estQuadForm`. -/
lemma estQuadForm_def (θ σ ε ν x : ℝ) :
    estQuadForm θ σ ε ν x = 1 + (x - θ) ^ 2 / (ν * skewScaleFactor ε (x - θ) ^ 2 * σ ^ 2) :=
  rfl

/-- Strict positivity of `estQuadForm` on the valid parameter domain. -/
lemma estQuadForm_pos {θ σ ε ν : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hν : 0 < ν) (x : ℝ) : 0 < estQuadForm θ σ ε ν x := by
  have hs := skewScaleFactor_pos hε (x - θ)
  dsimp [estQuadForm]; positivity

/-- Expresses `estWeight` as `((ν + 1) / (ν * skewScaleFactor ε (x - θ) ^ 2)) * estQuadForm⁻¹`. -/
lemma estWeight_eq_div_estQuadForm {θ σ ε ν : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hν : 0 < ν) (x : ℝ) :
    estWeight ν θ σ ε x =
      ((ν + 1) / (ν * skewScaleFactor ε (x - θ) ^ 2)) * estQuadForm θ σ ε ν x ^ (-1 : ℤ) := by
  have hs := skewScaleFactor_pos hε (x - θ)
  have hq := estQuadForm_pos (θ := θ) hσ hε hν x
  rw [estWeight_def, estQuadForm, _root_.zpow_neg_one]
  field_simp [hν.ne', hs.ne', hσ.ne', hq.ne']

private lemma est_halfLine_kernel {σ ν : ℝ} (hσ : 0 < σ) (hν : 0 < ν)
    (s : ℝ) (hs : 0 < s) (r k : ℕ) (m_s : ℤ) (hrk : (r : ℝ) < ν + 2 * (k : ℝ)) :
    let C := estNormalizingConst ν / σ
    IntegrableOn (fun y : ℝ ↦ C * (y ^ r / s ^ ((r : ℤ) + m_s) *
      (1 + y ^ 2 / (ν * s ^ 2 * σ ^ 2)) ^ (-((ν + 1) / 2 + (k : ℝ))))) (Ioi 0) ∧
    (∫ y in Ioi (0 : ℝ), C * (y ^ r / s ^ ((r : ℤ) + m_s) *
      (1 + y ^ 2 / (ν * s ^ 2 * σ ^ 2)) ^ (-((ν + 1) / 2 + (k : ℝ))))) =
      estNormalizingConst ν * ν ^ (((r : ℝ) + 1) / 2) * σ ^ r *
        ProbabilityTheory.beta (((r : ℝ) + 1) / 2) ((ν - (r : ℝ)) / 2 + k) / 2 *
        s ^ (1 - m_s) := by
  intro C
  let u : ℝ := (ν * s ^ 2 * σ ^ 2)⁻¹
  have hu : 0 < u := by dsimp [u]; positivity
  have hr : (-1 : ℝ) < (r : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hrm : ((r : ℝ) + 1) / 2 < (ν + 1) / 2 + (k : ℝ) := by linarith
  let c0 : ℝ := C / s ^ ((r : ℤ) + m_s)
  have hint0 := (integrableOn_rpow_mul_one_add_mul_rpow_Ioi hu two_pos hr hrm).const_mul c0
  have hcongr : EqOn
      (fun y : ℝ ↦ c0 * (y ^ (r : ℝ) * (1 + u * y ^ (2 : ℝ)) ^ (-((ν + 1) / 2 + (k : ℝ)))))
      (fun y : ℝ ↦ C * (y ^ r / s ^ ((r : ℤ) + m_s) *
        (1 + y ^ 2 / (ν * s ^ 2 * σ ^ 2)) ^ (-((ν + 1) / 2 + (k : ℝ))))) (Ioi 0) := by
    intro y _
    dsimp [c0, u]
    rw [Real.rpow_natCast, Real.rpow_two, div_eq_inv_mul (y ^ 2)]
    ring
  refine ⟨IntegrableOn.congr_fun hint0 hcongr measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_rpow_mul_one_add_mul_rpow_Ioi hu two_pos hr hrm]
  have hsub : (ν + 1) / 2 + (k : ℝ) - ((r : ℝ) + 1) / 2 = (ν - (r : ℝ)) / 2 + k := by ring
  have hbase_pos : 0 < ν * s ^ 2 * σ ^ 2 := by positivity
  have hu_pow : u ^ (((r : ℝ) + 1) / 2) =
      (ν * s ^ 2 * σ ^ 2) ^ (-(((r : ℝ) + 1) / 2)) := by
    dsimp [u]; rw [Real.inv_rpow hbase_pos.le, ← Real.rpow_neg hbase_pos.le]
  have hu_inv : (u ^ (((r : ℝ) + 1) / 2))⁻¹ =
      ν ^ (((r : ℝ) + 1) / 2) * s ^ ((r : ℝ) + 1) * σ ^ ((r : ℝ) + 1) := by
    rw [hu_pow, Real.rpow_neg hbase_pos.le, inv_inv,
      Real.mul_rpow (by positivity) (sq_nonneg σ),
      Real.mul_rpow hν.le (sq_nonneg s),
      ← Real.rpow_two s, ← Real.rpow_two σ,
      ← Real.rpow_mul hs.le, ← Real.rpow_mul hσ.le]
    have e2 : (2 : ℝ) * (((r : ℝ) + 1) / 2) = (r : ℝ) + 1 := by ring
    rw [e2]
  have hspow : s ^ ((r : ℝ) + 1) / s ^ ((r : ℤ) + m_s) = s ^ (1 - m_s) := by
    have h1 : s ^ ((r : ℝ) + 1) = s ^ ((r : ℤ) + 1) := by
      rw [← Int.cast_natCast r, ← Int.cast_one, ← Int.cast_add, Real.rpow_intCast]
    rw [h1, ← zpow_sub₀ hs.ne']
    congr 1; ring
  have hσpow : σ ^ ((r : ℝ) + 1) / σ = σ ^ r := by
    rw [Real.rpow_add_one hσ.ne', Real.rpow_natCast, mul_div_cancel_right₀ _ hσ.ne']
  rw [hsub]
  dsimp [c0, C]
  rw [div_eq_mul_inv (ProbabilityTheory.beta _ _), mul_inv, hu_inv]
  have hs_ne : s ^ ((r : ℤ) + m_s) ≠ 0 := zpow_ne_zero _ hs.ne'
  calc
    estNormalizingConst ν / σ / s ^ ((r : ℤ) + m_s) *
        (ProbabilityTheory.beta (((r : ℝ) + 1) / 2) ((ν - (r : ℝ)) / 2 + k) *
          ((2 : ℝ)⁻¹ * (ν ^ (((r : ℝ) + 1) / 2) * s ^ ((r : ℝ) + 1) * σ ^ ((r : ℝ) + 1))))
        = estNormalizingConst ν * ν ^ (((r : ℝ) + 1) / 2) * (σ ^ ((r : ℝ) + 1) / σ) *
            ProbabilityTheory.beta (((r : ℝ) + 1) / 2) ((ν - (r : ℝ)) / 2 + k) / 2 *
            (s ^ ((r : ℝ) + 1) / s ^ ((r : ℤ) + m_s)) := by
          field_simp [hσ.ne', hs_ne]
    _ = _ := by rw [hσpow, hspow]

lemma integrable_and_integral_est_kernel {θ σ ε ν : ℝ} (hσ : 0 < σ)
    (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) (r k p : ℕ) (m_s : ℤ)
    (hrk : (r : ℝ) < ν + 2 * (k : ℝ)) :
    Integrable (fun x ↦ estPDFReal θ σ ε ν x *
      (|x - θ| ^ r * Real.sign (x - θ) ^ p /
        skewScaleFactor ε (x - θ) ^ ((r : ℤ) + m_s) *
        estQuadForm θ σ ε ν x ^ (-(k : ℤ)))) ∧
    ∫ x, estPDFReal θ σ ε ν x *
      (|x - θ| ^ r * Real.sign (x - θ) ^ p /
        skewScaleFactor ε (x - θ) ^ ((r : ℤ) + m_s) *
        estQuadForm θ σ ε ν x ^ (-(k : ℤ))) =
      estNormalizingConst ν * ν ^ (((r : ℝ) + 1) / 2) * σ ^ r *
        ProbabilityTheory.beta (((r : ℝ) + 1) / 2) ((ν - (r : ℝ)) / 2 + k) / 2 *
        ((1 - ε) ^ (1 - m_s) + (-1 : ℝ) ^ p * (1 + ε) ^ (1 - m_s)) := by
  have h1 : 0 < 1 + ε := by linarith [hε.1]
  have h2 : 0 < 1 - ε := by linarith [hε.2]
  obtain ⟨hint_neg, hval_neg⟩ := est_halfLine_kernel hσ hν (1 + ε) h1 r k m_s hrk
  obtain ⟨hint_pos, hval_pos⟩ := est_halfLine_kernel hσ hν (1 - ε) h2 r k m_s hrk
  let f : ℝ → ℝ := fun x ↦ estPDFReal θ σ ε ν x *
    (|x - θ| ^ r * Real.sign (x - θ) ^ p /
      skewScaleFactor ε (x - θ) ^ ((r : ℤ) + m_s) * estQuadForm θ σ ε ν x ^ (-(k : ℤ)))
  let C := estNormalizingConst ν / σ
  have hpow_merge (q : ℝ) (hq : 0 < q) :
      q ^ (-((ν + 1) / 2)) * q ^ (-(k : ℤ)) = q ^ (-((ν + 1) / 2 + (k : ℝ))) := by
    rw [← Real.rpow_intCast q (-(k : ℤ)), ← Real.rpow_add hq]
    congr 1; push_cast; ring
  have hcongr_neg : EqOn (fun y ↦ f (θ - y))
      (fun y ↦ (-1 : ℝ) ^ p * (C * (y ^ r / (1 + ε) ^ ((r : ℤ) + m_s) *
        (1 + y ^ 2 / (ν * (1 + ε) ^ 2 * σ ^ 2)) ^ (-((ν + 1) / 2 + (k : ℝ)))))) (Ioi 0) := by
    intro y (hy : 0 < y)
    dsimp [f, C, estQuadForm]
    rw [estPDFReal_of_valid hσ hε hν, estNormalizingConst_def, show θ - y - θ = -y by ring,
      abs_neg, abs_of_pos hy, neg_sq, skewScaleFactor_of_neg (neg_lt_zero.mpr hy),
      Real.sign_of_neg (neg_lt_zero.mpr hy)]
    have hq : 0 < 1 + y ^ 2 / (ν * (1 + ε) ^ 2 * σ ^ 2) := by positivity
    calc
      Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * σ * Real.Gamma (ν / 2)) *
          (1 + y ^ 2 / (ν * (1 + ε) ^ 2 * σ ^ 2)) ^ (-((ν + 1) / 2)) *
          (y ^ r * (-1) ^ p / (1 + ε) ^ ((r : ℤ) + m_s) *
            (1 + y ^ 2 / (ν * (1 + ε) ^ 2 * σ ^ 2)) ^ (-(k : ℤ)))
          = (-1 : ℝ) ^ p * (Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * Real.Gamma (ν / 2)) / σ *
              (y ^ r / (1 + ε) ^ ((r : ℤ) + m_s) *
                ((1 + y ^ 2 / (ν * (1 + ε) ^ 2 * σ ^ 2)) ^ (-((ν + 1) / 2)) *
                  (1 + y ^ 2 / (ν * (1 + ε) ^ 2 * σ ^ 2)) ^ (-(k : ℤ))))) := by ring
      _ = _ := by rw [hpow_merge _ hq]
  have hcongr_pos : EqOn (fun y ↦ f (θ + y))
      (fun y ↦ C * (y ^ r / (1 - ε) ^ ((r : ℤ) + m_s) *
        (1 + y ^ 2 / (ν * (1 - ε) ^ 2 * σ ^ 2)) ^ (-((ν + 1) / 2 + (k : ℝ))))) (Ioi 0) := by
    intro y (hy : 0 < y)
    dsimp [f, C, estQuadForm]
    rw [estPDFReal_of_valid hσ hε hν, estNormalizingConst_def, show θ + y - θ = y by ring,
      abs_of_pos hy, skewScaleFactor_of_pos hy, Real.sign_of_pos hy, one_pow, mul_one]
    have hq : 0 < 1 + y ^ 2 / (ν * (1 - ε) ^ 2 * σ ^ 2) := by positivity
    calc
      Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * σ * Real.Gamma (ν / 2)) *
          (1 + y ^ 2 / (ν * (1 - ε) ^ 2 * σ ^ 2)) ^ (-((ν + 1) / 2)) *
          (y ^ r / (1 - ε) ^ ((r : ℤ) + m_s) *
            (1 + y ^ 2 / (ν * (1 - ε) ^ 2 * σ ^ 2)) ^ (-(k : ℤ)))
          = Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * Real.Gamma (ν / 2)) / σ *
              (y ^ r / (1 - ε) ^ ((r : ℤ) + m_s) *
                ((1 + y ^ 2 / (ν * (1 - ε) ^ 2 * σ ^ 2)) ^ (-((ν + 1) / 2)) *
                  (1 + y ^ 2 / (ν * (1 - ε) ^ 2 * σ ^ 2)) ^ (-(k : ℤ)))) := by ring
      _ = _ := by rw [hpow_merge _ hq]
  have hneg' : IntegrableOn (fun y ↦ f (θ - y)) (Ioi 0) :=
    IntegrableOn.congr_fun (hint_neg.const_mul ((-1 : ℝ) ^ p))
      (fun y hy ↦ (hcongr_neg hy).symm) measurableSet_Ioi
  have hpos' : IntegrableOn (fun y ↦ f (θ + y)) (Ioi 0) :=
    IntegrableOn.congr_fun hint_pos (fun y hy ↦ (hcongr_pos hy).symm) measurableSet_Ioi
  obtain ⟨hf_int, hf_eq⟩ := integrable_and_integral_eq_add_Ioi θ hneg' hpos'
  refine ⟨hf_int, ?_⟩
  rw [hf_eq, setIntegral_congr_fun measurableSet_Ioi hcongr_neg,
    setIntegral_congr_fun measurableSet_Ioi hcongr_pos, integral_const_mul, hval_neg, hval_pos]
  ring


/-! ### 5. Seam Regularity (`IsSeamRegularFamily`) and Theorem 4.1 Instantiation for ESt -/

lemma rpow_div_one_add_sq_div_le {ν u : ℝ} (hν : 0 < ν) (hu : 0 ≤ u)
    {m k : ℕ} (hmk : m ≤ 2 * k) :
    u ^ m / (1 + u ^ 2 / ν) ^ k ≤ max 1 (ν ^ k) := by
  have hq : 1 ≤ 1 + u ^ 2 / ν := by linarith [div_nonneg (sq_nonneg u) hν.le]
  rcases le_or_gt u 1 with hu1 | hu1
  · exact (div_le_one_of_le₀ ((pow_le_one₀ hu hu1).trans (one_le_pow₀ hq)) (by positivity)).trans
      (le_max_left _ _)
  · have hm2k : u ^ m ≤ u ^ (2 * k) := pow_le_pow_right₀ hu1.le hmk
    have h2k : u ^ (2 * k) ≤ ν ^ k * (1 + u ^ 2 / ν) ^ k := by
      rw [pow_mul, ← mul_pow]
      refine pow_le_pow_left₀ (sq_nonneg u) ?_ k
      have hu2 : u ^ 2 = ν * (u ^ 2 / ν) := by field_simp [hν.ne']
      nlinarith
    calc
      u ^ m / (1 + u ^ 2 / ν) ^ k
          ≤ (ν ^ k * (1 + u ^ 2 / ν) ^ k) / (1 + u ^ 2 / ν) ^ k :=
        div_le_div_of_nonneg_right (hm2k.trans h2k) (by positivity)
      _ = ν ^ k := mul_div_cancel_right₀ _ (by positivity)
      _ ≤ max 1 (ν ^ k) := le_max_right _ _

lemma partialDeriv₃_congr_of_eqOn {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    {g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ} (heq : EqOn g₁ g₂ U) (j k l : Fin 3)
    {τ : EuclideanSpace ℝ (Fin 3)} (hτ : τ ∈ U) :
    partialDeriv₃ g₁ j k l τ = partialDeriv₃ g₂ j k l τ := by
  have hev2 : partialDeriv₂ g₁ j k =ᶠ[𝓝 τ] partialDeriv₂ g₂ j k := by
    filter_upwards [hU.mem_nhds hτ] with z hz
    have hev1 : partialDeriv₁ g₁ j =ᶠ[𝓝 z] partialDeriv₁ g₂ j := by
      filter_upwards [hU.mem_nhds hz] with w hw
      have hev0 : g₁ =ᶠ[𝓝 w] g₂ := Filter.eventuallyEq_of_mem (hU.mem_nhds hw) heq
      rw [partialDeriv₁_apply, partialDeriv₁_apply, hev0.fderiv_eq]
    rw [partialDeriv₂_apply, partialDeriv₂_apply, hev1.fderiv_eq]
  rw [partialDeriv₃_apply, partialDeriv₃_apply, hev2.fderiv_eq]

lemma partialDeriv₃_log_of_pos {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    {Q : EuclideanSpace ℝ (Fin 3) → ℝ} (hQ : ContDiffOn ℝ 3 Q U) (hQpos : ∀ z ∈ U, 0 < Q z)
    (j k l : Fin 3) {τ : EuclideanSpace ℝ (Fin 3)} (hτ : τ ∈ U) :
    partialDeriv₃ (fun z ↦ Real.log (Q z)) j k l τ =
      partialDeriv₃ Q j k l τ / Q τ -
        (partialDeriv₂ Q j k τ * partialDeriv₁ Q l τ +
          partialDeriv₂ Q j l τ * partialDeriv₁ Q k τ +
          partialDeriv₁ Q j τ * partialDeriv₂ Q k l τ) / Q τ ^ 2 +
        2 * (partialDeriv₁ Q j τ * partialDeriv₁ Q k τ * partialDeriv₁ Q l τ) / Q τ ^ 3 := by
  have hQ1 : ContDiffOn ℝ 2 (partialDeriv₁ Q j) U :=
    (ContinuousLinearMap.apply ℝ ℝ (coordBasis j)).contDiff.comp_contDiffOn
      (hQ.fderiv_of_isOpen hU (by norm_num))
  have hQ1k : ContDiffOn ℝ 2 (partialDeriv₁ Q k) U :=
    (ContinuousLinearMap.apply ℝ ℝ (coordBasis k)).contDiff.comp_contDiffOn
      (hQ.fderiv_of_isOpen hU (by norm_num))
  have hQ2 : ContDiffOn ℝ 1 (partialDeriv₂ Q j k) U :=
    (ContinuousLinearMap.apply ℝ ℝ (coordBasis k)).contDiff.comp_contDiffOn
      (hQ1.fderiv_of_isOpen hU (by norm_num))
  have hp1_eq : ∀ z ∈ U,
      partialDeriv₁ (fun w ↦ Real.log (Q w)) j z = partialDeriv₁ Q j z / Q z := by
    intro z hz
    have hd := ((hQ.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
    have hlog := (hd.log (hQpos z hz).ne').fderiv
    simp [partialDeriv₁_apply, hlog, div_eq_inv_mul]
  have hp2_eq : ∀ z ∈ U, partialDeriv₂ (fun w ↦ Real.log (Q w)) j k z =
      partialDeriv₂ Q j k z / Q z - (partialDeriv₁ Q j z * partialDeriv₁ Q k z) / Q z ^ 2 := by
    intro z hz
    have hev1 : partialDeriv₁ (fun w ↦ Real.log (Q w)) j =ᶠ[𝓝 z]
        fun w ↦ partialDeriv₁ Q j w * (Q w)⁻¹ :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hz) fun w hw ↦ by
        rw [hp1_eq w hw, div_eq_mul_inv]
    have hd1 : HasFDerivAt (partialDeriv₁ Q j) (fderiv ℝ (partialDeriv₁ Q j) z) z :=
      ((hQ1.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
    have hd0 : HasFDerivAt Q (fderiv ℝ Q z) z :=
      ((hQ.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
    have hinv0 := (hasFDerivAt_inv (hQpos z hz).ne').comp z hd0
    have hmul : fderiv ℝ (fun w ↦ partialDeriv₁ Q j w * (Q w)⁻¹) z =
        partialDeriv₁ Q j z • (ContinuousLinearMap.toSpanSingleton ℝ (-(Q z ^ 2)⁻¹) ∘SL
          fderiv ℝ Q z) + (Q z)⁻¹ • fderiv ℝ (partialDeriv₁ Q j) z :=
      (hd1.mul hinv0).fderiv
    rw [partialDeriv₂_apply, hev1.fderiv_eq, hmul]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, ← partialDeriv₁_apply]
    change partialDeriv₁ Q j z * (partialDeriv₁ Q k z * -(Q z ^ 2)⁻¹) +
        (Q z)⁻¹ * partialDeriv₁ (partialDeriv₁ Q j) k z =
      partialDeriv₂ Q j k z / Q z - partialDeriv₁ Q j z * partialDeriv₁ Q k z / Q z ^ 2
    have hp12 : partialDeriv₁ (partialDeriv₁ Q j) k z = partialDeriv₂ Q j k z := rfl
    rw [hp12]
    have hQz : Q z ≠ 0 := (hQpos z hz).ne'
    field_simp [hQz]; ring
  have hev2 : partialDeriv₂ (fun w ↦ Real.log (Q w)) j k =ᶠ[𝓝 τ]
      fun z ↦ partialDeriv₂ Q j k z * (Q z)⁻¹ -
        (partialDeriv₁ Q j z * partialDeriv₁ Q k z) * (Q z ^ 2)⁻¹ :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hτ) fun z hz ↦ by
      rw [hp2_eq z hz, div_eq_mul_inv, div_eq_mul_inv]
  have hd2 : HasFDerivAt (partialDeriv₂ Q j k) (fderiv ℝ (partialDeriv₂ Q j k) τ) τ :=
    ((hQ2.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hτ)).hasFDerivAt
  have hd1j : HasFDerivAt (partialDeriv₁ Q j) (fderiv ℝ (partialDeriv₁ Q j) τ) τ :=
    ((hQ1.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hτ)).hasFDerivAt
  have hd1k : HasFDerivAt (partialDeriv₁ Q k) (fderiv ℝ (partialDeriv₁ Q k) τ) τ :=
    ((hQ1k.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hτ)).hasFDerivAt
  have hd0 : HasFDerivAt Q (fderiv ℝ Q τ) τ :=
    ((hQ.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hτ)).hasFDerivAt
  have hinv0 := (hasFDerivAt_inv (hQpos τ hτ).ne').comp τ hd0
  have hinv2 := (hasFDerivAt_inv (pow_ne_zero 2 (hQpos τ hτ).ne')).comp τ (hd0.pow 2)
  have hterm1 := hd2.mul hinv0
  have hterm2 := (hd1j.mul hd1k).mul hinv2
  have hsub : fderiv ℝ (fun z ↦ partialDeriv₂ Q j k z * (Q z)⁻¹ -
      partialDeriv₁ Q j z * partialDeriv₁ Q k z * (Q z ^ 2)⁻¹) τ = _ :=
    (hterm1.sub hterm2).fderiv
  rw [partialDeriv₃_apply, hev2.fderiv_eq, hsub]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, Pi.mul_apply, Function.comp_apply,
    smul_eq_mul, ← partialDeriv₁_apply]
  change (partialDeriv₂ Q j k τ * (partialDeriv₁ Q l τ * -(Q τ ^ 2)⁻¹) +
      (Q τ)⁻¹ * partialDeriv₁ (partialDeriv₂ Q j k) l τ) -
    ((partialDeriv₁ Q j τ * partialDeriv₁ Q k τ) *
        ((2 • Q τ ^ (2 - 1) * partialDeriv₁ Q l τ) * -((Q τ ^ 2) ^ 2)⁻¹) +
      (Q τ ^ 2)⁻¹ * (partialDeriv₁ Q j τ * partialDeriv₁ (partialDeriv₁ Q k) l τ +
        partialDeriv₁ Q k τ * partialDeriv₁ (partialDeriv₁ Q j) l τ)) = _
  have hp12_k : partialDeriv₁ (partialDeriv₁ Q k) l τ = partialDeriv₂ Q k l τ := rfl
  have hp12_j : partialDeriv₁ (partialDeriv₁ Q j) l τ = partialDeriv₂ Q j l τ := rfl
  have hp13 : partialDeriv₁ (partialDeriv₂ Q j k) l τ = partialDeriv₃ Q j k l τ := rfl
  rw [hp12_k, hp12_j, hp13]
  have hQτ : Q τ ≠ 0 := (hQpos τ hτ).ne'
  field_simp [hQτ]; ring

lemma partialDeriv₃_mul_left_sq {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (x : ℝ) {H : EuclideanSpace ℝ (Fin 3) → ℝ} (hH : ContDiffOn ℝ 3 H U) (j k l : Fin 3)
    {τ : EuclideanSpace ℝ (Fin 3)} (hτ : τ ∈ U) :
    let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ (x - z 0) ^ 2
    partialDeriv₃ (fun z ↦ ψ z * H z) j k l τ =
      partialDeriv₂ ψ j k τ * partialDeriv₁ H l τ +
        partialDeriv₂ ψ j l τ * partialDeriv₁ H k τ +
        partialDeriv₁ ψ j τ * partialDeriv₂ H k l τ +
        partialDeriv₂ ψ k l τ * partialDeriv₁ H j τ +
        partialDeriv₁ ψ k τ * partialDeriv₂ H j l τ +
        partialDeriv₁ ψ l τ * partialDeriv₂ H j k τ +
        ψ τ * partialDeriv₃ H j k l τ := by
  intro ψ
  have hψ : ContDiffOn ℝ 3 ψ U :=
    ((contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).pow 2).contDiffOn
  have hp1_ψ (m : Fin 3) (z : EuclideanSpace ℝ (Fin 3)) :
      partialDeriv₁ ψ m z = if m = 0 then -2 * (x - z 0) else 0 := by
    have hd : HasFDerivAt ψ
        ((-2 * (x - z 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) z := by
      have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ x - w 0)
          (-EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_sub x
      refine (h0.pow 2).congr_fderiv ?_
      ext v; simp
    rw [partialDeriv₁_apply, hd.fderiv]; fin_cases m <;> simp
  have hp2_ψ (m n : Fin 3) (z : EuclideanSpace ℝ (Fin 3)) :
      partialDeriv₂ ψ m n z = if m = 0 ∧ n = 0 then 2 else 0 := by
    by_cases hm : m = 0
    · subst hm
      have hp1_fn : partialDeriv₁ ψ 0 = fun w ↦ -2 * (x - w 0) :=
        funext fun w ↦ by simpa using hp1_ψ 0 w
      have hd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ -2 * (x - w 0))
          ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) z := by
        have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ x - w 0)
            (-EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) z :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_sub x
        refine (h0.const_mul (-2 : ℝ)).congr_fderiv ?_
        ext v; simp
      rw [partialDeriv₂_apply, hp1_fn, hd.fderiv]; fin_cases n <;> simp
    · have hp1_fn : partialDeriv₁ ψ m = fun _ ↦ (0 : ℝ) :=
        funext fun w ↦ by rw [hp1_ψ m w]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hm
      rw [partialDeriv₂_apply, hp1_fn, fderiv_const_apply]; simp [hm]
  have hp3_ψ (z : EuclideanSpace ℝ (Fin 3)) : partialDeriv₃ ψ j k l z = 0 := by
    have hp2_fn : partialDeriv₂ ψ j k = fun _ ↦ if j = 0 ∧ k = 0 then (2 : ℝ) else 0 :=
      funext (hp2_ψ j k)
    rw [partialDeriv₃_apply, hp2_fn, fderiv_const_apply, zero_apply]
  have hp1_prod {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℝ} (hf₁ : ContDiffOn ℝ 1 f₁ U)
      (hf₂ : ContDiffOn ℝ 1 f₂ U) (m : Fin 3) {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ U) :
      partialDeriv₁ (fun w ↦ f₁ w * f₂ w) m z =
        partialDeriv₁ f₁ m z * f₂ z + f₁ z * partialDeriv₁ f₂ m z := by
    have h1 := ((hf₁.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
    have h2 := ((hf₂.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
    have hm : HasFDerivAt (fun w ↦ f₁ w * f₂ w)
        (f₁ z • fderiv ℝ f₂ z + f₂ z • fderiv ℝ f₁ z) z := h1.mul h2
    rw [partialDeriv₁_apply, hm.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, ← partialDeriv₁_apply]
    ring
  have hψ1 (m : Fin 3) : ContDiffOn ℝ 2 (partialDeriv₁ ψ m) U :=
    (ContinuousLinearMap.apply ℝ ℝ (coordBasis m)).contDiff.comp_contDiffOn
      (hψ.fderiv_of_isOpen hU (by norm_num))
  have hH1 (m : Fin 3) : ContDiffOn ℝ 2 (partialDeriv₁ H m) U :=
    (ContinuousLinearMap.apply ℝ ℝ (coordBasis m)).contDiff.comp_contDiffOn
      (hH.fderiv_of_isOpen hU (by norm_num))
  have hψ2 (m n : Fin 3) : ContDiffOn ℝ 1 (partialDeriv₂ ψ m n) U :=
    (ContinuousLinearMap.apply ℝ ℝ (coordBasis n)).contDiff.comp_contDiffOn
      ((hψ1 m).fderiv_of_isOpen hU (by norm_num))
  have hH2 (m n : Fin 3) : ContDiffOn ℝ 1 (partialDeriv₂ H m n) U :=
    (ContinuousLinearMap.apply ℝ ℝ (coordBasis n)).contDiff.comp_contDiffOn
      ((hH1 m).fderiv_of_isOpen hU (by norm_num))
  have hp2_prod {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℝ} (hf₁ : ContDiffOn ℝ 2 f₁ U)
      (hf₂ : ContDiffOn ℝ 2 f₂ U) (m n : Fin 3) {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ U) :
      partialDeriv₂ (fun w ↦ f₁ w * f₂ w) m n z =
        partialDeriv₂ f₁ m n z * f₂ z + partialDeriv₁ f₁ m z * partialDeriv₁ f₂ n z +
        partialDeriv₁ f₁ n z * partialDeriv₁ f₂ m z + f₁ z * partialDeriv₂ f₂ m n z := by
    have h1a : ContDiffOn ℝ 1 (partialDeriv₁ f₁ m) U :=
      (ContinuousLinearMap.apply ℝ ℝ (coordBasis m)).contDiff.comp_contDiffOn
        (hf₁.fderiv_of_isOpen hU (by norm_num))
    have h2a : ContDiffOn ℝ 1 (partialDeriv₁ f₂ m) U :=
      (ContinuousLinearMap.apply ℝ ℝ (coordBasis m)).contDiff.comp_contDiffOn
        (hf₂.fderiv_of_isOpen hU (by norm_num))
    have hev : partialDeriv₁ (fun w ↦ f₁ w * f₂ w) m =ᶠ[𝓝 z]
        fun w ↦ partialDeriv₁ f₁ m w * f₂ w + f₁ w * partialDeriv₁ f₂ m w :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hz) fun w hw ↦
        hp1_prod (hf₁.of_le (by norm_num)) (hf₂.of_le (by norm_num)) m hw
    have ha := ((h1a.mul (hf₂.of_le (by norm_num))).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hz) |>.hasFDerivAt
    have hb := (((hf₁.of_le (by norm_num)).mul h2a).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hz) |>.hasFDerivAt
    have hab : HasFDerivAt (fun w ↦ partialDeriv₁ f₁ m w * f₂ w + f₁ w * partialDeriv₁ f₂ m w)
        (fderiv ℝ (fun x ↦ partialDeriv₁ f₁ m x * f₂ x) z +
          fderiv ℝ (fun x ↦ f₁ x * partialDeriv₁ f₂ m x) z) z := ha.add hb
    rw [partialDeriv₂_apply, hev.fderiv_eq, hab.fderiv]
    simp only [add_apply, ← partialDeriv₁_apply]
    rw [hp1_prod h1a (hf₂.of_le (by norm_num)) n hz,
      hp1_prod (hf₁.of_le (by norm_num)) h2a n hz]
    change partialDeriv₂ f₁ m n z * f₂ z + partialDeriv₁ f₁ m z * partialDeriv₁ f₂ n z +
      (partialDeriv₁ f₁ n z * partialDeriv₁ f₂ m z + f₁ z * partialDeriv₂ f₂ m n z) = _
    ring
  have hev2 : partialDeriv₂ (fun w ↦ ψ w * H w) j k =ᶠ[𝓝 τ]
      fun z ↦ partialDeriv₂ ψ j k z * H z + partialDeriv₁ ψ j z * partialDeriv₁ H k z +
        partialDeriv₁ ψ k z * partialDeriv₁ H j z + ψ z * partialDeriv₂ H j k z :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hτ) fun z hz ↦
      hp2_prod (hψ.of_le (by norm_num)) (hH.of_le (by norm_num)) j k hz
  have h1 := ((hψ2 j k).mul (hH.of_le (by norm_num))).differentiableOn one_ne_zero
    |>.differentiableAt (hU.mem_nhds hτ) |>.hasFDerivAt
  have h2 := ((hψ1 j).mul (hH1 k)).differentiableOn two_ne_zero |>.differentiableAt
    (hU.mem_nhds hτ) |>.hasFDerivAt
  have h3 := ((hψ1 k).mul (hH1 j)).differentiableOn two_ne_zero |>.differentiableAt
    (hU.mem_nhds hτ) |>.hasFDerivAt
  have h4 := ((hψ.of_le (by norm_num)).mul (hH2 j k)).differentiableOn one_ne_zero
    |>.differentiableAt (hU.mem_nhds hτ) |>.hasFDerivAt
  have h1234 : HasFDerivAt
      (fun z ↦ partialDeriv₂ ψ j k z * H z + partialDeriv₁ ψ j z * partialDeriv₁ H k z +
        partialDeriv₁ ψ k z * partialDeriv₁ H j z + ψ z * partialDeriv₂ H j k z)
      (((fderiv ℝ (fun z ↦ partialDeriv₂ ψ j k z * H z) τ +
          fderiv ℝ (fun z ↦ partialDeriv₁ ψ j z * partialDeriv₁ H k z) τ) +
          fderiv ℝ (fun z ↦ partialDeriv₁ ψ k z * partialDeriv₁ H j z) τ) +
          fderiv ℝ (fun z ↦ ψ z * partialDeriv₂ H j k z) τ) τ :=
    ((h1.add h2).add h3).add h4
  rw [partialDeriv₃_apply, hev2.fderiv_eq, h1234.fderiv]
  simp only [add_apply, ← partialDeriv₁_apply]
  rw [hp1_prod (hψ2 j k) (hH.of_le (by norm_num)) l hτ,
    hp1_prod ((hψ1 j).of_le (by norm_num)) ((hH1 k).of_le (by norm_num)) l hτ,
    hp1_prod ((hψ1 k).of_le (by norm_num)) ((hH1 j).of_le (by norm_num)) l hτ,
    hp1_prod (hψ.of_le (by norm_num)) (hH2 j k) l hτ]
  have hp30 : partialDeriv₁ (partialDeriv₂ ψ j k) l τ = 0 := by
    simpa [partialDeriv₃_apply, partialDeriv₁_apply] using hp3_ψ τ
  rw [hp30]
  change (0 * H τ + partialDeriv₂ ψ j k τ * partialDeriv₁ H l τ) +
    (partialDeriv₂ ψ j l τ * partialDeriv₁ H k τ +
      partialDeriv₁ ψ j τ * partialDeriv₂ H k l τ) +
    (partialDeriv₂ ψ k l τ * partialDeriv₁ H j τ +
      partialDeriv₁ ψ k τ * partialDeriv₂ H j l τ) +
    (partialDeriv₁ ψ l τ * partialDeriv₂ H j k τ + ψ τ * partialDeriv₃ H j k l τ) = _
  ring

end Papers.arxiv_1707_05857
