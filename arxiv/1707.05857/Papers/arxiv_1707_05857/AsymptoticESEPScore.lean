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

public import Papers.arxiv_1707_05857.AsymptoticESEPFisher

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# ESEP Score Vector, Off-Seam Hessian, and Fisher Information / Bartlett Identity

This module re-exports `Papers.arxiv_1707_05857.AsymptoticESEPFisher` and establishes the
score vector, off-seam Hessian, and exact Fisher information / Bartlett identity
(`fisherInfoMatrix_esepParamDensity`) for `ESEP(θ, σ, ε, α)` with `1 < α` from Section 4.1 of
`arXiv:1707.05857v1` (`MCOA3.tex`, lines 420–495). It is publicly
re-exported by `Papers.arxiv_1707_05857.AsymptoticESEP`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology BigOperators

namespace Papers.arxiv_1707_05857

/-! ### 4. ESEP Score, Hessian, and Fisher Information / Bartlett Identity (`1 < α`) -/

theorem isOpen_esepParamSpace : IsOpen esepParamSpace :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)

theorem log_esepParamDensity_eq {α : ℝ} (hα : 0 < α)
    {τ : EuclideanSpace ℝ (Fin 3)} (hτ : τ ∈ esepParamSpace) (x : ℝ) :
    Real.log (esepParamDensity α τ x) = esepSingleLogLik (τ 0) (τ 1) (τ 2) α x := by
  rw [esepParamDensity_def, ← esepSingleLogLik_eq_log_pdf hτ.1 hτ.2 hα]

theorem partialDeriv₁_eq_deriv_of_differentiableAt {p : ℕ}
    {g : EuclideanSpace ℝ (Fin p) → ℝ} {τ : EuclideanSpace ℝ (Fin p)}
    (hg : DifferentiableAt ℝ g τ) (j : Fin p) :
    partialDeriv₁ g j τ = deriv (fun t : ℝ ↦ g (τ + t • coordBasis j)) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ τ + t • coordBasis j) (coordBasis j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (coordBasis j)).const_add τ
  have hdiff0 : HasFDerivAt g (fderiv ℝ g τ) (τ + (0 : ℝ) • coordBasis j) := by
    simpa using hg.hasFDerivAt
  simpa [Function.comp_def, partialDeriv₁_apply] using
    (hdiff0.comp_hasDerivAt (0 : ℝ) hline).deriv.symm

private lemma esep_hasDerivAt_theta_seam {θ σ ε α : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hα : 1 < α) :
    HasDerivAt (fun t ↦ esepSingleLogLik t σ ε α θ) 0 θ := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let smin : ℝ := min (1 - ε) (1 + ε)
  have hsmin_pos : 0 < smin := lt_min (by linarith [hε.2]) (by linarith [hε.1])
  let c : ℝ := (√2 * smin * σ) ^ (-α)
  have hlim : Tendsto (fun t : ℝ ↦ c * |t| ^ (α - 1)) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ |t| ^ (α - 1)) (𝓝 0) (𝓝 (|0| ^ (α - 1))) :=
      (continuous_abs.rpow_const (fun _ ↦ Or.inr (by linarith : 0 ≤ α - 1))).tendsto 0
    simp only [abs_zero, Real.zero_rpow (by linarith : α - 1 ≠ 0)] at h1
    simpa using (h1.mono_left nhdsWithin_le_nhds).const_mul c
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
  simp only [esepSingleLogLik_def, sub_self, abs_zero, Real.zero_rpow (by linarith : α ≠ 0),
    zero_div, sub_zero]
  have hsub : Real.log (α / ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.Gamma α⁻¹ * σ)) -
      |θ - (θ + t)| ^ α / (√2 * skewScaleFactor ε (θ - (θ + t)) * σ) ^ α -
      Real.log (α / ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.Gamma α⁻¹ * σ)) =
      -(|t| ^ α / (√2 * skewScaleFactor ε (-t) * σ) ^ α) := by
    rw [show θ - (θ + t) = -t by ring, abs_neg]; ring
  rw [hsub, abs_neg, abs_div, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) α)]
  have hs_ge : smin ≤ skewScaleFactor ε (-t) := by
    rcases lt_trichotomy (-t) 0 with hneg | hzero | hpos
    · rw [skewScaleFactor_of_neg hneg]; exact min_le_right _ _
    · exact False.elim (ht (neg_eq_zero.mp hzero))
    · rw [skewScaleFactor_of_pos hpos]; exact min_le_left _ _
  have hden_le : (√2 * smin * σ) ^ α ≤ (√2 * skewScaleFactor ε (-t) * σ) ^ α :=
    Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_ge (Real.sqrt_nonneg 2)) hσ.le)
      (by linarith)
  have hden_pos : 0 < (√2 * smin * σ) ^ α := Real.rpow_pos_of_pos (by positivity) α
  have hinv_le : |(√2 * skewScaleFactor ε (-t) * σ) ^ α|⁻¹ ≤ c := by
    rw [abs_of_pos (lt_of_lt_of_le hden_pos hden_le)]
    dsimp [c]; rw [Real.rpow_neg (by positivity)]; exact inv_anti₀ hden_pos hden_le
  have habs_pos : 0 < |t| := abs_pos.mpr ht
  have hpow_eq : |t|⁻¹ * |t| ^ α = |t| ^ (α - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add habs_pos, show -1 + α = α - 1 by ring]
  calc
    |t|⁻¹ * (|t| ^ α / |(√2 * skewScaleFactor ε (-t) * σ) ^ α|)
        = (|t|⁻¹ * |t| ^ α) * |(√2 * skewScaleFactor ε (-t) * σ) ^ α|⁻¹ := by ring
    _ = |t| ^ (α - 1) * |(√2 * skewScaleFactor ε (-t) * σ) ^ α|⁻¹ := by rw [hpow_eq]
    _ ≤ |t| ^ (α - 1) * c :=
        mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg (abs_nonneg t) _)
    _ = c * |t| ^ (α - 1) := mul_comm _ _

/-- Off-seam $C^3$ smoothness of `τ ↦ Real.log (esepParamDensity α τ x)` on
`{τ ∈ esepParamSpace | τ 0 ≠ x}` for any `0 < α`. -/
theorem contDiffOn_log_esepParamDensity_off_seam {α x : ℝ} (hα : 0 < α) :
    ContDiffOn ℝ 3 (fun τ ↦ Real.log (esepParamDensity α τ x))
      {τ ∈ esepParamSpace | τ 0 ≠ x} := by
  intro τ hτ
  rcases hτ with ⟨⟨hσ, hε⟩, hx⟩
  let sgn : ℝ := Real.sign (x - τ 0)
  let U : Set (EuclideanSpace ℝ (Fin 3)) :=
    {τ' | 0 < τ' 1 ∧ τ' 2 ∈ Ioo (-1) 1 ∧ 0 < sgn * (x - τ' 0)}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).inter
      ((isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).inter
        (isOpen_lt continuous_const (continuous_const.mul
          (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous))))
  have hτ_U : τ ∈ U := by
    refine ⟨hσ, hε, ?_⟩
    dsimp [sgn]
    rcases (sub_ne_zero.mpr hx.symm).lt_or_gt with hneg | hpos
    · rw [Real.sign_of_neg hneg]; linarith
    · rw [Real.sign_of_pos hpos]; linarith
  have hsgn_eq : ∀ τ' ∈ U, Real.sign (x - τ' 0) = sgn := fun τ' hτ' ↦ by
    have hpos : 0 < sgn * (x - τ' 0) := hτ'.2.2
    dsimp [sgn] at hpos ⊢
    rcases (sub_ne_zero.mpr hx.symm).lt_or_gt with hneg | hpos₀
    · rw [Real.sign_of_neg hneg] at hpos ⊢; exact Real.sign_of_neg (by linarith)
    · rw [Real.sign_of_pos hpos₀] at hpos ⊢; exact Real.sign_of_pos (by linarith)
  let C : ℝ := Real.log (α / ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.Gamma α⁻¹))
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun τ' ↦
    C - Real.log (τ' 1) - (sgn * (x - τ' 0)) ^ α * (√2 * (1 - sgn * τ' 2) * τ' 1) ^ (-α)
  have hg_smooth : ContDiffOn ℝ 3 g U := by
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff (n := (3 : WithTop ℕ∞))
    have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff (n := (3 : WithTop ℕ∞))
    have hp2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff (n := (3 : WithTop ℕ∞))
    have hlog1 : ContDiffOn ℝ 3 (fun τ' : EuclideanSpace ℝ (Fin 3) ↦ Real.log (τ' 1)) U :=
      ContDiffOn.log hp1.contDiffOn fun τ' hτ' ↦ hτ'.1.ne'
    have hnum : ContDiffOn ℝ 3 (fun τ' : EuclideanSpace ℝ (Fin 3) ↦ (sgn * (x - τ' 0)) ^ α) U :=
      ((contDiff_const.mul (contDiff_const.sub hp0)).contDiffOn).rpow_const_of_ne
        fun τ' hτ' ↦ hτ'.2.2.ne'
    have hbase : ContDiff ℝ 3 (fun τ' : EuclideanSpace ℝ (Fin 3) ↦
        √2 * (1 - sgn * τ' 2) * τ' 1) :=
      (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul hp2))).mul hp1
    have hden : ContDiffOn ℝ 3 (fun τ' : EuclideanSpace ℝ (Fin 3) ↦
        (√2 * (1 - sgn * τ' 2) * τ' 1) ^ (-α)) U :=
      hbase.contDiffOn.rpow_const_of_ne fun τ' hτ' ↦ by
        have hs : 0 < 1 - sgn * τ' 2 := by
          rw [← hsgn_eq τ' hτ']; exact skewScaleFactor_pos hτ'.2.1 (x - τ' 0)
        have h1 : 0 < τ' 1 := hτ'.1
        positivity
    exact (contDiff_const.contDiffOn.sub hlog1).sub (hnum.mul hden)
  have heq : EqOn (fun τ' ↦ Real.log (esepParamDensity α τ' x)) g U := fun τ' hτ' ↦ by
    dsimp only
    rw [log_esepParamDensity_eq hα ⟨hτ'.1, hτ'.2.1⟩, esepSingleLogLik_def]
    have hG_pos : 0 < Real.Gamma α⁻¹ := Real.Gamma_pos_of_pos (inv_pos.mpr hα)
    have hc_pos : 0 < α / ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.Gamma α⁻¹) := by positivity
    have hlog_eq : Real.log (α / ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.Gamma α⁻¹ * τ' 1)) =
        C - Real.log (τ' 1) := by
      rw [← Real.log_div hc_pos.ne' hτ'.1.ne']; congr 1; dsimp [C]; rw [div_div]
    have habs_eq : |x - τ' 0| = sgn * (x - τ' 0) := by
      have hsgn_sq : sgn ^ 2 = 1 := by
        dsimp [sgn]; exact sign_sq_of_ne_zero (sub_ne_zero.mpr (Ne.symm hx))
      calc
        |x - τ' 0| = |x - τ' 0| * sgn * sgn := by rw [mul_assoc, ← sq, hsgn_sq, mul_one]
        _ = |x - τ' 0| * Real.sign (x - τ' 0) * sgn := by rw [hsgn_eq τ' hτ']
        _ = sgn * (x - τ' 0) := by rw [abs_mul_sign, mul_comm]
    have hskew_eq : skewScaleFactor (τ' 2) (x - τ' 0) = 1 - sgn * τ' 2 := by
      rw [skewScaleFactor_def, hsgn_eq τ' hτ', mul_comm]
    have hden_pos : 0 < √2 * (1 - sgn * τ' 2) * τ' 1 := by
      rw [← hskew_eq]
      exact mul_pos (mul_pos (Real.sqrt_pos.mpr two_pos) (skewScaleFactor_pos hτ'.2.1 _)) hτ'.1
    dsimp [g]; rw [hlog_eq, habs_eq, hskew_eq, Real.rpow_neg hden_pos.le, div_eq_mul_inv]
  exact ((hg_smooth τ hτ_U).congr heq (heq hτ_U)).contDiffAt (hU_open.mem_nhds hτ_U)
    |>.contDiffWithinAt

/-- Global $C^1$ differentiability of `τ ↦ Real.log (esepParamDensity α τ x)` on `esepParamSpace`
for `1 < α` and every `x : ℝ` (including across the seam `τ 0 = x`). -/
theorem differentiableAt_log_esepParamDensity {α : ℝ} (hα : 1 < α)
    {τ : EuclideanSpace ℝ (Fin 3)} (hτ : τ ∈ esepParamSpace) (x : ℝ) :
    DifferentiableAt ℝ (fun τ' ↦ Real.log (esepParamDensity α τ' x)) τ := by
  have hα_pos : 0 < α := by linarith
  by_cases hx : x = τ 0
  · subst hx
    let smin : ℝ := min (1 - τ 2) (1 + τ 2) / 2
    have hsmin_pos : 0 < smin := by
      dsimp [smin]; exact div_pos (lt_min (by linarith [hτ.2.2]) (by linarith [hτ.2.1])) two_pos
    let U : Set (EuclideanSpace ℝ (Fin 3)) :=
      {τ' | τ 1 / 2 < τ' 1 ∧ τ' 2 ∈ Ioo (-1) 1 ∧ smin < 1 - |τ' 2|}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).inter
        ((isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).inter
          (isOpen_lt continuous_const (continuous_const.sub (_root_.continuous_abs.comp
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))))
    have hτ_U : τ ∈ U := by
      refine ⟨half_lt_self hτ.1, hτ.2, ?_⟩
      have h21 := hτ.2.1; have h22 := hτ.2.2
      dsimp [smin]; rw [div_lt_iff₀ two_pos, min_lt_iff]
      cases abs_cases (τ 2) <;> [left; right] <;> linarith
    let C0 : ℝ := (√2 * smin * (τ 1 / 2)) ^ (-α)
    have hsub_diff : HasFDerivAt (fun τ' : EuclideanSpace ℝ (Fin 3) ↦
        |τ 0 - τ' 0| ^ α * (√2 * skewScaleFactor (τ' 2) (τ 0 - τ' 0) * τ' 1) ^ (-α))
        (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) τ := by
      rw [hasFDerivAt_iff_tendsto]
      have hlim : Tendsto (fun τ' : EuclideanSpace ℝ (Fin 3) ↦ C0 * ‖τ' - τ‖ ^ (α - 1))
          (𝓝 τ) (𝓝 0) := by
        have hcont : Continuous (fun τ' : EuclideanSpace ℝ (Fin 3) ↦ C0 * ‖τ' - τ‖ ^ (α - 1)) :=
          continuous_const.mul
            (((continuous_id : Continuous (fun z : EuclideanSpace ℝ (Fin 3) ↦ z)).sub
              (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin 3) ↦ τ))).norm
              |>.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ α - 1))
        simpa [Real.zero_rpow (by linarith : α - 1 ≠ 0)] using hcont.tendsto τ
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
      have hbase'_pos : 0 < √2 * skewScaleFactor (τ' 2) (τ 0 - τ' 0) * τ' 1 := by positivity
      simp only [sub_self, abs_zero, Real.zero_rpow hα_pos.ne', zero_mul, sub_zero,
        zero_apply, norm_mul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_of_nonneg (Real.rpow_nonneg hbase'_pos.le _)]
      by_cases h0 : τ' = τ
      · simp [h0, Real.zero_rpow (by linarith : α - 1 ≠ 0)]
      · have hnorm_pos : 0 < ‖τ' - τ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
        have hcoord_le : |τ 0 - τ' 0| ≤ ‖τ' - τ‖ := by
          rw [abs_sub_comm]; exact PiLp.norm_apply_le (τ' - τ) 0
        have hpow1 : |τ 0 - τ' 0| ^ α ≤ ‖τ' - τ‖ ^ α :=
          Real.rpow_le_rpow (abs_nonneg _) hcoord_le hα_pos.le
        have hden_le : (√2 * skewScaleFactor (τ' 2) (τ 0 - τ' 0) * τ' 1) ^ (-α) ≤ C0 := by
          dsimp [C0]; rw [Real.rpow_neg hbase'_pos.le, Real.rpow_neg (by positivity)]
          refine inv_anti₀ (Real.rpow_pos_of_pos (by positivity) α)
            (Real.rpow_le_rpow (by positivity) ?_ hα_pos.le)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hs_ge (Real.sqrt_nonneg 2))
            hτ'.1.le (by linarith [hτ.1]) (by positivity)
        have hprod_eq : ‖τ' - τ‖⁻¹ * ‖τ' - τ‖ ^ α = ‖τ' - τ‖ ^ (α - 1) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hnorm_pos, show -1 + α = α - 1 by ring]
        calc
          ‖τ' - τ‖⁻¹ * (|τ 0 - τ' 0| ^ α *
              (√2 * skewScaleFactor (τ' 2) (τ 0 - τ' 0) * τ' 1) ^ (-α))
              ≤ ‖τ' - τ‖⁻¹ * (‖τ' - τ‖ ^ α * C0) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hpow1 hden_le (Real.rpow_nonneg hbase'_pos.le _)
              (Real.rpow_nonneg (norm_nonneg _) _)) (inv_nonneg.mpr (norm_nonneg _))
          _ = C0 * ‖τ' - τ‖ ^ (α - 1) := by linear_combination C0 * hprod_eq
    let C : ℝ := Real.log (α / ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.Gamma α⁻¹))
    have hlog1 : HasFDerivAt (fun τ' : EuclideanSpace ℝ (Fin 3) ↦ Real.log (τ' 1))
        ((τ 1)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) τ := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_log hτ.1.ne').comp_hasFDerivAt τ
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
    have htot := ((hasFDerivAt_const (x := τ) C).sub hlog1).sub hsub_diff
    have hev : (fun τ' : EuclideanSpace ℝ (Fin 3) ↦
        C - Real.log (τ' 1) - |τ 0 - τ' 0| ^ α *
          (√2 * skewScaleFactor (τ' 2) (τ 0 - τ' 0) * τ' 1) ^ (-α)) =ᶠ[𝓝 τ]
        fun τ' ↦ Real.log (esepParamDensity α τ' (τ 0)) := by
      filter_upwards [isOpen_esepParamSpace.mem_nhds hτ] with τ' hτ'
      rw [log_esepParamDensity_eq hα_pos hτ', esepSingleLogLik_def]
      have hG_pos : 0 < Real.Gamma α⁻¹ := Real.Gamma_pos_of_pos (inv_pos.mpr hα_pos)
      have hc_pos : 0 < α / ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.Gamma α⁻¹) := by positivity
      have hlog_eq : Real.log (α / ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.Gamma α⁻¹ * τ' 1)) =
          C - Real.log (τ' 1) := by
        rw [← Real.log_div hc_pos.ne' hτ'.1.ne']; congr 1; dsimp [C]; rw [div_div]
      have hden_pos : 0 < √2 * skewScaleFactor (τ' 2) (τ 0 - τ' 0) * τ' 1 :=
        mul_pos (mul_pos (Real.sqrt_pos.mpr two_pos) (skewScaleFactor_pos hτ'.2 _)) hτ'.1
      rw [hlog_eq, Real.rpow_neg hden_pos.le, div_eq_mul_inv]
    exact (htot.congr_of_eventuallyEq hev.symm).differentiableAt
  · have hcd := contDiffOn_log_esepParamDensity_off_seam (x := x) hα_pos
    have hopen : IsOpen {τ' ∈ esepParamSpace | τ' 0 ≠ x} :=
      isOpen_esepParamSpace.inter
        (isOpen_ne.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)
    exact (hcd.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds ⟨hτ, Ne.symm hx⟩)

/-- Exact first-order score components of `esepParamDensity α` on `esepParamSpace` for `1 < α`
and all `x : ℝ` (including the seam `x = τ 0`). -/
theorem logLikScore_esepParamDensity {α : ℝ} (hα : 1 < α)
    {τ : EuclideanSpace ℝ (Fin 3)} (hτ : τ ∈ esepParamSpace) (x : ℝ) :
    logLikScore (esepParamDensity α) τ x 0 =
      α * |x - τ 0| ^ (α - 1) * Real.sign (x - τ 0) /
        (√2 * skewScaleFactor (τ 2) (x - τ 0) * τ 1) ^ α ∧
    logLikScore (esepParamDensity α) τ x 1 =
      -1 / τ 1 + α * |x - τ 0| ^ α /
        ((√2 * skewScaleFactor (τ 2) (x - τ 0) * τ 1) ^ α * τ 1) ∧
    logLikScore (esepParamDensity α) τ x 2 =
      -(α * |x - τ 0| ^ α * Real.sign (x - τ 0) /
        ((√2 * skewScaleFactor (τ 2) (x - τ 0) * τ 1) ^ α * skewScaleFactor (τ 2) (x - τ 0))) := by
  have hα_pos : 0 < α := by linarith
  have hscore_eq (j : Fin 3) :
      logLikScore (esepParamDensity α) τ x j =
        deriv (fun t : ℝ ↦ Real.log (esepParamDensity α (τ + t • coordBasis j) x)) 0 := by
    rw [logLikScore_apply, partialDeriv₁_apply]
    exact partialDeriv₁_eq_deriv_of_differentiableAt
      (differentiableAt_log_esepParamDensity hα hτ x) j
  refine ⟨?_, ?_, ?_⟩
  · rw [hscore_eq 0]
    have hev : (fun t : ℝ ↦ Real.log (esepParamDensity α (τ + t • coordBasis 0) x)) =ᶠ[𝓝 0]
        fun t : ℝ ↦ esepSingleLogLik (τ 0 + t) (τ 1) (τ 2) α x := by
      filter_upwards with t
      have h0 : (τ + t • coordBasis (0 : Fin 3)) (0 : Fin 3) = τ 0 + t := by simp
      have h1 : (τ + t • coordBasis (0 : Fin 3)) (1 : Fin 3) = τ 1 := by simp
      have h2 : (τ + t • coordBasis (0 : Fin 3)) (2 : Fin 3) = τ 2 := by simp
      rw [log_esepParamDensity_eq hα_pos ⟨by simpa [h1] using hτ.1, by simpa [h2] using hτ.2⟩,
        h0, h1, h2]
    by_cases hx : x = τ 0
    · subst hx
      have hd := esep_hasDerivAt_theta_seam (θ := τ 0) (σ := τ 1) (ε := τ 2) hτ.1 hτ.2 hα
      have hd' : HasDerivAt (fun t : ℝ ↦ esepSingleLogLik t (τ 1) (τ 2) α (τ 0)) 0 (τ 0 + 0) := by
        simpa using hd
      have hd0 : HasDerivAt (fun t : ℝ ↦ esepSingleLogLik (τ 0 + t) (τ 1) (τ 2) α (τ 0)) 0 0 :=
        (hd'.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (τ 0))).congr_deriv (zero_mul 1)
      rw [(hd0.congr_of_eventuallyEq hev).deriv]; simp
    · have hd := hasDerivAt_esepSingleLogLik_theta (θ := τ 0) (σ := τ 1) (ε := τ 2) (α := α) hx
      have hd' : HasDerivAt (fun t : ℝ ↦ esepSingleLogLik t (τ 1) (τ 2) α x)
          (α * |x - τ 0| ^ (α - 1) * Real.sign (x - τ 0) /
            (√2 * skewScaleFactor (τ 2) (x - τ 0) * τ 1) ^ α) (τ 0 + id 0) := by
        simpa using hd
      have hd0 : HasDerivAt (fun t : ℝ ↦ esepSingleLogLik (τ 0 + t) (τ 1) (τ 2) α x)
          (α * |x - τ 0| ^ (α - 1) * Real.sign (x - τ 0) /
            (√2 * skewScaleFactor (τ 2) (x - τ 0) * τ 1) ^ α) 0 := by
        simpa [Function.comp_def] using hd'.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (τ 0))
      exact (hd0.congr_of_eventuallyEq hev).deriv
  · rw [hscore_eq 1]
    have hd := hasDerivAt_esepSingleLogLik_sigma (θ := τ 0) (σ := τ 1) (ε := τ 2) (α := α)
      hτ.1 hτ.2 hα_pos x
    have hev : (fun t : ℝ ↦ Real.log (esepParamDensity α (τ + t • coordBasis 1) x)) =ᶠ[𝓝 0]
        fun t : ℝ ↦ esepSingleLogLik (τ 0) (τ 1 + t) (τ 2) α x := by
      filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr hτ.1)] with t (ht : -τ 1 < t)
      have h0 : (τ + t • coordBasis (1 : Fin 3)) (0 : Fin 3) = τ 0 := by simp
      have h1 : (τ + t • coordBasis (1 : Fin 3)) (1 : Fin 3) = τ 1 + t := by simp
      have h2 : (τ + t • coordBasis (1 : Fin 3)) (2 : Fin 3) = τ 2 := by simp
      rw [log_esepParamDensity_eq hα_pos
        ⟨by rw [h1]; linarith, by simpa [h2] using hτ.2⟩, h0, h1, h2]
    have hd' : HasDerivAt (fun s : ℝ ↦ esepSingleLogLik (τ 0) s (τ 2) α x)
        (-1 / τ 1 + α * |x - τ 0| ^ α /
          ((√2 * skewScaleFactor (τ 2) (x - τ 0) * τ 1) ^ α * τ 1)) (τ 1 + id 0) := by
      simpa using hd
    have hd0 : HasDerivAt (fun t : ℝ ↦ esepSingleLogLik (τ 0) (τ 1 + t) (τ 2) α x)
        (-1 / τ 1 + α * |x - τ 0| ^ α /
          ((√2 * skewScaleFactor (τ 2) (x - τ 0) * τ 1) ^ α * τ 1)) 0 := by
      simpa [Function.comp_def] using hd'.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (τ 1))
    exact (hd0.congr_of_eventuallyEq hev).deriv
  · rw [hscore_eq 2]
    have hd := hasDerivAt_esepSingleLogLik_eps (θ := τ 0) (σ := τ 1) (ε := τ 2) (α := α)
      hτ.1 hτ.2 x
    have hev : (fun t : ℝ ↦ Real.log (esepParamDensity α (τ + t • coordBasis 2) x)) =ᶠ[𝓝 0]
        fun t : ℝ ↦ esepSingleLogLik (τ 0) (τ 1) (τ 2 + t) α x := by
      have hopen : IsOpen {t : ℝ | τ 2 + t ∈ Ioo (-1) 1} :=
        isOpen_Ioo.preimage (continuous_const.add continuous_id)
      filter_upwards [hopen.mem_nhds (by simpa using hτ.2)] with t (ht : τ 2 + t ∈ Ioo (-1) 1)
      have h0 : (τ + t • coordBasis (2 : Fin 3)) (0 : Fin 3) = τ 0 := by simp
      have h1 : (τ + t • coordBasis (2 : Fin 3)) (1 : Fin 3) = τ 1 := by simp
      have h2 : (τ + t • coordBasis (2 : Fin 3)) (2 : Fin 3) = τ 2 + t := by simp
      rw [log_esepParamDensity_eq hα_pos
        ⟨by simpa [h1] using hτ.1, by simpa [h2] using ht⟩, h0, h1, h2]
    have hd' : HasDerivAt (fun e : ℝ ↦ esepSingleLogLik (τ 0) (τ 1) e α x)
        (-(α * |x - τ 0| ^ α * Real.sign (x - τ 0) /
          ((√2 * skewScaleFactor (τ 2) (x - τ 0) * τ 1) ^ α *
            skewScaleFactor (τ 2) (x - τ 0)))) (τ 2 + id 0) := by
      simpa using hd
    have hd0 : HasDerivAt (fun t : ℝ ↦ esepSingleLogLik (τ 0) (τ 1) (τ 2 + t) α x)
        (-(α * |x - τ 0| ^ α * Real.sign (x - τ 0) /
          ((√2 * skewScaleFactor (τ 2) (x - τ 0) * τ 1) ^ α *
            skewScaleFactor (τ 2) (x - τ 0)))) 0 := by
      simpa [Function.comp_def] using hd'.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (τ 2))
    exact (hd0.congr_of_eventuallyEq hev).deriv

private lemma partialDeriv₂_eq_deriv_score_of_off_seam {α x : ℝ} (hα : 1 < α)
    {τ : EuclideanSpace ℝ (Fin 3)} (hτ : τ ∈ esepParamSpace) (hx : x ≠ τ 0) (j k : Fin 3) :
    partialDeriv₂ (fun τ' ↦ Real.log (esepParamDensity α τ' x)) j k τ =
      deriv (fun t : ℝ ↦ logLikScore (esepParamDensity α) (τ + t • coordBasis k) x j) 0 := by
  have hα_pos : 0 < α := by linarith
  let U : Set (EuclideanSpace ℝ (Fin 3)) := {τ' ∈ esepParamSpace | τ' 0 ≠ x}
  have hU_open : IsOpen U :=
    isOpen_esepParamSpace.inter
      (isOpen_ne.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)
  have hcd := contDiffOn_log_esepParamDensity_off_seam (α := α) (x := x) hα_pos
  have hp₁ : ContDiffOn ℝ 2 (partialDeriv₁ (fun τ' ↦ Real.log (esepParamDensity α τ' x)) j) U :=
    (ContinuousLinearMap.apply ℝ ℝ (coordBasis j)).contDiff.comp_contDiffOn
      (hcd.fderiv_of_isOpen hU_open (by norm_num))
  have hda : DifferentiableAt ℝ
      (partialDeriv₁ (fun τ' ↦ Real.log (esepParamDensity α τ' x)) j) τ :=
    (hp₁.differentiableOn (by norm_num)).differentiableAt (hU_open.mem_nhds ⟨hτ, Ne.symm hx⟩)
  rw [partialDeriv₂_apply, ← partialDeriv₁_apply, partialDeriv₁_eq_deriv_of_differentiableAt hda k]
  simp_rw [logLikScore_apply]

/-- Exact off-seam log-likelihood Hessian entries of `esepParamDensity α` on `esepParamSpace`
for `1 < α` and `x ≠ τ 0`. -/
theorem logLikHessian_esepParamDensity {α : ℝ} (hα : 1 < α)
    {τ : EuclideanSpace ℝ (Fin 3)} (hτ : τ ∈ esepParamSpace) {x : ℝ} (hx : x ≠ τ 0) :
    let u := x - τ 0
    let s := skewScaleFactor (τ 2) u
    let σ := τ 1
    let D := (√2 * s * σ) ^ α
    logLikHessian (esepParamDensity α) τ x =
      ![
        ![-α * (α - 1) * |u| ^ (α - 2) / D,
          -α ^ 2 * |u| ^ (α - 1) * Real.sign u / (D * σ),
          α ^ 2 * |u| ^ (α - 1) / (D * s)],
        ![-α ^ 2 * |u| ^ (α - 1) * Real.sign u / (D * σ),
          1 / σ ^ 2 - α * (α + 1) * |u| ^ α / (D * σ ^ 2),
          α ^ 2 * |u| ^ α * Real.sign u / (D * σ * s)],
        ![α ^ 2 * |u| ^ (α - 1) / (D * s),
          α ^ 2 * |u| ^ α * Real.sign u / (D * σ * s),
          -α * (α + 1) * |u| ^ α / (D * s ^ 2)]
      ] := by
  intro u s σ D
  have hα_pos : 0 < α := by linarith
  have habs_pos : 0 < |u| := abs_pos.mpr (sub_ne_zero.mpr hx)
  have hs_pos : 0 < s := skewScaleFactor_pos hτ.2 u
  have hσ_pos : 0 < σ := hτ.1
  have hsgn_sq : Real.sign u ^ 2 = 1 := sign_sq_of_ne_zero (sub_ne_zero.mpr hx)
  have hopen_t0 : IsOpen {t : ℝ | 0 < Real.sign u * (x - (τ 0 + t))} :=
    isOpen_lt continuous_const (continuous_const.mul
      (continuous_const.sub (continuous_const.add continuous_id)))
  have h0_t0 : (0 : ℝ) ∈ {t : ℝ | 0 < Real.sign u * (x - (τ 0 + t))} := by
    change 0 < Real.sign u * (x - (τ 0 + 0))
    rw [add_zero]
    rcases (sub_ne_zero.mpr hx).lt_or_gt with hneg | hpos
    · rw [Real.sign_of_neg hneg]; linarith
    · rw [Real.sign_of_pos hpos]; linarith
  have hsgn_t0 : ∀ᶠ t in 𝓝 (0 : ℝ), Real.sign (x - (τ 0 + t)) = Real.sign u := by
    filter_upwards [hopen_t0.mem_nhds h0_t0] with t (ht : 0 < Real.sign u * (x - (τ 0 + t)))
    dsimp [u] at ht ⊢
    rcases (sub_ne_zero.mpr hx).lt_or_gt with hneg | hpos
    · rw [Real.sign_of_neg hneg] at ht ⊢; exact Real.sign_of_neg (by linarith)
    · rw [Real.sign_of_pos hpos] at ht ⊢; exact Real.sign_of_pos (by linarith)
  have habs_t0 : ∀ᶠ t in 𝓝 (0 : ℝ), |x - (τ 0 + t)| = Real.sign u * (x - (τ 0 + t)) := by
    filter_upwards [hsgn_t0] with t ht
    have hne : x - (τ 0 + t) ≠ 0 := by
      intro hz
      have h0 : (0 : ℝ) = Real.sign u := by simpa [hz] using ht
      rcases (sub_ne_zero.mpr hx).lt_or_gt with hneg | hpos
      · rw [Real.sign_of_neg hneg] at h0; norm_num at h0
      · rw [Real.sign_of_pos hpos] at h0; norm_num at h0
    rw [← ht]
    have hsq := sign_sq_of_ne_zero hne
    have hmul := abs_mul_sign (x - (τ 0 + t))
    calc
      |x - (τ 0 + t)| = |x - (τ 0 + t)| * Real.sign (x - (τ 0 + t)) ^ 2 := by rw [hsq, mul_one]
      _ = Real.sign (x - (τ 0 + t)) * (|x - (τ 0 + t)| * Real.sign (x - (τ 0 + t))) := by ring
      _ = Real.sign (x - (τ 0 + t)) * (x - (τ 0 + t)) := by rw [hmul]
  have hd_lin_rpow (A a b q : ℝ) (ha : a ≠ 0) :
      HasDerivAt (fun t : ℝ ↦ A * (a + b * t) ^ q) (A * (q * a ^ (q - 1) * b)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ a + b * t) b 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) a).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul b)
    simpa using
      (((Real.hasDerivAt_rpow_const (Or.inl (by simpa using ha))).comp (0 : ℝ) h1).const_mul A)
  have hopen2 : IsOpen {t : ℝ | τ 2 + t ∈ Ioo (-1) 1} :=
    isOpen_Ioo.preimage (continuous_const.add continuous_id)
  have hD_σ : D = (√2 * s) ^ α * σ ^ α := Real.mul_rpow (by positivity) hσ_pos.le
  have hD_ε : D = (√2 * σ) ^ α * s ^ α := by
    dsimp [D]; rw [show √2 * s * σ = (√2 * σ) * s by ring, Real.mul_rpow (by positivity) hs_pos.le]
  have h1_s : (√2 * s) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by positivity) α).ne'
  have h1_ε : (√2 * σ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by positivity) α).ne'
  have h2_σ : σ ^ α ≠ 0 := (Real.rpow_pos_of_pos hσ_pos α).ne'
  have h2_ε : s ^ α ≠ 0 := (Real.rpow_pos_of_pos hs_pos α).ne'
  have hrpow_m1 (w : ℝ) (hw : 0 < w) : w ^ (-α - 1) = (w ^ α * w)⁻¹ := by
    rw [show -α - 1 = -(α + 1) by ring, Real.rpow_neg hw.le, Real.rpow_add_one hw.ne']
  have hrpow_m2 (w : ℝ) (hw : 0 < w) : w ^ (-α - 1 - 1) = (w ^ α * w ^ 2)⁻¹ := by
    rw [show -α - 1 - 1 = -(α + 2) by ring, Real.rpow_neg hw.le,
      show α + 2 = α + (2 : ℕ) by norm_num, Real.rpow_add hw, Real.rpow_natCast]
  have hscore_t0 (t : ℝ) :
      (τ + t • coordBasis 0) ∈ esepParamSpace := ⟨by simpa using hτ.1, by simpa using hτ.2⟩
  have hscore_t1 {t : ℝ} (ht : -σ < t) :
      (τ + t • coordBasis 1) ∈ esepParamSpace := by
    refine ⟨?_, by simpa using hτ.2⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, coordBasis_apply, ↓reduceIte, smul_eq_mul, mul_one]
    linarith
  have hscore_t2 {t : ℝ} (ht : τ 2 + t ∈ Ioo (-1) 1) :
      (τ + t • coordBasis 2) ∈ esepParamSpace := ⟨by simpa using hτ.1, by simpa using ht⟩
  have hu_lin (t : ℝ) : Real.sign u * (x - (τ 0 + t)) = |u| + (-Real.sign u) * t := by
    calc
      Real.sign u * (x - (τ 0 + t)) = |u| * Real.sign u * Real.sign u - Real.sign u * t := by
        dsimp [u]; rw [abs_mul_sign]; ring
      _ = |u| * Real.sign u ^ 2 - Real.sign u * t := by ring
      _ = |u| + (-Real.sign u) * t := by rw [hsgn_sq]; ring
  have hs_lin (t : ℝ) : 1 - Real.sign u * (τ 2 + t) = s + (-Real.sign u) * t := by
    dsimp [s, u]; rw [skewScaleFactor_def]; ring
  have h00 :
      deriv (fun t : ℝ ↦ logLikScore (esepParamDensity α) (τ + t • coordBasis 0) x 0) 0 =
        -α * (α - 1) * |u| ^ (α - 2) / D := by
    have hev : (fun t : ℝ ↦ logLikScore (esepParamDensity α) (τ + t • coordBasis 0) x 0) =ᶠ[𝓝 0]
        fun t : ℝ ↦ (α * Real.sign u / D) * (|u| + (-Real.sign u) * t) ^ (α - 1) := by
      filter_upwards [hsgn_t0, habs_t0] with t ht1 ht2
      rw [(logLikScore_esepParamDensity hα (hscore_t0 t) x).1]
      simp only [PiLp.add_apply, PiLp.smul_apply, coordBasis_apply, ↓reduceIte, Fin.reduceEq,
        smul_eq_mul, mul_one, mul_zero, add_zero]
      rw [ht2, skewScaleFactor_def, ht1, hu_lin]
      dsimp [D, s, σ, u]
      have hskew_eq : 1 - Real.sign (x - τ 0) * τ 2 = skewScaleFactor (τ 2) (x - τ 0) := by
        rw [skewScaleFactor_def]
      rw [hskew_eq]; ring
    have hd0 := hd_lin_rpow (α * Real.sign u / D) |u| (-Real.sign u) (α - 1) habs_pos.ne'
    rw [(hd0.congr_of_eventuallyEq hev).deriv]
    change (α * Real.sign u / D) * ((α - 1) * |u| ^ (α - 1 - 1) * -Real.sign u) =
      -α * (α - 1) * |u| ^ (α - 2) / D
    rw [show α - 1 - 1 = α - 2 by ring]
    calc
      (α * Real.sign u / D) * ((α - 1) * |u| ^ (α - 2) * -Real.sign u)
          = -α * (α - 1) * |u| ^ (α - 2) * Real.sign u ^ 2 / D := by ring
      _ = -α * (α - 1) * |u| ^ (α - 2) / D := by rw [hsgn_sq, mul_one]
  have h01 :
      deriv (fun t : ℝ ↦ logLikScore (esepParamDensity α) (τ + t • coordBasis 1) x 0) 0 =
        -α ^ 2 * |u| ^ (α - 1) * Real.sign u / (D * σ) := by
    let C0 : ℝ := α * |u| ^ (α - 1) * Real.sign u / (√2 * s) ^ α
    have hev : (fun t : ℝ ↦ logLikScore (esepParamDensity α) (τ + t • coordBasis 1) x 0) =ᶠ[𝓝 0]
        fun t : ℝ ↦ C0 * (σ + 1 * t) ^ (-α) := by
      filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr hσ_pos)] with t (ht : -σ < t)
      rw [(logLikScore_esepParamDensity hα (hscore_t1 ht) x).1]
      simp only [PiLp.add_apply, PiLp.smul_apply, coordBasis_apply, Fin.reduceEq, ↓reduceIte,
        smul_eq_mul, mul_zero, mul_one, add_zero]
      have hs1_pos : 0 < σ + t := by linarith
      dsimp [C0, u, s, σ]
      simp only [one_mul]
      rw [Real.mul_rpow (by positivity) hs1_pos.le, Real.rpow_neg hs1_pos.le]; ring
    rw [((hd_lin_rpow C0 σ 1 (-α) hσ_pos.ne').congr_of_eventuallyEq hev).deriv]
    change C0 * (-α * σ ^ (-α - 1) * 1) = -α ^ 2 * |u| ^ (α - 1) * Real.sign u / (D * σ)
    rw [hrpow_m1 σ hσ_pos, hD_σ]; dsimp [C0]; field_simp [h1_s, h2_σ, hσ_pos.ne']
  have h02 :
      deriv (fun t : ℝ ↦ logLikScore (esepParamDensity α) (τ + t • coordBasis 2) x 0) 0 =
        α ^ 2 * |u| ^ (α - 1) / (D * s) := by
    let C0 : ℝ := α * |u| ^ (α - 1) * Real.sign u / (√2 * σ) ^ α
    have hev : (fun t : ℝ ↦ logLikScore (esepParamDensity α) (τ + t • coordBasis 2) x 0) =ᶠ[𝓝 0]
        fun t : ℝ ↦ C0 * (s + (-Real.sign u) * t) ^ (-α) := by
      filter_upwards [hopen2.mem_nhds (by simpa using hτ.2)] with t ht
      rw [(logLikScore_esepParamDensity hα (hscore_t2 ht) x).1]
      simp only [PiLp.add_apply, PiLp.smul_apply, coordBasis_apply, Fin.reduceEq, ↓reduceIte,
        smul_eq_mul, mul_zero, mul_one, add_zero]
      have hs_t_pos : 0 < s + (-Real.sign u) * t := by rw [← hs_lin]; exact skewScaleFactor_pos ht u
      have hmul : √2 * skewScaleFactor (τ 2 + t) (x - τ 0) * τ 1 =
          (√2 * σ) * (s + (-Real.sign u) * t) := by
        rw [skewScaleFactor_def, ← hs_lin]; dsimp [u, σ]; ring
      dsimp [C0, u, σ]
      rw [hmul, Real.mul_rpow (by positivity) hs_t_pos.le, Real.rpow_neg hs_t_pos.le]; ring
    rw [((hd_lin_rpow C0 s (-Real.sign u) (-α) hs_pos.ne').congr_of_eventuallyEq hev).deriv]
    change C0 * (-α * s ^ (-α - 1) * -Real.sign u) = α ^ 2 * |u| ^ (α - 1) / (D * s)
    rw [hrpow_m1 s hs_pos, hD_ε]; dsimp [C0]; field_simp [h1_ε, h2_ε, hs_pos.ne']
    exact hsgn_sq
  have h10 :
      deriv (fun t : ℝ ↦ logLikScore (esepParamDensity α) (τ + t • coordBasis 0) x 1) 0 =
        -α ^ 2 * |u| ^ (α - 1) * Real.sign u / (D * σ) := by
    have hev : (fun t : ℝ ↦ logLikScore (esepParamDensity α) (τ + t • coordBasis 0) x 1) =ᶠ[𝓝 0]
        fun t : ℝ ↦ -1 / σ + (α / (D * σ)) * (|u| + (-Real.sign u) * t) ^ α := by
      filter_upwards [hsgn_t0, habs_t0] with t ht1 ht2
      rw [(logLikScore_esepParamDensity hα (hscore_t0 t) x).2.1]
      simp only [PiLp.add_apply, PiLp.smul_apply, coordBasis_apply, ↓reduceIte, Fin.reduceEq,
        smul_eq_mul, mul_one, mul_zero, add_zero]
      rw [ht2, skewScaleFactor_def, ht1, hu_lin]
      dsimp [D, s, σ, u]
      have hskew_eq : 1 - Real.sign (x - τ 0) * τ 2 = skewScaleFactor (τ 2) (x - τ 0) := by
        rw [skewScaleFactor_def]
      rw [hskew_eq]; ring
    have hd1 := (hasDerivAt_const (0 : ℝ) (-1 / σ)).fun_add
      (hd_lin_rpow (α / (D * σ)) |u| (-Real.sign u) α habs_pos.ne')
    rw [(hd1.congr_of_eventuallyEq hev).deriv]
    change 0 + (α / (D * σ)) * (α * |u| ^ (α - 1) * -Real.sign u) =
      -α ^ 2 * |u| ^ (α - 1) * Real.sign u / (D * σ)
    ring
  have h11 :
      deriv (fun t : ℝ ↦ logLikScore (esepParamDensity α) (τ + t • coordBasis 1) x 1) 0 =
        1 / σ ^ 2 - α * (α + 1) * |u| ^ α / (D * σ ^ 2) := by
    let C1 : ℝ := α * |u| ^ α / (√2 * s) ^ α
    have hev : (fun t : ℝ ↦ logLikScore (esepParamDensity α) (τ + t • coordBasis 1) x 1) =ᶠ[𝓝 0]
        fun t : ℝ ↦ -(σ + t)⁻¹ + C1 * (σ + 1 * t) ^ (-α - 1) := by
      filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr hσ_pos)] with t (ht : -σ < t)
      rw [(logLikScore_esepParamDensity hα (hscore_t1 ht) x).2.1]
      simp only [PiLp.add_apply, PiLp.smul_apply, coordBasis_apply, Fin.reduceEq, ↓reduceIte,
        smul_eq_mul, mul_zero, mul_one, add_zero]
      have hs1_pos : 0 < σ + t := by linarith
      dsimp [C1, u, s, σ]
      have hs1_pow_ne : (τ 1 + t) ^ α ≠ 0 := (Real.rpow_pos_of_pos hs1_pos α).ne'
      simp only [one_mul]
      rw [hrpow_m1 (τ 1 + t) hs1_pos, Real.mul_rpow (by positivity) hs1_pos.le]
      field_simp [h1_s, hs1_pos.ne', hs1_pow_ne]; dsimp [σ]; ring
    have hd1 : HasDerivAt (fun t : ℝ ↦ -(σ + t)⁻¹) ((σ ^ 2)⁻¹) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ σ + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add σ
      have h2 := (h1.inv (by simpa using hσ_pos.ne')).neg
      have h3 : -(-(1 : ℝ) / (σ + 0) ^ 2) = (σ ^ 2)⁻¹ := by simp [neg_div]
      exact h2.congr_deriv h3
    rw [((hd1.fun_add (hd_lin_rpow C1 σ 1 (-α - 1) hσ_pos.ne')).congr_of_eventuallyEq hev).deriv]
    change (σ ^ 2)⁻¹ + C1 * ((-α - 1) * σ ^ (-α - 1 - 1) * 1) =
      1 / σ ^ 2 - α * (α + 1) * |u| ^ α / (D * σ ^ 2)
    rw [hrpow_m2 σ hσ_pos, hD_σ]; dsimp [C1]; field_simp [h1_s, h2_σ, hσ_pos.ne']; ring
  have h12 :
      deriv (fun t : ℝ ↦ logLikScore (esepParamDensity α) (τ + t • coordBasis 2) x 1) 0 =
        α ^ 2 * |u| ^ α * Real.sign u / (D * σ * s) := by
    let C1 : ℝ := α * |u| ^ α / ((√2 * σ) ^ α * σ)
    have hev : (fun t : ℝ ↦ logLikScore (esepParamDensity α) (τ + t • coordBasis 2) x 1) =ᶠ[𝓝 0]
        fun t : ℝ ↦ -1 / σ + C1 * (s + (-Real.sign u) * t) ^ (-α) := by
      filter_upwards [hopen2.mem_nhds (by simpa using hτ.2)] with t ht
      rw [(logLikScore_esepParamDensity hα (hscore_t2 ht) x).2.1]
      simp only [PiLp.add_apply, PiLp.smul_apply, coordBasis_apply, Fin.reduceEq, ↓reduceIte,
        smul_eq_mul, mul_zero, mul_one, add_zero]
      have hs_t_pos : 0 < s + (-Real.sign u) * t := by rw [← hs_lin]; exact skewScaleFactor_pos ht u
      have hmul : √2 * skewScaleFactor (τ 2 + t) (x - τ 0) * τ 1 =
          (√2 * σ) * (s + (-Real.sign u) * t) := by
        rw [skewScaleFactor_def, ← hs_lin]; dsimp [u, σ]; ring
      dsimp [C1, u, σ]
      rw [hmul, Real.mul_rpow (by positivity) hs_t_pos.le, Real.rpow_neg hs_t_pos.le]; ring
    have hd2 := (hasDerivAt_const (0 : ℝ) (-1 / σ)).fun_add
      (hd_lin_rpow C1 s (-Real.sign u) (-α) hs_pos.ne')
    rw [(hd2.congr_of_eventuallyEq hev).deriv]
    change 0 + C1 * (-α * s ^ (-α - 1) * -Real.sign u) = α ^ 2 * |u| ^ α * Real.sign u / (D * σ * s)
    rw [hrpow_m1 s hs_pos, hD_ε]; dsimp [C1]; field_simp [h1_ε, h2_ε, hσ_pos.ne', hs_pos.ne']; ring
  have h20 :
      deriv (fun t : ℝ ↦ logLikScore (esepParamDensity α) (τ + t • coordBasis 0) x 2) 0 =
        α ^ 2 * |u| ^ (α - 1) / (D * s) := by
    have hev : (fun t : ℝ ↦ logLikScore (esepParamDensity α) (τ + t • coordBasis 0) x 2) =ᶠ[𝓝 0]
        fun t : ℝ ↦ (-(α * Real.sign u / (D * s))) * (|u| + (-Real.sign u) * t) ^ α := by
      filter_upwards [hsgn_t0, habs_t0] with t ht1 ht2
      rw [(logLikScore_esepParamDensity hα (hscore_t0 t) x).2.2]
      simp only [PiLp.add_apply, PiLp.smul_apply, coordBasis_apply, ↓reduceIte, Fin.reduceEq,
        smul_eq_mul, mul_one, mul_zero, add_zero]
      rw [ht2, skewScaleFactor_def, ht1, hu_lin]
      dsimp [D, s, σ, u]
      have hskew_eq : 1 - Real.sign (x - τ 0) * τ 2 = skewScaleFactor (τ 2) (x - τ 0) := by
        rw [skewScaleFactor_def]
      rw [hskew_eq]; ring
    have hd2 := hd_lin_rpow (-(α * Real.sign u / (D * s))) |u| (-Real.sign u) α habs_pos.ne'
    rw [(hd2.congr_of_eventuallyEq hev).deriv]
    change -(α * Real.sign u / (D * s)) * (α * |u| ^ (α - 1) * -Real.sign u) =
      α ^ 2 * |u| ^ (α - 1) / (D * s)
    calc
      -(α * Real.sign u / (D * s)) * (α * |u| ^ (α - 1) * -Real.sign u)
          = α ^ 2 * |u| ^ (α - 1) * Real.sign u ^ 2 / (D * s) := by ring
      _ = α ^ 2 * |u| ^ (α - 1) / (D * s) := by rw [hsgn_sq, mul_one]
  have h21 :
      deriv (fun t : ℝ ↦ logLikScore (esepParamDensity α) (τ + t • coordBasis 1) x 2) 0 =
        α ^ 2 * |u| ^ α * Real.sign u / (D * σ * s) := by
    let C2 : ℝ := -(α * |u| ^ α * Real.sign u / ((√2 * s) ^ α * s))
    have hev : (fun t : ℝ ↦ logLikScore (esepParamDensity α) (τ + t • coordBasis 1) x 2) =ᶠ[𝓝 0]
        fun t : ℝ ↦ C2 * (σ + 1 * t) ^ (-α) := by
      filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr hσ_pos)] with t (ht : -σ < t)
      rw [(logLikScore_esepParamDensity hα (hscore_t1 ht) x).2.2]
      simp only [PiLp.add_apply, PiLp.smul_apply, coordBasis_apply, Fin.reduceEq, ↓reduceIte,
        smul_eq_mul, mul_zero, mul_one, add_zero]
      have hs1_pos : 0 < σ + t := by linarith
      dsimp [C2, u, s, σ]
      simp only [one_mul]
      rw [Real.mul_rpow (by positivity) hs1_pos.le, Real.rpow_neg hs1_pos.le]; ring
    rw [((hd_lin_rpow C2 σ 1 (-α) hσ_pos.ne').congr_of_eventuallyEq hev).deriv]
    change C2 * (-α * σ ^ (-α - 1) * 1) = α ^ 2 * |u| ^ α * Real.sign u / (D * σ * s)
    rw [hrpow_m1 σ hσ_pos, hD_σ]; dsimp [C2]; field_simp [h1_s, h2_σ, hσ_pos.ne', hs_pos.ne']
  have h22 :
      deriv (fun t : ℝ ↦ logLikScore (esepParamDensity α) (τ + t • coordBasis 2) x 2) 0 =
        -α * (α + 1) * |u| ^ α / (D * s ^ 2) := by
    let C2 : ℝ := -(α * |u| ^ α * Real.sign u / (√2 * σ) ^ α)
    have hev : (fun t : ℝ ↦ logLikScore (esepParamDensity α) (τ + t • coordBasis 2) x 2) =ᶠ[𝓝 0]
        fun t : ℝ ↦ C2 * (s + (-Real.sign u) * t) ^ (-α - 1) := by
      filter_upwards [hopen2.mem_nhds (by simpa using hτ.2)] with t ht
      rw [(logLikScore_esepParamDensity hα (hscore_t2 ht) x).2.2]
      simp only [PiLp.add_apply, PiLp.smul_apply, coordBasis_apply, Fin.reduceEq, ↓reduceIte,
        smul_eq_mul, mul_zero, mul_one, add_zero]
      have hs_t_pos : 0 < s + (-Real.sign u) * t := by rw [← hs_lin]; exact skewScaleFactor_pos ht u
      have hskew_t : skewScaleFactor (τ 2 + t) (x - τ 0) = s + (-Real.sign u) * t := by
        rw [skewScaleFactor_def, ← hs_lin]
      rw [hskew_t]
      dsimp [C2, u, σ]
      have hmul : √2 * (s + (-Real.sign (x - τ 0)) * t) * τ 1 =
          (√2 * τ 1) * (s + (-Real.sign (x - τ 0)) * t) := by ring
      have hs_t_pow_ne : (s + (-Real.sign (x - τ 0)) * t) ^ α ≠ 0 :=
        (Real.rpow_pos_of_pos hs_t_pos α).ne'
      rw [hmul, hrpow_m1 (s + (-Real.sign (x - τ 0)) * t) hs_t_pos,
        Real.mul_rpow (by positivity) hs_t_pos.le]
      field_simp [h1_ε, hs_t_pos.ne', hs_t_pow_ne]; dsimp [u]; ring
    rw [((hd_lin_rpow C2 s (-Real.sign u) (-α - 1) hs_pos.ne').congr_of_eventuallyEq hev).deriv]
    change C2 * ((-α - 1) * s ^ (-α - 1 - 1) * -Real.sign u) = -α * (α + 1) * |u| ^ α / (D * s ^ 2)
    rw [hrpow_m2 s hs_pos, hD_ε]; dsimp [C2]; field_simp [h1_ε, h2_ε, hs_pos.ne']
    rw [hsgn_sq]; ring
  ext j k
  rw [logLikHessian_apply, partialDeriv₂_eq_deriv_score_of_off_seam hα hτ hx j k]
  fin_cases j <;> fin_cases k
  · exact h00
  · exact h01
  · exact h02
  · exact h10
  · exact h11
  · exact h12
  · exact h20
  · exact h21
  · exact h22

/-- Unified signed/unsigned half-line ESEP moment identity for `0 < σ`, `ε ∈ (-1, 1)`, `0 < α`,
`-1 < r`, `k : ℕ`, and `m : ℝ`. -/
private theorem integrable_and_integral_esep_kernel {θ σ ε α r : ℝ} (hσ : 0 < σ)
    (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) (hr : -1 < r) (k : ℕ) (m : ℝ) :
    let f : ℝ → ℝ := fun x ↦
      esepPDFReal θ σ ε α x * (|x - θ| ^ r * Real.sign (x - θ) ^ k /
        skewScaleFactor ε (x - θ) ^ m)
    Integrable f ∧
      ∫ x, f x =
        (2 : ℝ) ^ (r / 2) * σ ^ r * Real.Gamma ((r + 1) / α) *
          ((-1 : ℝ) ^ k * (1 + ε) ^ (r + 1 - m) + (1 - ε) ^ (r + 1 - m)) /
            (2 * Real.Gamma α⁻¹) := by
  intro f
  have h1 : 0 < 1 + ε := by linarith [hε.1]
  have h2 : 0 < 1 - ε := by linarith [hε.2]
  have hG : Real.Gamma α⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (inv_pos.mpr hα)).ne'
  have hbranch {s : ℝ} (hs : 0 < s) :
      IntegrableOn
        (fun y : ℝ ↦ α / (2 * √2 * σ * Real.Gamma α⁻¹) *
          Real.exp (-((y / (√2 * s * σ)) ^ α)) * y ^ r) (Ioi 0) ∧
      (∫ y in Ioi (0 : ℝ), α / (2 * √2 * σ * Real.Gamma α⁻¹) *
          Real.exp (-((y / (√2 * s * σ)) ^ α)) * y ^ r) =
        (2 : ℝ) ^ (r / 2) * σ ^ r * Real.Gamma ((r + 1) / α) * s ^ (r + 1) /
          (2 * Real.Gamma α⁻¹) := by
    let scale := √2 * s * σ
    have hscale : 0 < scale := by positivity
    let β := scale ^ (-α)
    have hβ : 0 < β := Real.rpow_pos_of_pos hscale _
    let c := α / (2 * √2 * σ * Real.Gamma α⁻¹)
    have hcongr : EqOn
        (fun y : ℝ ↦ c * Real.exp (-((y / scale) ^ α)) * y ^ r)
        (fun y : ℝ ↦ c * (y ^ r * Real.exp (-β * y ^ α))) (Ioi 0) := fun y (hy : 0 < y) ↦ by
      dsimp only
      have hdiv : (y / scale) ^ α = β * y ^ α := by
        rw [div_eq_mul_inv, Real.mul_rpow hy.le (inv_nonneg.mpr hscale.le),
          Real.inv_rpow hscale.le, ← Real.rpow_neg hscale.le, mul_comm]
      rw [hdiv, neg_mul]; ring
    have hint := (integrableOn_rpow_mul_exp_neg_mul_rpow_Ioi hβ hr hα).const_mul c
    refine ⟨IntegrableOn.congr_fun hint (fun y hy ↦ (hcongr hy).symm) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_rpow_mul_exp_neg_mul_rpow_Ioi hβ hr hα]
    have hβpow : β ^ ((r + 1) / α) = (scale ^ (r + 1))⁻¹ := by
      dsimp only [β]
      rw [← Real.rpow_mul hscale.le,
        show -α * ((r + 1) / α) = -(r + 1) by field_simp, Real.rpow_neg hscale.le]
    have hscalepow : scale ^ (r + 1) = √2 * (2 : ℝ) ^ (r / 2) * s ^ (r + 1) * σ * σ ^ r := by
      dsimp only [scale]
      rw [Real.mul_rpow (by positivity) hσ.le, Real.mul_rpow (by positivity) hs.le,
        Real.rpow_add_one hσ.ne', Real.rpow_add_one (Real.sqrt_pos.mpr two_pos).ne',
        Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le]
      ring_nf
    rw [hβpow, div_eq_mul_inv, mul_inv, inv_inv, hscalepow]; dsimp only [c]; field_simp
  obtain ⟨hint_neg, hval_neg⟩ := hbranch h1
  obtain ⟨hint_pos, hval_pos⟩ := hbranch h2
  let c1 : ℝ := (-1 : ℝ) ^ k / (1 + ε) ^ m
  let c2 : ℝ := 1 / (1 - ε) ^ m
  have hcongr_neg : EqOn (fun y ↦ f (θ - y))
      (fun y ↦ c1 * (α / (2 * √2 * σ * Real.Gamma α⁻¹) *
        Real.exp (-((y / (√2 * (1 + ε) * σ)) ^ α)) * y ^ r)) (Ioi 0) := fun y (hy : 0 < y) ↦ by
    dsimp only [f, c1]
    rw [esepPDFReal_of_lt hσ hε hα (sub_lt_self θ hy), show θ - (θ - y) = y by ring,
      show θ - y - θ = -y by ring, abs_neg, abs_of_pos hy,
      Real.sign_of_neg (neg_lt_zero.mpr hy), skewScaleFactor_of_neg (neg_lt_zero.mpr hy)]
    ring
  have hcongr_pos : EqOn (fun y ↦ f (θ + y))
      (fun y ↦ c2 * (α / (2 * √2 * σ * Real.Gamma α⁻¹) *
        Real.exp (-((y / (√2 * (1 - ε) * σ)) ^ α)) * y ^ r)) (Ioi 0) := fun y (hy : 0 < y) ↦ by
    dsimp only [f, c2]
    rw [esepPDFReal_of_ge hσ hε hα (le_add_of_nonneg_right hy.le), show θ + y - θ = y by ring,
      abs_of_pos hy, Real.sign_of_pos hy, one_pow, skewScaleFactor_of_pos hy]
    ring
  obtain ⟨hf_int, hf_eq⟩ := integrable_and_integral_eq_add_Ioi θ
    (IntegrableOn.congr_fun (hint_neg.const_mul c1) (fun y hy ↦ (hcongr_neg hy).symm)
      measurableSet_Ioi)
    (IntegrableOn.congr_fun (hint_pos.const_mul c2) (fun y hy ↦ (hcongr_pos hy).symm)
      measurableSet_Ioi)
  refine ⟨hf_int, ?_⟩
  rw [hf_eq, setIntegral_congr_fun measurableSet_Ioi hcongr_neg,
    setIntegral_congr_fun measurableSet_Ioi hcongr_pos, integral_const_mul, integral_const_mul,
    hval_neg, hval_pos, Real.rpow_sub h1, Real.rpow_sub h2]
  dsimp only [c1, c2]; ring

attribute [local fun_prop] measurable_real_sign in
/-- **ESEP Fisher information and Bartlett score identity (`1 < α`)**: for `1 < α` and
`τ = (θ, σ, ε) ∈ esepParamSpace`, both `-E_τ[∇² log f(X; τ)]` and
`E_τ[∇ log f(X; τ) ∇ log f(X; τ)ᵀ]` equal `esepSingleFisherMatrix σ ε α`, with centered
square-integrable score. -/
theorem fisherInfoMatrix_esepParamDensity {α : ℝ} (hα : 1 < α)
    {τ : EuclideanSpace ℝ (Fin 3)} (hτ : τ ∈ esepParamSpace) :
    let μ := paramMeasure (esepParamDensity α) volume τ
    fisherInfoMatrix (esepParamDensity α) volume τ = esepSingleFisherMatrix (τ 1) (τ 2) α ∧
      MemLp (logLikScore (esepParamDensity α) τ) 2 μ ∧
      ∫ x, logLikScore (esepParamDensity α) τ x ∂μ = 0 ∧
      (∀ j k, Integrable (fun x ↦ logLikHessian (esepParamDensity α) τ x j k) μ) ∧
      (∀ j k, ∫ x, logLikScore (esepParamDensity α) τ x j *
        logLikScore (esepParamDensity α) τ x k ∂μ =
          esepSingleFisherMatrix (τ 1) (τ 2) α j k) := by
  intro μ
  have hα_pos : 0 < α := by linarith
  have hσ : 0 < τ 1 := hτ.1
  have hε : τ 2 ∈ Ioo (-1) 1 := hτ.2
  have h1 : 0 < 1 + τ 2 := by linarith [hε.1]
  have h2 : 0 < 1 - τ 2 := by linarith [hε.2]
  have h1mε2 : 1 - τ 2 ^ 2 ≠ 0 := by
    have hsq : τ 2 ^ 2 < 1 := by nlinarith [hε.1, hε.2]
    linarith
  have hG : Real.Gamma α⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (inv_pos.mpr hα_pos)).ne'
  have hG1 : Real.Gamma (1 + α⁻¹) = α⁻¹ * Real.Gamma α⁻¹ := by
    rw [add_comm, Real.Gamma_add_one (inv_ne_zero hα_pos.ne')]
  have hG2 : Real.Gamma (2 + α⁻¹) = (1 + α⁻¹) * Real.Gamma (1 + α⁻¹) := by
    rw [show 2 + α⁻¹ = (1 + α⁻¹) + 1 by ring, Real.Gamma_add_one (by positivity)]
  have hG2m : Real.Gamma (2 - α⁻¹) = (1 - α⁻¹) * Real.Gamma (1 - α⁻¹) := by
    have hpos : 0 < 1 - α⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hα)
    rw [show 2 - α⁻¹ = (1 - α⁻¹) + 1 by ring, Real.Gamma_add_one hpos.ne']
  have hsqrt2_pow (c : ℝ) : (√2) ^ c = (2 : ℝ) ^ (c / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le]; ring_nf
  have hD_split (x : ℝ) :
      (√2 * skewScaleFactor (τ 2) (x - τ 0) * τ 1) ^ α =
        (2 : ℝ) ^ (α / 2) * τ 1 ^ α * skewScaleFactor (τ 2) (x - τ 0) ^ α := by
    have hs := skewScaleFactor_pos hε (x - τ 0)
    rw [Real.mul_rpow (by positivity) hσ.le, Real.mul_rpow (by positivity) hs.le, hsqrt2_pow]
    ring
  have hμ_eq : μ = esepMeasure (τ 0) (τ 1) (τ 2) α := rfl
  have hkern (C r : ℝ) (hr : -1 < r) (k : ℕ) (m : ℝ) :
      Integrable (fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x *
        (C * (|x - τ 0| ^ r * Real.sign (x - τ 0) ^ k / skewScaleFactor (τ 2) (x - τ 0) ^ m))) ∧
      ∫ x, esepPDFReal (τ 0) (τ 1) (τ 2) α x *
        (C * (|x - τ 0| ^ r * Real.sign (x - τ 0) ^ k / skewScaleFactor (τ 2) (x - τ 0) ^ m)) =
        C * ((2 : ℝ) ^ (r / 2) * τ 1 ^ r * Real.Gamma ((r + 1) / α) *
          ((-1 : ℝ) ^ k * (1 + τ 2) ^ (r + 1 - m) + (1 - τ 2) ^ (r + 1 - m)) /
            (2 * Real.Gamma α⁻¹)) := by
    obtain ⟨hi, hv⟩ := integrable_and_integral_esep_kernel hσ hε hα_pos hr k m
    have hfun : (fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x *
        (C * (|x - τ 0| ^ r * Real.sign (x - τ 0) ^ k / skewScaleFactor (τ 2) (x - τ 0) ^ m))) =
        fun x ↦ C * (esepPDFReal (τ 0) (τ 1) (τ 2) α x *
          (|x - τ 0| ^ r * Real.sign (x - τ 0) ^ k / skewScaleFactor (τ 2) (x - τ 0) ^ m)) := by
      ext x; ring
    rw [hfun, integral_const_mul, hv]
    exact ⟨hi.const_mul C, rfl⟩
  have hone_int : Integrable (fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x * (1 : ℝ)) := by
    simpa using integrable_esepPDFReal (τ 0) (τ 1) (τ 2) α
  have hone_val : ∫ x, esepPDFReal (τ 0) (τ 1) (τ 2) α x * (1 : ℝ) = 1 := by
    simpa using integral_esepPDFReal hσ hε hα_pos
  have h2pow (a b : ℝ) : (2 : ℝ) ^ a / (2 : ℝ) ^ b = (2 : ℝ) ^ (a - b) :=
    (Real.rpow_sub two_pos a b).symm
  have hσpow (a b : ℝ) : τ 1 ^ a / τ 1 ^ b = τ 1 ^ (a - b) :=
    (Real.rpow_sub hσ a b).symm
  have hskew_sym : (1 + τ 2) ^ (-1 : ℝ) + (1 - τ 2) ^ (-1 : ℝ) = 2 / (1 - τ 2 ^ 2) := by
    rw [Real.rpow_neg_one, Real.rpow_neg_one]; field_simp [h1.ne', h2.ne', h1mε2]; ring
  have hs0_eq (x : ℝ) : logLikScore (esepParamDensity α) τ x 0 =
      (α / ((2 : ℝ) ^ (α / 2) * τ 1 ^ α)) *
        (|x - τ 0| ^ (α - 1) * Real.sign (x - τ 0) ^ 1 / skewScaleFactor (τ 2) (x - τ 0) ^ α) := by
    rw [(logLikScore_esepParamDensity hα hτ x).1, hD_split]; simp only [pow_one]; ring
  have hs1_eq (x : ℝ) : logLikScore (esepParamDensity α) τ x 1 =
      -1 / τ 1 + (α / ((2 : ℝ) ^ (α / 2) * τ 1 ^ (α + 1))) *
        (|x - τ 0| ^ α * Real.sign (x - τ 0) ^ 0 / skewScaleFactor (τ 2) (x - τ 0) ^ α) := by
    rw [(logLikScore_esepParamDensity hα hτ x).2.1, hD_split, Real.rpow_add_one hσ.ne']
    simp only [pow_zero, mul_one]; ring
  have hs2_eq (x : ℝ) : logLikScore (esepParamDensity α) τ x 2 =
      (-(α / ((2 : ℝ) ^ (α / 2) * τ 1 ^ α))) *
        (|x - τ 0| ^ α * Real.sign (x - τ 0) ^ 1 / skewScaleFactor (τ 2) (x - τ 0) ^ (α + 1)) := by
    rw [(logLikScore_esepParamDensity hα hτ x).2.2, hD_split,
      Real.rpow_add_one (skewScaleFactor_pos hε _).ne']
    simp only [pow_one]; ring
  obtain ⟨hi_s0, hv_s0⟩ := hkern (α / ((2 : ℝ) ^ (α / 2) * τ 1 ^ α)) (α - 1) (by linarith) 1 α
  obtain ⟨hi_t1, hv_t1⟩ := hkern (α / ((2 : ℝ) ^ (α / 2) * τ 1 ^ (α + 1))) α (by linarith) 0 α
  obtain ⟨hi_s2, hv_s2⟩ := hkern (-(α / ((2 : ℝ) ^ (α / 2) * τ 1 ^ α))) α (by linarith) 1 (α + 1)
  have hint_s0 : ∫ x, logLikScore (esepParamDensity α) τ x 0 ∂μ = 0 := by
    rw [hμ_eq, integral_esepMeasure_eq]; simp_rw [smul_eq_mul, hs0_eq, hv_s0]; simp [sub_self]
  have hint_s1 : ∫ x, logLikScore (esepParamDensity α) τ x 1 ∂μ = 0 := by
    rw [hμ_eq, integral_esepMeasure_eq]
    have hcongr : (fun x : ℝ ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x •
        logLikScore (esepParamDensity α) τ x 1) =
        fun x ↦ (-1 / τ 1) * (esepPDFReal (τ 0) (τ 1) (τ 2) α x * 1) +
          esepPDFReal (τ 0) (τ 1) (τ 2) α x *
            ((α / ((2 : ℝ) ^ (α / 2) * τ 1 ^ (α + 1))) *
              (|x - τ 0| ^ α * Real.sign (x - τ 0) ^ 0 /
                skewScaleFactor (τ 2) (x - τ 0) ^ α)) := by
      ext x; rw [smul_eq_mul, hs1_eq]; ring
    rw [hcongr, integral_add (hone_int.const_mul (-1 / τ 1)) hi_t1, integral_const_mul,
      hone_val, hv_t1, show (α + 1) / α = 1 + α⁻¹ by field_simp, hG1]
    simp only [pow_zero, one_mul, add_sub_cancel_left, Real.rpow_one]
    have h12 : (1 + τ 2) + (1 - τ 2) = 2 := by ring
    rw [h12, Real.rpow_add_one hσ.ne' α]
    field_simp [hσ.ne', hα_pos.ne', hG, (Real.rpow_pos_of_pos two_pos _).ne',
      (Real.rpow_pos_of_pos hσ _).ne']; ring
  have hint_s2 : ∫ x, logLikScore (esepParamDensity α) τ x 2 ∂μ = 0 := by
    rw [hμ_eq, integral_esepMeasure_eq]; simp_rw [smul_eq_mul, hs2_eq, hv_s2]; simp [sub_self]
  have hmeas_score : Measurable (logLikScore (esepParamDensity α) τ) := by
    have heq : logLikScore (esepParamDensity α) τ = fun x ↦
        toLp 2 ![logLikScore (esepParamDensity α) τ x 0,
          logLikScore (esepParamDensity α) τ x 1,
          logLikScore (esepParamDensity α) τ x 2] := by
      ext x j; fin_cases j <;> rfl
    rw [heq]; simp_rw [hs0_eq, hs1_eq, hs2_eq]
    exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun j ↦ by
      fin_cases j <;> fun_prop)
  obtain ⟨hi_00, hv_00⟩ := hkern (α ^ 2 / ((2 : ℝ) ^ α * τ 1 ^ (2 * α)))
    (2 * α - 2) (by linarith) 2 (2 * α)
  obtain ⟨hi_01b, hv_01b⟩ := hkern (α ^ 2 / ((2 : ℝ) ^ α * τ 1 ^ (2 * α + 1)))
    (2 * α - 1) (by linarith) 1 (2 * α)
  obtain ⟨hi_02, hv_02⟩ := hkern (-(α ^ 2 / ((2 : ℝ) ^ α * τ 1 ^ (2 * α))))
    (2 * α - 1) (by linarith) 2 (2 * α + 1)
  obtain ⟨hi_11b, hv_11b⟩ := hkern (α ^ 2 / ((2 : ℝ) ^ α * τ 1 ^ (2 * α + 2)))
    (2 * α) (by linarith) 0 (2 * α)
  obtain ⟨hi_12b, hv_12b⟩ := hkern (-(α ^ 2 / ((2 : ℝ) ^ α * τ 1 ^ (2 * α + 1))))
    (2 * α) (by linarith) 1 (2 * α + 1)
  obtain ⟨hi_22, hv_22⟩ := hkern (α ^ 2 / ((2 : ℝ) ^ α * τ 1 ^ (2 * α)))
    (2 * α) (by linarith) 2 (2 * α + 2)
  have hpow_2 : (2 : ℝ) ^ (α / 2) * (2 : ℝ) ^ (α / 2) = (2 : ℝ) ^ α := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  have hpow_σ : τ 1 ^ α * τ 1 ^ α = τ 1 ^ (2 * α) := by
    rw [← Real.rpow_add hσ]; congr 1; ring
  have hpow_s (x : ℝ) : skewScaleFactor (τ 2) (x - τ 0) ^ α *
      skewScaleFactor (τ 2) (x - τ 0) ^ α = skewScaleFactor (τ 2) (x - τ 0) ^ (2 * α) := by
    rw [← Real.rpow_add (skewScaleFactor_pos hε _)]; congr 1; ring
  have hpow_s1 (x : ℝ) : skewScaleFactor (τ 2) (x - τ 0) ^ α *
      skewScaleFactor (τ 2) (x - τ 0) ^ (α + 1) =
      skewScaleFactor (τ 2) (x - τ 0) ^ (2 * α + 1) := by
    rw [← Real.rpow_add (skewScaleFactor_pos hε _)]; congr 1; ring
  have hpow_a1 (x : ℝ) : |x - τ 0| ^ (α - 1) * |x - τ 0| ^ α = |x - τ 0| ^ (2 * α - 1) := by
    by_cases h0 : |x - τ 0| = 0
    · simp [h0, Real.zero_rpow (by linarith : α ≠ 0), Real.zero_rpow (by linarith : 2 * α - 1 ≠ 0)]
    · rw [← Real.rpow_add (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0))]; congr 1; ring
  have hpow_a2 (x : ℝ) : |x - τ 0| ^ α * |x - τ 0| ^ α = |x - τ 0| ^ (2 * α) := by
    by_cases h0 : |x - τ 0| = 0
    · simp [h0, Real.zero_rpow (by linarith : α ≠ 0), Real.zero_rpow (by linarith : 2 * α ≠ 0)]
    · rw [← Real.rpow_add (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0))]; congr 1; ring
  have hsqrt2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hbart_00 : Integrable (fun x ↦ logLikScore (esepParamDensity α) τ x 0 *
      logLikScore (esepParamDensity α) τ x 0) μ ∧
      ∫ x, logLikScore (esepParamDensity α) τ x 0 *
        logLikScore (esepParamDensity α) τ x 0 ∂μ = esepSingleFisherMatrix (τ 1) (τ 2) α 0 0 := by
    rw [hμ_eq, integrable_esepMeasure_iff, integral_esepMeasure_eq]
    have hcongr (x : ℝ) : esepPDFReal (τ 0) (τ 1) (τ 2) α x •
        (logLikScore (esepParamDensity α) τ x 0 * logLikScore (esepParamDensity α) τ x 0) =
        esepPDFReal (τ 0) (τ 1) (τ 2) α x * ((α ^ 2 / ((2 : ℝ) ^ α * τ 1 ^ (2 * α))) *
          (|x - τ 0| ^ (2 * α - 2) * Real.sign (x - τ 0) ^ 2 /
            skewScaleFactor (τ 2) (x - τ 0) ^ (2 * α))) := by
      rw [smul_eq_mul, hs0_eq]
      have hpa : |x - τ 0| ^ (α - 1) * |x - τ 0| ^ (α - 1) = |x - τ 0| ^ (2 * α - 2) := by
        rw [← sq, ← Real.rpow_natCast (|x - τ 0| ^ (α - 1)) 2, ← Real.rpow_mul (abs_nonneg _)]
        congr 1; ring
      calc
        esepPDFReal (τ 0) (τ 1) (τ 2) α x *
            ((α / (2 ^ (α / 2) * τ 1 ^ α) *
                (|x - τ 0| ^ (α - 1) * Real.sign (x - τ 0) ^ 1 /
                  skewScaleFactor (τ 2) (x - τ 0) ^ α)) *
              (α / (2 ^ (α / 2) * τ 1 ^ α) *
                (|x - τ 0| ^ (α - 1) * Real.sign (x - τ 0) ^ 1 /
                  skewScaleFactor (τ 2) (x - τ 0) ^ α)))
            = esepPDFReal (τ 0) (τ 1) (τ 2) α x *
                (α ^ 2 / ((2 ^ (α / 2) * 2 ^ (α / 2)) * (τ 1 ^ α * τ 1 ^ α)) *
                  ((|x - τ 0| ^ (α - 1) * |x - τ 0| ^ (α - 1)) * Real.sign (x - τ 0) ^ 2 /
                    (skewScaleFactor (τ 2) (x - τ 0) ^ α *
                      skewScaleFactor (τ 2) (x - τ 0) ^ α))) := by ring
        _ = _ := by rw [hpow_2, hpow_σ, hpa, hpow_s]
    simp_rw [hcongr]
    refine ⟨hi_00, ?_⟩
    rw [hv_00, esepSingleFisherMatrix_zero_zero,
      show (2 * α - 2 + 1) / α = 2 - α⁻¹ by field_simp; ring, hG2m,
      show 2 * α - 2 + 1 - 2 * α = (-1 : ℝ) by ring]
    simp only [even_two, Even.neg_pow, one_pow, one_mul]
    rw [hskew_sym, show (2 * α - 2) / 2 = α - 1 by ring,
      show (2 : ℝ) ^ (α - 1) = (2 : ℝ) ^ α * (2 : ℝ)⁻¹ by
        rw [← Real.rpow_neg_one, ← Real.rpow_add two_pos, sub_eq_add_neg],
      show τ 1 ^ (2 * α - 2) = τ 1 ^ (2 * α) * (τ 1 ^ 2)⁻¹ by
        rw [← Real.rpow_natCast (τ 1) 2, ← Real.rpow_neg hσ.le, ← Real.rpow_add hσ, sub_eq_add_neg]
        norm_num]
    field_simp [hσ.ne', h1mε2, hG, hα_pos.ne',
      (Real.rpow_pos_of_pos two_pos _).ne', (Real.rpow_pos_of_pos hσ _).ne']
  have hbart_01 : ∫ x, logLikScore (esepParamDensity α) τ x 0 *
      logLikScore (esepParamDensity α) τ x 1 ∂μ = esepSingleFisherMatrix (τ 1) (τ 2) α 0 1 := by
    rw [hμ_eq, integral_esepMeasure_eq]
    have hcongr (x : ℝ) : esepPDFReal (τ 0) (τ 1) (τ 2) α x •
        (logLikScore (esepParamDensity α) τ x 0 * logLikScore (esepParamDensity α) τ x 1) =
        (-1 / τ 1) * (esepPDFReal (τ 0) (τ 1) (τ 2) α x *
          ((α / ((2 : ℝ) ^ (α / 2) * τ 1 ^ α)) *
            (|x - τ 0| ^ (α - 1) * Real.sign (x - τ 0) ^ 1 /
              skewScaleFactor (τ 2) (x - τ 0) ^ α))) +
        esepPDFReal (τ 0) (τ 1) (τ 2) α x * ((α ^ 2 / ((2 : ℝ) ^ α * τ 1 ^ (2 * α + 1))) *
          (|x - τ 0| ^ (2 * α - 1) * Real.sign (x - τ 0) ^ 1 /
            skewScaleFactor (τ 2) (x - τ 0) ^ (2 * α))) := by
      rw [smul_eq_mul, hs0_eq, hs1_eq]
      have hpow_σ1 : τ 1 ^ α * τ 1 ^ (α + 1) = τ 1 ^ (2 * α + 1) := by
        rw [← Real.rpow_add hσ]; congr 1; ring
      calc
        esepPDFReal (τ 0) (τ 1) (τ 2) α x *
            (α / (2 ^ (α / 2) * τ 1 ^ α) *
                (|x - τ 0| ^ (α - 1) * Real.sign (x - τ 0) ^ 1 /
                  skewScaleFactor (τ 2) (x - τ 0) ^ α) *
              (-1 / τ 1 + α / (2 ^ (α / 2) * τ 1 ^ (α + 1)) *
                (|x - τ 0| ^ α * Real.sign (x - τ 0) ^ 0 /
                  skewScaleFactor (τ 2) (x - τ 0) ^ α)))
            = (-1 / τ 1) * (esepPDFReal (τ 0) (τ 1) (τ 2) α x *
                (α / (2 ^ (α / 2) * τ 1 ^ α) *
                  (|x - τ 0| ^ (α - 1) * Real.sign (x - τ 0) ^ 1 /
                    skewScaleFactor (τ 2) (x - τ 0) ^ α))) +
              esepPDFReal (τ 0) (τ 1) (τ 2) α x *
                (α ^ 2 / ((2 ^ (α / 2) * 2 ^ (α / 2)) * (τ 1 ^ α * τ 1 ^ (α + 1))) *
                  ((|x - τ 0| ^ (α - 1) * |x - τ 0| ^ α) * Real.sign (x - τ 0) ^ 1 /
                    (skewScaleFactor (τ 2) (x - τ 0) ^ α *
                      skewScaleFactor (τ 2) (x - τ 0) ^ α))) := by
              simp only [pow_zero, mul_one]; ring
        _ = _ := by rw [hpow_2, hpow_σ1, hpow_a1, hpow_s]
    simp_rw [hcongr]
    rw [integral_add (hi_s0.const_mul _) hi_01b, integral_const_mul, hv_s0, hv_01b]
    simp [sub_self, esepSingleFisherMatrix_def]
  have hbart_02 : ∫ x, logLikScore (esepParamDensity α) τ x 0 *
      logLikScore (esepParamDensity α) τ x 2 ∂μ = esepSingleFisherMatrix (τ 1) (τ 2) α 0 2 := by
    rw [hμ_eq, integral_esepMeasure_eq]
    have hcongr (x : ℝ) : esepPDFReal (τ 0) (τ 1) (τ 2) α x •
        (logLikScore (esepParamDensity α) τ x 0 * logLikScore (esepParamDensity α) τ x 2) =
        esepPDFReal (τ 0) (τ 1) (τ 2) α x * ((-(α ^ 2 / ((2 : ℝ) ^ α * τ 1 ^ (2 * α)))) *
          (|x - τ 0| ^ (2 * α - 1) * Real.sign (x - τ 0) ^ 2 /
            skewScaleFactor (τ 2) (x - τ 0) ^ (2 * α + 1))) := by
      rw [smul_eq_mul, hs0_eq, hs2_eq]
      calc
        esepPDFReal (τ 0) (τ 1) (τ 2) α x *
            (α / (2 ^ (α / 2) * τ 1 ^ α) *
                (|x - τ 0| ^ (α - 1) * Real.sign (x - τ 0) ^ 1 /
                  skewScaleFactor (τ 2) (x - τ 0) ^ α) *
              (-(α / (2 ^ (α / 2) * τ 1 ^ α)) *
                (|x - τ 0| ^ α * Real.sign (x - τ 0) ^ 1 /
                  skewScaleFactor (τ 2) (x - τ 0) ^ (α + 1))))
            = esepPDFReal (τ 0) (τ 1) (τ 2) α x *
                (-(α ^ 2 / ((2 ^ (α / 2) * 2 ^ (α / 2)) * (τ 1 ^ α * τ 1 ^ α))) *
                  ((|x - τ 0| ^ (α - 1) * |x - τ 0| ^ α) * Real.sign (x - τ 0) ^ 2 /
                    (skewScaleFactor (τ 2) (x - τ 0) ^ α *
                      skewScaleFactor (τ 2) (x - τ 0) ^ (α + 1)))) := by ring
        _ = _ := by rw [hpow_2, hpow_σ, hpow_a1, hpow_s1]
    simp_rw [hcongr]
    have hGamma2 : Real.Gamma 2 = 1 := by norm_num
    rw [hv_02, esepSingleFisherMatrix_zero_two,
      show (2 * α - 1 + 1) / α = 2 by field_simp; ring, hGamma2,
      show 2 * α - 1 + 1 - (2 * α + 1) = (-1 : ℝ) by ring]
    simp only [even_two, Even.neg_pow, one_pow, one_mul]
    rw [hskew_sym, show (2 * α - 1) / 2 = α - 1 / 2 by ring,
      show (2 : ℝ) ^ (α - 1 / 2) = (2 : ℝ) ^ α * (√2)⁻¹ by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos, sub_eq_add_neg],
      show τ 1 ^ (2 * α - 1) = τ 1 ^ (2 * α) * (τ 1)⁻¹ by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hσ, sub_eq_add_neg]]
    field_simp [hσ.ne', h1mε2, hG, hsqrt2,
      (Real.rpow_pos_of_pos two_pos _).ne', (Real.rpow_pos_of_pos hσ _).ne']
  have hbart_11 : Integrable (fun x ↦ logLikScore (esepParamDensity α) τ x 1 *
      logLikScore (esepParamDensity α) τ x 1) μ ∧
      ∫ x, logLikScore (esepParamDensity α) τ x 1 *
        logLikScore (esepParamDensity α) τ x 1 ∂μ = esepSingleFisherMatrix (τ 1) (τ 2) α 1 1 := by
    rw [hμ_eq, integrable_esepMeasure_iff, integral_esepMeasure_eq]
    have hcongr (x : ℝ) : esepPDFReal (τ 0) (τ 1) (τ 2) α x •
        (logLikScore (esepParamDensity α) τ x 1 * logLikScore (esepParamDensity α) τ x 1) =
        ((1 / τ 1 ^ 2) * (esepPDFReal (τ 0) (τ 1) (τ 2) α x * 1) +
        (-2 / τ 1) * (esepPDFReal (τ 0) (τ 1) (τ 2) α x *
          ((α / ((2 : ℝ) ^ (α / 2) * τ 1 ^ (α + 1))) *
            (|x - τ 0| ^ α * Real.sign (x - τ 0) ^ 0 /
              skewScaleFactor (τ 2) (x - τ 0) ^ α)))) +
        esepPDFReal (τ 0) (τ 1) (τ 2) α x * ((α ^ 2 / ((2 : ℝ) ^ α * τ 1 ^ (2 * α + 2))) *
          (|x - τ 0| ^ (2 * α) * Real.sign (x - τ 0) ^ 0 /
            skewScaleFactor (τ 2) (x - τ 0) ^ (2 * α))) := by
      rw [smul_eq_mul, hs1_eq]
      have hpow_σ2 : τ 1 ^ (α + 1) * τ 1 ^ (α + 1) = τ 1 ^ (2 * α + 2) := by
        rw [← Real.rpow_add hσ]; congr 1; ring
      calc
        esepPDFReal (τ 0) (τ 1) (τ 2) α x *
            ((-1 / τ 1 + α / (2 ^ (α / 2) * τ 1 ^ (α + 1)) *
                (|x - τ 0| ^ α * Real.sign (x - τ 0) ^ 0 /
                  skewScaleFactor (τ 2) (x - τ 0) ^ α)) *
              (-1 / τ 1 + α / (2 ^ (α / 2) * τ 1 ^ (α + 1)) *
                (|x - τ 0| ^ α * Real.sign (x - τ 0) ^ 0 /
                  skewScaleFactor (τ 2) (x - τ 0) ^ α)))
            = ((1 / τ 1 ^ 2) * (esepPDFReal (τ 0) (τ 1) (τ 2) α x * 1) +
              (-2 / τ 1) * (esepPDFReal (τ 0) (τ 1) (τ 2) α x *
                (α / (2 ^ (α / 2) * τ 1 ^ (α + 1)) *
                  (|x - τ 0| ^ α * Real.sign (x - τ 0) ^ 0 /
                    skewScaleFactor (τ 2) (x - τ 0) ^ α)))) +
              esepPDFReal (τ 0) (τ 1) (τ 2) α x *
                (α ^ 2 / ((2 ^ (α / 2) * 2 ^ (α / 2)) * (τ 1 ^ (α + 1) * τ 1 ^ (α + 1))) *
                  ((|x - τ 0| ^ α * |x - τ 0| ^ α) * Real.sign (x - τ 0) ^ 0 /
                    (skewScaleFactor (τ 2) (x - τ 0) ^ α *
                      skewScaleFactor (τ 2) (x - τ 0) ^ α))) := by
              simp only [pow_zero, mul_one]; ring
        _ = _ := by rw [hpow_2, hpow_σ2, hpow_a2, hpow_s]
    simp_rw [hcongr]
    have hi_11_12 : Integrable (fun x ↦
        (1 / τ 1 ^ 2) * (esepPDFReal (τ 0) (τ 1) (τ 2) α x * 1) +
        (-2 / τ 1) * (esepPDFReal (τ 0) (τ 1) (τ 2) α x *
          ((α / ((2 : ℝ) ^ (α / 2) * τ 1 ^ (α + 1))) *
            (|x - τ 0| ^ α * Real.sign (x - τ 0) ^ 0 /
              skewScaleFactor (τ 2) (x - τ 0) ^ α)))) :=
      (hone_int.const_mul (1 / τ 1 ^ 2)).add (hi_t1.const_mul (-2 / τ 1))
    refine ⟨hi_11_12.add hi_11b, ?_⟩
    rw [integral_add hi_11_12 hi_11b,
      integral_add (hone_int.const_mul _) (hi_t1.const_mul _),
      integral_const_mul, integral_const_mul, hone_val, hv_t1, hv_11b,
      esepSingleFisherMatrix_one_one hσ.ne' hα_pos,
      show (α + 1) / α = 1 + α⁻¹ by field_simp,
      show (2 * α + 1) / α = 2 + α⁻¹ by field_simp, hG2, hG1]
    simp only [pow_zero, one_mul, add_sub_cancel_left, Real.rpow_one]
    have h12 : (1 + τ 2) + (1 - τ 2) = 2 := by ring
    rw [h12, show (2 * α) / 2 = α by ring, Real.rpow_add_one hσ.ne' α,
      show τ 1 ^ (2 * α + 2) = τ 1 ^ (2 * α) * τ 1 ^ 2 by
        rw [← Real.rpow_natCast (τ 1) 2, ← Real.rpow_add hσ]; norm_num]
    field_simp [hσ.ne', hα_pos.ne', hG, (Real.rpow_pos_of_pos two_pos _).ne',
      (Real.rpow_pos_of_pos hσ _).ne']; ring
  have hbart_12 : ∫ x, logLikScore (esepParamDensity α) τ x 1 *
      logLikScore (esepParamDensity α) τ x 2 ∂μ = esepSingleFisherMatrix (τ 1) (τ 2) α 1 2 := by
    rw [hμ_eq, integral_esepMeasure_eq]
    have hcongr (x : ℝ) : esepPDFReal (τ 0) (τ 1) (τ 2) α x •
        (logLikScore (esepParamDensity α) τ x 1 * logLikScore (esepParamDensity α) τ x 2) =
        (-1 / τ 1) * (esepPDFReal (τ 0) (τ 1) (τ 2) α x *
          ((-(α / ((2 : ℝ) ^ (α / 2) * τ 1 ^ α))) *
            (|x - τ 0| ^ α * Real.sign (x - τ 0) ^ 1 /
              skewScaleFactor (τ 2) (x - τ 0) ^ (α + 1)))) +
        esepPDFReal (τ 0) (τ 1) (τ 2) α x * ((-(α ^ 2 / ((2 : ℝ) ^ α * τ 1 ^ (2 * α + 1)))) *
          (|x - τ 0| ^ (2 * α) * Real.sign (x - τ 0) ^ 1 /
            skewScaleFactor (τ 2) (x - τ 0) ^ (2 * α + 1))) := by
      rw [smul_eq_mul, hs1_eq, hs2_eq]
      have hpow_σ1 : τ 1 ^ (α + 1) * τ 1 ^ α = τ 1 ^ (2 * α + 1) := by
        rw [← Real.rpow_add hσ]; congr 1; ring
      calc
        esepPDFReal (τ 0) (τ 1) (τ 2) α x *
            ((-1 / τ 1 + α / (2 ^ (α / 2) * τ 1 ^ (α + 1)) *
                (|x - τ 0| ^ α * Real.sign (x - τ 0) ^ 0 /
                  skewScaleFactor (τ 2) (x - τ 0) ^ α)) *
              (-(α / (2 ^ (α / 2) * τ 1 ^ α)) *
                (|x - τ 0| ^ α * Real.sign (x - τ 0) ^ 1 /
                  skewScaleFactor (τ 2) (x - τ 0) ^ (α + 1))))
            = (-1 / τ 1) * (esepPDFReal (τ 0) (τ 1) (τ 2) α x *
                (-(α / (2 ^ (α / 2) * τ 1 ^ α)) *
                  (|x - τ 0| ^ α * Real.sign (x - τ 0) ^ 1 /
                    skewScaleFactor (τ 2) (x - τ 0) ^ (α + 1)))) +
              esepPDFReal (τ 0) (τ 1) (τ 2) α x *
                (-(α ^ 2 / ((2 ^ (α / 2) * 2 ^ (α / 2)) * (τ 1 ^ (α + 1) * τ 1 ^ α))) *
                  ((|x - τ 0| ^ α * |x - τ 0| ^ α) * Real.sign (x - τ 0) ^ 1 /
                    (skewScaleFactor (τ 2) (x - τ 0) ^ α *
                      skewScaleFactor (τ 2) (x - τ 0) ^ (α + 1)))) := by
              simp only [pow_zero, mul_one]; ring
        _ = _ := by rw [hpow_2, hpow_σ1, hpow_a2, hpow_s1]
    simp_rw [hcongr]
    rw [integral_add (hi_s2.const_mul _) hi_12b, integral_const_mul, hv_s2, hv_12b]
    simp [sub_self, esepSingleFisherMatrix_def]
  have hbart_22 : Integrable (fun x ↦ logLikScore (esepParamDensity α) τ x 2 *
      logLikScore (esepParamDensity α) τ x 2) μ ∧
      ∫ x, logLikScore (esepParamDensity α) τ x 2 *
        logLikScore (esepParamDensity α) τ x 2 ∂μ = esepSingleFisherMatrix (τ 1) (τ 2) α 2 2 := by
    rw [hμ_eq, integrable_esepMeasure_iff, integral_esepMeasure_eq]
    have hcongr (x : ℝ) : esepPDFReal (τ 0) (τ 1) (τ 2) α x •
        (logLikScore (esepParamDensity α) τ x 2 * logLikScore (esepParamDensity α) τ x 2) =
        esepPDFReal (τ 0) (τ 1) (τ 2) α x * ((α ^ 2 / ((2 : ℝ) ^ α * τ 1 ^ (2 * α))) *
          (|x - τ 0| ^ (2 * α) * Real.sign (x - τ 0) ^ 2 /
            skewScaleFactor (τ 2) (x - τ 0) ^ (2 * α + 2))) := by
      rw [smul_eq_mul, hs2_eq]
      have hps : skewScaleFactor (τ 2) (x - τ 0) ^ (α + 1) *
          skewScaleFactor (τ 2) (x - τ 0) ^ (α + 1) =
          skewScaleFactor (τ 2) (x - τ 0) ^ (2 * α + 2) := by
        rw [← Real.rpow_add (skewScaleFactor_pos hε _)]; congr 1; ring
      calc
        esepPDFReal (τ 0) (τ 1) (τ 2) α x *
            ((-(α / (2 ^ (α / 2) * τ 1 ^ α)) *
                (|x - τ 0| ^ α * Real.sign (x - τ 0) ^ 1 /
                  skewScaleFactor (τ 2) (x - τ 0) ^ (α + 1))) *
              (-(α / (2 ^ (α / 2) * τ 1 ^ α)) *
                (|x - τ 0| ^ α * Real.sign (x - τ 0) ^ 1 /
                  skewScaleFactor (τ 2) (x - τ 0) ^ (α + 1))))
            = esepPDFReal (τ 0) (τ 1) (τ 2) α x *
                (α ^ 2 / ((2 ^ (α / 2) * 2 ^ (α / 2)) * (τ 1 ^ α * τ 1 ^ α)) *
                  ((|x - τ 0| ^ α * |x - τ 0| ^ α) * Real.sign (x - τ 0) ^ 2 /
                    (skewScaleFactor (τ 2) (x - τ 0) ^ (α + 1) *
                      skewScaleFactor (τ 2) (x - τ 0) ^ (α + 1)))) := by ring
        _ = _ := by rw [hpow_2, hpow_σ, hpow_a2, hps]
    simp_rw [hcongr]
    refine ⟨hi_22, ?_⟩
    rw [hv_22, esepSingleFisherMatrix_two_two hα_pos,
      show (2 * α + 1) / α = 2 + α⁻¹ by field_simp, hG2, hG1,
      show 2 * α + 1 - (2 * α + 2) = (-1 : ℝ) by ring]
    simp only [even_two, Even.neg_pow, one_pow, one_mul]
    rw [hskew_sym, show (2 * α) / 2 = α by ring]
    field_simp [h1mε2, hG, hα_pos.ne',
      (Real.rpow_pos_of_pos two_pos _).ne', (Real.rpow_pos_of_pos hσ _).ne']
  have hmem2 : MemLp (logLikScore (esepParamDensity α) τ) 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm hmeas_score.aestronglyMeasurable]
    have hnorm_sq (x : ℝ) : ‖logLikScore (esepParamDensity α) τ x‖ ^ 2 =
        logLikScore (esepParamDensity α) τ x 0 * logLikScore (esepParamDensity α) τ x 0 +
        logLikScore (esepParamDensity α) τ x 1 * logLikScore (esepParamDensity α) τ x 1 +
        logLikScore (esepParamDensity α) τ x 2 * logLikScore (esepParamDensity α) τ x 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]; ring
    simp_rw [hnorm_sq]
    exact (hbart_00.1.add hbart_11.1).add hbart_22.1
  have hscore_zero : ∫ x, logLikScore (esepParamDensity α) τ x ∂μ = 0 := by
    have : IsProbabilityMeasure μ := isProbabilityMeasure_esepMeasure hσ hε hα_pos
    ext j
    have hj := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (hmem2.integrable one_le_two)
    change (EuclideanSpace.proj (𝕜 := ℝ) j) (∫ x, logLikScore (esepParamDensity α) τ x ∂μ) = 0
    rw [← hj]
    change ∫ x, logLikScore (esepParamDensity α) τ x j ∂μ = 0
    fin_cases j <;> dsimp only
    · exact hint_s0
    · exact hint_s1
    · exact hint_s2
  have hbart_all (j k : Fin 3) :
      ∫ x, logLikScore (esepParamDensity α) τ x j *
        logLikScore (esepParamDensity α) τ x k ∂μ =
          esepSingleFisherMatrix (τ 1) (τ 2) α j k := by
    have h10_eq : esepSingleFisherMatrix (τ 1) (τ 2) α 1 0 = 0 := by
      simp [esepSingleFisherMatrix_def]
    have h21_eq : esepSingleFisherMatrix (τ 1) (τ 2) α 2 1 = 0 := by
      simp [esepSingleFisherMatrix_def]
    have h01_eq : esepSingleFisherMatrix (τ 1) (τ 2) α 0 1 = 0 := by
      simp [esepSingleFisherMatrix_def]
    have h12_eq : esepSingleFisherMatrix (τ 1) (τ 2) α 1 2 = 0 := by
      simp [esepSingleFisherMatrix_def]
    have h20_eq : esepSingleFisherMatrix (τ 1) (τ 2) α 2 0 =
        esepSingleFisherMatrix (τ 1) (τ 2) α 0 2 := by
      rw [esepSingleFisherMatrix_two_zero, esepSingleFisherMatrix_zero_two]
    have hbart_10 : ∫ x, logLikScore (esepParamDensity α) τ x 1 *
        logLikScore (esepParamDensity α) τ x 0 ∂μ =
          esepSingleFisherMatrix (τ 1) (τ 2) α 1 0 := by
      simpa only [mul_comm, h10_eq, h01_eq] using hbart_01
    have hbart_20 : ∫ x, logLikScore (esepParamDensity α) τ x 2 *
        logLikScore (esepParamDensity α) τ x 0 ∂μ =
          esepSingleFisherMatrix (τ 1) (τ 2) α 2 0 := by
      simpa only [mul_comm, h20_eq] using hbart_02
    have hbart_21 : ∫ x, logLikScore (esepParamDensity α) τ x 2 *
        logLikScore (esepParamDensity α) τ x 1 ∂μ =
          esepSingleFisherMatrix (τ 1) (τ 2) α 2 1 := by
      simpa only [mul_comm, h21_eq, h12_eq] using hbart_12
    fin_cases j <;> fin_cases k <;> dsimp only
    · exact hbart_00.2
    · exact hbart_01
    · exact hbart_02
    · exact hbart_10
    · exact hbart_11.2
    · exact hbart_12
    · exact hbart_20
    · exact hbart_21
    · exact hbart_22.2
  obtain ⟨hi_h00, hv_h00⟩ := hkern (α * (α - 1) / ((2 : ℝ) ^ (α / 2) * τ 1 ^ α))
    (α - 2) (by linarith) 0 α
  obtain ⟨hi_h01, hv_h01⟩ := hkern (α ^ 2 / ((2 : ℝ) ^ (α / 2) * τ 1 ^ (α + 1)))
    (α - 1) (by linarith) 1 α
  obtain ⟨hi_h02, hv_h02⟩ := hkern (-(α ^ 2 / ((2 : ℝ) ^ (α / 2) * τ 1 ^ α)))
    (α - 1) (by linarith) 0 (α + 1)
  obtain ⟨hi_h11b, hv_h11b⟩ := hkern (α * (α + 1) / ((2 : ℝ) ^ (α / 2) * τ 1 ^ (α + 2)))
    α (by linarith) 0 α
  obtain ⟨hi_h12, hv_h12⟩ := hkern (-(α ^ 2 / ((2 : ℝ) ^ (α / 2) * τ 1 ^ (α + 1))))
    α (by linarith) 1 (α + 1)
  obtain ⟨hi_h22, hv_h22⟩ := hkern (α * (α + 1) / ((2 : ℝ) ^ (α / 2) * τ 1 ^ α))
    α (by linarith) 0 (α + 2)
  have hae_ne : ∀ᵐ x ∂volume, x ≠ τ 0 := by rw [ae_iff]; simp
  have hhess00 : Integrable (fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x *
      -logLikHessian (esepParamDensity α) τ x 0 0) volume ∧
      ∫ x, esepPDFReal (τ 0) (τ 1) (τ 2) α x *
        -logLikHessian (esepParamDensity α) τ x 0 0 =
        esepSingleFisherMatrix (τ 1) (τ 2) α 0 0 := by
    have hae : (fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x *
        -logLikHessian (esepParamDensity α) τ x 0 0) =ᵐ[volume]
        fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x *
          ((α * (α - 1) / ((2 : ℝ) ^ (α / 2) * τ 1 ^ α)) *
            (|x - τ 0| ^ (α - 2) * Real.sign (x - τ 0) ^ 0 /
              skewScaleFactor (τ 2) (x - τ 0) ^ α)) := by
      filter_upwards [hae_ne] with x hx
      rw [logLikHessian_esepParamDensity hα hτ hx]; dsimp; rw [hD_split]
      simp only [pow_zero, mul_one]; ring
    refine ⟨hi_h00.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, hv_h00, esepSingleFisherMatrix_zero_zero,
      show (α - 2 + 1) / α = 1 - α⁻¹ by field_simp; ring,
      show α - 2 + 1 - α = (-1 : ℝ) by ring]
    simp only [pow_zero, one_mul]
    rw [hskew_sym, show (α - 2) / 2 = α / 2 - 1 by ring,
      show (2 : ℝ) ^ (α / 2 - 1) = (2 : ℝ) ^ (α / 2) * (2 : ℝ)⁻¹ by
        rw [← Real.rpow_neg_one, ← Real.rpow_add two_pos, sub_eq_add_neg],
      show τ 1 ^ (α - 2) = τ 1 ^ α * (τ 1 ^ 2)⁻¹ by
        rw [← Real.rpow_natCast (τ 1) 2, ← Real.rpow_neg hσ.le, ← Real.rpow_add hσ, sub_eq_add_neg]
        norm_num]
    field_simp [hσ.ne', h1mε2, hG,
      (Real.rpow_pos_of_pos two_pos _).ne', (Real.rpow_pos_of_pos hσ _).ne']
  have hhess01 : Integrable (fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x *
      -logLikHessian (esepParamDensity α) τ x 0 1) volume ∧
      ∫ x, esepPDFReal (τ 0) (τ 1) (τ 2) α x *
        -logLikHessian (esepParamDensity α) τ x 0 1 =
        esepSingleFisherMatrix (τ 1) (τ 2) α 0 1 := by
    have hae : (fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x *
        -logLikHessian (esepParamDensity α) τ x 0 1) =ᵐ[volume]
        fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x *
          ((α ^ 2 / ((2 : ℝ) ^ (α / 2) * τ 1 ^ (α + 1))) *
            (|x - τ 0| ^ (α - 1) * Real.sign (x - τ 0) ^ 1 /
              skewScaleFactor (τ 2) (x - τ 0) ^ α)) := by
      filter_upwards [hae_ne] with x hx
      rw [logLikHessian_esepParamDensity hα hτ hx]; dsimp
      rw [hD_split, Real.rpow_add_one hσ.ne']
      simp only [pow_one]; ring
    refine ⟨hi_h01.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, hv_h01]; simp [sub_self, esepSingleFisherMatrix_def]
  have hhess02 : Integrable (fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x *
      -logLikHessian (esepParamDensity α) τ x 0 2) volume ∧
      ∫ x, esepPDFReal (τ 0) (τ 1) (τ 2) α x *
        -logLikHessian (esepParamDensity α) τ x 0 2 =
        esepSingleFisherMatrix (τ 1) (τ 2) α 0 2 := by
    have hae : (fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x *
        -logLikHessian (esepParamDensity α) τ x 0 2) =ᵐ[volume]
        fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x *
          ((-(α ^ 2 / ((2 : ℝ) ^ (α / 2) * τ 1 ^ α))) *
            (|x - τ 0| ^ (α - 1) * Real.sign (x - τ 0) ^ 0 /
              skewScaleFactor (τ 2) (x - τ 0) ^ (α + 1))) := by
      filter_upwards [hae_ne] with x hx
      rw [logLikHessian_esepParamDensity hα hτ hx]; dsimp
      rw [hD_split, Real.rpow_add_one (skewScaleFactor_pos hε _).ne']
      simp only [pow_zero, mul_one]; ring
    refine ⟨hi_h02.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, hv_h02, esepSingleFisherMatrix_zero_two,
      show (α - 1 + 1) / α = 1 by field_simp; ring,
      Real.Gamma_one, show α - 1 + 1 - (α + 1) = (-1 : ℝ) by ring]
    simp only [pow_zero, one_mul]
    rw [hskew_sym, show (α - 1) / 2 = α / 2 - 1 / 2 by ring,
      show (2 : ℝ) ^ (α / 2 - 1 / 2) = (2 : ℝ) ^ (α / 2) * (√2)⁻¹ by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos, sub_eq_add_neg],
      show τ 1 ^ (α - 1) = τ 1 ^ α * (τ 1)⁻¹ by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hσ, sub_eq_add_neg]]
    have hsqrt2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hσ.ne', h1mε2, hG, hsqrt2,
      (Real.rpow_pos_of_pos two_pos _).ne', (Real.rpow_pos_of_pos hσ _).ne']
  have hhess10 : Integrable (fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x *
      -logLikHessian (esepParamDensity α) τ x 1 0) volume ∧
      ∫ x, esepPDFReal (τ 0) (τ 1) (τ 2) α x *
        -logLikHessian (esepParamDensity α) τ x 1 0 =
        esepSingleFisherMatrix (τ 1) (τ 2) α 1 0 := by
    have hae : (fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x *
        -logLikHessian (esepParamDensity α) τ x 1 0) =ᵐ[volume]
        fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x *
          ((α ^ 2 / ((2 : ℝ) ^ (α / 2) * τ 1 ^ (α + 1))) *
            (|x - τ 0| ^ (α - 1) * Real.sign (x - τ 0) ^ 1 /
              skewScaleFactor (τ 2) (x - τ 0) ^ α)) := by
      filter_upwards [hae_ne] with x hx
      rw [logLikHessian_esepParamDensity hα hτ hx]; dsimp
      rw [hD_split, Real.rpow_add_one hσ.ne']
      simp only [pow_one]; ring
    refine ⟨hi_h01.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, hv_h01]; simp [sub_self, esepSingleFisherMatrix_def]
  have hhess11 : Integrable (fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x *
      -logLikHessian (esepParamDensity α) τ x 1 1) volume ∧
      ∫ x, esepPDFReal (τ 0) (τ 1) (τ 2) α x *
        -logLikHessian (esepParamDensity α) τ x 1 1 =
        esepSingleFisherMatrix (τ 1) (τ 2) α 1 1 := by
    have hae : (fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x *
        -logLikHessian (esepParamDensity α) τ x 1 1) =ᵐ[volume]
        fun x ↦ (-1 / τ 1 ^ 2) * (esepPDFReal (τ 0) (τ 1) (τ 2) α x * 1) +
          esepPDFReal (τ 0) (τ 1) (τ 2) α x *
            ((α * (α + 1) / ((2 : ℝ) ^ (α / 2) * τ 1 ^ (α + 2))) *
              (|x - τ 0| ^ α * Real.sign (x - τ 0) ^ 0 /
                skewScaleFactor (τ 2) (x - τ 0) ^ α)) := by
      filter_upwards [hae_ne] with x hx
      rw [logLikHessian_esepParamDensity hα hτ hx]; dsimp
      rw [hD_split, show α + 2 = α + ((2 : ℕ) : ℝ) by norm_num, Real.rpow_add hσ,
        Real.rpow_natCast]
      simp only [pow_zero, mul_one]; ring
    refine ⟨((hone_int.const_mul _).add hi_h11b).congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_add (hone_int.const_mul _) hi_h11b,
      integral_const_mul, hone_val, hv_h11b, esepSingleFisherMatrix_one_one hσ.ne' hα_pos,
      show (α + 1) / α = 1 + α⁻¹ by field_simp, hG1]
    simp only [pow_zero, one_mul, add_sub_cancel_left, Real.rpow_one]
    have h12 : (1 + τ 2) + (1 - τ 2) = 2 := by ring
    rw [h12, show α + 2 = α + ((2 : ℕ) : ℝ) by norm_num, Real.rpow_add hσ, Real.rpow_natCast]
    field_simp [hσ.ne', hα_pos.ne', hG, (Real.rpow_pos_of_pos two_pos _).ne',
      (Real.rpow_pos_of_pos hσ _).ne']; ring
  have hhess12 : Integrable (fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x *
      -logLikHessian (esepParamDensity α) τ x 1 2) volume ∧
      ∫ x, esepPDFReal (τ 0) (τ 1) (τ 2) α x *
        -logLikHessian (esepParamDensity α) τ x 1 2 =
        esepSingleFisherMatrix (τ 1) (τ 2) α 1 2 := by
    have hae : (fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x *
        -logLikHessian (esepParamDensity α) τ x 1 2) =ᵐ[volume]
        fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x *
          ((-(α ^ 2 / ((2 : ℝ) ^ (α / 2) * τ 1 ^ (α + 1)))) *
            (|x - τ 0| ^ α * Real.sign (x - τ 0) ^ 1 /
              skewScaleFactor (τ 2) (x - τ 0) ^ (α + 1))) := by
      filter_upwards [hae_ne] with x hx
      rw [logLikHessian_esepParamDensity hα hτ hx]; dsimp
      rw [hD_split, Real.rpow_add_one hσ.ne', Real.rpow_add_one (skewScaleFactor_pos hε _).ne']
      simp only [pow_one]; ring
    refine ⟨hi_h12.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, hv_h12]; simp [sub_self, esepSingleFisherMatrix_def]
  have hhess20 : Integrable (fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x *
      -logLikHessian (esepParamDensity α) τ x 2 0) volume ∧
      ∫ x, esepPDFReal (τ 0) (τ 1) (τ 2) α x *
        -logLikHessian (esepParamDensity α) τ x 2 0 =
        esepSingleFisherMatrix (τ 1) (τ 2) α 2 0 := by
    have hae : (fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x *
        -logLikHessian (esepParamDensity α) τ x 2 0) =ᵐ[volume]
        fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x *
          ((-(α ^ 2 / ((2 : ℝ) ^ (α / 2) * τ 1 ^ α))) *
            (|x - τ 0| ^ (α - 1) * Real.sign (x - τ 0) ^ 0 /
              skewScaleFactor (τ 2) (x - τ 0) ^ (α + 1))) := by
      filter_upwards [hae_ne] with x hx
      rw [logLikHessian_esepParamDensity hα hτ hx]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val]
      rw [hD_split, Real.rpow_add_one (skewScaleFactor_pos hε _).ne']
      simp only [pow_zero, mul_one]; ring
    refine ⟨hi_h02.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, hv_h02, esepSingleFisherMatrix_two_zero,
      show (α - 1 + 1) / α = 1 by field_simp; ring,
      Real.Gamma_one, show α - 1 + 1 - (α + 1) = (-1 : ℝ) by ring]
    simp only [pow_zero, one_mul]
    rw [hskew_sym, show (α - 1) / 2 = α / 2 - 1 / 2 by ring,
      show (2 : ℝ) ^ (α / 2 - 1 / 2) = (2 : ℝ) ^ (α / 2) * (√2)⁻¹ by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos, sub_eq_add_neg],
      show τ 1 ^ (α - 1) = τ 1 ^ α * (τ 1)⁻¹ by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hσ, sub_eq_add_neg]]
    have hsqrt2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hσ.ne', h1mε2, hG, hsqrt2,
      (Real.rpow_pos_of_pos two_pos _).ne', (Real.rpow_pos_of_pos hσ _).ne']
  have hhess21 : Integrable (fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x *
      -logLikHessian (esepParamDensity α) τ x 2 1) volume ∧
      ∫ x, esepPDFReal (τ 0) (τ 1) (τ 2) α x *
        -logLikHessian (esepParamDensity α) τ x 2 1 =
        esepSingleFisherMatrix (τ 1) (τ 2) α 2 1 := by
    have hae : (fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x *
        -logLikHessian (esepParamDensity α) τ x 2 1) =ᵐ[volume]
        fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x *
          ((-(α ^ 2 / ((2 : ℝ) ^ (α / 2) * τ 1 ^ (α + 1)))) *
            (|x - τ 0| ^ α * Real.sign (x - τ 0) ^ 1 /
              skewScaleFactor (τ 2) (x - τ 0) ^ (α + 1))) := by
      filter_upwards [hae_ne] with x hx
      rw [logLikHessian_esepParamDensity hα hτ hx]
      simp only [Fin.isValue, Matrix.cons_val]
      rw [hD_split, Real.rpow_add_one hσ.ne', Real.rpow_add_one (skewScaleFactor_pos hε _).ne']
      simp only [pow_one]; ring
    refine ⟨hi_h12.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, hv_h12]; simp [sub_self, esepSingleFisherMatrix_def]
  have hhess22 : Integrable (fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x *
      -logLikHessian (esepParamDensity α) τ x 2 2) volume ∧
      ∫ x, esepPDFReal (τ 0) (τ 1) (τ 2) α x *
        -logLikHessian (esepParamDensity α) τ x 2 2 =
        esepSingleFisherMatrix (τ 1) (τ 2) α 2 2 := by
    have hae : (fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x *
        -logLikHessian (esepParamDensity α) τ x 2 2) =ᵐ[volume]
        fun x ↦ esepPDFReal (τ 0) (τ 1) (τ 2) α x *
          ((α * (α + 1) / ((2 : ℝ) ^ (α / 2) * τ 1 ^ α)) *
            (|x - τ 0| ^ α * Real.sign (x - τ 0) ^ 0 /
              skewScaleFactor (τ 2) (x - τ 0) ^ (α + 2))) := by
      filter_upwards [hae_ne] with x hx
      rw [logLikHessian_esepParamDensity hα hτ hx]
      simp only [Fin.isValue, Matrix.cons_val]
      have hs := skewScaleFactor_pos hε (x - τ 0)
      rw [hD_split, show α + 2 = α + ((2 : ℕ) : ℝ) by norm_num, Real.rpow_add hs,
        Real.rpow_natCast]
      simp only [pow_zero, mul_one]; ring
    refine ⟨hi_h22.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, hv_h22, esepSingleFisherMatrix_two_two hα_pos,
      show (α + 1) / α = 1 + α⁻¹ by field_simp, hG1,
      show α + 1 - (α + 2) = (-1 : ℝ) by ring]
    simp only [pow_zero, one_mul]
    rw [hskew_sym]
    field_simp [h1mε2, hG, hα_pos.ne', (Real.rpow_pos_of_pos two_pos _).ne',
      (Real.rpow_pos_of_pos hσ _).ne']
  have hhess_entry (j k : Fin 3) :
      Integrable (fun x ↦ logLikHessian (esepParamDensity α) τ x j k) μ ∧
      ∫ x, -logLikHessian (esepParamDensity α) τ x j k ∂μ =
        esepSingleFisherMatrix (τ 1) (τ 2) α j k := by
    suffices hneg : Integrable (fun x ↦ -logLikHessian (esepParamDensity α) τ x j k) μ ∧
        ∫ x, -logLikHessian (esepParamDensity α) τ x j k ∂μ =
          esepSingleFisherMatrix (τ 1) (τ 2) α j k from
      ⟨by simpa using hneg.1.neg, hneg.2⟩
    rw [hμ_eq, integrable_esepMeasure_iff, integral_esepMeasure_eq]
    simp_rw [smul_eq_mul]
    fin_cases j <;> fin_cases k
    · exact hhess00
    · exact hhess01
    · exact hhess02
    · exact hhess10
    · exact hhess11
    · exact hhess12
    · exact hhess20
    · exact hhess21
    · exact hhess22
  refine ⟨?_, hmem2, hscore_zero, fun j k ↦ (hhess_entry j k).1, hbart_all⟩
  ext j k
  rw [fisherInfoMatrix_apply]
  exact (hhess_entry j k).2


end Papers.arxiv_1707_05857
