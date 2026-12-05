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
public import Papers.arxiv_1707_05857.AsymptoticESGTScore
public import Papers.arxiv_1707_05857.AsymptoticESGTSeam
public import Papers.arxiv_1707_05857.AsymptoticESGTBartlett
public import Papers.arxiv_1707_05857.AsymptoticESGTRegularity

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Asymptotic Properties of Maximum Likelihood Estimators for the ESGT and ESt Distributions

This module re-exports `Papers.arxiv_1707_05857.AsymptoticESGTFisher`,
`Papers.arxiv_1707_05857.AsymptoticESGTScore`,
`Papers.arxiv_1707_05857.AsymptoticESGTSeam`,
`Papers.arxiv_1707_05857.AsymptoticESGTBartlett`, and
`Papers.arxiv_1707_05857.AsymptoticESGTRegularity`, and completes Section 4.2 of
`arXiv:1707.05857v1` (`MCOA3.tex`, lines 497–524), establishing:

1. **Exact ESt Fisher information matrix and Bartlett identity**
   (`fisherInfoMatrix_estParamDensity`, re-exported from `AsymptoticESGTBartlett`).
2. **Full Theorem 4.1 instantiation on `ESt(θ₀, σ₀, ε₀, ν)`** (`isSeamRegularFamily_est` from
   `AsymptoticESGTRegularity` and `exists_consistent_normal_efficient_mle_est` below), together
   with `not_differentiableAt_est_score_theta_seam`, `not_isChandaRegularFamily_est`,
   `not_integrable_abs_pow_three_estMeasure_three`, and
   `counterexample_est_cond_vii_power_envelope` showing why Conditions `(iv)` and `(vii)` fail as
   printed while `IsSeamRegularFamily` holds.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology BigOperators

namespace Papers.arxiv_1707_05857

/-- For nonzero skewness `ε ≠ 0`, the `ESt(θ, σ, ε, ν)` location score is not differentiable in
`θ` across the seam `θ = x` (so Condition `(iv)` / $C^2$–$C^3$ fails at `θ = x`, motivating
`IsSeamRegularFamily` rather than `IsChandaRegularFamily`). -/
theorem not_differentiableAt_est_score_theta_seam {ν σ ε x : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    (hε : ε ∈ Ioo (-1) 1) (hε0 : ε ≠ 0) :
    ¬ DifferentiableAt ℝ
      (fun θ ↦ logLikScore (estParamDensity ν) (toLp 2 ![θ, σ, ε]) x 0) x := by
  intro hd
  have hslope := hd.hasDerivAt.tendsto_slope_zero
  have h1 : 0 < 1 + ε := by linarith [hε.1]
  have h2 : 0 < 1 - ε := by linarith [hε.2]
  have hval (θ : ℝ) :
      logLikScore (estParamDensity ν) (toLp 2 ![θ, σ, ε]) x 0 =
        ((ν + 1) / (ν * skewScaleFactor ε (x - θ) ^ 2 + ((x - θ) / σ) ^ 2)) *
          (x - θ) / σ ^ 2 := by
    have hτ : (toLp 2 ![θ, σ, ε] : EuclideanSpace ℝ (Fin 3)) ∈ estParamSpace := ⟨hσ, hε⟩
    rw [(logLikScore_estParamDensity hν hτ x).1, estWeight_def]; simp
  have hright_tend : Tendsto (fun t : ℝ ↦ -((ν + 1) / ((ν * (1 + ε) ^ 2 + (t / σ) ^ 2) *
      σ ^ 2))) (𝓝[>] 0) (𝓝 (-((ν + 1) / (ν * (1 + ε) ^ 2 * σ ^ 2)))) := by
    have hc : ContinuousAt (fun t : ℝ ↦ -((ν + 1) / ((ν * (1 + ε) ^ 2 + (t / σ) ^ 2) *
        σ ^ 2))) 0 := by
      refine ContinuousAt.neg (continuousAt_const.div ?_ (by positivity))
      exact ((continuousAt_const.add ((continuousAt_id.div_const σ).pow 2)).mul
        continuousAt_const)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hleft_tend : Tendsto (fun t : ℝ ↦ -((ν + 1) / ((ν * (1 - ε) ^ 2 + (t / σ) ^ 2) *
      σ ^ 2))) (𝓝[>] 0) (𝓝 (-((ν + 1) / (ν * (1 - ε) ^ 2 * σ ^ 2)))) := by
    have hc : ContinuousAt (fun t : ℝ ↦ -((ν + 1) / ((ν * (1 - ε) ^ 2 + (t / σ) ^ 2) *
        σ ^ 2))) 0 := by
      refine ContinuousAt.neg (continuousAt_const.div ?_ (by positivity))
      exact ((continuousAt_const.add ((continuousAt_id.div_const σ).pow 2)).mul
        continuousAt_const)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hright : Tendsto (fun t : ℝ ↦
      t⁻¹ • (logLikScore (estParamDensity ν) (toLp 2 ![x + t, σ, ε]) x 0 -
        logLikScore (estParamDensity ν) (toLp 2 ![x, σ, ε]) x 0))
      (𝓝[>] 0) (𝓝 (-((ν + 1) / (ν * (1 + ε) ^ 2 * σ ^ 2)))) := by
    refine hright_tend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hval, hval, smul_eq_mul, show x - (x + t) = -t by ring,
      skewScaleFactor_of_neg (by linarith), sub_self, mul_zero, zero_div, sub_zero]
    have hden_ne : ν * (1 + ε) ^ 2 + (-t / σ) ^ 2 ≠ 0 := by positivity
    field_simp [ht.ne', hσ.ne', hden_ne]
  have hleft : Tendsto (fun t : ℝ ↦
      (-t)⁻¹ • (logLikScore (estParamDensity ν) (toLp 2 ![x + -t, σ, ε]) x 0 -
        logLikScore (estParamDensity ν) (toLp 2 ![x, σ, ε]) x 0))
      (𝓝[>] 0) (𝓝 (-((ν + 1) / (ν * (1 - ε) ^ 2 * σ ^ 2)))) := by
    refine hleft_tend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hval, hval, smul_eq_mul, show x - (x + -t) = t by ring,
      skewScaleFactor_of_pos ht, sub_self, mul_zero, zero_div, sub_zero]
    have hden_ne : ν * (1 - ε) ^ 2 + (t / σ) ^ 2 ≠ 0 := by positivity
    field_simp [ht.ne', hσ.ne', hden_ne]
  have hpos_map : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact ht.ne'
  have hneg_map : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact neg_ne_zero.mpr ht.ne'
  have heq : -((ν + 1) / (ν * (1 + ε) ^ 2 * σ ^ 2)) =
      -((ν + 1) / (ν * (1 - ε) ^ 2 * σ ^ 2)) :=
    (tendsto_nhds_unique hright (hslope.comp hpos_map)).trans
      (tendsto_nhds_unique hleft (hslope.comp hneg_map)).symm
  rw [neg_inj] at heq
  have ha : ν * (1 + ε) ^ 2 * σ ^ 2 ≠ 0 := by positivity
  have hb : ν * (1 - ε) ^ 2 * σ ^ 2 ≠ 0 := by positivity
  field_simp [ha, hb, (by linarith : ν + 1 ≠ 0)] at heq
  ring_nf at heq
  exact hε0 (by linarith)

/-- Failure of Chanda Condition `(iv)` (`ContDiffOn ℝ 3`) for `ESt(θ₀, σ₀, ε₀, ν)` when `ε₀ ≠ 0`. -/
theorem not_isChandaRegularFamily_est {ν θ₀ σ₀ ε₀ : ℝ} (hν : 0 < ν) (hσ₀ : 0 < σ₀)
    (hε₀ : ε₀ ∈ Ioo (-1) 1) (hε0 : ε₀ ≠ 0) (ω : Set (EuclideanSpace ℝ (Fin 3)))
    (S : Set ℝ) (M : Fin 3 → Fin 3 → Fin 3 → ℝ → ℝ) :
    ¬ IsChandaRegularFamily estParamSpace ω S (estParamDensity ν) volume
      (toLp 2 ![θ₀, σ₀, ε₀]) M := by
  intro hReg
  let τ₀ : EuclideanSpace ℝ (Fin 3) := toLp 2 ![θ₀, σ₀, ε₀]
  have hτ₀_space : τ₀ ∈ estParamSpace := ⟨hσ₀, hε₀⟩
  have hpos : 0 < estParamDensity ν τ₀ θ₀ := estPDFReal_pos hσ₀ hε₀ hν θ₀
  have hθ₀_S : θ₀ ∈ S := (hReg.pos_iff_mem_support τ₀ hτ₀_space θ₀).mpr hpos
  have hcd : ContDiffOn ℝ 3 (fun τ ↦ Real.log (estParamDensity ν τ θ₀)) ω :=
    hReg.contDiffOn_log θ₀ hθ₀_S
  have hfderiv_cd : ContDiffOn ℝ 2
      (fderiv ℝ (fun τ ↦ Real.log (estParamDensity ν τ θ₀))) ω :=
    hcd.fderiv_of_isOpen hReg.isOpen_nhd (by norm_num)
  have hfderiv_diff : DifferentiableAt ℝ
      (fderiv ℝ (fun τ ↦ Real.log (estParamDensity ν τ θ₀))) τ₀ :=
    (hfderiv_cd.differentiableOn (by norm_num)).differentiableAt
      (hReg.isOpen_nhd.mem_nhds hReg.mem_nhd)
  have hscore_diff : DifferentiableAt ℝ
      (fun τ ↦ logLikScore (estParamDensity ν) τ θ₀ 0) τ₀ := by
    have heq : (fun τ ↦ logLikScore (estParamDensity ν) τ θ₀ 0) =
        fun τ ↦ fderiv ℝ (fun τ' ↦ Real.log (estParamDensity ν τ' θ₀)) τ (coordBasis 0) :=
      funext fun _ ↦ rfl
    rw [heq]
    exact hfderiv_diff.clm_apply (differentiableAt_const (coordBasis 0))
  have hline_diff : DifferentiableAt ℝ (fun θ : ℝ ↦ (toLp 2 ![θ, σ₀, ε₀] :
      EuclideanSpace ℝ (Fin 3))) θ₀ := by
    have hfun : (fun θ : ℝ ↦ (toLp 2 ![θ, σ₀, ε₀] : EuclideanSpace ℝ (Fin 3))) =
        fun θ : ℝ ↦ τ₀ + (θ - θ₀) • coordBasis 0 := by
      ext θ j; fin_cases j <;> simp [τ₀]
    rw [hfun]
    exact (differentiableAt_const τ₀).add
      ((differentiableAt_id.sub_const θ₀).smul_const (coordBasis 0))
  have hcomp : DifferentiableAt ℝ
      ((fun τ ↦ logLikScore (estParamDensity ν) τ θ₀ 0) ∘
        (fun θ : ℝ ↦ (toLp 2 ![θ, σ₀, ε₀] : EuclideanSpace ℝ (Fin 3)))) θ₀ :=
    hscore_diff.comp (g := fun τ ↦ logLikScore (estParamDensity ν) τ θ₀ 0) θ₀ hline_diff
  exact not_differentiableAt_est_score_theta_seam hν hσ₀ hε₀ hε0 hcomp

/-- Counterexample to Condition `(vii)` for `ESt` (`MCOA3.tex`, line 501) when `r ≥ ν`: for
`ν = 3` and `r = 3`, `|x| ^ 3` is not integrable under `estMeasure 0 1 0 3` (whereas
`AsymptoticESGTRegularity` uses a bounded constant envelope). -/
theorem not_integrable_abs_pow_three_estMeasure_three :
    ¬ Integrable (fun x : ℝ ↦ |x| ^ (3 : ℝ)) (estMeasure 0 1 0 3) := by
  intro hint
  have hflt : ∀ᵐ x : ℝ ∂volume, estPDF 0 1 0 3 x < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [estMeasure_def, integrable_withDensity_iff (measurable_estPDF _ _ _ _) hflt] at hint
  simp only [toReal_estPDF] at hint
  have hint_Ioi : IntegrableOn (fun x : ℝ ↦ |x| ^ (3 : ℝ) * estPDFReal 0 1 0 3 x)
      (Ioi (1 : ℝ)) := hint.integrableOn
  let c : ℝ := estNormalizingConst 3 * (9 / 16 : ℝ)
  have hc_pos : 0 < c := mul_pos (estNormalizingConst_pos (by norm_num)) (by norm_num)
  have hint_inv : IntegrableOn (fun x : ℝ ↦ c * x ^ (-1 : ℝ)) (Ioi (1 : ℝ)) := by
    refine hint_Ioi.mono'
      ((measurable_const.mul (measurable_id.pow_const (-1 : ℝ))).aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun x (hx : 1 < x) ↦ ?_
    have hpos : 0 < estPDFReal 0 1 0 3 x := estPDFReal_pos one_pos (by norm_num) (by norm_num) x
    have hc_le : c * x ^ (-1 : ℝ) ≤ |x| ^ (3 : ℝ) * estPDFReal 0 1 0 3 x := by
      have hpdf : estPDFReal 0 1 0 3 x =
          estNormalizingConst 3 * (1 + x ^ 2 / 3) ^ (-2 : ℝ) := by
        rw [estPDFReal_def, estNormalizingConst_def, skewScaleFactor_def]
        simp only [sub_zero, one_pow, mul_one, mul_zero]
        norm_num
      have hpow_le : (1 + x ^ 2 / 3) ^ (2 : ℝ) ≤ (4 / 3 : ℝ) ^ 2 * x ^ (4 : ℝ) := by
        have hbase : 1 + x ^ 2 / 3 ≤ (4 / 3 : ℝ) * x ^ 2 := by nlinarith [hx]
        have hsq : (1 + x ^ 2 / 3) ^ 2 ≤ ((4 / 3 : ℝ) * x ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hbase 2
        have h4 : x ^ (4 : ℝ) = x ^ (4 : ℕ) := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have h2 : (1 + x ^ 2 / 3) ^ (2 : ℝ) = (1 + x ^ 2 / 3) ^ (2 : ℕ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [h2, h4]
        calc (1 + x ^ 2 / 3) ^ 2 ≤ ((4 / 3 : ℝ) * x ^ 2) ^ 2 := hsq
          _ = (4 / 3 : ℝ) ^ 2 * x ^ 4 := by ring
      have hinv_ge : (9 / 16 : ℝ) * x ^ (-4 : ℝ) ≤ (1 + x ^ 2 / 3) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        have hpos1 : 0 < (1 + x ^ 2 / 3) ^ (2 : ℝ) := by positivity
        calc (9 / 16 : ℝ) * (x ^ (4 : ℝ))⁻¹ = ((4 / 3 : ℝ) ^ 2 * x ^ (4 : ℝ))⁻¹ := by
              rw [mul_inv]; ring
          _ ≤ ((1 + x ^ 2 / 3) ^ (2 : ℝ))⁻¹ := inv_anti₀ hpos1 hpow_le
      have hx_pos : 0 < x := by linarith
      have hx3 : |x| ^ (3 : ℝ) = x ^ (3 : ℝ) := by rw [abs_of_pos hx_pos]
      have hx_mul : x ^ (3 : ℝ) * x ^ (-4 : ℝ) = x ^ (-1 : ℝ) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      rw [hpdf, hx3]
      calc c * x ^ (-1 : ℝ) =
            estNormalizingConst 3 * ((9 / 16 : ℝ) * x ^ (-4 : ℝ)) * x ^ (3 : ℝ) := by
            dsimp [c]; rw [← hx_mul]; ring
        _ ≤ estNormalizingConst 3 * (1 + x ^ 2 / 3) ^ (-2 : ℝ) * x ^ (3 : ℝ) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hinv_ge (estNormalizingConst_pos (by norm_num)).le)
              (Real.rpow_nonneg hx_pos.le _)
        _ = x ^ (3 : ℝ) * (estNormalizingConst 3 * (1 + x ^ 2 / 3) ^ (-2 : ℝ)) := by ring
    have hnorm_lhs : ‖c * x ^ (-1 : ℝ)‖ = c * x ^ (-1 : ℝ) :=
      Real.norm_of_nonneg (mul_nonneg hc_pos.le (Real.rpow_nonneg (by linarith) _))
    rw [hnorm_lhs]
    exact hc_le
  have hint_inv' : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioi (1 : ℝ)) := by
    change Integrable (fun x : ℝ ↦ x ^ (-1 : ℝ)) (volume.restrict (Ioi (1 : ℝ)))
    simpa [← mul_assoc, hc_pos.ne'] using hint_inv.const_mul c⁻¹
  rw [integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 1)] at hint_inv'
  norm_num at hint_inv'

private lemma est_partialDeriv₃_111_pos_unit (θ : ℝ) :
    partialDeriv₃ (fun τ' ↦ Real.log (estParamDensity 3 τ' (θ + 1))) 1 1 1 (toLp 2 ![θ, 1, 0]) =
      6 := by
  let τ₀ : EuclideanSpace ℝ (Fin 3) := toLp 2 ![θ, 1, 0]
  let Uz : Set (EuclideanSpace ℝ (Fin 3)) :=
    {u | 0 < u 1 ∧ u 2 ∈ Ioo (-1) 1 ∧ 0 < (θ + 1) - u 0}
  have hUz_open : IsOpen Uz :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).inter
      ((isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).inter
        (isOpen_lt continuous_const (continuous_const.sub
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)))
  have hτ₀_Uz : τ₀ ∈ Uz := ⟨by simp [τ₀], by simp [τ₀], by simp [τ₀]⟩
  let C : ℝ := Real.log (estNormalizingConst 3)
  let gz : EuclideanSpace ℝ (Fin 3) → ℝ := fun u ↦
    C - Real.log (u 1) - 2 * Real.log (1 + ((θ + 1) - u 0) ^ 2 / (3 * (1 - u 2) ^ 2 * u 1 ^ 2))
  have hgz_cd : ContDiffOn ℝ 3 gz Uz := by
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff (n := (3 : WithTop ℕ∞))
    have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff (n := (3 : WithTop ℕ∞))
    have hp2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff (n := (3 : WithTop ℕ∞))
    have hden_ne : ∀ u ∈ Uz, 3 * (1 - u 2) ^ 2 * u 1 ^ 2 ≠ 0 := fun u hu ↦ by
      have h12 : 0 < 1 - u 2 := by linarith [hu.2.1.2]
      have h10 : 0 < u 1 := hu.1
      positivity
    have harg_ne : ∀ u ∈ Uz,
        1 + ((θ + 1) - u 0) ^ 2 / (3 * (1 - u 2) ^ 2 * u 1 ^ 2) ≠ 0 := fun u hu ↦ by
      have h12 : 0 < 1 - u 2 := by linarith [hu.2.1.2]
      have h10 : 0 < u 1 := hu.1
      positivity
    have hquot : ContDiffOn ℝ 3
        (fun u : EuclideanSpace ℝ (Fin 3) ↦
          ((θ + 1) - u 0) ^ 2 / (3 * (1 - u 2) ^ 2 * u 1 ^ 2)) Uz :=
      ((contDiff_const.sub hp0).pow 2).contDiffOn.div
        ((contDiff_const.mul ((contDiff_const.sub hp2).pow 2)).mul
          (hp1.pow 2)).contDiffOn hden_ne
    have hlog_term : ContDiffOn ℝ 3
        (fun u : EuclideanSpace ℝ (Fin 3) ↦
          2 * Real.log (1 + ((θ + 1) - u 0) ^ 2 / (3 * (1 - u 2) ^ 2 * u 1 ^ 2))) Uz :=
      contDiff_const.contDiffOn.mul ((contDiff_const.contDiffOn.add hquot).log harg_ne)
    exact (contDiff_const.contDiffOn.sub
      (hp1.contDiffOn.log fun (u : EuclideanSpace ℝ (Fin 3)) (hu : u ∈ Uz) ↦ hu.1.ne')).sub
      hlog_term
  have heq_Uz : EqOn (fun u ↦ Real.log (estParamDensity 3 u (θ + 1))) gz Uz := fun u hu ↦ by
    dsimp [gz]
    rw [estParamDensity_def, ← estSingleLogLik_eq_log_pdf hu.1 hu.2.1 (by norm_num : (0 : ℝ) < 3),
      estSingleLogLik_def]
    have hc_pos : 0 < estNormalizingConst 3 := estNormalizingConst_pos (by norm_num)
    have hlog_eq : Real.log (Real.Gamma (((3 : ℝ) + 1) / 2) /
        (√(3 * Real.pi) * u 1 * Real.Gamma (3 / 2))) = C - Real.log (u 1) := by
      rw [← Real.log_div hc_pos.ne' hu.1.ne']
      congr 1; dsimp [C, estNormalizingConst_def]; ring
    have hskew_eq : skewScaleFactor (u 2) ((θ + 1) - u 0) = 1 - u 2 := by
      rw [skewScaleFactor_def, Real.sign_of_pos hu.2.2, one_mul]
    rw [hlog_eq, hskew_eq]
    norm_num
  have hcd : ContDiffOn ℝ 3 (fun τ' ↦ Real.log (estParamDensity 3 τ' (θ + 1))) Uz :=
    hgz_cd.congr heq_Uz
  have hp1_cd : ContDiffOn ℝ 2
      (partialDeriv₁ (fun τ' ↦ Real.log (estParamDensity 3 τ' (θ + 1))) 1) Uz :=
    (ContinuousLinearMap.apply ℝ ℝ (coordBasis 1)).contDiff.comp_contDiffOn
      (hcd.fderiv_of_isOpen hUz_open (by norm_num))
  have hp2_cd : ContDiffOn ℝ 1
      (partialDeriv₂ (fun τ' ↦ Real.log (estParamDensity 3 τ' (θ + 1))) 1 1) Uz :=
    (ContinuousLinearMap.apply ℝ ℝ (coordBasis 1)).contDiff.comp_contDiffOn
      (hp1_cd.fderiv_of_isOpen hUz_open (by norm_num))
  have hda : DifferentiableAt ℝ
      (partialDeriv₂ (fun τ' ↦ Real.log (estParamDensity 3 τ' (θ + 1))) 1 1) τ₀ :=
    (hp2_cd.differentiableOn (by norm_num)).differentiableAt (hUz_open.mem_nhds hτ₀_Uz)
  have hline_pt : HasDerivAt (fun t : ℝ ↦ τ₀ + t • coordBasis (1 : Fin 3)) (coordBasis 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (coordBasis (1 : Fin 3))).const_add τ₀
  have hda0 : HasFDerivAt
      (partialDeriv₂ (fun τ' ↦ Real.log (estParamDensity 3 τ' (θ + 1))) 1 1)
      (fderiv ℝ (partialDeriv₂ (fun τ' ↦ Real.log (estParamDensity 3 τ' (θ + 1))) 1 1) τ₀)
      (τ₀ + (0 : ℝ) • coordBasis (1 : Fin 3)) := by
    simpa using hda.hasFDerivAt
  have hderiv_eq :
      partialDeriv₃ (fun τ' ↦ Real.log (estParamDensity 3 τ' (θ + 1))) 1 1 1 τ₀ =
        deriv (fun t : ℝ ↦
          partialDeriv₂ (fun τ' ↦ Real.log (estParamDensity 3 τ' (θ + 1))) 1 1
            (τ₀ + t • coordBasis (1 : Fin 3))) 0 := by
    rw [partialDeriv₃_apply]
    exact (hda0.comp_hasDerivAt (0 : ℝ) hline_pt).deriv.symm
  rw [hderiv_eq]
  have hev : (fun t : ℝ ↦
      partialDeriv₂ (fun τ' ↦ Real.log (estParamDensity 3 τ' (θ + 1))) 1 1
        (τ₀ + t • coordBasis 1)) =ᶠ[𝓝 0]
      fun t : ℝ ↦ -3 * (1 + t) ^ (-2 : ℤ) +
        (36 * (1 + t) ^ 2 - 12) / (3 * (1 + t) ^ 2 + 1) ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioo (-(1 / 2)) (1 / 2))]
      with t (ht : t ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2))
    have ht1_pos : 0 < 1 + t := by linarith [ht.1]
    let τt : EuclideanSpace ℝ (Fin 3) := τ₀ + t • coordBasis (1 : Fin 3)
    have h0 : τt 0 = θ := by simp [τt, τ₀]
    have h1 : τt 1 = 1 + t := by simp [τt, τ₀]
    have h2 : τt 2 = 0 := by simp [τt, τ₀]
    have hmem : τt ∈ estParamSpace := ⟨by simpa [h1] using ht1_pos, by simp [h2]⟩
    have hx' : θ + 1 ≠ τt 0 := by rw [h0]; linarith
    change partialDeriv₂ (fun τ' ↦ Real.log (estParamDensity 3 τ' (θ + 1))) 1 1 τt = _
    rw [← logLikHessian_apply,
      (logLikHessian_estParamDensity (ν := 3) (by norm_num : (0 : ℝ) < 3) hmem hx').2.2.2.2.1]
    simp only [estWeight_def, h0, h1, h2, skewScaleFactor_def, mul_zero, sub_zero, one_pow,
      mul_one]
    have hu_eq : θ + 1 - θ = 1 := by ring
    rw [hu_eq]
    have ht1_ne : 1 + t ≠ 0 := ht1_pos.ne'
    have hden_ne : 3 + (1 / (1 + t)) ^ 2 ≠ 0 := by positivity
    have hden2_ne : 3 * (1 + t) ^ 2 + 1 ≠ 0 := by positivity
    rw [_root_.zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]
    field_simp [ht1_ne, hden_ne, hden2_ne]
    ring
  have hline : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
  have hz2 : HasDerivAt (fun t : ℝ ↦ -3 * (1 + t) ^ (-2 : ℤ)) 6 0 :=
    (((hasDerivAt_zpow (-2) (1 + (0 : ℝ)) (Or.inl (by norm_num))).comp 0 hline).const_mul
      (-3)).congr_deriv (by norm_num)
  have hsq : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2) 2 0 :=
    ((hline.pow 2)).congr_deriv (by norm_num)
  have hnum : HasDerivAt (fun t : ℝ ↦ 36 * (1 + t) ^ 2 - 12) 72 0 :=
    ((hsq.const_mul 36).sub_const 12).congr_deriv (by norm_num)
  have hbase : HasDerivAt (fun t : ℝ ↦ 3 * (1 + t) ^ 2 + 1) 6 0 :=
    ((hsq.const_mul 3).add_const 1).congr_deriv (by norm_num)
  have hden : HasDerivAt (fun t : ℝ ↦ (3 * (1 + t) ^ 2 + 1) ^ 2) 48 0 :=
    (hbase.pow 2).congr_deriv (by norm_num)
  have hquot : HasDerivAt
      (fun t : ℝ ↦ (36 * (1 + t) ^ 2 - 12) / (3 * (1 + t) ^ 2 + 1) ^ 2) 0 0 :=
    (hnum.div hden (by norm_num)).congr_deriv (by norm_num)
  have htot : HasDerivAt
      (fun t : ℝ ↦ -3 * (1 + t) ^ (-2 : ℤ) +
        (36 * (1 + t) ^ 2 - 12) / (3 * (1 + t) ^ 2 + 1) ^ 2) 6 0 :=
    (hz2.add hquot).congr_deriv (by norm_num)
  exact (htot.congr_of_eventuallyEq hev).deriv

/-- Counterexample to Condition `(vii)`'s envelope `M_{jkl} = (X - θ)^r` (`MCOA3.tex`, line 501)
on `estParamDensity 3`: at `τ₀ = toLp 2 ![θ, 1, 0]` (`σ = 1, ε = 0, ν = 3`) and `x = θ + 1`, the
third partial derivative `∂³/(∂σ³) log f_ESt` equals `6`, so `(x - θ)^r = 1 < 6 = |∂³ log f_ESt|`
fails the Condition `(vii)` domination bound for every `r : ℝ` and every `r : ℕ`. -/
theorem counterexample_est_cond_vii_power_envelope (θ : ℝ) :
    let τ₀ : EuclideanSpace ℝ (Fin 3) := toLp 2 ![θ, 1, 0]
    partialDeriv₃ (fun τ' ↦ Real.log (estParamDensity 3 τ' (θ + 1))) 1 1 1 τ₀ = 6 ∧
      (∀ r : ℝ, ((θ + 1) - θ) ^ r <
        |partialDeriv₃ (fun τ' ↦ Real.log (estParamDensity 3 τ' (θ + 1))) 1 1 1 τ₀|) ∧
      (∀ r : ℕ, ((θ + 1) - θ) ^ r <
        |partialDeriv₃ (fun τ' ↦ Real.log (estParamDensity 3 τ' (θ + 1))) 1 1 1 τ₀|) := by
  intro τ₀
  have h6 : partialDeriv₃ (fun τ' ↦ Real.log (estParamDensity 3 τ' (θ + 1))) 1 1 1 τ₀ = 6 :=
    est_partialDeriv₃_111_pos_unit θ
  refine ⟨h6, fun r ↦ ?_, fun r ↦ ?_⟩
  · rw [h6, add_sub_cancel_left, Real.one_rpow]; norm_num
  · rw [h6, add_sub_cancel_left, one_pow]; norm_num

/-- **Consistency, multivariate and coordinatewise asymptotic normality, and Cramér–Rao
efficiency of maximum likelihood estimators for `ESt(θ₀, σ₀, ε₀, ν)`** (`MCOA3.tex`, Section 4.2):
for any `0 < ν` and any i.i.d. sequence `X` drawn from `estMeasure θ₀ σ₀ ε₀ ν`
(`0 < σ₀`, `ε₀ ∈ (-1, 1)`), there exists a measurable estimator sequence `τ_hat` solving the
exact score equations with probability tending to `1` (and eventually almost surely), strongly
and weakly consistent, asymptotically normal with limiting covariance
`(estSingleFisherMatrix σ₀ ε₀ ν)⁻¹`, and achieving the Cramér–Rao coordinatewise variance lower
bound in every coordinate. -/
theorem exists_consistent_normal_efficient_mle_est
    {Ω_prob : Type*} [MeasurableSpace Ω_prob] {P : Measure Ω_prob} [IsProbabilityMeasure P]
    {ν θ₀ σ₀ ε₀ : ℝ} (hν : 0 < ν) (hσ₀ : 0 < σ₀) (hε₀ : ε₀ ∈ Ioo (-1) 1)
    {X : ℕ → Ω_prob → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (estMeasure θ₀ σ₀ ε₀ ν) P) :
    let τ₀ : EuclideanSpace ℝ (Fin 3) := toLp 2 ![θ₀, σ₀, ε₀]
    let I₀ : Matrix (Fin 3) (Fin 3) ℝ := estSingleFisherMatrix σ₀ ε₀ ν
    ∃ (ω : Set (EuclideanSpace ℝ (Fin 3))) (τ_hat : ℕ → Ω_prob → EuclideanSpace ℝ (Fin 3)),
      IsOpen ω ∧ τ₀ ∈ ω ∧ ω ⊆ estParamSpace ∧
      (∀ n, Measurable (τ_hat n)) ∧
      (∀ᵐ ω_p ∂P, ∀ᶠ n : ℕ in atTop,
        τ_hat (n + 1) ω_p ∈ ω ∧
        ∑ i ∈ Finset.range (n + 1),
          logLikScore (estParamDensity ν) (τ_hat (n + 1) ω_p) (X i ω_p) = 0) ∧
      Tendsto (fun n : ℕ ↦ P.real {ω_p | τ_hat (n + 1) ω_p ∈ ω ∧
        ∑ i ∈ Finset.range (n + 1),
          logLikScore (estParamDensity ν) (τ_hat (n + 1) ω_p) (X i ω_p) = 0})
        atTop (𝓝 1) ∧
      (∀ᵐ ω_p ∂P, Tendsto (fun n : ℕ ↦ τ_hat (n + 1) ω_p) atTop (𝓝 τ₀)) ∧
      (∀ ε > 0,
        Tendsto (fun n : ℕ ↦ P.real {ω_p | ε ≤ ‖τ_hat (n + 1) ω_p - τ₀‖}) atTop (𝓝 0)) ∧
      (∀ (j : Fin 3) (ε : ℝ), 0 < ε →
        Tendsto (fun n : ℕ ↦ P.real {ω_p | ε ≤ |τ_hat (n + 1) ω_p j - τ₀ j|}) atTop (𝓝 0)) ∧
      (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω_p |
        ε ≤ ‖√((n : ℝ) + 1) • (τ_hat (n + 1) ω_p - τ₀) -
          I₀⁻¹.toEuclideanLin
            (√((n : ℝ) + 1) • sampleScore (estParamDensity ν) X (n + 1) ω_p τ₀)‖})
        atTop (𝓝 0)) ∧
      TendstoInDistribution (fun (n : ℕ) ω_p ↦ √((n : ℝ) + 1) • (τ_hat (n + 1) ω_p - τ₀))
        atTop (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (fun _ ↦ P)
        (multivariateGaussian 0 I₀⁻¹) ∧
      (∀ j : Fin 3,
        TendstoInDistribution
          (fun (n : ℕ) ω_p ↦ √((n : ℝ) + 1) * (τ_hat (n + 1) ω_p j - τ₀ j))
          atTop (id : ℝ → ℝ) (fun _ ↦ P)
          (gaussianReal (0 : ℝ) (Real.toNNReal (I₀⁻¹ j j))) ∧
        Var[fun z : EuclideanSpace ℝ (Fin 3) ↦ z j; multivariateGaussian 0 I₀⁻¹] =
          I₀⁻¹ j j) := by
  intro τ₀ I₀
  obtain ⟨ω, M_smooth, L_seam, hReg⟩ := isSeamRegularFamily_est (θ₀ := θ₀) hν hσ₀ hε₀
  have hI_eq : fisherInfoMatrix (estParamDensity ν) volume τ₀ = I₀ :=
    (fisherInfoMatrix_estParamDensity hν (hReg.subset_param hReg.mem_nhd)).1
  have hPosDef : (fisherInfoMatrix (estParamDensity ν) volume τ₀).PosDef := by
    rw [hI_eq]; exact posDef_estSingleFisherMatrix hσ₀ hε₀ hν
  obtain ⟨τ_hat, hmeas, hae_root, hprob_root, hae_cons, hnorm_cons, hcoord_cons, hbah, hmv,
    hcoord⟩ := exists_consistent_normal_efficient_mle_of_seamRegular hReg hPosDef hindep hlaw
  rw [hI_eq] at hbah hmv hcoord
  exact ⟨ω, τ_hat, hReg.isOpen_nhd, hReg.mem_nhd, hReg.subset_param, hmeas, hae_root, hprob_root,
    hae_cons, hnorm_cons, hcoord_cons, hbah, hmv, hcoord⟩

end Papers.arxiv_1707_05857
