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
public import Papers.arxiv_1707_05857.AsymptoticESEPScore
public import Papers.arxiv_1707_05857.AsymptoticESEPSeam
public import Papers.arxiv_1707_05857.AsymptoticESEPRegularity

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Asymptotic Properties of Maximum Likelihood Estimators for the ESEP Distribution

This module re-exports `Papers.arxiv_1707_05857.AsymptoticESEPFisher`,
`Papers.arxiv_1707_05857.AsymptoticESEPScore`,
`Papers.arxiv_1707_05857.AsymptoticESEPSeam`, and
`Papers.arxiv_1707_05857.AsymptoticESEPRegularity`, and completes Section 4.1 of
`arXiv:1707.05857v1` (`MCOA3.tex`, lines 420–495), establishing:

1. **Non-differentiability for `α ≤ 1` and seam kink for `ε ≠ 0`**:
   `not_differentiableAt_log_esepPDFReal_theta` proves failure of classical differentiability at
   `θ = x` for `0 < α ≤ 1` (line 492), while `not_differentiableAt_esn_score_theta_seam` shows
   that even for `α = 2` (ESN), the location score has a genuine kink across `θ = x` whenever
   `ε ≠ 0`.
2. **Full Theorem 4.1 instantiation on `ESN(θ₀, σ₀, ε₀)` (`α = 2`)**:
   `isSeamRegularFamily_esn` (`AsymptoticESEPRegularity`) establishes seam regularity for all
   `θ₀ : ℝ`, `σ₀ > 0`, and `ε₀ ∈ (-1, 1)`, and `exists_consistent_normal_efficient_mle_esn`
   delivers measurable, consistent, asymptotically normal, and Cramér–Rao efficient MLE roots with
   limiting covariance `(esepSingleFisherMatrix σ₀ ε₀ 2)⁻¹`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology BigOperators

namespace Papers.arxiv_1707_05857

/-- **Non-differentiability for `0 < α ≤ 1`** (`MCOA3.tex`, line 492): for `0 < σ`,
`ε ∈ (-1, 1)`, and `0 < α ≤ 1` (including the epsilon-skew Laplace case `α = 1`), the
log-density `θ ↦ Real.log (esepPDFReal θ σ ε α x)` is not classically differentiable at `θ = x`. -/
theorem not_differentiableAt_log_esepPDFReal_theta {σ ε α : ℝ} (hσ : 0 < σ)
    (hε : ε ∈ Ioo (-1) 1) (hα0 : 0 < α) (hα1 : α ≤ 1) (x : ℝ) :
    ¬ DifferentiableAt ℝ (fun θ ↦ Real.log (esepPDFReal θ σ ε α x)) x := by
  intro hd
  have hslope := hd.hasDerivAt.tendsto_slope_zero
  set d := deriv (fun θ ↦ Real.log (esepPDFReal θ σ ε α x)) x
  have h1 : 0 < 1 + ε := by linarith [hε.1]
  have h2 : 0 < 1 - ε := by linarith [hε.2]
  let c1 : ℝ := (√2 * (1 + ε) * σ) ^ (-α)
  let c2 : ℝ := (√2 * (1 - ε) * σ) ^ (-α)
  have hc1_pos : 0 < c1 := Real.rpow_pos_of_pos (by positivity) _
  have hc2_pos : 0 < c2 := Real.rpow_pos_of_pos (by positivity) _
  have hright (t : ℝ) (ht : 0 < t) :
      t⁻¹ • (Real.log (esepPDFReal (x + t) σ ε α x) - Real.log (esepPDFReal x σ ε α x)) =
        -(c1 * t ^ (α - 1)) := by
    rw [← esepSingleLogLik_eq_log_pdf hσ hε hα0, ← esepSingleLogLik_eq_log_pdf hσ hε hα0,
      esepSingleLogLik_def, esepSingleLogLik_def, smul_eq_mul]
    have hxt : x - (x + t) < 0 := by linarith
    have hneg_t : -t < 0 := neg_lt_zero.mpr ht
    rw [show x - (x + t) = -t by ring, abs_neg, abs_of_pos ht,
      skewScaleFactor_of_neg hneg_t, sub_self, abs_zero, Real.zero_rpow hα0.ne', zero_div,
      sub_zero]
    have hpow : t⁻¹ * t ^ α = t ^ (α - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht, show -1 + α = α - 1 by ring]
    dsimp [c1]; rw [Real.rpow_neg (by positivity)]
    linear_combination -((√2 * (1 + ε) * σ) ^ α)⁻¹ * hpow
  have hleft (t : ℝ) (ht : 0 < t) :
      (-t)⁻¹ • (Real.log (esepPDFReal (x + -t) σ ε α x) - Real.log (esepPDFReal x σ ε α x)) =
        c2 * t ^ (α - 1) := by
    rw [← esepSingleLogLik_eq_log_pdf hσ hε hα0, ← esepSingleLogLik_eq_log_pdf hσ hε hα0,
      esepSingleLogLik_def, esepSingleLogLik_def, smul_eq_mul]
    rw [show x - (x + -t) = t by ring, abs_of_pos ht, skewScaleFactor_of_pos ht,
      sub_self, abs_zero, Real.zero_rpow hα0.ne', zero_div, sub_zero]
    have hpow : t⁻¹ * t ^ α = t ^ (α - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht, show -1 + α = α - 1 by ring]
    dsimp [c2]; rw [Real.rpow_neg (by positivity)]
    linear_combination ((√2 * (1 - ε) * σ) ^ α)⁻¹ * hpow
  have hpos_map : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact ht.ne'
  have hneg_map : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact neg_ne_zero.mpr ht.ne'
  rcases eq_or_lt_of_le hα1 with rfl | hlt
  · have hr_tend : Tendsto (fun t : ℝ ↦ -(c1 * t ^ ((1 : ℝ) - 1))) (𝓝[>] 0) (𝓝 (-c1)) := by
      simp only [sub_self, Real.rpow_zero, mul_one]; exact tendsto_const_nhds
    have hl_tend : Tendsto (fun t : ℝ ↦ c2 * t ^ ((1 : ℝ) - 1)) (𝓝[>] 0) (𝓝 c2) := by
      simp only [sub_self, Real.rpow_zero, mul_one]; exact tendsto_const_nhds
    have hr' := (hslope.comp hpos_map).congr'
      (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact hright t ht)
    have hl' := (hslope.comp hneg_map).congr'
      (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact hleft t ht)
    have hd1 : d = -c1 := tendsto_nhds_unique hr' hr_tend
    have hd2 : d = c2 := tendsto_nhds_unique hl' hl_tend
    linarith
  · have hev_r : ∀ᶠ t : ℝ in 𝓝[>] 0,
        (-t)⁻¹ • (Real.log (esepPDFReal (x + -t) σ ε α x) - Real.log (esepPDFReal x σ ε α x)) <
          d + 1 :=
      (hslope.comp hneg_map).eventually (gt_mem_nhds (by linarith))
    let B : ℝ := (|d| + 1) / c2
    have hB_pos : 0 < B := by positivity
    let δ : ℝ := min 1 (B ^ (1 / (α - 1)))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos hB_pos _)
    have hIoo : ∀ᶠ t in 𝓝[>] 0, t ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ_pos
    obtain ⟨t, ⟨ht0, htδ⟩, ht_lt⟩ := (hIoo.and hev_r).exists
    rw [hleft t ht0] at ht_lt
    have hpow_gt : B < t ^ (α - 1) := by
      have h1 : t < B ^ (1 / (α - 1)) := htδ.trans_le (min_le_right _ _)
      have h2 : (B ^ (1 / (α - 1))) ^ (α - 1) < t ^ (α - 1) :=
        Real.rpow_lt_rpow_of_neg ht0 h1 (by linarith)
      rwa [← Real.rpow_mul hB_pos.le, one_div_mul_cancel (by linarith : α - 1 ≠ 0),
        Real.rpow_one] at h2
    have hmul : |d| + 1 < c2 * t ^ (α - 1) := by
      calc
        |d| + 1 = c2 * B := by dsimp [B]; field_simp [hc2_pos.ne']
        _ < c2 * t ^ (α - 1) := mul_lt_mul_of_pos_left hpow_gt hc2_pos
    linarith [le_abs_self d]

/-- For nonzero skewness `ε ≠ 0`, the ESN (`α = 2`) location score has a genuine kink across the
seam `θ = x` (motivating `IsSeamRegularFamily` rather than `IsChandaRegularFamily`). -/
theorem not_differentiableAt_esn_score_theta_seam {σ ε x : ℝ} (hσ : 0 < σ)
    (hε : ε ∈ Ioo (-1) 1) (hε0 : ε ≠ 0) :
    ¬ DifferentiableAt ℝ
      (fun θ ↦ logLikScore (esepParamDensity 2) (toLp 2 ![θ, σ, ε]) x 0) x := by
  intro hd
  have hslope := hd.hasDerivAt.tendsto_slope_zero
  have h1 : 0 < 1 + ε := by linarith [hε.1]
  have h2 : 0 < 1 - ε := by linarith [hε.2]
  have hval (θ : ℝ) :
      logLikScore (esepParamDensity 2) (toLp 2 ![θ, σ, ε]) x 0 =
        (x - θ) / (skewScaleFactor ε (x - θ) ^ 2 * σ ^ 2) := by
    have hτ : (toLp 2 ![θ, σ, ε] : EuclideanSpace ℝ (Fin 3)) ∈ esepParamSpace := ⟨hσ, hε⟩
    rw [(esn_score_eq hτ x).1]; simp
  have hright : Tendsto (fun t : ℝ ↦
      t⁻¹ • (logLikScore (esepParamDensity 2) (toLp 2 ![x + t, σ, ε]) x 0 -
        logLikScore (esepParamDensity 2) (toLp 2 ![x, σ, ε]) x 0))
      (𝓝[>] 0) (𝓝 (-1 / ((1 + ε) ^ 2 * σ ^ 2))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hval, hval, smul_eq_mul, show x - (x + t) = -t by ring,
      skewScaleFactor_of_neg (by linarith), sub_self, zero_div, sub_zero]
    field_simp [ht.ne', h1.ne', hσ.ne']
  have hleft : Tendsto (fun t : ℝ ↦
      (-t)⁻¹ • (logLikScore (esepParamDensity 2) (toLp 2 ![x + -t, σ, ε]) x 0 -
        logLikScore (esepParamDensity 2) (toLp 2 ![x, σ, ε]) x 0))
      (𝓝[>] 0) (𝓝 (-1 / ((1 - ε) ^ 2 * σ ^ 2))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hval, hval, smul_eq_mul, show x - (x + -t) = t by ring,
      skewScaleFactor_of_pos ht, sub_self, zero_div, sub_zero]
    field_simp [ht.ne', h2.ne', hσ.ne']
  have hpos_map : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact ht.ne'
  have hneg_map : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact neg_ne_zero.mpr ht.ne'
  have hslope_r : Tendsto (fun t : ℝ ↦
      t⁻¹ • (logLikScore (esepParamDensity 2) (toLp 2 ![x + t, σ, ε]) x 0 -
        logLikScore (esepParamDensity 2) (toLp 2 ![x, σ, ε]) x 0))
      (𝓝[>] 0)
      (𝓝 (deriv (fun θ ↦ logLikScore (esepParamDensity 2) (toLp 2 ![θ, σ, ε]) x 0) x)) :=
    hslope.comp hpos_map
  have hslope_l : Tendsto (fun t : ℝ ↦
      (-t)⁻¹ • (logLikScore (esepParamDensity 2) (toLp 2 ![x + -t, σ, ε]) x 0 -
        logLikScore (esepParamDensity 2) (toLp 2 ![x, σ, ε]) x 0))
      (𝓝[>] 0)
      (𝓝 (deriv (fun θ ↦ logLikScore (esepParamDensity 2) (toLp 2 ![θ, σ, ε]) x 0) x)) :=
    hslope.comp hneg_map
  have heq : -1 / ((1 + ε) ^ 2 * σ ^ 2) = -1 / ((1 - ε) ^ 2 * σ ^ 2) :=
    (tendsto_nhds_unique hright hslope_r).trans (tendsto_nhds_unique hleft hslope_l).symm
  have hsq_eq : (1 + ε) ^ 2 = (1 - ε) ^ 2 := by
    rw [neg_div, neg_div, neg_inj, one_div, one_div, _root_.inv_inj] at heq
    exact mul_right_cancel₀ (pow_ne_zero 2 hσ.ne') heq
  have : 4 * ε = 0 := by linarith
  exact hε0 (by linarith)

/-- **Consistency, multivariate and coordinatewise asymptotic normality, and Cramér–Rao
efficiency of maximum likelihood estimators for `ESN(θ₀, σ₀, ε₀)`** (`MCOA3.tex`, lines 488–491):
for any i.i.d. sequence `X` drawn from `esepMeasure θ₀ σ₀ ε₀ 2` (`0 < σ₀`, `ε₀ ∈ (-1, 1)`),
there exists a measurable estimator sequence `τ_hat` solving the exact score equations with
probability tending to `1` (and eventually almost surely), strongly and weakly consistent,
asymptotically normal with limiting covariance `(esepSingleFisherMatrix σ₀ ε₀ 2)⁻¹`, and achieving
the Cramér–Rao coordinatewise variance lower bound in every coordinate. -/
theorem exists_consistent_normal_efficient_mle_esn
    {Ω_prob : Type*} [MeasurableSpace Ω_prob] {P : Measure Ω_prob} [IsProbabilityMeasure P]
    {θ₀ σ₀ ε₀ : ℝ} (hσ₀ : 0 < σ₀) (hε₀ : ε₀ ∈ Ioo (-1) 1)
    {X : ℕ → Ω_prob → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (esepMeasure θ₀ σ₀ ε₀ 2) P) :
    let τ₀ : EuclideanSpace ℝ (Fin 3) := toLp 2 ![θ₀, σ₀, ε₀]
    let I₀ : Matrix (Fin 3) (Fin 3) ℝ := esepSingleFisherMatrix σ₀ ε₀ 2
    ∃ (ω : Set (EuclideanSpace ℝ (Fin 3))) (τ_hat : ℕ → Ω_prob → EuclideanSpace ℝ (Fin 3)),
      IsOpen ω ∧ τ₀ ∈ ω ∧ ω ⊆ esepParamSpace ∧
      (∀ n, Measurable (τ_hat n)) ∧
      (∀ᵐ ω_p ∂P, ∀ᶠ n : ℕ in atTop,
        τ_hat (n + 1) ω_p ∈ ω ∧
        ∑ i ∈ Finset.range (n + 1),
          logLikScore (esepParamDensity 2) (τ_hat (n + 1) ω_p) (X i ω_p) = 0) ∧
      Tendsto (fun n : ℕ ↦ P.real {ω_p | τ_hat (n + 1) ω_p ∈ ω ∧
        ∑ i ∈ Finset.range (n + 1),
          logLikScore (esepParamDensity 2) (τ_hat (n + 1) ω_p) (X i ω_p) = 0})
        atTop (𝓝 1) ∧
      (∀ᵐ ω_p ∂P, Tendsto (fun n : ℕ ↦ τ_hat (n + 1) ω_p) atTop (𝓝 τ₀)) ∧
      (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω_p | ε ≤ ‖τ_hat (n + 1) ω_p - τ₀‖}) atTop (𝓝 0)) ∧
      (∀ (j : Fin 3) (ε : ℝ), 0 < ε →
        Tendsto (fun n : ℕ ↦ P.real {ω_p | ε ≤ |τ_hat (n + 1) ω_p j - τ₀ j|}) atTop (𝓝 0)) ∧
      (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω_p |
        ε ≤ ‖√((n : ℝ) + 1) • (τ_hat (n + 1) ω_p - τ₀) -
          I₀⁻¹.toEuclideanLin
            (√((n : ℝ) + 1) • sampleScore (esepParamDensity 2) X (n + 1) ω_p τ₀)‖})
        atTop (𝓝 0)) ∧
      TendstoInDistribution (fun (n : ℕ) ω_p ↦ √((n : ℝ) + 1) • (τ_hat (n + 1) ω_p - τ₀)) atTop
        (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (fun _ ↦ P)
        (multivariateGaussian 0 I₀⁻¹) ∧
      (∀ j : Fin 3,
        TendstoInDistribution (fun (n : ℕ) ω_p ↦ √((n : ℝ) + 1) * (τ_hat (n + 1) ω_p j - τ₀ j))
          atTop (id : ℝ → ℝ) (fun _ ↦ P)
          (gaussianReal (0 : ℝ) (Real.toNNReal (I₀⁻¹ j j))) ∧
        Var[fun z : EuclideanSpace ℝ (Fin 3) ↦ z j; multivariateGaussian 0 I₀⁻¹] = I₀⁻¹ j j) := by
  intro τ₀ I₀
  obtain ⟨ω, M_smooth, L_seam, hReg⟩ := isSeamRegularFamily_esn (θ₀ := θ₀) hσ₀ hε₀
  have hI_eq : fisherInfoMatrix (esepParamDensity 2) volume τ₀ = I₀ :=
    (fisherInfoMatrix_esepParamDensity (by norm_num) (hReg.subset_param hReg.mem_nhd)).1
  have hPosDef : (fisherInfoMatrix (esepParamDensity 2) volume τ₀).PosDef := by
    rw [hI_eq]; exact posDef_esepSingleFisherMatrix hσ₀ hε₀ (by norm_num)
  obtain ⟨τ_hat, hmeas, hae_root, hprob_root, hae_cons, hnorm_cons, hcoord_cons, hbah, hmv,
    hcoord⟩ := exists_consistent_normal_efficient_mle_of_seamRegular hReg hPosDef hindep hlaw
  rw [hI_eq] at hbah hmv hcoord
  exact ⟨ω, τ_hat, hReg.isOpen_nhd, hReg.mem_nhd, hReg.subset_param, hmeas, hae_root, hprob_root,
    hae_cons, hnorm_cons, hcoord_cons, hbah, hmv, hcoord⟩

/-- Failure of Chanda Condition `(iv)` (`ContDiffOn ℝ 3`) for `ESN(θ₀, σ₀, ε₀)` when `ε₀ ≠ 0`:
since `θ₀` lies in the common support `S` and `τ₀ ∈ ω`, `ContDiffOn ℝ 3` of `log f(·, θ₀)` on
open `ω` would make `θ ↦ logLikScore (esepParamDensity 2) (toLp 2 ![θ, σ₀, ε₀]) θ₀ 0`
differentiable at `θ₀`, contradicting `not_differentiableAt_esn_score_theta_seam`. -/
theorem not_isChandaRegularFamily_esn {θ₀ σ₀ ε₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hε₀ : ε₀ ∈ Ioo (-1) 1) (hε0 : ε₀ ≠ 0) (ω : Set (EuclideanSpace ℝ (Fin 3)))
    (S : Set ℝ) (M : Fin 3 → Fin 3 → Fin 3 → ℝ → ℝ) :
    ¬ IsChandaRegularFamily esepParamSpace ω S (esepParamDensity 2) volume
      (toLp 2 ![θ₀, σ₀, ε₀]) M := by
  intro hReg
  let τ₀ : EuclideanSpace ℝ (Fin 3) := toLp 2 ![θ₀, σ₀, ε₀]
  have hτ₀_space : τ₀ ∈ esepParamSpace := ⟨hσ₀, hε₀⟩
  have hpos : 0 < esepParamDensity 2 τ₀ θ₀ := esepPDFReal_pos hσ₀ hε₀ two_pos θ₀
  have hθ₀_S : θ₀ ∈ S := (hReg.pos_iff_mem_support τ₀ hτ₀_space θ₀).mpr hpos
  have hcd : ContDiffOn ℝ 3 (fun τ ↦ Real.log (esepParamDensity 2 τ θ₀)) ω :=
    hReg.contDiffOn_log θ₀ hθ₀_S
  have hfderiv_cd : ContDiffOn ℝ 2
      (fderiv ℝ (fun τ ↦ Real.log (esepParamDensity 2 τ θ₀))) ω :=
    hcd.fderiv_of_isOpen hReg.isOpen_nhd (by norm_num)
  have hfderiv_diff : DifferentiableAt ℝ
      (fderiv ℝ (fun τ ↦ Real.log (esepParamDensity 2 τ θ₀))) τ₀ :=
    (hfderiv_cd.differentiableOn (by norm_num)).differentiableAt
      (hReg.isOpen_nhd.mem_nhds hReg.mem_nhd)
  have hscore_diff : DifferentiableAt ℝ
      (fun τ ↦ logLikScore (esepParamDensity 2) τ θ₀ 0) τ₀ := by
    have heq : (fun τ ↦ logLikScore (esepParamDensity 2) τ θ₀ 0) =
        fun τ ↦ fderiv ℝ (fun τ' ↦ Real.log (esepParamDensity 2 τ' θ₀)) τ (coordBasis 0) :=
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
      (((differentiableAt_id.sub_const θ₀).smul_const (coordBasis 0)))
  have hcomp : DifferentiableAt ℝ
      ((fun τ ↦ logLikScore (esepParamDensity 2) τ θ₀ 0) ∘
        (fun θ : ℝ ↦ (toLp 2 ![θ, σ₀, ε₀] : EuclideanSpace ℝ (Fin 3)))) θ₀ :=
    hscore_diff.comp (g := fun τ ↦ logLikScore (esepParamDensity 2) τ θ₀ 0) θ₀ hline_diff
  exact not_differentiableAt_esn_score_theta_seam hσ₀ hε₀ hε0 hcomp

private lemma esep_partialDeriv₃_111_unit {θ x : ℝ} (hx_ne : x ≠ θ) (habs : |x - θ| = 1) :
    partialDeriv₃ (fun τ' ↦ Real.log (esepParamDensity 2 τ' x)) 1 1 1 (toLp 2 ![θ, 1, 0]) =
      10 := by
  let τ₀ : EuclideanSpace ℝ (Fin 3) := toLp 2 ![θ, 1, 0]
  let U : Set (EuclideanSpace ℝ (Fin 3)) := {τ' ∈ esepParamSpace | τ' 0 ≠ x}
  have hU_open : IsOpen U :=
    isOpen_esepParamSpace.inter
      (isOpen_ne.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)
  have hτ₀_U : τ₀ ∈ U := ⟨⟨by simp [τ₀], by simp [τ₀]⟩, hx_ne.symm⟩
  have hcd := contDiffOn_log_esepParamDensity_off_seam (α := 2) (x := x) two_pos
  have hp1 : ContDiffOn ℝ 2
      (partialDeriv₁ (fun τ' ↦ Real.log (esepParamDensity 2 τ' x)) 1) U :=
    (ContinuousLinearMap.apply ℝ ℝ (coordBasis 1)).contDiff.comp_contDiffOn
      (hcd.fderiv_of_isOpen hU_open (by norm_num))
  have hp2 : ContDiffOn ℝ 1
      (partialDeriv₂ (fun τ' ↦ Real.log (esepParamDensity 2 τ' x)) 1 1) U :=
    (ContinuousLinearMap.apply ℝ ℝ (coordBasis 1)).contDiff.comp_contDiffOn
      (hp1.fderiv_of_isOpen hU_open (by norm_num))
  have hda : DifferentiableAt ℝ
      (partialDeriv₂ (fun τ' ↦ Real.log (esepParamDensity 2 τ' x)) 1 1) τ₀ :=
    (hp2.differentiableOn (by norm_num)).differentiableAt (hU_open.mem_nhds hτ₀_U)
  rw [partialDeriv₃_apply, ← partialDeriv₁_apply, partialDeriv₁_eq_deriv_of_differentiableAt hda 1]
  have hev : (fun t : ℝ ↦
      partialDeriv₂ (fun τ' ↦ Real.log (esepParamDensity 2 τ' x)) 1 1 (τ₀ + t • coordBasis 1)) =ᶠ[
        𝓝 0]
      fun t : ℝ ↦ (1 + t) ^ (-2 : ℤ) - 3 * (1 + t) ^ (-4 : ℤ) := by
    filter_upwards [isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioo (-(1 / 2)) (1 / 2))]
      with t (ht : t ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2))
    have ht1_pos : 0 < 1 + t := by linarith [ht.1]
    let τt : EuclideanSpace ℝ (Fin 3) := τ₀ + t • coordBasis (1 : Fin 3)
    have h0 : τt 0 = θ := by simp [τt, τ₀]
    have h1 : τt 1 = 1 + t := by simp [τt, τ₀]
    have h2 : τt 2 = 0 := by simp [τt, τ₀]
    have hmem : τt ∈ esepParamSpace := ⟨by simpa [h1] using ht1_pos, by simp [h2]⟩
    have hx' : x ≠ τt 0 := by rwa [h0]
    have hmat : logLikHessian (esepParamDensity 2) τt x 1 1 =
        1 / τt 1 ^ 2 - (2 : ℝ) * (2 + 1) * |x - τt 0| ^ (2 : ℝ) /
          ((√2 * skewScaleFactor (τt 2) (x - τt 0) * τt 1) ^ (2 : ℝ) * τt 1 ^ 2) :=
      congr_fun (congr_fun
        (logLikHessian_esepParamDensity (by norm_num : (1 : ℝ) < 2) hmem hx') 1) 1
    rw [← logLikHessian_apply, hmat, h0, h1, h2, habs, skewScaleFactor_def, mul_zero, sub_zero,
      mul_one, Real.rpow_two, one_pow, mul_one, Real.rpow_two, mul_pow, Real.sq_sqrt two_pos.le,
      _root_.zpow_neg, _root_.zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast,
      show (4 : ℤ) = (4 : ℕ) by rfl, zpow_natCast]
    field_simp [ht1_pos.ne']
    ring
  have hline : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
  have hz2 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (-2 : ℤ)) (-2) 0 :=
    ((hasDerivAt_zpow (-2) (1 + (0 : ℝ)) (Or.inl (by norm_num))).comp 0 hline).congr_deriv
      (by norm_num)
  have hz4 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (-4 : ℤ)) (-4) 0 :=
    ((hasDerivAt_zpow (-4) (1 + (0 : ℝ)) (Or.inl (by norm_num))).comp 0 hline).congr_deriv
      (by norm_num)
  have htot : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (-2 : ℤ) - 3 * (1 + t) ^ (-4 : ℤ)) 10 0 := by
    refine (hz2.sub (hz4.const_mul 3)).congr_deriv ?_
    norm_num
  exact (htot.congr_of_eventuallyEq hev).deriv

/-- Counterexample to Condition `(vii)`'s envelope `M_{jkl} = (X - θ)^r` (`MCOA3.tex`, line 490)
on `esepParamDensity 2`: at `τ₀ = toLp 2 ![θ, 1, 0]` (`σ = 1, ε = 0`) and `x = θ + 1`, the third
partial derivative `∂³/(∂σ³) log f_ESN` equals `10`, so `(x - θ)^r = 1 < 10 = |∂³ log f_ESN|`
fails the Condition `(vii)` domination bound for every `r : ℝ` and every `r : ℕ`, while at
`x = θ - 1` odd powers such as `r = 1` are negative (`-1 < 0 < 10`). -/
theorem counterexample_cond_vii_unabs_power (θ : ℝ) :
    let τ₀ : EuclideanSpace ℝ (Fin 3) := toLp 2 ![θ, 1, 0]
    partialDeriv₃ (fun τ' ↦ Real.log (esepParamDensity 2 τ' (θ + 1))) 1 1 1 τ₀ = 10 ∧
      (∀ r : ℝ, ((θ + 1) - θ) ^ r <
        |partialDeriv₃ (fun τ' ↦ Real.log (esepParamDensity 2 τ' (θ + 1))) 1 1 1 τ₀|) ∧
      (∀ r : ℕ, ((θ + 1) - θ) ^ r <
        |partialDeriv₃ (fun τ' ↦ Real.log (esepParamDensity 2 τ' (θ + 1))) 1 1 1 τ₀|) ∧
      (((θ - 1) - θ) ^ (1 : ℕ) < 0 ∧ ((θ - 1) - θ) ^ (1 : ℕ) <
        |partialDeriv₃ (fun τ' ↦ Real.log (esepParamDensity 2 τ' (θ - 1))) 1 1 1 τ₀|) := by
  intro τ₀
  have hpos : partialDeriv₃ (fun τ' ↦ Real.log (esepParamDensity 2 τ' (θ + 1))) 1 1 1 τ₀ = 10 :=
    esep_partialDeriv₃_111_unit (by linarith) (by rw [add_sub_cancel_left, abs_one])
  have hneg : partialDeriv₃ (fun τ' ↦ Real.log (esepParamDensity 2 τ' (θ - 1))) 1 1 1 τ₀ = 10 :=
    esep_partialDeriv₃_111_unit (by linarith)
      (by rw [show (θ - 1) - θ = -1 by ring, abs_neg, abs_one])
  refine ⟨hpos, fun r ↦ ?_, fun r ↦ ?_, by norm_num, ?_⟩
  · rw [hpos, add_sub_cancel_left, Real.one_rpow]; norm_num
  · rw [hpos, add_sub_cancel_left, one_pow]; norm_num
  · rw [hneg]; norm_num

end Papers.arxiv_1707_05857
