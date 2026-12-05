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

public import Papers.arxiv_1707_05857.AsymptoticRegularity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Maximum Likelihood Asymptotic Normality and Efficiency (Theorem 4.1)

This module proves the general multivariate maximum likelihood existence, consistency, asymptotic
normality, Bahadur efficient-influence-function linearity, and Cramér–Rao / Hájek–Le Cam variance
optimality theorems for both classical $C^3$ Chanda–Lehmann–Casella regular families and
seam-regular parametric families (`Papers.arxiv_1707_05857.AsymptoticRegularity`).
-/

@[expose] public section

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_1707_05857

section InternalPolyHelpers

private lemma euclidean_eq_sum_coordBasis {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    v = ∑ j : Fin p, v j • coordBasis j := by
  ext k
  simp [coordBasis_apply, Finset.sum_ite_eq]

private lemma clm_apply_eq_sum_coordBasis {p : ℕ} (L : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    L v = ∑ j : Fin p, v j * L (coordBasis j) := by
  conv_lhs => rw [euclidean_eq_sum_coordBasis v]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]

private lemma norm_score_sub_hessian_le_of_contDiffOn_three {p : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin p))} {τ₀ : EuclideanSpace ℝ (Fin p)} {r M : ℝ}
    {g : EuclideanSpace ℝ (Fin p) → ℝ} (hU : IsOpen U) (hr : 0 ≤ r) (hM_nn : 0 ≤ M)
    (hsub : closedBall τ₀ r ⊆ U) (hg : ContDiffOn ℝ 3 g U)
    (hbound : ∀ τ ∈ U, ∀ j k l : Fin p, |partialDeriv₃ g j k l τ| ≤ M) :
    let s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
      fun τ ↦ toLp 2 fun j ↦ partialDeriv₁ g j τ
    let H₀ : Matrix (Fin p) (Fin p) ℝ := fun j k ↦ partialDeriv₂ g j k τ₀
    ∀ τ₁ ∈ closedBall τ₀ r, ∀ τ₂ ∈ closedBall τ₀ r,
      ‖(s τ₁ - H₀.toEuclideanLin τ₁) - (s τ₂ - H₀.toEuclideanLin τ₂)‖ ≤
        (p : ℝ) ^ 2 * M * r * ‖τ₁ - τ₂‖ := by
  intro s H₀ τ₁ hτ₁ τ₂ hτ₂
  have hg' : ContDiffOn ℝ 2 (fderiv ℝ g) U := hg.fderiv_of_isOpen hU (by norm_num)
  have hp₁ (j : Fin p) : ContDiffOn ℝ 2 (partialDeriv₁ g j) U :=
    (ContinuousLinearMap.apply ℝ ℝ (coordBasis j)).contDiff.comp_contDiffOn hg'
  have hp₁' (j : Fin p) : ContDiffOn ℝ 1 (fderiv ℝ (partialDeriv₁ g j)) U :=
    (hp₁ j).fderiv_of_isOpen hU (by norm_num)
  have hp₂ (j k : Fin p) : ContDiffOn ℝ 1 (partialDeriv₂ g j k) U :=
    (ContinuousLinearMap.apply ℝ ℝ (coordBasis k)).contDiff.comp_contDiffOn (hp₁' j)
  have hp₂_diff (j k : Fin p) {τ : EuclideanSpace ℝ (Fin p)} (hτ : τ ∈ U) :
      HasFDerivAt (partialDeriv₂ g j k) (fderiv ℝ (partialDeriv₂ g j k) τ) τ :=
    (((hp₂ j k).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hτ)).hasFDerivAt
  have hp₂_norm (j k : Fin p) {τ : EuclideanSpace ℝ (Fin p)} (hτ : τ ∈ U) :
      ‖fderiv ℝ (partialDeriv₂ g j k) τ‖ ≤ (p : ℝ) * M := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [clm_apply_eq_sum_coordBasis]
    calc
      ‖∑ l : Fin p, v l * partialDeriv₃ g j k l τ‖
          ≤ ∑ l : Fin p, ‖v l * partialDeriv₃ g j k l τ‖ := norm_sum_le _ _
      _ ≤ ∑ _l : Fin p, ‖v‖ * M := Finset.sum_le_sum fun l _ ↦ by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul (PiLp.norm_apply_le v l) (hbound τ hτ j k l) (abs_nonneg _)
            (norm_nonneg v)
      _ = (p : ℝ) * M * ‖v‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hH_lip (j k : Fin p) {τ : EuclideanSpace ℝ (Fin p)} (hτ : τ ∈ closedBall τ₀ r) :
      |partialDeriv₂ g j k τ - partialDeriv₂ g j k τ₀| ≤ (p : ℝ) * M * r := by
    have hτ₀ : τ₀ ∈ closedBall τ₀ r := mem_closedBall_self hr
    have hmvt := (convex_closedBall τ₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy ↦ (hp₂_diff j k (hsub hy)).hasFDerivWithinAt)
      (fun y hy ↦ hp₂_norm j k (hsub hy)) hτ₀ hτ
    have hdist : ‖τ - τ₀‖ ≤ r := by rwa [← dist_eq_norm, ← mem_closedBall]
    rw [Real.norm_eq_abs] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
  let H : EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ :=
    fun τ j k ↦ partialDeriv₂ g j k τ
  let e_lp : EuclideanSpace ℝ (Fin p) ≃L[ℝ] (Fin p → ℝ) := EuclideanSpace.equiv (Fin p) ℝ
  have hs_fderiv {τ : EuclideanSpace ℝ (Fin p)} (hτ : τ ∈ U) :
      HasFDerivAt s (Matrix.toEuclideanCLM (𝕜 := ℝ) (H τ)) τ := by
    have hpi : HasFDerivAt (fun τ' (j : Fin p) ↦ partialDeriv₁ g j τ')
        (ContinuousLinearMap.pi fun j ↦ fderiv ℝ (partialDeriv₁ g j) τ) τ :=
      hasFDerivAt_pi.mpr fun j ↦
        (((hp₁ j).differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hτ)).hasFDerivAt
    have hcomp := (e_lp.symm : (Fin p → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin p)).hasFDerivAt.comp τ hpi
    refine hcomp.congr_fderiv ?_
    ext v j
    change (fderiv ℝ (partialDeriv₁ g j) τ) v =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (H τ) v).ofLp j
    rw [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
    change (fderiv ℝ (partialDeriv₁ g j) τ) v = ∑ k : Fin p, H τ j k * v.ofLp k
    rw [clm_apply_eq_sum_coordBasis]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  let φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
    fun τ ↦ s τ - Matrix.toEuclideanCLM (𝕜 := ℝ) H₀ τ
  have hφ_fderiv {τ : EuclideanSpace ℝ (Fin p)} (hτ : τ ∈ closedBall τ₀ r) :
      HasFDerivAt φ (Matrix.toEuclideanCLM (𝕜 := ℝ) (H τ - H₀)) τ := by
    have h1 := hs_fderiv (hsub hτ)
    have h2 := (Matrix.toEuclideanCLM (𝕜 := ℝ) H₀).hasFDerivAt (x := τ)
    simpa only [φ, map_sub] using h1.fun_sub h2
  have hφ_norm {τ : EuclideanSpace ℝ (Fin p)} (hτ : τ ∈ closedBall τ₀ r) :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H τ - H₀)‖ ≤ (p : ℝ) ^ 2 * M * r := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [Matrix.toEuclideanCLM_apply]
    have hentry (j k : Fin p) : ‖(H τ - H₀) j k‖ ≤ (p : ℝ) * M * r := by
      simpa only [Matrix.sub_apply, Real.norm_eq_abs] using hH_lip j k hτ
    have hsq := Matrix.norm_toEuclideanLin_le_of_entry_le_square hentry v
    simpa only [Fintype.card_fin, sq, mul_assoc] using hsq
  simpa only [φ, Matrix.toEuclideanCLM_apply] using
    (convex_closedBall τ₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy ↦ (hφ_fderiv hy).hasFDerivWithinAt) (fun _ hy ↦ hφ_norm hy) hτ₂ hτ₁

end InternalPolyHelpers

section MainAsymptoticTheorems

/-- **Cramér–Rao / Hájek–Le Cam coordinatewise asymptotic variance optimality**: for any positive
definite Fisher information matrix `I₀ : Matrix (Fin p) (Fin p) ℝ`:
1. Each diagonal entry `I₀⁻¹ j j` of the inverse Fisher information matrix is strictly positive,
   and `multivariateGaussian 0 I₀⁻¹` achieves exact coordinate variance
   `Var[fun z ↦ z j; multivariateGaussian 0 I₀⁻¹] = I₀⁻¹ j j`.
2. For every Hájek–Le Cam convolved limit law `M = (multivariateGaussian 0 I₀⁻¹).conv ν` with
   finite second moment (`MemLp id 2 M`, `[IsProbabilityMeasure ν]`), every coordinate variance
   satisfies the Cramér–Rao lower bound `I₀⁻¹ j j ≤ Var[fun z ↦ z j; M]`. -/
theorem cramerRao_coord_variance_lower_bound {p : ℕ} {I₀ : Matrix (Fin p) (Fin p) ℝ}
    (hI₀ : I₀.PosDef) (j : Fin p) :
    0 < I₀⁻¹ j j ∧
    Var[fun z : EuclideanSpace ℝ (Fin p) ↦ z j; multivariateGaussian 0 I₀⁻¹] = I₀⁻¹ j j ∧
    ∀ (M ν : Measure (EuclideanSpace ℝ (Fin p))), IsProbabilityMeasure ν →
      M = (multivariateGaussian 0 I₀⁻¹).conv ν → MemLp id 2 M →
      I₀⁻¹ j j ≤ Var[fun z : EuclideanSpace ℝ (Fin p) ↦ z j; M] := by
  have hinv_pd : I₀⁻¹.PosDef := hI₀.inv
  have hdiag_pos : 0 < I₀⁻¹ j j := hinv_pd.diag_pos
  have hcov_gauss : TauCeti.covMatrix (multivariateGaussian 0 I₀⁻¹) = I₀⁻¹ :=
    TauCeti.Probability.covMatrix_multivariateGaussian 0 hinv_pd.posSemidef
  have hvar_eq : Var[fun z : EuclideanSpace ℝ (Fin p) ↦ z j; multivariateGaussian 0 I₀⁻¹] =
      I₀⁻¹ j j := by
    have hself := covariance_self (μ := multivariateGaussian 0 I₀⁻¹)
      (X := fun z : EuclideanSpace ℝ (Fin p) ↦ z j)
      (EuclideanSpace.proj (𝕜 := ℝ) j).measurable.aemeasurable
    rw [← hself, ← TauCeti.covMatrix_apply, hcov_gauss]
  refine ⟨hdiag_pos, hvar_eq, fun M ν hν_prob hconv hM_lp ↦ ?_⟩
  let _ := hν_prob
  obtain ⟨_, _, hpsd⟩ :=
    memLp_two_and_covMatrix_of_hajek_convolution hinv_pd.posSemidef hconv hM_lp
  have hdiag_nn : 0 ≤ (TauCeti.covMatrix M - I₀⁻¹) j j := hpsd.diag_nonneg
  rw [Matrix.sub_apply] at hdiag_nn
  have hvar_M : Var[fun z : EuclideanSpace ℝ (Fin p) ↦ z j; M] = TauCeti.covMatrix M j j := by
    have hcov_eq := TauCeti.covMatrix_apply M j j
    have hself := covariance_self (μ := M) (X := fun z : EuclideanSpace ℝ (Fin p) ↦ z j)
      (EuclideanSpace.proj (𝕜 := ℝ) j).measurable.aemeasurable
    rw [hcov_eq, ← hself]
  linarith

/-- **Existence, consistency, multivariate and coordinatewise asymptotic normality, and asymptotic
efficiency of maximum likelihood roots for seam-regular families**: given an i.i.d. sequence
`X : ℕ → Ω_prob → 𝒳` on `(Ω_prob, P)` drawn from `paramMeasure f μ τ₀` for a seam-regular family
with positive definite Fisher information `(fisherInfoMatrix f μ τ₀).PosDef`, there exists a
sequence of measurable estimators `τ_hat : ℕ → Ω_prob → EuclideanSpace ℝ (Fin p)` such that:
1. With probability tending to `1` (and eventually almost surely), `τ_hat (n + 1) ω_p ∈ ω` and
   `τ_hat (n + 1) ω_p` solves the exact log-likelihood score equations
   `∑ i ∈ Finset.range (n + 1), logLikScore f (τ_hat (n + 1) ω_p) (X i ω_p) = 0`.
2. `τ_hat` is strongly consistent almost surely, weakly consistent in Euclidean norm, and
   coordinatewise consistent in probability for every `j : Fin p`.
3. `√(n + 1) • (τ_hat (n + 1) - τ₀)` is asymptotically linear with the efficient influence function
   `(fisherInfoMatrix f μ τ₀)⁻¹ ∘ logLikScore f τ₀` and converges in distribution to
   `multivariateGaussian 0 (fisherInfoMatrix f μ τ₀)⁻¹`.
4. Each coordinate `√(n + 1) * (τ_hat (n + 1) ω_p j - τ₀ j)` converges in distribution to
   `gaussianReal 0 ⟨(fisherInfoMatrix f μ τ₀)⁻¹ j j, ...⟩`, achieving the optimal Cramér–Rao /
   Hájek–Le Cam asymptotic variance `(fisherInfoMatrix f μ τ₀)⁻¹ j j`. -/
theorem exists_consistent_normal_efficient_mle_of_seamRegular
    {𝒳 Ω_prob : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω_prob]
    {P : Measure Ω_prob} [IsProbabilityMeasure P] {p : ℕ}
    {Ω_param ω : Set (EuclideanSpace ℝ (Fin p))} {S : Set 𝒳}
    {f : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ} {μ : Measure 𝒳}
    {τ₀ : EuclideanSpace ℝ (Fin p)} {d_seam M_smooth L_seam : 𝒳 → ℝ}
    {X : ℕ → Ω_prob → 𝒳}
    (hReg : IsSeamRegularFamily Ω_param ω S f μ τ₀ d_seam M_smooth L_seam)
    (hPosDef : (fisherInfoMatrix f μ τ₀).PosDef)
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (paramMeasure f μ τ₀) P) :
    ∃ τ_hat : ℕ → Ω_prob → EuclideanSpace ℝ (Fin p),
      (∀ n, Measurable (τ_hat n)) ∧
      (∀ᵐ ω_p ∂P, ∀ᶠ n : ℕ in atTop,
        τ_hat (n + 1) ω_p ∈ ω ∧
        ∑ i ∈ Finset.range (n + 1), logLikScore f (τ_hat (n + 1) ω_p) (X i ω_p) = 0) ∧
      Tendsto (fun n : ℕ ↦ P.real {ω_p | τ_hat (n + 1) ω_p ∈ ω ∧
        ∑ i ∈ Finset.range (n + 1), logLikScore f (τ_hat (n + 1) ω_p) (X i ω_p) = 0})
        atTop (𝓝 1) ∧
      (∀ᵐ ω_p ∂P, Tendsto (fun n : ℕ ↦ τ_hat (n + 1) ω_p) atTop (𝓝 τ₀)) ∧
      (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω_p | ε ≤ ‖τ_hat (n + 1) ω_p - τ₀‖}) atTop (𝓝 0)) ∧
      (∀ (j : Fin p) (ε : ℝ), 0 < ε →
        Tendsto (fun n : ℕ ↦ P.real {ω_p | ε ≤ |τ_hat (n + 1) ω_p j - τ₀ j|}) atTop (𝓝 0)) ∧
      (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω_p |
        ε ≤ ‖√((n : ℝ) + 1) • (τ_hat (n + 1) ω_p - τ₀) -
          (fisherInfoMatrix f μ τ₀)⁻¹.toEuclideanLin
            (√((n : ℝ) + 1) • sampleScore f X (n + 1) ω_p τ₀)‖}) atTop (𝓝 0)) ∧
      TendstoInDistribution (fun (n : ℕ) ω_p ↦ √((n : ℝ) + 1) • (τ_hat (n + 1) ω_p - τ₀)) atTop
        (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (fun _ ↦ P)
        (multivariateGaussian 0 (fisherInfoMatrix f μ τ₀)⁻¹) ∧
      (∀ j : Fin p,
        TendstoInDistribution (fun (n : ℕ) ω_p ↦ √((n : ℝ) + 1) * (τ_hat (n + 1) ω_p j - τ₀ j))
          atTop (id : ℝ → ℝ) (fun _ ↦ P)
          (gaussianReal (0 : ℝ) (Real.toNNReal ((fisherInfoMatrix f μ τ₀)⁻¹ j j))) ∧
        Var[fun z : EuclideanSpace ℝ (Fin p) ↦ z j;
          multivariateGaussian 0 (fisherInfoMatrix f μ τ₀)⁻¹] =
          (fisherInfoMatrix f μ τ₀)⁻¹ j j) := by
  classical
  let P₀ : Measure 𝒳 := paramMeasure f μ τ₀
  have _ : IsProbabilityMeasure P₀ := by
    refine isProbabilityMeasure_paramMeasure (fun x ↦ ?_)
      (hReg.integrable_density τ₀ (hReg.subset_param hReg.mem_nhd))
      (hReg.integral_density_eq_one τ₀ (hReg.subset_param hReg.mem_nhd))
    by_cases hx : x ∈ S
    · exact ((hReg.pos_iff_mem_support τ₀ (hReg.subset_param hReg.mem_nhd) x).mp hx).le
    · exact (hReg.eq_zero_of_notMem_support τ₀ (hReg.subset_param hReg.mem_nhd) x hx).ge
  -- Replace `X i` internally by genuinely measurable versions `X' i =ᵐ[P] X i`
  let X' : ℕ → Ω_prob → 𝒳 := fun i ↦ (hlaw i).aemeasurable.mk (X i)
  have hX'_meas (i : ℕ) : Measurable (X' i) := (hlaw i).aemeasurable.measurable_mk
  have hX'_ae (i : ℕ) : X' i =ᵐ[P] X i := (hlaw i).aemeasurable.ae_eq_mk.symm
  have hX'_all : ∀ᵐ ω_p ∂P, ∀ i : ℕ, X' i ω_p = X i ω_p := ae_all_iff.mpr hX'_ae
  let N_bad : Set Ω_prob := toMeasurable P {ω_p | ∃ i : ℕ, X' i ω_p ≠ X i ω_p}
  have hN_bad_meas : MeasurableSet N_bad := measurableSet_toMeasurable P _
  have hN_bad_zero : P N_bad = 0 := by
    rw [measure_toMeasurable]
    have hsub : {ω_p | ∃ i : ℕ, X' i ω_p ≠ X i ω_p} = {ω_p | ∀ i : ℕ, X' i ω_p = X i ω_p}ᶜ := by
      ext ω_p; simp
    rw [hsub]
    exact ae_iff.mp hX'_all
  have hN_bad_ae : ∀ᵐ ω_p ∂P, ω_p ∉ N_bad := ae_iff.mpr (by simpa using hN_bad_zero)
  have hindep' : iIndepFun X' P := hindep.congr fun i ↦ (hX'_ae i).symm
  have hlaw' (i : ℕ) : HasLaw (X' i) P₀ P := (hlaw i).congr (hX'_ae i)
  have hP₀_eq : P.map (X' 0) = P₀ := (hlaw' 0).map_eq
  have hX'_ident (k : ℕ) : IdentDistrib (X' k) (X' 0) P P :=
    ⟨(hlaw' k).aemeasurable, (hlaw' 0).aemeasurable, (hlaw' k).map_eq.trans (hlaw' 0).map_eq.symm⟩
  have hX'_pair : Pairwise fun i j ↦ IndepFun (X' i) (X' j) P :=
    fun _ _ hij ↦ hindep'.indepFun hij
  -- Scalar SLLN transfer helper on `X'`
  have hslln_scalar {g : 𝒳 → ℝ} (hg_meas : Measurable g) (hg_int : Integrable g P₀) :
      ∀ᵐ ω_p ∂P, Tendsto (fun n : ℕ ↦
        ((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), g (X' k ω_p)) atTop
        (𝓝 (∫ x, g x ∂P₀)) := by
    have hgX_int : Integrable (fun ω_p ↦ g (X' 0 ω_p)) P := by
      rw [← hP₀_eq] at hg_int
      exact (integrable_map_measure hg_meas.aestronglyMeasurable (hlaw' 0).aemeasurable).mp hg_int
    have hgX_mean : ∫ ω_p, g (X' 0 ω_p) ∂P = ∫ x, g x ∂P₀ := by
      rw [← hP₀_eq, integral_map (hlaw' 0).aemeasurable hg_meas.aestronglyMeasurable]
    have hsl := ProbabilityTheory.strong_law_ae_real (fun k ω_p ↦ g (X' k ω_p)) hgX_int
      (fun i j hij ↦ (hX'_pair hij).comp hg_meas hg_meas)
      (fun k ↦ (hX'_ident k).comp hg_meas)
    filter_upwards [hsl] with ω_p hω
    have hcomp := hω.comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, div_eq_inv_mul, hgX_mean]
      using hcomp
  let I₀ : Matrix (Fin p) (Fin p) ℝ := fisherInfoMatrix f μ τ₀
  have hI₀_unit : IsUnit I₀.det := (Matrix.isUnit_iff_isUnit_det I₀).mp hPosDef.isUnit
  let L_inv : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) I₀⁻¹
  let L_I₀ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) I₀
  have hL_I₀_inv (v : EuclideanSpace ℝ (Fin p)) : L_I₀ (L_inv v) = v :=
    Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hI₀_unit.ne_zero v
  have hL_inv_I₀ (v : EuclideanSpace ℝ (Fin p)) : L_inv (L_I₀ v) = v := by
    change (I₀⁻¹).toEuclideanLin (I₀.toEuclideanLin v) = v
    have hmul : I₀⁻¹ * I₀ = 1 := Matrix.nonsing_inv_mul I₀ hI₀_unit
    ext j
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  let H_reg : 𝒳 → Matrix (Fin p) (Fin p) ℝ := regHessian S d_seam f τ₀
  have hH_meas (j k : Fin p) : Measurable (fun x ↦ H_reg x j k) :=
    measurable_regHessian_entry hReg j k
  have hH_ae : H_reg =ᵐ[P₀] logLikHessian f τ₀ := regHessian_ae_eq hReg
  have hH_int (j k : Fin p) : Integrable (fun x ↦ H_reg x j k) P₀ :=
    (hReg.integrable_hessian j k).congr
      (hH_ae.mono fun x hx ↦ congrFun (congrFun hx.symm j) k)
  have hH_mean (j k : Fin p) : ∫ x, H_reg x j k ∂P₀ = -I₀ j k := by
    have heq : ∫ x, H_reg x j k ∂P₀ = ∫ x, logLikHessian f τ₀ x j k ∂P₀ :=
      integral_congr_ae (hH_ae.mono fun x hx ↦ congrFun (congrFun hx j) k)
    have hI_def : I₀ j k = ∫ x, -logLikHessian f τ₀ x j k ∂P₀ := fisherInfoMatrix_apply f μ τ₀ j k
    rw [heq, hI_def, integral_neg, neg_neg]
  let H_bound : 𝒳 → ℝ := fun x ↦ (p : ℝ) * ∑ j : Fin p, ∑ k : Fin p, |H_reg x j k|
  have hH_bound_meas : Measurable H_bound :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
      Finset.measurable_sum Finset.univ fun k _ ↦
        _root_.continuous_abs.measurable.comp (hH_meas j k))
  have hH_bound_nn (x : 𝒳) : 0 ≤ H_bound x :=
    mul_nonneg (Nat.cast_nonneg p) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hH_bound_int : Integrable H_bound P₀ :=
    (integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ (hH_int j k).abs).const_mul (p : ℝ)
  have hH_op_le (x : 𝒳) (v : EuclideanSpace ℝ (Fin p)) :
      ‖(H_reg x).toEuclideanLin v‖ ≤ H_bound x * ‖v‖ := by
    have hentry (j k : Fin p) : ‖H_reg x j k‖ ≤ ∑ j' : Fin p, ∑ k' : Fin p, |H_reg x j' k'| := by
      rw [Real.norm_eq_abs]
      exact (Finset.single_le_sum (f := fun k' ↦ |H_reg x j k'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)).trans
        (Finset.single_le_sum (f := fun j' ↦ ∑ k' : Fin p, |H_reg x j' k'|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))
    simpa only [H_bound, Fintype.card_fin] using
      Matrix.norm_toEuclideanLin_le_of_entry_le_square hentry v
  obtain ⟨r₀, hr₀_pos, hr₀_sub, hr₀_lip⟩ := hReg.exists_seam_ball
  let K_env : ℝ → 𝒳 → ℝ := fun δ x ↦
    (p : ℝ) ^ 2 * δ * M_smooth x +
      (L_seam x + H_bound x) * {x' | d_seam x' ≤ δ}.indicator 1 x
  have hK_meas {δ : ℝ} : Measurable (K_env δ) := by
    have hs : MeasurableSet {x' | d_seam x' ≤ δ} :=
      measurableSet_le hReg.measurable_seam measurable_const
    exact (measurable_const.mul hReg.measurable_smooth_bound).add
      ((hReg.measurable_seam_lip.add hH_bound_meas).mul (measurable_const.indicator hs))
  have hK_nn {δ : ℝ} (hδ : 0 ≤ δ) (x : 𝒳) : 0 ≤ K_env δ x := by
    refine add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hδ) (hReg.smooth_bound_nonneg x))
      (mul_nonneg (add_nonneg (hReg.seam_lip_nonneg x) (hH_bound_nn x)) ?_)
    rw [indicator_apply]; split_ifs <;> norm_num
  have hK_int {δ : ℝ} : Integrable (K_env δ) P₀ := by
    have hs : MeasurableSet {x' | d_seam x' ≤ δ} :=
      measurableSet_le hReg.measurable_seam measurable_const
    have hdom := hReg.integrable_seam_lip.add hH_bound_int
    have hind_int : Integrable (fun x ↦ (L_seam x + H_bound x) *
        {x' | d_seam x' ≤ δ}.indicator 1 x) P₀ := by
      refine hdom.norm.mono' (hdom.aestronglyMeasurable.mul
        (stronglyMeasurable_const.indicator hs).aestronglyMeasurable) (ae_of_all P₀ fun x ↦ ?_)
      rw [Real.norm_eq_abs, indicator_apply]
      split_ifs
      · simp [abs_of_nonneg (add_nonneg (hReg.seam_lip_nonneg x) (hH_bound_nn x))]
      · simp [abs_zero, mul_zero]
    exact (hReg.integrable_smooth_bound.const_mul ((p : ℝ) ^ 2 * δ)).add hind_int
  have hK_lip {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ r₀) (x : 𝒳)
      {τ₁ τ₂ : EuclideanSpace ℝ (Fin p)} (hτ₁ : τ₁ ∈ closedBall τ₀ δ)
      (hτ₂ : τ₂ ∈ closedBall τ₀ δ) :
      ‖(logLikScore f τ₁ x - (H_reg x).toEuclideanLin τ₁) -
          (logLikScore f τ₂ x - (H_reg x).toEuclideanLin τ₂)‖ ≤
        K_env δ x * ‖τ₁ - τ₂‖ := by
    have hτ₁_ω : τ₁ ∈ ω := hr₀_sub (closedBall_subset_closedBall hδ_le hτ₁)
    have hτ₂_ω : τ₂ ∈ ω := hr₀_sub (closedBall_subset_closedBall hδ_le hτ₂)
    by_cases hx : x ∈ S
    · rcases lt_or_ge δ (d_seam x) with hlt | hge
      · have hhd_pos : 0 < d_seam x := hδ_pos.trans hlt
        have hH_eq : H_reg x = logLikHessian f τ₀ x :=
          regHessian_pos S d_seam f τ₀ ⟨hx, hhd_pos⟩
        have hball_U : closedBall τ₀ δ ⊆ ω ∩ ball τ₀ (d_seam x) := fun y hy ↦
          ⟨hr₀_sub (closedBall_subset_closedBall hδ_le hy), closedBall_subset_ball hlt hy⟩
        have hc3 := norm_score_sub_hessian_le_of_contDiffOn_three
          (hReg.isOpen_nhd.inter isOpen_ball) hδ_pos.le (hReg.smooth_bound_nonneg x) hball_U
          (hReg.contDiffOn_off_seam x hx) (hReg.abs_partialDeriv₃_le x hx) τ₁ hτ₁ τ₂ hτ₂
        rw [hH_eq]
        refine hc3.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        have h1 : (p : ℝ) ^ 2 * M_smooth x * δ = (p : ℝ) ^ 2 * δ * M_smooth x := by ring
        rw [h1]
        refine le_add_of_nonneg_right (mul_nonneg (add_nonneg (hReg.seam_lip_nonneg x)
          (hH_bound_nn x)) ?_)
        rw [indicator_apply]; split_ifs <;> norm_num
      · have hind_one : ({x' | d_seam x' ≤ δ} : Set 𝒳).indicator (fun _ ↦ (1 : ℝ)) x = 1 :=
          indicator_of_mem hge _
        have hdiff_eq : (logLikScore f τ₁ x - (H_reg x).toEuclideanLin τ₁) -
            (logLikScore f τ₂ x - (H_reg x).toEuclideanLin τ₂) =
            (logLikScore f τ₁ x - logLikScore f τ₂ x) -
              (H_reg x).toEuclideanLin (τ₁ - τ₂) := by
          rw [map_sub]; abel
        rw [hdiff_eq]
        have h1 := hr₀_lip x hx (hge.trans hδ_le)
          τ₁ (closedBall_subset_closedBall hδ_le hτ₁)
          τ₂ (closedBall_subset_closedBall hδ_le hτ₂)
        have h2 := hH_op_le x (τ₁ - τ₂)
        calc
          ‖(logLikScore f τ₁ x - logLikScore f τ₂ x) - (H_reg x).toEuclideanLin (τ₁ - τ₂)‖
              ≤ ‖logLikScore f τ₁ x - logLikScore f τ₂ x‖ +
                  ‖(H_reg x).toEuclideanLin (τ₁ - τ₂)‖ := norm_sub_le _ _
          _ ≤ L_seam x * ‖τ₁ - τ₂‖ + H_bound x * ‖τ₁ - τ₂‖ := add_le_add h1 h2
          _ = (L_seam x + H_bound x) * ‖τ₁ - τ₂‖ := (add_mul _ _ _).symm
          _ ≤ K_env δ x * ‖τ₁ - τ₂‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            dsimp [K_env]
            change L_seam x + H_bound x ≤ (p : ℝ) ^ 2 * δ * M_smooth x +
              (L_seam x + H_bound x) * ({x' | d_seam x' ≤ δ} : Set 𝒳).indicator
                (fun _ ↦ (1 : ℝ)) x
            rw [hind_one, mul_one]
            exact le_add_of_nonneg_left
              (mul_nonneg (mul_nonneg (sq_nonneg _) hδ_pos.le) (hReg.smooth_bound_nonneg x))
    · have hzero_score {τ : EuclideanSpace ℝ (Fin p)} (hτ : τ ∈ ω) : logLikScore f τ x = 0 := by
        ext j
        have hzero_on : EqOn (fun τ' ↦ Real.log (f τ' x)) (fun _ ↦ (0 : ℝ)) ω := fun τ' hτ' ↦ by
          simp [hReg.eq_zero_of_notMem_support τ' (hReg.subset_param hτ') x hx]
        have hev : (fun τ' ↦ Real.log (f τ' x)) =ᶠ[𝓝 τ] fun _ ↦ (0 : ℝ) :=
          Filter.eventuallyEq_of_mem (hReg.isOpen_nhd.mem_nhds hτ) hzero_on
        simp [logLikScore_apply, partialDeriv₁_apply, hev.fderiv_eq]
      have hzero_H : H_reg x = 0 := regHessian_neg S d_seam f τ₀ fun h ↦ hx h.1
      rw [hzero_score hτ₁_ω, hzero_score hτ₂_ω, hzero_H]
      simp only [map_zero, LinearMap.zero_apply, sub_self, norm_zero]
      exact mul_nonneg (hK_nn hδ_pos.le x) (norm_nonneg _)
  have hK_tendsto_zero : Tendsto (fun δ : ℝ ↦ ∫ x, K_env δ x ∂P₀) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_iff_seq_tendsto]
    intro δ_seq hδ_mem
    rw [tendsto_nhdsWithin_iff] at hδ_mem
    obtain ⟨hδ_zero, _⟩ := hδ_mem
    have hterm1 : Tendsto (fun m ↦ ∫ x, (p : ℝ) ^ 2 * δ_seq m * M_smooth x ∂P₀) atTop (𝓝 0) := by
      simp_rw [integral_const_mul]
      simpa using ((hδ_zero.const_mul ((p : ℝ) ^ 2)).mul_const (∫ x, M_smooth x ∂P₀))
    have hterm2 : Tendsto (fun m ↦ ∫ x, (L_seam x + H_bound x) *
        {x' | d_seam x' ≤ δ_seq m}.indicator 1 x ∂P₀) atTop (𝓝 0) := by
      have hdom := hReg.integrable_seam_lip.add hH_bound_int
      have h0 : ∫ _ : 𝒳, (0 : ℝ) ∂P₀ = 0 := integral_zero _ _
      rw [← h0]
      refine tendsto_integral_of_dominated_convergence (fun x ↦ L_seam x + H_bound x)
        (fun m ↦ hdom.aestronglyMeasurable.mul (stronglyMeasurable_const.indicator
          (measurableSet_le hReg.measurable_seam measurable_const)).aestronglyMeasurable)
        hdom (fun m ↦ ae_of_all P₀ fun x ↦ ?_) ?_
      · rw [Real.norm_eq_abs, indicator_apply]
        split_ifs
        · simp [abs_of_nonneg (add_nonneg (hReg.seam_lip_nonneg x) (hH_bound_nn x))]
        · simp [add_nonneg (hReg.seam_lip_nonneg x) (hH_bound_nn x)]
      · filter_upwards [hReg.ae_seam_pos] with x hd_pos
        refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
        filter_upwards [hδ_zero.eventually (gt_mem_nhds hd_pos)] with m hm
        have hnot : x ∉ {x' | d_seam x' ≤ δ_seq m} := not_le_of_gt hm
        simp [indicator_of_notMem hnot]
    have hsum : Tendsto (fun m ↦ (∫ x, (p : ℝ) ^ 2 * δ_seq m * M_smooth x ∂P₀) +
        ∫ x, (L_seam x + H_bound x) * {x' | d_seam x' ≤ δ_seq m}.indicator 1 x ∂P₀)
        atTop (𝓝 0) := by simpa using hterm1.add hterm2
    refine hsum.congr fun m ↦ ?_
    have hs : MeasurableSet {x' | d_seam x' ≤ δ_seq m} :=
      measurableSet_le hReg.measurable_seam measurable_const
    have hdom := hReg.integrable_seam_lip.add hH_bound_int
    have hind_int : Integrable (fun x ↦ (L_seam x + H_bound x) *
        {x' | d_seam x' ≤ δ_seq m}.indicator 1 x) P₀ := by
      refine hdom.norm.mono' (hdom.aestronglyMeasurable.mul
        (stronglyMeasurable_const.indicator hs).aestronglyMeasurable) (ae_of_all P₀ fun x ↦ ?_)
      rw [Real.norm_eq_abs, indicator_apply]
      split_ifs
      · simp [abs_of_nonneg (add_nonneg (hReg.seam_lip_nonneg x) (hH_bound_nn x))]
      · simp [abs_zero, mul_zero]
    exact (integral_add (hReg.integrable_smooth_bound.const_mul _) hind_int).symm
  have hC_inv : 0 < ‖L_inv‖ + 1 := by positivity
  have hev_r : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∫ x, K_env δ x ∂P₀ < 1 / (8 * (‖L_inv‖ + 1))) ∧ 0 < δ ∧ δ ≤ r₀ :=
    (hK_tendsto_zero.eventually (gt_mem_nhds (by positivity : 0 < 1 / (8 * (‖L_inv‖ + 1))))).and
      (eventually_nhdsWithin_of_forall (fun _ h ↦ h) |>.and
        (eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds hr₀_pos)))
  obtain ⟨r, hr_lt_bound, hr_pos, hr_le_r₀⟩ := hev_r.exists
  have hr_K_le : ‖L_inv‖ * ∫ x, K_env r x ∂P₀ ≤ 1 / 8 := by
    have hint_nn : 0 ≤ ∫ x, K_env r x ∂P₀ := integral_nonneg (hK_nn hr_pos.le)
    calc
      ‖L_inv‖ * ∫ x, K_env r x ∂P₀
          ≤ (‖L_inv‖ + 1) * (1 / (8 * (‖L_inv‖ + 1))) :=
        mul_le_mul (by linarith) hr_lt_bound.le hint_nn hC_inv.le
      _ = 1 / 8 := by field_simp [hC_inv.ne']
  let B : Set (EuclideanSpace ℝ (Fin p)) := closedBall τ₀ r
  have hB_sub_ω : B ⊆ ω := (closedBall_subset_closedBall hr_le_r₀).trans hr₀_sub
  have hB_compact : IsCompact B := isCompact_closedBall τ₀ r
  have hτ₀_B : τ₀ ∈ B := mem_closedBall_self hr_pos.le
  -- Fisher scoring operator and measurable contraction event `G n`
  let fisherStep : ℕ → Ω_prob → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
    fun n ω_p τ ↦ τ + L_inv (sampleScore f X' n ω_p τ)
  let H_err : ℕ → Ω_prob → ℝ := fun n ω_p ↦
    (p : ℝ) * ∑ j : Fin p, ∑ k : Fin p,
      |((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, H_reg (X' i ω_p) j k) + I₀ j k|
  let K_avg : ℕ → Ω_prob → ℝ := fun n ω_p ↦
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, K_env r (X' i ω_p)
  let G : ℕ → Set Ω_prob := fun n ↦
    {ω_p | ‖L_inv‖ * ‖sampleScore f X' n ω_p τ₀‖ ≤ r / 2 ∧
      ‖L_inv‖ * H_err n ω_p ≤ 1 / 8 ∧
      ‖L_inv‖ * K_avg n ω_p ≤ 1 / 4}
  have hscore_meas_n (n : ℕ) {τ : EuclideanSpace ℝ (Fin p)} (hτ : τ ∈ ω) :
      Measurable (fun ω_p ↦ sampleScore f X' n ω_p τ) := by
    have hsum : Measurable (fun ω_p ↦ ∑ i ∈ Finset.range n, logLikScore f τ (X' i ω_p)) :=
      Finset.measurable_sum (Finset.range n) fun i _ ↦
        (measurable_logLikScore_of_seamRegular hReg hτ).comp (hX'_meas i)
    exact hsum.const_smul (n : ℝ)⁻¹
  have hHerr_meas (n : ℕ) : Measurable (H_err n) := by
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
      Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
    have hsum : Measurable (fun ω_p ↦ ∑ i ∈ Finset.range n, H_reg (X' i ω_p) j k) :=
      Finset.measurable_sum (Finset.range n) fun i _ ↦ (hH_meas j k).comp (hX'_meas i)
    exact _root_.continuous_abs.measurable.comp ((measurable_const.mul hsum).add measurable_const)
  have hKavg_meas (n : ℕ) : Measurable (K_avg n) :=
    measurable_const.mul (Finset.measurable_sum (Finset.range n) fun i _ ↦
      hK_meas.comp (hX'_meas i))
  have hG_meas (n : ℕ) : MeasurableSet (G n) :=
    (measurableSet_le (measurable_const.mul (hscore_meas_n n hReg.mem_nhd).norm) measurable_const)
      |>.inter ((measurableSet_le (measurable_const.mul (hHerr_meas n)) measurable_const).inter
        (measurableSet_le (measurable_const.mul (hKavg_meas n)) measurable_const))
  -- SLLN on `sampleScore f X' (n + 1) ω_p τ₀`, `H_err (n + 1)`, and `K_avg (n + 1)`
  have hscore_int : Integrable (logLikScore f τ₀) P₀ :=
    hReg.memLp_score_two.integrable one_le_two
  have hscore_ae_zero : ∀ᵐ ω_p ∂P,
      Tendsto (fun n ↦ sampleScore f X' (n + 1) ω_p τ₀) atTop (𝓝 0) := by
    have hcoord_ae : ∀ j : Fin p, ∀ᵐ ω_p ∂P,
        Tendsto (fun n ↦ sampleScore f X' (n + 1) ω_p τ₀ j) atTop (𝓝 0) := fun j ↦ by
      have hj_meas : Measurable (fun x ↦ logLikScore f τ₀ x j) :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp
          (measurable_logLikScore_of_seamRegular hReg hReg.mem_nhd)
      have hj_int : Integrable (fun x ↦ logLikScore f τ₀ x j) P₀ :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hscore_int
      have hj_mean : ∫ x, logLikScore f τ₀ x j ∂P₀ = 0 := by
        have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hscore_int
        change ∫ x, logLikScore f τ₀ x j ∂P₀ =
            (EuclideanSpace.proj (𝕜 := ℝ) j) (∫ x, logLikScore f τ₀ x ∂P₀) at hcomm
        rw [hcomm, hReg.integral_score_eq_zero, map_zero]
      filter_upwards [hslln_scalar hj_meas hj_int] with ω_p hω
      rw [hj_mean] at hω
      refine hω.congr fun n ↦ ?_
      change ((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), logLikScore f τ₀ (X' k ω_p) j =
        (sampleScore f X' (n + 1) ω_p τ₀).ofLp j
      rw [sampleScore_def, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
        Nat.cast_add, Nat.cast_one]
    filter_upwards [ae_all_iff.mpr hcoord_ae] with ω_p hω
    have hpi : Tendsto (fun n (j : Fin p) ↦ sampleScore f X' (n + 1) ω_p τ₀ j) atTop (𝓝 0) :=
      tendsto_pi_nhds.mpr hω
    simpa [Function.comp_def] using
      (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).tendsto 0 |>.comp hpi
  have hHerr_ae_zero : ∀ᵐ ω_p ∂P, Tendsto (fun n ↦ H_err (n + 1) ω_p) atTop (𝓝 0) := by
    have hentry_ae : ∀ p_jk : Fin p × Fin p, ∀ᵐ ω_p ∂P,
        Tendsto (fun n : ℕ ↦ |(((n : ℝ) + 1)⁻¹ *
          ∑ i ∈ Finset.range (n + 1), H_reg (X' i ω_p) p_jk.1 p_jk.2) + I₀ p_jk.1 p_jk.2|)
          atTop (𝓝 (0 : ℝ)) := fun ⟨j, k⟩ ↦ by
      filter_upwards [hslln_scalar (hH_meas j k) (hH_int j k)] with ω_p hω
      have hadd := hω.add (tendsto_const_nhds (x := I₀ j k))
      rw [hH_mean j k, neg_add_cancel] at hadd
      simpa using hadd.abs
    filter_upwards [ae_all_iff.mpr hentry_ae] with ω_p hω
    have hsum : Tendsto (fun n : ℕ ↦ ∑ j : Fin p, ∑ k : Fin p,
        |(((n : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (n + 1), H_reg (X' i ω_p) j k) + I₀ j k|)
        atTop (𝓝 (0 : ℝ)) := by
      have hsum_j (j : Fin p) : Tendsto (fun n : ℕ ↦ ∑ k : Fin p,
          |(((n : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (n + 1), H_reg (X' i ω_p) j k) + I₀ j k|)
          atTop (𝓝 (∑ k : Fin p, (0 : ℝ))) :=
        tendsto_finsetSum _ fun k _ ↦ hω (j, k)
      have hsum_all := tendsto_finsetSum Finset.univ fun j _ ↦ hsum_j j
      simpa using hsum_all
    simpa [H_err, Nat.cast_add, Nat.cast_one] using hsum.const_mul (p : ℝ)
  have hKavg_ae : ∀ᵐ ω_p ∂P,
      Tendsto (fun n ↦ K_avg (n + 1) ω_p) atTop (𝓝 (∫ x, K_env r x ∂P₀)) := by
    filter_upwards [hslln_scalar hK_meas hK_int] with ω_p hω
    simpa [K_avg, Nat.cast_add, Nat.cast_one] using hω
  have hG_ae : ∀ᵐ ω_p ∂P, ∀ᶠ n in atTop, ω_p ∈ G (n + 1) := by
    filter_upwards [hscore_ae_zero, hHerr_ae_zero, hKavg_ae] with ω_p hs hH hK
    have h1 : Tendsto (fun n ↦ ‖L_inv‖ * ‖sampleScore f X' (n + 1) ω_p τ₀‖) atTop (𝓝 0) := by
      simpa using hs.norm.const_mul ‖L_inv‖
    have h2 : Tendsto (fun n ↦ ‖L_inv‖ * H_err (n + 1) ω_p) atTop (𝓝 0) := by
      simpa using hH.const_mul ‖L_inv‖
    have h3 : Tendsto (fun n ↦ ‖L_inv‖ * K_avg (n + 1) ω_p) atTop
        (𝓝 (‖L_inv‖ * ∫ x, K_env r x ∂P₀)) := hK.const_mul ‖L_inv‖
    have hlt3 : ‖L_inv‖ * ∫ x, K_env r x ∂P₀ < 1 / 4 := by linarith [hr_K_le]
    filter_upwards [h1.eventually (gt_mem_nhds (half_pos hr_pos)),
      h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
      h3.eventually (gt_mem_nhds hlt3)] with n hn1 hn2 hn3
    exact ⟨hn1.le, hn2.le, hn3.le⟩
  -- Contraction and self-map properties of `fisherStep n ω_p` on `B = closedBall τ₀ r`
  have hfisher_lip (n : ℕ) {ω_p : Ω_prob} (hω : ω_p ∈ G n)
      {τ₁ τ₂ : EuclideanSpace ℝ (Fin p)} (hτ₁ : τ₁ ∈ B) (hτ₂ : τ₂ ∈ B) :
      ‖fisherStep n ω_p τ₁ - fisherStep n ω_p τ₂‖ ≤ (1 / 2 : ℝ) * ‖τ₁ - τ₂‖ := by
    let ΔH : Matrix (Fin p) (Fin p) ℝ :=
      fun j k ↦ ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, H_reg (X' i ω_p) j k) + I₀ j k
    let rem : 𝒳 → EuclideanSpace ℝ (Fin p) := fun x ↦
      (logLikScore f τ₁ x - (H_reg x).toEuclideanLin τ₁) -
        (logLikScore f τ₂ x - (H_reg x).toEuclideanLin τ₂)
    have hid : fisherStep n ω_p τ₁ - fisherStep n ω_p τ₂ =
        L_inv (ΔH.toEuclideanLin (τ₁ - τ₂) + (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, rem (X' i ω_p)) := by
      have hinner : I₀.toEuclideanLin (τ₁ - τ₂) +
          (sampleScore f X' n ω_p τ₁ - sampleScore f X' n ω_p τ₂) =
          ΔH.toEuclideanLin (τ₁ - τ₂) + (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, rem (X' i ω_p) := by
        ext j
        have hI : (I₀.toEuclideanLin (τ₁ - τ₂)).ofLp j =
            ∑ k : Fin p, I₀ j k * (τ₁.ofLp k - τ₂.ofLp k) := by
          simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        have hS (τ : EuclideanSpace ℝ (Fin p)) :
            (sampleScore f X' n ω_p τ).ofLp j =
            (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (logLikScore f τ (X' i ω_p)).ofLp j := by
          simp [sampleScore_def, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
        have hD : (ΔH.toEuclideanLin (τ₁ - τ₂)).ofLp j =
            (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              ∑ k : Fin p, H_reg (X' i ω_p) j k * (τ₁.ofLp k - τ₂.ofLp k) +
            ∑ k : Fin p, I₀ j k * (τ₁.ofLp k - τ₂.ofLp k) := by
          change ∑ k : Fin p, (((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, H_reg (X' i ω_p) j k) +
              I₀ j k) * (τ₁.ofLp k - τ₂.ofLp k) = _
          simp_rw [add_mul, Finset.sum_add_distrib]
          congr 1
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
        have hR : (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, rem (X' i ω_p))).ofLp j =
            (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              ((logLikScore f τ₁ (X' i ω_p)).ofLp j - (logLikScore f τ₂ (X' i ω_p)).ofLp j -
                ∑ k : Fin p, H_reg (X' i ω_p) j k * (τ₁.ofLp k - τ₂.ofLp k)) := by
          simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
            PiLp.sub_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, rem]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hlin : ∑ k : Fin p, H_reg (X' i ω_p) j k * (τ₁.ofLp k - τ₂.ofLp k) =
              ∑ k : Fin p, H_reg (X' i ω_p) j k * τ₁.ofLp k -
                ∑ k : Fin p, H_reg (X' i ω_p) j k * τ₂.ofLp k := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_sub _ _ _
          linarith
        change (I₀.toEuclideanLin (τ₁ - τ₂)).ofLp j +
            ((sampleScore f X' n ω_p τ₁).ofLp j - (sampleScore f X' n ω_p τ₂).ofLp j) =
          (ΔH.toEuclideanLin (τ₁ - τ₂)).ofLp j +
            ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, rem (X' i ω_p)).ofLp j
        rw [hI, hS, hS, hD, hR]
        simp only [Finset.sum_sub_distrib]
        ring
      dsimp [fisherStep]
      have hsub_step : (τ₁ + L_inv (sampleScore f X' n ω_p τ₁)) -
          (τ₂ + L_inv (sampleScore f X' n ω_p τ₂)) =
          (τ₁ - τ₂) + L_inv (sampleScore f X' n ω_p τ₁ - sampleScore f X' n ω_p τ₂) := by
        rw [map_sub]; abel
      rw [hsub_step]
      conv_lhs => rw [← hL_inv_I₀ (τ₁ - τ₂)]
      change L_inv (I₀.toEuclideanLin (τ₁ - τ₂)) +
          L_inv (sampleScore f X' n ω_p τ₁ - sampleScore f X' n ω_p τ₂) = _
      rw [← map_add, hinner]
    have hΔH_norm : ‖ΔH.toEuclideanLin (τ₁ - τ₂)‖ ≤ H_err n ω_p * ‖τ₁ - τ₂‖ := by
      have hentry (j k : Fin p) : ‖ΔH j k‖ ≤ ∑ j' : Fin p, ∑ k' : Fin p, |ΔH j' k'| := by
        rw [Real.norm_eq_abs]
        exact (Finset.single_le_sum (f := fun k' ↦ |ΔH j k'|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)).trans
          (Finset.single_le_sum (f := fun j' ↦ ∑ k' : Fin p, |ΔH j' k'|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ j))
      simpa only [H_err, ΔH, Fintype.card_fin] using
        Matrix.norm_toEuclideanLin_le_of_entry_le_square hentry (τ₁ - τ₂)
    have hrem_norm : ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, rem (X' i ω_p)‖ ≤
        K_avg n ω_p * ‖τ₁ - τ₂‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      calc
        (n : ℝ)⁻¹ * ‖∑ i ∈ Finset.range n, rem (X' i ω_p)‖
            ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖rem (X' i ω_p)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, K_env r (X' i ω_p) * ‖τ₁ - τ₂‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            hK_lip hr_pos hr_le_r₀ (X' i ω_p) hτ₁ hτ₂) (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ = K_avg n ω_p * ‖τ₁ - τ₂‖ := by rw [← Finset.sum_mul, ← mul_assoc]
    rw [hid]
    calc
      ‖L_inv (ΔH.toEuclideanLin (τ₁ - τ₂) + (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, rem (X' i ω_p))‖
          ≤ ‖L_inv‖ * ‖ΔH.toEuclideanLin (τ₁ - τ₂) +
              (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, rem (X' i ω_p)‖ := L_inv.le_opNorm _
      _ ≤ ‖L_inv‖ * (H_err n ω_p * ‖τ₁ - τ₂‖ + K_avg n ω_p * ‖τ₁ - τ₂‖) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hΔH_norm hrem_norm))
          (norm_nonneg L_inv)
      _ = (‖L_inv‖ * H_err n ω_p + ‖L_inv‖ * K_avg n ω_p) * ‖τ₁ - τ₂‖ := by ring
      _ ≤ (1 / 8 + 1 / 4) * ‖τ₁ - τ₂‖ :=
        mul_le_mul_of_nonneg_right (add_le_add hω.2.1 hω.2.2) (norm_nonneg _)
      _ ≤ (1 / 2) * ‖τ₁ - τ₂‖ :=
        mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
  have hfisher_maps (n : ℕ) {ω_p : Ω_prob} (hω : ω_p ∈ G n) :
      MapsTo (fisherStep n ω_p) B B := by
    intro τ hτ
    rw [mem_closedBall, dist_eq_norm]
    have h1 := hfisher_lip n hω hτ hτ₀_B
    have h2 : ‖fisherStep n ω_p τ₀ - τ₀‖ ≤ r / 2 := by
      dsimp [fisherStep]; rw [add_sub_cancel_left]
      exact (L_inv.le_opNorm _).trans hω.1
    have hdist : ‖τ - τ₀‖ ≤ r := by rwa [← dist_eq_norm, ← mem_closedBall]
    calc
      ‖fisherStep n ω_p τ - τ₀‖
          ≤ ‖fisherStep n ω_p τ - fisherStep n ω_p τ₀‖ + ‖fisherStep n ω_p τ₀ - τ₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (1 / 2) * ‖τ - τ₀‖ + r / 2 := add_le_add h1 h2
      _ ≤ (1 / 2) * r + r / 2 := by linarith
      _ = r := by ring
  have hfisher_cont (n : ℕ) (ω_p : Ω_prob) : ContinuousOn (fisherStep n ω_p) B := by
    have hscore_cont_x (x : 𝒳) : ContinuousOn (fun τ ↦ logLikScore f τ x) B := by
      by_cases hx : x ∈ S
      · exact (hReg.continuousOn_score x hx).mono hB_sub_ω
      · have hzero : EqOn (fun τ ↦ logLikScore f τ x) 0 B := fun τ hτ ↦ by
          ext j
          have hzero_on : EqOn (fun τ' ↦ Real.log (f τ' x)) (fun _ ↦ (0 : ℝ)) ω := fun τ' hτ' ↦ by
            simp [hReg.eq_zero_of_notMem_support τ' (hReg.subset_param hτ') x hx]
          have hev : (fun τ' ↦ Real.log (f τ' x)) =ᶠ[𝓝 τ] fun _ ↦ (0 : ℝ) :=
            Filter.eventuallyEq_of_mem (hReg.isOpen_nhd.mem_nhds (hB_sub_ω hτ)) hzero_on
          simp [logLikScore_apply, partialDeriv₁_apply, hev.fderiv_eq]
        exact continuousOn_const.congr hzero
    have hsum : ContinuousOn (fun τ ↦ ∑ i ∈ Finset.range n, logLikScore f τ (X' i ω_p)) B :=
      fun τ hτ ↦ tendsto_finsetSum _ fun i _ ↦ hscore_cont_x (X' i ω_p) τ hτ
    have hstep_eq : fisherStep n ω_p = fun τ ↦
        τ + L_inv ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, logLikScore f τ (X' i ω_p)) := by
      ext τ; simp [fisherStep, sampleScore_def]
    rw [hstep_eq]
    exact continuousOn_id.add (L_inv.continuous.comp_continuousOn (hsum.const_smul (n : ℝ)⁻¹))
  -- Measurable Fisher scoring iterates `iterSeq n ω_p m` and limit estimator `τ_hat`
  let iterSeq : ℕ → Ω_prob → ℕ → EuclideanSpace ℝ (Fin p) := fun n ω_p m ↦
    Nat.recOn m τ₀ fun _ prev ↦ if ω_p ∈ G n then fisherStep n ω_p prev else τ₀
  have hiter_mem (n : ℕ) (ω_p : Ω_prob) (m : ℕ) : iterSeq n ω_p m ∈ B := by
    induction m with
    | zero => exact hτ₀_B
    | succ m ih =>
      change (if ω_p ∈ G n then fisherStep n ω_p (iterSeq n ω_p m) else τ₀) ∈ B
      split_ifs with hω
      · exact hfisher_maps n hω ih
      · exact hτ₀_B
  have hiter_meas (n m : ℕ) : Measurable (fun ω_p ↦ iterSeq n ω_p m) := by
    induction m with
    | zero => exact measurable_const
    | succ m ih =>
      have hstep_meas : Measurable (fun ω_p ↦ fisherStep n ω_p (iterSeq n ω_p m)) :=
        measurable_caratheodory_comp_isCompact hB_compact hτ₀_B
          (fun τ hτ ↦ measurable_const.add
            (L_inv.measurable.comp (hscore_meas_n n (hB_sub_ω hτ))))
          (hfisher_cont n) ih (fun ω_p ↦ hiter_mem n ω_p m)
      change Measurable (fun ω_p ↦ if ω_p ∈ G n then fisherStep n ω_p (iterSeq n ω_p m) else τ₀)
      exact Measurable.ite (hG_meas n) hstep_meas measurable_const
  -- Convergence and fixed-point characterization of `iterSeq n ω_p`
  have hiter_conv (n : ℕ) (ω_p : Ω_prob) :
      ∃ x_star ∈ B,
        Tendsto (fun m ↦ iterSeq n ω_p m) atTop (𝓝 x_star) ∧
        (ω_p ∈ G n →
          sampleScore f X' n ω_p x_star = 0 ∧
          ‖x_star - τ₀‖ ≤ 2 * ‖L_inv‖ * ‖sampleScore f X' n ω_p τ₀‖) := by
    by_cases hω : ω_p ∈ G n
    · have hmaps := hfisher_maps n hω
      let g_sub : B → B := hmaps.restrict (fisherStep n ω_p) B B
      have hcontr : ContractingWith (1 / 2 : ℝ≥0) g_sub := by
        refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
        have hcoe : (((1 / 2 : ℝ≥0) : ℝ)) = 1 / 2 := by norm_num
        rw [hcoe, Subtype.dist_eq, dist_eq_norm]
        exact hfisher_lip n hω x.2 y.2
      let _ : CompleteSpace B := isClosed_closedBall.isComplete.completeSpace_coe
      let _ : Nonempty B := ⟨⟨τ₀, hτ₀_B⟩⟩
      let x_sub : B := hcontr.fixedPoint g_sub
      have hiter_eq (m : ℕ) : iterSeq n ω_p m = (g_sub^[m] ⟨τ₀, hτ₀_B⟩).1 := by
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          change (if ω_p ∈ G n then fisherStep n ω_p (iterSeq n ω_p m) else τ₀) =
            (g_sub (g_sub^[m] ⟨τ₀, hτ₀_B⟩)).1
          rw [ite_eq_left hω, ih]; rfl
      have htend : Tendsto (fun m ↦ iterSeq n ω_p m) atTop (𝓝 x_sub.1) := by
        simp_rw [hiter_eq]
        exact continuous_subtype_val.tendsto x_sub |>.comp
          (hcontr.tendsto_iterate_fixedPoint ⟨τ₀, hτ₀_B⟩)
      have hfix : fisherStep n ω_p x_sub.1 = x_sub.1 :=
        congrArg Subtype.val hcontr.fixedPoint_isFixedPt
      have hzero : sampleScore f X' n ω_p x_sub.1 = 0 := by
        dsimp [fisherStep] at hfix
        have hlinv_zero : L_inv (sampleScore f X' n ω_p x_sub.1) = 0 :=
          add_eq_left.mp hfix
        rw [← hL_I₀_inv (sampleScore f X' n ω_p x_sub.1), hlinv_zero, map_zero]
      have herr : ‖x_sub.1 - τ₀‖ ≤ 2 * ‖L_inv‖ * ‖sampleScore f X' n ω_p τ₀‖ := by
        have hdist := hcontr.dist_fixedPoint_le ⟨τ₀, hτ₀_B⟩
        change dist τ₀ x_sub.1 ≤
          dist τ₀ (fisherStep n ω_p τ₀) / (1 - ((1 / 2 : ℝ≥0) : ℝ)) at hdist
        have hlhs : dist τ₀ x_sub.1 = ‖x_sub.1 - τ₀‖ := by rw [dist_comm, dist_eq_norm]
        have hrhs : dist τ₀ (fisherStep n ω_p τ₀) = ‖L_inv (sampleScore f X' n ω_p τ₀)‖ := by
          dsimp [fisherStep]; rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
        have hhalf : (1 : ℝ) - ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
        rw [hlhs, hrhs, hhalf] at hdist
        calc
          ‖x_sub.1 - τ₀‖ ≤ ‖L_inv (sampleScore f X' n ω_p τ₀)‖ / (1 / 2) := hdist
          _ = 2 * ‖L_inv (sampleScore f X' n ω_p τ₀)‖ := by ring
          _ ≤ 2 * (‖L_inv‖ * ‖sampleScore f X' n ω_p τ₀‖) :=
            mul_le_mul_of_nonneg_left (L_inv.le_opNorm _) (by norm_num)
          _ = 2 * ‖L_inv‖ * ‖sampleScore f X' n ω_p τ₀‖ := by ring
      exact ⟨x_sub.1, x_sub.2, htend, fun _ ↦ ⟨hzero, herr⟩⟩
    · have hconst (m : ℕ) : iterSeq n ω_p m = τ₀ := by
        induction m with
        | zero => rfl
        | succ m _ =>
          change (if ω_p ∈ G n then fisherStep n ω_p (iterSeq n ω_p m) else τ₀) = τ₀
          rw [ite_eq_right hω]
      exact ⟨τ₀, hτ₀_B, by simp_rw [hconst]; exact tendsto_const_nhds, fun hmem ↦ (hω hmem).elim⟩
  let τ_hat : ℕ → Ω_prob → EuclideanSpace ℝ (Fin p)
    | 0, _ => τ₀
    | n + 1, ω_p => limUnder atTop (fun m ↦ iterSeq (n + 1) ω_p m)
  have hτ_hat_meas (n : ℕ) : Measurable (τ_hat n) := by
    cases n with
    | zero => exact measurable_const
    | succ n =>
      refine measurable_of_tendsto_metrizable (hiter_meas (n + 1))
        (tendsto_pi_nhds.mpr fun ω_p ↦ ?_)
      obtain ⟨x_star, _, htend, _⟩ := hiter_conv (n + 1) ω_p
      simpa only [τ_hat, htend.limUnder_eq] using htend
  have hτ_hat_spec (n : ℕ) (ω_p : Ω_prob) :
      τ_hat (n + 1) ω_p ∈ B ∧
      (ω_p ∈ G (n + 1) →
        sampleScore f X' (n + 1) ω_p (τ_hat (n + 1) ω_p) = 0 ∧
        ‖τ_hat (n + 1) ω_p - τ₀‖ ≤ 2 * ‖L_inv‖ * ‖sampleScore f X' (n + 1) ω_p τ₀‖) := by
    obtain ⟨x_star, hx_B, htend, hprop⟩ := hiter_conv (n + 1) ω_p
    have heq : τ_hat (n + 1) ω_p = x_star := htend.limUnder_eq
    rw [heq]
    exact ⟨hx_B, hprop⟩
  -- (1) Almost-sure and w.p. → 1 root of the log-likelihood score equations
  have hroot_ae : ∀ᵐ ω_p ∂P, ∀ᶠ n in atTop,
      τ_hat (n + 1) ω_p ∈ ω ∧
      ∑ i ∈ Finset.range (n + 1), logLikScore f (τ_hat (n + 1) ω_p) (X i ω_p) = 0 := by
    filter_upwards [hG_ae, hX'_all] with ω_p hG_ev hX_eq
    filter_upwards [hG_ev] with n hnG
    obtain ⟨hx_B, hprop⟩ := hτ_hat_spec n ω_p
    have hzero' := (sampleScore_eq_zero_iff (Nat.succ_ne_zero n)).mp (hprop hnG).1
    have hsum_eq : ∑ i ∈ Finset.range (n + 1), logLikScore f (τ_hat (n + 1) ω_p) (X i ω_p) =
        ∑ i ∈ Finset.range (n + 1), logLikScore f (τ_hat (n + 1) ω_p) (X' i ω_p) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hX_eq i]
    exact ⟨hB_sub_ω hx_B, hsum_eq.trans hzero'⟩
  have hroot_prob : Tendsto (fun n ↦ P.real {ω_p | τ_hat (n + 1) ω_p ∈ ω ∧
      ∑ i ∈ Finset.range (n + 1), logLikScore f (τ_hat (n + 1) ω_p) (X i ω_p) = 0})
      atTop (𝓝 1) := by
    let G_clean : ℕ → Set Ω_prob := fun n ↦ G (n + 1) \ N_bad
    have hG_clean_meas (n : ℕ) : MeasurableSet (G_clean n) :=
      (hG_meas (n + 1)).diff hN_bad_meas
    have hG_clean_ae : ∀ᵐ ω_p ∂P, ∀ᶠ n in atTop, ω_p ∈ G_clean n := by
      filter_upwards [hG_ae, hN_bad_ae] with ω_p hG_ev hnot_bad
      exact hG_ev.mono fun _ hnG ↦ ⟨hnG, hnot_bad⟩
    have hcomp := (tendsto_measureReal_one_of_ae_eventually hG_clean_meas hG_clean_ae)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hcomp tendsto_const_nhds
      (fun n ↦ measureReal_mono (fun ω_p ⟨hnG, hnot_bad⟩ ↦ ?_) (measure_ne_top P _))
      (fun n ↦ (measureReal_mono (subset_univ _) (measure_ne_top P _)).trans_eq probReal_univ)
    have hX_eq (i : ℕ) : X' i ω_p = X i ω_p := by
      by_contra hne
      exact hnot_bad (subset_toMeasurable P _ ⟨i, hne⟩)
    obtain ⟨hx_B, hprop⟩ := hτ_hat_spec n ω_p
    have hzero' := (sampleScore_eq_zero_iff (Nat.succ_ne_zero n)).mp (hprop hnG).1
    have hsum_eq : ∑ i ∈ Finset.range (n + 1), logLikScore f (τ_hat (n + 1) ω_p) (X i ω_p) =
        ∑ i ∈ Finset.range (n + 1), logLikScore f (τ_hat (n + 1) ω_p) (X' i ω_p) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hX_eq i]
    exact ⟨hB_sub_ω hx_B, hsum_eq.trans hzero'⟩
  -- (2) Strong almost-sure consistency and weak / coordinatewise consistency in probability
  have hcons_ae : ∀ᵐ ω_p ∂P, Tendsto (fun n ↦ τ_hat (n + 1) ω_p) atTop (𝓝 τ₀) := by
    filter_upwards [hG_ae, hscore_ae_zero] with ω_p hG_ev hs_zero
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdom : Tendsto (fun n ↦ 2 * ‖L_inv‖ * ‖sampleScore f X' (n + 1) ω_p τ₀‖)
        atTop (𝓝 0) := by simpa using hs_zero.norm.const_mul (2 * ‖L_inv‖)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
    exact hG_ev.mono fun n hnG ↦ ((hτ_hat_spec n ω_p).2 hnG).2
  have hcons_norm (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ P.real {ω_p | ε ≤ ‖τ_hat (n + 1) ω_p - τ₀‖}) atTop (𝓝 0) := by
    refine tendsto_measureReal_ge_zero_of_ae_tendsto_zero
      (fun n ↦ ((hτ_hat_meas (n + 1)).sub measurable_const).norm) ?_ hε
    filter_upwards [hcons_ae] with ω_p hω
    exact tendsto_iff_norm_sub_tendsto_zero.mp hω
  have hcons_coord (j : Fin p) (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ P.real {ω_p | ε ≤ |τ_hat (n + 1) ω_p j - τ₀ j|}) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω_p hω ↦ ?_)
      (hcons_norm ε hε)
    exact le_trans hω (PiLp.norm_apply_le (τ_hat (n + 1) ω_p - τ₀) j)
  -- (3) Integrability and Fréchet differentiability of population score `Ψ` at `τ₀`
  have hscore_τ_int {τ : EuclideanSpace ℝ (Fin p)} (hτ : τ ∈ B) :
      Integrable (logLikScore f τ) P₀ := by
    have hdiff_int : Integrable (fun x ↦ logLikScore f τ x - logLikScore f τ₀ x) P₀ := by
      have hmeas_diff : Measurable (fun x ↦ logLikScore f τ x - logLikScore f τ₀ x) :=
        (measurable_logLikScore_of_seamRegular hReg (hB_sub_ω hτ)).sub
          (measurable_logLikScore_of_seamRegular hReg hReg.mem_nhd)
      have hdom_int : Integrable (fun x ↦ (K_env r x + H_bound x) * ‖τ - τ₀‖) P₀ :=
        (hK_int.add hH_bound_int).mul_const ‖τ - τ₀‖
      refine hdom_int.norm.mono' hmeas_diff.aestronglyMeasurable (ae_of_all P₀ fun x ↦ ?_)
      have h1 := hK_lip hr_pos hr_le_r₀ x hτ hτ₀_B
      have h2 := hH_op_le x (τ - τ₀)
      have hsplit : logLikScore f τ x - logLikScore f τ₀ x =
          ((logLikScore f τ x - (H_reg x).toEuclideanLin τ) -
            (logLikScore f τ₀ x - (H_reg x).toEuclideanLin τ₀)) +
            (H_reg x).toEuclideanLin (τ - τ₀) := by rw [map_sub]; abel
      rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg (hK_nn hr_pos.le x) (hH_bound_nn x))
        (norm_nonneg _)), hsplit]
      calc
        ‖((logLikScore f τ x - (H_reg x).toEuclideanLin τ) -
            (logLikScore f τ₀ x - (H_reg x).toEuclideanLin τ₀)) +
            (H_reg x).toEuclideanLin (τ - τ₀)‖
            ≤ K_env r x * ‖τ - τ₀‖ + H_bound x * ‖τ - τ₀‖ :=
          (norm_add_le _ _).trans (add_le_add h1 h2)
        _ = (K_env r x + H_bound x) * ‖τ - τ₀‖ := (add_mul _ _ _).symm
    have hadd : Integrable (fun x ↦ (logLikScore f τ x - logLikScore f τ₀ x) + logLikScore f τ₀ x)
        P₀ := hdiff_int.add hscore_int
    simpa only [sub_add_cancel] using hadd
  let Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun τ ↦
    if τ ∈ B then -∫ x, logLikScore f τ x ∂P₀ else L_I₀ (τ - τ₀)
  have hΨ0 : Ψ τ₀ = 0 := by
    change (if τ₀ ∈ B then -∫ x, logLikScore f τ₀ x ∂P₀ else L_I₀ (τ₀ - τ₀)) = 0
    rw [ite_eq_left hτ₀_B, hReg.integral_score_eq_zero, neg_zero]
  have hH_vec_int (v : EuclideanSpace ℝ (Fin p)) :
      Integrable (fun x ↦ (H_reg x).toEuclideanLin v) P₀ := by
    have hmeas_Hv : Measurable (fun x ↦ (H_reg x).toEuclideanLin v) := by
      have hpi : Measurable (fun x (j : Fin p) ↦ ((H_reg x).toEuclideanLin v) j) :=
        Measurable.of_eval fun j ↦ by
          change Measurable (fun x ↦ ∑ k : Fin p, H_reg x j k * v k)
          exact Finset.measurable_sum Finset.univ fun k _ ↦ (hH_meas j k).mul_const (v k)
      exact (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).measurable.comp hpi
    refine (hH_bound_int.mul_const ‖v‖).norm.mono' hmeas_Hv.aestronglyMeasurable
      (ae_of_all P₀ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hH_bound_nn x) (norm_nonneg v))]
    exact hH_op_le x v
  have hH_vec_mean (v : EuclideanSpace ℝ (Fin p)) :
      ∫ x, (H_reg x).toEuclideanLin v ∂P₀ = -L_I₀ v := by
    ext j
    have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (hH_vec_int v)
    change (∫ x, (H_reg x).toEuclideanLin v ∂P₀).ofLp j = -(L_I₀ v).ofLp j
    have hcomm' : ∫ x, ((H_reg x).toEuclideanLin v).ofLp j ∂P₀ =
        (∫ x, (H_reg x).toEuclideanLin v ∂P₀).ofLp j := hcomm
    rw [← hcomm']
    have hpt (x : 𝒳) : ((H_reg x).toEuclideanLin v).ofLp j = ∑ k : Fin p, H_reg x j k * v k := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun k _ ↦ (hH_int j k).mul_const (v k)]
    simp_rw [integral_mul_const, hH_mean]
    simp [L_I₀, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      neg_mul, Finset.sum_neg_distrib]
  have hΨ_rem_le {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ r)
      {τ : EuclideanSpace ℝ (Fin p)} (hτ_δ : τ ∈ closedBall τ₀ δ) :
      ‖Ψ τ - Ψ τ₀ - L_I₀ (τ - τ₀)‖ ≤ (∫ x, K_env δ x ∂P₀) * ‖τ - τ₀‖ := by
    have hτ_B : τ ∈ B := closedBall_subset_closedBall hδ_le hτ_δ
    have hΨ_τ : Ψ τ = -∫ x, logLikScore f τ x ∂P₀ := by
      dsimp [Ψ]; exact ite_eq_left hτ_B
    rw [hΨ_τ, hΨ0, sub_zero]
    let rem_τ : 𝒳 → EuclideanSpace ℝ (Fin p) := fun x ↦
      -((logLikScore f τ x - (H_reg x).toEuclideanLin τ) -
        (logLikScore f τ₀ x - (H_reg x).toEuclideanLin τ₀))
    have hrem_eq (x : 𝒳) : rem_τ x =
        (-logLikScore f τ x + logLikScore f τ₀ x) + (H_reg x).toEuclideanLin (τ - τ₀) := by
      dsimp [rem_τ]; rw [map_sub]; abel
    have hrem_fn : rem_τ = fun x ↦
        (-logLikScore f τ x + logLikScore f τ₀ x) + (H_reg x).toEuclideanLin (τ - τ₀) :=
      funext hrem_eq
    have hrem_int : Integrable rem_τ P₀ := by
      rw [hrem_fn]
      exact (((hscore_τ_int hτ_B).neg.add hscore_int).add (hH_vec_int (τ - τ₀)))
    have hint_eq : -∫ x, logLikScore f τ x ∂P₀ - L_I₀ (τ - τ₀) = ∫ x, rem_τ x ∂P₀ := by
      have hneg_add_int : Integrable (fun x ↦ -logLikScore f τ x + logLikScore f τ₀ x) P₀ :=
        (hscore_τ_int hτ_B).neg.add hscore_int
      have h1 : ∫ x, (-logLikScore f τ x + logLikScore f τ₀ x) +
          (H_reg x).toEuclideanLin (τ - τ₀) ∂P₀ =
          ∫ x, (-logLikScore f τ x + logLikScore f τ₀ x) ∂P₀ +
          ∫ x, (H_reg x).toEuclideanLin (τ - τ₀) ∂P₀ :=
        integral_add hneg_add_int (hH_vec_int (τ - τ₀))
      have h2 : ∫ x, (-logLikScore f τ x + logLikScore f τ₀ x) ∂P₀ =
          ∫ x, -logLikScore f τ x ∂P₀ + ∫ x, logLikScore f τ₀ x ∂P₀ :=
        integral_add (hscore_τ_int hτ_B).neg hscore_int
      rw [hrem_fn]
      change -∫ x, logLikScore f τ x ∂P₀ - L_I₀ (τ - τ₀) =
        ∫ x, (-logLikScore f τ x + logLikScore f τ₀ x) + (H_reg x).toEuclideanLin (τ - τ₀) ∂P₀
      rw [h1, h2, integral_neg, hReg.integral_score_eq_zero, add_zero, hH_vec_mean,
        sub_eq_add_neg]
    rw [hint_eq]
    calc
      ‖∫ x, rem_τ x ∂P₀‖ ≤ ∫ x, ‖rem_τ x‖ ∂P₀ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, K_env δ x * ‖τ - τ₀‖ ∂P₀ := by
        refine integral_mono hrem_int.norm (hK_int.mul_const ‖τ - τ₀‖) fun x ↦ ?_
        dsimp [rem_τ]; rw [norm_neg]
        exact hK_lip hδ_pos (hδ_le.trans hr_le_r₀) x hτ_δ (mem_closedBall_self hδ_pos.le)
      _ = (∫ x, K_env δ x ∂P₀) * ‖τ - τ₀‖ := integral_mul_const _ _
  have hΨ_deriv : HasFDerivAt Ψ L_I₀ τ₀ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc_pos ↦ ?_
    have hev_δ : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        (∫ x, K_env δ x ∂P₀ < c) ∧ 0 < δ ∧ δ ≤ r :=
      (hK_tendsto_zero.eventually (gt_mem_nhds hc_pos)).and
        (eventually_nhdsWithin_of_forall (fun _ h ↦ h) |>.and
          (eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds hr_pos)))
    obtain ⟨δ, hδ_c, hδ_pos, hδ_le_r⟩ := hev_δ.exists
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin p)) hδ_pos] with h hh
    have hh_le : ‖h‖ ≤ δ := by
      have hlt : dist h 0 < δ := Metric.mem_ball.mp hh
      rw [dist_zero_right] at hlt; exact hlt.le
    have hτ_δ : τ₀ + h ∈ closedBall τ₀ δ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hh_le
    have hbound := hΨ_rem_le hδ_pos hδ_le_r hτ_δ
    rw [add_sub_cancel_left] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right hδ_c.le (norm_nonneg h))
  -- (4) Multivariate i.i.d. CLT for the negative empirical score at `τ₀`
  let r_seq : ℕ → ℝ := fun n ↦ √((n : ℝ) + 1)
  have hr_pos_seq (n : ℕ) : 0 < r_seq n := by dsimp [r_seq]; positivity
  have hr_top : Tendsto r_seq atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let Y_score : ℕ → Ω_prob → EuclideanSpace ℝ (Fin p) :=
    fun k ω_p ↦ -logLikScore f τ₀ (X' k ω_p)
  have hY_meas : Measurable (fun x ↦ -logLikScore f τ₀ x) :=
    (measurable_logLikScore_of_seamRegular hReg hReg.mem_nhd).neg
  have hY_indep : iIndepFun Y_score P :=
    hindep'.comp (fun _ x ↦ -logLikScore f τ₀ x) (fun _ ↦ hY_meas)
  have hY_ident (k : ℕ) : IdentDistrib (Y_score k) (Y_score 0) P P :=
    (hX'_ident k).comp hY_meas
  have hY_Lp : MemLp (Y_score 0) 2 P := by
    have hLp0 : MemLp (fun x ↦ -logLikScore f τ₀ x) 2 P₀ := hReg.memLp_score_two.neg
    rw [← hP₀_eq] at hLp0
    exact (memLp_map_measure_iff hY_meas.aestronglyMeasurable (hlaw' 0).aemeasurable).mp hLp0
  have hY_mean : ∫ ω_p, Y_score 0 ω_p ∂P = 0 := by
    have hmap : ∫ ω_p, Y_score 0 ω_p ∂P = ∫ x, -logLikScore f τ₀ x ∂P₀ := by
      rw [← hP₀_eq, integral_map (hlaw' 0).aemeasurable hY_meas.aestronglyMeasurable]
    rw [hmap, integral_neg, hReg.integral_score_eq_zero, neg_zero]
  have hY_cov : TauCeti.covMatrix (P.map (Y_score 0)) = I₀ := by
    ext j k
    rw [covMatrix_map_apply hY_Lp j k]
    have hj_int : Integrable (fun ω_p ↦ Y_score 0 ω_p j) P :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp (hY_Lp.integrable one_le_two)
    have hk_int : Integrable (fun ω_p ↦ Y_score 0 ω_p k) P :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp (hY_Lp.integrable one_le_two)
    have hj_mean : ∫ ω_p, Y_score 0 ω_p j ∂P = 0 := by
      have hc := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (hY_Lp.integrable one_le_two)
      change ∫ ω_p, (Y_score 0 ω_p).ofLp j ∂P =
          (EuclideanSpace.proj (𝕜 := ℝ) j) (∫ ω_p, Y_score 0 ω_p ∂P) at hc
      rw [hc, hY_mean, map_zero]
    have hk_mean : ∫ ω_p, Y_score 0 ω_p k ∂P = 0 := by
      have hc := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm (hY_Lp.integrable one_le_two)
      change ∫ ω_p, (Y_score 0 ω_p).ofLp k ∂P =
          (EuclideanSpace.proj (𝕜 := ℝ) k) (∫ ω_p, Y_score 0 ω_p ∂P) at hc
      rw [hc, hY_mean, map_zero]
    rw [covariance, hj_mean, hk_mean]
    simp only [sub_zero]
    have hprod_meas : Measurable (fun x : 𝒳 ↦ (-logLikScore f τ₀ x j) * (-logLikScore f τ₀ x k)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp
        (measurable_logLikScore_of_seamRegular hReg hReg.mem_nhd)).neg.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) k).measurable.comp
        (measurable_logLikScore_of_seamRegular hReg hReg.mem_nhd)).neg)
    have hmap : ∫ ω_p, Y_score 0 ω_p j * Y_score 0 ω_p k ∂P =
        ∫ x, (-logLikScore f τ₀ x j) * (-logLikScore f τ₀ x k) ∂P₀ := by
      rw [← hP₀_eq, integral_map (hlaw' 0).aemeasurable hprod_meas.aestronglyMeasurable]
      rfl
    rw [hmap]
    simp only [neg_mul_neg]
    exact hReg.bartlett_identity j k
  let Ψ_est : ℕ → Ω_prob → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
    fun n ω_p τ ↦ -sampleScore f X' (n + 1) ω_p τ
  have hCLT : TendstoInDistribution (fun n ω_p ↦ r_seq n • Ψ_est n ω_p τ₀) atTop
      (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (fun _ ↦ P)
      (multivariateGaussian 0 I₀) := by
    have hZ_law : HasLaw (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
        (multivariateGaussian 0 (TauCeti.covMatrix (P.map (Y_score 0))))
        (multivariateGaussian 0 I₀) := hY_cov.symm ▸ HasLaw.id
    have hraw := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
      hY_indep hY_ident hY_Lp hZ_law
    have hmeas_seq (n : ℕ) : Measurable (fun ω_p ↦ r_seq n • Ψ_est n ω_p τ₀) :=
      (hscore_meas_n (n + 1) hReg.mem_nhd).neg.const_smul (r_seq n)
    have hfun_eq (n : ℕ) :
        (fun ω_p ↦ (√((n + 1 : ℕ) : ℝ))⁻¹ •
          (∑ k ∈ Finset.range (n + 1), Y_score k ω_p -
            ((n + 1 : ℕ) : ℝ) • ∫ ω', Y_score 0 ω' ∂P)) =
        fun ω_p ↦ r_seq n • Ψ_est n ω_p τ₀ := by
      ext ω_p
      have hm_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hsqrt_inv : √((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = (√((n : ℝ) + 1))⁻¹ := by
        have hsq : √((n : ℝ) + 1) * √((n : ℝ) + 1) = (n : ℝ) + 1 := Real.mul_self_sqrt hm_pos.le
        field_simp [(Real.sqrt_pos.mpr hm_pos).ne', hm_pos.ne']
        linarith
      simp only [hY_mean, smul_zero, sub_zero, Nat.cast_add, Nat.cast_one,
        Y_score, Finset.sum_neg_distrib, smul_neg, Ψ_est, sampleScore_def, r_seq, smul_smul,
        hsqrt_inv]
    refine ⟨fun n ↦ (hmeas_seq n).aemeasurable, aemeasurable_id, ?_⟩
    have htend := hraw.tendsto.comp (tendsto_add_atTop_nat 1)
    refine htend.congr fun n ↦ ?_
    refine ProbabilityMeasure.toMeasure_injective ?_
    change Measure.map (fun ω_p ↦ (√((n + 1 : ℕ) : ℝ))⁻¹ •
        (∑ k ∈ Finset.range (n + 1), Y_score k ω_p -
          ((n + 1 : ℕ) : ℝ) • ∫ ω', Y_score 0 ω' ∂P)) P =
      Measure.map (fun ω_p ↦ r_seq n • Ψ_est n ω_p τ₀) P
    rw [hfun_eq n]
  -- (5) Approximate Z-estimator and stochastic equicontinuity for `MEstimator`
  let θ_hat : ℕ → Ω_prob → EuclideanSpace ℝ (Fin p) := fun n ↦ τ_hat (n + 1)
  have hZ_approx (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ P.real {ω_p | ε ≤ ‖r_seq n • Ψ_est n ω_p (θ_hat n ω_p)‖})
        atTop (𝓝 0) := by
    have hG_prob := tendsto_measureReal_one_of_ae_eventually (fun n ↦ hG_meas (n + 1)) hG_ae
    have hG_compl : Tendsto (fun n ↦ P.real (G (n + 1))ᶜ) atTop (𝓝 0) := by
      have heq (n : ℕ) : P.real (G (n + 1))ᶜ = 1 - P.real (G (n + 1)) :=
        probReal_compl_eq_one_sub (hG_meas (n + 1))
      simp_rw [heq]
      have hsub : Tendsto (fun n ↦ (1 : ℝ) - P.real (G (n + 1))) atTop (𝓝 ((1 : ℝ) - 1)) :=
        tendsto_const_nhds.sub hG_prob
      simpa using hsub
    have hsub (n : ℕ) : {ω_p | ε ≤ ‖r_seq n • Ψ_est n ω_p (θ_hat n ω_p)‖} ⊆ (G (n + 1))ᶜ := by
      intro ω_p hω hnG
      have hzero := ((hτ_hat_spec n ω_p).2 hnG).1
      have hle : ε ≤ ‖r_seq n • Ψ_est n ω_p (θ_hat n ω_p)‖ := hω
      simp only [Ψ_est, θ_hat, hzero, neg_zero, smul_zero, norm_zero] at hle
      exact not_lt_of_ge hle hε
    exact squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_mono (hsub n) (measure_ne_top P _)) hG_compl
  have hequicont (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ P.real {ω_p | ε * ((r_seq n)⁻¹ + ‖θ_hat n ω_p - τ₀‖) ≤
        ‖(Ψ_est n ω_p (θ_hat n ω_p) - Ψ (θ_hat n ω_p)) - (Ψ_est n ω_p τ₀ - Ψ τ₀)‖})
        atTop (𝓝 0) := by
    have hε3 : 0 < ε / 3 := by positivity
    have hev_δ : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        (∫ x, K_env δ x ∂P₀ < ε / 6) ∧ 0 < δ ∧ δ ≤ r :=
      (hK_tendsto_zero.eventually (gt_mem_nhds (by positivity : 0 < ε / 6))).and
        (eventually_nhdsWithin_of_forall (fun _ h ↦ h) |>.and
          (eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds hr_pos)))
    obtain ⟨δ, hδ_int_lt, hδ_pos, hδ_le_r⟩ := hev_δ.exists
    let Kδ_avg : ℕ → Ω_prob → ℝ := fun n ω_p ↦
      ((n : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (n + 1), K_env δ (X' i ω_p)
    have hKδ_meas (n : ℕ) : Measurable (Kδ_avg n) :=
      measurable_const.mul (Finset.measurable_sum (Finset.range (n + 1)) fun i _ ↦
        hK_meas.comp (hX'_meas i))
    have hKδ_prob : Tendsto (fun n ↦ P.real {ω_p | ε / 3 ≤ Kδ_avg n ω_p}) atTop (𝓝 0) := by
      have hcompl : Tendsto (fun n ↦ P.real {ω_p | Kδ_avg n ω_p < ε / 3}) atTop (𝓝 1) := by
        refine tendsto_measureReal_one_of_ae_eventually
          (fun n ↦ measurableSet_lt (hKδ_meas n) measurable_const) ?_
        filter_upwards [hslln_scalar hK_meas hK_int] with ω_p hω
        have hlt_lim : ∫ x, K_env δ x ∂P₀ < ε / 3 := by linarith [hδ_int_lt]
        exact hω.eventually (gt_mem_nhds hlt_lim)
      have heq (n : ℕ) : P.real {ω_p | ε / 3 ≤ Kδ_avg n ω_p} =
          1 - P.real {ω_p | Kδ_avg n ω_p < ε / 3} := by
        have hset : {ω_p | ε / 3 ≤ Kδ_avg n ω_p} = {ω_p | Kδ_avg n ω_p < ε / 3}ᶜ := by
          ext ω_p; simp [not_lt]
        rw [hset, probReal_compl_eq_one_sub (measurableSet_lt (hKδ_meas n) measurable_const)]
      simp_rw [heq]
      have hsub : Tendsto (fun n ↦ (1 : ℝ) - P.real {ω_p | Kδ_avg n ω_p < ε / 3})
          atTop (𝓝 ((1 : ℝ) - 1)) := tendsto_const_nhds.sub hcompl
      simpa using hsub
    have hHerr_prob : Tendsto (fun n ↦ P.real {ω_p | ε / 3 ≤ H_err (n + 1) ω_p})
        atTop (𝓝 0) :=
      tendsto_measureReal_ge_zero_of_ae_tendsto_zero (fun n ↦ hHerr_meas (n + 1))
        hHerr_ae_zero hε3
    have hdom_prob : Tendsto (fun n ↦
        (P.real {ω_p | δ ≤ ‖θ_hat n ω_p - τ₀‖} + P.real {ω_p | ε / 3 ≤ Kδ_avg n ω_p}) +
          P.real {ω_p | ε / 3 ≤ H_err (n + 1) ω_p}) atTop (𝓝 0) := by
      simpa using ((hcons_norm δ hδ_pos).add hKδ_prob).add hHerr_prob
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hdom_prob
    have hsub : {ω_p | ε * ((r_seq n)⁻¹ + ‖θ_hat n ω_p - τ₀‖) ≤
        ‖(Ψ_est n ω_p (θ_hat n ω_p) - Ψ (θ_hat n ω_p)) - (Ψ_est n ω_p τ₀ - Ψ τ₀)‖} ⊆
        ({ω_p | δ ≤ ‖θ_hat n ω_p - τ₀‖} ∪ {ω_p | ε / 3 ≤ Kδ_avg n ω_p}) ∪
          {ω_p | ε / 3 ≤ H_err (n + 1) ω_p} := by
      intro ω_p hω
      simp only [mem_ofPred_eq, mem_union] at hω ⊢
      by_contra! hgood
      obtain ⟨⟨hδ_lt, hKδ_lt⟩, hHerr_lt⟩ := hgood
      let τ : EuclideanSpace ℝ (Fin p) := θ_hat n ω_p
      have hτ_δ : τ ∈ closedBall τ₀ δ := by
        rw [mem_closedBall, dist_eq_norm]; exact hδ_lt.le
      have hpop_le := hΨ_rem_le hδ_pos hδ_le_r hτ_δ
      let ΔH : Matrix (Fin p) (Fin p) ℝ :=
        fun j k ↦ (((n : ℝ) + 1)⁻¹ *
          ∑ i ∈ Finset.range (n + 1), H_reg (X' i ω_p) j k) + I₀ j k
      let rem : 𝒳 → EuclideanSpace ℝ (Fin p) := fun x ↦
        (logLikScore f τ x - (H_reg x).toEuclideanLin τ) -
          (logLikScore f τ₀ x - (H_reg x).toEuclideanLin τ₀)
      have hemp_id : Ψ_est n ω_p τ - Ψ_est n ω_p τ₀ - L_I₀ (τ - τ₀) =
          -(ΔH.toEuclideanLin (τ - τ₀) +
            ((n : ℝ) + 1)⁻¹ • ∑ i ∈ Finset.range (n + 1), rem (X' i ω_p)) := by
        ext j
        have hPsi (τ' : EuclideanSpace ℝ (Fin p)) : (Ψ_est n ω_p τ').ofLp j =
            -((n : ℝ) + 1)⁻¹ *
              ∑ i ∈ Finset.range (n + 1), (logLikScore f τ' (X' i ω_p)).ofLp j := by
          simp [Ψ_est, sampleScore_def, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
            WithLp.ofLp_sum, Finset.sum_apply, Nat.cast_add, Nat.cast_one]
        have hL : (L_I₀ (τ - τ₀)).ofLp j = ∑ k : Fin p, I₀ j k * (τ.ofLp k - τ₀.ofLp k) := by
          simp [L_I₀, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        have hD : (ΔH.toEuclideanLin (τ - τ₀)).ofLp j =
            ((n : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (n + 1),
              ∑ k : Fin p, H_reg (X' i ω_p) j k * (τ.ofLp k - τ₀.ofLp k) +
            ∑ k : Fin p, I₀ j k * (τ.ofLp k - τ₀.ofLp k) := by
          change ∑ k : Fin p, ((((n : ℝ) + 1)⁻¹ *
              ∑ i ∈ Finset.range (n + 1), H_reg (X' i ω_p) j k) +
              I₀ j k) * (τ.ofLp k - τ₀.ofLp k) = _
          simp_rw [add_mul, Finset.sum_add_distrib]
          congr 1
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
        have hR : (((n : ℝ) + 1)⁻¹ • ∑ i ∈ Finset.range (n + 1), rem (X' i ω_p)).ofLp j =
            ((n : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (n + 1),
              ((logLikScore f τ (X' i ω_p)).ofLp j - (logLikScore f τ₀ (X' i ω_p)).ofLp j -
                ∑ k : Fin p, H_reg (X' i ω_p) j k * (τ.ofLp k - τ₀.ofLp k)) := by
          simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
            PiLp.sub_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, rem]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hlin : ∑ k : Fin p, H_reg (X' i ω_p) j k * (τ.ofLp k - τ₀.ofLp k) =
              ∑ k : Fin p, H_reg (X' i ω_p) j k * τ.ofLp k -
                ∑ k : Fin p, H_reg (X' i ω_p) j k * τ₀.ofLp k := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_sub _ _ _
          linarith
        change (Ψ_est n ω_p τ).ofLp j - (Ψ_est n ω_p τ₀).ofLp j - (L_I₀ (τ - τ₀)).ofLp j =
          -((ΔH.toEuclideanLin (τ - τ₀)).ofLp j +
            (((n : ℝ) + 1)⁻¹ • ∑ i ∈ Finset.range (n + 1), rem (X' i ω_p)).ofLp j)
        rw [hPsi τ, hPsi τ₀, hL, hD, hR]
        simp only [Finset.sum_sub_distrib]
        ring
      have hΔH_le : ‖ΔH.toEuclideanLin (τ - τ₀)‖ ≤ H_err (n + 1) ω_p * ‖τ - τ₀‖ := by
        have hentry (j k : Fin p) : ‖ΔH j k‖ ≤ ∑ j' : Fin p, ∑ k' : Fin p, |ΔH j' k'| := by
          rw [Real.norm_eq_abs]
          exact (Finset.single_le_sum (f := fun k' ↦ |ΔH j k'|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)).trans
            (Finset.single_le_sum (f := fun j' ↦ ∑ k' : Fin p, |ΔH j' k'|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ j))
        simpa only [H_err, Nat.cast_add, Nat.cast_one, ΔH, Fintype.card_fin] using
          Matrix.norm_toEuclideanLin_le_of_entry_le_square hentry (τ - τ₀)
      have hrem_le : ‖((n : ℝ) + 1)⁻¹ • ∑ i ∈ Finset.range (n + 1), rem (X' i ω_p)‖ ≤
          Kδ_avg n ω_p * ‖τ - τ₀‖ := by
        have hnn_inv : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
        rw [norm_smul, Real.norm_of_nonneg hnn_inv]
        calc
          ((n : ℝ) + 1)⁻¹ * ‖∑ i ∈ Finset.range (n + 1), rem (X' i ω_p)‖
              ≤ ((n : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (n + 1), ‖rem (X' i ω_p)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) hnn_inv
          _ ≤ ((n : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (n + 1), K_env δ (X' i ω_p) * ‖τ - τ₀‖ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              hK_lip hδ_pos (hδ_le_r.trans hr_le_r₀) (X' i ω_p) hτ_δ
                (mem_closedBall_self hδ_pos.le)) hnn_inv
          _ = Kδ_avg n ω_p * ‖τ - τ₀‖ := by rw [← Finset.sum_mul, ← mul_assoc]
      have htot_eq : (Ψ_est n ω_p τ - Ψ τ) - (Ψ_est n ω_p τ₀ - Ψ τ₀) =
          (Ψ_est n ω_p τ - Ψ_est n ω_p τ₀ - L_I₀ (τ - τ₀)) -
            (Ψ τ - Ψ τ₀ - L_I₀ (τ - τ₀)) := by abel
      have hemp_le : ‖Ψ_est n ω_p τ - Ψ_est n ω_p τ₀ - L_I₀ (τ - τ₀)‖ ≤
          (H_err (n + 1) ω_p + Kδ_avg n ω_p) * ‖τ - τ₀‖ := by
        rw [hemp_id, norm_neg]
        calc
          ‖ΔH.toEuclideanLin (τ - τ₀) +
              ((n : ℝ) + 1)⁻¹ • ∑ i ∈ Finset.range (n + 1), rem (X' i ω_p)‖
              ≤ H_err (n + 1) ω_p * ‖τ - τ₀‖ + Kδ_avg n ω_p * ‖τ - τ₀‖ :=
            (norm_add_le _ _).trans (add_le_add hΔH_le hrem_le)
          _ = (H_err (n + 1) ω_p + Kδ_avg n ω_p) * ‖τ - τ₀‖ := (add_mul _ _ _).symm
      have htot_le : ‖(Ψ_est n ω_p τ - Ψ τ) - (Ψ_est n ω_p τ₀ - Ψ τ₀)‖ ≤ ε * ‖τ - τ₀‖ := by
        rw [htot_eq]
        calc
          ‖(Ψ_est n ω_p τ - Ψ_est n ω_p τ₀ - L_I₀ (τ - τ₀)) -
              (Ψ τ - Ψ τ₀ - L_I₀ (τ - τ₀))‖
              ≤ (H_err (n + 1) ω_p + Kδ_avg n ω_p) * ‖τ - τ₀‖ +
                  (∫ x, K_env δ x ∂P₀) * ‖τ - τ₀‖ :=
            (norm_sub_le _ _).trans (add_le_add hemp_le hpop_le)
          _ = (H_err (n + 1) ω_p + Kδ_avg n ω_p + ∫ x, K_env δ x ∂P₀) * ‖τ - τ₀‖ := by ring
          _ ≤ ε * ‖τ - τ₀‖ :=
            mul_le_mul_of_nonneg_right (by linarith [hHerr_lt, hKδ_lt, hδ_int_lt]) (norm_nonneg _)
      have hstrict : ε * ‖τ - τ₀‖ < ε * ((r_seq n)⁻¹ + ‖τ - τ₀‖) :=
        mul_lt_mul_of_pos_left (lt_add_of_pos_left _ (inv_pos.mpr (hr_pos_seq n))) hε
      exact not_lt_of_ge hω (htot_le.trans_lt hstrict)
    exact (measureReal_mono hsub).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  -- (6) Bahadur asymptotic linearity and multivariate Gaussian limit via `MEstimator`
  have hbah_X' (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ P.real {ω_p | ε ≤ ‖r_seq n • (θ_hat n ω_p - τ₀) -
        I₀⁻¹.toEuclideanLin (r_seq n • sampleScore f X' (n + 1) ω_p τ₀)‖}) atTop (𝓝 0) := by
    have hΨ_deriv_cle : HasFDerivAt Ψ (I₀.toEuclideanCLE hI₀_unit.ne_zero :
        EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) τ₀ := by
      rwa [Matrix.coe_toEuclideanCLE]
    have hraw := tendsto_bahadur_representation_of_zEstimator
      (V := I₀.toEuclideanCLE hI₀_unit.ne_zero) hr_top hΨ0 hΨ_deriv_cle hcons_norm hZ_approx
      hequicont hCLT hε
    refine hraw.congr fun n ↦ ?_
    congr 1; ext ω_p
    change ε ≤ ‖r_seq n • (τ_hat (n + 1) ω_p - τ₀) +
        (I₀.toEuclideanCLE hI₀_unit.ne_zero).symm (r_seq n • Ψ_est n ω_p τ₀)‖ ↔
      ε ≤ ‖r_seq n • (θ_hat n ω_p - τ₀) -
        I₀⁻¹.toEuclideanLin (r_seq n • sampleScore f X' (n + 1) ω_p τ₀)‖
    simp only [Ψ_est, θ_hat, smul_neg, map_neg, Matrix.toEuclideanCLE_symm_apply, sub_eq_add_neg]
  have hbah_X (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ P.real {ω_p | ε ≤ ‖r_seq n • (θ_hat n ω_p - τ₀) -
        I₀⁻¹.toEuclideanLin (r_seq n • sampleScore f X (n + 1) ω_p τ₀)‖}) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hbah_X' ε hε)
    have hsub : {ω_p | ε ≤ ‖r_seq n • (θ_hat n ω_p - τ₀) -
        I₀⁻¹.toEuclideanLin (r_seq n • sampleScore f X (n + 1) ω_p τ₀)‖} ⊆
        {ω_p | ε ≤ ‖r_seq n • (θ_hat n ω_p - τ₀) -
          I₀⁻¹.toEuclideanLin (r_seq n • sampleScore f X' (n + 1) ω_p τ₀)‖} ∪ N_bad := by
      intro ω_p hω
      by_cases hbad : ω_p ∈ N_bad
      · exact Or.inr hbad
      · left
        have hX_eq (i : ℕ) : X' i ω_p = X i ω_p := by
          by_contra hne; exact hbad (subset_toMeasurable P _ ⟨i, hne⟩)
        have hsc : sampleScore f X' (n + 1) ω_p τ₀ = sampleScore f X (n + 1) ω_p τ₀ := by
          simp only [sampleScore_def]; congr 1
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hX_eq i]
        simpa only [mem_ofPred_eq, hsc] using hω
    have hN_real_zero : P.real N_bad = 0 := by simp [Measure.real, hN_bad_zero]
    calc
      P.real {ω_p | ε ≤ ‖r_seq n • (θ_hat n ω_p - τ₀) -
          I₀⁻¹.toEuclideanLin (r_seq n • sampleScore f X (n + 1) ω_p τ₀)‖}
          ≤ P.real _ + P.real N_bad := (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ = P.real _ := by rw [hN_real_zero, add_zero]
  have hMV_norm : TendstoInDistribution
      (fun n ω_p ↦ r_seq n • (θ_hat n ω_p - τ₀)) atTop
      (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (fun _ ↦ P)
      (multivariateGaussian 0 I₀⁻¹) :=
    tendstoInDistribution_information_equality_multivariateGaussian
      hPosDef hr_top hΨ0 hΨ_deriv (fun n ↦ (hτ_hat_meas (n + 1)).aemeasurable)
      hcons_norm hZ_approx hequicont hCLT HasLaw.id HasLaw.id
  -- (7) Coordinatewise Gaussian normality and Cramér–Rao variance optimality
  have hcoord_norm (j : Fin p) :
      TendstoInDistribution (fun (n : ℕ) ω_p ↦ r_seq n * (θ_hat n ω_p j - τ₀ j)) atTop
        (id : ℝ → ℝ) (fun _ ↦ P)
        (gaussianReal (0 : ℝ) (Real.toNNReal (I₀⁻¹ j j))) ∧
      Var[fun z : EuclideanSpace ℝ (Fin p) ↦ z j; multivariateGaussian 0 I₀⁻¹] = I₀⁻¹ j j := by
    let v_j : ℝ≥0 := Real.toNNReal (I₀⁻¹ j j)
    let w_j : ℝ≥0 := ⟨(coordBasis j).ofLp ⬝ᵥ (fisherInfoMatrix f μ τ₀)⁻¹.mulVec (coordBasis j).ofLp,
      hPosDef.inv.posSemidef.dotProduct_mulVec_nonneg (coordBasis j).ofLp⟩
    have hproj := (tendstoInDistribution_multivariateGaussian_iff hPosDef.inv.posSemidef
      (fun n ↦ ((hτ_hat_meas (n + 1)).sub measurable_const).const_smul (r_seq n) |>.aemeasurable)
      HasLaw.id).mp hMV_norm (coordBasis j)
    have hquad_j : w_j = v_j := by
      ext
      change (coordBasis j).ofLp ⬝ᵥ (fisherInfoMatrix f μ τ₀)⁻¹.mulVec (coordBasis j).ofLp =
        (v_j : ℝ)
      simp only [coordBasis_def, EuclideanSpace.single, Matrix.mulVec, dotProduct, v_j,
        Real.coe_toNNReal']
      rw [max_eq_left hPosDef.inv.diag_pos.le]
      simp
    have hmean_j : ⟪(0 : EuclideanSpace ℝ (Fin p)), coordBasis j⟫ = 0 := inner_zero_left _
    have hcov_eq : gaussianReal ⟪(0 : EuclideanSpace ℝ (Fin p)), coordBasis j⟫ w_j =
        gaussianReal (0 : ℝ) v_j := by
      rw [hmean_j, hquad_j]
    have hproj' : TendstoInDistribution
        (fun (i : ℕ) (ω : Ω_prob) ↦
          ⟪(r_seq i • (τ_hat (i + 1) - fun _ : Ω_prob ↦ τ₀)) ω, coordBasis j⟫)
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal (0 : ℝ) v_j) := by
      have hpm : (⟨(gaussianReal ⟪(0 : EuclideanSpace ℝ (Fin p)), coordBasis j⟫ w_j).map id,
          inferInstance⟩ : ProbabilityMeasure ℝ) =
          ⟨(gaussianReal (0 : ℝ) v_j).map id, inferInstance⟩ :=
        ProbabilityMeasure.toMeasure_injective (by simp only [Measure.map_id, hcov_eq])
      refine ⟨hproj.forall_aemeasurable, aemeasurable_id, ?_⟩
      rw [← hpm]
      exact hproj.tendsto
    have hpt (n : ℕ) :
        (fun ω_p ↦ ⟪(r_seq n • (τ_hat (n + 1) - fun _ : Ω_prob ↦ τ₀)) ω_p, coordBasis j⟫) =
        fun ω_p ↦ r_seq n * (θ_hat n ω_p j - τ₀ j) := by
      ext ω_p
      simp [coordBasis_def, EuclideanSpace.single, PiLp.inner_apply, θ_hat]
    have hcoord_tend : TendstoInDistribution
        (fun (n : ℕ) ω_p ↦ r_seq n * (θ_hat n ω_p j - τ₀ j)) atTop
        (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal (0 : ℝ) v_j) := by
      refine ⟨fun n ↦ (measurable_const.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp (hτ_hat_meas (n + 1))).sub
          measurable_const)).aemeasurable, aemeasurable_id, ?_⟩
      refine hproj'.tendsto.congr fun n ↦ ?_
      exact ProbabilityMeasure.toMeasure_injective (by simp only [hpt n])
    exact ⟨hcoord_tend, (cramerRao_coord_variance_lower_bound hPosDef j).2.1⟩
  exact ⟨τ_hat, hτ_hat_meas, hroot_ae, hroot_prob, hcons_ae, hcons_norm, hcons_coord,
    hbah_X, hMV_norm, hcoord_norm⟩

/-- **Chanda–Lehmann–Casella multivariate maximum likelihood theorem**: for an i.i.d. sequence
`X : ℕ → Ω_prob → 𝒳` on `(Ω_prob, P)` drawn from `paramMeasure f μ τ₀` satisfying
`IsChandaRegularFamily` with positive definite Fisher information matrix
`(fisherInfoMatrix f μ τ₀).PosDef`, there exists a sequence of measurable estimators `τ_hat`
solving the exact log-likelihood score equations with probability tending to `1` (and eventually
almost surely) such that:
1. `τ_hat (n + 1) · j` is consistent for `τ₀ j` for every `j : Fin p` (along with strong almost-sure
   and Euclidean-norm consistency),
2. `√(n + 1) • (τ_hat (n + 1) - τ₀)` is asymptotically normal with mean `0` and covariance matrix
   `(fisherInfoMatrix f μ τ₀)⁻¹`, and
3. Each coordinate `τ_hat (n + 1) · j` is asymptotically normally distributed and asymptotically
   efficient (satisfying Bahadur efficient-influence-function asymptotic linearity and achieving
   the Cramér–Rao / Hájek–Le Cam variance lower bound `(fisherInfoMatrix f μ τ₀)⁻¹ j j`). -/
theorem exists_consistent_normal_efficient_mle_of_chandaRegular
    {𝒳 Ω_prob : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω_prob]
    {P : Measure Ω_prob} [IsProbabilityMeasure P] {p : ℕ}
    {Ω_param ω : Set (EuclideanSpace ℝ (Fin p))} {S : Set 𝒳}
    {f : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ} {μ : Measure 𝒳}
    {τ₀ : EuclideanSpace ℝ (Fin p)} {M : Fin p → Fin p → Fin p → 𝒳 → ℝ}
    {X : ℕ → Ω_prob → 𝒳}
    (hChanda : IsChandaRegularFamily Ω_param ω S f μ τ₀ M)
    (hPosDef : (fisherInfoMatrix f μ τ₀).PosDef)
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (paramMeasure f μ τ₀) P) :
    ∃ τ_hat : ℕ → Ω_prob → EuclideanSpace ℝ (Fin p),
      (∀ n, Measurable (τ_hat n)) ∧
      (∀ᵐ ω_p ∂P, ∀ᶠ n : ℕ in atTop,
        τ_hat (n + 1) ω_p ∈ ω ∧
        ∑ i ∈ Finset.range (n + 1), logLikScore f (τ_hat (n + 1) ω_p) (X i ω_p) = 0) ∧
      Tendsto (fun n : ℕ ↦ P.real {ω_p | τ_hat (n + 1) ω_p ∈ ω ∧
        ∑ i ∈ Finset.range (n + 1), logLikScore f (τ_hat (n + 1) ω_p) (X i ω_p) = 0})
        atTop (𝓝 1) ∧
      (∀ᵐ ω_p ∂P, Tendsto (fun n : ℕ ↦ τ_hat (n + 1) ω_p) atTop (𝓝 τ₀)) ∧
      (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω_p | ε ≤ ‖τ_hat (n + 1) ω_p - τ₀‖}) atTop (𝓝 0)) ∧
      (∀ (j : Fin p) (ε : ℝ), 0 < ε →
        Tendsto (fun n : ℕ ↦ P.real {ω_p | ε ≤ |τ_hat (n + 1) ω_p j - τ₀ j|}) atTop (𝓝 0)) ∧
      (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω_p |
        ε ≤ ‖√((n : ℝ) + 1) • (τ_hat (n + 1) ω_p - τ₀) -
          (fisherInfoMatrix f μ τ₀)⁻¹.toEuclideanLin
            (√((n : ℝ) + 1) • sampleScore f X (n + 1) ω_p τ₀)‖}) atTop (𝓝 0)) ∧
      TendstoInDistribution (fun (n : ℕ) ω_p ↦ √((n : ℝ) + 1) • (τ_hat (n + 1) ω_p - τ₀)) atTop
        (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (fun _ ↦ P)
        (multivariateGaussian 0 (fisherInfoMatrix f μ τ₀)⁻¹) ∧
      (∀ j : Fin p,
        TendstoInDistribution (fun (n : ℕ) ω_p ↦ √((n : ℝ) + 1) * (τ_hat (n + 1) ω_p j - τ₀ j))
          atTop (id : ℝ → ℝ) (fun _ ↦ P)
          (gaussianReal (0 : ℝ) (Real.toNNReal ((fisherInfoMatrix f μ τ₀)⁻¹ j j))) ∧
        Var[fun z : EuclideanSpace ℝ (Fin p) ↦ z j;
          multivariateGaussian 0 (fisherInfoMatrix f μ τ₀)⁻¹] =
          (fisherInfoMatrix f μ τ₀)⁻¹ j j) :=
  exists_consistent_normal_efficient_mle_of_seamRegular hChanda.toIsSeamRegularFamily hPosDef
    hindep hlaw

/-- Target-law polymorphic transfer for multivariate Gaussian convergence of scaled maximum
likelihood errors to any random vector `W` with law `multivariateGaussian 0 S₀`. -/
theorem tendstoInDistribution_mle_of_hasLaw
    {Ω_prob Ω' : Type*} [MeasurableSpace Ω_prob] [MeasurableSpace Ω']
    {P : Measure Ω_prob} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {p : ℕ} {τ₀ : EuclideanSpace ℝ (Fin p)} {S₀ : Matrix (Fin p) (Fin p) ℝ}
    {τ_hat : ℕ → Ω_prob → EuclideanSpace ℝ (Fin p)} {W : Ω' → EuclideanSpace ℝ (Fin p)}
    (hMV : TendstoInDistribution (fun (n : ℕ) ω_p ↦ √((n : ℝ) + 1) • (τ_hat (n + 1) ω_p - τ₀))
      atTop (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (fun _ ↦ P)
      (multivariateGaussian 0 S₀))
    (hW : HasLaw W (multivariateGaussian 0 S₀) P') :
    TendstoInDistribution (fun (n : ℕ) ω_p ↦ √((n : ℝ) + 1) • (τ_hat (n + 1) ω_p - τ₀)) atTop
      W (fun _ ↦ P) P' := by
  have hpm : (⟨(multivariateGaussian 0 S₀).map id, inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin p))) = ⟨P'.map W, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (Measure.map_id.trans hW.map_eq.symm)
  exact ⟨hMV.forall_aemeasurable, hW.aemeasurable, hpm ▸ hMV.tendsto⟩

end MainAsymptoticTheorems

end Papers.arxiv_1707_05857
