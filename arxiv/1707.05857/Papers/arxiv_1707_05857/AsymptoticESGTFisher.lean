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

public import Papers.arxiv_1707_05857.AsymptoticGeneral
public import Papers.arxiv_1707_05857.Distributions

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# ESGT Digamma–Beta Integral and ESt Fisher Information Matrix, Determinant, and Inverse

This module formalizes in Lean with standard axioms the ESGT digamma-beta integral (line 501),
exact single-observation and sample Fisher information matrices, global positive definiteness via
log-convexity of `Real.Gamma` (`16 * estNormalizingConst ν ^ 2 < 3`), closed-form inverse Fisher
covariance matrix, Table 2 formulas at `ν = 3`, and note witnesses
for the epsilon-skew Student $t$ distribution `ESt(θ, σ, ε, ν)` from Section 4.2 of
`arXiv:1707.05857v1` (`MCOA3.tex`, lines 497–524). It is publicly
re-exported by `Papers.arxiv_1707_05857.AsymptoticESGT`.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology BigOperators

namespace Papers.arxiv_1707_05857

/-! ### 1. ESGT Digamma–Beta Integral (`MCOA3.tex`, line 501) -/

/-- **ESGT digamma-beta integral** (`MCOA3.tex`, line 501, with `\log(1 + y^p)` corrected to
`\log(1 + y^\alpha)`): for `0 < α` and `0 < q`,
`∫_0^∞ (1 + y^α)^(-q - 1/α) log(1 + y^α) dy = -(Γ(1/α) Γ(q) (ψ(q) - ψ(q + 1/α))) / (Γ(q + 1/α) α)`,
where `ψ(s) = deriv Real.Gamma s / Real.Gamma s`. Obtained by differentiating
`integral_rpow_mul_one_add_mul_rpow_Ioi` with respect to `m` at `m = q + α⁻¹`. -/
theorem integral_one_add_rpow_mul_log_Ioi {α q : ℝ} (hα : 0 < α) (hq : 0 < q) :
    ∫ y in Ioi (0 : ℝ), (1 + y ^ α) ^ (-q - α⁻¹) * Real.log (1 + y ^ α) =
      -(Real.Gamma α⁻¹ * Real.Gamma q *
        (deriv Real.Gamma q / Real.Gamma q - deriv Real.Gamma (q + α⁻¹) / Real.Gamma (q + α⁻¹)) /
        (Real.Gamma (q + α⁻¹) * α)) := by
  let m₀ : ℝ := q + α⁻¹
  let ε_m : ℝ := q / 2
  have hε_pos : 0 < ε_m := half_pos hq
  let F : ℝ → ℝ → ℝ := fun m y ↦ (1 + y ^ α) ^ (-m)
  let F' : ℝ → ℝ → ℝ := fun m y ↦ -((1 + y ^ α) ^ (-m) * Real.log (1 + y ^ α))
  let bound : ℝ → ℝ := fun y ↦ (4 / q) * (1 + y ^ α) ^ (-(q / 4 + α⁻¹))
  have hbase_gt1 : ∀ y : ℝ, 0 < y → 1 < 1 + y ^ α := fun y hy ↦ by
    have : 0 < y ^ α := Real.rpow_pos_of_pos hy α
    linarith
  have hF_int_ball : ∀ m ∈ Metric.ball m₀ ε_m, Integrable (F m) (volume.restrict (Ioi 0)) := by
    intro m hm
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hm
    have hm_gt : α⁻¹ < m := by dsimp [m₀, ε_m] at hm; linarith
    have hi := integrableOn_rpow_mul_one_add_mul_rpow_Ioi zero_lt_one hα
      (by norm_num : (-1 : ℝ) < 0) (by simpa using hm_gt : (0 + 1) / α < m)
    refine hi.congr (ae_of_all _ fun y ↦ ?_)
    dsimp [F]
    rw [Real.rpow_zero, one_mul, one_mul]
  have hF_meas : ∀ᶠ m in 𝓝 m₀, AEStronglyMeasurable (F m) (volume.restrict (Ioi 0)) := by
    filter_upwards [Metric.ball_mem_nhds m₀ hε_pos] with m hm
    exact (hF_int_ball m hm).aestronglyMeasurable
  have hF_int0 : Integrable (F m₀) (volume.restrict (Ioi 0)) :=
    hF_int_ball m₀ (Metric.mem_ball_self hε_pos)
  have hF'_meas : AEStronglyMeasurable (F' m₀) (volume.restrict (Ioi 0)) := by
    have hcont : ContinuousOn (F' m₀) (Ioi 0) := by
      have h1 : ContinuousOn (fun y : ℝ ↦ 1 + y ^ α) (Ioi 0) :=
        continuousOn_const.add (continuousOn_id.rpow_const fun y hy ↦ Or.inl (mem_Ioi.mp hy).ne')
      have h2 : ContinuousOn (fun y : ℝ ↦ (1 + y ^ α) ^ (-m₀)) (Ioi 0) :=
        h1.rpow_const fun y hy ↦ Or.inl (zero_lt_one.trans (hbase_gt1 y hy)).ne'
      have h3 : ContinuousOn (fun y : ℝ ↦ Real.log (1 + y ^ α)) (Ioi 0) :=
        h1.log fun y hy ↦ (zero_lt_one.trans (hbase_gt1 y hy)).ne'
      exact (h2.mul h3).neg
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) := by
    have hlt4 : (0 + 1) / α < q / 4 + α⁻¹ := by
      rw [zero_add, one_div]
      exact lt_add_of_pos_left _ (div_pos hq (by norm_num))
    have hi := (integrableOn_rpow_mul_one_add_mul_rpow_Ioi zero_lt_one hα
      (by norm_num : (-1 : ℝ) < 0) hlt4).const_mul (4 / q)
    refine hi.congr (ae_of_all _ fun y ↦ ?_)
    dsimp [bound]
    rw [Real.rpow_zero, one_mul, one_mul]
  have hbound_le :
      ∀ᵐ y ∂(volume.restrict (Ioi 0)), ∀ m ∈ Metric.ball m₀ ε_m, ‖F' m y‖ ≤ bound y := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun y (hy : 0 < y) m hm ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hm
    have hm_ge : q / 2 + α⁻¹ ≤ m := by dsimp [m₀, ε_m] at hm; linarith
    have hb_pos : 0 < 1 + y ^ α := zero_lt_one.trans (hbase_gt1 y hy)
    have hlog_nn : 0 ≤ Real.log (1 + y ^ α) := Real.log_nonneg (hbase_gt1 y hy).le
    have hlog_le : Real.log (1 + y ^ α) ≤ (1 + y ^ α) ^ (q / 4) / (q / 4) :=
      Real.log_le_rpow_div hb_pos.le (by positivity)
    have hrpow_le : (1 + y ^ α) ^ (-m) ≤ (1 + y ^ α) ^ (-(q / 2 + α⁻¹)) :=
      Real.rpow_le_rpow_of_exponent_le (hbase_gt1 y hy).le (by linarith)
    dsimp [F', bound]
    rw [abs_neg, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hb_pos.le _), abs_of_nonneg hlog_nn]
    calc
      (1 + y ^ α) ^ (-m) * Real.log (1 + y ^ α)
          ≤ (1 + y ^ α) ^ (-(q / 2 + α⁻¹)) * ((1 + y ^ α) ^ (q / 4) / (q / 4)) :=
        mul_le_mul hrpow_le hlog_le hlog_nn (Real.rpow_nonneg hb_pos.le _)
      _ = (4 / q) * ((1 + y ^ α) ^ (-(q / 2 + α⁻¹)) * (1 + y ^ α) ^ (q / 4)) := by ring
      _ = (4 / q) * (1 + y ^ α) ^ (-(q / 4 + α⁻¹)) := by
          rw [← Real.rpow_add hb_pos]; congr 2; ring
  have hderiv_pt : ∀ᵐ y ∂(volume.restrict (Ioi 0)),
      ∀ m ∈ Metric.ball m₀ ε_m, HasDerivAt (fun m' ↦ F m' y) (F' m y) m := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun y (hy : 0 < y) m _ ↦ ?_
    have hb_pos : 0 < 1 + y ^ α := zero_lt_one.trans (hbase_gt1 y hy)
    have hlin : HasDerivAt (fun m' : ℝ ↦ Real.log (1 + y ^ α) * (-m'))
        (Real.log (1 + y ^ α) * (-1)) m :=
      ((hasDerivAt_id m).neg).const_mul (Real.log (1 + y ^ α))
    have hexp := hlin.exp
    have hev_f : (fun m' : ℝ ↦ Real.exp (Real.log (1 + y ^ α) * -m')) =ᶠ[𝓝 m]
        fun m' ↦ F m' y :=
      Filter.EventuallyEq.of_eq (funext fun m' ↦ by dsimp [F]; rw [Real.rpow_def_of_pos hb_pos])
    refine (hexp.congr_of_eventuallyEq hev_f.symm).congr_deriv ?_
    dsimp [F']; rw [← Real.rpow_def_of_pos hb_pos]; ring
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds m₀ hε_pos)
    hF_meas hF_int0 hF'_meas hbound_le hbound_int hderiv_pt).2
  let rhs : ℝ → ℝ := fun m ↦ (Real.Gamma α⁻¹ / α) * (Real.Gamma (m - α⁻¹) / Real.Gamma m)
  have hev_eq : (fun m ↦ ∫ y in Ioi (0 : ℝ), F m y) =ᶠ[𝓝 m₀] rhs := by
    filter_upwards [Metric.ball_mem_nhds m₀ hε_pos] with m hm
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hm
    have hm_gt : α⁻¹ < m := by dsimp [m₀, ε_m] at hm; linarith
    have hi := integral_rpow_mul_one_add_mul_rpow_Ioi zero_lt_one hα
      (by norm_num : (-1 : ℝ) < 0) (by simpa using hm_gt : (0 + 1) / α < m)
    have hcongr : ∫ y in Ioi (0 : ℝ), F m y =
        ∫ y in Ioi (0 : ℝ), y ^ (0 : ℝ) * (1 + 1 * y ^ α) ^ (-m) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      dsimp [F]; rw [Real.rpow_zero, one_mul, one_mul]
    rw [hcongr, hi]
    simp only [zero_add, one_div, Real.one_rpow, mul_one, ProbabilityTheory.beta,
      add_sub_cancel]
    dsimp [rhs]; ring
  have hm₀_pos : 0 < m₀ := add_pos hq (inv_pos.mpr hα)
  have hG_m₀ : Real.Gamma m₀ ≠ 0 := (Real.Gamma_pos_of_pos hm₀_pos).ne'
  have hG_q : Real.Gamma q ≠ 0 := (Real.Gamma_pos_of_pos hq).ne'
  have hline_m : HasDerivAt (fun m : ℝ ↦ m - α⁻¹) 1 m₀ := (hasDerivAt_id m₀).sub_const α⁻¹
  have hd_num : HasDerivAt (fun m ↦ Real.Gamma (m - α⁻¹)) (deriv Real.Gamma q) m₀ := by
    have hγ := (Real.hasDerivAt_Gamma_of_pos hq).differentiableAt.hasDerivAt
    have hγ' : HasDerivAt Real.Gamma (deriv Real.Gamma q) (m₀ - α⁻¹) := by
      simpa [m₀, add_sub_cancel_right] using hγ
    exact (hγ'.comp m₀ hline_m).congr_deriv (mul_one _)
  have hd_den : HasDerivAt Real.Gamma (deriv Real.Gamma m₀) m₀ :=
    (Real.hasDerivAt_Gamma_of_pos hm₀_pos).differentiableAt.hasDerivAt
  have hd_rhs : HasDerivAt rhs
      ((Real.Gamma α⁻¹ / α) *
        ((deriv Real.Gamma q * Real.Gamma m₀ - Real.Gamma q * deriv Real.Gamma m₀) /
          Real.Gamma m₀ ^ 2)) m₀ := by
    have hdiv := hd_num.div hd_den hG_m₀
    simpa [m₀, add_sub_cancel_right] using hdiv.const_mul (Real.Gamma α⁻¹ / α)
  have huniq := (hparam.congr_of_eventuallyEq hev_eq.symm).unique hd_rhs
  have hint_neg : ∫ y in Ioi (0 : ℝ), -((1 + y ^ α) ^ (-q - α⁻¹) * Real.log (1 + y ^ α)) =
      -(∫ y in Ioi (0 : ℝ), (1 + y ^ α) ^ (-q - α⁻¹) * Real.log (1 + y ^ α)) :=
    integral_neg _
  have huniq' : -(∫ y in Ioi (0 : ℝ), (1 + y ^ α) ^ (-q - α⁻¹) * Real.log (1 + y ^ α)) =
      Real.Gamma α⁻¹ * Real.Gamma q *
        (deriv Real.Gamma q / Real.Gamma q - deriv Real.Gamma (q + α⁻¹) / Real.Gamma (q + α⁻¹)) /
        (Real.Gamma (q + α⁻¹) * α) := by
    have h1 : ∫ y in Ioi (0 : ℝ), F' m₀ y =
        -(∫ y in Ioi (0 : ℝ), (1 + y ^ α) ^ (-q - α⁻¹) * Real.log (1 + y ^ α)) := by
      dsimp [F', m₀]
      rw [show -(q + α⁻¹) = -q - α⁻¹ by ring]
      exact hint_neg
    rw [← h1, huniq]
    dsimp [m₀]
    field_simp [hG_q, hG_m₀, hα.ne']
  linarith

/-! ### 2. ESt Parameter Space, Fisher Information Matrix, Determinant, Inverse, and Table 2 -/

/-- Valid parameter space `Ω_param = {τ = (θ, σ, ε) | 0 < σ ∧ ε ∈ (-1, 1)}` for fixed-degrees
`ESt(θ, σ, ε, ν)` in `EuclideanSpace ℝ (Fin 3)`. -/
def estParamSpace : Set (EuclideanSpace ℝ (Fin 3)) :=
  {τ | 0 < τ 1 ∧ τ 2 ∈ Ioo (-1) 1}

/-- Unfolding lemma for `estParamSpace`. -/
theorem estParamSpace_def :
    estParamSpace = {τ : EuclideanSpace ℝ (Fin 3) | 0 < τ 1 ∧ τ 2 ∈ Ioo (-1) 1} :=
  rfl

/-- Membership characterization for `estParamSpace`. -/
@[simp, grind =]
theorem mem_estParamSpace_iff {τ : EuclideanSpace ℝ (Fin 3)} :
    τ ∈ estParamSpace ↔ 0 < τ 1 ∧ τ 2 ∈ Ioo (-1) 1 :=
  Iff.rfl

/-- Parametric ESt density indexed by `τ = (θ, σ, ε) : EuclideanSpace ℝ (Fin 3)` for fixed `ν`. -/
def estParamDensity (ν : ℝ) (τ : EuclideanSpace ℝ (Fin 3)) (x : ℝ) : ℝ :=
  estPDFReal (τ 0) (τ 1) (τ 2) ν x

/-- Unfolding lemma for `estParamDensity`. -/
theorem estParamDensity_def (ν : ℝ) (τ : EuclideanSpace ℝ (Fin 3)) (x : ℝ) :
    estParamDensity ν τ x = estPDFReal (τ 0) (τ 1) (τ 2) ν x :=
  rfl

/-- Coordinate evaluation of `estParamDensity` at `WithLp.toLp 2 ![θ, σ, ε]`. -/
@[simp, grind =]
theorem estParamDensity_toLp (ν θ σ ε x : ℝ) :
    estParamDensity ν (toLp 2 ![θ, σ, ε]) x = estPDFReal θ σ ε ν x :=
  rfl

/-- `paramMeasure (estParamDensity ν) volume τ` coincides with
`estMeasure (τ 0) (τ 1) (τ 2) ν`. -/
theorem paramMeasure_estParamDensity (ν : ℝ) (τ : EuclideanSpace ℝ (Fin 3)) :
    paramMeasure (estParamDensity ν) volume τ = estMeasure (τ 0) (τ 1) (τ 2) ν :=
  rfl

/-- Standard Student-$t$ normalizing constant `c(ν) = Γ((ν + 1) / 2) / (√(ν π) Γ(ν / 2))`
(`MCOA3.tex`, line 501). -/
def estNormalizingConst (ν : ℝ) : ℝ :=
  Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * Real.Gamma (ν / 2))

/-- Unfolding lemma for `estNormalizingConst`. -/
theorem estNormalizingConst_def (ν : ℝ) :
    estNormalizingConst ν = Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * Real.Gamma (ν / 2)) :=
  rfl

/-- Positivity of `estNormalizingConst ν` for `0 < ν`. -/
theorem estNormalizingConst_pos {ν : ℝ} (hν : 0 < ν) : 0 < estNormalizingConst ν := by
  rw [estNormalizingConst_def]
  have hG1 : 0 < Real.Gamma ((ν + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Sharp universal bound `16 * estNormalizingConst ν ^ 2 < 3` for all `0 < ν`, proved via
log-convexity of `Real.Gamma` (`Real.convexOn_log_Gamma`), which implies
`estNormalizingConst ν ^ 2 ≤ 1 / (2 * π) < 3 / 16`. -/
theorem sixteen_mul_estNormalizingConst_sq_lt_three {ν : ℝ} (hν : 0 < ν) :
    16 * estNormalizingConst ν ^ 2 < 3 := by
  have h1 : 0 < ν / 2 := half_pos hν
  have h2 : 0 < ν / 2 + 1 := by linarith
  have hG1 : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos h1
  have hG2 : 0 < Real.Gamma (ν / 2 + 1) := Real.Gamma_pos_of_pos h2
  have hGm : 0 < Real.Gamma ((ν + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hconv := Real.convexOn_log_Gamma.2 h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • (ν / 2) + (1 / 2 : ℝ) • (ν / 2 + 1) = (ν + 1) / 2 := by
    rw [smul_eq_mul, smul_eq_mul]; ring
  rw [hmid] at hconv
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  have hexp := Real.exp_le_exp.mpr hconv
  rw [Real.exp_log hGm, Real.exp_add, mul_comm (1 / 2 : ℝ), mul_comm (1 / 2 : ℝ),
    Real.exp_mul, Real.exp_mul, Real.exp_log hG1, Real.exp_log hG2] at hexp
  have hsq_le : Real.Gamma ((ν + 1) / 2) ^ 2 ≤ (ν / 2) * Real.Gamma (ν / 2) ^ 2 := by
    have hsq := pow_le_pow_left₀ hGm.le hexp 2
    rw [mul_pow, ← Real.rpow_natCast (Real.Gamma (ν / 2) ^ _),
      ← Real.rpow_natCast (Real.Gamma (ν / 2 + 1) ^ _),
      ← Real.rpow_mul hG1.le, ← Real.rpow_mul hG2.le, Nat.cast_ofNat,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one,
      Real.Gamma_add_one h1.ne'] at hsq
    linarith [show Real.Gamma (ν / 2) * (ν / 2 * Real.Gamma (ν / 2)) =
      (ν / 2) * Real.Gamma (ν / 2) ^ 2 by ring]
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hc_sq : estNormalizingConst ν ^ 2 ≤ 1 / (2 * Real.pi) := by
    rw [estNormalizingConst_def, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hden_pos : 0 < ν * Real.pi * Real.Gamma (ν / 2) ^ 2 := by positivity
    calc
      Real.Gamma ((ν + 1) / 2) ^ 2 / (ν * Real.pi * Real.Gamma (ν / 2) ^ 2)
          ≤ ((ν / 2) * Real.Gamma (ν / 2) ^ 2) / (ν * Real.pi * Real.Gamma (ν / 2) ^ 2) :=
        div_le_div_of_nonneg_right hsq_le hden_pos.le
      _ = 1 / (2 * Real.pi) := by field_simp [hν.ne', Real.pi_pos.ne', hG1.ne']
  have h16 : 16 * (1 / (2 * Real.pi)) < 3 := by
    rw [show 16 * (1 / (2 * Real.pi)) = 8 / Real.pi by ring, div_lt_iff₀ Real.pi_pos]
    linarith
  linarith

/-- Exact single-observation Fisher information matrix `I₁(θ, σ, ε)` of `ESt(θ, σ, ε, ν)` for
`0 < ν` (`MCOA3.tex`, Section 4.2). -/
def estSingleFisherMatrix (σ ε ν : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![
    ![(ν + 1) / (σ ^ 2 * (ν + 3) * (1 - ε ^ 2)),
      0,
      -(4 * estNormalizingConst ν * (ν + 1) / (σ * (ν + 3) * (1 - ε ^ 2)))],
    ![0,
      2 * ν / (σ ^ 2 * (ν + 3)),
      0],
    ![-(4 * estNormalizingConst ν * (ν + 1) / (σ * (ν + 3) * (1 - ε ^ 2))),
      0,
      3 * (ν + 1) / ((ν + 3) * (1 - ε ^ 2))]
  ]

/-- Unfolding lemma for `estSingleFisherMatrix`. -/
theorem estSingleFisherMatrix_def (σ ε ν : ℝ) :
    estSingleFisherMatrix σ ε ν =
      ![
        ![(ν + 1) / (σ ^ 2 * (ν + 3) * (1 - ε ^ 2)),
          0,
          -(4 * estNormalizingConst ν * (ν + 1) / (σ * (ν + 3) * (1 - ε ^ 2)))],
        ![0,
          2 * ν / (σ ^ 2 * (ν + 3)),
          0],
        ![-(4 * estNormalizingConst ν * (ν + 1) / (σ * (ν + 3) * (1 - ε ^ 2))),
          0,
          3 * (ν + 1) / ((ν + 3) * (1 - ε ^ 2))]
      ] :=
  rfl

/-- Sample Fisher information matrix `n • estSingleFisherMatrix σ ε ν` for sample size `n`. -/
def estSampleFisherMatrix (n : ℕ) (σ ε ν : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (n : ℝ) • estSingleFisherMatrix σ ε ν

/-- Unfolding lemma for `estSampleFisherMatrix`. -/
theorem estSampleFisherMatrix_def (n : ℕ) (σ ε ν : ℝ) :
    estSampleFisherMatrix n σ ε ν = (n : ℝ) • estSingleFisherMatrix σ ε ν :=
  rfl

/-- `estSingleFisherMatrix σ ε ν` is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_estSingleFisherMatrix (σ ε ν : ℝ) :
    (estSingleFisherMatrix σ ε ν).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial]
  fin_cases i <;> fin_cases j <;> simp [estSingleFisherMatrix]

/-- `estSampleFisherMatrix n σ ε ν` is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_estSampleFisherMatrix (n : ℕ) (σ ε ν : ℝ) :
    (estSampleFisherMatrix n σ ε ν).IsHermitian :=
  (isHermitian_estSingleFisherMatrix σ ε ν).smul (IsSelfAdjoint.all (n : ℝ))

/-- Exact determinant of `estSingleFisherMatrix σ ε ν`. -/
theorem det_estSingleFisherMatrix (σ ε ν : ℝ) :
    (estSingleFisherMatrix σ ε ν).det =
      2 * ν * (ν + 1) ^ 2 * (3 - 16 * estNormalizingConst ν ^ 2) /
        (σ ^ 4 * (ν + 3) ^ 3 * (1 - ε ^ 2) ^ 2) := by
  rw [Matrix.det_fin_three]
  simp only [estSingleFisherMatrix, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_mul, mul_zero, add_zero,
    sub_zero, mul_neg]
  by_cases hσ : σ = 0
  · simp [hσ]
  · by_cases hν3 : ν + 3 = 0
    · simp [hν3]
    · by_cases hε : 1 - ε ^ 2 = 0
      · simp [hε]
      · field_simp [hσ, hν3, hε]; ring

/-- Exact determinant of `estSampleFisherMatrix n σ ε ν`. -/
theorem det_estSampleFisherMatrix (n : ℕ) (σ ε ν : ℝ) :
    (estSampleFisherMatrix n σ ε ν).det =
      2 * (n : ℝ) ^ 3 * ν * (ν + 1) ^ 2 * (3 - 16 * estNormalizingConst ν ^ 2) /
        (σ ^ 4 * (ν + 3) ^ 3 * (1 - ε ^ 2) ^ 2) := by
  rw [estSampleFisherMatrix_def, Matrix.det_smul, Fintype.card_fin, det_estSingleFisherMatrix]
  ring

/-- Positive definiteness of `estSingleFisherMatrix σ ε ν` for `0 < σ`, `ε ∈ (-1, 1)`, and
`0 < ν`. -/
theorem posDef_estSingleFisherMatrix {σ ε ν : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hν : 0 < ν) :
    (estSingleFisherMatrix σ ε ν).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_estSingleFisherMatrix σ ε ν)
    fun v hv ↦ ?_
  have h1mε2_pos : 0 < 1 - ε ^ 2 := by nlinarith [hε.1, hε.2]
  have hν1_pos : 0 < ν + 1 := by linarith
  have hν3_pos : 0 < ν + 3 := by linarith
  have hD_pos : 0 < 3 - 16 * estNormalizingConst ν ^ 2 := by
    linarith [sixteen_mul_estNormalizingConst_sq_lt_three hν]
  let M := estSingleFisherMatrix σ ε ν
  have h01 : M 0 1 = 0 := rfl
  have h10 : M 1 0 = 0 := rfl
  have h12 : M 1 2 = 0 := rfl
  have h21 : M 2 1 = 0 := rfl
  have h02 : M 0 2 = M 2 0 := rfl
  have h11_pos : 0 < M 1 1 := by
    dsimp [M, estSingleFisherMatrix]
    positivity
  have h22_pos : 0 < M 2 2 := by
    dsimp [M, estSingleFisherMatrix]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    positivity
  have hschur_eq : M 0 0 * M 2 2 - M 0 2 ^ 2 =
      (ν + 1) ^ 2 * (3 - 16 * estNormalizingConst ν ^ 2) /
        (σ ^ 2 * (ν + 3) ^ 2 * (1 - ε ^ 2) ^ 2) := by
    dsimp [M, estSingleFisherMatrix]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    field_simp [hσ.ne', h1mε2_pos.ne', hν3_pos.ne']; ring
  have hschur_pos : 0 < M 0 0 * M 2 2 - M 0 2 ^ 2 := by rw [hschur_eq]; positivity
  have hquad : star v ⬝ᵥ (M *ᵥ v) =
      M 1 1 * v 1 ^ 2 + M 2 2 * (v 2 + M 0 2 / M 2 2 * v 0) ^ 2 +
        ((M 0 0 * M 2 2 - M 0 2 ^ 2) / M 2 2) * v 0 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial, h01, h10, h12, h21,
      h02, zero_mul, add_zero, zero_add]
    field_simp [h22_pos.ne']; ring
  rw [hquad]
  have ht1 : 0 ≤ M 1 1 * v 1 ^ 2 := mul_nonneg h11_pos.le (sq_nonneg _)
  have ht2 : 0 ≤ M 2 2 * (v 2 + M 0 2 / M 2 2 * v 0) ^ 2 := mul_nonneg h22_pos.le (sq_nonneg _)
  have ht3 : 0 ≤ ((M 0 0 * M 2 2 - M 0 2 ^ 2) / M 2 2) * v 0 ^ 2 :=
    mul_nonneg (div_nonneg hschur_pos.le h22_pos.le) (sq_nonneg _)
  by_contra hle
  push Not at hle
  have hz1 : M 1 1 * v 1 ^ 2 = 0 := by linarith
  have hz2 : M 2 2 * (v 2 + M 0 2 / M 2 2 * v 0) ^ 2 = 0 := by linarith
  have hz3 : ((M 0 0 * M 2 2 - M 0 2 ^ 2) / M 2 2) * v 0 ^ 2 = 0 := by linarith
  have hv1 : v 1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz1).resolve_left h11_pos.ne')
  have hv0 : v 0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz3).resolve_left
    (div_pos hschur_pos h22_pos).ne')
  have hv2_lin : v 2 + M 0 2 / M 2 2 * v 0 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hz2).resolve_left h22_pos.ne')
  have hv2 : v 2 = 0 := by rw [hv0, mul_zero, add_zero] at hv2_lin; exact hv2_lin
  apply hv
  ext i
  fin_cases i <;> simp [hv0, hv1, hv2]

/-- Positive definiteness of `estSampleFisherMatrix n σ ε ν` for `0 < n`, `0 < σ`, `ε ∈ (-1, 1)`,
and `0 < ν`. -/
theorem posDef_estSampleFisherMatrix {n : ℕ} (hn : 0 < n) {σ ε ν : ℝ} (hσ : 0 < σ)
    (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    (estSampleFisherMatrix n σ ε ν).PosDef :=
  (posDef_estSingleFisherMatrix hσ hε hν).smul (Nat.cast_pos.mpr hn)

/-- Exact inverse sample Fisher information matrix `(estSampleFisherMatrix n σ ε ν)⁻¹`. -/
theorem inv_estSampleFisherMatrix {n : ℕ} (hn : 0 < n) {σ ε ν : ℝ} (hσ : 0 < σ)
    (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    let c := estNormalizingConst ν
    let D := 3 - 16 * c ^ 2
    (estSampleFisherMatrix n σ ε ν)⁻¹ =
      ![
        ![3 * σ ^ 2 * (ν + 3) * (1 - ε ^ 2) / ((n : ℝ) * (ν + 1) * D),
          0,
          4 * c * σ * (ν + 3) * (1 - ε ^ 2) / ((n : ℝ) * (ν + 1) * D)],
        ![0,
          σ ^ 2 * (ν + 3) / (2 * (n : ℝ) * ν),
          0],
        ![4 * c * σ * (ν + 3) * (1 - ε ^ 2) / ((n : ℝ) * (ν + 1) * D),
          0,
          (ν + 3) * (1 - ε ^ 2) / ((n : ℝ) * (ν + 1) * D)]
      ] := by
  intro c D
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1mε2 : 1 - ε ^ 2 ≠ 0 := by nlinarith [hε.1, hε.2]
  have hD_ne : D ≠ 0 := by
    have : 0 < D := by dsimp [D, c]; linarith [sixteen_mul_estNormalizingConst_sq_lt_three hν]
    exact this.ne'
  have hν1 : ν + 1 ≠ 0 := by linarith
  have hν3 : ν + 3 ≠ 0 := by linarith
  refine Matrix.inv_eq_right_inv ?_
  change (estSampleFisherMatrix n σ ε ν *
      Matrix.of ![![3 * σ ^ 2 * (ν + 3) * (1 - ε ^ 2) / ((n : ℝ) * (ν + 1) * D), 0,
        4 * c * σ * (ν + 3) * (1 - ε ^ 2) / ((n : ℝ) * (ν + 1) * D)],
      ![0, σ ^ 2 * (ν + 3) / (2 * (n : ℝ) * ν), 0],
      ![4 * c * σ * (ν + 3) * (1 - ε ^ 2) / ((n : ℝ) * (ν + 1) * D), 0,
        (ν + 3) * (1 - ε ^ 2) / ((n : ℝ) * (ν + 1) * D)]]) =
    (1 : Matrix (Fin 3) (Fin 3) ℝ)
  rw [estSampleFisherMatrix_def, smul_mul_assoc]
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    simp [estSingleFisherMatrix]
  · field_simp [hn_ne, hσ.ne', h1mε2, hD_ne, hν1, hν3]; dsimp [D, c]; ring
  · field_simp [hn_ne, hσ.ne', h1mε2, hD_ne, hν1, hν3]; simp [c]
  · field_simp [hn_ne, hσ.ne', hν.ne', hν3]
  · field_simp [hn_ne, hσ.ne', h1mε2, hD_ne, hν1, hν3]; simp [c]
  · field_simp [hn_ne, hσ.ne', h1mε2, hD_ne, hν1, hν3]; dsimp [D, c]; ring

/-- **Note #11.1 counterexample**: on line 501 of `MCOA3.tex`, the digamma-beta integral writes
`\log(1 + y^p)` instead of `\log(1 + y^\alpha)`. For `α = 1`, `q = 1`, and `p = 0`, the printed
LHS evaluates to `Real.log 2 < 1`, whereas the printed RHS equals `1`. -/
theorem counterexample_digamma_beta_exponent_p :
    (∫ y in Ioi (0 : ℝ),
        (1 + y ^ (1 : ℝ)) ^ (-(1 : ℝ) - (1 : ℝ)⁻¹) * Real.log (1 + y ^ (0 : ℝ))) =
        Real.log 2 ∧
      -(Real.Gamma (1 : ℝ)⁻¹ * Real.Gamma 1 *
          (deriv Real.Gamma 1 / Real.Gamma 1 -
            deriv Real.Gamma (1 + (1 : ℝ)⁻¹) / Real.Gamma (1 + (1 : ℝ)⁻¹)) /
          (Real.Gamma (1 + (1 : ℝ)⁻¹) * 1)) = 1 ∧
      (∫ y in Ioi (0 : ℝ),
          (1 + y ^ (1 : ℝ)) ^ (-(1 : ℝ) - (1 : ℝ)⁻¹) * Real.log (1 + y ^ (0 : ℝ))) ≠
        -(Real.Gamma (1 : ℝ)⁻¹ * Real.Gamma 1 *
          (deriv Real.Gamma 1 / Real.Gamma 1 -
            deriv Real.Gamma (1 + (1 : ℝ)⁻¹) / Real.Gamma (1 + (1 : ℝ)⁻¹)) /
          (Real.Gamma (1 + (1 : ℝ)⁻¹) * 1)) := by
  have hi := integral_rpow_mul_one_add_mul_rpow_Ioi zero_lt_one one_pos
    (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 + 1) / (1 : ℝ) < 2)
  have hlhs_eq :
      (∫ y in Ioi (0 : ℝ),
          (1 + y ^ (1 : ℝ)) ^ (-(1 : ℝ) - (1 : ℝ)⁻¹) * Real.log (1 + y ^ (0 : ℝ))) =
        (∫ y in Ioi (0 : ℝ), y ^ (0 : ℝ) * (1 + 1 * y ^ (1 : ℝ)) ^ (-2 : ℝ)) * Real.log 2 := by
    rw [← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (_ : 0 < y) ↦ ?_
    rw [Real.rpow_zero, Real.rpow_one, one_mul]
    norm_num
  have hbeta11 : ProbabilityTheory.beta 1 1 = 1 := by
    simp [ProbabilityTheory.beta, one_add_one_eq_two]
  have hlhs :
      (∫ y in Ioi (0 : ℝ),
          (1 + y ^ (1 : ℝ)) ^ (-(1 : ℝ) - (1 : ℝ)⁻¹) * Real.log (1 + y ^ (0 : ℝ))) =
        Real.log 2 := by
    rw [hlhs_eq, hi]
    norm_num [hbeta11]
  have hG1 : DifferentiableAt ℝ Real.Gamma (1 : ℝ) :=
    Real.differentiableAt_Gamma fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hG2 : DifferentiableAt ℝ Real.Gamma (2 : ℝ) :=
    Real.differentiableAt_Gamma fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd_mul : HasDerivAt (fun s : ℝ ↦ s * Real.Gamma s)
      (1 * Real.Gamma 1 + 1 * deriv Real.Gamma 1) 1 :=
    (hasDerivAt_id (1 : ℝ)).mul hG1.hasDerivAt
  have hd_shift : HasDerivAt (fun s : ℝ ↦ Real.Gamma (s + 1)) (deriv Real.Gamma 2) 1 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ s + 1) 1 1 := (hasDerivAt_id' (1 : ℝ)).add_const 1
    exact (hG2.hasDerivAt.comp_of_eq (1 : ℝ) hlin one_add_one_eq_two.symm).congr_deriv (mul_one _)
  have hev : (fun s : ℝ ↦ Real.Gamma (s + 1)) =ᶠ[𝓝 (1 : ℝ)] fun s ↦ s * Real.Gamma s := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with s (hs : 0 < s)
    exact Real.Gamma_add_one hs.ne'
  have hderiv2 : deriv Real.Gamma 2 = 1 + deriv Real.Gamma 1 := by
    have h := (hd_shift.congr_of_eventuallyEq hev.symm).unique hd_mul
    simpa using h
  have hrhs :
      -(Real.Gamma (1 : ℝ)⁻¹ * Real.Gamma 1 *
          (deriv Real.Gamma 1 / Real.Gamma 1 -
            deriv Real.Gamma (1 + (1 : ℝ)⁻¹) / Real.Gamma (1 + (1 : ℝ)⁻¹)) /
          (Real.Gamma (1 + (1 : ℝ)⁻¹) * 1)) = 1 := by
    simp only [inv_one, one_add_one_eq_two, Real.Gamma_one, Real.Gamma_two, hderiv2]
    ring
  have hlt : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; exact hlt.ne⟩

/-- **Note #11.2 counterexample**: in Section 4.2 of `MCOA3.tex` (line 501), the determinant of
the ESt (`α = 2, q = ν/2`) sample Fisher information matrix is printed with `2 * σ ^ 6` in the
denominator instead of `σ ^ 4 / 2`, so at `(n, σ, ε, ν) = (1, 1, 0, 3)` the true determinant is
four times the printed expression. -/
theorem counterexample_est_det_line501 :
    let c := estNormalizingConst 3
    let printed := -(1 / 2 : ℝ) *
      ((1 : ℝ) ^ 3 * (3 + 1) ^ 2 * 3 * (16 * c ^ 2 - 3) /
        ((1 : ℝ) ^ 6 * ((0 : ℝ) ^ 2 - 1) ^ 2 * (3 + 3) ^ 3))
    (estSampleFisherMatrix 1 1 0 3).det = 4 * printed ∧
      0 < printed ∧
      (estSampleFisherMatrix 1 1 0 3).det ≠ printed := by
  dsimp only
  have hD : 0 < 3 - 16 * estNormalizingConst 3 ^ 2 := by
    linarith [sixteen_mul_estNormalizingConst_sq_lt_three (by norm_num : (0 : ℝ) < 3)]
  rw [det_estSampleFisherMatrix, Nat.cast_one]
  have hpos : 0 < -(1 / 2 : ℝ) *
      ((1 : ℝ) ^ 3 * (3 + 1) ^ 2 * 3 * (16 * estNormalizingConst 3 ^ 2 - 3) /
        ((1 : ℝ) ^ 6 * ((0 : ℝ) ^ 2 - 1) ^ 2 * (3 + 3) ^ 3)) := by
    have : 0 < -(16 * estNormalizingConst 3 ^ 2 - 3) := by linarith
    calc
      0 < (1 / 2 : ℝ) * ((1 : ℝ) ^ 3 * (3 + 1) ^ 2 * 3 * (-(16 * estNormalizingConst 3 ^ 2 - 3)) /
          ((1 : ℝ) ^ 6 * ((0 : ℝ) ^ 2 - 1) ^ 2 * (3 + 3) ^ 3)) := by positivity
      _ = _ := by ring
  have heq : 2 * (1 : ℝ) ^ 3 * 3 * (3 + 1) ^ 2 * (3 - 16 * estNormalizingConst 3 ^ 2) /
      ((1 : ℝ) ^ 4 * (3 + 3) ^ 3 * (1 - (0 : ℝ) ^ 2) ^ 2) =
      4 * (-(1 / 2 : ℝ) *
        ((1 : ℝ) ^ 3 * (3 + 1) ^ 2 * 3 * (16 * estNormalizingConst 3 ^ 2 - 3) /
          ((1 : ℝ) ^ 6 * ((0 : ℝ) ^ 2 - 1) ^ 2 * (3 + 3) ^ 3))) := by
    norm_num; ring
  exact ⟨heq, hpos, by linarith⟩

/-- Exact Table 2 (`\label{EStvarcovvalues}`, lines 506–523 of `MCOA3.tex`) formulas for ESt
(`ν = 3`) across `ε ∈ {-0.2, -0.5, -0.8}` and sample sizes `n > 0`
(including `n ∈ {30, 50, 100, 150}`). -/
theorem est_table2_values :
    (∀ (n : ℕ) (σ ε : ℝ), 0 < n → 0 < σ → ε ∈ Ioo (-1) 1 →
      (estSampleFisherMatrix n σ ε 3)⁻¹ 0 0 =
        27 * Real.pi ^ 2 * σ ^ 2 * (1 - ε ^ 2) / (2 * (n : ℝ) * (9 * Real.pi ^ 2 - 64)) ∧
      (estSampleFisherMatrix n σ ε 3)⁻¹ 1 1 = σ ^ 2 / (n : ℝ) ∧
      (estSampleFisherMatrix n σ ε 3)⁻¹ 2 2 =
        9 * Real.pi ^ 2 * (1 - ε ^ 2) / (2 * (n : ℝ) * (9 * Real.pi ^ 2 - 64))) ∧
    (∀ n : ℕ, 0 < n →
      (estSampleFisherMatrix n 1 (-0.2) 3)⁻¹ 0 0 =
        324 * Real.pi ^ 2 / (25 * (n : ℝ) * (9 * Real.pi ^ 2 - 64)) ∧
      (estSampleFisherMatrix n 1 (-0.5) 3)⁻¹ 0 0 =
        81 * Real.pi ^ 2 / (8 * (n : ℝ) * (9 * Real.pi ^ 2 - 64)) ∧
      (estSampleFisherMatrix n 1 (-0.8) 3)⁻¹ 0 0 =
        243 * Real.pi ^ 2 / (50 * (n : ℝ) * (9 * Real.pi ^ 2 - 64))) := by
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc3 : estNormalizingConst 3 = 2 / (√3 * Real.pi) := by
    rw [estNormalizingConst_def]
    have h2 : ((3 : ℝ) + 1) / 2 = 2 := by norm_num
    have hG2 : Real.Gamma 2 = 1 := by simp
    have hG32 : Real.Gamma ((3 : ℝ) / 2) = √Real.pi / 2 := by
      rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    rw [h2, hG2, hG32, Real.sqrt_mul (by norm_num)]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne',
      (Real.sqrt_pos.mpr Real.pi_pos).ne', Real.pi_pos.ne']
    nlinarith [Real.sq_sqrt Real.pi_pos.le]
  have hpi9 : 9 * Real.pi ^ 2 - 64 ≠ 0 := by nlinarith [Real.pi_gt_three]
  have hgen : ∀ (n : ℕ) (σ ε : ℝ), 0 < n → 0 < σ → ε ∈ Ioo (-1) 1 →
      (estSampleFisherMatrix n σ ε 3)⁻¹ 0 0 =
        27 * Real.pi ^ 2 * σ ^ 2 * (1 - ε ^ 2) / (2 * (n : ℝ) * (9 * Real.pi ^ 2 - 64)) ∧
      (estSampleFisherMatrix n σ ε 3)⁻¹ 1 1 = σ ^ 2 / (n : ℝ) ∧
      (estSampleFisherMatrix n σ ε 3)⁻¹ 2 2 =
        9 * Real.pi ^ 2 * (1 - ε ^ 2) / (2 * (n : ℝ) * (9 * Real.pi ^ 2 - 64)) := by
    intro n σ ε hn hσ hε
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hinv := inv_estSampleFisherMatrix hn hσ hε (by norm_num : (0 : ℝ) < 3)
    refine ⟨?_, ?_, ?_⟩
    · rw [hinv]
      simp only [Matrix.cons_val_zero, hc3]
      field_simp [hn_ne, Real.pi_pos.ne', hpi9]
      ring_nf; simp [hsq3]; ring
    · rw [hinv]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp [hn_ne]; ring
    · rw [hinv]
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hc3]
      field_simp [hn_ne, Real.pi_pos.ne', hpi9]
      ring_nf; simp [hsq3]; ring
  refine ⟨hgen, fun n hn ↦ ?_⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  obtain ⟨h02, -, -⟩ := hgen n 1 (-0.2) hn one_pos (by norm_num)
  obtain ⟨h05, -, -⟩ := hgen n 1 (-0.5) hn one_pos (by norm_num)
  obtain ⟨h08, -, -⟩ := hgen n 1 (-0.8) hn one_pos (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [h02]; field_simp [hn_ne, hpi9]; ring
  · rw [h05]; field_simp [hn_ne, hpi9]; ring
  · rw [h08]; field_simp [hn_ne, hpi9]; ring

/-- **Note #11.3 counterexample**: in Table 2 (`\label{EStvarcovvalues}`, lines 513–521 of
`MCOA3.tex`), for `ESt` with `ν = 3` and `σ = 1`, the `Var(σ̂)/n` row prints `0.13333`,
`0.080000`, `0.040000`, `0.026667` (`4 / n`) instead of the exact inverse Fisher diagonal `1 / n`
(`σ² / n` from `est_table2_values`); at `n = 50` and `n = 100` (`ε = -0.2`), the exact CRB values
`1 / 50` and `1 / 100` are strictly one quarter of the printed `0.080000` and `0.040000`. -/
theorem counterexample_est_table2_var_sigma :
    (estSampleFisherMatrix 50 1 (-0.2) 3)⁻¹ 1 1 = 1 / 50 ∧
      (1 / 50 : ℝ) ≠ 0.080000 ∧
      (estSampleFisherMatrix 100 1 (-0.2) 3)⁻¹ 1 1 = 1 / 100 ∧
      (1 / 100 : ℝ) ≠ 0.040000 := by
  obtain ⟨-, h50, -⟩ := est_table2_values.1 50 1 (-0.2) (by norm_num) one_pos (by norm_num)
  obtain ⟨-, h100, -⟩ := est_table2_values.1 100 1 (-0.2) (by norm_num) one_pos (by norm_num)
  exact ⟨by rw [h50]; norm_num, by norm_num, by rw [h100]; norm_num, by norm_num⟩

end Papers.arxiv_1707_05857
