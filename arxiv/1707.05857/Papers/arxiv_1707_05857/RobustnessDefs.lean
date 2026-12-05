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

public import PaperLib.Statistics.Estimation.MinimumDistance.DiscreteCvm
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
# General M-Estimator Robustness Criteria and Finite-Sample Breakdown Theory

This module formalizes in Lean with standard axioms the general $M$-estimation definitions,
multivariate influence-function representations, local sensitivity measures, redescending score
criteria, and Donoho–Huber finite-sample replacement breakdown point theory used in Section 3 of
`arXiv:1707.05857v1`:

1. **Minimization and estimating-equation $M$-estimators**: `IsMEstimatorMin` and
   `IsMEstimatorZero` on `EuclideanSpace ℝ (Fin p)`.
2. **Multivariate influence matrix, influence vector, and Hampel Gâteaux bridge**:
   `influenceMatrix`, `influenceVec`, its coordinate expansion via $M^{-1}$, and
   `hasHampelInfluenceAt_coord_of_estimatingEquation` connecting `M⁻¹ Ψ` directly to right-hand
   Gâteaux differentiability (`ProbabilityTheory.HasHampelInfluenceAt`) along gross-error
   contaminations `ProbabilityTheory.grossErrorMeasure`.
3. **Gross-error sensitivity (`grossErrorSensitivity`) and information-standardized sensitivity
   (`infoStandardizedSensitivity`)**: formulated in `ℝ≥0∞` so unbounded influence functions take the
   genuine value `⊤` rather than a totalized supremum default, with sharp boundedness and
   divergence criteria (`grossErrorSensitivity_eq_top_of_unbounded_coord`,
   `grossErrorSensitivity_lt_top_of_bddAbove_coords`,
   `infoStandardizedSensitivity_eq_top_of_posDef_of_unbounded_coord`,
   `infoStandardizedSensitivity_lt_top_of_bddAbove_coords`).
4. **Redescending functions, Huber–Zhang–Li loss conditions, and Donoho–Huber finite-sample
   location breakdown point**: `IsRedescendingOnPos`, `HasHuberZhangLiLoss`, `sampleLocationLoss`,
   `CorruptAtMost`, `LocationMBreaksAt`, `sampleBreakdownCount`, `sampleBreakdownPoint`, together
   with coercive minimizer existence and uniform non-breakdown / breakdown criteria.

## Main declarations

* `Papers.arxiv_1707_05857.IsMEstimatorMin`, `IsMEstimatorZero`.
* `Papers.arxiv_1707_05857.influenceMatrix`, `influenceVec`,
  `hasHampelInfluenceAt_coord_of_estimatingEquation`.
* `Papers.arxiv_1707_05857.grossErrorSensitivity`, `infoQuadForm`,
  `infoStandardizedSensitivity`.
* `Papers.arxiv_1707_05857.IsRedescendingOnPos`, `HasHuberZhangLiLoss`.
* `Papers.arxiv_1707_05857.sampleLocationLoss`, `CorruptAtMost`, `LocationMBreaksAt`,
  `sampleBreakdownCount`, `sampleBreakdownPoint`, `exists_isMinOn_sampleLocationLoss`,
  `not_locationMBreaksAt_of_uniform_coercive`, `locationMBreaksAt_of_witness_lt_inf_Icc`.

## Source correspondence

* Section 3, lines 209–241: Definition 3.1 ($M$-estimators), Equations (3.1)–(3.2), Definition
  3.2, and Definition 3.3.
* Section 3.1, lines 261–286: Equations (3.6)–(3.8).
* Section 3.1, lines 308–326: Definition 3.4 and Huber–Zhang–Li
  location breakdown conditions.

## Formalization notes

* In Section 3.1, line 270 following Equation (3.6), the prose states
  that $T_{ij}$ represents row $i$ and column $j$ of matrix $M$ in Equation (3.2), whereas Equation
  (3.1) defines $\mathrm{IF}(x; \hat{\boldsymbol{\tau}}, F) = M(\psi, F)^{-1} \Psi(x;
  \hat{\boldsymbol{\tau}})$, so $T = M^{-1}$ (`influenceVec_apply`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Topology InnerProductSpace Matrix

namespace Papers.arxiv_1707_05857

/-! ### Part 1: Multivariate M-estimators -/

/-- Minimization-form $M$-estimator: $\hat{\boldsymbol{\tau}} \in \Theta$ minimizes the population
objective $\tau \mapsto \int \rho(x, \tau)\,dF(x)$ over $\Theta$, with integrability of
$x \mapsto \rho(x, \tau)$ for all $\tau \in \Theta$. -/
def IsMEstimatorMin {𝒳 : Type*} [MeasurableSpace 𝒳] {p : ℕ}
    (ρ : 𝒳 → EuclideanSpace ℝ (Fin p) → ℝ) (Θ : Set (EuclideanSpace ℝ (Fin p)))
    (F : Measure 𝒳) (τ_hat : EuclideanSpace ℝ (Fin p)) : Prop :=
  τ_hat ∈ Θ ∧ (∀ τ ∈ Θ, Integrable (fun x ↦ ρ x τ) F) ∧
    ∀ τ ∈ Θ, (∫ x, ρ x τ_hat ∂F) ≤ ∫ x, ρ x τ ∂F

/-- Unfolding identity for `IsMEstimatorMin`. -/
theorem isMEstimatorMin_def {𝒳 : Type*} [MeasurableSpace 𝒳] {p : ℕ}
    (ρ : 𝒳 → EuclideanSpace ℝ (Fin p) → ℝ) (Θ : Set (EuclideanSpace ℝ (Fin p)))
    (F : Measure 𝒳) (τ_hat : EuclideanSpace ℝ (Fin p)) :
    IsMEstimatorMin ρ Θ F τ_hat =
      (τ_hat ∈ Θ ∧ (∀ τ ∈ Θ, Integrable (fun x ↦ ρ x τ) F) ∧
        ∀ τ ∈ Θ, (∫ x, ρ x τ_hat ∂F) ≤ ∫ x, ρ x τ ∂F) :=
  rfl

/-- Logical characterization of `IsMEstimatorMin`. -/
@[simp, grind =]
theorem isMEstimatorMin_iff {𝒳 : Type*} [MeasurableSpace 𝒳] {p : ℕ}
    {ρ : 𝒳 → EuclideanSpace ℝ (Fin p) → ℝ} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {F : Measure 𝒳} {τ_hat : EuclideanSpace ℝ (Fin p)} :
    IsMEstimatorMin ρ Θ F τ_hat ↔
      τ_hat ∈ Θ ∧ (∀ τ ∈ Θ, Integrable (fun x ↦ ρ x τ) F) ∧
        ∀ τ ∈ Θ, (∫ x, ρ x τ_hat ∂F) ≤ ∫ x, ρ x τ ∂F :=
  Iff.rfl

/-- Estimating-equation $M$-estimator: $\hat{\boldsymbol{\tau}} \in \Theta$ solves the vector score
equation $\int \psi(x, \hat{\boldsymbol{\tau}})\,dF(x) = 0$ with $F$-integrable score. -/
def IsMEstimatorZero {𝒳 : Type*} [MeasurableSpace 𝒳] {p : ℕ}
    (ψ : 𝒳 → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (Θ : Set (EuclideanSpace ℝ (Fin p))) (F : Measure 𝒳)
    (τ_hat : EuclideanSpace ℝ (Fin p)) : Prop :=
  τ_hat ∈ Θ ∧ Integrable (fun x ↦ ψ x τ_hat) F ∧ (∫ x, ψ x τ_hat ∂F) = 0

/-- Unfolding identity for `IsMEstimatorZero`. -/
theorem isMEstimatorZero_def {𝒳 : Type*} [MeasurableSpace 𝒳] {p : ℕ}
    (ψ : 𝒳 → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (Θ : Set (EuclideanSpace ℝ (Fin p))) (F : Measure 𝒳)
    (τ_hat : EuclideanSpace ℝ (Fin p)) :
    IsMEstimatorZero ψ Θ F τ_hat =
      (τ_hat ∈ Θ ∧ Integrable (fun x ↦ ψ x τ_hat) F ∧ (∫ x, ψ x τ_hat ∂F) = 0) :=
  rfl

/-- Logical characterization of `IsMEstimatorZero`. -/
@[simp, grind =]
theorem isMEstimatorZero_iff {𝒳 : Type*} [MeasurableSpace 𝒳] {p : ℕ}
    {ψ : 𝒳 → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {F : Measure 𝒳}
    {τ_hat : EuclideanSpace ℝ (Fin p)} :
    IsMEstimatorZero ψ Θ F τ_hat ↔
      τ_hat ∈ Θ ∧ Integrable (fun x ↦ ψ x τ_hat) F ∧ (∫ x, ψ x τ_hat ∂F) = 0 :=
  Iff.rfl

/-! ### Part 2: Influence matrix, influence vector, and Hampel Gâteaux bridge -/

/-- Multivariate $M$-estimator sensitivity matrix
$M(\psi, F)_{ij} = -\int (\partial_{\tau_j} \psi_i)(x)\,dF(x)$. -/
def influenceMatrix {𝒳 : Type*} [MeasurableSpace 𝒳] {p : ℕ}
    (dψ : 𝒳 → Matrix (Fin p) (Fin p) ℝ) (F : Measure 𝒳) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j ↦ -∫ x, dψ x i j ∂F

/-- Unfolding identity for `influenceMatrix`. -/
theorem influenceMatrix_def {𝒳 : Type*} [MeasurableSpace 𝒳] {p : ℕ}
    (dψ : 𝒳 → Matrix (Fin p) (Fin p) ℝ) (F : Measure 𝒳) :
    influenceMatrix dψ F = fun i j ↦ -∫ x, dψ x i j ∂F :=
  rfl

/-- Entrywise evaluation of `influenceMatrix`. -/
@[simp, grind =]
theorem influenceMatrix_apply {𝒳 : Type*} [MeasurableSpace 𝒳] {p : ℕ}
    (dψ : 𝒳 → Matrix (Fin p) (Fin p) ℝ) (F : Measure 𝒳) (i j : Fin p) :
    influenceMatrix dψ F i j = -∫ x, dψ x i j ∂F :=
  rfl

/-- Multivariate $M$-estimator influence vector $\mathrm{IF}(x) = M^{-1} \Psi(x)$ in
`EuclideanSpace ℝ (Fin p)`. -/
def influenceVec {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (Ψ : ℝ → EuclideanSpace ℝ (Fin p)) (x : ℝ) : EuclideanSpace ℝ (Fin p) :=
  (M⁻¹).toEuclideanLin (Ψ x)

/-- Unfolding identity for `influenceVec`. -/
theorem influenceVec_def {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (Ψ : ℝ → EuclideanSpace ℝ (Fin p)) (x : ℝ) :
    influenceVec M Ψ x = (M⁻¹).toEuclideanLin (Ψ x) :=
  rfl

/-- Coordinate expansion $\mathrm{IF}_i(x) = \sum_{j=1}^p (M^{-1})_{ij} \Psi_j(x)$ of
`influenceVec`, where $T = M^{-1}$ is the inverse of the sensitivity matrix $M$. -/
@[simp, grind =]
theorem influenceVec_apply {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (Ψ : ℝ → EuclideanSpace ℝ (Fin p)) (x : ℝ) (i : Fin p) :
    influenceVec M Ψ x i = ∑ j : Fin p, (M⁻¹) i j * Ψ x j := by
  rw [influenceVec_def, ← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]

/-- Euclidean norm formula $\|\mathrm{IF}(x)\| = \sqrt{\sum_{i=1}^p \mathrm{IF}_i(x)^2}$. -/
theorem norm_influenceVec_eq_sqrt_sum_sq {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (Ψ : ℝ → EuclideanSpace ℝ (Fin p)) (x : ℝ) :
    ‖influenceVec M Ψ x‖ = √(∑ i : Fin p, (influenceVec M Ψ x i) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- **Multivariate Hampel Gâteaux vector limit**: if $T(P_0) = \tau_0$, the population score
$\Psi_0(\tau) = \int \psi(x, \tau)\,dP_0(x)$ vanishes at $\tau_0$ with Fréchet derivative $-M$
(`IsUnit M.det`), $\psi(z, \cdot)$ is continuous at $\tau_0$, and along gross-error contaminations
$P_\eta = (1 - \eta) P_0 + \eta \delta_z$ we have $T(P_\eta) \to \tau_0$ and eventually
$(1 - \eta) \Psi_0(T(P_\eta)) + \eta \psi(z, T(P_\eta)) = 0$ as $\eta \to 0^+$, then
$\eta^{-1} (T(P_\eta) - T(P_0)) \to M^{-1} \psi(z, \tau_0)$ in `EuclideanSpace ℝ (Fin p)`. -/
theorem tendsto_slope_grossErrorMeasure_of_estimatingEquation {p : ℕ}
    {T : Measure ℝ → EuclideanSpace ℝ (Fin p)} {P₀ : Measure ℝ} {z : ℝ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {τ₀ : EuclideanSpace ℝ (Fin p)} {M : Matrix (Fin p) (Fin p) ℝ}
    (hT0 : T P₀ = τ₀)
    (hΨ0 : (∫ x, ψ x τ₀ ∂P₀) = 0)
    (hfderiv : HasFDerivAt (fun τ ↦ ∫ x, ψ x τ ∂P₀)
      (-(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) M)) τ₀)
    (hM : IsUnit M.det)
    (hcont : ContinuousAt (ψ z) τ₀)
    (htend : Tendsto (fun η : ℝ ↦ T (PaperLib.ProbabilityTheory.grossErrorMeasure P₀ z η))
      (𝓝[>] 0) (𝓝 τ₀))
    (heq : ∀ᶠ η in 𝓝[>] 0,
      (1 - η) • (∫ x, ψ x (T (PaperLib.ProbabilityTheory.grossErrorMeasure P₀ z η)) ∂P₀) +
        η • ψ z (T (PaperLib.ProbabilityTheory.grossErrorMeasure P₀ z η)) = 0) :
    Tendsto
      (fun η : ℝ ↦ η⁻¹ • (T (PaperLib.ProbabilityTheory.grossErrorMeasure P₀ z η) - T P₀))
      (𝓝[>] 0) (𝓝 (influenceVec M (fun x ↦ ψ x τ₀) z)) := by
  let E := EuclideanSpace ℝ (Fin p)
  let Ψ₀ : E → E := fun τ ↦ ∫ x, ψ x τ ∂P₀
  let L : E ≃L[ℝ] E := Matrix.toEuclideanCLE M hM.ne_zero
  let τhat : ℝ → E := fun η ↦ T (PaperLib.ProbabilityTheory.grossErrorMeasure P₀ z η)
  let Δ : ℝ → E := fun η ↦ τhat η - τ₀
  let R : E → E := fun τ ↦ Ψ₀ τ + L (τ - τ₀)
  have hR_o : R =o[𝓝 τ₀] fun τ ↦ τ - τ₀ := by
    have ho := hfderiv.isLittleO
    refine ho.congr' (Eventually.of_forall fun τ ↦ ?_) EventuallyEq.rfl
    dsimp only [R, Ψ₀, L]
    rw [hΨ0, sub_zero, neg_apply, sub_neg_eq_add,
      Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLM_apply]
  let g : ℝ → E := fun η ↦ L.symm (R (τhat η))
  have hg_o_Δ : g =o[𝓝[>] 0] Δ := by
    have h1 : (fun τ ↦ (L.symm : E →L[ℝ] E) (R τ)) =o[𝓝 τ₀] fun τ ↦ τ - τ₀ :=
      ((L.symm : E →L[ℝ] E).isBigO_comp R (𝓝 τ₀)).trans_isLittleO hR_o
    exact h1.comp_tendsto htend
  let w : ℝ → E := fun η ↦ (1 - η)⁻¹ • L.symm (ψ z (τhat η))
  have hw_tend : Tendsto w (𝓝[>] 0) (𝓝 (influenceVec M (fun x ↦ ψ x τ₀) z)) := by
    have h1 : Tendsto (fun η : ℝ ↦ (1 - η)⁻¹) (𝓝[>] 0) (𝓝 ((1 - (0 : ℝ))⁻¹)) := by
      refine Tendsto.inv₀ ?_ (by norm_num)
      exact (continuous_const.sub continuous_id).continuousWithinAt
    have h2 : Tendsto (fun η : ℝ ↦ L.symm (ψ z (τhat η))) (𝓝[>] 0) (𝓝 (L.symm (ψ z τ₀))) :=
      L.symm.continuous.tendsto _ |>.comp (hcont.tendsto.comp htend)
    have hsmul := h1.smul h2
    have hlim : ((1 - (0 : ℝ))⁻¹) • L.symm (ψ z τ₀) = influenceVec M (fun x ↦ ψ x τ₀) z := by
      dsimp only [L]
      rw [sub_zero, inv_one, one_smul, Matrix.toEuclideanCLE_symm_apply, influenceVec_def]
    rwa [hlim] at hsmul
  have hg_eq : ∀ᶠ η in 𝓝[>] 0, g η = Δ η - η • w η := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2), heq] with η hη hη_eq
    have h1m : 1 - η ≠ 0 := by linarith [hη.2]
    have hΨ_val : Ψ₀ (τhat η) = -((1 - η)⁻¹ * η) • ψ z (τhat η) := by
      have h0 : (1 - η) • Ψ₀ (τhat η) = -(η • ψ z (τhat η)) :=
        eq_neg_of_add_eq_zero_left hη_eq
      have hsm := congrArg (fun v : E ↦ (1 - η)⁻¹ • v) h0
      rw [smul_smul, inv_mul_cancel₀ h1m, one_smul, smul_neg, smul_smul] at hsm
      rwa [← neg_smul] at hsm
    dsimp only [g, R, Δ, w]
    rw [map_add, L.symm_apply_apply, hΨ_val, map_smul, neg_smul, smul_smul, mul_comm (1 - η)⁻¹ η]
    abel
  have hΔ_O : Δ =O[𝓝[>] 0] fun η : ℝ ↦ η • w η := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [hg_o_Δ.bound (by norm_num : (0 : ℝ) < 1 / 2), hg_eq] with η hbound hgeq
    rw [hgeq] at hbound
    have htri : ‖Δ η‖ - ‖η • w η‖ ≤ ‖Δ η - η • w η‖ := norm_sub_norm_le (Δ η) (η • w η)
    linarith
  have hw_O_one : w =O[𝓝[>] 0] fun _ : ℝ ↦ (1 : ℝ) :=
    hw_tend.isBigO_one ℝ
  have hηw_O_id : (fun η : ℝ ↦ η • w η) =O[𝓝[>] 0] fun η : ℝ ↦ η := by
    simpa only [smul_eq_mul, mul_one] using
      (Asymptotics.isBigO_refl (fun η : ℝ ↦ η) (𝓝[>] 0)).smul hw_O_one
  have hg_o_id : g =o[𝓝[>] 0] fun η : ℝ ↦ η :=
    (hg_o_Δ.trans_isBigO hΔ_O).trans_isBigO hηw_O_id
  have hg_div_zero : Tendsto (fun η : ℝ ↦ η⁻¹ • g η) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_div : Tendsto (fun η : ℝ ↦ ‖g η‖ / η) (𝓝[>] 0) (𝓝 0) :=
      (Asymptotics.isLittleO_iff_tendsto'
        (Filter.mem_of_superset (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)
          fun η (hη : 0 < η) h0 ↦ absurd h0 hη.ne')).mp
        hg_o_id.norm_left
    refine hnorm_div.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hη, div_eq_inv_mul]
  have hsum := hw_tend.add hg_div_zero
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hg_eq] with η (hη : 0 < η) hgeq
  rw [hT0, hgeq, smul_sub, smul_smul, inv_mul_cancel₀ hη.ne', one_smul, add_sub_cancel]

/-- **Multivariate Hampel Gâteaux coordinate bridge**: under the hypotheses of
`tendsto_slope_grossErrorMeasure_of_estimatingEquation`, every coordinate `i : Fin p` of the
statistical functional `T` satisfies
`ProbabilityTheory.HasHampelInfluenceAt (fun Q ↦ T Q i) P₀ z (influenceVec M (fun x ↦ ψ x τ₀) z i)`.
-/
theorem hasHampelInfluenceAt_coord_of_estimatingEquation {p : ℕ}
    {T : Measure ℝ → EuclideanSpace ℝ (Fin p)} {P₀ : Measure ℝ} {z : ℝ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {τ₀ : EuclideanSpace ℝ (Fin p)} {M : Matrix (Fin p) (Fin p) ℝ}
    (hT0 : T P₀ = τ₀)
    (hΨ0 : (∫ x, ψ x τ₀ ∂P₀) = 0)
    (hfderiv : HasFDerivAt (fun τ ↦ ∫ x, ψ x τ ∂P₀)
      (-(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) M)) τ₀)
    (hM : IsUnit M.det)
    (hcont : ContinuousAt (ψ z) τ₀)
    (htend : Tendsto (fun η : ℝ ↦ T (PaperLib.ProbabilityTheory.grossErrorMeasure P₀ z η))
      (𝓝[>] 0) (𝓝 τ₀))
    (heq : ∀ᶠ η in 𝓝[>] 0,
      (1 - η) • (∫ x, ψ x (T (PaperLib.ProbabilityTheory.grossErrorMeasure P₀ z η)) ∂P₀) +
        η • ψ z (T (PaperLib.ProbabilityTheory.grossErrorMeasure P₀ z η)) = 0)
    (i : Fin p) :
    PaperLib.ProbabilityTheory.HasHampelInfluenceAt (fun Q ↦ T Q i) P₀ z
      (influenceVec M (fun x ↦ ψ x τ₀) z i) := by
  have hvec := tendsto_slope_grossErrorMeasure_of_estimatingEquation
    hT0 hΨ0 hfderiv hM hcont htend heq
  have hproj : Continuous fun v : EuclideanSpace ℝ (Fin p) ↦ v i := PiLp.continuous_apply 2 _ i
  have hcoord := (hproj.tendsto _).comp hvec
  rw [PaperLib.ProbabilityTheory.hasHampelInfluenceAt_iff]
  refine hcoord.congr fun η ↦ ?_
  simp [div_eq_inv_mul]

/-- Counterexample for the prose description on line 270 of `MCOA3.tex`, which states that $T_{ij}$
is the $(i, j)$ entry of $M$ rather than $M^{-1}$: for the invertible sensitivity matrix
`M = influenceMatrix dψ (Measure.dirac 0) = Matrix.diagonal ![1, 2, 3]`, the inverse sensitivity
`influenceVec M Ψ 0 1 = 1 / 2` differs from `(M.toEuclideanLin (Ψ 0)) 1 = 2`. -/
theorem counterexample_influenceVec_matrix_vs_inv :
    let dψ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ -(Matrix.diagonal ![1, 2, 3])
    let M : Matrix (Fin 3) (Fin 3) ℝ := influenceMatrix dψ (Measure.dirac 0)
    let Ψ : ℝ → EuclideanSpace ℝ (Fin 3) := fun x ↦ WithLp.toLp 2 ![x, 1, 0]
    IsUnit M.det ∧ influenceVec M Ψ 0 1 = 1 / 2 ∧ M.toEuclideanLin (Ψ 0) 1 = 2 ∧
      influenceVec M Ψ 0 ≠ M.toEuclideanLin (Ψ 0) := by
  intro dψ M Ψ
  have hM : M = Matrix.diagonal ![1, 2, 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, dψ]
  have hdet : M.det = 6 := by
    rw [hM, Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num
  have hunit : IsUnit M.det := by rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hrec : M.toEuclideanLin (influenceVec M Ψ 0) 1 = Ψ 0 1 := by
    have h := Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hunit.ne_zero (Ψ 0)
    simp only [Matrix.toEuclideanCLM_apply, ← influenceVec_def] at h
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
  have hif1 : influenceVec M Ψ 0 1 = 1 / 2 := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_three, hM]
      at hrec
    have hΨ1 : Ψ 0 1 = 1 := by simp [Ψ]
    rw [show (Matrix.diagonal ![1, 2, 3] : Matrix (Fin 3) (Fin 3) ℝ) 1 0 = 0 by simp,
      show (Matrix.diagonal ![1, 2, 3] : Matrix (Fin 3) (Fin 3) ℝ) 1 1 = 2 by simp,
      show (Matrix.diagonal ![1, 2, 3] : Matrix (Fin 3) (Fin 3) ℝ) 1 2 = 0 by simp,
      ← hM, hΨ1] at hrec
    linarith
  have hmul1 : M.toEuclideanLin (Ψ 0) 1 = 2 := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_three, hM]
    simp [Ψ]
  refine ⟨hunit, hif1, hmul1, ?_⟩
  intro heq
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq
  linarith

/-! ### Part 3: Gross-error sensitivity and information-standardized sensitivity -/

/-- Unstandardized gross-error sensitivity $\gamma_u^* = \sup_{x \in \mathbb{R}} \|\mathrm{IF}(x)\|$
valued in `ℝ≥0∞` so unbounded influence vectors take value `⊤`. -/
def grossErrorSensitivity {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (Ψ : ℝ → EuclideanSpace ℝ (Fin p)) : ℝ≥0∞ :=
  ⨆ x : ℝ, ENNReal.ofReal ‖influenceVec M Ψ x‖

/-- Unfolding identity for `grossErrorSensitivity`. -/
theorem grossErrorSensitivity_def {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (Ψ : ℝ → EuclideanSpace ℝ (Fin p)) :
    grossErrorSensitivity M Ψ = ⨆ x : ℝ, ENNReal.ofReal ‖influenceVec M Ψ x‖ :=
  rfl

/-- `grossErrorSensitivity M Ψ < ⊤` if and only if $x \mapsto \|\mathrm{IF}(x)\|$ is bounded above
on $\mathbb{R}$. -/
theorem grossErrorSensitivity_lt_top_iff_bddAbove {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (Ψ : ℝ → EuclideanSpace ℝ (Fin p)) :
    grossErrorSensitivity M Ψ < ⊤ ↔ BddAbove (Set.range fun x ↦ ‖influenceVec M Ψ x‖) := by
  rw [grossErrorSensitivity]
  constructor
  · intro hlt
    refine ⟨(⨆ x : ℝ, ENNReal.ofReal ‖influenceVec M Ψ x‖).toReal, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hle : ENNReal.ofReal ‖influenceVec M Ψ x‖ ≤
        ⨆ y : ℝ, ENNReal.ofReal ‖influenceVec M Ψ y‖ :=
      le_iSup (fun y : ℝ ↦ ENNReal.ofReal ‖influenceVec M Ψ y‖) x
    simpa [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.toReal_mono hlt.ne hle
  · rintro ⟨B, hB⟩
    refine lt_of_le_of_lt (iSup_le fun x ↦ ?_) (ENNReal.ofReal_lt_top (r := max B 0))
    exact ENNReal.ofReal_le_ofReal ((hB ⟨x, rfl⟩).trans (le_max_left B 0))

/-- If $M$ is invertible (`IsUnit M.det`) and some coordinate $x \mapsto |\Psi_j(x)|$ is unbounded
on $\mathbb{R}$, then `grossErrorSensitivity M Ψ = ⊤`. -/
theorem grossErrorSensitivity_eq_top_of_unbounded_coord {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    {Ψ : ℝ → EuclideanSpace ℝ (Fin p)} (hM : IsUnit M.det)
    (hunb : ∃ j : Fin p, ¬ BddAbove (Set.range fun x ↦ |Ψ x j|)) :
    grossErrorSensitivity M Ψ = ⊤ := by
  rcases hunb with ⟨j, hj⟩
  by_contra hne
  have hlt : grossErrorSensitivity M Ψ < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨B, hB⟩ := (grossErrorSensitivity_lt_top_iff_bddAbove M Ψ).mp hlt
  refine hj ⟨‖Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) M‖ * max B 0, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hrec : Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) M (influenceVec M Ψ x) = Ψ x := by
    rw [influenceVec_def, ← Matrix.toEuclideanCLM_apply]
    exact Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hM.ne_zero (Ψ x)
  calc
    |Ψ x j| = ‖Ψ x j‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖Ψ x‖ := PiLp.norm_apply_le (Ψ x) j
    _ = ‖Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) M (influenceVec M Ψ x)‖ := by rw [hrec]
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) M‖ * ‖influenceVec M Ψ x‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) M‖ * max B 0 :=
        mul_le_mul_of_nonneg_left ((hB ⟨x, rfl⟩).trans (le_max_left B 0)) (norm_nonneg _)

/-- If every coordinate $x \mapsto |\Psi_j(x)|$ is bounded above on $\mathbb{R}$, then
`grossErrorSensitivity M Ψ < ⊤` for any matrix $M$. -/
theorem grossErrorSensitivity_lt_top_of_bddAbove_coords {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    {Ψ : ℝ → EuclideanSpace ℝ (Fin p)}
    (hbdd : ∀ j : Fin p, BddAbove (Set.range fun x ↦ |Ψ x j|)) :
    grossErrorSensitivity M Ψ < ⊤ := by
  classical
  choose C hC using hbdd
  let BΨ : ℝ := √(∑ j : Fin p, (max (C j) 0) ^ 2)
  rw [grossErrorSensitivity_lt_top_iff_bddAbove]
  refine ⟨‖Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) M⁻¹‖ * BΨ, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hΨ_le : ‖Ψ x‖ ≤ BΨ := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [Real.norm_eq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (Ψ x j), le_max_right (C j) 0])
      ((hC j ⟨x, rfl⟩).trans (le_max_left (C j) 0))
  dsimp only
  rw [influenceVec_def, ← Matrix.toEuclideanCLM_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left hΨ_le (norm_nonneg _))

/-- Quadratic form $v^T I_{\mathrm{mat}} v = \sum_{i, j} v_i (I_{\mathrm{mat}})_{ij} v_j$ on
`EuclideanSpace ℝ (Fin p)`. -/
def infoQuadForm {p : ℕ} (I_mat : Matrix (Fin p) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin p, v i * I_mat i j * v j

/-- Unfolding identity for `infoQuadForm`. -/
theorem infoQuadForm_def {p : ℕ} (I_mat : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    infoQuadForm I_mat v = ∑ i : Fin p, ∑ j : Fin p, v i * I_mat i j * v j :=
  rfl

/-- Inner-product representation `infoQuadForm I_mat v = ⟪v, I_mat.toEuclideanLin v⟫_ℝ`. -/
theorem infoQuadForm_eq_inner {p : ℕ} (I_mat : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    infoQuadForm I_mat v = ⟪v, I_mat.toEuclideanLin v⟫_ℝ := by
  rw [infoQuadForm, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply, real_inner_eq_re_inner,
    RCLike.inner_apply, RCLike.conj_to_real, RCLike.re_to_real, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Dot-product representation `infoQuadForm I_mat v = star v.ofLp ⬝ᵥ (I_mat *ᵥ v.ofLp)`. -/
theorem infoQuadForm_eq_dotProduct {p : ℕ} (I_mat : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    infoQuadForm I_mat v = star v.ofLp ⬝ᵥ (I_mat *ᵥ v.ofLp) := by
  simp only [infoQuadForm, dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Information-standardized sensitivity
$\gamma_i^* = \sup_{x \in \mathbb{R}} \sqrt{\mathrm{IF}(x)^T I_{\mathrm{mat}} \mathrm{IF}(x)}$
valued in `ℝ≥0∞`. -/
def infoStandardizedSensitivity {p : ℕ} (M I_mat : Matrix (Fin p) (Fin p) ℝ)
    (Ψ : ℝ → EuclideanSpace ℝ (Fin p)) : ℝ≥0∞ :=
  ⨆ x : ℝ, ENNReal.ofReal (Real.sqrt (infoQuadForm I_mat (influenceVec M Ψ x)))

/-- Unfolding identity for `infoStandardizedSensitivity`. -/
theorem infoStandardizedSensitivity_def {p : ℕ} (M I_mat : Matrix (Fin p) (Fin p) ℝ)
    (Ψ : ℝ → EuclideanSpace ℝ (Fin p)) :
    infoStandardizedSensitivity M I_mat Ψ =
      ⨆ x : ℝ, ENNReal.ofReal (Real.sqrt (infoQuadForm I_mat (influenceVec M Ψ x))) :=
  rfl

/-- For a symmetric invertible Fisher matrix `I_mat` (`M = I_mat`),
$\mathrm{IF}(x)^T I_{\mathrm{mat}} \mathrm{IF}(x) = \Psi(x)^T I_{\mathrm{mat}}^{-1} \Psi(x)$. -/
theorem infoQuadForm_influenceVec_self {p : ℕ} {I_mat : Matrix (Fin p) (Fin p) ℝ}
    (hSymm : I_mat.IsSymm) (hDet : IsUnit I_mat.det)
    (Ψ : ℝ → EuclideanSpace ℝ (Fin p)) (x : ℝ) :
    infoQuadForm I_mat (influenceVec I_mat Ψ x) = infoQuadForm I_mat⁻¹ (Ψ x) := by
  rw [infoQuadForm_eq_inner, infoQuadForm_eq_inner, influenceVec_def,
    Matrix.inner_toEuclideanLin_toEuclideanLin]
  have hconj : (I_mat⁻¹)ᴴ = I_mat⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv, hSymm.eq]
  rw [hconj, mul_assoc, Matrix.mul_nonsing_inv _ hDet, mul_one]

/-- Every positive-definite real matrix `A` is coercive on `EuclideanSpace ℝ (Fin p)`: there exists
$c > 0$ such that $c \|v\|^2 \le v^T A v$ for all $v$. -/
theorem exists_pos_mul_norm_sq_le_infoQuadForm {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) :
    ∃ c > 0, ∀ v : EuclideanSpace ℝ (Fin p), c * ‖v‖ ^ 2 ≤ infoQuadForm A v := by
  by_cases hp : p = 0
  · subst hp
    refine ⟨1, one_pos, fun v ↦ ?_⟩
    have hv : v = 0 := Subsingleton.elim v 0
    rw [hv, norm_zero, infoQuadForm]
    simp
  · have : NeZero p := ⟨hp⟩
    let S : Set (EuclideanSpace ℝ (Fin p)) := Metric.sphere 0 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    have hcont : Continuous (infoQuadForm A) := by
      unfold infoQuadForm
      fun_prop
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hS_comp.exists_isMinOn hS_ne hcont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa [S] using hu₀_mem
    have hu₀_ne : u₀.ofLp ≠ 0 := by
      intro h0
      have hu0 : u₀ = 0 := WithLp.ofLp_injective 2 h0
      rw [hu0, norm_zero] at hu₀_norm
      exact zero_ne_one hu₀_norm
    have hc_pos : 0 < infoQuadForm A u₀ := by
      rw [infoQuadForm_eq_dotProduct]
      exact hA.dotProduct_mulVec_pos hu₀_ne
    refine ⟨infoQuadForm A u₀, hc_pos, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv
      simp [infoQuadForm]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : EuclideanSpace ℝ (Fin p) := ‖v‖⁻¹ • v
      have hu_mem : u ∈ S := by
        simp [S, u, norm_smul, inv_mul_cancel₀ hvn.ne']
      have hscale : infoQuadForm A u = (‖v‖ ^ 2)⁻¹ * infoQuadForm A v := by
        dsimp only [infoQuadForm, u]
        simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hle : infoQuadForm A u₀ ≤ (‖v‖ ^ 2)⁻¹ * infoQuadForm A v := by
        rw [← hscale]
        exact hu₀_min hu_mem
      have hvn2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hvn
      linarith [(le_inv_mul_iff₀ hvn2).mp hle]

/-- If the Fisher matrix `I_mat` is positive definite and some score coordinate
$x \mapsto |\Psi_j(x)|$ is unbounded on $\mathbb{R}$, then
`infoStandardizedSensitivity I_mat I_mat Ψ = ⊤`. -/
theorem infoStandardizedSensitivity_eq_top_of_posDef_of_unbounded_coord {p : ℕ}
    {I_mat : Matrix (Fin p) (Fin p) ℝ} {Ψ : ℝ → EuclideanSpace ℝ (Fin p)}
    (hPos : I_mat.PosDef)
    (hunb : ∃ j : Fin p, ¬ BddAbove (Set.range fun x ↦ |Ψ x j|)) :
    infoStandardizedSensitivity I_mat I_mat Ψ = ⊤ := by
  rcases hunb with ⟨j, hj⟩
  have hSymm : I_mat.IsSymm := Matrix.isHermitian_iff_isSymm.mp hPos.isHermitian
  have hDet : IsUnit I_mat.det := isUnit_iff_ne_zero.mpr hPos.det_pos.ne'
  obtain ⟨c, hc_pos, hcoer⟩ := exists_pos_mul_norm_sq_le_infoQuadForm hPos.inv
  have hsc_pos : 0 < √c := Real.sqrt_pos.mpr hc_pos
  by_contra hne
  have hlt : infoStandardizedSensitivity I_mat I_mat Ψ < ⊤ := lt_top_iff_ne_top.mpr hne
  let B : ℝ := (infoStandardizedSensitivity I_mat I_mat Ψ).toReal
  refine hj ⟨B / √c, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hle_enn : ENNReal.ofReal (Real.sqrt (infoQuadForm I_mat (influenceVec I_mat Ψ x))) ≤
      infoStandardizedSensitivity I_mat I_mat Ψ :=
    le_iSup (fun y : ℝ ↦
      ENNReal.ofReal (Real.sqrt (infoQuadForm I_mat (influenceVec I_mat Ψ y)))) x
  have hsqrt_le : Real.sqrt (infoQuadForm I_mat (influenceVec I_mat Ψ x)) ≤ B := by
    simpa [B, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using ENNReal.toReal_mono hlt.ne hle_enn
  have hquad_ge : c * ‖Ψ x‖ ^ 2 ≤ infoQuadForm I_mat (influenceVec I_mat Ψ x) := by
    rw [infoQuadForm_influenceVec_self hSymm hDet]
    exact hcoer (Ψ x)
  have hnorm_le : √c * |Ψ x j| ≤ B := by
    calc
      √c * |Ψ x j| = √c * ‖Ψ x j‖ := by rw [Real.norm_eq_abs]
      _ ≤ √c * ‖Ψ x‖ := mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (Ψ x) j) hsc_pos.le
      _ = √(c * ‖Ψ x‖ ^ 2) := by
          rw [Real.sqrt_mul hc_pos.le, Real.sqrt_sq (norm_nonneg _)]
      _ ≤ √(infoQuadForm I_mat (influenceVec I_mat Ψ x)) := Real.sqrt_le_sqrt hquad_ge
      _ ≤ B := hsqrt_le
  exact (le_div_iff₀' hsc_pos).mpr hnorm_le

/-- If every score coordinate $x \mapsto |\Psi_j(x)|$ is bounded above on $\mathbb{R}$, then
`infoStandardizedSensitivity M I_mat Ψ < ⊤` for all matrices `M` and `I_mat`. -/
theorem infoStandardizedSensitivity_lt_top_of_bddAbove_coords {p : ℕ}
    (M I_mat : Matrix (Fin p) (Fin p) ℝ) {Ψ : ℝ → EuclideanSpace ℝ (Fin p)}
    (hbdd : ∀ j : Fin p, BddAbove (Set.range fun x ↦ |Ψ x j|)) :
    infoStandardizedSensitivity M I_mat Ψ < ⊤ := by
  obtain ⟨B, hB⟩ := (grossErrorSensitivity_lt_top_iff_bddAbove M Ψ).mp
    (grossErrorSensitivity_lt_top_of_bddAbove_coords M hbdd)
  let B' : ℝ := max B 0
  let S_mat : ℝ := ∑ i : Fin p, ∑ j : Fin p, |I_mat i j|
  let U : ℝ := √(S_mat * B' ^ 2)
  rw [infoStandardizedSensitivity]
  refine lt_of_le_of_lt (iSup_le fun x ↦ ?_) (ENNReal.ofReal_lt_top (r := U))
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  have hv : ‖influenceVec M Ψ x‖ ≤ B' := (hB ⟨x, rfl⟩).trans (le_max_left B 0)
  calc
    infoQuadForm I_mat (influenceVec M Ψ x)
        ≤ |infoQuadForm I_mat (influenceVec M Ψ x)| := le_abs_self _
    _ ≤ ∑ i : Fin p, |∑ j : Fin p,
          influenceVec M Ψ x i * I_mat i j * influenceVec M Ψ x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin p, ∑ j : Fin p,
          |influenceVec M Ψ x i * I_mat i j * influenceVec M Ψ x j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin p, ∑ j : Fin p, |I_mat i j| * B' ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hi : |influenceVec M Ψ x i| ≤ B' := by
          rw [← Real.norm_eq_abs]
          exact (PiLp.norm_apply_le _ i).trans hv
        have hj : |influenceVec M Ψ x j| ≤ B' := by
          rw [← Real.norm_eq_abs]
          exact (PiLp.norm_apply_le _ j).trans hv
        rw [abs_mul, abs_mul]
        calc
          |influenceVec M Ψ x i| * |I_mat i j| * |influenceVec M Ψ x j|
              = |I_mat i j| * (|influenceVec M Ψ x i| * |influenceVec M Ψ x j|) := by ring
          _ ≤ |I_mat i j| * (B' * B') :=
              mul_le_mul_of_nonneg_left (mul_le_mul hi hj (abs_nonneg _) (le_max_right B 0))
                (abs_nonneg _)
          _ = |I_mat i j| * B' ^ 2 := by ring
    _ = S_mat * B' ^ 2 := by
        dsimp [S_mat]
        simp_rw [← Finset.sum_mul]

/-! ### Part 4: Redescending functions, Huber–Zhang–Li conditions, and breakdown points -/

/-- Positive half-line redescending condition: there exists a positive turning point $x_0 > 0$ such
that $\psi$ is nondecreasing on $(0, x_0]$ and nonincreasing on $(x_0, \infty)$. -/
def IsRedescendingOnPos (ψ : ℝ → ℝ) : Prop :=
  ∃ x₀ : ℝ, 0 < x₀ ∧ MonotoneOn ψ (Set.Ioc 0 x₀) ∧ AntitoneOn ψ (Set.Ioi x₀)

/-- Unfolding identity for `IsRedescendingOnPos`. -/
theorem isRedescendingOnPos_def (ψ : ℝ → ℝ) :
    IsRedescendingOnPos ψ =
      (∃ x₀ : ℝ, 0 < x₀ ∧ MonotoneOn ψ (Set.Ioc 0 x₀) ∧ AntitoneOn ψ (Set.Ioi x₀)) :=
  rfl

/-- Logical characterization of `IsRedescendingOnPos`. -/
@[simp, grind =]
theorem isRedescendingOnPos_iff {ψ : ℝ → ℝ} :
    IsRedescendingOnPos ψ ↔
      ∃ x₀ : ℝ, 0 < x₀ ∧ MonotoneOn ψ (Set.Ioc 0 x₀) ∧ AntitoneOn ψ (Set.Ioi x₀) :=
  Iff.rfl

/-- Huber–Zhang–Li sublinear coercive loss conditions: $\rho(0) = 0$, $\rho(x) \to +\infty$ as
$|x| \to \infty$, and $\rho(x) / |x| \to 0$ as $|x| \to \infty$. -/
def HasHuberZhangLiLoss (ρ : ℝ → ℝ) : Prop :=
  ρ 0 = 0 ∧ Tendsto ρ (Filter.cocompact ℝ) atTop ∧
    Tendsto (fun x ↦ ρ x / |x|) (Filter.cocompact ℝ) (𝓝 0)

/-- Unfolding identity for `HasHuberZhangLiLoss`. -/
theorem hasHuberZhangLiLoss_def (ρ : ℝ → ℝ) :
    HasHuberZhangLiLoss ρ =
      (ρ 0 = 0 ∧ Tendsto ρ (Filter.cocompact ℝ) atTop ∧
        Tendsto (fun x ↦ ρ x / |x|) (Filter.cocompact ℝ) (𝓝 0)) :=
  rfl

/-- Logical characterization of `HasHuberZhangLiLoss`. -/
@[simp, grind =]
theorem hasHuberZhangLiLoss_iff {ρ : ℝ → ℝ} :
    HasHuberZhangLiLoss ρ ↔
      ρ 0 = 0 ∧ Tendsto ρ (Filter.cocompact ℝ) atTop ∧
        Tendsto (fun x ↦ ρ x / |x|) (Filter.cocompact ℝ) (𝓝 0) :=
  Iff.rfl

/-- Equivalence of `HasHuberZhangLiLoss` with separate `atTop` ($x \to +\infty$) and `atBot`
($x \to -\infty$) limits on $\mathbb{R}$. -/
theorem hasHuberZhangLiLoss_iff_atTop_atBot {ρ : ℝ → ℝ} :
    HasHuberZhangLiLoss ρ ↔
      ρ 0 = 0 ∧ Tendsto ρ atTop atTop ∧ Tendsto ρ atBot atTop ∧
        Tendsto (fun x ↦ ρ x / |x|) atTop (𝓝 0) ∧
        Tendsto (fun x ↦ ρ x / |x|) atBot (𝓝 0) := by
  have hcc : cocompact ℝ = atBot ⊔ atTop := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · intro U hU
      obtain ⟨hUbot, hUtop⟩ := Filter.mem_sup.mp hU
      obtain ⟨a, ha⟩ := Filter.mem_atBot_sets.mp hUbot
      obtain ⟨b, hb⟩ := Filter.mem_atTop_sets.mp hUtop
      refine Filter.mem_of_superset
        (isCompact_Icc (a := min a b) (b := max a b)).compl_mem_cocompact ?_
      intro x hx
      rcases lt_or_ge x (min a b) with hlt | hge
      · exact ha x (hlt.le.trans (min_le_left a b))
      · have hgt : max a b < x := by
          by_contra hle
          exact hx ⟨hge, not_lt.mp hle⟩
        exact hb x ((le_max_right a b).trans hgt.le)
    · intro U hU
      obtain ⟨s, hs, hsub⟩ := Filter.mem_cocompact.mp hU
      obtain ⟨m, hm⟩ := hs.bddBelow
      exact Filter.mem_atBot_sets.mpr ⟨m - 1, fun x hx ↦ hsub fun hxs ↦ by linarith [hm hxs]⟩
    · intro U hU
      obtain ⟨s, hs, hsub⟩ := Filter.mem_cocompact.mp hU
      obtain ⟨M, hM⟩ := hs.bddAbove
      exact Filter.mem_atTop_sets.mpr ⟨M + 1, fun x hx ↦ hsub fun hxs ↦ by linarith [hM hxs]⟩
  rw [hasHuberZhangLiLoss_iff, hcc, tendsto_sup, tendsto_sup]
  tauto

/-- Finite-sample location $M$-estimator objective $\sum_{i=1}^n \rho(x_i - \theta)$. -/
def sampleLocationLoss (ρ : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) (θ : ℝ) : ℝ :=
  ∑ i : Fin n, ρ (x i - θ)

/-- Unfolding identity for `sampleLocationLoss`. -/
theorem sampleLocationLoss_def (ρ : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) (θ : ℝ) :
    sampleLocationLoss ρ x θ = ∑ i : Fin n, ρ (x i - θ) :=
  rfl

/-- Pointwise evaluation of `sampleLocationLoss`. -/
@[simp, grind =]
theorem sampleLocationLoss_apply (ρ : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) (θ : ℝ) :
    sampleLocationLoss ρ x θ = ∑ i : Fin n, ρ (x i - θ) :=
  rfl

/-- Donoho–Huber replacement neighborhood: `x'` differs from `x` in at most `m` sample
coordinates. -/
def CorruptAtMost {n : ℕ} (m : ℕ) (x x' : Fin n → ℝ) : Prop :=
  (Finset.univ.filter fun i ↦ x' i ≠ x i).card ≤ m

/-- Unfolding identity for `CorruptAtMost`. -/
theorem corruptAtMost_def {n : ℕ} (m : ℕ) (x x' : Fin n → ℝ) :
    CorruptAtMost m x x' = ((Finset.univ.filter fun i ↦ x' i ≠ x i).card ≤ m) :=
  rfl

/-- Logical characterization of `CorruptAtMost`. -/
@[simp, grind =]
theorem corruptAtMost_iff {n : ℕ} {m : ℕ} {x x' : Fin n → ℝ} :
    CorruptAtMost m x x' ↔ (Finset.univ.filter fun i ↦ x' i ≠ x i).card ≤ m :=
  Iff.rfl

/-- Every sample differs from itself in $0 \le m$ coordinates. -/
theorem corruptAtMost_refl {n : ℕ} (m : ℕ) (x : Fin n → ℝ) : CorruptAtMost m x x := by
  simp [CorruptAtMost]

/-- Monotonicity of `CorruptAtMost` in the replacement budget `m`. -/
theorem CorruptAtMost.mono {n m₁ m₂ : ℕ} {x x' : Fin n → ℝ}
    (h : CorruptAtMost m₁ x x') (hm : m₁ ≤ m₂) : CorruptAtMost m₂ x x' :=
  h.trans hm

/-- Finite-sample location $M$-estimator breakdown at replacement count `m`: for every bound
$R \ge 0$, some sample `x'` corrupting at most `m` observations of `x` admits a global minimizer
$\hat{\theta}$ of `sampleLocationLoss ρ x'` with $|\hat{\theta}| > R$. -/
def LocationMBreaksAt (ρ : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) (m : ℕ) : Prop :=
  ∀ R : ℝ, 0 ≤ R →
    ∃ x' : Fin n → ℝ, CorruptAtMost m x x' ∧
      ∃ θ_hat : ℝ, IsMinOn (sampleLocationLoss ρ x') Set.univ θ_hat ∧ R < |θ_hat|

/-- Unfolding identity for `LocationMBreaksAt`. -/
theorem locationMBreaksAt_def (ρ : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) (m : ℕ) :
    LocationMBreaksAt ρ x m =
      (∀ R : ℝ, 0 ≤ R →
        ∃ x' : Fin n → ℝ, CorruptAtMost m x x' ∧
          ∃ θ_hat : ℝ, IsMinOn (sampleLocationLoss ρ x') Set.univ θ_hat ∧ R < |θ_hat|) :=
  rfl

/-- Logical characterization of `LocationMBreaksAt`. -/
theorem locationMBreaksAt_iff {ρ : ℝ → ℝ} {n : ℕ} {x : Fin n → ℝ} {m : ℕ} :
    LocationMBreaksAt ρ x m ↔
      ∀ R : ℝ, 0 ≤ R →
        ∃ x' : Fin n → ℝ, CorruptAtMost m x x' ∧
          ∃ θ_hat : ℝ, IsMinOn (sampleLocationLoss ρ x') Set.univ θ_hat ∧ R < |θ_hat| :=
  Iff.rfl

/-- Monotonicity of `LocationMBreaksAt` in the replacement budget `m`. -/
theorem LocationMBreaksAt.mono {ρ : ℝ → ℝ} {n m₁ m₂ : ℕ} {x : Fin n → ℝ}
    (h : LocationMBreaksAt ρ x m₁) (hm : m₁ ≤ m₂) : LocationMBreaksAt ρ x m₂ :=
  fun R hR ↦ by
    obtain ⟨x', hx', θ_hat, hmin, hgt⟩ := h R hR
    exact ⟨x', hx'.mono hm, θ_hat, hmin, hgt⟩

/-- Minimum replacement count $m^*(x) = \inf\{m \in \mathbb{N} \mid \mathrm{LocationMBreaksAt}\;\rho
\;x\;m\}$ causing breakdown. -/
def sampleBreakdownCount (ρ : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) : ℕ :=
  sInf {m : ℕ | LocationMBreaksAt ρ x m}

/-- Unfolding identity for `sampleBreakdownCount`. -/
theorem sampleBreakdownCount_def (ρ : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) :
    sampleBreakdownCount ρ x = sInf {m : ℕ | LocationMBreaksAt ρ x m} :=
  rfl

/-- Donoho–Huber finite-sample replacement breakdown point $\varepsilon^*(x) = m^*(x) / n$. -/
def sampleBreakdownPoint (ρ : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (sampleBreakdownCount ρ x : ℝ) / (n : ℝ)

/-- Unfolding identity for `sampleBreakdownPoint`. -/
theorem sampleBreakdownPoint_def (ρ : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) :
    sampleBreakdownPoint ρ x = (sampleBreakdownCount ρ x : ℝ) / (n : ℝ) :=
  rfl

/-- Exact threshold characterization of `sampleBreakdownCount`: if breakdown occurs at `k` and does
not occur below `k`, then `sampleBreakdownCount ρ x = k`. -/
theorem sampleBreakdownCount_eq_of_not_breaks_of_breaks {ρ : ℝ → ℝ} {n k : ℕ} {x : Fin n → ℝ}
    (hnot : ∀ m < k, ¬ LocationMBreaksAt ρ x m) (hbreaks : LocationMBreaksAt ρ x k) :
    sampleBreakdownCount ρ x = k := by
  rw [sampleBreakdownCount]
  refine le_antisymm (Nat.sInf_le hbreaks) ?_
  by_contra hlt
  push Not at hlt
  have hmem : sInf {m : ℕ | LocationMBreaksAt ρ x m} ∈ {m : ℕ | LocationMBreaksAt ρ x m} :=
    Nat.sInf_mem ⟨k, hbreaks⟩
  exact hnot _ hlt hmem

/-- **Existence of global location $M$-estimator minimizers**: for any nonempty sample ($n > 0$) and
any continuous nonnegative coercive loss $\rho$ ($\rho(u) \to +\infty$ as $u \to \pm\infty$),
`sampleLocationLoss ρ x'` attains a global minimum on $\mathbb{R}$. -/
theorem exists_isMinOn_sampleLocationLoss {ρ : ℝ → ℝ} {n : ℕ} (hn : 0 < n)
    (hcont : Continuous ρ) (htop : Tendsto ρ atTop atTop) (hbot : Tendsto ρ atBot atTop)
    (hnn : ∀ u, 0 ≤ ρ u) (x' : Fin n → ℝ) :
    ∃ θ_hat : ℝ, IsMinOn (sampleLocationLoss ρ x') Set.univ θ_hat := by
  let i₀ : Fin n := ⟨0, hn⟩
  let M₀ : ℝ := sampleLocationLoss ρ x' 0
  obtain ⟨A, hA⟩ := (tendsto_atTop.mp htop (M₀ + 1)).exists_forall_of_atTop
  obtain ⟨B, hB⟩ := (tendsto_atTop.mp hbot (M₀ + 1)).exists_forall_of_atBot
  let K : ℝ := |x' i₀| + max (max A (-B)) 0
  have hK_nonneg : 0 ≤ K := add_nonneg (abs_nonneg _) (le_max_right _ 0)
  have hcont_loss : Continuous (sampleLocationLoss ρ x') := by
    unfold sampleLocationLoss
    fun_prop
  obtain ⟨θ_hat, hθ_mem, hθ_min_Icc⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, by linarith, by linarith⟩ : (Set.Icc (-K) K).Nonempty) hcont_loss.continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-K) K := ⟨by linarith, by linarith⟩
  have hle_M0 : sampleLocationLoss ρ x' θ_hat ≤ M₀ := hθ_min_Icc h0_mem
  refine ⟨θ_hat, fun θ _ ↦ ?_⟩
  by_cases hθ_in : |θ| ≤ K
  · exact hθ_min_Icc (abs_le.mp hθ_in)
  · push Not at hθ_in
    have hsingle : ρ (x' i₀ - θ) ≤ sampleLocationLoss ρ x' θ :=
      Finset.single_le_sum (fun i _ ↦ hnn (x' i - θ)) (Finset.mem_univ i₀)
    have hbig : M₀ + 1 ≤ ρ (x' i₀ - θ) := by
      rcases lt_or_gt_of_ne (by
        intro h0; rw [h0, abs_zero] at hθ_in; linarith : θ ≠ 0) with hneg | hpos
      · rw [abs_of_neg hneg] at hθ_in
        have hu_ge : A ≤ x' i₀ - θ := by
          have h1 : max A (-B) ≤ max (max A (-B)) 0 := le_max_left _ 0
          have h2 : A ≤ max A (-B) := le_max_left A (-B)
          have h3 : -|x' i₀| ≤ x' i₀ := neg_abs_le (x' i₀)
          dsimp [K] at hθ_in
          linarith
        exact hA (x' i₀ - θ) hu_ge
      · rw [abs_of_pos hpos] at hθ_in
        have hu_le : x' i₀ - θ ≤ B := by
          have h1 : max A (-B) ≤ max (max A (-B)) 0 := le_max_left _ 0
          have h2 : -B ≤ max A (-B) := le_max_right A (-B)
          have h3 : x' i₀ ≤ |x' i₀| := le_abs_self (x' i₀)
          dsimp [K] at hθ_in
          linarith
        exact hB (x' i₀ - θ) hu_le
    calc
      sampleLocationLoss ρ x' θ_hat ≤ M₀ := hle_M0
      _ ≤ M₀ + 1 := by linarith
      _ ≤ ρ (x' i₀ - θ) := hbig
      _ ≤ sampleLocationLoss ρ x' θ := hsingle

/-- **Uniform coercive non-breakdown criterion**: if there exists $R \ge 0$ such that for every
`m`-corrupted sample `x'` and every $|\theta| > R$,
`sampleLocationLoss ρ x' 0 < sampleLocationLoss ρ x' θ`, then `¬ LocationMBreaksAt ρ x m`. -/
theorem not_locationMBreaksAt_of_uniform_coercive {ρ : ℝ → ℝ} {n m : ℕ} {x : Fin n → ℝ}
    (hcoer : ∃ R : ℝ, 0 ≤ R ∧
      ∀ x' : Fin n → ℝ, CorruptAtMost m x x' →
        ∀ θ : ℝ, R < |θ| → sampleLocationLoss ρ x' 0 < sampleLocationLoss ρ x' θ) :
    ¬ LocationMBreaksAt ρ x m := by
  rcases hcoer with ⟨R, hR, hstrict⟩
  intro hbr
  obtain ⟨x', hx', θ_hat, hmin, hgt⟩ := hbr R hR
  have hle : sampleLocationLoss ρ x' θ_hat ≤ sampleLocationLoss ρ x' 0 :=
    hmin (Set.mem_univ 0)
  exact (hstrict x' hx' θ_hat hgt).not_ge hle

/-- **Witness-below-compact-interval breakdown criterion**: under the hypotheses of
`exists_isMinOn_sampleLocationLoss`, if for every $R \ge 0$ there exist an `m`-corrupted sample `x'`
and a candidate location $\theta_*$ whose objective is strictly smaller than every
$\theta \in [-R, R]$, then `LocationMBreaksAt ρ x m`. -/
theorem locationMBreaksAt_of_witness_lt_inf_Icc {ρ : ℝ → ℝ} {n m : ℕ} {x : Fin n → ℝ}
    (hn : 0 < n) (hcont : Continuous ρ) (hnn : ∀ u, 0 ≤ ρ u)
    (htop : Tendsto ρ atTop atTop) (hbot : Tendsto ρ atBot atTop)
    (hwit : ∀ R : ℝ, 0 ≤ R →
      ∃ x' : Fin n → ℝ, CorruptAtMost m x x' ∧
        ∃ θ_star : ℝ, ∀ θ ∈ Set.Icc (-R) R,
          sampleLocationLoss ρ x' θ_star < sampleLocationLoss ρ x' θ) :
    LocationMBreaksAt ρ x m := by
  intro R hR
  obtain ⟨x', hx', θ_star, hstar⟩ := hwit R hR
  obtain ⟨θ_hat, hmin⟩ := exists_isMinOn_sampleLocationLoss hn hcont htop hbot hnn x'
  refine ⟨x', hx', θ_hat, hmin, ?_⟩
  by_contra hle
  push Not at hle
  have hlt := hstar θ_hat (abs_le.mp hle)
  exact hlt.not_ge (hmin (Set.mem_univ θ_star))

end Papers.arxiv_1707_05857
