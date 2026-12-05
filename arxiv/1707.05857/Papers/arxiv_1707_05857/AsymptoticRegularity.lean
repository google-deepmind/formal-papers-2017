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

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Statistics.Asymptotic.HajekConvolution.Efficiency
public import PaperLib.Statistics.Asymptotic.MEstimator
public import PaperLib.Statistics.Asymptotic.PerturbedZero
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Multivariate Maximum Likelihood Asymptotics and Chanda–Lehmann–Casella Regularity

This module formalizes the general multivariate maximum likelihood asymptotic theory in Lean with
standard axioms for simultaneous parameter estimation in parametric density families
`f : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ` with respect to a reference measure `μ`:

1. **Parametric laws, partial derivatives, scores, Hessians, and Fisher information**:
   `paramMeasure`, `coordBasis`, `partialDeriv₁`, `partialDeriv₂`, `partialDeriv₃`, `logLikScore`,
   `sampleScore`, `logLikHessian`, `fisherInfoMatrix`, and the piecewise hyperplane-split Lipschitz
   bridge `norm_sub_le_of_piecewise_linear_split` for asymmetric two-piece families.
2. **Chanda–Lehmann–Casella regularity and seam-regular generalization**:
   `IsChandaRegularFamily` captures the seven classical three-times-differentiable regularity
   conditions, while `IsSeamRegularFamily` generalizes them to globally $C^1$ log-densities that
   are $C^3$ away from a measure-zero parameter seam and locally Lipschitz across the seam (covering
   both classical $C^3$ families via `IsChandaRegularFamily.toIsSeamRegularFamily` and epsilon-skew
   families at arbitrary skewness $\varepsilon \in (-1, 1)$).
3. **Existence, consistency, multivariate and coordinatewise asymptotic normality, and Cramér–Rao /
   Hájek–Le Cam asymptotic efficiency**:
   `cramerRao_coord_variance_lower_bound`,
   `exists_consistent_normal_efficient_mle_of_seamRegular`, and
   `exists_consistent_normal_efficient_mle_of_chandaRegular` construct a genuinely measurable
   estimator sequence `τ_hat` via Fisher-scoring contractions that solves the exact log-likelihood
   equations with probability tending to `1` (and eventually almost surely), is strongly and
   coordinatewise weakly consistent, satisfies Bahadur efficient-influence-function asymptotic
   linearity, converges in distribution at rate `√n` to `N(0, I(τ₀)⁻¹)`, and achieves the optimal
   Cramér–Rao / Hájek–Le Cam coordinatewise asymptotic variance `(I(τ₀)⁻¹) j j`.
4. **Sharpness of positive-definite Fisher information and active Gaussian witness**:
   `counterexample_chanda_zero_det_fisher` exhibits a genuine smooth identifiable family satisfying
   all literal conditions with `det(I(τ₀)) = 0 < ∞` whose Fisher matrix is non-invertible and whose
   unique global maximum likelihood estimator diverges at rate `√n`, while
   `exists_chandaRegular_gaussian_location_mle_witness` instantiates the full theorem on a
   non-degenerate Gaussian location family.

## Main declarations

* `Papers.arxiv_1707_05857.paramMeasure`, `Papers.arxiv_1707_05857.logLikScore`,
  `Papers.arxiv_1707_05857.sampleScore`, `Papers.arxiv_1707_05857.logLikHessian`,
  `Papers.arxiv_1707_05857.fisherInfoMatrix`
* `Papers.arxiv_1707_05857.norm_sub_le_of_piecewise_linear_split`
* `Papers.arxiv_1707_05857.IsChandaRegularFamily`,
  `Papers.arxiv_1707_05857.IsSeamRegularFamily`,
  `Papers.arxiv_1707_05857.IsChandaRegularFamily.toIsSeamRegularFamily`
* `Papers.arxiv_1707_05857.cramerRao_coord_variance_lower_bound`,
  `Papers.arxiv_1707_05857.exists_consistent_normal_efficient_mle_of_seamRegular`,
  `Papers.arxiv_1707_05857.exists_consistent_normal_efficient_mle_of_chandaRegular`,
  `Papers.arxiv_1707_05857.tendstoInDistribution_mle_of_hasLaw`
* `Papers.arxiv_1707_05857.cubicGaussianDensity`,
  `Papers.arxiv_1707_05857.counterexample_chanda_zero_det_fisher`,
  `Papers.arxiv_1707_05857.exists_chandaRegular_gaussian_location_mle_witness`

## Source correspondence

Corresponds to Section 4 (lines 393–419) of `MCOA3.tex`
(`arXiv:1707.05857v1`):
* Conditions `(i)`–`(vii)` (lines 398–408): `IsChandaRegularFamily` (and its seam-regular extension
  `IsSeamRegularFamily` for Section 4.1–4.2 epsilon-skew models).
* Theorem 4.1 (`\label{LehmannCasellatheorem5.1p463}`, lines 410–418):
  `exists_consistent_normal_efficient_mle_of_chandaRegular` and
  `exists_consistent_normal_efficient_mle_of_seamRegular`.

## Formalization notes

In Section 4 of `arXiv:1707.05857v1` (line 404), regularity condition `(vi)` is written only as
finiteness $\det(I(\boldsymbol{\tau})) < \infty$, omitting strict positivity / positive definiteness
of $I(\boldsymbol{\tau}_0)$ (required in Chanda 1954, Condition 3, p. 57, and Lehmann–Casella 1998,
Theorem 6.5.1, p. 463, so that $[I(\boldsymbol{\tau}_0)]^{-1}$ exists and is positive definite).
`counterexample_chanda_zero_det_fisher` shows on the smooth identifiable family
$f(x; \tau) = \phi(x - \tau^3)$ at $\tau_0 = 0$ that conditions `(i)`–`(vii)` hold with
$\det(I(0)) = 0 < \infty$, yet $I(0) = 0$ has no inverse and the unique global maximum likelihood
estimator $\hat{\tau}_n = \bar{X}_n^{1/3}$ diverges in probability at rate $\sqrt{n}$. Adding
`(fisherInfoMatrix f μ τ₀).PosDef` yields the sharp repaired theorem
`exists_consistent_normal_efficient_mle_of_chandaRegular`.
-/

@[expose] public section

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_1707_05857

/-! ### 1. Parametric Laws, Partial Derivatives, Scores, Hessians, and Fisher Information -/

section BasicDefinitions

/-- Probability measure `μ.withDensity (fun x ↦ ENNReal.ofReal (f τ x))` induced by a parametric
density `f τ` with respect to a reference measure `μ`. -/
noncomputable def paramMeasure {𝒳 Θ : Type*} [MeasurableSpace 𝒳] (f : Θ → 𝒳 → ℝ)
    (μ : Measure 𝒳) (τ : Θ) : Measure 𝒳 :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (f τ x))

/-- Unfolding lemma for `paramMeasure`. -/
theorem paramMeasure_def {𝒳 Θ : Type*} [MeasurableSpace 𝒳] (f : Θ → 𝒳 → ℝ)
    (μ : Measure 𝒳) (τ : Θ) :
    paramMeasure f μ τ = μ.withDensity (fun x ↦ ENNReal.ofReal (f τ x)) :=
  rfl

/-- Measurable-set evaluation of `paramMeasure`. -/
@[simp, grind =]
theorem paramMeasure_apply {𝒳 Θ : Type*} [MeasurableSpace 𝒳] (f : Θ → 𝒳 → ℝ)
    (μ : Measure 𝒳) (τ : Θ) {s : Set 𝒳} (hs : MeasurableSet s) :
    paramMeasure f μ τ s = ∫⁻ x in s, ENNReal.ofReal (f τ x) ∂μ :=
  withDensity_apply _ hs

/-- If `f τ` is nonnegative everywhere, integrable with respect to `μ`, and integrates to `1`, then
`paramMeasure f μ τ` is a probability measure. -/
theorem isProbabilityMeasure_paramMeasure {𝒳 Θ : Type*} [MeasurableSpace 𝒳] {f : Θ → 𝒳 → ℝ}
    {μ : Measure 𝒳} {τ : Θ} (hnn : ∀ x, 0 ≤ f τ x) (hint : Integrable (f τ) μ)
    (hone : ∫ x, f τ x ∂μ = 1) : IsProbabilityMeasure (paramMeasure f μ τ) :=
  isProbabilityMeasure_withDensity_of_integral_eq_one (ae_of_all μ hnn) hint hone

/-- The `j`-th standard Euclidean basis vector `EuclideanSpace.single j 1` in
`EuclideanSpace ℝ (Fin p)`. -/
noncomputable def coordBasis {p : ℕ} (j : Fin p) : EuclideanSpace ℝ (Fin p) :=
  EuclideanSpace.single j 1

/-- Unfolding lemma for `coordBasis`. -/
theorem coordBasis_def {p : ℕ} (j : Fin p) :
    coordBasis j = EuclideanSpace.single j (1 : ℝ) :=
  rfl

/-- Coordinate evaluation of `coordBasis`. -/
@[simp, grind =]
theorem coordBasis_apply {p : ℕ} (j k : Fin p) :
    coordBasis j k = if k = j then (1 : ℝ) else 0 := by
  simp [coordBasis, EuclideanSpace.single]

/-- First partial derivative `∂g/∂τ_j` of `g : EuclideanSpace ℝ (Fin p) → ℝ` at `τ`. -/
noncomputable def partialDeriv₁ {p : ℕ} (g : EuclideanSpace ℝ (Fin p) → ℝ) (j : Fin p)
    (τ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  fderiv ℝ g τ (coordBasis j)

/-- Unfolding lemma for `partialDeriv₁`. -/
theorem partialDeriv₁_def {p : ℕ} (g : EuclideanSpace ℝ (Fin p) → ℝ) (j : Fin p) :
    partialDeriv₁ g j = fun τ ↦ fderiv ℝ g τ (coordBasis j) :=
  rfl

@[simp, grind =]
theorem partialDeriv₁_apply {p : ℕ} (g : EuclideanSpace ℝ (Fin p) → ℝ) (j : Fin p)
    (τ : EuclideanSpace ℝ (Fin p)) :
    partialDeriv₁ g j τ = fderiv ℝ g τ (coordBasis j) :=
  rfl

/-- Second partial derivative `∂²g/(∂τ_k ∂τ_j)` of `g : EuclideanSpace ℝ (Fin p) → ℝ` at `τ`. -/
noncomputable def partialDeriv₂ {p : ℕ} (g : EuclideanSpace ℝ (Fin p) → ℝ) (j k : Fin p)
    (τ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  fderiv ℝ (partialDeriv₁ g j) τ (coordBasis k)

/-- Unfolding lemma for `partialDeriv₂`. -/
theorem partialDeriv₂_def {p : ℕ} (g : EuclideanSpace ℝ (Fin p) → ℝ) (j k : Fin p) :
    partialDeriv₂ g j k = fun τ ↦ fderiv ℝ (partialDeriv₁ g j) τ (coordBasis k) :=
  rfl

@[simp, grind =]
theorem partialDeriv₂_apply {p : ℕ} (g : EuclideanSpace ℝ (Fin p) → ℝ) (j k : Fin p)
    (τ : EuclideanSpace ℝ (Fin p)) :
    partialDeriv₂ g j k τ = fderiv ℝ (partialDeriv₁ g j) τ (coordBasis k) :=
  rfl

/-- Third partial derivative `∂³g/(∂τ_l ∂τ_k ∂τ_j)` of `g : EuclideanSpace ℝ (Fin p) → ℝ` at `τ`. -/
noncomputable def partialDeriv₃ {p : ℕ} (g : EuclideanSpace ℝ (Fin p) → ℝ) (j k l : Fin p)
    (τ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  fderiv ℝ (partialDeriv₂ g j k) τ (coordBasis l)

/-- Unfolding lemma for `partialDeriv₃`. -/
theorem partialDeriv₃_def {p : ℕ} (g : EuclideanSpace ℝ (Fin p) → ℝ) (j k l : Fin p) :
    partialDeriv₃ g j k l = fun τ ↦ fderiv ℝ (partialDeriv₂ g j k) τ (coordBasis l) :=
  rfl

@[simp, grind =]
theorem partialDeriv₃_apply {p : ℕ} (g : EuclideanSpace ℝ (Fin p) → ℝ) (j k l : Fin p)
    (τ : EuclideanSpace ℝ (Fin p)) :
    partialDeriv₃ g j k l τ = fderiv ℝ (partialDeriv₂ g j k) τ (coordBasis l) :=
  rfl

/-- Single-observation log-likelihood score vector `∇_τ log f(x; τ)` in
`EuclideanSpace ℝ (Fin p)`. -/
noncomputable def logLikScore {𝒳 : Type*} {p : ℕ}
    (f : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ) (τ : EuclideanSpace ℝ (Fin p)) (x : 𝒳) :
    EuclideanSpace ℝ (Fin p) :=
  toLp 2 fun j ↦ partialDeriv₁ (fun τ' ↦ Real.log (f τ' x)) j τ

/-- Unfolding lemma for `logLikScore`. -/
theorem logLikScore_def {𝒳 : Type*} {p : ℕ}
    (f : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ) (τ : EuclideanSpace ℝ (Fin p)) (x : 𝒳) :
    logLikScore f τ x = toLp 2 fun j ↦ partialDeriv₁ (fun τ' ↦ Real.log (f τ' x)) j τ :=
  rfl

@[simp, grind =]
theorem logLikScore_apply {𝒳 : Type*} {p : ℕ}
    (f : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ) (τ : EuclideanSpace ℝ (Fin p)) (x : 𝒳) (j : Fin p) :
    logLikScore f τ x j = partialDeriv₁ (fun τ' ↦ Real.log (f τ' x)) j τ :=
  rfl

/-- Empirical sample-averaged log-likelihood score `n⁻¹ • ∑ i < n, logLikScore f τ (X i ω_p)`. -/
noncomputable def sampleScore {𝒳 Ω_prob : Type*} {p : ℕ}
    (f : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ) (X : ℕ → Ω_prob → 𝒳) (n : ℕ) (ω_p : Ω_prob)
    (τ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, logLikScore f τ (X i ω_p)

/-- Unfolding lemma for `sampleScore`. -/
theorem sampleScore_def {𝒳 Ω_prob : Type*} {p : ℕ}
    (f : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ) (X : ℕ → Ω_prob → 𝒳) (n : ℕ) (ω_p : Ω_prob)
    (τ : EuclideanSpace ℝ (Fin p)) :
    sampleScore f X n ω_p τ = (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, logLikScore f τ (X i ω_p) :=
  rfl

@[simp, grind =]
theorem sampleScore_zero {𝒳 Ω_prob : Type*} {p : ℕ}
    (f : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ) (X : ℕ → Ω_prob → 𝒳) (ω_p : Ω_prob)
    (τ : EuclideanSpace ℝ (Fin p)) :
    sampleScore f X 0 ω_p τ = 0 := by
  simp [sampleScore_def]

/-- For positive sample size `n ≠ 0`, `sampleScore f X n ω_p τ = 0` is equivalent to the exact
log-likelihood score equation `∑ i ∈ Finset.range n, logLikScore f τ (X i ω_p) = 0`. -/
@[simp, grind =]
theorem sampleScore_eq_zero_iff {𝒳 Ω_prob : Type*} {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ} {X : ℕ → Ω_prob → 𝒳} {n : ℕ} (hn : n ≠ 0)
    {ω_p : Ω_prob} {τ : EuclideanSpace ℝ (Fin p)} :
    sampleScore f X n ω_p τ = 0 ↔ ∑ i ∈ Finset.range n, logLikScore f τ (X i ω_p) = 0 := by
  rw [sampleScore_def, smul_eq_zero]
  simp [Nat.cast_ne_zero.mpr hn]

/-- Single-observation log-likelihood Hessian matrix `(∂²/(∂τ_k ∂τ_j) log f(x; τ))_{j, k}`. -/
noncomputable def logLikHessian {𝒳 : Type*} {p : ℕ}
    (f : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ) (τ : EuclideanSpace ℝ (Fin p)) (x : 𝒳) :
    Matrix (Fin p) (Fin p) ℝ :=
  fun j k ↦ partialDeriv₂ (fun τ' ↦ Real.log (f τ' x)) j k τ

/-- Unfolding lemma for `logLikHessian`. -/
theorem logLikHessian_def {𝒳 : Type*} {p : ℕ}
    (f : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ) (τ : EuclideanSpace ℝ (Fin p)) (x : 𝒳) :
    logLikHessian f τ x = fun j k ↦ partialDeriv₂ (fun τ' ↦ Real.log (f τ' x)) j k τ :=
  rfl

@[simp, grind =]
theorem logLikHessian_apply {𝒳 : Type*} {p : ℕ}
    (f : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ) (τ : EuclideanSpace ℝ (Fin p)) (x : 𝒳)
    (j k : Fin p) :
    logLikHessian f τ x j k = partialDeriv₂ (fun τ' ↦ Real.log (f τ' x)) j k τ :=
  rfl

/-- Fisher information matrix `I(τ)` with `(j, k)` entry `E_τ[-∂²/(∂τ_k ∂τ_j) log f(X; τ)]` under
`paramMeasure f μ τ`. -/
noncomputable def fisherInfoMatrix {𝒳 : Type*} [MeasurableSpace 𝒳] {p : ℕ}
    (f : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ) (μ : Measure 𝒳) (τ : EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ :=
  fun j k ↦ ∫ x, -logLikHessian f τ x j k ∂(paramMeasure f μ τ)

/-- Unfolding lemma for `fisherInfoMatrix`. -/
theorem fisherInfoMatrix_def {𝒳 : Type*} [MeasurableSpace 𝒳] {p : ℕ}
    (f : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ) (μ : Measure 𝒳) (τ : EuclideanSpace ℝ (Fin p)) :
    fisherInfoMatrix f μ τ =
      fun j k ↦ ∫ x, -logLikHessian f τ x j k ∂(paramMeasure f μ τ) :=
  rfl

@[simp, grind =]
theorem fisherInfoMatrix_apply {𝒳 : Type*} [MeasurableSpace 𝒳] {p : ℕ}
    (f : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ) (μ : Measure 𝒳) (τ : EuclideanSpace ℝ (Fin p))
    (j k : Fin p) :
    fisherInfoMatrix f μ τ j k = ∫ x, -logLikHessian f τ x j k ∂(paramMeasure f μ τ) :=
  rfl

/-- **Piecewise hyperplane-split Lipschitz bridge**: on a convex set `B ⊆ E`, if `g : E → F` agrees
with an `L`-Lipschitz map `g_le` on `{τ ∈ B | l τ ≤ c}` and with an `L`-Lipschitz map `g_ge` on
`{τ ∈ B | c ≤ l τ}` for a linear functional `l : E →ₗ[ℝ] ℝ` (hence matching on `{l = c}`), then `g`
is `L`-Lipschitz on all of `B`. -/
theorem norm_sub_le_of_piecewise_linear_split {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    {B : Set E} (hB : Convex ℝ B) (l : E →ₗ[ℝ] ℝ) (c L : ℝ) (g g_le g_ge : E → F)
    (hle_eq : ∀ τ ∈ B, l τ ≤ c → g τ = g_le τ)
    (hge_eq : ∀ τ ∈ B, c ≤ l τ → g τ = g_ge τ)
    (hle_lip : ∀ τ₁ ∈ B, ∀ τ₂ ∈ B, l τ₁ ≤ c → l τ₂ ≤ c → ‖g_le τ₁ - g_le τ₂‖ ≤ L * ‖τ₁ - τ₂‖)
    (hge_lip : ∀ τ₁ ∈ B, ∀ τ₂ ∈ B, c ≤ l τ₁ → c ≤ l τ₂ → ‖g_ge τ₁ - g_ge τ₂‖ ≤ L * ‖τ₁ - τ₂‖) :
    ∀ τ₁ ∈ B, ∀ τ₂ ∈ B, ‖g τ₁ - g τ₂‖ ≤ L * ‖τ₁ - τ₂‖ := by
  have hcross : ∀ τ₁ ∈ B, ∀ τ₂ ∈ B, l τ₁ < c → c < l τ₂ → ‖g τ₁ - g τ₂‖ ≤ L * ‖τ₁ - τ₂‖ := by
    intro τ₁ hτ₁ τ₂ hτ₂ h₁ h₂
    have hden : 0 < l τ₂ - l τ₁ := sub_pos.mpr (h₁.trans h₂)
    let t : ℝ := (c - l τ₁) / (l τ₂ - l τ₁)
    have ht_nonneg : 0 ≤ t := div_nonneg (sub_nonneg.mpr h₁.le) hden.le
    have h1t_nonneg : 0 ≤ 1 - t := by
      have hsub : 1 - t = (l τ₂ - c) / (l τ₂ - l τ₁) := by dsimp [t]; field_simp [hden.ne']; ring
      rw [hsub]; exact div_nonneg (sub_nonneg.mpr h₂.le) hden.le
    let τ_m : E := (1 - t) • τ₁ + t • τ₂
    have hτ_m_mem : τ_m ∈ B := hB hτ₁ hτ₂ h1t_nonneg ht_nonneg (sub_add_cancel 1 t)
    have hl_m : l τ_m = c := by
      simp only [τ_m, map_add, map_smul, smul_eq_mul]
      dsimp [t]; field_simp [hden.ne']; ring
    have hd₁ : τ₁ - τ_m = t • (τ₁ - τ₂) := by dsimp [τ_m]; module
    have hd₂ : τ_m - τ₂ = (1 - t) • (τ₁ - τ₂) := by dsimp [τ_m]; module
    have hseg₁ : g τ₁ - g τ_m = g_le τ₁ - g_le τ_m := by
      rw [hle_eq τ₁ hτ₁ h₁.le, hle_eq τ_m hτ_m_mem hl_m.le]
    have hseg₂ : g τ_m - g τ₂ = g_ge τ_m - g_ge τ₂ := by
      rw [hge_eq τ_m hτ_m_mem hl_m.ge, hge_eq τ₂ hτ₂ h₂.le]
    calc
      ‖g τ₁ - g τ₂‖ ≤ ‖g τ₁ - g τ_m‖ + ‖g τ_m - g τ₂‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖g_le τ₁ - g_le τ_m‖ + ‖g_ge τ_m - g_ge τ₂‖ := by rw [hseg₁, hseg₂]
      _ ≤ L * ‖τ₁ - τ_m‖ + L * ‖τ_m - τ₂‖ :=
        add_le_add (hle_lip τ₁ hτ₁ τ_m hτ_m_mem h₁.le hl_m.le)
          (hge_lip τ_m hτ_m_mem τ₂ hτ₂ hl_m.ge h₂.le)
      _ = L * (‖t • (τ₁ - τ₂)‖ + ‖(1 - t) • (τ₁ - τ₂)‖) := by rw [hd₁, hd₂, mul_add]
      _ = L * ‖τ₁ - τ₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ht_nonneg, Real.norm_of_nonneg h1t_nonneg]
        ring
  intro τ₁ hτ₁ τ₂ hτ₂
  rcases le_or_gt (l τ₁) c with h₁ | h₁
  · rcases le_or_gt (l τ₂) c with h₂ | h₂
    · rw [hle_eq τ₁ hτ₁ h₁, hle_eq τ₂ hτ₂ h₂]
      exact hle_lip τ₁ hτ₁ τ₂ hτ₂ h₁ h₂
    · rcases eq_or_lt_of_le h₁ with h₁_eq | h₁_lt
      · rw [hge_eq τ₁ hτ₁ h₁_eq.ge, hge_eq τ₂ hτ₂ h₂.le]
        exact hge_lip τ₁ hτ₁ τ₂ hτ₂ h₁_eq.ge h₂.le
      · exact hcross τ₁ hτ₁ τ₂ hτ₂ h₁_lt h₂
  · rcases le_or_gt c (l τ₂) with h₂ | h₂
    · rw [hge_eq τ₁ hτ₁ h₁.le, hge_eq τ₂ hτ₂ h₂]
      exact hge_lip τ₁ hτ₁ τ₂ hτ₂ h₁.le h₂
    · rw [norm_sub_rev (g τ₁), norm_sub_rev τ₁]
      exact hcross τ₂ hτ₂ τ₁ hτ₁ h₂ h₁

end BasicDefinitions

/-! ### 2. Chanda–Lehmann–Casella Regularity and Seam-Regular Generalization -/

section RegularityStructures

/-- **Chanda–Lehmann–Casella regularity family**: a parametric density family
`f : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ` with respect to `μ` on parameter space `Ω_param`, local open
neighborhood `ω` of `τ₀`, common support `S`, and third-derivative dominating functions `M`
satisfying:
1. Measurable, unit-integral probability densities on `Ω_param` with injective parameter-to-density
   map (`f τ = f τ' → τ = τ'`).
2. Common measurable support `S` (`x ∈ S ↔ 0 < f τ x`, and `f τ x = 0` outside `S`).
3. Open neighborhood `ω ⊆ Ω_param` containing `τ₀` on which `τ ↦ log (f τ x)` is $C^3$ for all
   `x ∈ S`.
4. Square-integrable centered score and integrable Hessian on `ω` satisfying Bartlett's information
   equality `E_τ[score_j * score_k] = fisherInfoMatrix f μ τ j k` (with finite determinant in `ℝ`).
5. Integrable third-derivative envelopes `|∂³ log f / (∂τ_l ∂τ_k ∂τ_j)| ≤ M j k l x` on `ω`. -/
structure IsChandaRegularFamily {𝒳 : Type*} [MeasurableSpace 𝒳] {p : ℕ}
    (Ω_param ω : Set (EuclideanSpace ℝ (Fin p))) (S : Set 𝒳)
    (f : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ) (μ : Measure 𝒳)
    (τ₀ : EuclideanSpace ℝ (Fin p)) (M : Fin p → Fin p → Fin p → 𝒳 → ℝ) : Prop where
  measurable_density : ∀ τ ∈ Ω_param, Measurable (f τ)
  integrable_density : ∀ τ ∈ Ω_param, Integrable (f τ) μ
  integral_density_eq_one : ∀ τ ∈ Ω_param, ∫ x, f τ x ∂μ = 1
  identifiable : ∀ τ ∈ Ω_param, ∀ τ' ∈ Ω_param, f τ = f τ' → τ = τ'
  measurableSet_support : MeasurableSet S
  pos_iff_mem_support : ∀ τ ∈ Ω_param, ∀ x, x ∈ S ↔ 0 < f τ x
  eq_zero_of_notMem_support : ∀ τ ∈ Ω_param, ∀ x, x ∉ S → f τ x = 0
  subset_param : ω ⊆ Ω_param
  isOpen_nhd : IsOpen ω
  mem_nhd : τ₀ ∈ ω
  contDiffOn_log : ∀ x ∈ S, ContDiffOn ℝ 3 (fun τ ↦ Real.log (f τ x)) ω
  memLp_score_two : ∀ τ ∈ ω, MemLp (logLikScore f τ) 2 (paramMeasure f μ τ)
  integral_score_eq_zero : ∀ τ ∈ ω, ∫ x, logLikScore f τ x ∂(paramMeasure f μ τ) = 0
  integrable_hessian : ∀ τ ∈ ω, ∀ j k,
    Integrable (fun x ↦ logLikHessian f τ x j k) (paramMeasure f μ τ)
  bartlett_identity : ∀ τ ∈ ω, ∀ j k,
    ∫ x, logLikScore f τ x j * logLikScore f τ x k ∂(paramMeasure f μ τ) =
      fisherInfoMatrix f μ τ j k
  measurable_bound : ∀ j k l, Measurable (M j k l)
  integrable_bound : ∀ j k l, Integrable (M j k l) (paramMeasure f μ τ₀)
  abs_partialDeriv₃_le : ∀ x ∈ S, ∀ τ ∈ ω, ∀ j k l,
    |partialDeriv₃ (fun τ' ↦ Real.log (f τ' x)) j k l τ| ≤ M j k l x

/-- Characterization of `IsChandaRegularFamily`. -/
@[simp, grind =]
theorem isChandaRegularFamily_iff {𝒳 : Type*} [MeasurableSpace 𝒳] {p : ℕ}
    {Ω_param ω : Set (EuclideanSpace ℝ (Fin p))} {S : Set 𝒳}
    {f : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ} {μ : Measure 𝒳}
    {τ₀ : EuclideanSpace ℝ (Fin p)} {M : Fin p → Fin p → Fin p → 𝒳 → ℝ} :
    IsChandaRegularFamily Ω_param ω S f μ τ₀ M ↔
      (∀ τ ∈ Ω_param, Measurable (f τ)) ∧
      (∀ τ ∈ Ω_param, Integrable (f τ) μ) ∧
      (∀ τ ∈ Ω_param, ∫ x, f τ x ∂μ = 1) ∧
      (∀ τ ∈ Ω_param, ∀ τ' ∈ Ω_param, f τ = f τ' → τ = τ') ∧
      MeasurableSet S ∧
      (∀ τ ∈ Ω_param, ∀ x, x ∈ S ↔ 0 < f τ x) ∧
      (∀ τ ∈ Ω_param, ∀ x, x ∉ S → f τ x = 0) ∧
      ω ⊆ Ω_param ∧ IsOpen ω ∧ τ₀ ∈ ω ∧
      (∀ x ∈ S, ContDiffOn ℝ 3 (fun τ ↦ Real.log (f τ x)) ω) ∧
      (∀ τ ∈ ω, MemLp (logLikScore f τ) 2 (paramMeasure f μ τ)) ∧
      (∀ τ ∈ ω, ∫ x, logLikScore f τ x ∂(paramMeasure f μ τ) = 0) ∧
      (∀ τ ∈ ω, ∀ j k, Integrable (fun x ↦ logLikHessian f τ x j k) (paramMeasure f μ τ)) ∧
      (∀ τ ∈ ω, ∀ j k,
        ∫ x, logLikScore f τ x j * logLikScore f τ x k ∂(paramMeasure f μ τ) =
          fisherInfoMatrix f μ τ j k) ∧
      (∀ j k l, Measurable (M j k l)) ∧
      (∀ j k l, Integrable (M j k l) (paramMeasure f μ τ₀)) ∧
      (∀ x ∈ S, ∀ τ ∈ ω, ∀ j k l,
        |partialDeriv₃ (fun τ' ↦ Real.log (f τ' x)) j k l τ| ≤ M j k l x) where
  mp h := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13, h.14, h.15,
    h.16, h.17, h.18⟩
  mpr h := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- **Seam-regular parametric density family**: generalizes `IsChandaRegularFamily` to families
whose log-density `τ ↦ log (f τ x)` is everywhere differentiable with continuous score on `ω`, $C^3$
with integrable third-derivative bound `M_smooth x` on the off-seam ball `ω ∩ ball τ₀ (d_seam x)`
where `0 < d_seam x` almost everywhere under `paramMeasure f μ τ₀`, and locally `L_seam x`-Lipschitz
in score on a closed ball `closedBall τ₀ r₀ ⊆ ω` whenever `d_seam x ≤ r₀`. -/
structure IsSeamRegularFamily {𝒳 : Type*} [MeasurableSpace 𝒳] {p : ℕ}
    (Ω_param ω : Set (EuclideanSpace ℝ (Fin p))) (S : Set 𝒳)
    (f : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ) (μ : Measure 𝒳)
    (τ₀ : EuclideanSpace ℝ (Fin p)) (d_seam M_smooth L_seam : 𝒳 → ℝ) : Prop where
  measurable_density : ∀ τ ∈ Ω_param, Measurable (f τ)
  integrable_density : ∀ τ ∈ Ω_param, Integrable (f τ) μ
  integral_density_eq_one : ∀ τ ∈ Ω_param, ∫ x, f τ x ∂μ = 1
  identifiable : ∀ τ ∈ Ω_param, ∀ τ' ∈ Ω_param, f τ = f τ' → τ = τ'
  measurableSet_support : MeasurableSet S
  pos_iff_mem_support : ∀ τ ∈ Ω_param, ∀ x, x ∈ S ↔ 0 < f τ x
  eq_zero_of_notMem_support : ∀ τ ∈ Ω_param, ∀ x, x ∉ S → f τ x = 0
  subset_param : ω ⊆ Ω_param
  isOpen_nhd : IsOpen ω
  mem_nhd : τ₀ ∈ ω
  differentiableAt_log : ∀ x ∈ S, ∀ τ ∈ ω, DifferentiableAt ℝ (fun τ' ↦ Real.log (f τ' x)) τ
  continuousOn_score : ∀ x ∈ S, ContinuousOn (fun τ ↦ logLikScore f τ x) ω
  measurable_seam : Measurable d_seam
  seam_nonneg : ∀ x, 0 ≤ d_seam x
  ae_seam_pos : ∀ᵐ x ∂(paramMeasure f μ τ₀), 0 < d_seam x
  measurable_smooth_bound : Measurable M_smooth
  smooth_bound_nonneg : ∀ x, 0 ≤ M_smooth x
  integrable_smooth_bound : Integrable M_smooth (paramMeasure f μ τ₀)
  contDiffOn_off_seam : ∀ x ∈ S,
    ContDiffOn ℝ 3 (fun τ ↦ Real.log (f τ x)) (ω ∩ ball τ₀ (d_seam x))
  abs_partialDeriv₃_le : ∀ x ∈ S, ∀ τ ∈ ω ∩ ball τ₀ (d_seam x), ∀ j k l,
    |partialDeriv₃ (fun τ' ↦ Real.log (f τ' x)) j k l τ| ≤ M_smooth x
  measurable_seam_lip : Measurable L_seam
  seam_lip_nonneg : ∀ x, 0 ≤ L_seam x
  integrable_seam_lip : Integrable L_seam (paramMeasure f μ τ₀)
  exists_seam_ball : ∃ r₀ > 0, closedBall τ₀ r₀ ⊆ ω ∧
    ∀ x ∈ S, d_seam x ≤ r₀ → ∀ τ₁ ∈ closedBall τ₀ r₀, ∀ τ₂ ∈ closedBall τ₀ r₀,
      ‖logLikScore f τ₁ x - logLikScore f τ₂ x‖ ≤ L_seam x * ‖τ₁ - τ₂‖
  memLp_score_two : MemLp (logLikScore f τ₀) 2 (paramMeasure f μ τ₀)
  integral_score_eq_zero : ∫ x, logLikScore f τ₀ x ∂(paramMeasure f μ τ₀) = 0
  integrable_hessian : ∀ j k,
    Integrable (fun x ↦ logLikHessian f τ₀ x j k) (paramMeasure f μ τ₀)
  bartlett_identity : ∀ j k,
    ∫ x, logLikScore f τ₀ x j * logLikScore f τ₀ x k ∂(paramMeasure f μ τ₀) =
      fisherInfoMatrix f μ τ₀ j k

/-- Characterization of `IsSeamRegularFamily`. -/
@[simp, grind =]
theorem isSeamRegularFamily_iff {𝒳 : Type*} [MeasurableSpace 𝒳] {p : ℕ}
    {Ω_param ω : Set (EuclideanSpace ℝ (Fin p))} {S : Set 𝒳}
    {f : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ} {μ : Measure 𝒳}
    {τ₀ : EuclideanSpace ℝ (Fin p)} {d_seam M_smooth L_seam : 𝒳 → ℝ} :
    IsSeamRegularFamily Ω_param ω S f μ τ₀ d_seam M_smooth L_seam ↔
      (∀ τ ∈ Ω_param, Measurable (f τ)) ∧
      (∀ τ ∈ Ω_param, Integrable (f τ) μ) ∧
      (∀ τ ∈ Ω_param, ∫ x, f τ x ∂μ = 1) ∧
      (∀ τ ∈ Ω_param, ∀ τ' ∈ Ω_param, f τ = f τ' → τ = τ') ∧
      MeasurableSet S ∧
      (∀ τ ∈ Ω_param, ∀ x, x ∈ S ↔ 0 < f τ x) ∧
      (∀ τ ∈ Ω_param, ∀ x, x ∉ S → f τ x = 0) ∧
      ω ⊆ Ω_param ∧ IsOpen ω ∧ τ₀ ∈ ω ∧
      (∀ x ∈ S, ∀ τ ∈ ω, DifferentiableAt ℝ (fun τ' ↦ Real.log (f τ' x)) τ) ∧
      (∀ x ∈ S, ContinuousOn (fun τ ↦ logLikScore f τ x) ω) ∧
      Measurable d_seam ∧ (∀ x, 0 ≤ d_seam x) ∧
      (∀ᵐ x ∂(paramMeasure f μ τ₀), 0 < d_seam x) ∧
      Measurable M_smooth ∧ (∀ x, 0 ≤ M_smooth x) ∧
      Integrable M_smooth (paramMeasure f μ τ₀) ∧
      (∀ x ∈ S, ContDiffOn ℝ 3 (fun τ ↦ Real.log (f τ x)) (ω ∩ ball τ₀ (d_seam x))) ∧
      (∀ x ∈ S, ∀ τ ∈ ω ∩ ball τ₀ (d_seam x), ∀ j k l,
        |partialDeriv₃ (fun τ' ↦ Real.log (f τ' x)) j k l τ| ≤ M_smooth x) ∧
      Measurable L_seam ∧ (∀ x, 0 ≤ L_seam x) ∧
      Integrable L_seam (paramMeasure f μ τ₀) ∧
      (∃ r₀ > 0, closedBall τ₀ r₀ ⊆ ω ∧
        ∀ x ∈ S, d_seam x ≤ r₀ → ∀ τ₁ ∈ closedBall τ₀ r₀, ∀ τ₂ ∈ closedBall τ₀ r₀,
          ‖logLikScore f τ₁ x - logLikScore f τ₂ x‖ ≤ L_seam x * ‖τ₁ - τ₂‖) ∧
      MemLp (logLikScore f τ₀) 2 (paramMeasure f μ τ₀) ∧
      ∫ x, logLikScore f τ₀ x ∂(paramMeasure f μ τ₀) = 0 ∧
      (∀ j k, Integrable (fun x ↦ logLikHessian f τ₀ x j k) (paramMeasure f μ τ₀)) ∧
      (∀ j k, ∫ x, logLikScore f τ₀ x j * logLikScore f τ₀ x k ∂(paramMeasure f μ τ₀) =
        fisherInfoMatrix f μ τ₀ j k) where
  mp h := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13, h.14, h.15, h.16,
    h.17, h.18, h.19, h.20, h.21, h.22, h.23, h.24, h.25, h.26, h.27, h.28⟩
  mpr h := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Every `IsChandaRegularFamily` is automatically a seam-regular family (`IsSeamRegularFamily`)
with constant seam distance `d_seam ≡ 1`, combined smooth bound `∑ j, ∑ k, ∑ l, |M j k l x|`, and
zero seam Lipschitz constant `L_seam ≡ 0`. -/
theorem IsChandaRegularFamily.toIsSeamRegularFamily {𝒳 : Type*} [MeasurableSpace 𝒳] {p : ℕ}
    {Ω_param ω : Set (EuclideanSpace ℝ (Fin p))} {S : Set 𝒳}
    {f : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ} {μ : Measure 𝒳}
    {τ₀ : EuclideanSpace ℝ (Fin p)} {M : Fin p → Fin p → Fin p → 𝒳 → ℝ}
    (h : IsChandaRegularFamily Ω_param ω S f μ τ₀ M) :
    IsSeamRegularFamily Ω_param ω S f μ τ₀ (fun _ ↦ 1)
      (fun x ↦ ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p, |M j k l x|) (fun _ ↦ 0) where
  measurable_density := h.measurable_density
  integrable_density := h.integrable_density
  integral_density_eq_one := h.integral_density_eq_one
  identifiable := h.identifiable
  measurableSet_support := h.measurableSet_support
  pos_iff_mem_support := h.pos_iff_mem_support
  eq_zero_of_notMem_support := h.eq_zero_of_notMem_support
  subset_param := h.subset_param
  isOpen_nhd := h.isOpen_nhd
  mem_nhd := h.mem_nhd
  differentiableAt_log x hx τ hτ :=
    ((h.contDiffOn_log x hx).differentiableOn (by norm_num)).differentiableAt
      (h.isOpen_nhd.mem_nhds hτ)
  continuousOn_score x hx := by
    have hfderiv_cont : ContinuousOn (fderiv ℝ (fun τ' ↦ Real.log (f τ' x))) ω :=
      (h.contDiffOn_log x hx).continuousOn_fderiv_of_isOpen h.isOpen_nhd (by norm_num)
    have hpi : ContinuousOn (fun τ (j : Fin p) ↦
        fderiv ℝ (fun τ' ↦ Real.log (f τ' x)) τ (coordBasis j)) ω :=
      continuousOn_pi.mpr fun j ↦
        (ContinuousLinearMap.apply ℝ ℝ (coordBasis j)).continuous.comp_continuousOn hfderiv_cont
    exact (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp_continuousOn hpi
  measurable_seam := measurable_const
  seam_nonneg _ := zero_le_one
  ae_seam_pos := ae_of_all _ fun _ ↦ zero_lt_one
  measurable_smooth_bound := by
    refine Finset.measurable_sum Finset.univ fun j _ ↦ Finset.measurable_sum Finset.univ fun k _ ↦
      Finset.measurable_sum Finset.univ fun l _ ↦
        _root_.continuous_abs.measurable.comp (h.measurable_bound j k l)
  smooth_bound_nonneg _ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  integrable_smooth_bound :=
    integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ (h.integrable_bound j k l).abs
  contDiffOn_off_seam x hx := (h.contDiffOn_log x hx).mono inter_subset_left
  abs_partialDeriv₃_le x hx τ hτ j k l := by
    refine (h.abs_partialDeriv₃_le x hx τ hτ.1 j k l).trans ((le_abs_self _).trans ?_)
    have h1 : |M j k l x| ≤ ∑ l' : Fin p, |M j k l' x| :=
      Finset.single_le_sum (f := fun l' ↦ |M j k l' x|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)
    have h2 : ∑ l' : Fin p, |M j k l' x| ≤ ∑ k' : Fin p, ∑ l' : Fin p, |M j k' l' x| :=
      Finset.single_le_sum (f := fun k' ↦ ∑ l' : Fin p, |M j k' l' x|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
    exact h1.trans (h2.trans (Finset.single_le_sum
      (f := fun j' ↦ ∑ k' : Fin p, ∑ l' : Fin p, |M j' k' l' x|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ j)))
  measurable_seam_lip := measurable_const
  seam_lip_nonneg _ := le_rfl
  integrable_seam_lip := integrable_zero _ _ _
  exists_seam_ball := by
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp h.isOpen_nhd τ₀ h.mem_nhd
    let r₀ : ℝ := min (r₁ / 2) (1 / 2)
    have hr₀_pos : 0 < r₀ := lt_min (half_pos hr₁_pos) (by norm_num)
    have hr₀_lt : r₀ < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁_pos)
    refine ⟨r₀, hr₀_pos, (closedBall_subset_ball hr₀_lt).trans hr₁_sub, fun _ _ hle ↦ ?_⟩
    linarith [min_le_right (r₁ / 2) (1 / 2)]
  memLp_score_two := h.memLp_score_two τ₀ h.mem_nhd
  integral_score_eq_zero := h.integral_score_eq_zero τ₀ h.mem_nhd
  integrable_hessian := h.integrable_hessian τ₀ h.mem_nhd
  bartlett_identity := h.bartlett_identity τ₀ h.mem_nhd

end RegularityStructures

/-! ### 3. Difference-Quotient Measurability and Carathéodory Net Helpers -/

section InternalHelpers

/-- Difference-quotient measurability of `logLikScore f τ` for every `τ ∈ ω` under
`IsSeamRegularFamily`. -/
lemma measurable_logLikScore_of_seamRegular {𝒳 : Type*} [MeasurableSpace 𝒳] {p : ℕ}
    {Ω_param ω : Set (EuclideanSpace ℝ (Fin p))} {S : Set 𝒳}
    {f : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ} {μ : Measure 𝒳}
    {τ₀ : EuclideanSpace ℝ (Fin p)} {d_seam M_smooth L_seam : 𝒳 → ℝ}
    (h : IsSeamRegularFamily Ω_param ω S f μ τ₀ d_seam M_smooth L_seam)
    {τ : EuclideanSpace ℝ (Fin p)} (hτ : τ ∈ ω) :
    Measurable (logLikScore f τ) := by
  obtain ⟨r_ω, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp h.isOpen_nhd τ hτ
  have hcoord (j : Fin p) : Measurable (fun x ↦ logLikScore f τ x j) := by
    let step : ℕ → ℝ := fun m ↦ min (r_ω / 2) ((m : ℝ) + 1)⁻¹
    have hstep_pos (m : ℕ) : 0 < step m := lt_min (half_pos hr_pos) (by positivity)
    have hstep_mem (m : ℕ) : τ + step m • coordBasis j ∈ ω := by
      refine hr_sub ?_
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (hstep_pos m).le]
      have hbasis_norm : ‖coordBasis j‖ ≤ 1 := by
        rw [coordBasis_def, EuclideanSpace.single, PiLp.norm_single, norm_one]
      calc
        step m * ‖coordBasis j‖ ≤ step m * 1 :=
          mul_le_mul_of_nonneg_left hbasis_norm (hstep_pos m).le
        _ ≤ r_ω / 2 := by rw [mul_one]; exact min_le_left _ _
        _ < r_ω := half_lt_self hr_pos
    let dq : ℕ → 𝒳 → ℝ := fun m x ↦
      (step m)⁻¹ * (Real.log (f (τ + step m • coordBasis j) x) - Real.log (f τ x))
    have hdq_meas (m : ℕ) : Measurable (dq m) := by
      have h1 := h.measurable_density _ (h.subset_param (hstep_mem m))
      have h2 := h.measurable_density _ (h.subset_param hτ)
      fun_prop
    have hstep_tend : Tendsto step atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun m ↦ (hstep_pos m).ne'⟩
      have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      refine hinv.congr' ?_
      filter_upwards [hinv.eventually (gt_mem_nhds (half_pos hr_pos))] with m hm
      exact (min_eq_right hm.le).symm
    refine measurable_of_tendsto_metrizable hdq_meas (tendsto_pi_nhds.mpr fun x ↦ ?_)
    by_cases hx : x ∈ S
    · have hdiff := (h.differentiableAt_log x hx τ hτ).hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ ↦ τ + t • coordBasis j) (coordBasis j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (coordBasis j)).const_add τ
      have hdiff0 : HasFDerivAt (fun τ' ↦ Real.log (f τ' x))
          (fderiv ℝ (fun τ' ↦ Real.log (f τ' x)) τ) (τ + (0 : ℝ) • coordBasis j) := by
        simpa only [zero_smul, add_zero] using hdiff
      have hcomp : HasDerivAt (fun t : ℝ ↦ Real.log (f (τ + t • coordBasis j) x))
          (logLikScore f τ x j) 0 := by
        have hcomp' := hdiff0.comp_hasDerivAt (0 : ℝ) hline
        simpa [Function.comp_def, logLikScore_apply, partialDeriv₁_apply] using hcomp'
      have hslope := hcomp.tendsto_slope_zero.comp hstep_tend
      refine hslope.congr fun m ↦ ?_
      simp [dq, smul_eq_mul]
    · have hzero_on : EqOn (fun τ' ↦ Real.log (f τ' x)) (fun _ ↦ (0 : ℝ)) ω := fun τ' hτ' ↦ by
        simp [h.eq_zero_of_notMem_support τ' (h.subset_param hτ') x hx]
      have hfderiv0 : fderiv ℝ (fun τ' ↦ Real.log (f τ' x)) τ = 0 := by
        have hev : (fun τ' ↦ Real.log (f τ' x)) =ᶠ[𝓝 τ] fun _ ↦ (0 : ℝ) :=
          Filter.eventuallyEq_of_mem (h.isOpen_nhd.mem_nhds hτ) hzero_on
        rw [hev.fderiv_eq, fderiv_const_apply]
      have hdq0 (m : ℕ) : dq m x = 0 := by
        simp [dq, h.eq_zero_of_notMem_support _ (h.subset_param (hstep_mem m)) x hx,
          h.eq_zero_of_notMem_support _ (h.subset_param hτ) x hx]
      simp [logLikScore_apply, partialDeriv₁_apply, hfderiv0, hdq0]
  have hpi : Measurable (fun x (j : Fin p) ↦ logLikScore f τ x j) := Measurable.of_eval hcoord
  exact (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).measurable.comp hpi

/-- Off-seam regularized Hessian `H_reg x := if x ∈ S ∧ 0 < d_seam x then logLikHessian f τ₀ x else
0`, which is genuinely measurable everywhere and agrees `paramMeasure f μ τ₀`-a.e. with
`logLikHessian f τ₀`. -/
noncomputable def regHessian {𝒳 : Type*} {p : ℕ}
    (S : Set 𝒳) (d_seam : 𝒳 → ℝ) (f : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ)
    (τ₀ : EuclideanSpace ℝ (Fin p)) (x : 𝒳) : Matrix (Fin p) (Fin p) ℝ :=
  @ite _ (x ∈ S ∧ 0 < d_seam x) (Classical.propDecidable _) (logLikHessian f τ₀ x) 0

@[simp, grind =]
lemma regHessian_pos {𝒳 : Type*} {p : ℕ}
    (S : Set 𝒳) (d_seam : 𝒳 → ℝ) (f : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ)
    (τ₀ : EuclideanSpace ℝ (Fin p)) {x : 𝒳} (hx : x ∈ S ∧ 0 < d_seam x) :
    regHessian S d_seam f τ₀ x = logLikHessian f τ₀ x := by
  simp only [regHessian, hx, and_self, ↓reduceIte]

@[simp, grind =]
lemma regHessian_neg {𝒳 : Type*} {p : ℕ}
    (S : Set 𝒳) (d_seam : 𝒳 → ℝ) (f : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ)
    (τ₀ : EuclideanSpace ℝ (Fin p)) {x : 𝒳} (hx : ¬(x ∈ S ∧ 0 < d_seam x)) :
    regHessian S d_seam f τ₀ x = 0 := by
  simp [regHessian, hx]

lemma measurable_regHessian_entry {𝒳 : Type*} [MeasurableSpace 𝒳] {p : ℕ}
    {Ω_param ω : Set (EuclideanSpace ℝ (Fin p))} {S : Set 𝒳}
    {f : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ} {μ : Measure 𝒳}
    {τ₀ : EuclideanSpace ℝ (Fin p)} {d_seam M_smooth L_seam : 𝒳 → ℝ}
    (h : IsSeamRegularFamily Ω_param ω S f μ τ₀ d_seam M_smooth L_seam) (j k : Fin p) :
    Measurable (fun x ↦ regHessian S d_seam f τ₀ x j k) := by
  classical
  obtain ⟨r_ω, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp h.isOpen_nhd τ₀ h.mem_nhd
  let step : ℕ → ℝ := fun m ↦ min (r_ω / 2) ((m : ℝ) + 1)⁻¹
  have hstep_pos (m : ℕ) : 0 < step m := lt_min (half_pos hr_pos) (by positivity)
  have hstep_mem (m : ℕ) : τ₀ + step m • coordBasis k ∈ ω := by
    refine hr_sub ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (hstep_pos m).le]
    have hbasis_norm : ‖coordBasis k‖ ≤ 1 := by
      rw [coordBasis_def, EuclideanSpace.single, PiLp.norm_single, norm_one]
    calc
      step m * ‖coordBasis k‖ ≤ step m * 1 :=
        mul_le_mul_of_nonneg_left hbasis_norm (hstep_pos m).le
      _ ≤ r_ω / 2 := by rw [mul_one]; exact min_le_left _ _
      _ < r_ω := half_lt_self hr_pos
  let good : Set 𝒳 := S ∩ {x | 0 < d_seam x}
  have hgood_meas : MeasurableSet good :=
    h.measurableSet_support.inter (measurableSet_lt measurable_const h.measurable_seam)
  let dq : ℕ → 𝒳 → ℝ := fun m x ↦
    good.indicator (fun x' ↦ (step m)⁻¹ *
      (logLikScore f (τ₀ + step m • coordBasis k) x' j - logLikScore f τ₀ x' j)) x
  have hdq_meas (m : ℕ) : Measurable (dq m) := by
    have h1 : Measurable (fun x' ↦ logLikScore f (τ₀ + step m • coordBasis k) x' j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp
        (measurable_logLikScore_of_seamRegular h (hstep_mem m))
    have h2 : Measurable (fun x' ↦ logLikScore f τ₀ x' j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp
        (measurable_logLikScore_of_seamRegular h h.mem_nhd)
    exact (measurable_const.mul (h1.sub h2)).indicator hgood_meas
  have hstep_tend : Tendsto step atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun m ↦ (hstep_pos m).ne'⟩
    have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine hinv.congr' ?_
    filter_upwards [hinv.eventually (gt_mem_nhds (half_pos hr_pos))] with m hm
    exact (min_eq_right hm.le).symm
  refine measurable_of_tendsto_metrizable hdq_meas (tendsto_pi_nhds.mpr fun x ↦ ?_)
  by_cases hx : x ∈ S ∧ 0 < d_seam x
  · have hx_good : x ∈ good := ⟨hx.1, hx.2⟩
    let U : Set (EuclideanSpace ℝ (Fin p)) := ω ∩ ball τ₀ (d_seam x)
    have hU_open : IsOpen U := h.isOpen_nhd.inter isOpen_ball
    have hτ₀_U : τ₀ ∈ U := ⟨h.mem_nhd, mem_ball_self hx.2⟩
    have hp₁ : ContDiffOn ℝ 2 (partialDeriv₁ (fun τ' ↦ Real.log (f τ' x)) j) U :=
      (ContinuousLinearMap.apply ℝ ℝ (coordBasis j)).contDiff.comp_contDiffOn
        ((h.contDiffOn_off_seam x hx.1).fderiv_of_isOpen hU_open (by norm_num))
    have hdiff : HasFDerivAt (partialDeriv₁ (fun τ' ↦ Real.log (f τ' x)) j)
        (fderiv ℝ (partialDeriv₁ (fun τ' ↦ Real.log (f τ' x)) j) τ₀) τ₀ :=
      (((hp₁.differentiableOn (by norm_num)).differentiableAt (hU_open.mem_nhds hτ₀_U))).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ τ₀ + t • coordBasis k) (coordBasis k) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (coordBasis k)).const_add τ₀
    have hdiff0 : HasFDerivAt (partialDeriv₁ (fun τ' ↦ Real.log (f τ' x)) j)
        (fderiv ℝ (partialDeriv₁ (fun τ' ↦ Real.log (f τ' x)) j) τ₀)
        (τ₀ + (0 : ℝ) • coordBasis k) := by
      simpa only [zero_smul, add_zero] using hdiff
    have hcomp : HasDerivAt (fun t : ℝ ↦
        partialDeriv₁ (fun τ' ↦ Real.log (f τ' x)) j (τ₀ + t • coordBasis k))
        (logLikHessian f τ₀ x j k) 0 := by
      have hcomp' := hdiff0.comp_hasDerivAt (0 : ℝ) hline
      simpa [Function.comp_def, logLikHessian_apply, partialDeriv₂_apply] using hcomp'
    have hslope := hcomp.tendsto_slope_zero.comp hstep_tend
    have hreg_eq : regHessian S d_seam f τ₀ x j k = logLikHessian f τ₀ x j k := by
      simp [regHessian, hx]
    rw [hreg_eq]
    refine hslope.congr fun m ↦ ?_
    simp [dq, indicator_of_mem hx_good, logLikScore_apply, smul_eq_mul]
  · have hx_not : x ∉ good := fun hg ↦ hx ⟨hg.1, hg.2⟩
    simp [dq, regHessian, hx, indicator_of_notMem hx_not]

lemma regHessian_ae_eq {𝒳 : Type*} [MeasurableSpace 𝒳] {p : ℕ}
    {Ω_param ω : Set (EuclideanSpace ℝ (Fin p))} {S : Set 𝒳}
    {f : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ} {μ : Measure 𝒳}
    {τ₀ : EuclideanSpace ℝ (Fin p)} {d_seam M_smooth L_seam : 𝒳 → ℝ}
    (h : IsSeamRegularFamily Ω_param ω S f μ τ₀ d_seam M_smooth L_seam) :
    regHessian S d_seam f τ₀ =ᵐ[paramMeasure f μ τ₀] logLikHessian f τ₀ := by
  classical
  filter_upwards [h.ae_seam_pos] with x hd_pos
  by_cases hx : x ∈ S
  · simp [regHessian, hx, hd_pos]
  · ext j k
    have hzero_on : EqOn (fun τ' ↦ Real.log (f τ' x)) (fun _ ↦ (0 : ℝ)) ω := fun τ' hτ' ↦ by
      simp [h.eq_zero_of_notMem_support τ' (h.subset_param hτ') x hx]
    have hp₁_zero : EqOn (partialDeriv₁ (fun τ' ↦ Real.log (f τ' x)) j) (fun _ ↦ (0 : ℝ)) ω :=
        fun τ' hτ' ↦ by
      have hev : (fun τ'' ↦ Real.log (f τ'' x)) =ᶠ[𝓝 τ'] fun _ ↦ (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (h.isOpen_nhd.mem_nhds hτ') hzero_on
      simp [partialDeriv₁_apply, hev.fderiv_eq]
    have hev₂ : partialDeriv₁ (fun τ' ↦ Real.log (f τ' x)) j =ᶠ[𝓝 τ₀] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (h.isOpen_nhd.mem_nhds h.mem_nhd) hp₁_zero
    simp [regHessian, hx, logLikHessian_apply, partialDeriv₂_apply, hev₂.fderiv_eq]

/-- Finite-list nearest-ball step selector on a metric space `E`. -/
private noncomputable def listBallSelector {E : Type*} [MetricSpace E]
    (l : List E) (x₀ : E) (δ : ℝ) (y : E) : E := by
  classical
  exact match l with
  | [] => x₀
  | c :: cs => if dist y c < δ then c else listBallSelector cs x₀ δ y

private lemma listBallSelector_mem {E : Type*} [MetricSpace E] {B : Set E}
    (l : List E) {x₀ : E} (hx₀ : x₀ ∈ B) (hl : ∀ c ∈ l, c ∈ B) (δ : ℝ) (y : E) :
    listBallSelector l x₀ δ y ∈ B := by
  classical
  induction l with
  | nil => exact hx₀
  | cons c cs ih =>
    simp only [listBallSelector]
    split_ifs
    · exact hl c List.mem_cons_self
    · exact ih fun c' hc' ↦ hl c' (List.mem_cons_of_mem c hc')

private lemma dist_listBallSelector_lt {E : Type*} [MetricSpace E]
    (l : List E) (x₀ : E) (δ : ℝ) {y : E} (hcov : ∃ c ∈ l, dist y c < δ) :
    dist y (listBallSelector l x₀ δ y) < δ := by
  classical
  induction l with
  | nil => simp at hcov
  | cons c cs ih =>
    simp only [listBallSelector]
    split_ifs with hlt
    · exact hlt
    · rcases hcov with ⟨c', hc', hdist⟩
      rcases List.mem_cons.mp hc' with rfl | hcs
      · exact (hlt hdist).elim
      · exact ih ⟨c', hcs, hdist⟩

private lemma measurable_comp_listBallSelector {Ω E F : Type*} [MeasurableSpace Ω]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F]
    {B : Set E} {g : Ω → E → F} {φ : Ω → E} (l : List E) {x₀ : E} (hx₀ : x₀ ∈ B)
    (hl : ∀ c ∈ l, c ∈ B) (δ : ℝ)
    (hg_meas : ∀ x ∈ B, Measurable (fun ω_p ↦ g ω_p x)) (hφ : Measurable φ) :
    Measurable (fun ω_p ↦ g ω_p (listBallSelector l x₀ δ (φ ω_p))) := by
  classical
  induction l with
  | nil => exact hg_meas x₀ hx₀
  | cons c cs ih =>
    have hset : MeasurableSet {ω_p | dist (φ ω_p) c < δ} :=
      hφ (Metric.isOpen_ball.measurableSet)
    have hite : Measurable (fun ω_p ↦ if dist (φ ω_p) c < δ then g ω_p c else
        g ω_p (listBallSelector cs x₀ δ (φ ω_p))) :=
      Measurable.ite hset (hg_meas c (hl c List.mem_cons_self))
        (ih fun c' hc' ↦ hl c' (List.mem_cons_of_mem c hc'))
    have hfun : (fun ω_p ↦ g ω_p (listBallSelector (c :: cs) x₀ δ (φ ω_p))) =
        fun ω_p ↦ if dist (φ ω_p) c < δ then g ω_p c else
          g ω_p (listBallSelector cs x₀ δ (φ ω_p)) := by
      funext ω_p
      simp only [listBallSelector]
      split_ifs <;> rfl
    rw [hfun]
    exact hite

/-- **Carathéodory composition measurability on a compact metric subset**: if `B ⊆ E` is compact,
`ω_p ↦ g ω_p x` is measurable for each `x ∈ B`, `x ↦ g ω_p x` is continuous on `B` for each `ω_p`,
and `φ : Ω → E` is measurable with `φ ω_p ∈ B` everywhere, then `ω_p ↦ g ω_p (φ ω_p)` is
measurable. -/
lemma measurable_caratheodory_comp_isCompact {Ω E F : Type*} [MeasurableSpace Ω]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace F] [MeasurableSpace F] [BorelSpace F]
    {B : Set E} (hB : IsCompact B) {x₀ : E} (hx₀ : x₀ ∈ B) {g : Ω → E → F} {φ : Ω → E}
    (hg_meas : ∀ x ∈ B, Measurable (fun ω_p ↦ g ω_p x))
    (hg_cont : ∀ ω_p, ContinuousOn (g ω_p) B)
    (hφ_meas : Measurable φ) (hφ_mem : ∀ ω_p, φ ω_p ∈ B) :
    Measurable (fun ω_p ↦ g ω_p (φ ω_p)) := by
  classical
  have hnet : ∀ m : ℕ, ∃ l : List E, (∀ c ∈ l, c ∈ B) ∧
      ∀ y ∈ B, ∃ c ∈ l, dist y c < ((m : ℝ) + 1)⁻¹ := fun m ↦ by
    obtain ⟨S_m, hS_sub, hS_fin, hS_cov⟩ :=
      Metric.finite_approx_of_totallyBounded hB.totallyBounded ((m : ℝ) + 1)⁻¹ (by positivity)
    refine ⟨hS_fin.toFinset.toList, fun c hc ↦ hS_sub (hS_fin.mem_toFinset.mp
        (Finset.mem_toList.mp hc)), fun y hy ↦ ?_⟩
    obtain ⟨c, hcS, hyc⟩ := Set.mem_iUnion₂.mp (hS_cov hy)
    exact ⟨c, Finset.mem_toList.mpr (hS_fin.mem_toFinset.mpr hcS), Metric.mem_ball.mp hyc⟩
  choose l hl_sub hl_cov using hnet
  let approx : ℕ → Ω → F := fun m ω_p ↦ g ω_p (listBallSelector (l m) x₀ ((m : ℝ) + 1)⁻¹ (φ ω_p))
  have happrox_meas (m : ℕ) : Measurable (approx m) :=
    measurable_comp_listBallSelector (l m) hx₀ (hl_sub m) ((m : ℝ) + 1)⁻¹ hg_meas hφ_meas
  refine measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr fun ω_p ↦ ?_)
  have hsel_tend : Tendsto (fun m ↦ listBallSelector (l m) x₀ ((m : ℝ) + 1)⁻¹ (φ ω_p))
      atTop (𝓝 (φ ω_p)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [dist_comm]
    have hlt := dist_listBallSelector_lt (l m) x₀ ((m : ℝ) + 1)⁻¹ (hl_cov m (φ ω_p) (hφ_mem ω_p))
    have hle : ((m : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    rw [one_div] at hN
    exact (hlt.trans_le hle).trans hN
  have hwithin : Tendsto (fun m ↦ listBallSelector (l m) x₀ ((m : ℝ) + 1)⁻¹ (φ ω_p))
      atTop (𝓝[B] (φ ω_p)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsel_tend
      (Eventually.of_forall fun m ↦ listBallSelector_mem (l m) hx₀ (hl_sub m) _ _)
  exact ((hg_cont ω_p) (φ ω_p) (hφ_mem ω_p)).tendsto.comp hwithin

/-- Almost-sure eventual membership in measurable events implies convergence of probabilities to
`1`. -/
lemma tendsto_measureReal_one_of_ae_eventually {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Set Ω}
    (hG_meas : ∀ n, MeasurableSet (G n)) (hae : ∀ᵐ ω_p ∂P, ∀ᶠ n in atTop, ω_p ∈ G n) :
    Tendsto (fun n ↦ P.real (G n)) atTop (𝓝 1) := by
  classical
  have hind (n : ℕ) : P.real (G n) = ∫ ω_p, (G n).indicator (fun _ ↦ (1 : ℝ)) ω_p ∂P := by
    rw [integral_indicator_const _ (hG_meas n), smul_eq_mul, mul_one]
  simp_rw [hind]
  have h1 : ∫ _ : Ω, (1 : ℝ) ∂P = 1 := by simp
  have htend : Tendsto (fun n ↦ ∫ ω_p, (G n).indicator (fun _ ↦ (1 : ℝ)) ω_p ∂P)
      atTop (𝓝 (∫ _ : Ω, (1 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (stronglyMeasurable_const.indicator (hG_meas n)).aestronglyMeasurable)
      (integrable_const (1 : ℝ)) (fun n ↦ ae_of_all P fun ω_p ↦ ?_) ?_
    · rw [Real.norm_eq_abs, indicator_apply]; split_ifs <;> simp
    · filter_upwards [hae] with ω_p hω
      refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
      filter_upwards [hω] with n hn
      exact (indicator_of_mem hn (fun _ ↦ (1 : ℝ))).symm
  simpa only [h1] using htend

/-- Almost-sure convergence of measurable real variables to `0` implies convergence to `0` in
`P.real`-probability. -/
lemma tendsto_measureReal_ge_zero_of_ae_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ n, Measurable (Y n)) (hae : ∀ᵐ ω_p ∂P, Tendsto (fun n ↦ Y n ω_p) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω_p | ε ≤ Y n ω_p}) atTop (𝓝 0) := by
  have hcompl : Tendsto (fun n ↦ P.real {ω_p | Y n ω_p < ε}) atTop (𝓝 1) := by
    refine tendsto_measureReal_one_of_ae_eventually
      (fun n ↦ measurableSet_lt (hY_meas n) measurable_const) ?_
    filter_upwards [hae] with ω_p hω
    exact hω.eventually (gt_mem_nhds hε)
  have heq (n : ℕ) : P.real {ω_p | ε ≤ Y n ω_p} = 1 - P.real {ω_p | Y n ω_p < ε} := by
    have hset : {ω_p | ε ≤ Y n ω_p} = {ω_p | Y n ω_p < ε}ᶜ := by ext ω_p; simp [not_lt]
    rw [hset, probReal_compl_eq_one_sub (measurableSet_lt (hY_meas n) measurable_const)]
  simp_rw [heq]
  have hsub : Tendsto (fun n ↦ (1 : ℝ) - P.real {ω_p | Y n ω_p < ε}) atTop (𝓝 ((1 : ℝ) - 1)) :=
    tendsto_const_nhds.sub hcompl
  simpa using hsub

end InternalHelpers

end Papers.arxiv_1707_05857
