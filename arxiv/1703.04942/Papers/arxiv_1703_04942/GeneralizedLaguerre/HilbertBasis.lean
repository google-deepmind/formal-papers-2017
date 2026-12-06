module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Chen, Jie Shen, Li-Lian Wang,
   "Laguerre Functions and Their Applications to Tempered Fractional Differential Equations on
   Infinite Intervals", arXiv:1703.04942 (v1), https://arxiv.org/abs/1703.04942. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_1703_04942.GeneralizedLaguerre.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map

import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.WeightL2Isometry
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Weighted `L²` Hilbert Basis, Finite-Dimensional GLF Subspaces, and Orthogonal Projections

Establishes the complete `[RCLike 𝕜]`-polymorphic Hilbert-space theory of generalized Laguerre
functions for Section 3.1–3.2 (`L1080–L1490`) of Chen–Shen–Wang (`arXiv:1703.04942v1`):

* Unitary weight-rescaling equivalence `laguerreWeightEquivGamma` between
  `Lp 𝕜 2 (laguerreWeight α)` and `Lp 𝕜 2 (gammaMeasure (|α| + 1) (2 * lam))`.
* `L²` generalized Laguerre functions `genLaguerreFunLp` with exact weighted inner products and
  squared norms, and complete orthonormal `HilbertBasis` `glfHilbertBasis`.
* Fourier–Laguerre expansion coefficients `glfCoeff`, series expansion, and Parseval identity
  `hasSum_norm_glfCoeff_sq`.
* Finite-dimensional GLF approximation subspaces `glfSubspace` ($\mathcal{F}_N^{\nu, \lambda}$ and
  $\mathcal{F}_N^{0, \lambda}$), polynomial-weighted characterizations, dimension $N + 1$, and
  orthogonal projections `glfOrthogonalProj` (`glfProjNeg`, `glfProjPos`) with variational
  uniqueness, partial-sum expansion, and exact tail norm identity.

## Main declarations

* `laguerreToGammaScale`, `gammaToLaguerreScale`, `laguerreWeightEquivGamma`,
  `coeFn_laguerreWeightEquivGamma`, `coeFn_laguerreWeightEquivGamma_symm`.
* `glfHilbertBasis`, `coeFn_glfHilbertBasis`, `genLaguerreFunLp`, `coeFn_genLaguerreFunLp`,
  `glfHilbertBasis_apply_eq_smul_genLaguerreFunLp`, `inner_genLaguerreFunLp`,
  `norm_sq_genLaguerreFunLp`.
* `glfCoeff`, `glfCoeff_eq_setIntegral`, `glfCoeff_eq_conj_inner`, `glfCoeff_real_eq_inner`,
  `hasSum_glfCoeff_smul_genLaguerreFunLp`, `hasSum_norm_glfCoeff_sq`.
* `glfSubspace`, `mem_glfSubspace_neg_iff`, `mem_glfSubspace_of_nonneg_iff`,
  `finrank_glfSubspace`, `glfOrthogonalProj`, `glfProjNeg`, `glfProjPos`,
  `inner_glfOrthogonalProj_sub_self`, `eq_glfOrthogonalProj_of_mem_of_inner_eq_zero`,
  `glfOrthogonalProj_eq_sum`, `hasSum_norm_glfCoeff_sq_tail`.

## Source correspondence (`final_submitted.tex`, `arXiv:1703.04942v1`)

* Section 3.1 (`\label{Temp-orth}`): `genLaguerreFunLp`, `inner_genLaguerreFunLp`,
  `norm_sq_genLaguerreFunLp`, `glfHilbertBasis`.
* Section 3.2 (`\label{SpaceGLF1}`, `\label{Projection1L2}`, `\label{expanform}`, `L1421`,
  `\label{Projection2L2}`, `L1488`): `glfSubspace`, `mem_glfSubspace_neg_iff`,
  `mem_glfSubspace_of_nonneg_iff`, `finrank_glfSubspace`, `glfCoeff`, `glfOrthogonalProj`,
  `glfProjNeg`, `glfProjPos`, `inner_glfOrthogonalProj_sub_self`,
  `eq_glfOrthogonalProj_of_mem_of_inner_eq_zero`, `glfOrthogonalProj_eq_sum`,
  `hasSum_norm_glfCoeff_sq`, `hasSum_norm_glfCoeff_sq_tail`.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Nat Real Topology

namespace Papers.arxiv_1703_04942

section WeightIsometry

/-- Pointwise multiplier sending functions in $L^2_{\omega^\alpha}(\mathbb{R}^+)$ to functions in
$L^2(\mathrm{Gamma}(|\alpha| + 1, 2\lambda))$. -/
def laguerreToGammaScale (α lam x : ℝ) : ℝ :=
  if 0 < x then
    Real.sqrt (Real.Gamma (|α| + 1) / (2 * lam) ^ (|α| + 1)) *
      (if α < 0 then x ^ α * Real.exp (lam * x) else Real.exp (lam * x))
  else 0

/-- Unapplied definitional expansion of `laguerreToGammaScale`. -/
theorem laguerreToGammaScale_def (α lam : ℝ) :
    laguerreToGammaScale α lam = fun x ↦
      if 0 < x then
        Real.sqrt (Real.Gamma (|α| + 1) / (2 * lam) ^ (|α| + 1)) *
          (if α < 0 then x ^ α * Real.exp (lam * x) else Real.exp (lam * x))
      else 0 := by rfl

@[simp]
theorem laguerreToGammaScale_apply (α lam x : ℝ) :
    laguerreToGammaScale α lam x =
      if 0 < x then
        Real.sqrt (Real.Gamma (|α| + 1) / (2 * lam) ^ (|α| + 1)) *
          (if α < 0 then x ^ α * Real.exp (lam * x) else Real.exp (lam * x))
      else 0 := by rfl

/-- Pointwise multiplier sending functions in $L^2(\mathrm{Gamma}(|\alpha| + 1, 2\lambda))$ back to
$L^2_{\omega^\alpha}(\mathbb{R}^+)$. -/
def gammaToLaguerreScale (α lam x : ℝ) : ℝ :=
  if 0 < x then
    (Real.sqrt (Real.Gamma (|α| + 1) / (2 * lam) ^ (|α| + 1)))⁻¹ *
      (if α < 0 then x ^ (-α) * Real.exp (-lam * x) else Real.exp (-lam * x))
  else 0

/-- Unapplied definitional expansion of `gammaToLaguerreScale`. -/
theorem gammaToLaguerreScale_def (α lam : ℝ) :
    gammaToLaguerreScale α lam = fun x ↦
      if 0 < x then
        (Real.sqrt (Real.Gamma (|α| + 1) / (2 * lam) ^ (|α| + 1)))⁻¹ *
          (if α < 0 then x ^ (-α) * Real.exp (-lam * x) else Real.exp (-lam * x))
      else 0 := by rfl

@[simp]
theorem gammaToLaguerreScale_apply (α lam x : ℝ) :
    gammaToLaguerreScale α lam x =
      if 0 < x then
        (Real.sqrt (Real.Gamma (|α| + 1) / (2 * lam) ^ (|α| + 1)))⁻¹ *
          (if α < 0 then x ^ (-α) * Real.exp (-lam * x) else Real.exp (-lam * x))
      else 0 := by rfl

private lemma laguerreToGammaScale_pos (α : ℝ) {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) :
    0 < laguerreToGammaScale α lam x := by
  have hr : 0 < |α| + 1 := by positivity
  have h2lam : 0 < 2 * lam := by positivity
  rw [laguerreToGammaScale_apply, ite_eq_left hx]
  refine mul_pos (Real.sqrt_pos.mpr (div_pos (Real.Gamma_pos_of_pos hr)
    (Real.rpow_pos_of_pos h2lam _))) ?_
  split_ifs
  · exact mul_pos (Real.rpow_pos_of_pos hx α) (Real.exp_pos _)
  · exact Real.exp_pos _

private lemma gammaToLaguerreScale_mul_laguerreToGammaScale (α : ℝ) {lam x : ℝ} (hlam : 0 < lam)
    (hx : 0 < x) :
    gammaToLaguerreScale α lam x * laguerreToGammaScale α lam x = 1 := by
  have hr : 0 < |α| + 1 := by positivity
  have hc0 : Real.sqrt (Real.Gamma (|α| + 1) / (2 * lam) ^ (|α| + 1)) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos (Real.Gamma_pos_of_pos hr)
      (Real.rpow_pos_of_pos (by positivity) _))).ne'
  rw [gammaToLaguerreScale_apply, laguerreToGammaScale_apply, ite_eq_left hx, ite_eq_left hx]
  split_ifs with hα
  · calc (Real.sqrt (Real.Gamma (|α| + 1) / (2 * lam) ^ (|α| + 1)))⁻¹ *
          (x ^ (-α) * Real.exp (-lam * x)) *
          (Real.sqrt (Real.Gamma (|α| + 1) / (2 * lam) ^ (|α| + 1)) *
            (x ^ α * Real.exp (lam * x)))
        = ((Real.sqrt (Real.Gamma (|α| + 1) / (2 * lam) ^ (|α| + 1)))⁻¹ *
            Real.sqrt (Real.Gamma (|α| + 1) / (2 * lam) ^ (|α| + 1))) *
            (x ^ (-α) * x ^ α) * (Real.exp (-lam * x) * Real.exp (lam * x)) := by ring
      _ = 1 * 1 * 1 := by
          rw [inv_mul_cancel₀ hc0, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero,
            ← Real.exp_add, show -lam * x + lam * x = 0 by ring, Real.exp_zero]
      _ = 1 := by ring
  · calc (Real.sqrt (Real.Gamma (|α| + 1) / (2 * lam) ^ (|α| + 1)))⁻¹ * Real.exp (-lam * x) *
          (Real.sqrt (Real.Gamma (|α| + 1) / (2 * lam) ^ (|α| + 1)) * Real.exp (lam * x))
        = ((Real.sqrt (Real.Gamma (|α| + 1) / (2 * lam) ^ (|α| + 1)))⁻¹ *
            Real.sqrt (Real.Gamma (|α| + 1) / (2 * lam) ^ (|α| + 1))) *
            (Real.exp (-lam * x) * Real.exp (lam * x)) := by ring
      _ = 1 * 1 := by
          rw [inv_mul_cancel₀ hc0, ← Real.exp_add, show -lam * x + lam * x = 0 by ring,
            Real.exp_zero]
      _ = 1 := mul_one _

private lemma laguerreToGammaScale_sq_mul_gammaPDFReal (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x : ℝ) :
    (laguerreToGammaScale α lam x) ^ 2 * gammaPDFReal (|α| + 1) (2 * lam) x =
      laguerreWeightDensity α x := by
  by_cases hx : 0 < x
  · have h2lam : 0 < 2 * lam := by positivity
    have hr : 0 < |α| + 1 := by positivity
    have hG : Real.Gamma (|α| + 1) ≠ 0 := (Real.Gamma_pos_of_pos hr).ne'
    have h2r : (2 * lam) ^ (|α| + 1) ≠ 0 := (Real.rpow_pos_of_pos h2lam _).ne'
    have hsq : Real.sqrt (Real.Gamma (|α| + 1) / (2 * lam) ^ (|α| + 1)) ^ 2 =
        Real.Gamma (|α| + 1) / (2 * lam) ^ (|α| + 1) :=
      Real.sq_sqrt (div_pos (Real.Gamma_pos_of_pos hr) (Real.rpow_pos_of_pos h2lam _)).le
    rw [laguerreToGammaScale_apply, ite_eq_left hx, laguerreWeightDensity_apply, ite_eq_left hx,
      TauCeti.Probability.gammaPDFReal_of_nonneg hx.le, add_sub_cancel_right]
    split_ifs with hα
    · rw [abs_of_neg hα] at hsq hG h2r ⊢
      have hpow : (x ^ α) ^ 2 * x ^ (-α) = x ^ α := by
        rw [sq, mul_assoc, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, mul_one]
      have hexp : (Real.exp (lam * x)) ^ 2 * Real.exp (-(2 * lam * x)) = 1 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add,
          show lam * x + lam * x + -(2 * lam * x) = 0 by ring, Real.exp_zero]
      calc (Real.sqrt (Real.Gamma (-α + 1) / (2 * lam) ^ (-α + 1)) *
              (x ^ α * Real.exp (lam * x))) ^ 2 *
            ((2 * lam) ^ (-α + 1) / Real.Gamma (-α + 1) * x ^ (-α) * Real.exp (-(2 * lam * x)))
          = (Real.sqrt (Real.Gamma (-α + 1) / (2 * lam) ^ (-α + 1)) ^ 2 *
              ((2 * lam) ^ (-α + 1) / Real.Gamma (-α + 1))) *
              ((x ^ α) ^ 2 * x ^ (-α)) *
              ((Real.exp (lam * x)) ^ 2 * Real.exp (-(2 * lam * x))) := by ring
        _ = 1 * x ^ α * 1 := by
            rw [hsq, hpow, hexp]
            congr 2
            field_simp [hG, h2r]
        _ = x ^ α := by ring
    · have hα' : 0 ≤ α := not_lt.mp hα
      rw [abs_of_nonneg hα'] at hsq hG h2r ⊢
      have hexp : (Real.exp (lam * x)) ^ 2 * Real.exp (-(2 * lam * x)) = 1 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add,
          show lam * x + lam * x + -(2 * lam * x) = 0 by ring, Real.exp_zero]
      calc (Real.sqrt (Real.Gamma (α + 1) / (2 * lam) ^ (α + 1)) * Real.exp (lam * x)) ^ 2 *
            ((2 * lam) ^ (α + 1) / Real.Gamma (α + 1) * x ^ α * Real.exp (-(2 * lam * x)))
          = (Real.sqrt (Real.Gamma (α + 1) / (2 * lam) ^ (α + 1)) ^ 2 *
              ((2 * lam) ^ (α + 1) / Real.Gamma (α + 1))) *
              ((Real.exp (lam * x)) ^ 2 * Real.exp (-(2 * lam * x))) * x ^ α := by ring
        _ = 1 * 1 * x ^ α := by
            rw [hsq, hexp]
            congr 2
            field_simp [hG, h2r]
        _ = x ^ α := by ring
  · simp [hx]

private lemma inv_sqrt_gammaPDF_mul_sqrt_laguerreWeight (α : ℝ) {lam x : ℝ} (hlam : 0 < lam)
    (hx : 0 < x) :
    (Real.sqrt (gammaPDFReal (|α| + 1) (2 * lam) x))⁻¹ * Real.sqrt (laguerreWeightDensity α x) =
      laguerreToGammaScale α lam x := by
  have hr : 0 < |α| + 1 := by positivity
  have h2lam : 0 < 2 * lam := by positivity
  have hgpos : 0 < gammaPDFReal (|α| + 1) (2 * lam) x :=
    ProbabilityTheory.gammaPDFReal_pos hr h2lam hx
  have hwpos : 0 ≤ laguerreWeightDensity α x := laguerreWeightDensity_nonneg α x
  have hlhs_nn : 0 ≤ (Real.sqrt (gammaPDFReal (|α| + 1) (2 * lam) x))⁻¹ *
      Real.sqrt (laguerreWeightDensity α x) := by positivity
  have hrhs_nn : 0 ≤ laguerreToGammaScale α lam x := (laguerreToGammaScale_pos α hlam hx).le
  rw [← sq_eq_sq₀ hlhs_nn hrhs_nn, mul_pow, inv_pow, Real.sq_sqrt hgpos.le, Real.sq_sqrt hwpos,
    ← laguerreToGammaScale_sq_mul_gammaPDFReal α hlam x]
  field_simp [hgpos.ne']

private lemma inv_sqrt_laguerreWeight_mul_sqrt_gammaPDF (α : ℝ) {lam x : ℝ} (hlam : 0 < lam)
    (hx : 0 < x) :
    (Real.sqrt (laguerreWeightDensity α x))⁻¹ * Real.sqrt (gammaPDFReal (|α| + 1) (2 * lam) x) =
      gammaToLaguerreScale α lam x := by
  have h1 := inv_sqrt_gammaPDF_mul_sqrt_laguerreWeight α hlam hx
  have h2 := gammaToLaguerreScale_mul_laguerreToGammaScale α hlam hx
  have hinv : (laguerreToGammaScale α lam x)⁻¹ = gammaToLaguerreScale α lam x :=
    (eq_inv_of_mul_eq_one_left h2).symm
  rw [← hinv, ← h1, mul_inv_rev, inv_inv]

private lemma ae_pos_laguerreWeightDensity_Ioi (α : ℝ) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 < laguerreWeightDensity α x :=
  (ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) ↦ by
    rw [laguerreWeightDensity_apply, ite_eq_left hx]
    exact Real.rpow_pos_of_pos hx α

private lemma ae_pos_gammaPDFReal_Ioi (α : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 < gammaPDFReal (|α| + 1) (2 * lam) x :=
  (ae_restrict_mem measurableSet_Ioi).mono fun _ hx ↦
    ProbabilityTheory.gammaPDFReal_pos (by positivity) (by positivity) hx

private lemma gammaMeasure_eq_Ioi_withDensity_ofReal (r rate : ℝ) :
    gammaMeasure r rate =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        fun x ↦ ENNReal.ofReal (gammaPDFReal r rate x) :=
  TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi r rate

private lemma ae_gammaMeasure_iff_restrict_Ioi {r rate : ℝ} (hr : 0 < r) (hrate : 0 < rate)
    {P : ℝ → Prop} :
    (∀ᵐ x ∂(gammaMeasure r rate), P x) ↔ (∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), P x) := by
  rw [gammaMeasure_eq_Ioi_withDensity_ofReal r rate,
    ae_withDensity_iff (measurable_gammaPDFReal r rate).ennreal_ofReal]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun _ hx _ ↦ hx⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi, h] with x hx hP
  exact hP (ENNReal.ofReal_pos.mpr (ProbabilityTheory.gammaPDFReal_pos hr hrate hx)).ne'

private lemma ae_laguerreWeight_iff_restrict_Ioi (α : ℝ) {P : ℝ → Prop} :
    (∀ᵐ x ∂(laguerreWeight α), P x) ↔ (∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), P x) := by
  rw [ae_laguerreWeight_iff_pos, ae_restrict_iff' measurableSet_Ioi]
  rfl

/-- Unitary `𝕜`-linear isometric equivalence between the weighted Hilbert space
$L^2_{\omega^\alpha}(\mathbb{R}^+)$ and the Gamma-weighted space
$L^2(\mathrm{Gamma}(|\alpha| + 1, 2\lambda))$ for $\alpha \in \mathbb{R}$ and $\lambda > 0$. -/
def laguerreWeightEquivGamma (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Lp 𝕜 2 (laguerreWeight α) ≃ₗᵢ[𝕜] Lp 𝕜 2 (gammaMeasure (|α| + 1) (2 * lam)) :=
  (TauCeti.castLpₗᵢ (𝕜 := 𝕜) (laguerreWeight_eq_Ioi_withDensity α)).trans <|
    (TauCeti.weightL2Isometry 𝕜 (E := 𝕜) (volume.restrict (Ioi (0 : ℝ)))
      (laguerreWeightDensity α) (ae_pos_laguerreWeightDensity_Ioi α)
      (measurable_laguerreWeightDensity α).aemeasurable).trans <|
    (TauCeti.weightL2Isometry 𝕜 (E := 𝕜) (volume.restrict (Ioi (0 : ℝ)))
      (gammaPDFReal (|α| + 1) (2 * lam)) (ae_pos_gammaPDFReal_Ioi α hlam)
      (measurable_gammaPDFReal (|α| + 1) (2 * lam)).aemeasurable).symm.trans <|
    (TauCeti.castLpₗᵢ (𝕜 := 𝕜)
      (gammaMeasure_eq_Ioi_withDensity_ofReal (|α| + 1) (2 * lam))).symm

/-- Almost-everywhere evaluation of `laguerreWeightEquivGamma` under
`gammaMeasure (|α| + 1) (2 * lam)`. -/
theorem coeFn_laguerreWeightEquivGamma (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (f : Lp 𝕜 2 (laguerreWeight α)) :
    ⇑(laguerreWeightEquivGamma 𝕜 α hlam f) =ᵐ[gammaMeasure (|α| + 1) (2 * lam)]
      fun x ↦ laguerreToGammaScale α lam x • f x := by
  change ∀ᵐ x ∂(gammaMeasure (|α| + 1) (2 * lam)), _ = _
  rw [ae_gammaMeasure_iff_restrict_Ioi (by positivity) (by positivity)]
  let f₁ := TauCeti.castLpₗᵢ (𝕜 := 𝕜) (laguerreWeight_eq_Ioi_withDensity α) f
  let e₁ := TauCeti.weightL2Isometry 𝕜 (E := 𝕜) (volume.restrict (Ioi (0 : ℝ)))
    (laguerreWeightDensity α) (ae_pos_laguerreWeightDensity_Ioi α)
    (measurable_laguerreWeightDensity α).aemeasurable
  let e₂ := TauCeti.weightL2Isometry 𝕜 (E := 𝕜) (volume.restrict (Ioi (0 : ℝ)))
    (gammaPDFReal (|α| + 1) (2 * lam)) (ae_pos_gammaPDFReal_Ioi α hlam)
    (measurable_gammaPDFReal (|α| + 1) (2 * lam)).aemeasurable
  have h1 := TauCeti.coeFn_weightL2Isometry 𝕜 (volume.restrict (Ioi (0 : ℝ)))
    (laguerreWeightDensity α) (ae_pos_laguerreWeightDensity_Ioi α)
    (measurable_laguerreWeightDensity α).aemeasurable f₁
  have h2 := TauCeti.coeFn_weightL2Isometry_symm 𝕜 (volume.restrict (Ioi (0 : ℝ)))
    (gammaPDFReal (|α| + 1) (2 * lam)) (ae_pos_gammaPDFReal_Ioi α hlam)
    (measurable_gammaPDFReal (|α| + 1) (2 * lam)).aemeasurable (e₁ f₁)
  filter_upwards [ae_restrict_mem measurableSet_Ioi, h1, h2] with x hx hx1 hx2
  change ((TauCeti.castLpₗᵢ (𝕜 := 𝕜)
      (gammaMeasure_eq_Ioi_withDensity_ofReal (|α| + 1) (2 * lam))).symm
    (e₂.symm (e₁ f₁)) : ℝ → 𝕜) x = _
  rw [TauCeti.castLpₗᵢ_symm, TauCeti.coeFn_castLpₗᵢ, hx2, hx1,
    TauCeti.coeFn_castLpₗᵢ, smul_smul, inv_sqrt_gammaPDF_mul_sqrt_laguerreWeight α hlam hx]

/-- Almost-everywhere evaluation of `(laguerreWeightEquivGamma 𝕜 α hlam).symm` under
`laguerreWeight α`. -/
theorem coeFn_laguerreWeightEquivGamma_symm (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (g : Lp 𝕜 2 (gammaMeasure (|α| + 1) (2 * lam))) :
    ⇑((laguerreWeightEquivGamma 𝕜 α hlam).symm g) =ᵐ[laguerreWeight α]
      fun x ↦ gammaToLaguerreScale α lam x • g x := by
  change ∀ᵐ x ∂(laguerreWeight α), _ = _
  rw [ae_laguerreWeight_iff_restrict_Ioi]
  let g₁ := TauCeti.castLpₗᵢ (𝕜 := 𝕜)
    (gammaMeasure_eq_Ioi_withDensity_ofReal (|α| + 1) (2 * lam)) g
  let e₁ := TauCeti.weightL2Isometry 𝕜 (E := 𝕜) (volume.restrict (Ioi (0 : ℝ)))
    (laguerreWeightDensity α) (ae_pos_laguerreWeightDensity_Ioi α)
    (measurable_laguerreWeightDensity α).aemeasurable
  let e₂ := TauCeti.weightL2Isometry 𝕜 (E := 𝕜) (volume.restrict (Ioi (0 : ℝ)))
    (gammaPDFReal (|α| + 1) (2 * lam)) (ae_pos_gammaPDFReal_Ioi α hlam)
    (measurable_gammaPDFReal (|α| + 1) (2 * lam)).aemeasurable
  have h1 := TauCeti.coeFn_weightL2Isometry 𝕜 (volume.restrict (Ioi (0 : ℝ)))
    (gammaPDFReal (|α| + 1) (2 * lam)) (ae_pos_gammaPDFReal_Ioi α hlam)
    (measurable_gammaPDFReal (|α| + 1) (2 * lam)).aemeasurable g₁
  have h2 := TauCeti.coeFn_weightL2Isometry_symm 𝕜 (volume.restrict (Ioi (0 : ℝ)))
    (laguerreWeightDensity α) (ae_pos_laguerreWeightDensity_Ioi α)
    (measurable_laguerreWeightDensity α).aemeasurable (e₂ g₁)
  filter_upwards [ae_restrict_mem measurableSet_Ioi, h1, h2] with x hx hx1 hx2
  change ((TauCeti.castLpₗᵢ (𝕜 := 𝕜) (laguerreWeight_eq_Ioi_withDensity α)).symm
    (e₁.symm (e₂ g₁)) : ℝ → 𝕜) x = _
  rw [TauCeti.castLpₗᵢ_symm, TauCeti.coeFn_castLpₗᵢ, hx2, hx1,
    TauCeti.coeFn_castLpₗᵢ, smul_smul, inv_sqrt_laguerreWeight_mul_sqrt_gammaPDF α hlam hx]

end WeightIsometry

section GLFBasisAndLp

/-- Strict positivity of the GLF squared-norm constant $\gamma_n^{a, \lambda}$ for $a > -1$ and
$\lambda > 0$. -/
theorem laguerreNormConst_pos {a lam : ℝ} (ha : -1 < a) (hlam : 0 < lam) (n : ℕ) :
    0 < laguerreNormConst a lam n := by
  have h2lam : 0 < 2 * lam := by positivity
  have hna : 0 < (n : ℝ) + a + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnf : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [laguerreNormConst_def]
  exact div_pos (Real.Gamma_pos_of_pos hna) (mul_pos (Real.rpow_pos_of_pos h2lam _) hnf)

/-- Complete orthonormal Hilbert basis of generalized Laguerre functions in
`Lp 𝕜 2 (laguerreWeight α)` for $\alpha \in \mathbb{R}$ and $\lambda > 0$, obtained by
transporting `Polynomial.laguerreHilbertBasis` across `(laguerreWeightEquivGamma 𝕜 α hlam).symm`.
-/
def glfHilbertBasis (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    HilbertBasis ℕ 𝕜 (Lp 𝕜 2 (laguerreWeight α)) :=
  (Polynomial.laguerreHilbertBasis 𝕜 (by positivity : 0 < |α| + 1)
    (by positivity : 0 < 2 * lam)).mapₗᵢ (laguerreWeightEquivGamma 𝕜 α hlam).symm

/-- Definitional expansion of `glfHilbertBasis`. -/
theorem glfHilbertBasis_def (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    glfHilbertBasis 𝕜 α hlam =
      (Polynomial.laguerreHilbertBasis 𝕜 (by positivity : 0 < |α| + 1)
        (by positivity : 0 < 2 * lam)).mapₗᵢ (laguerreWeightEquivGamma 𝕜 α hlam).symm := by rfl

@[simp]
theorem glfHilbertBasis_apply (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    glfHilbertBasis 𝕜 α hlam n =
      (laguerreWeightEquivGamma 𝕜 α hlam).symm
        (Polynomial.laguerreHilbertBasis 𝕜 (by positivity : 0 < |α| + 1)
          (by positivity : 0 < 2 * lam) n) := by
  rw [glfHilbertBasis_def, HilbertBasis.mapₗᵢ_apply]

private lemma gammaToLaguerreScale_mul_orthonormalLaguerrePoly (α : ℝ) {lam x : ℝ} (hlam : 0 < lam)
    (hx : 0 < x) (n : ℕ) :
    gammaToLaguerreScale α lam x *
        (Polynomial.orthonormalLaguerrePoly (|α| + 1) (2 * lam) n).eval x =
      ((-1 : ℝ) ^ n / Real.sqrt (laguerreNormConst |α| lam n)) * genLaguerreFun α lam n x := by
  have hr : 0 < |α| + 1 := by positivity
  have h2lam : 0 < 2 * lam := by positivity
  have hα_gt : -1 < |α| := by linarith [abs_nonneg α]
  have hG_pos : 0 < Real.Gamma (|α| + 1) / (2 * lam) ^ (|α| + 1) :=
    div_pos (Real.Gamma_pos_of_pos hr) (Real.rpow_pos_of_pos h2lam _)
  have hnorm_eq : (Real.Gamma (|α| + 1) / (2 * lam) ^ (|α| + 1)) *
      Ring.choose ((n : ℝ) + (|α| + 1) - 1) n = laguerreNormConst |α| lam n := by
    have hG := Polynomial.Gamma_add_nat_add_one_div_factorial hα_gt n
    rw [show |α| + (n : ℝ) + 1 = (n : ℝ) + |α| + 1 by ring,
      show |α| + (n : ℝ) = (n : ℝ) + (|α| + 1) - 1 by ring] at hG
    rw [laguerreNormConst_def]
    calc (Real.Gamma (|α| + 1) / (2 * lam) ^ (|α| + 1)) *
            Ring.choose ((n : ℝ) + (|α| + 1) - 1) n
        = (Real.Gamma (|α| + 1) * Ring.choose ((n : ℝ) + (|α| + 1) - 1) n) /
            (2 * lam) ^ (|α| + 1) := by ring
      _ = (Real.Gamma ((n : ℝ) + |α| + 1) / (n ! : ℝ)) / (2 * lam) ^ (|α| + 1) := by rw [← hG]
      _ = Real.Gamma ((n : ℝ) + |α| + 1) / ((2 * lam) ^ (|α| + 1) * (n ! : ℝ)) := by
          rw [div_div, mul_comm]
  have hsqrt : (Real.sqrt (Real.Gamma (|α| + 1) / (2 * lam) ^ (|α| + 1)))⁻¹ *
      ((-1 : ℝ) ^ n / Real.sqrt (Ring.choose ((n : ℝ) + (|α| + 1) - 1) n)) =
      (-1 : ℝ) ^ n / Real.sqrt (laguerreNormConst |α| lam n) := by
    rw [← hnorm_eq, Real.sqrt_mul hG_pos.le]
    ring
  have hglf : (if α < 0 then x ^ (-α) * Real.exp (-lam * x) else Real.exp (-lam * x)) *
      (Polynomial.genLaguerre ℝ |α| n).eval (2 * lam * x) = genLaguerreFun α lam n x := by
    by_cases hα : α < 0
    · simp [hα, abs_of_neg hα]
    · simp [hα, abs_of_nonneg (not_lt.mp hα), genLaguerreFun_of_nonneg (not_lt.mp hα)]
  rw [gammaToLaguerreScale_apply, ite_eq_left hx, Polynomial.orthonormalLaguerrePoly_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X,
    add_sub_cancel_right]
  calc (Real.sqrt (Real.Gamma (|α| + 1) / (2 * lam) ^ (|α| + 1)))⁻¹ *
          (if α < 0 then x ^ (-α) * Real.exp (-lam * x) else Real.exp (-lam * x)) *
          ((-1 : ℝ) ^ n / Real.sqrt (Ring.choose ((n : ℝ) + (|α| + 1) - 1) n) *
            (Polynomial.genLaguerre ℝ |α| n).eval (2 * lam * x))
      = ((Real.sqrt (Real.Gamma (|α| + 1) / (2 * lam) ^ (|α| + 1)))⁻¹ *
          ((-1 : ℝ) ^ n / Real.sqrt (Ring.choose ((n : ℝ) + (|α| + 1) - 1) n))) *
          ((if α < 0 then x ^ (-α) * Real.exp (-lam * x) else Real.exp (-lam * x)) *
            (Polynomial.genLaguerre ℝ |α| n).eval (2 * lam * x)) := by ring
    _ = ((-1 : ℝ) ^ n / Real.sqrt (laguerreNormConst |α| lam n)) * genLaguerreFun α lam n x := by
        rw [hsqrt, hglf]

/-- Almost-everywhere evaluation of `glfHilbertBasis` under `laguerreWeight α`. -/
theorem coeFn_glfHilbertBasis (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (n : ℕ) :
    (glfHilbertBasis 𝕜 α hlam n : ℝ → 𝕜) =ᵐ[laguerreWeight α]
      fun x ↦ algebraMap ℝ 𝕜
        (((-1 : ℝ) ^ n / Real.sqrt (laguerreNormConst |α| lam n)) *
          genLaguerreFun α lam n x) := by
  rw [glfHilbertBasis_apply]
  have hlag : ⇑(Polynomial.laguerreHilbertBasis 𝕜 (by positivity : 0 < |α| + 1)
        (by positivity : 0 < 2 * lam) n) =ᵐ[laguerreWeight α]
      fun x ↦ algebraMap ℝ 𝕜
        ((Polynomial.orthonormalLaguerrePoly (|α| + 1) (2 * lam) n).eval x) := by
    change ∀ᵐ x ∂(laguerreWeight α), _ = _
    rw [ae_laguerreWeight_iff_restrict_Ioi,
      ← ae_gammaMeasure_iff_restrict_Ioi (by positivity : 0 < |α| + 1)
        (by positivity : 0 < 2 * lam)]
    exact Polynomial.coeFn_laguerreHilbertBasis 𝕜 (by positivity : 0 < |α| + 1)
      (by positivity : 0 < 2 * lam) n
  filter_upwards [ae_pos_laguerreWeight α,
    coeFn_laguerreWeightEquivGamma_symm 𝕜 α hlam _, hlag] with x hx hsymm hpoly
  rw [hsymm, hpoly, Algebra.smul_def, ← map_mul,
    gammaToLaguerreScale_mul_orthonormalLaguerrePoly α hlam hx n]

/-- Every generalized Laguerre function belongs to `Lp 𝕜 2 (laguerreWeight α)` for
$\alpha \in \mathbb{R}$ and $\lambda > 0$. -/
theorem memLp_genLaguerreFun (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (n : ℕ) :
    MemLp (fun x ↦ algebraMap ℝ 𝕜 (genLaguerreFun α lam n x)) 2 (laguerreWeight α) := by
  have hγ : 0 < laguerreNormConst |α| lam n :=
    laguerreNormConst_pos (by linarith [abs_nonneg α]) hlam n
  have hrt : Real.sqrt (laguerreNormConst |α| lam n) ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  set c : 𝕜 := algebraMap ℝ 𝕜 ((-1 : ℝ) ^ n * Real.sqrt (laguerreNormConst |α| lam n))
  refine (Lp.memLp (c • glfHilbertBasis 𝕜 α hlam n)).ae_eq ?_
  filter_upwards [Lp.coeFn_smul c (glfHilbertBasis 𝕜 α hlam n),
    coeFn_glfHilbertBasis 𝕜 α hlam n] with x hsm hx
  rw [hsm, Pi.smul_apply, hx, smul_eq_mul, ← map_mul]
  congr 1
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc ((-1 : ℝ) ^ n * Real.sqrt (laguerreNormConst |α| lam n)) *
          ((-1 : ℝ) ^ n / Real.sqrt (laguerreNormConst |α| lam n) * genLaguerreFun α lam n x)
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
          (Real.sqrt (laguerreNormConst |α| lam n) / Real.sqrt (laguerreNormConst |α| lam n)) *
          genLaguerreFun α lam n x := by ring
    _ = genLaguerreFun α lam n x := by rw [hsign, div_self hrt, one_mul, one_mul]

/-- The $n$-th generalized Laguerre function $\mathcal{L}_n^{(\alpha, \lambda)}$ as an element of
`Lp 𝕜 2 (laguerreWeight α)`. -/
def genLaguerreFunLp (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    Lp 𝕜 2 (laguerreWeight α) :=
  (memLp_genLaguerreFun 𝕜 α hlam n).toLp
    (fun x ↦ algebraMap ℝ 𝕜 (genLaguerreFun α lam n x))

/-- Unapplied definitional expansion of `genLaguerreFunLp`. -/
theorem genLaguerreFunLp_def (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    genLaguerreFunLp 𝕜 α hlam = fun n ↦
      (memLp_genLaguerreFun 𝕜 α hlam n).toLp
        (fun x ↦ algebraMap ℝ 𝕜 (genLaguerreFun α lam n x)) := by rfl

/-- Almost-everywhere evaluation of `genLaguerreFunLp` under `laguerreWeight α`. -/
theorem coeFn_genLaguerreFunLp (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (n : ℕ) :
    (genLaguerreFunLp 𝕜 α hlam n : ℝ → 𝕜) =ᵐ[laguerreWeight α]
      fun x ↦ algebraMap ℝ 𝕜 (genLaguerreFun α lam n x) := by
  rw [genLaguerreFunLp_def]
  exact (memLp_genLaguerreFun 𝕜 α hlam n).coeFn_toLp

/-- Relation expressing the $n$-th orthonormal Hilbert-basis element `glfHilbertBasis` as a scalar
multiple of `genLaguerreFunLp`. -/
theorem glfHilbertBasis_apply_eq_smul_genLaguerreFunLp (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (n : ℕ) :
    glfHilbertBasis 𝕜 α hlam n =
      (algebraMap ℝ 𝕜 ((-1 : ℝ) ^ n / Real.sqrt (laguerreNormConst |α| lam n))) •
        genLaguerreFunLp 𝕜 α hlam n := by
  apply Lp.ext
  filter_upwards [coeFn_glfHilbertBasis 𝕜 α hlam n,
    Lp.coeFn_smul (algebraMap ℝ 𝕜 ((-1 : ℝ) ^ n / Real.sqrt (laguerreNormConst |α| lam n)))
      (genLaguerreFunLp 𝕜 α hlam n),
    coeFn_genLaguerreFunLp 𝕜 α hlam n] with x hb hsm hglf
  rw [hb, hsm, Pi.smul_apply, hglf, smul_eq_mul, ← map_mul]

/-- Inverse scalar relation expressing `genLaguerreFunLp` in terms of `glfHilbertBasis`. -/
theorem genLaguerreFunLp_eq_smul_glfHilbertBasis (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (n : ℕ) :
    genLaguerreFunLp 𝕜 α hlam n =
      (algebraMap ℝ 𝕜 ((-1 : ℝ) ^ n * Real.sqrt (laguerreNormConst |α| lam n))) •
        glfHilbertBasis 𝕜 α hlam n := by
  have hγ : 0 < laguerreNormConst |α| lam n :=
    laguerreNormConst_pos (by linarith [abs_nonneg α]) hlam n
  have hrt : Real.sqrt (laguerreNormConst |α| lam n) ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [glfHilbertBasis_apply_eq_smul_genLaguerreFunLp, smul_smul, ← map_mul]
  have hprod : ((-1 : ℝ) ^ n * Real.sqrt (laguerreNormConst |α| lam n)) *
      ((-1 : ℝ) ^ n / Real.sqrt (laguerreNormConst |α| lam n)) = 1 := by
    calc ((-1 : ℝ) ^ n * Real.sqrt (laguerreNormConst |α| lam n)) *
            ((-1 : ℝ) ^ n / Real.sqrt (laguerreNormConst |α| lam n))
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
            (Real.sqrt (laguerreNormConst |α| lam n) /
              Real.sqrt (laguerreNormConst |α| lam n)) := by ring
      _ = 1 := by rw [hsign, div_self hrt, one_mul]
  rw [hprod, map_one, one_smul]

/-- Weighted `L²` inner product of `genLaguerreFunLp`:
`⟪genLaguerreFunLp 𝕜 α hlam n, genLaguerreFunLp 𝕜 α hlam m⟫_𝕜 =
if n = m then algebraMap ℝ 𝕜 (laguerreNormConst |α| lam n) else 0`. -/
theorem inner_genLaguerreFunLp (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (n m : ℕ) :
    ⟪genLaguerreFunLp 𝕜 α hlam n, genLaguerreFunLp 𝕜 α hlam m⟫_𝕜 =
      if n = m then algebraMap ℝ 𝕜 (laguerreNormConst |α| lam n) else 0 := by
  rw [genLaguerreFunLp_eq_smul_glfHilbertBasis 𝕜 α hlam n,
    genLaguerreFunLp_eq_smul_glfHilbertBasis 𝕜 α hlam m, inner_smul_left, inner_smul_right]
  have horth : ⟪glfHilbertBasis 𝕜 α hlam n, glfHilbertBasis 𝕜 α hlam m⟫_𝕜 =
      if n = m then 1 else 0 :=
    orthonormal_iff_ite.mp (glfHilbertBasis 𝕜 α hlam).orthonormal n m
  rw [horth]
  split_ifs with hnm
  · subst hnm
    have hγ : 0 ≤ laguerreNormConst |α| lam n :=
      (laguerreNormConst_pos (by linarith [abs_nonneg α]) hlam n).le
    have hconj : (starRingEnd 𝕜)
        ((algebraMap ℝ 𝕜) ((-1 : ℝ) ^ n * Real.sqrt (laguerreNormConst |α| lam n))) =
        (algebraMap ℝ 𝕜) ((-1 : ℝ) ^ n * Real.sqrt (laguerreNormConst |α| lam n)) := by
      rw [RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal]
    rw [hconj, mul_one, ← map_mul]
    congr 1
    have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc ((-1 : ℝ) ^ n * Real.sqrt (laguerreNormConst |α| lam n)) *
            ((-1 : ℝ) ^ n * Real.sqrt (laguerreNormConst |α| lam n))
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (Real.sqrt (laguerreNormConst |α| lam n) ^ 2) := by
          ring
      _ = laguerreNormConst |α| lam n := by rw [hsign, Real.sq_sqrt hγ, one_mul]
  · simp

/-- Exact squared weighted `L²` norm of `genLaguerreFunLp`:
`‖genLaguerreFunLp 𝕜 α hlam n‖ ^ 2 = laguerreNormConst |α| lam n`. -/
theorem norm_sq_genLaguerreFunLp (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (n : ℕ) :
    ‖genLaguerreFunLp 𝕜 α hlam n‖ ^ 2 = laguerreNormConst |α| lam n := by
  have hγ : 0 ≤ laguerreNormConst |α| lam n :=
    (laguerreNormConst_pos (by linarith [abs_nonneg α]) hlam n).le
  rw [genLaguerreFunLp_eq_smul_glfHilbertBasis, norm_smul,
    (glfHilbertBasis 𝕜 α hlam).orthonormal.1 n, mul_one, RCLike.algebraMap_eq_ofReal,
    RCLike.norm_ofReal, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hγ]

end GLFBasisAndLp

section ExpansionAndParseval

/-- Fourier–Laguerre expansion coefficient
$\hat{u}_n = \big(u, \mathcal{L}_n^{(\alpha, \lambda)}\big)_{\omega^\alpha} /
\gamma_n^{|\alpha|, \lambda}$ of $u \in L^2_{\omega^\alpha}(\mathbb{R}^+)$. -/
def glfCoeff (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (u : Lp 𝕜 2 (laguerreWeight α)) (n : ℕ) : 𝕜 :=
  ⟪genLaguerreFunLp 𝕜 α hlam n, u⟫_𝕜 / algebraMap ℝ 𝕜 (laguerreNormConst |α| lam n)

/-- Unapplied definitional expansion of `glfCoeff`. -/
theorem glfCoeff_def (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (u : Lp 𝕜 2 (laguerreWeight α)) :
    glfCoeff 𝕜 α hlam u = fun n ↦
      ⟪genLaguerreFunLp 𝕜 α hlam n, u⟫_𝕜 / algebraMap ℝ 𝕜 (laguerreNormConst |α| lam n) := by rfl

@[simp]
theorem glfCoeff_apply (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (u : Lp 𝕜 2 (laguerreWeight α)) (n : ℕ) :
    glfCoeff 𝕜 α hlam u n =
      ⟪genLaguerreFunLp 𝕜 α hlam n, u⟫_𝕜 / algebraMap ℝ 𝕜 (laguerreNormConst |α| lam n) := by rfl

/-- Conjugate-symmetric inner-product form of `glfCoeff`, matching the convention
$(u, v)_{\omega^\alpha} = \int u \overline{v} \omega^\alpha$ where the first slot is linear. -/
theorem glfCoeff_eq_conj_inner (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (u : Lp 𝕜 2 (laguerreWeight α)) (n : ℕ) :
    glfCoeff 𝕜 α hlam u n =
      starRingEnd 𝕜 ⟪u, genLaguerreFunLp 𝕜 α hlam n⟫_𝕜 /
        algebraMap ℝ 𝕜 (laguerreNormConst |α| lam n) := by
  rw [glfCoeff_apply, inner_conj_symm]

/-- Real inner-product form of `glfCoeff` when `𝕜 = ℝ`. -/
theorem glfCoeff_real_eq_inner (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (u : Lp ℝ 2 (laguerreWeight α)) (n : ℕ) :
    glfCoeff ℝ α hlam u n =
      ⟪u, genLaguerreFunLp ℝ α hlam n⟫_ℝ / laguerreNormConst |α| lam n := by
  simp [glfCoeff_apply, real_inner_comm]

/-- Explicit half-line Lebesgue integral formula for `⟪genLaguerreFunLp 𝕜 α hlam n, u⟫_𝕜`. -/
theorem inner_genLaguerreFunLp_eq_setIntegral (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (u : Lp 𝕜 2 (laguerreWeight α)) (n : ℕ) :
    ⟪genLaguerreFunLp 𝕜 α hlam n, u⟫_𝕜 =
      ∫ x in Ioi (0 : ℝ), u x * algebraMap ℝ 𝕜 (genLaguerreFun α lam n x * x ^ α) := by
  let f : ℝ → 𝕜 := u
  change ⟪genLaguerreFunLp 𝕜 α hlam n, u⟫_𝕜 =
    ∫ x in Ioi (0 : ℝ), f x * algebraMap ℝ 𝕜 (genLaguerreFun α lam n x * x ^ α)
  rw [MeasureTheory.L2.inner_def]
  have hcongr : ∫ x : ℝ, ⟪(genLaguerreFunLp 𝕜 α hlam n : ℝ → 𝕜) x, f x⟫_𝕜
        ∂(laguerreWeight α) =
      ∫ x : ℝ, f x * algebraMap ℝ 𝕜 (genLaguerreFun α lam n x) ∂(laguerreWeight α) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_genLaguerreFunLp 𝕜 α hlam n] with x hx
    rw [hx, RCLike.inner_apply, RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal]
  change (∫ x : ℝ, ⟪(genLaguerreFunLp 𝕜 α hlam n : ℝ → 𝕜) x, f x⟫_𝕜 ∂(laguerreWeight α)) = _
  rw [hcongr, laguerreWeight_eq_Ioi_withDensity,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_laguerreWeightDensity α).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_ae measurableSet_Ioi
    (Filter.Eventually.of_forall fun x (hx : 0 < x) ↦ ?_)
  rw [ENNReal.toReal_ofReal (laguerreWeightDensity_nonneg α x), laguerreWeightDensity_apply,
    ite_eq_left hx, Algebra.smul_def, map_mul]
  ring

/-- Explicit half-line Lebesgue integral formula for `glfCoeff`:
$\hat{u}_n = \frac{1}{\gamma_n^{|\alpha|, \lambda}} \int_0^\infty u(x)
\mathcal{L}_n^{(\alpha, \lambda)}(x) x^\alpha\,\mathrm{d}x$. -/
theorem glfCoeff_eq_setIntegral (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (u : Lp 𝕜 2 (laguerreWeight α)) (n : ℕ) :
    glfCoeff 𝕜 α hlam u n =
      (∫ x in Ioi (0 : ℝ), u x * algebraMap ℝ 𝕜 (genLaguerreFun α lam n x * x ^ α)) /
        algebraMap ℝ 𝕜 (laguerreNormConst |α| lam n) := by
  rw [glfCoeff_apply, inner_genLaguerreFunLp_eq_setIntegral]

/-- Relation between the orthonormal `glfHilbertBasis` coordinate
`⟪glfHilbertBasis 𝕜 α hlam n, u⟫_𝕜` and `glfCoeff 𝕜 α hlam u n`. -/
theorem inner_glfHilbertBasis_eq_mul_glfCoeff (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (u : Lp 𝕜 2 (laguerreWeight α)) (n : ℕ) :
    ⟪glfHilbertBasis 𝕜 α hlam n, u⟫_𝕜 =
      algebraMap ℝ 𝕜 ((-1 : ℝ) ^ n * Real.sqrt (laguerreNormConst |α| lam n)) *
        glfCoeff 𝕜 α hlam u n := by
  have hγ : 0 < laguerreNormConst |α| lam n :=
    laguerreNormConst_pos (by linarith [abs_nonneg α]) hlam n
  have hrt : Real.sqrt (laguerreNormConst |α| lam n) ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  have hconj : (starRingEnd 𝕜)
      ((algebraMap ℝ 𝕜) ((-1 : ℝ) ^ n / Real.sqrt (laguerreNormConst |α| lam n))) =
      (algebraMap ℝ 𝕜) ((-1 : ℝ) ^ n / Real.sqrt (laguerreNormConst |α| lam n)) := by
    rw [RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal]
  have hsc : algebraMap ℝ 𝕜 ((-1 : ℝ) ^ n / Real.sqrt (laguerreNormConst |α| lam n)) =
      algebraMap ℝ 𝕜 ((-1 : ℝ) ^ n * Real.sqrt (laguerreNormConst |α| lam n)) /
        algebraMap ℝ 𝕜 (laguerreNormConst |α| lam n) := by
    rw [← map_div₀]
    congr 1
    calc (-1 : ℝ) ^ n / Real.sqrt (laguerreNormConst |α| lam n)
        = ((-1 : ℝ) ^ n * Real.sqrt (laguerreNormConst |α| lam n)) /
            (Real.sqrt (laguerreNormConst |α| lam n) ^ 2) := by
          field_simp [hrt]
      _ = ((-1 : ℝ) ^ n * Real.sqrt (laguerreNormConst |α| lam n)) /
            laguerreNormConst |α| lam n := by
          rw [Real.sq_sqrt hγ.le]
  rw [glfHilbertBasis_apply_eq_smul_genLaguerreFunLp, inner_smul_left, hconj, hsc, glfCoeff_apply]
  ring

private lemma repr_smul_glfHilbertBasis_eq (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (u : Lp 𝕜 2 (laguerreWeight α)) (n : ℕ) :
    (glfHilbertBasis 𝕜 α hlam).repr u n • glfHilbertBasis 𝕜 α hlam n =
      glfCoeff 𝕜 α hlam u n • genLaguerreFunLp 𝕜 α hlam n := by
  have hγ : 0 < laguerreNormConst |α| lam n :=
    laguerreNormConst_pos (by linarith [abs_nonneg α]) hlam n
  have hrt : Real.sqrt (laguerreNormConst |α| lam n) ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [HilbertBasis.repr_apply_apply, inner_glfHilbertBasis_eq_mul_glfCoeff,
    glfHilbertBasis_apply_eq_smul_genLaguerreFunLp, smul_smul]
  congr 1
  calc (algebraMap ℝ 𝕜 ((-1 : ℝ) ^ n * Real.sqrt (laguerreNormConst |α| lam n)) *
          glfCoeff 𝕜 α hlam u n) *
          algebraMap ℝ 𝕜 ((-1 : ℝ) ^ n / Real.sqrt (laguerreNormConst |α| lam n))
      = glfCoeff 𝕜 α hlam u n *
          (algebraMap ℝ 𝕜 ((-1 : ℝ) ^ n * Real.sqrt (laguerreNormConst |α| lam n)) *
            algebraMap ℝ 𝕜 ((-1 : ℝ) ^ n / Real.sqrt (laguerreNormConst |α| lam n))) := by
        ring
    _ = glfCoeff 𝕜 α hlam u n *
          algebraMap ℝ 𝕜 (((-1 : ℝ) ^ n * Real.sqrt (laguerreNormConst |α| lam n)) *
            ((-1 : ℝ) ^ n / Real.sqrt (laguerreNormConst |α| lam n))) := by
        rw [← map_mul]
    _ = glfCoeff 𝕜 α hlam u n := by
        have h1 : ((-1 : ℝ) ^ n * Real.sqrt (laguerreNormConst |α| lam n)) *
            ((-1 : ℝ) ^ n / Real.sqrt (laguerreNormConst |α| lam n)) = 1 := by
          calc ((-1 : ℝ) ^ n * Real.sqrt (laguerreNormConst |α| lam n)) *
                  ((-1 : ℝ) ^ n / Real.sqrt (laguerreNormConst |α| lam n))
              = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
                  (Real.sqrt (laguerreNormConst |α| lam n) /
                    Real.sqrt (laguerreNormConst |α| lam n)) := by ring
            _ = 1 := by rw [hsign, div_self hrt, one_mul]
        rw [h1, map_one, mul_one]

/-- Fourier–Laguerre `L²` series expansion of $u \in L^2_{\omega^\alpha}(\mathbb{R}^+)$:
$u = \sum_{n = 0}^\infty \hat{u}_n \mathcal{L}_n^{(\alpha, \lambda)}$. -/
theorem hasSum_glfCoeff_smul_genLaguerreFunLp (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (u : Lp 𝕜 2 (laguerreWeight α)) :
    HasSum (fun n : ℕ ↦ glfCoeff 𝕜 α hlam u n • genLaguerreFunLp 𝕜 α hlam n) u := by
  simpa only [repr_smul_glfHilbertBasis_eq] using (glfHilbertBasis 𝕜 α hlam).hasSum_repr u

private lemma norm_sq_inner_glfHilbertBasis (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (u : Lp 𝕜 2 (laguerreWeight α)) (n : ℕ) :
    ‖⟪glfHilbertBasis 𝕜 α hlam n, u⟫_𝕜‖ ^ 2 =
      ‖glfCoeff 𝕜 α hlam u n‖ ^ 2 * laguerreNormConst |α| lam n := by
  have hγ : 0 ≤ laguerreNormConst |α| lam n :=
    (laguerreNormConst_pos (by linarith [abs_nonneg α]) hlam n).le
  rw [inner_glfHilbertBasis_eq_mul_glfCoeff, norm_mul, mul_pow, RCLike.algebraMap_eq_ofReal,
    RCLike.norm_ofReal, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hγ, mul_comm]

/-- Parseval's identity for the generalized Laguerre expansion in
`Lp 𝕜 2 (laguerreWeight α)`:
$\sum_{n = 0}^\infty |\hat{u}_n|^2 \gamma_n^{|\alpha|, \lambda} = \|u\|_{\omega^\alpha}^2$. -/
theorem hasSum_norm_glfCoeff_sq (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (u : Lp 𝕜 2 (laguerreWeight α)) :
    HasSum (fun n : ℕ ↦ ‖glfCoeff 𝕜 α hlam u n‖ ^ 2 * laguerreNormConst |α| lam n) (‖u‖ ^ 2) := by
  simpa only [norm_sq_inner_glfHilbertBasis] using
    (glfHilbertBasis 𝕜 α hlam).hasSum_norm_sq_inner u

end ExpansionAndParseval

section SubspaceAndProjection

/-- Finite-dimensional generalized Laguerre approximation subspace of degree at most $N$:
$\mathrm{span}_𝕜\{\mathcal{L}_n^{(\alpha, \lambda)} : 0 \le n \le N\} \subset
L^2_{\omega^\alpha}(\mathbb{R}^+)$. -/
def glfSubspace (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    Submodule 𝕜 (Lp 𝕜 2 (laguerreWeight α)) :=
  Submodule.span 𝕜 ((genLaguerreFunLp 𝕜 α hlam) '' (Finset.Iic N : Set ℕ))

/-- Definitional expansion of `glfSubspace`. -/
theorem glfSubspace_def (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    glfSubspace 𝕜 α hlam N =
      Submodule.span 𝕜 ((genLaguerreFunLp 𝕜 α hlam) '' (Finset.Iic N : Set ℕ)) := by rfl

/-- Generator membership `genLaguerreFunLp 𝕜 α hlam n ∈ glfSubspace 𝕜 α hlam N` for `n ≤ N`. -/
theorem genLaguerreFunLp_mem_glfSubspace (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {n N : ℕ} (hn : n ≤ N) :
    genLaguerreFunLp 𝕜 α hlam n ∈ glfSubspace 𝕜 α hlam N := by
  rw [glfSubspace_def]
  exact Submodule.subset_span ⟨n, Finset.mem_coe.mpr (Finset.mem_Iic.mpr hn), rfl⟩

private lemma glfSubspace_eq_span_range_fin (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (N : ℕ) :
    glfSubspace 𝕜 α hlam N =
      Submodule.span 𝕜 (Set.range ((genLaguerreFunLp 𝕜 α hlam) ∘ Fin.val : Fin (N + 1) → _)) := by
  rw [glfSubspace_def]
  congr 1
  ext v
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_Iic, Set.mem_range, Function.comp_apply]
  refine ⟨fun ⟨n, hn, hv⟩ ↦ ⟨⟨n, Nat.lt_succ_of_le hn⟩, hv⟩,
    fun ⟨i, hv⟩ ↦ ⟨i.1, Nat.lt_succ_iff.mp i.2, hv⟩⟩

/-- Finite-dimensionality of `glfSubspace 𝕜 α hlam N`. -/
instance instFiniteDimensionalGlfSubspace (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (N : ℕ) :
    FiniteDimensional 𝕜 (glfSubspace 𝕜 α hlam N) := by
  rw [glfSubspace_eq_span_range_fin]
  exact FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)

/-- Orthogonal projectability of the finite-dimensional subspace `glfSubspace 𝕜 α hlam N`. -/
instance instHasOrthogonalProjectionGlfSubspace (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (N : ℕ) :
    (glfSubspace 𝕜 α hlam N).HasOrthogonalProjection :=
  Submodule.hasOrthogonalProjection_iff_completeSpace.mpr (FiniteDimensional.completeSpace 𝕜 _)

private lemma linearIndependent_genLaguerreFunLp (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    LinearIndependent 𝕜 (genLaguerreFunLp 𝕜 α hlam) := by
  have hli := (glfHilbertBasis 𝕜 α hlam).orthonormal.linearIndependent
  rw [linearIndependent_iff'] at hli ⊢
  intro s g hg i hi
  have hsum : (∑ n ∈ s,
      (g n * algebraMap ℝ 𝕜 ((-1 : ℝ) ^ n * Real.sqrt (laguerreNormConst |α| lam n))) •
        glfHilbertBasis 𝕜 α hlam n) = 0 := by
    rw [← hg]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [genLaguerreFunLp_eq_smul_glfHilbertBasis, mul_smul]
  have hzero := hli s _ hsum i hi
  have hγ : 0 < laguerreNormConst |α| lam i :=
    laguerreNormConst_pos (by linarith [abs_nonneg α]) hlam i
  have hc_ne : algebraMap ℝ 𝕜 ((-1 : ℝ) ^ i * Real.sqrt (laguerreNormConst |α| lam i)) ≠ 0 := by
    rw [RCLike.algebraMap_eq_ofReal]
    exact RCLike.ofReal_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Real.sqrt_pos.mpr hγ).ne')
  exact (mul_eq_zero.mp hzero).resolve_right hc_ne

/-- Exact vector-space dimension `Module.finrank 𝕜 (glfSubspace 𝕜 α hlam N) = N + 1`. -/
theorem finrank_glfSubspace (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    Module.finrank 𝕜 (glfSubspace 𝕜 α hlam N) = N + 1 := by
  rw [glfSubspace_eq_span_range_fin,
    finrank_span_eq_card ((linearIndependent_genLaguerreFunLp 𝕜 α hlam).comp _ Fin.val_injective),
    Fintype.card_fin]

private lemma poly_mem_span_of_degree_eq {K : Type*} [Field K] {S : ℕ → K[X]}
    (hdeg : ∀ n : ℕ, (S n).degree = (n : WithBot ℕ)) :
    ∀ (N : ℕ) (p : K[X]), p.natDegree ≤ N →
      p ∈ Submodule.span K (S '' (Finset.Iic N : Set ℕ)) := by
  intro N
  induction N with
  | zero =>
    intro p hp
    have hp0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero hp
    have hS0_deg : (S 0).degree = (0 : WithBot ℕ) := hdeg 0
    have hS0_nat : (S 0).natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some hS0_deg
    have hS0_ne : S 0 ≠ 0 := by
      intro h0
      rw [h0, Polynomial.degree_zero] at hS0_deg
      exact WithBot.bot_ne_coe hS0_deg
    have hc0_eq : (S 0).coeff 0 = (S 0).leadingCoeff := by
      rw [← Polynomial.coeff_natDegree, hS0_nat]
    have hc0_ne : (S 0).coeff 0 ≠ 0 := by
      rw [hc0_eq]
      exact Polynomial.leadingCoeff_ne_zero.mpr hS0_ne
    have hp_eq : p = (p.coeff 0 / (S 0).coeff 0) • S 0 := by
      ext k
      rcases eq_or_ne k 0 with rfl | hk
      · simp [div_mul_cancel₀ _ hc0_ne]
      · have hpk : p.natDegree < k := by omega
        have hSk : (S 0).natDegree < k := by omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hpk,
          Polynomial.coeff_eq_zero_of_natDegree_lt hSk]
    rw [hp_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp, rfl⟩)
  | succ N ih =>
    intro p hp
    have hmono : Submodule.span K (S '' (Finset.Iic N : Set ℕ)) ≤
        Submodule.span K (S '' (Finset.Iic (N + 1) : Set ℕ)) :=
      Submodule.span_mono (Set.image_mono fun k hk ↦ by
        simp only [Finset.mem_coe, Finset.mem_Iic] at hk ⊢; omega)
    rcases Nat.of_le_succ hp with hpN | hp_eq
    · exact hmono (ih p hpN)
    · have hp_eq' : p.natDegree = N + 1 := hp_eq
      have hSN_deg : (S (N + 1)).degree = ((N + 1 : ℕ) : WithBot ℕ) := hdeg (N + 1)
      have hSN_nat : (S (N + 1)).natDegree = N + 1 :=
        Polynomial.natDegree_eq_of_degree_eq_some hSN_deg
      have hSN_ne : S (N + 1) ≠ 0 := by
        intro h0
        rw [h0, Polynomial.degree_zero] at hSN_deg
        exact WithBot.bot_ne_coe hSN_deg
      have hlc_ne : (S (N + 1)).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hSN_ne
      set c : K := p.leadingCoeff / (S (N + 1)).leadingCoeff
      set q : K[X] := p - c • S (N + 1)
      have hq_deg : q.natDegree ≤ N := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
        simp only [q, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hgt
        · have hp_lc : p.coeff (N + 1) = p.leadingCoeff := by
            rw [← Polynomial.coeff_natDegree, hp_eq']
          have hS_lc : (S (N + 1)).coeff (N + 1) = (S (N + 1)).leadingCoeff := by
            rw [← Polynomial.coeff_natDegree, hSN_nat]
          rw [hp_lc, hS_lc, div_mul_cancel₀ _ hlc_ne, sub_self]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (S (N + 1)).natDegree < k),
            mul_zero, sub_zero]
      have hq_mem : q ∈ Submodule.span K (S '' (Finset.Iic (N + 1) : Set ℕ)) :=
        hmono (ih q hq_deg)
      have hSN_mem : S (N + 1) ∈ Submodule.span K (S '' (Finset.Iic (N + 1) : Set ℕ)) :=
        Submodule.subset_span ⟨N + 1, by simp, rfl⟩
      have hp_decomp : p = q + c • S (N + 1) := by simp [q]
      rw [hp_decomp]
      exact Submodule.add_mem _ hq_mem (Submodule.smul_mem _ c hSN_mem)

private def scaledGenLaguerrePoly (𝕜 : Type*) [RCLike 𝕜] (a lam : ℝ) (n : ℕ) : 𝕜[X] :=
  ((Polynomial.genLaguerre ℝ a n).comp (Polynomial.C (2 * lam) * Polynomial.X)).map
    (algebraMap ℝ 𝕜)

private lemma degree_scaledGenLaguerrePoly (𝕜 : Type*) [RCLike 𝕜] (a : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (n : ℕ) :
    (scaledGenLaguerrePoly 𝕜 a lam n).degree = (n : WithBot ℕ) := by
  have h2lam : (2 * lam : ℝ) ≠ 0 := by positivity
  have hq : (Polynomial.C (2 * lam) * Polynomial.X).degree = 1 := Polynomial.degree_C_mul_X h2lam
  rw [scaledGenLaguerrePoly, Polynomial.degree_map_eq_of_injective (RingHom.injective _),
    Polynomial.degree_comp (by rw [hq]; norm_num), hq, Polynomial.degree_genLaguerre, mul_one]

private lemma natDegree_scaledGenLaguerrePoly (𝕜 : Type*) [RCLike 𝕜] (a : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (n : ℕ) :
    (scaledGenLaguerrePoly 𝕜 a lam n).natDegree = n :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_scaledGenLaguerrePoly 𝕜 a hlam n)

private lemma eval_scaledGenLaguerrePoly (𝕜 : Type*) [RCLike 𝕜] (a lam x : ℝ) (n : ℕ) :
    (scaledGenLaguerrePoly 𝕜 a lam n).eval (algebraMap ℝ 𝕜 x) =
      algebraMap ℝ 𝕜 ((Polynomial.genLaguerre ℝ a n).eval (2 * lam * x)) := by
  rw [scaledGenLaguerrePoly, Polynomial.eval_map_apply, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]

private lemma mem_glfSubspace_iff_poly (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (N : ℕ) (u : Lp 𝕜 2 (laguerreWeight α)) :
    u ∈ glfSubspace 𝕜 α hlam N ↔
      ∃ p : 𝕜[X], p.natDegree ≤ N ∧
        (u : ℝ → 𝕜) =ᵐ[laguerreWeight α]
          fun x ↦ (if α < 0 then x ^ (-α) * Real.exp (-lam * x) else Real.exp (-lam * x)) •
            p.eval (algebraMap ℝ 𝕜 x) := by
  let w : ℝ → ℝ := fun x ↦ if α < 0 then x ^ (-α) * Real.exp (-lam * x) else Real.exp (-lam * x)
  have hw_glf : ∀ (n : ℕ) (x : ℝ),
      w x • (scaledGenLaguerrePoly 𝕜 |α| lam n).eval (algebraMap ℝ 𝕜 x) =
        algebraMap ℝ 𝕜 (genLaguerreFun α lam n x) := by
    intro n x
    rw [eval_scaledGenLaguerrePoly, Algebra.smul_def, ← map_mul]
    congr 1
    by_cases hα : α < 0
    · simp [w, hα, abs_of_neg hα]
    · simp [w, hα, abs_of_nonneg (not_lt.mp hα), genLaguerreFun_of_nonneg (not_lt.mp hα)]
  constructor
  · intro hu
    rw [glfSubspace_def] at hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro v ⟨n, hn, rfl⟩
      have hn' : n ≤ N := Finset.mem_Iic.mp (Finset.mem_coe.mp hn)
      refine ⟨scaledGenLaguerrePoly 𝕜 |α| lam n, ?_, ?_⟩
      · rw [natDegree_scaledGenLaguerrePoly 𝕜 |α| hlam n]; exact hn'
      · filter_upwards [coeFn_genLaguerreFunLp 𝕜 α hlam n] with x hx
        rw [hx, ← hw_glf n x]
    · refine ⟨0, Nat.zero_le N, ?_⟩
      filter_upwards [Lp.coeFn_zero 𝕜 2 (laguerreWeight α)] with x hx
      rw [hx, Pi.zero_apply]
      simp
    · rintro u₁ u₂ _ _ ⟨p₁, hp₁, hu₁⟩ ⟨p₂, hp₂, hu₂⟩
      refine ⟨p₁ + p₂, (Polynomial.natDegree_add_le p₁ p₂).trans (max_le hp₁ hp₂), ?_⟩
      filter_upwards [Lp.coeFn_add u₁ u₂, hu₁, hu₂] with x hadd hx₁ hx₂
      rw [hadd, Pi.add_apply, hx₁, hx₂, Polynomial.eval_add, smul_add]
    · rintro c u₁ _ ⟨p₁, hp₁, hu₁⟩
      refine ⟨c • p₁, (Polynomial.natDegree_smul_le c p₁).trans hp₁, ?_⟩
      filter_upwards [Lp.coeFn_smul c u₁, hu₁] with x hsm hx₁
      rw [hsm, Pi.smul_apply, hx₁, Polynomial.eval_smul, smul_comm]
  · rintro ⟨p, hp, hu⟩
    have hp_span := poly_mem_span_of_degree_eq (degree_scaledGenLaguerrePoly 𝕜 |α| hlam) N p hp
    have hex : ∃ v ∈ glfSubspace 𝕜 α hlam N,
        (v : ℝ → 𝕜) =ᵐ[laguerreWeight α] fun x ↦ w x • p.eval (algebraMap ℝ 𝕜 x) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp_span
      · rintro q ⟨n, hn, rfl⟩
        have hn' : n ≤ N := Finset.mem_Iic.mp (Finset.mem_coe.mp hn)
        refine ⟨genLaguerreFunLp 𝕜 α hlam n, genLaguerreFunLp_mem_glfSubspace 𝕜 α hlam hn', ?_⟩
        filter_upwards [coeFn_genLaguerreFunLp 𝕜 α hlam n] with x hx
        rw [hx, ← hw_glf n x]
      · refine ⟨0, Submodule.zero_mem _, ?_⟩
        filter_upwards [Lp.coeFn_zero 𝕜 2 (laguerreWeight α)] with x hx
        rw [hx, Pi.zero_apply]
        simp
      · rintro q₁ q₂ _ _ ⟨v₁, hv₁, hq₁⟩ ⟨v₂, hv₂, hq₂⟩
        refine ⟨v₁ + v₂, Submodule.add_mem _ hv₁ hv₂, ?_⟩
        filter_upwards [Lp.coeFn_add v₁ v₂, hq₁, hq₂] with x hadd hx₁ hx₂
        rw [hadd, Pi.add_apply, hx₁, hx₂, Polynomial.eval_add, smul_add]
      · rintro c q₁ _ ⟨v₁, hv₁, hq₁⟩
        refine ⟨c • v₁, Submodule.smul_mem _ c hv₁, ?_⟩
        filter_upwards [Lp.coeFn_smul c v₁, hq₁] with x hsm hx₁
        rw [hsm, Pi.smul_apply, hx₁, Polynomial.eval_smul, smul_comm]
    obtain ⟨v, hv_mem, hv_ae⟩ := hex
    have huv : u = v := Lp.ext (hu.trans hv_ae.symm)
    rwa [huv]

/-- Characterization of `glfSubspace 𝕜 (-ν) hlam N` for $\nu \ge 0$ as the polynomial-weighted
space $\mathcal{F}_N^{\nu, \lambda}(\mathbb{R}^+) = \{x^\nu e^{-\lambda x} p(x) :
\deg p \le N\} \subset L^2_{\omega^{-\nu}}(\mathbb{R}^+)$. -/
theorem mem_glfSubspace_neg_iff (𝕜 : Type*) [RCLike 𝕜] {ν lam : ℝ} (hν : 0 ≤ ν) (hlam : 0 < lam)
    (N : ℕ) (u : Lp 𝕜 2 (laguerreWeight (-ν))) :
    u ∈ glfSubspace 𝕜 (-ν) hlam N ↔
      ∃ p : 𝕜[X], p.natDegree ≤ N ∧
        (u : ℝ → 𝕜) =ᵐ[laguerreWeight (-ν)]
          fun x ↦ (x ^ ν * Real.exp (-lam * x)) • p.eval (algebraMap ℝ 𝕜 x) := by
  rw [mem_glfSubspace_iff_poly 𝕜 (-ν) hlam N u]
  refine exists_congr fun p ↦ and_congr_right fun _ ↦ eventually_congr ?_
  filter_upwards [ae_pos_laguerreWeight (-ν)] with x _
  rcases hν.eq_or_lt with rfl | hν_pos
  · simp
  · simp [hν_pos]

/-- Characterization of `glfSubspace 𝕜 α hlam N` for $\alpha \ge 0$ as the exponentially weighted
polynomial space $\mathcal{F}_N^{0, \lambda}(\mathbb{R}^+) = \{e^{-\lambda x} p(x) :
\deg p \le N\} \subset L^2_{\omega^\alpha}(\mathbb{R}^+)$. -/
theorem mem_glfSubspace_of_nonneg_iff (𝕜 : Type*) [RCLike 𝕜] {α lam : ℝ} (hα : 0 ≤ α)
    (hlam : 0 < lam) (N : ℕ) (u : Lp 𝕜 2 (laguerreWeight α)) :
    u ∈ glfSubspace 𝕜 α hlam N ↔
      ∃ p : 𝕜[X], p.natDegree ≤ N ∧
        (u : ℝ → 𝕜) =ᵐ[laguerreWeight α]
          fun x ↦ Real.exp (-lam * x) • p.eval (algebraMap ℝ 𝕜 x) := by
  rw [mem_glfSubspace_iff_poly 𝕜 α hlam N u]
  simp [not_lt.mpr hα]

/-- Orthogonal projection from `Lp 𝕜 2 (laguerreWeight α)` onto `glfSubspace 𝕜 α hlam N`. -/
def glfOrthogonalProj (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    Lp 𝕜 2 (laguerreWeight α) →L[𝕜] Lp 𝕜 2 (laguerreWeight α) :=
  (glfSubspace 𝕜 α hlam N).starProjection

/-- Definitional expansion of `glfOrthogonalProj`. -/
theorem glfOrthogonalProj_def (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    glfOrthogonalProj 𝕜 α hlam N = (glfSubspace 𝕜 α hlam N).starProjection := by rfl

/-- The image of `glfOrthogonalProj` lies in `glfSubspace`. -/
@[simp]
theorem glfOrthogonalProj_mem (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (N : ℕ)
    (u : Lp 𝕜 2 (laguerreWeight α)) :
    glfOrthogonalProj 𝕜 α hlam N u ∈ glfSubspace 𝕜 α hlam N := by
  rw [glfOrthogonalProj_def, Submodule.starProjection_apply]
  exact Submodule.coe_mem _

/-- Fixed-point characterization `glfOrthogonalProj 𝕜 α hlam N u = u ↔ u ∈ glfSubspace`. -/
@[simp]
theorem glfOrthogonalProj_eq_self_iff (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (N : ℕ) {u : Lp 𝕜 2 (laguerreWeight α)} :
    glfOrthogonalProj 𝕜 α hlam N u = u ↔ u ∈ glfSubspace 𝕜 α hlam N := by
  rw [glfOrthogonalProj_def, Submodule.starProjection_eq_self_iff]

/-- Negative-index orthogonal projection
$\pi_N^{-\nu, \lambda} : L^2_{\omega^{-\nu}}(\mathbb{R}^+) \to
\mathcal{F}_N^{\nu, \lambda}(\mathbb{R}^+)$. -/
def glfProjNeg (𝕜 : Type*) [RCLike 𝕜] (ν : ℝ) {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    Lp 𝕜 2 (laguerreWeight (-ν)) →L[𝕜] Lp 𝕜 2 (laguerreWeight (-ν)) :=
  glfOrthogonalProj 𝕜 (-ν) hlam N

/-- Definitional expansion of `glfProjNeg`. -/
theorem glfProjNeg_def (𝕜 : Type*) [RCLike 𝕜] (ν : ℝ) {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    glfProjNeg 𝕜 ν hlam N = glfOrthogonalProj 𝕜 (-ν) hlam N := by rfl

@[simp]
theorem glfProjNeg_apply (𝕜 : Type*) [RCLike 𝕜] (ν : ℝ) {lam : ℝ} (hlam : 0 < lam) (N : ℕ)
    (u : Lp 𝕜 2 (laguerreWeight (-ν))) :
    glfProjNeg 𝕜 ν hlam N u = glfOrthogonalProj 𝕜 (-ν) hlam N u := by rfl

/-- Nonnegative-index orthogonal projection
$\Pi_N^{\nu, \lambda} : L^2_{\omega^\nu}(\mathbb{R}^+) \to
\mathcal{F}_N^{0, \lambda}(\mathbb{R}^+)$ ($\nu \ge 0$). -/
def glfProjPos (𝕜 : Type*) [RCLike 𝕜] (ν : ℝ) {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    Lp 𝕜 2 (laguerreWeight ν) →L[𝕜] Lp 𝕜 2 (laguerreWeight ν) :=
  glfOrthogonalProj 𝕜 ν hlam N

/-- Definitional expansion of `glfProjPos`. -/
theorem glfProjPos_def (𝕜 : Type*) [RCLike 𝕜] (ν : ℝ) {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    glfProjPos 𝕜 ν hlam N = glfOrthogonalProj 𝕜 ν hlam N := by rfl

@[simp]
theorem glfProjPos_apply (𝕜 : Type*) [RCLike 𝕜] (ν : ℝ) {lam : ℝ} (hlam : 0 < lam) (N : ℕ)
    (u : Lp 𝕜 2 (laguerreWeight ν)) :
    glfProjPos 𝕜 ν hlam N u = glfOrthogonalProj 𝕜 ν hlam N u := by rfl

/-- Variational orthogonality of `glfOrthogonalProj`: for all
$\phi \in \text{`glfSubspace 𝕜 α hlam N`}$,
`⟪glfOrthogonalProj 𝕜 α hlam N u - u, ϕ⟫_𝕜 = 0`. -/
theorem inner_glfOrthogonalProj_sub_self (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (N : ℕ) (u : Lp 𝕜 2 (laguerreWeight α)) {ϕ : Lp 𝕜 2 (laguerreWeight α)}
    (hϕ : ϕ ∈ glfSubspace 𝕜 α hlam N) :
    ⟪glfOrthogonalProj 𝕜 α hlam N u - u, ϕ⟫_𝕜 = 0 := by
  rw [glfOrthogonalProj_def]
  have horth : u - (glfSubspace 𝕜 α hlam N).starProjection u ∈ (glfSubspace 𝕜 α hlam N)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal u
  have h0 : ⟪ϕ, u - (glfSubspace 𝕜 α hlam N).starProjection u⟫_𝕜 = 0 := horth ϕ hϕ
  have hneg : (glfSubspace 𝕜 α hlam N).starProjection u - u =
      -(u - (glfSubspace 𝕜 α hlam N).starProjection u) := by abel
  rw [hneg, inner_neg_left, ← inner_conj_symm, h0, map_zero, neg_zero]

/-- Converse variational uniqueness of `glfOrthogonalProj`: if `w ∈ glfSubspace 𝕜 α hlam N`
satisfies `∀ ϕ ∈ glfSubspace 𝕜 α hlam N, ⟪w - u, ϕ⟫_𝕜 = 0`, then
`w = glfOrthogonalProj 𝕜 α hlam N u`. -/
theorem eq_glfOrthogonalProj_of_mem_of_inner_eq_zero (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (N : ℕ) {u w : Lp 𝕜 2 (laguerreWeight α)}
    (hw : w ∈ glfSubspace 𝕜 α hlam N)
    (horth : ∀ ϕ ∈ glfSubspace 𝕜 α hlam N, ⟪w - u, ϕ⟫_𝕜 = 0) :
    w = glfOrthogonalProj 𝕜 α hlam N u := by
  let d := w - glfOrthogonalProj 𝕜 α hlam N u
  have hd_mem : d ∈ glfSubspace 𝕜 α hlam N :=
    Submodule.sub_mem _ hw (glfOrthogonalProj_mem 𝕜 α hlam N u)
  have hd_eq : w - glfOrthogonalProj 𝕜 α hlam N u =
      (w - u) - (glfOrthogonalProj 𝕜 α hlam N u - u) := by abel
  have hself : ⟪w - glfOrthogonalProj 𝕜 α hlam N u, d⟫_𝕜 = 0 := by
    rw [hd_eq, inner_sub_left, horth d hd_mem,
      inner_glfOrthogonalProj_sub_self 𝕜 α hlam N u hd_mem, sub_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

/-- Explicit finite Fourier–Laguerre partial-sum formula for `glfOrthogonalProj`:
`glfOrthogonalProj 𝕜 α hlam N u =
∑ n ∈ Finset.range (N + 1), glfCoeff 𝕜 α hlam u n • genLaguerreFunLp 𝕜 α hlam n`. -/
theorem glfOrthogonalProj_eq_sum (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (N : ℕ) (u : Lp 𝕜 2 (laguerreWeight α)) :
    glfOrthogonalProj 𝕜 α hlam N u =
      ∑ n ∈ Finset.range (N + 1), glfCoeff 𝕜 α hlam u n • genLaguerreFunLp 𝕜 α hlam n := by
  symm
  refine eq_glfOrthogonalProj_of_mem_of_inner_eq_zero 𝕜 α hlam N ?_ ?_
  · refine Submodule.sum_mem _ fun n hn ↦ Submodule.smul_mem _ _ ?_
    exact genLaguerreFunLp_mem_glfSubspace 𝕜 α hlam (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
  · intro ϕ hϕ
    rw [glfSubspace_def] at hϕ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hϕ
    · rintro v ⟨m, hm, rfl⟩
      have hmN : m ∈ Finset.range (N + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Iic.mp (Finset.mem_coe.mp hm)))
      have hγ : 0 < laguerreNormConst |α| lam m :=
        laguerreNormConst_pos (by linarith [abs_nonneg α]) hlam m
      have hγ_ne : algebraMap ℝ 𝕜 (laguerreNormConst |α| lam m) ≠ 0 := by
        rw [RCLike.algebraMap_eq_ofReal]
        exact RCLike.ofReal_ne_zero.mpr hγ.ne'
      rw [inner_sub_left, sum_inner]
      have hsum : (∑ n ∈ Finset.range (N + 1),
          ⟪glfCoeff 𝕜 α hlam u n • genLaguerreFunLp 𝕜 α hlam n,
            genLaguerreFunLp 𝕜 α hlam m⟫_𝕜) = ⟪u, genLaguerreFunLp 𝕜 α hlam m⟫_𝕜 := by
        calc (∑ n ∈ Finset.range (N + 1),
                ⟪glfCoeff 𝕜 α hlam u n • genLaguerreFunLp 𝕜 α hlam n,
                  genLaguerreFunLp 𝕜 α hlam m⟫_𝕜)
            = ∑ n ∈ Finset.range (N + 1),
                if n = m then starRingEnd 𝕜 (glfCoeff 𝕜 α hlam u m) *
                  algebraMap ℝ 𝕜 (laguerreNormConst |α| lam m) else 0 := by
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [inner_smul_left, inner_genLaguerreFunLp]
              split_ifs with hnm
              · subst hnm; rfl
              · simp
          _ = starRingEnd 𝕜 (glfCoeff 𝕜 α hlam u m) *
                algebraMap ℝ 𝕜 (laguerreNormConst |α| lam m) := by
              simp [hmN]
          _ = ⟪u, genLaguerreFunLp 𝕜 α hlam m⟫_𝕜 := by
              rw [glfCoeff_eq_conj_inner, map_div₀, RingHomCompTriple.comp_apply, RingHom.id_apply,
                RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal, div_mul_cancel₀ _ hγ_ne]
      rw [hsum, sub_self]
    · simp
    · intro x y _ _ hx hy
      rw [inner_add_right, hx, hy, add_zero]
    · intro c x _ hx
      rw [inner_smul_right, hx, mul_zero]

private lemma norm_sum_sq_of_pairwise_ortho {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (s : Finset ℕ) (f : ℕ → E)
    (hpw : (s : Set ℕ).Pairwise fun i j ↦ ⟪f i, f j⟫_𝕜 = 0) :
    ‖∑ n ∈ s, f n‖ ^ 2 = ∑ n ∈ s, ‖f n‖ ^ 2 := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hs : (s : Set ℕ).Pairwise fun i j ↦ ⟪f i, f j⟫_𝕜 = 0 :=
      hpw.mono (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
    have horth : ⟪f a, ∑ n ∈ s, f n⟫_𝕜 = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      exact hpw (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hn)) (fun h ↦ ha (h ▸ hn))
    rw [Finset.sum_insert ha, Finset.sum_insert ha, sq, sq (‖f a‖),
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq, ih hs]

/-- Squared weighted `L²` norm of the orthogonal projection `glfOrthogonalProj`:
`‖glfOrthogonalProj 𝕜 α hlam N u‖ ^ 2 =
∑ n ∈ Finset.range (N + 1), ‖glfCoeff 𝕜 α hlam u n‖ ^ 2 * laguerreNormConst |α| lam n`. -/
theorem norm_sq_glfOrthogonalProj (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (N : ℕ) (u : Lp 𝕜 2 (laguerreWeight α)) :
    ‖glfOrthogonalProj 𝕜 α hlam N u‖ ^ 2 =
      ∑ n ∈ Finset.range (N + 1), ‖glfCoeff 𝕜 α hlam u n‖ ^ 2 * laguerreNormConst |α| lam n := by
  rw [glfOrthogonalProj_eq_sum]
  have hpw : (Finset.range (N + 1) : Set ℕ).Pairwise fun i j ↦
      ⟪glfCoeff 𝕜 α hlam u i • genLaguerreFunLp 𝕜 α hlam i,
        glfCoeff 𝕜 α hlam u j • genLaguerreFunLp 𝕜 α hlam j⟫_𝕜 = 0 := by
    intro i _ j _ hij
    rw [inner_smul_left, inner_smul_right, inner_genLaguerreFunLp, ite_eq_right hij, mul_zero,
      mul_zero]
  rw [norm_sum_sq_of_pairwise_ortho _ _ hpw]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [norm_smul, mul_pow, norm_sq_genLaguerreFunLp]

/-- Exact tail Parseval identity for the orthogonal projection error:
$\sum_{m = 0}^\infty |\hat{u}_{N + 1 + m}|^2 \gamma_{N + 1 + m}^{|\alpha|, \lambda} =
\|\pi_N u - u\|_{\omega^\alpha}^2$. -/
theorem hasSum_norm_glfCoeff_sq_tail (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (N : ℕ) (u : Lp 𝕜 2 (laguerreWeight α)) :
    HasSum (fun m : ℕ ↦
        ‖glfCoeff 𝕜 α hlam u (N + 1 + m)‖ ^ 2 * laguerreNormConst |α| lam (N + 1 + m))
      (‖glfOrthogonalProj 𝕜 α hlam N u - u‖ ^ 2) := by
  have hpyth : ‖u‖ ^ 2 =
      ‖glfOrthogonalProj 𝕜 α hlam N u‖ ^ 2 + ‖glfOrthogonalProj 𝕜 α hlam N u - u‖ ^ 2 := by
    have hp := Submodule.norm_sq_eq_add_norm_sq_starProjection u (glfSubspace 𝕜 α hlam N)
    rw [Submodule.starProjection_orthogonal_val, ← glfOrthogonalProj_def, norm_sub_rev] at hp
    exact hp
  have hdiff : ‖glfOrthogonalProj 𝕜 α hlam N u - u‖ ^ 2 =
      ‖u‖ ^ 2 -
        ∑ n ∈ Finset.range (N + 1), ‖glfCoeff 𝕜 α hlam u n‖ ^ 2 * laguerreNormConst |α| lam n := by
    rw [hpyth, ← norm_sq_glfOrthogonalProj]
    ring
  rw [hdiff]
  have hshift := (_root_.hasSum_nat_add_iff' (N + 1)).mpr (hasSum_norm_glfCoeff_sq 𝕜 α hlam u)
  simpa only [add_comm _ (N + 1)] using hshift

end SubspaceAndProjection

end Papers.arxiv_1703_04942
