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

public import Papers.arxiv_1707_05857.DistributionsESEP
public import Papers.arxiv_1707_05857.RobustnessDefs

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Local Robustness and Score Limits of ESEP Maximum Likelihood Estimators

This module formalizes in Lean with standard axioms Section 3.1 (through Corollary 3.2) of
`arXiv:1707.05857v1` (see `RobustnessESEPBreakdown.lean` for Huber–Zhang–Li loss conditions and
Corollary 3.3's finite-sample breakdown point):

1. **Standardized $\mathrm{ESEP}$ score functions (Equation 3.5)**: `esepScoreTheta`,
   `esepScoreSigma`, `esepScoreEps`, `esepScoreAlpha`, and `esepScoreVec`, with derivative
   verification against $\log f_{\mathrm{ESEP}}(x; 0, 1, \varepsilon, \alpha)$ at $x \ne 0$
   and `counterexample_esep_score_sign_convention`.
2. **Asymptotic tail behavior (Theorem 3.1)**: limits as $x \to \pm\infty$ for $\alpha > 1$,
   $0 < \alpha < 1$, and $\alpha = 1$, including signed left-tail divergences (`atBot atBot`) and
   `counterexample_theorem_3_1_atBot_neg`.
3. **Sensitivities & pairwise score limits (Corollaries 3.1–3.2)**: $\gamma_u^* = \top$,
   $\gamma_i^* = \top$, all 12 pairwise score product limits, $|\psi_\theta|$ bounds, and a
   counterexample to the printed exponent in Corollary 3.2, Item 1.

## Main declarations

* `esepScoreTheta`, `esepScoreSigma`, `esepScoreEps`, `esepScoreAlpha`, `esepScoreVec`,
  `counterexample_esep_score_sign_convention`.
* `theorem_3_1_a`, `theorem_3_1_b`, `theorem_3_1_c`, `tendsto_esepScoreTheta_atTop_of_one_lt`,
  `tendsto_esepScoreTheta_atBot_of_one_lt`, `tendsto_esepScoreEps_atBot`,
  `counterexample_theorem_3_1_atBot_neg`.
* `influenceVec_esepScoreVec_apply`, `grossErrorSensitivity_esepScoreVec_eq_top`.
* `infoStandardizedSensitivity_esepScoreVec_eq_top`, `counterexample_cor32_item1_exponent`.

## Source correspondence

* Section 3.1, Theorem 3.1, Equation (3.5).
* Section 3.1, Corollary 3.1, Equations (3.6)–(3.7).
* Section 3.1, Corollary 3.2, Equation (3.8).

## Formalization notes

* Equation (3.5) (`MCOA3.tex`, lines 247–250) mixes signs relative to line 210
  ($\psi = \partial(-\log f)$): $\psi_\theta, \psi_\sigma$ match $+\partial \log f$, whereas
  $\psi_\varepsilon, \psi_\alpha$ match $-\partial \log f$
  (`counterexample_esep_score_sign_convention`).
* Theorem 3.1(a)–(c) (lines 254–256) print $+\infty$ as $x \to -\infty$ for $\psi_\theta$
  ($\alpha > 1$) and $\psi_\varepsilon$ ($\alpha > 0$) instead of $-\infty$, and keep `sign(x)`
  inside an unsplit $\alpha = 1$ limit (`counterexample_theorem_3_1_atBot_neg`).
* Corollary 3.2, Item 1 (line 291) prints $\lim_{x \to \infty} \psi_\theta^2(x)$ with exponent
  $-1$ instead of $-2$ (`cor32_item1_atTop` and `counterexample_cor32_item1_exponent`).
* Corollary 3.2 closing remark (line 305) omits $\alpha \le 1$, and for $0 < \alpha < 1$
  $|\psi_\theta(x)| \to \infty$ as $x \to 0$; Lean proves global boundedness at $\alpha = 1$
  (`bddAbove_abs_esepScoreTheta_one`) and tail boundedness on $|x| \ge r > 0$ for
  $0 < \alpha \le 1$ (`bddAbove_abs_esepScoreTheta_on_abs_ge`).
* `MCOA3.tex` duplicates the label `IFESEP` on both Theorem 3.1 and Theorem 3.2.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Topology Matrix

namespace Papers.arxiv_1707_05857

/-! ### Part 1: Standardized ESEP score functions and log-density derivatives -/

/-- Standardized location score function $\psi_\theta(x)$ of $\mathrm{ESEP}(0, 1, \varepsilon,
\alpha)$ (Equation 3.5). -/
def esepScoreTheta (ε α x : ℝ) : ℝ :=
  α * |x| ^ (α - 1) * Real.sign x / (√2 * (1 - Real.sign x * ε)) ^ α

/-- Unfolding identity for `esepScoreTheta`. -/
theorem esepScoreTheta_def (ε α x : ℝ) :
    esepScoreTheta ε α x =
      α * |x| ^ (α - 1) * Real.sign x / (√2 * (1 - Real.sign x * ε)) ^ α := by
  unfold esepScoreTheta; rfl

/-- Standardized scale score function $\psi_\sigma(x)$ of $\mathrm{ESEP}(0, 1, \varepsilon, \alpha)$
(Equation 3.5). -/
def esepScoreSigma (ε α x : ℝ) : ℝ :=
  -1 + α * |x| ^ α / (√2 * (1 - Real.sign x * ε)) ^ α

/-- Unfolding identity for `esepScoreSigma`. -/
theorem esepScoreSigma_def (ε α x : ℝ) :
    esepScoreSigma ε α x = -1 + α * |x| ^ α / (√2 * (1 - Real.sign x * ε)) ^ α := by
  unfold esepScoreSigma; rfl

/-- Standardized skewness score function $\psi_\varepsilon(x)$ of $\mathrm{ESEP}(0, 1, \varepsilon,
\alpha)$ (Equation 3.5, matching $-\partial_\varepsilon \log f_{\mathrm{ESEP}}$). -/
def esepScoreEps (ε α x : ℝ) : ℝ :=
  α * |x| ^ α * Real.sign x / ((2 : ℝ) ^ (α / 2) * (1 - Real.sign x * ε) ^ (α + 1))

/-- Unfolding identity for `esepScoreEps`. -/
theorem esepScoreEps_def (ε α x : ℝ) :
    esepScoreEps ε α x =
      α * |x| ^ α * Real.sign x / ((2 : ℝ) ^ (α / 2) * (1 - Real.sign x * ε) ^ (α + 1)) := by
  unfold esepScoreEps; rfl

/-- Standardized shape score function $\psi_\alpha(x)$ of $\mathrm{ESEP}(0, 1, \varepsilon, \alpha)$
(Equation 3.5, matching $-\partial_\alpha \log f_{\mathrm{ESEP}}$). -/
def esepScoreAlpha (ε α x : ℝ) : ℝ :=
  -((Real.Gamma (1 / α) + deriv Real.Gamma (1 / α) * α⁻¹) / (α * Real.Gamma (1 / α))) +
    |x| ^ α * (Real.log |x| - Real.log (√2 * (1 - Real.sign x * ε))) /
      (√2 * (1 - Real.sign x * ε)) ^ α

/-- Unfolding identity for `esepScoreAlpha`. -/
theorem esepScoreAlpha_def (ε α x : ℝ) :
    esepScoreAlpha ε α x =
      -((Real.Gamma (1 / α) + deriv Real.Gamma (1 / α) * α⁻¹) / (α * Real.Gamma (1 / α))) +
        |x| ^ α * (Real.log |x| - Real.log (√2 * (1 - Real.sign x * ε))) /
          (√2 * (1 - Real.sign x * ε)) ^ α := by
  unfold esepScoreAlpha; rfl

/-- Three-dimensional score vector $\Psi(x) = (\psi_\theta(x), \psi_\sigma(x), \psi_\varepsilon(x))$
in `EuclideanSpace ℝ (Fin 3)`. -/
def esepScoreVec (ε α x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![esepScoreTheta ε α x, esepScoreSigma ε α x, esepScoreEps ε α x]

/-- Unfolding identity for `esepScoreVec`. -/
theorem esepScoreVec_def (ε α x : ℝ) :
    esepScoreVec ε α x =
      WithLp.toLp 2 ![esepScoreTheta ε α x, esepScoreSigma ε α x, esepScoreEps ε α x] := by
  unfold esepScoreVec; rfl

/-- Zeroth coordinate of `esepScoreVec` is `esepScoreTheta`. -/
@[simp] theorem esepScoreVec_zero (ε α x : ℝ) : esepScoreVec ε α x 0 = esepScoreTheta ε α x := by
  unfold esepScoreVec; rfl

/-- First coordinate of `esepScoreVec` is `esepScoreSigma`. -/
@[simp] theorem esepScoreVec_one (ε α x : ℝ) : esepScoreVec ε α x 1 = esepScoreSigma ε α x := by
  unfold esepScoreVec; rfl

/-- Second coordinate of `esepScoreVec` is `esepScoreEps`. -/
@[simp] theorem esepScoreVec_two (ε α x : ℝ) : esepScoreVec ε α x 2 = esepScoreEps ε α x := by
  unfold esepScoreVec; rfl

/-- Pointwise coordinate evaluation of `esepScoreVec`. -/
theorem esepScoreVec_apply (ε α x : ℝ) (j : Fin 3) :
    esepScoreVec ε α x j = ![esepScoreTheta ε α x, esepScoreSigma ε α x, esepScoreEps ε α x] j := by
  unfold esepScoreVec; rfl

private lemma esepScoreTheta_of_pos {ε α x : ℝ} (hx : 0 < x) :
    esepScoreTheta ε α x = α * x ^ (α - 1) / (√2 * (1 - ε)) ^ α := by
  rw [esepScoreTheta_def, abs_of_pos hx, Real.sign_of_pos hx]; ring_nf

private lemma esepScoreSigma_of_pos {ε α x : ℝ} (hx : 0 < x) :
    esepScoreSigma ε α x = -1 + α * x ^ α / (√2 * (1 - ε)) ^ α := by
  rw [esepScoreSigma_def, abs_of_pos hx, Real.sign_of_pos hx]; ring_nf

private lemma esepScoreEps_of_pos {ε α x : ℝ} (hx : 0 < x) :
    esepScoreEps ε α x = α * x ^ α / ((2 : ℝ) ^ (α / 2) * (1 - ε) ^ (α + 1)) := by
  rw [esepScoreEps_def, abs_of_pos hx, Real.sign_of_pos hx]; ring_nf

private lemma esepScoreAlpha_of_pos {ε α x : ℝ} (hx : 0 < x) :
    esepScoreAlpha ε α x =
      -((Real.Gamma (1 / α) + deriv Real.Gamma (1 / α) * α⁻¹) / (α * Real.Gamma (1 / α))) +
        x ^ α * (Real.log x - Real.log (√2 * (1 - ε))) / (√2 * (1 - ε)) ^ α := by
  rw [esepScoreAlpha_def, abs_of_pos hx, Real.sign_of_pos hx]; ring_nf

private lemma esepScoreTheta_neg (ε α x : ℝ) :
    esepScoreTheta ε α (-x) = -esepScoreTheta (-ε) α x := by
  rw [esepScoreTheta_def, esepScoreTheta_def, abs_neg, Real.sign_neg]; ring_nf

private lemma esepScoreSigma_neg (ε α x : ℝ) :
    esepScoreSigma ε α (-x) = esepScoreSigma (-ε) α x := by
  rw [esepScoreSigma_def, esepScoreSigma_def, abs_neg, Real.sign_neg]; ring_nf

private lemma esepScoreEps_neg (ε α x : ℝ) : esepScoreEps ε α (-x) = -esepScoreEps (-ε) α x := by
  rw [esepScoreEps_def, esepScoreEps_def, abs_neg, Real.sign_neg]; ring_nf

private lemma esepScoreAlpha_neg (ε α x : ℝ) :
    esepScoreAlpha ε α (-x) = esepScoreAlpha (-ε) α x := by
  rw [esepScoreAlpha_def, esepScoreAlpha_def, abs_neg, Real.sign_neg]; ring_nf

private lemma esepScoreTheta_neg_symm (ε α x : ℝ) :
    esepScoreTheta ε α x = -esepScoreTheta (-ε) α (-x) := by
  rw [esepScoreTheta_neg, neg_neg, neg_neg]

private lemma esepScoreSigma_neg_symm (ε α x : ℝ) :
    esepScoreSigma ε α x = esepScoreSigma (-ε) α (-x) := by
  rw [esepScoreSigma_neg, neg_neg]

private lemma esepScoreEps_neg_symm (ε α x : ℝ) :
    esepScoreEps ε α x = -esepScoreEps (-ε) α (-x) := by
  rw [esepScoreEps_neg, neg_neg, neg_neg]

private lemma esepScoreTheta_mul_esepScoreEps_neg (ε α x : ℝ) :
    esepScoreTheta ε α x * esepScoreEps ε α x =
      esepScoreTheta (-ε) α (-x) * esepScoreEps (-ε) α (-x) := by
  rw [esepScoreTheta_neg_symm, esepScoreEps_neg_symm]; ring

private lemma esepScoreTheta_mul_esepScoreSigma_neg (ε α x : ℝ) :
    esepScoreTheta ε α x * esepScoreSigma ε α x =
      -(esepScoreTheta (-ε) α (-x) * esepScoreSigma (-ε) α (-x)) := by
  rw [esepScoreTheta_neg_symm, esepScoreSigma_neg_symm]; ring

private lemma esepScoreSigma_mul_esepScoreEps_neg (ε α x : ℝ) :
    esepScoreSigma ε α x * esepScoreEps ε α x =
      -(esepScoreSigma (-ε) α (-x) * esepScoreEps (-ε) α (-x)) := by
  rw [esepScoreSigma_neg_symm, esepScoreEps_neg_symm]; ring

private lemma mem_Ioo_neg_of_mem_Ioo {ε : ℝ} (hε : ε ∈ Ioo (-1) 1) : -ε ∈ Ioo (-1) 1 :=
  ⟨by linarith [hε.2], by linarith [hε.1]⟩

/-- Derivative verification for `esepScoreTheta`: at $\theta = 0, \sigma = 1$ and $x \ne 0$,
$\frac{\partial}{\partial \theta} \log f_{\mathrm{ESEP}}(x; \theta, 1, \varepsilon,
\alpha)\big|_{\theta=0} = \psi_\theta(x)$. -/
theorem hasDerivAt_log_esepPDFReal_theta {ε α x : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α)
    (hx : x ≠ 0) :
    HasDerivAt (fun t ↦ Real.log (esepPDFReal t 1 ε α x)) (esepScoreTheta ε α x) 0 := by
  have hd := hasDerivAt_esepSingleLogLik_theta (θ := 0) (σ := 1) (ε := ε) (α := α) (x := x) hx
  have heq : (fun t ↦ esepSingleLogLik t 1 ε α x) = fun t ↦ Real.log (esepPDFReal t 1 ε α x) :=
    funext fun t ↦ esepSingleLogLik_eq_log_pdf one_pos hε hα x
  rw [heq] at hd
  refine hd.congr_deriv ?_
  rw [esepScoreTheta_def, skewScaleFactor_def]
  simp only [sub_zero, mul_one]

/-- Derivative verification for `esepScoreSigma`: at $\theta = 0, \sigma = 1$,
$\frac{\partial}{\partial \sigma} \log f_{\mathrm{ESEP}}(x; 0, \sigma, \varepsilon,
\alpha)\big|_{\sigma=1} = \psi_\sigma(x)$. -/
theorem hasDerivAt_log_esepPDFReal_sigma {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) (x : ℝ) :
    HasDerivAt (fun s ↦ Real.log (esepPDFReal 0 s ε α x)) (esepScoreSigma ε α x) 1 := by
  have hd := hasDerivAt_esepSingleLogLik_sigma (θ := 0) (σ := 1) (ε := ε) (α := α) one_pos hε hα x
  have heq : (fun s ↦ esepSingleLogLik 0 s ε α x) =ᶠ[nhds (1 : ℝ)]
      fun s ↦ Real.log (esepPDFReal 0 s ε α x) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with s (hs : 0 < s)
    exact esepSingleLogLik_eq_log_pdf hs hε hα x
  refine (hd.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [esepScoreSigma_def, skewScaleFactor_def]
  simp only [sub_zero, mul_one]
  ring

/-- Derivative verification for `esepScoreEps`: at $\theta = 0, \sigma = 1$,
$\frac{\partial}{\partial \varepsilon} \log f_{\mathrm{ESEP}}(x; 0, 1, \varepsilon, \alpha)
= -\psi_\varepsilon(x)$. -/
theorem hasDerivAt_log_esepPDFReal_eps {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) (x : ℝ) :
    HasDerivAt (fun e ↦ Real.log (esepPDFReal 0 1 e α x)) (-esepScoreEps ε α x) ε := by
  have hd := hasDerivAt_esepSingleLogLik_eps (θ := 0) (σ := 1) (ε := ε) (α := α) one_pos hε x
  have heq : (fun e ↦ esepSingleLogLik 0 1 e α x) =ᶠ[nhds ε]
      fun e ↦ Real.log (esepPDFReal 0 1 e α x) := by
    filter_upwards [isOpen_Ioo.mem_nhds hε] with e he
    exact esepSingleLogLik_eq_log_pdf one_pos he hα x
  refine (hd.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [esepScoreEps_def, skewScaleFactor_def]
  simp only [sub_zero, mul_one]
  have hs : 0 < 1 - Real.sign x * ε := by
    simpa [skewScaleFactor_def] using skewScaleFactor_pos hε x
  have hden : (√2 * (1 - Real.sign x * ε)) ^ α * (1 - Real.sign x * ε) =
      (2 : ℝ) ^ (α / 2) * (1 - Real.sign x * ε) ^ (α + 1) := by
    rw [Real.mul_rpow (Real.sqrt_nonneg 2) hs.le, Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le,
      show (1 / 2 : ℝ) * α = α / 2 by ring, mul_assoc, ← Real.rpow_add_one hs.ne']
  rw [hden]

/-- Derivative verification for `esepScoreAlpha`: at $\theta = 0, \sigma = 1$ and $x \ne 0$,
$\frac{\partial}{\partial \alpha} \log f_{\mathrm{ESEP}}(x; 0, 1, \varepsilon, \alpha)
= -\psi_\alpha(x)$. -/
theorem hasDerivAt_log_esepPDFReal_alpha {ε α x : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α)
    (hx : x ≠ 0) :
    HasDerivAt (fun a ↦ Real.log (esepPDFReal 0 1 ε a x)) (-esepScoreAlpha ε α x) α := by
  have hs : 0 < 1 - Real.sign x * ε := by
    simpa [skewScaleFactor_def] using skewScaleFactor_pos hε x
  have hk : 0 < √2 * (1 - Real.sign x * ε) := by positivity
  have hu : 0 < |x| / (√2 * (1 - Real.sign x * ε)) := div_pos (abs_pos.mpr hx) hk
  let u := |x| / (√2 * (1 - Real.sign x * ε))
  let c0 := Real.log ((2 : ℝ) ^ ((3 : ℝ) / 2))
  have hGamma : HasDerivAt Real.Gamma (deriv Real.Gamma α⁻¹) α⁻¹ := by
    have h0 := Real.hasDerivAt_Gamma_of_pos (inv_pos.mpr hα)
    rwa [← h0.deriv] at h0
  have hGammaInv : HasDerivAt (fun a : ℝ ↦ Real.Gamma a⁻¹)
      (deriv Real.Gamma α⁻¹ * -(α ^ 2)⁻¹) α :=
    HasDerivAt.comp α hGamma (hasDerivAt_inv hα.ne')
  have hGpos : 0 < Real.Gamma α⁻¹ := Real.Gamma_pos_of_pos (inv_pos.mpr hα)
  have hlogG : HasDerivAt (fun a : ℝ ↦ Real.log (Real.Gamma a⁻¹))
      ((deriv Real.Gamma α⁻¹ * -(α ^ 2)⁻¹) / Real.Gamma α⁻¹) α :=
    hGammaInv.log hGpos.ne'
  have hloga : HasDerivAt (fun a : ℝ ↦ Real.log a) α⁻¹ α := Real.hasDerivAt_log hα.ne'
  have hupow : HasDerivAt (fun a : ℝ ↦ u ^ a) (u ^ α * Real.log u) α := by
    have h0 : HasDerivAt (fun a : ℝ ↦ Real.exp (Real.log u * a))
        (Real.exp (Real.log u * α) * (Real.log u * 1)) α :=
      (Real.hasDerivAt_exp (Real.log u * α)).comp α ((hasDerivAt_id α).const_mul (Real.log u))
    have hfun : (fun a : ℝ ↦ Real.exp (Real.log u * a)) = fun a : ℝ ↦ u ^ a :=
      funext fun a ↦ (Real.rpow_def_of_pos hu a).symm
    rw [hfun] at h0
    refine h0.congr_deriv ?_
    rw [← Real.rpow_def_of_pos hu]
    ring
  have hd : HasDerivAt
      (fun a : ℝ ↦ Real.log a - c0 - Real.log (Real.Gamma a⁻¹) - u ^ a)
      (α⁻¹ - (deriv Real.Gamma α⁻¹ * -(α ^ 2)⁻¹) / Real.Gamma α⁻¹ - u ^ α * Real.log u) α :=
    ((hloga.sub_const c0).sub hlogG).sub hupow
  have heq : (fun a : ℝ ↦ Real.log a - c0 - Real.log (Real.Gamma a⁻¹) - u ^ a) =ᶠ[nhds α]
      fun a ↦ Real.log (esepPDFReal 0 1 ε a x) := by
    filter_upwards [Ioi_mem_nhds hα] with a (ha : 0 < a)
    have hGa : 0 < Real.Gamma a⁻¹ := Real.Gamma_pos_of_pos (inv_pos.mpr ha)
    rw [← esepSingleLogLik_eq_log_pdf one_pos hε ha x, esepSingleLogLik_def, skewScaleFactor_def]
    simp only [sub_zero, mul_one]
    rw [Real.log_div ha.ne' (by positivity), Real.log_mul (by positivity) hGa.ne',
      Real.div_rpow (abs_nonneg x) hk.le]
    dsimp only [u, c0]
    ring
  refine (hd.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [esepScoreAlpha_def, one_div, Real.div_rpow (abs_nonneg x) hk.le,
    Real.log_div (abs_pos.mpr hx).ne' hk.ne']
  have hα_ne : α ≠ 0 := hα.ne'
  have hG_ne : Real.Gamma α⁻¹ ≠ 0 := hGpos.ne'
  field_simp
  ring

/-- Concrete counterexample to the mixed score sign convention between `MCOA3.tex`, line 210
($\psi = \partial(-\log f)$) and Equation (3.5) (lines 247–250): at $\varepsilon = 0, \alpha = 2$,
$\psi_\theta$ and $\psi_\sigma$ equal $+\partial \log f$ (opposite sign to $\partial(-\log f)$),
whereas $\psi_\varepsilon$ and $\psi_\alpha$ equal $-\partial \log f = +\partial(-\log f)$ (opposite
sign to $+\partial \log f$). -/
theorem counterexample_esep_score_sign_convention :
    deriv (fun t ↦ -Real.log (esepPDFReal t 1 0 2 1)) 0 = -1 ∧
      esepScoreTheta 0 2 1 = 1 ∧
      deriv (fun s ↦ -Real.log (esepPDFReal 0 s 0 2 0)) 1 = 1 ∧
      esepScoreSigma 0 2 0 = -1 ∧
      deriv (fun e ↦ Real.log (esepPDFReal 0 1 e 2 1)) 0 = -1 ∧
      esepScoreEps 0 2 1 = 1 ∧
      (deriv (fun a ↦ Real.log (esepPDFReal 0 1 0 a 1)) 2 ≠ esepScoreAlpha 0 2 1 ∨
        deriv (fun a ↦ Real.log (esepPDFReal 0 1 0 a 2)) 2 ≠ esepScoreAlpha 0 2 2) := by
  have hε : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  have hd_t : deriv (fun t ↦ -Real.log (esepPDFReal t 1 0 2 1)) 0 = -(esepScoreTheta 0 2 1) :=
    (hasDerivAt_log_esepPDFReal_theta hε two_pos one_ne_zero).neg.deriv
  have hs_t : esepScoreTheta 0 2 1 = 1 := by
    rw [esepScoreTheta_of_pos one_pos]
    norm_num
  have hd_s : deriv (fun s ↦ -Real.log (esepPDFReal 0 s 0 2 0)) 1 = -(esepScoreSigma 0 2 0) :=
    (hasDerivAt_log_esepPDFReal_sigma hε two_pos 0).neg.deriv
  have hs_s : esepScoreSigma 0 2 0 = -1 := by
    rw [esepScoreSigma_def]
    simp
  have hd_e : deriv (fun e ↦ Real.log (esepPDFReal 0 1 e 2 1)) 0 = -(esepScoreEps 0 2 1) :=
    (hasDerivAt_log_esepPDFReal_eps hε two_pos 1).deriv
  have hs_e : esepScoreEps 0 2 1 = 1 := by
    rw [esepScoreEps_of_pos one_pos]
    have h2 : (2 : ℝ) ^ ((2 : ℝ) / 2) = 2 := by norm_num
    rw [h2]
    norm_num
  have hd_a1 : deriv (fun a ↦ Real.log (esepPDFReal 0 1 0 a 1)) 2 = -(esepScoreAlpha 0 2 1) :=
    (hasDerivAt_log_esepPDFReal_alpha hε two_pos one_ne_zero).deriv
  have hd_a2 : deriv (fun a ↦ Real.log (esepPDFReal 0 1 0 a 2)) 2 = -(esepScoreAlpha 0 2 2) :=
    (hasDerivAt_log_esepPDFReal_alpha hε two_pos two_ne_zero).deriv
  refine ⟨by rw [hd_t, hs_t], hs_t, by rw [hd_s, hs_s]; norm_num, hs_s,
    by rw [hd_e, hs_e], hs_e, ?_⟩
  rw [hd_a1, hd_a2]
  by_contra hcon
  push Not at hcon
  have h1 : esepScoreAlpha 0 2 1 = 0 := by linarith [hcon.1]
  have h2 : esepScoreAlpha 0 2 2 = 0 := by linarith [hcon.2]
  have hdiff : esepScoreAlpha 0 2 2 - esepScoreAlpha 0 2 1 = (5 / 4 : ℝ) * Real.log 2 := by
    rw [esepScoreAlpha_of_pos (by norm_num : (0 : ℝ) < 2), esepScoreAlpha_of_pos one_pos]
    have hsq2 : (√2 * (1 - (0 : ℝ))) ^ (2 : ℝ) = 2 := by norm_num
    have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    have h12 : (1 : ℝ) ^ (2 : ℝ) = 1 := by norm_num
    have hlog_sq : Real.log (√2 * (1 - (0 : ℝ))) = (1 / 2 : ℝ) * Real.log 2 := by
      rw [sub_zero, mul_one, Real.sqrt_eq_rpow, Real.log_rpow two_pos]
    rw [hsq2, h22, h12, hlog_sq, Real.log_one]
    ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  linarith

/-! ### Part 2: Asymptotic tail behavior of ESEP scores (Theorem 3.1) -/

private lemma tendsto_atBot_of_neg_atTop {f g : ℝ → ℝ} {l : Filter ℝ}
    (heq : ∀ x, f x = g (-x)) (hg : Tendsto g atTop l) : Tendsto f atBot l :=
  (hg.comp tendsto_neg_atBot_atTop).congr fun x ↦ (heq x).symm

private lemma tendsto_atBot_of_neg_atTop_neg {f g : ℝ → ℝ} {L : ℝ}
    (heq : ∀ x, f x = -g (-x)) (hg : Tendsto g atTop (𝓝 L)) : Tendsto f atBot (𝓝 (-L)) :=
  tendsto_atBot_of_neg_atTop heq hg.neg

private lemma tendsto_rpow_mul_log_sub_atTop {α c : ℝ} (hα : 0 < α) :
    Tendsto (fun x : ℝ ↦ x ^ α * (Real.log x - c)) atTop atTop :=
  (tendsto_rpow_atTop hα).atTop_mul_atTop₀
    (Filter.tendsto_atTop_add_const_right atTop (-c) Real.tendsto_log_atTop)

/-- Theorem 3.1(a), location score (`x → +∞`): for $\alpha > 1$, $|\psi_\theta(x)| \to \infty$. -/
theorem tendsto_abs_esepScoreTheta_atTop_of_one_lt {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 1 < α) :
    Tendsto (fun x ↦ |esepScoreTheta ε α x|) atTop atTop := by
  have hs : 0 < √2 * (1 - ε) := mul_pos (Real.sqrt_pos.mpr two_pos) (by linarith [hε.2])
  have hc : 0 < α / (√2 * (1 - ε)) ^ α := div_pos (by linarith) (Real.rpow_pos_of_pos hs α)
  refine ((tendsto_rpow_atTop (by linarith : 0 < α - 1)).const_mul_atTop hc).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [esepScoreTheta_of_pos hx, abs_of_pos (by positivity)]; ring

/-- Theorem 3.1(a), location score (`x → -∞`): for $\alpha > 1$, $|\psi_\theta(x)| \to \infty$. -/
theorem tendsto_abs_esepScoreTheta_atBot_of_one_lt {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 1 < α) :
    Tendsto (fun x ↦ |esepScoreTheta ε α x|) atBot atTop :=
  tendsto_atBot_of_neg_atTop (fun x ↦ by rw [esepScoreTheta_neg (-ε), neg_neg, abs_neg])
    (tendsto_abs_esepScoreTheta_atTop_of_one_lt (mem_Ioo_neg_of_mem_Ioo hε) hα)

/-- Theorem 3.1(b), location score (`x → +∞`): for $0 < \alpha < 1$, $\psi_\theta(x) \to 0$. -/
theorem tendsto_esepScoreTheta_atTop_of_lt_one (ε : ℝ) {α : ℝ} (hα : 0 < α ∧ α < 1) :
    Tendsto (esepScoreTheta ε α) atTop (𝓝 0) := by
  let c := α / (√2 * (1 - ε)) ^ α
  have hlim : Tendsto (fun x : ℝ ↦ c * x ^ (-(1 - α))) atTop (𝓝 (c * 0)) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α)).const_mul c
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [esepScoreTheta_of_pos hx, show -(1 - α) = α - 1 by ring]; dsimp only [c]; ring

/-- Theorem 3.1(b), location score (`x → -∞`): for $0 < \alpha < 1$, $\psi_\theta(x) \to 0$. -/
theorem tendsto_esepScoreTheta_atBot_of_lt_one (ε : ℝ) {α : ℝ} (hα : 0 < α ∧ α < 1) :
    Tendsto (esepScoreTheta ε α) atBot (𝓝 0) := by
  have h := tendsto_atBot_of_neg_atTop_neg (fun x ↦ by rw [esepScoreTheta_neg (-ε), neg_neg])
    (tendsto_esepScoreTheta_atTop_of_lt_one (-ε) hα)
  rw [neg_neg, neg_zero] at h; exact h

/-- Theorem 3.1(c), location score (`x → +∞`) for $\alpha = 1$. -/
theorem tendsto_esepScoreTheta_one_atTop (ε : ℝ) :
    Tendsto (esepScoreTheta ε 1) atTop (𝓝 (1 / (√2 * (1 - ε)))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [esepScoreTheta_of_pos hx]; simp

/-- Theorem 3.1(c), location score (`x → -∞`) for $\alpha = 1$. -/
theorem tendsto_esepScoreTheta_one_atBot (ε : ℝ) :
    Tendsto (esepScoreTheta ε 1) atBot (𝓝 (-1 / (√2 * (1 + ε)))) := by
  have h := tendsto_atBot_of_neg_atTop_neg (fun x ↦ by rw [esepScoreTheta_neg (-ε), neg_neg])
    (tendsto_esepScoreTheta_one_atTop (-ε))
  have hlim : -(1 / (√2 * (1 - -ε))) = -1 / (√2 * (1 + ε)) := by ring
  rw [neg_neg, hlim] at h; exact h

/-- Theorem 3.1, scale score (`x → +∞`): for all $\alpha > 0$, $\psi_\sigma(x) \to \infty$. -/
theorem tendsto_esepScoreSigma_atTop {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) :
    Tendsto (esepScoreSigma ε α) atTop atTop := by
  have hs : 0 < √2 * (1 - ε) := mul_pos (Real.sqrt_pos.mpr two_pos) (by linarith [hε.2])
  have hc : 0 < α / (√2 * (1 - ε)) ^ α := div_pos hα (Real.rpow_pos_of_pos hs α)
  refine (Filter.tendsto_atTop_add_const_right atTop (-1)
    ((tendsto_rpow_atTop hα).const_mul_atTop hc)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [esepScoreSigma_of_pos hx]; ring

/-- Theorem 3.1, scale score (`x → -∞`): for all $\alpha > 0$, $\psi_\sigma(x) \to \infty$. -/
theorem tendsto_esepScoreSigma_atBot {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) :
    Tendsto (esepScoreSigma ε α) atBot atTop :=
  tendsto_atBot_of_neg_atTop (fun x ↦ by rw [esepScoreSigma_neg (-ε), neg_neg])
    (tendsto_esepScoreSigma_atTop (mem_Ioo_neg_of_mem_Ioo hε) hα)

/-- Theorem 3.1, skewness score (`x → +∞`) for $\alpha > 0$. -/
theorem tendsto_esepScoreEps_atTop {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) :
    Tendsto (esepScoreEps ε α) atTop atTop := by
  have h1 : 0 < 1 - ε := by linarith [hε.2]
  have hc : 0 < α / ((2 : ℝ) ^ (α / 2) * (1 - ε) ^ (α + 1)) := by positivity
  refine ((tendsto_rpow_atTop hα).const_mul_atTop hc).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [esepScoreEps_of_pos hx]; ring

/-- Theorem 3.1, skewness score magnitude (`x → +∞`). -/
theorem tendsto_abs_esepScoreEps_atTop {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) :
    Tendsto (fun x ↦ |esepScoreEps ε α x|) atTop atTop :=
  tendsto_abs_atTop_atTop.comp (tendsto_esepScoreEps_atTop hε hα)

/-- Theorem 3.1, skewness score magnitude (`x → -∞`). -/
theorem tendsto_abs_esepScoreEps_atBot {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) :
    Tendsto (fun x ↦ |esepScoreEps ε α x|) atBot atTop :=
  tendsto_atBot_of_neg_atTop (fun x ↦ by rw [esepScoreEps_neg (-ε), neg_neg, abs_neg])
    (tendsto_abs_esepScoreEps_atTop (mem_Ioo_neg_of_mem_Ioo hε) hα)

/-- Theorem 3.1, shape score (`x → +∞`): for all $\alpha > 0$, $\psi_\alpha(x) \to \infty$. -/
theorem tendsto_esepScoreAlpha_atTop {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) :
    Tendsto (esepScoreAlpha ε α) atTop atTop := by
  have hs : 0 < √2 * (1 - ε) := mul_pos (Real.sqrt_pos.mpr two_pos) (by linarith [hε.2])
  have hc : 0 < ((√2 * (1 - ε)) ^ α)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos hs α)
  let C := -((Real.Gamma (1 / α) + deriv Real.Gamma (1 / α) * α⁻¹) / (α * Real.Gamma (1 / α)))
  refine (Filter.tendsto_atTop_add_const_right atTop C
    ((tendsto_rpow_mul_log_sub_atTop (c := Real.log (√2 * (1 - ε))) hα).const_mul_atTop
      hc)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [esepScoreAlpha_of_pos hx]; dsimp only [C]; ring

/-- Theorem 3.1, shape score (`x → -∞`): for all $\alpha > 0$, $\psi_\alpha(x) \to \infty$. -/
theorem tendsto_esepScoreAlpha_atBot {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) :
    Tendsto (esepScoreAlpha ε α) atBot atTop :=
  tendsto_atBot_of_neg_atTop (fun x ↦ by rw [esepScoreAlpha_neg (-ε), neg_neg])
    (tendsto_esepScoreAlpha_atTop (mem_Ioo_neg_of_mem_Ioo hε) hα)

/-- **Theorem 3.1(a)**: for $\alpha > 1$ and $\varepsilon \in (-1, 1)$, all four score functions
$\psi_\theta, \psi_\sigma, \psi_\varepsilon, \psi_\alpha$ are unbounded at both tails. -/
theorem theorem_3_1_a {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 1 < α) :
    Tendsto (fun x ↦ |esepScoreTheta ε α x|) atTop atTop ∧
    Tendsto (fun x ↦ |esepScoreTheta ε α x|) atBot atTop ∧
    Tendsto (esepScoreSigma ε α) atTop atTop ∧
    Tendsto (esepScoreSigma ε α) atBot atTop ∧
    Tendsto (fun x ↦ |esepScoreEps ε α x|) atTop atTop ∧
    Tendsto (fun x ↦ |esepScoreEps ε α x|) atBot atTop ∧
    Tendsto (esepScoreAlpha ε α) atTop atTop ∧
    Tendsto (esepScoreAlpha ε α) atBot atTop :=
  ⟨tendsto_abs_esepScoreTheta_atTop_of_one_lt hε hα,
   tendsto_abs_esepScoreTheta_atBot_of_one_lt hε hα,
   tendsto_esepScoreSigma_atTop hε (by linarith), tendsto_esepScoreSigma_atBot hε (by linarith),
   tendsto_abs_esepScoreEps_atTop hε (by linarith), tendsto_abs_esepScoreEps_atBot hε (by linarith),
   tendsto_esepScoreAlpha_atTop hε (by linarith), tendsto_esepScoreAlpha_atBot hε (by linarith)⟩

/-- **Theorem 3.1(b)**: for $0 < \alpha < 1$ and $\varepsilon \in (-1, 1)$, $\psi_\theta(x) \to 0$
as $x \to \pm\infty$, while $\psi_\sigma, \psi_\varepsilon, \psi_\alpha$ diverge at both tails. -/
theorem theorem_3_1_b {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α ∧ α < 1) :
    Tendsto (esepScoreTheta ε α) atTop (𝓝 0) ∧
    Tendsto (esepScoreTheta ε α) atBot (𝓝 0) ∧
    Tendsto (esepScoreSigma ε α) atTop atTop ∧
    Tendsto (esepScoreSigma ε α) atBot atTop ∧
    Tendsto (fun x ↦ |esepScoreEps ε α x|) atTop atTop ∧
    Tendsto (fun x ↦ |esepScoreEps ε α x|) atBot atTop ∧
    Tendsto (esepScoreAlpha ε α) atTop atTop ∧
    Tendsto (esepScoreAlpha ε α) atBot atTop :=
  ⟨tendsto_esepScoreTheta_atTop_of_lt_one ε hα, tendsto_esepScoreTheta_atBot_of_lt_one ε hα,
   tendsto_esepScoreSigma_atTop hε hα.1, tendsto_esepScoreSigma_atBot hε hα.1,
   tendsto_abs_esepScoreEps_atTop hε hα.1, tendsto_abs_esepScoreEps_atBot hε hα.1,
   tendsto_esepScoreAlpha_atTop hε hα.1, tendsto_esepScoreAlpha_atBot hε hα.1⟩

/-- **Theorem 3.1(c)**: for $\alpha = 1$ and $\varepsilon \in (-1, 1)$, $\psi_\theta(x)$ has finite
limits $\frac{1}{\sqrt{2}(1 - \varepsilon)}$ ($x \to +\infty$) and $-\frac{1}{\sqrt{2}(1 +
\varepsilon)}$ ($x \to -\infty$), while $\psi_\sigma, \psi_\varepsilon, \psi_\alpha$ diverge at
both tails. -/
theorem theorem_3_1_c {ε : ℝ} (hε : ε ∈ Ioo (-1) 1) :
    Tendsto (esepScoreTheta ε 1) atTop (𝓝 (1 / (√2 * (1 - ε)))) ∧
    Tendsto (esepScoreTheta ε 1) atBot (𝓝 (-1 / (√2 * (1 + ε)))) ∧
    Tendsto (esepScoreSigma ε 1) atTop atTop ∧
    Tendsto (esepScoreSigma ε 1) atBot atTop ∧
    Tendsto (fun x ↦ |esepScoreEps ε 1 x|) atTop atTop ∧
    Tendsto (fun x ↦ |esepScoreEps ε 1 x|) atBot atTop ∧
    Tendsto (esepScoreAlpha ε 1) atTop atTop ∧
    Tendsto (esepScoreAlpha ε 1) atBot atTop :=
  ⟨tendsto_esepScoreTheta_one_atTop ε, tendsto_esepScoreTheta_one_atBot ε,
   tendsto_esepScoreSigma_atTop hε zero_lt_one, tendsto_esepScoreSigma_atBot hε zero_lt_one,
   tendsto_abs_esepScoreEps_atTop hε zero_lt_one, tendsto_abs_esepScoreEps_atBot hε zero_lt_one,
   tendsto_esepScoreAlpha_atTop hε zero_lt_one, tendsto_esepScoreAlpha_atBot hε zero_lt_one⟩

/-- Theorem 3.1(a), signed location score (`x → +∞`): for $\alpha > 1$ and $\varepsilon \in (-1,
1)$, $\psi_\theta(x) \to +\infty$. -/
theorem tendsto_esepScoreTheta_atTop_of_one_lt {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 1 < α) :
    Tendsto (esepScoreTheta ε α) atTop atTop := by
  have hs : 0 < √2 * (1 - ε) := mul_pos (Real.sqrt_pos.mpr two_pos) (by linarith [hε.2])
  have hc : 0 < α / (√2 * (1 - ε)) ^ α := div_pos (by linarith) (Real.rpow_pos_of_pos hs α)
  refine ((tendsto_rpow_atTop (by linarith : 0 < α - 1)).const_mul_atTop hc).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [esepScoreTheta_of_pos hx]; ring

/-- Theorem 3.1(a), signed location score (`x → -∞`): for $\alpha > 1$ and $\varepsilon \in (-1,
1)$, $\psi_\theta(x) \to -\infty$ (`MCOA3.tex`, line 254 prints $+\infty$). -/
theorem tendsto_esepScoreTheta_atBot_of_one_lt {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 1 < α) :
    Tendsto (esepScoreTheta ε α) atBot atBot :=
  (tendsto_neg_atTop_atBot.comp
    ((tendsto_esepScoreTheta_atTop_of_one_lt (mem_Ioo_neg_of_mem_Ioo hε) hα).comp
      tendsto_neg_atBot_atTop)).congr fun x ↦ (esepScoreTheta_neg_symm ε α x).symm

/-- Theorem 3.1(a)–(c), signed skewness score (`x → -∞`): for all $\alpha > 0$ and $\varepsilon
\in (-1, 1)$, $\psi_\varepsilon(x) \to -\infty$ (`MCOA3.tex`, lines 254–256 print $+\infty$). -/
theorem tendsto_esepScoreEps_atBot {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) :
    Tendsto (esepScoreEps ε α) atBot atBot :=
  (tendsto_neg_atTop_atBot.comp
    ((tendsto_esepScoreEps_atTop (mem_Ioo_neg_of_mem_Ioo hε) hα).comp
      tendsto_neg_atBot_atTop)).congr fun x ↦ (esepScoreEps_neg_symm ε α x).symm

/-- Counterexample to the left-tail $+\infty$ and unsplit $\alpha = 1$ claims in Theorem 3.1(a)–(c)
(`MCOA3.tex`, lines 254–256):
1. For $\alpha > 1$ (including $\alpha = 2$), $\psi_\theta(x) \to -\infty$ as $x \to -\infty$, so
   `¬ Tendsto (esepScoreTheta ε α) atBot atTop`.
2. For all $\alpha > 0$ (covering $\alpha \in \{2, 1/2, 1\}$), $\psi_\varepsilon(x) \to -\infty$ as
   $x \to -\infty$, so `¬ Tendsto (esepScoreEps ε α) atBot atTop`.
3. For $\alpha = 1$ and $\varepsilon = 1/2$, left and right limits of $\psi_\theta$ differ
   (`-2/(3√2) ≠ 2/√2`), so no two-sided cocompact limit exists. -/
theorem counterexample_theorem_3_1_atBot_neg :
    (∀ {ε α : ℝ}, ε ∈ Ioo (-1) 1 → 1 < α →
      Tendsto (esepScoreTheta ε α) atBot atBot ∧ ¬ Tendsto (esepScoreTheta ε α) atBot atTop) ∧
    (∀ {ε α : ℝ}, ε ∈ Ioo (-1) 1 → 0 < α →
      Tendsto (esepScoreEps ε α) atBot atBot ∧ ¬ Tendsto (esepScoreEps ε α) atBot atTop) ∧
    (∀ L : ℝ, ¬ Tendsto (esepScoreTheta (1 / 2) 1) (Filter.cocompact ℝ) (𝓝 L)) := by
  refine ⟨fun {ε α} hε hα ↦ ?_, fun {ε α} hε hα ↦ ?_, fun L hL ↦ ?_⟩
  · have hbot := tendsto_esepScoreTheta_atBot_of_one_lt hε hα
    refine ⟨hbot, fun htop ↦ ?_⟩
    obtain ⟨x, hx1, hx2⟩ :=
      ((tendsto_atTop.mp htop 1).and (tendsto_atBot.mp hbot 0)).exists
    linarith
  · have hbot := tendsto_esepScoreEps_atBot hε hα
    refine ⟨hbot, fun htop ↦ ?_⟩
    obtain ⟨x, hx1, hx2⟩ :=
      ((tendsto_atTop.mp htop 1).and (tendsto_atBot.mp hbot 0)).exists
    linarith
  · have hr := tendsto_nhds_unique (hL.mono_left atTop_le_cocompact)
      (tendsto_esepScoreTheta_one_atTop (1 / 2))
    have hl := tendsto_nhds_unique (hL.mono_left atBot_le_cocompact)
      (tendsto_esepScoreTheta_one_atBot (1 / 2))
    have hpos : 0 < √2 := Real.sqrt_pos.mpr two_pos
    have ha : -1 / (√2 * (1 + (1 / 2 : ℝ))) < 0 :=
      div_neg_of_neg_of_pos (by norm_num) (by positivity)
    have hb : 0 < 1 / (√2 * (1 - (1 / 2 : ℝ))) := div_pos one_pos (by positivity)
    linarith

/-! ### Part 3: Influence function and gross-error sensitivity (Corollary 3.1) -/

/-- **Corollary 3.1 (coordinate form, Equation 3.6)**: for any $3 \times 3$ sensitivity matrix $M$,
$\mathrm{IF}_i(x) = \sum_{j=1}^3 (M^{-1})_{ij} \Psi_j(x)$. -/
theorem influenceVec_esepScoreVec_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (ε α x : ℝ) (i : Fin 3) :
    influenceVec M (esepScoreVec ε α) x i = ∑ j : Fin 3, M⁻¹ i j * esepScoreVec ε α x j :=
  influenceVec_apply M (esepScoreVec ε α) x i

/-- Explicit three-term expansion of `influenceVec M (esepScoreVec ε α) x i`. -/
theorem influenceVec_esepScoreVec_expand (M : Matrix (Fin 3) (Fin 3) ℝ) (ε α x : ℝ) (i : Fin 3) :
    influenceVec M (esepScoreVec ε α) x i =
      M⁻¹ i 0 * esepScoreTheta ε α x + M⁻¹ i 1 * esepScoreSigma ε α x +
        M⁻¹ i 2 * esepScoreEps ε α x := by
  rw [influenceVec_esepScoreVec_apply, Fin.sum_univ_three]; simp [add_assoc]

private lemma not_bddAbove_of_tendsto_atTop {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) :
    ¬ BddAbove (Set.range fun x ↦ |f x|) := by
  rintro ⟨B, hB⟩
  obtain ⟨x, hx⟩ := (tendsto_atTop.mp hf (max B 0 + 1)).exists
  linarith [hB ⟨x, rfl⟩, le_abs_self (f x), le_max_left B 0]

/-- **Corollary 3.1 (unbounded gross-error sensitivity, Equation 3.7)**: for any invertible matrix
$M$, $\varepsilon \in (-1, 1)$, and $\alpha > 0$, $\gamma_u^*(M, \Psi_{\mathrm{ESEP}}) = \top$. -/
theorem grossErrorSensitivity_esepScoreVec_eq_top {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsUnit M.det) {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) :
    grossErrorSensitivity M (esepScoreVec ε α) = ⊤ :=
  grossErrorSensitivity_eq_top_of_unbounded_coord hM
    ⟨1, not_bddAbove_of_tendsto_atTop (tendsto_esepScoreSigma_atTop hε hα)⟩

/-! ### Part 4: Information-standardized sensitivity and pairwise products (Corollary 3.2) -/

/-- **Corollary 3.2 (unbounded information-standardized sensitivity, Equation 3.8)**: for any
positive-definite Fisher matrix $I_{\mathrm{mat}}$, $\varepsilon \in (-1, 1)$, and $\alpha > 0$,
$\gamma_i^*(I_{\mathrm{mat}}, \Psi_{\mathrm{ESEP}}) = \top$. -/
theorem infoStandardizedSensitivity_esepScoreVec_eq_top {I_mat : Matrix (Fin 3) (Fin 3) ℝ}
    (hPos : I_mat.PosDef) {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) :
    infoStandardizedSensitivity I_mat I_mat (esepScoreVec ε α) = ⊤ :=
  infoStandardizedSensitivity_eq_top_of_posDef_of_unbounded_coord hPos
    ⟨1, not_bddAbove_of_tendsto_atTop (tendsto_esepScoreSigma_atTop hε hα)⟩

/-- Corollary 3.2, Item 1 (`x → +∞`, $\alpha = 1$). -/
theorem cor32_item1_atTop {ε : ℝ} (hε : ε ∈ Ioo (-1) 1) :
    Tendsto (fun x ↦ (esepScoreTheta ε 1 x) ^ 2) atTop (𝓝 ((√2 * (1 - ε)) ^ (-2 : ℝ))) := by
  have hs : 0 < √2 * (1 - ε) := mul_pos (Real.sqrt_pos.mpr two_pos) (by linarith [hε.2])
  have hsq : (1 / (√2 * (1 - ε))) ^ 2 = (√2 * (1 - ε)) ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs.le, Real.rpow_natCast,
      one_div, inv_pow]
  rw [← hsq]; exact (tendsto_esepScoreTheta_one_atTop ε).pow 2

/-- Corollary 3.2, Item 1 (`x → -∞`, $\alpha = 1$). -/
theorem cor32_item1_atBot {ε : ℝ} (hε : ε ∈ Ioo (-1) 1) :
    Tendsto (fun x ↦ (esepScoreTheta ε 1 x) ^ 2) atBot (𝓝 ((√2 * (1 + ε)) ^ (-2 : ℝ))) := by
  have hs : 0 < √2 * (1 + ε) := mul_pos (Real.sqrt_pos.mpr two_pos) (by linarith [hε.1])
  have hsq : (-1 / (√2 * (1 + ε))) ^ 2 = (√2 * (1 + ε)) ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs.le, Real.rpow_natCast,
      neg_div, neg_sq, one_div, inv_pow]
  rw [← hsq]; exact (tendsto_esepScoreTheta_one_atBot ε).pow 2

/-- Concrete counterexample to Corollary 3.2, Item 1: at $\varepsilon = 0$ and $\alpha = 1$,
$\lim_{x \to +\infty} \psi_\theta(x)^2 = 1/2 \ne (\sqrt{2}(1 - 0))^{-1}$. -/
theorem counterexample_cor32_item1_exponent :
    Tendsto (fun x ↦ (esepScoreTheta 0 1 x) ^ 2) atTop (𝓝 (1 / 2)) ∧
      (√2 * (1 - (0 : ℝ))) ^ (-1 : ℝ) = (√2)⁻¹ ∧
      (1 / 2 : ℝ) ≠ (√2 * (1 - (0 : ℝ))) ^ (-1 : ℝ) := by
  have h1 := cor32_item1_atTop (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)
  have hval : (√2 * (1 - (0 : ℝ))) ^ (-2 : ℝ) = 1 / 2 := by
    rw [sub_zero, mul_one, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (Real.sqrt_nonneg 2), Real.rpow_natCast, Real.sq_sqrt two_pos.le, one_div]
  have hprint : (√2 * (1 - (0 : ℝ))) ^ (-1 : ℝ) = (√2)⁻¹ := by
    rw [sub_zero, mul_one, Real.rpow_neg_one]
  rw [hval] at h1
  refine ⟨h1, hprint, ?_⟩
  rw [hprint]; intro heq
  have hsq := congrArg (· ^ 2) heq
  rw [inv_pow, Real.sq_sqrt two_pos.le] at hsq; norm_num at hsq

/-- Corollary 3.2, Item 2 (`x → +∞`, $0 < \alpha < 1$). -/
theorem cor32_item2_atTop (ε : ℝ) {α : ℝ} (hα : 0 < α ∧ α < 1) :
    Tendsto (fun x ↦ (esepScoreTheta ε α x) ^ 2) atTop (𝓝 0) := by
  simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
    (tendsto_esepScoreTheta_atTop_of_lt_one ε hα).pow 2

/-- Corollary 3.2, Item 2 (`x → -∞`, $0 < \alpha < 1$). -/
theorem cor32_item2_atBot (ε : ℝ) {α : ℝ} (hα : 0 < α ∧ α < 1) :
    Tendsto (fun x ↦ (esepScoreTheta ε α x) ^ 2) atBot (𝓝 0) := by
  simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
    (tendsto_esepScoreTheta_atBot_of_lt_one ε hα).pow 2

/-- Corollary 3.2, Item 3 (`x → +∞`, $\alpha > 1$). -/
theorem cor32_item3_atTop {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 1 < α) :
    Tendsto (fun x ↦ (esepScoreTheta ε α x) ^ 2) atTop atTop :=
  ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
    (tendsto_abs_esepScoreTheta_atTop_of_one_lt hε hα)).congr fun x ↦ sq_abs (esepScoreTheta ε α x)

/-- Corollary 3.2, Item 3 (`x → -∞`, $\alpha > 1$). -/
theorem cor32_item3_atBot {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 1 < α) :
    Tendsto (fun x ↦ (esepScoreTheta ε α x) ^ 2) atBot atTop :=
  ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
    (tendsto_abs_esepScoreTheta_atBot_of_one_lt hε hα)).congr fun x ↦ sq_abs (esepScoreTheta ε α x)

private lemma esepScoreTheta_mul_esepScoreEps_of_pos {ε α x : ℝ} (hε : ε ∈ Ioo (-1) 1)
    (hx : 0 < x) :
    esepScoreTheta ε α x * esepScoreEps ε α x =
      (α ^ 2 / ((2 : ℝ) ^ α * (1 - ε) ^ (2 * α + 1))) * x ^ (2 * α - 1) := by
  have h1 : 0 < 1 - ε := by linarith [hε.2]
  rw [esepScoreTheta_of_pos hx, esepScoreEps_of_pos hx,
    Real.mul_rpow (Real.sqrt_nonneg 2) h1.le, Real.sqrt_eq_rpow,
    ← Real.rpow_mul two_pos.le, show (1 / 2 : ℝ) * α = α / 2 by ring]
  have hxpow : x ^ (α - 1) * x ^ α = x ^ (2 * α - 1) := by
    rw [← Real.rpow_add hx, show α - 1 + α = 2 * α - 1 by ring]
  have h2pow : (2 : ℝ) ^ (α / 2) * (2 : ℝ) ^ (α / 2) = (2 : ℝ) ^ α := by
    rw [← Real.rpow_add two_pos, show α / 2 + α / 2 = α by ring]
  have h1pow : (1 - ε) ^ α * (1 - ε) ^ (α + 1) = (1 - ε) ^ (2 * α + 1) := by
    rw [← Real.rpow_add h1, show α + (α + 1) = 2 * α + 1 by ring]
  calc α * x ^ (α - 1) / ((2 : ℝ) ^ (α / 2) * (1 - ε) ^ α) *
        (α * x ^ α / ((2 : ℝ) ^ (α / 2) * (1 - ε) ^ (α + 1)))
      = (α ^ 2 * (x ^ (α - 1) * x ^ α)) /
          (((2 : ℝ) ^ (α / 2) * (2 : ℝ) ^ (α / 2)) * ((1 - ε) ^ α * (1 - ε) ^ (α + 1))) := by ring
    _ = (α ^ 2 / ((2 : ℝ) ^ α * (1 - ε) ^ (2 * α + 1))) * x ^ (2 * α - 1) := by
          rw [hxpow, h2pow, h1pow]; ring

/-- Corollary 3.2, Item 4 (`x → +∞`, $\alpha = 1/2$). -/
theorem cor32_item4_atTop {ε : ℝ} (hε : ε ∈ Ioo (-1) 1) :
    Tendsto (fun x ↦ esepScoreTheta ε (1 / 2) x * esepScoreEps ε (1 / 2) x) atTop
      (𝓝 ((4 * √2 * (1 - ε) ^ 2)⁻¹)) := by
  have h1 : 0 < 1 - ε := by linarith [hε.2]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [esepScoreTheta_mul_esepScoreEps_of_pos hε hx]; norm_num [Real.sqrt_eq_rpow]; field_simp

/-- Corollary 3.2, Item 4 (`x → -∞`, $\alpha = 1/2$). -/
theorem cor32_item4_atBot {ε : ℝ} (hε : ε ∈ Ioo (-1) 1) :
    Tendsto (fun x ↦ esepScoreTheta ε (1 / 2) x * esepScoreEps ε (1 / 2) x) atBot
      (𝓝 ((4 * √2 * (1 + ε) ^ 2)⁻¹)) := by
  have h := tendsto_atBot_of_neg_atTop (esepScoreTheta_mul_esepScoreEps_neg ε (1 / 2))
    (cor32_item4_atTop (mem_Ioo_neg_of_mem_Ioo hε))
  have hlim : (4 * √2 * (1 - -ε) ^ 2)⁻¹ = (4 * √2 * (1 + ε) ^ 2)⁻¹ := by ring
  rwa [hlim] at h

/-- Corollary 3.2, Item 5 (`x → +∞`, $0 < \alpha < 1/2$). -/
theorem cor32_item5_atTop {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α ∧ α < 1 / 2) :
    Tendsto (fun x ↦ esepScoreTheta ε α x * esepScoreEps ε α x) atTop (𝓝 0) := by
  let c := α ^ 2 / ((2 : ℝ) ^ α * (1 - ε) ^ (2 * α + 1))
  have hlim : Tendsto (fun x : ℝ ↦ c * x ^ (-(1 - 2 * α))) atTop (𝓝 (c * 0)) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - 2 * α)).const_mul c
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [esepScoreTheta_mul_esepScoreEps_of_pos hε hx, show -(1 - 2 * α) = 2 * α - 1 by ring]

/-- Corollary 3.2, Item 5 (`x → -∞`, $0 < \alpha < 1/2$). -/
theorem cor32_item5_atBot {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α ∧ α < 1 / 2) :
    Tendsto (fun x ↦ esepScoreTheta ε α x * esepScoreEps ε α x) atBot (𝓝 0) :=
  tendsto_atBot_of_neg_atTop (esepScoreTheta_mul_esepScoreEps_neg ε α)
    (cor32_item5_atTop (mem_Ioo_neg_of_mem_Ioo hε) hα)

/-- Corollary 3.2, Item 6 (`x → +∞`, $\alpha > 1/2$). -/
theorem cor32_item6_atTop {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 1 / 2 < α) :
    Tendsto (fun x ↦ esepScoreTheta ε α x * esepScoreEps ε α x) atTop atTop := by
  have h1 : 0 < 1 - ε := by linarith [hε.2]
  have hc : 0 < α ^ 2 / ((2 : ℝ) ^ α * (1 - ε) ^ (2 * α + 1)) := by positivity
  refine ((tendsto_rpow_atTop (by linarith : 0 < 2 * α - 1)).const_mul_atTop hc).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (esepScoreTheta_mul_esepScoreEps_of_pos hε hx).symm

/-- Corollary 3.2, Item 6 (`x → -∞`, $\alpha > 1/2$). -/
theorem cor32_item6_atBot {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 1 / 2 < α) :
    Tendsto (fun x ↦ esepScoreTheta ε α x * esepScoreEps ε α x) atBot atTop :=
  tendsto_atBot_of_neg_atTop (esepScoreTheta_mul_esepScoreEps_neg ε α)
    (cor32_item6_atTop (mem_Ioo_neg_of_mem_Ioo hε) hα)

/-- Corollary 3.2, Item 7 (`x → +∞`, $0 < \alpha < 1/2$). -/
theorem cor32_item7_atTop {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α ∧ α < 1 / 2) :
    Tendsto (fun x ↦ esepScoreTheta ε α x * esepScoreEps ε α x) atTop (𝓝 0) ∧
      Tendsto (fun x ↦ (esepScoreTheta ε α x) ^ 2) atTop (𝓝 0) :=
  ⟨cor32_item5_atTop hε hα, cor32_item2_atTop ε ⟨hα.1, by linarith [hα.2]⟩⟩

/-- Corollary 3.2, Item 7 (`x → -∞`, $0 < \alpha < 1/2$). -/
theorem cor32_item7_atBot {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α ∧ α < 1 / 2) :
    Tendsto (fun x ↦ esepScoreTheta ε α x * esepScoreEps ε α x) atBot (𝓝 0) ∧
      Tendsto (fun x ↦ (esepScoreTheta ε α x) ^ 2) atBot (𝓝 0) :=
  ⟨cor32_item5_atBot hε hα, cor32_item2_atBot ε ⟨hα.1, by linarith [hα.2]⟩⟩

/-- Corollary 3.2, Item 8 (`x → +∞`, $\alpha > 1$). -/
theorem cor32_item8_atTop {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 1 < α) :
    Tendsto (fun x ↦ esepScoreTheta ε α x * esepScoreEps ε α x) atTop atTop ∧
      Tendsto (fun x ↦ (esepScoreTheta ε α x) ^ 2) atTop atTop :=
  ⟨cor32_item6_atTop hε (by linarith), cor32_item3_atTop hε hα⟩

/-- Corollary 3.2, Item 8 (`x → -∞`, $\alpha > 1$). -/
theorem cor32_item8_atBot {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 1 < α) :
    Tendsto (fun x ↦ esepScoreTheta ε α x * esepScoreEps ε α x) atBot atTop ∧
      Tendsto (fun x ↦ (esepScoreTheta ε α x) ^ 2) atBot atTop :=
  ⟨cor32_item6_atBot hε (by linarith), cor32_item3_atBot hε hα⟩

/-- Corollary 3.2, Item 9 (`x → +∞`, $\alpha > 0$). -/
theorem cor32_item9_atTop {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) :
    Tendsto (fun x ↦ (esepScoreEps ε α x) ^ 2) atTop atTop ∧
      Tendsto (fun x ↦ (esepScoreSigma ε α x) ^ 2) atTop atTop ∧
      Tendsto (fun x ↦ esepScoreSigma ε α x * esepScoreEps ε α x) atTop atTop :=
  ⟨((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_abs_esepScoreEps_atTop hε hα)).congr fun x ↦ sq_abs (esepScoreEps ε α x),
   ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_abs_atTop_atTop.comp (tendsto_esepScoreSigma_atTop hε hα))).congr fun x ↦
        sq_abs (esepScoreSigma ε α x),
   (tendsto_esepScoreSigma_atTop hε hα).atTop_mul_atTop₀ (tendsto_esepScoreEps_atTop hε hα)⟩

/-- Corollary 3.2, Item 9 (`x → -∞`, $\alpha > 0$). -/
theorem cor32_item9_atBot {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) :
    Tendsto (fun x ↦ (esepScoreEps ε α x) ^ 2) atBot atTop ∧
      Tendsto (fun x ↦ (esepScoreSigma ε α x) ^ 2) atBot atTop ∧
      Tendsto (fun x ↦ esepScoreSigma ε α x * esepScoreEps ε α x) atBot atBot := by
  obtain ⟨h1, h2, h3⟩ := cor32_item9_atTop (mem_Ioo_neg_of_mem_Ioo hε) hα
  refine ⟨tendsto_atBot_of_neg_atTop (fun x ↦ by rw [esepScoreEps_neg_symm]; ring) h1,
    tendsto_atBot_of_neg_atTop (fun x ↦ by rw [esepScoreSigma_neg_symm]) h2,
    tendsto_atBot_of_neg_atTop (esepScoreSigma_mul_esepScoreEps_neg ε α)
      (tendsto_neg_atTop_atBot.comp h3)⟩

private lemma esepScoreTheta_mul_esepScoreSigma_of_pos {ε α x : ℝ} (hε : ε ∈ Ioo (-1) 1)
    (hx : 0 < x) :
    esepScoreTheta ε α x * esepScoreSigma ε α x =
      -(α / (√2 * (1 - ε)) ^ α) * x ^ (α - 1) +
        (α ^ 2 / (√2 * (1 - ε)) ^ (2 * α)) * x ^ (2 * α - 1) := by
  have hs : 0 < √2 * (1 - ε) := mul_pos (Real.sqrt_pos.mpr two_pos) (by linarith [hε.2])
  rw [esepScoreTheta_of_pos hx, esepScoreSigma_of_pos hx]
  have hxpow : x ^ (α - 1) * x ^ α = x ^ (2 * α - 1) := by
    rw [← Real.rpow_add hx, show α - 1 + α = 2 * α - 1 by ring]
  have hspow : (√2 * (1 - ε)) ^ α * (√2 * (1 - ε)) ^ α = (√2 * (1 - ε)) ^ (2 * α) := by
    rw [← Real.rpow_add hs, show α + α = 2 * α by ring]
  calc α * x ^ (α - 1) / (√2 * (1 - ε)) ^ α * (-1 + α * x ^ α / (√2 * (1 - ε)) ^ α)
      = -(α / (√2 * (1 - ε)) ^ α) * x ^ (α - 1) +
          (α ^ 2 * (x ^ (α - 1) * x ^ α)) / ((√2 * (1 - ε)) ^ α * (√2 * (1 - ε)) ^ α) := by ring
    _ = -(α / (√2 * (1 - ε)) ^ α) * x ^ (α - 1) +
          (α ^ 2 / (√2 * (1 - ε)) ^ (2 * α)) * x ^ (2 * α - 1) := by rw [hxpow, hspow]; ring

/-- Corollary 3.2, Item 10 (`0 < α < 1/2`, `x → +∞`). -/
theorem cor32_item10_lt_atTop {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α ∧ α < 1 / 2) :
    Tendsto (fun x ↦ esepScoreTheta ε α x * esepScoreSigma ε α x) atTop (𝓝 0) := by
  let c1 := -(α / (√2 * (1 - ε)) ^ α)
  let c2 := α ^ 2 / (√2 * (1 - ε)) ^ (2 * α)
  have hsum := ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α)).const_mul c1).add
    ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - 2 * α)).const_mul c2)
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [esepScoreTheta_mul_esepScoreSigma_of_pos hε hx,
    show -(1 - α) = α - 1 by ring, show -(1 - 2 * α) = 2 * α - 1 by ring]

/-- Corollary 3.2, Item 10 (`0 < α < 1/2`, `x → -∞`). -/
theorem cor32_item10_lt_atBot {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α ∧ α < 1 / 2) :
    Tendsto (fun x ↦ esepScoreTheta ε α x * esepScoreSigma ε α x) atBot (𝓝 0) := by
  have h := tendsto_atBot_of_neg_atTop_neg (esepScoreTheta_mul_esepScoreSigma_neg ε α)
    (cor32_item10_lt_atTop (mem_Ioo_neg_of_mem_Ioo hε) hα)
  simpa only [neg_zero] using h

/-- Corollary 3.2, Item 10 (`α = 1/2`, `x → +∞`). -/
theorem cor32_item10_eq_atTop {ε : ℝ} (hε : ε ∈ Ioo (-1) 1) :
    Tendsto (fun x ↦ esepScoreTheta ε (1 / 2) x * esepScoreSigma ε (1 / 2) x) atTop
      (𝓝 ((1 / 2 : ℝ) ^ 2 / (√2 * (1 - ε)) ^ (2 * (1 / 2 : ℝ)))) := by
  let c1 := -((1 / 2 : ℝ) / (√2 * (1 - ε)) ^ (1 / 2 : ℝ))
  let L := (1 / 2 : ℝ) ^ 2 / (√2 * (1 - ε)) ^ (2 * (1 / 2 : ℝ))
  have ht1 : Tendsto (fun x : ℝ ↦ c1 * x ^ (-(1 / 2 : ℝ)) + L) atTop (𝓝 (c1 * 0 + L)) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul c1).add_const L
  simp only [mul_zero, zero_add] at ht1
  refine ht1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [esepScoreTheta_mul_esepScoreSigma_of_pos hε hx]; dsimp only [c1, L]; norm_num

/-- Corollary 3.2, Item 10 (`α = 1/2`, `x → -∞`, matching `Real.sign x = -1`). -/
theorem cor32_item10_eq_atBot {ε : ℝ} (hε : ε ∈ Ioo (-1) 1) :
    Tendsto (fun x ↦ esepScoreTheta ε (1 / 2) x * esepScoreSigma ε (1 / 2) x) atBot
      (𝓝 (-((1 / 2 : ℝ) ^ 2 / (√2 * (1 + ε)) ^ (2 * (1 / 2 : ℝ))))) := by
  have h := tendsto_atBot_of_neg_atTop_neg (esepScoreTheta_mul_esepScoreSigma_neg ε (1 / 2))
    (cor32_item10_eq_atTop (mem_Ioo_neg_of_mem_Ioo hε))
  have hlim : -((1 / 2 : ℝ) ^ 2 / (√2 * (1 - -ε)) ^ (2 * (1 / 2 : ℝ))) =
      -((1 / 2 : ℝ) ^ 2 / (√2 * (1 + ε)) ^ (2 * (1 / 2 : ℝ))) := by ring_nf
  rwa [hlim] at h

/-- Corollary 3.2, Item 11 (`x → +∞`, $\alpha > 1/2$). -/
theorem cor32_item11_atTop {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 1 / 2 < α) :
    Tendsto (fun x ↦ esepScoreTheta ε α x * esepScoreSigma ε α x) atTop atTop := by
  have hs : 0 < √2 * (1 - ε) := mul_pos (Real.sqrt_pos.mpr two_pos) (by linarith [hε.2])
  have hc2 : 0 < α ^ 2 / (√2 * (1 - ε)) ^ (2 * α) := div_pos (sq_pos_of_pos (by linarith))
    (Real.rpow_pos_of_pos hs _)
  let c1 := -(α / (√2 * (1 - ε)) ^ α)
  let c2 := α ^ 2 / (√2 * (1 - ε)) ^ (2 * α)
  have ht0 : Tendsto (fun x : ℝ ↦ c2 + c1 * x ^ (-α)) atTop (𝓝 c2) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := c2)).add
        ((tendsto_rpow_neg_atTop (by linarith : 0 < α)).const_mul c1)
  refine (ht0.pos_mul_atTop hc2 (tendsto_rpow_atTop (by linarith : 0 < 2 * α - 1))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [esepScoreTheta_mul_esepScoreSigma_of_pos hε hx, add_mul, mul_assoc c1,
    ← Real.rpow_add hx, show -α + (2 * α - 1) = α - 1 by ring]; ring

/-- Corollary 3.2, Item 11 (`x → -∞`, $\alpha > 1/2$). -/
theorem cor32_item11_atBot {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 1 / 2 < α) :
    Tendsto (fun x ↦ esepScoreTheta ε α x * esepScoreSigma ε α x) atBot atBot :=
  tendsto_atBot_of_neg_atTop (esepScoreTheta_mul_esepScoreSigma_neg ε α)
    (tendsto_neg_atTop_atBot.comp (cor32_item11_atTop (mem_Ioo_neg_of_mem_Ioo hε) hα))

/-- Corollary 3.2, Item 12 (`x → +∞`, $\alpha = 1/2$). -/
theorem cor32_item12_atTop {ε : ℝ} (hε : ε ∈ Ioo (-1) 1) :
    Tendsto (fun x ↦ esepScoreTheta ε (1 / 2) x * esepScoreEps ε (1 / 2) x) atTop
        (𝓝 ((4 * √2 * (1 - ε) ^ 2)⁻¹)) ∧
      Tendsto (esepScoreEps ε (1 / 2)) atTop atTop :=
  ⟨cor32_item4_atTop hε, tendsto_esepScoreEps_atTop hε (by norm_num)⟩

/-- Corollary 3.2, Item 12 (`x → -∞`, $\alpha = 1/2$). -/
theorem cor32_item12_atBot {ε : ℝ} (hε : ε ∈ Ioo (-1) 1) :
    Tendsto (fun x ↦ esepScoreTheta ε (1 / 2) x * esepScoreEps ε (1 / 2) x) atBot
        (𝓝 ((4 * √2 * (1 + ε) ^ 2)⁻¹)) ∧
      Tendsto (fun x ↦ |esepScoreEps ε (1 / 2) x|) atBot atTop :=
  ⟨cor32_item4_atBot hε, tendsto_abs_esepScoreEps_atBot hε (by norm_num)⟩

private lemma one_sub_abs_le_one_sub_sign_mul (ε x : ℝ) :
    1 - |ε| ≤ 1 - Real.sign x * ε := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx]; linarith [neg_abs_le ε]
  · simp [abs_nonneg]
  · rw [Real.sign_of_pos hx, one_mul]; linarith [le_abs_self ε]

private lemma sqrt_two_mul_skew_ge_abs (ε x : ℝ) :
    √2 * (1 - |ε|) ≤ √2 * (1 - Real.sign x * ε) :=
  mul_le_mul_of_nonneg_left (one_sub_abs_le_one_sub_sign_mul ε x) (Real.sqrt_nonneg 2)

/-- Global boundedness of $|\psi_\theta(x)|$ on $\mathbb{R}$ when $\alpha = 1$ (Laplace case). -/
theorem bddAbove_abs_esepScoreTheta_one {ε : ℝ} (hε : ε ∈ Ioo (-1) 1) :
    BddAbove (Set.range fun x ↦ |esepScoreTheta ε 1 x|) := by
  have hs : 0 < √2 * (1 - |ε|) := mul_pos (Real.sqrt_pos.mpr two_pos)
    (sub_pos.mpr (abs_lt.mpr hε))
  refine ⟨1 / (√2 * (1 - |ε|)), ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [esepScoreTheta_def, sub_self, Real.rpow_zero, Real.rpow_one, one_mul, one_mul, abs_div]
  have hsx := sqrt_two_mul_skew_ge_abs ε x
  rw [abs_of_pos (hs.trans_le hsx)]
  have hsgn : |Real.sign x| ≤ 1 := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [Real.sign_of_neg hx]; norm_num
    · simp
    · rw [Real.sign_of_pos hx]; norm_num
  exact div_le_div₀ zero_le_one hsgn hs hsx

/-- Tail boundedness of $|\psi_\theta(x)|$ on $\{x \in \mathbb{R} \mid r \le |x|\}$ ($r > 0$) for
all $0 < \alpha \le 1$. -/
theorem bddAbove_abs_esepScoreTheta_on_abs_ge {ε α r : ℝ} (hε : ε ∈ Ioo (-1) 1)
    (hα : 0 < α ∧ α ≤ 1) (hr : 0 < r) :
    BddAbove ((fun x ↦ |esepScoreTheta ε α x|) '' {x : ℝ | r ≤ |x|}) := by
  have hs : 0 < √2 * (1 - |ε|) := mul_pos (Real.sqrt_pos.mpr two_pos)
    (sub_pos.mpr (abs_lt.mpr hε))
  refine ⟨α * r ^ (α - 1) / (√2 * (1 - |ε|)) ^ α, ?_⟩
  rintro _ ⟨x, hx, rfl⟩; dsimp only
  have hx_ne : x ≠ 0 := abs_pos.mp (hr.trans_le hx)
  have hsx := sqrt_two_mul_skew_ge_abs ε x
  have hnum : |α * |x| ^ (α - 1) * Real.sign x| ≤ α * r ^ (α - 1) := by
    rw [abs_mul, abs_mul, abs_of_pos hα.1, abs_of_pos (Real.rpow_pos_of_pos (hr.trans_le hx) _)]
    have hsgn : |Real.sign x| ≤ 1 := by
      rcases hx_ne.lt_or_gt with hlt | hgt
      · rw [Real.sign_of_neg hlt]; norm_num
      · rw [Real.sign_of_pos hgt]; norm_num
    have hpow_nn : 0 ≤ α * |x| ^ (α - 1) :=
      mul_nonneg hα.1.le (Real.rpow_nonneg (abs_nonneg x) _)
    calc α * |x| ^ (α - 1) * |Real.sign x| ≤ α * |x| ^ (α - 1) * 1 :=
          mul_le_mul_of_nonneg_left hsgn hpow_nn
      _ = α * |x| ^ (α - 1) := mul_one _
      _ ≤ α * r ^ (α - 1) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hr hx (by linarith [hα.2])) hα.1.le
  have hden : 0 < (√2 * (1 - Real.sign x * ε)) ^ α := Real.rpow_pos_of_pos (hs.trans_le hsx) α
  have hr_nn : 0 ≤ α * r ^ (α - 1) := mul_nonneg hα.1.le (Real.rpow_nonneg hr.le _)
  rw [esepScoreTheta_def, abs_div, abs_of_pos hden]
  exact div_le_div₀ hr_nn hnum (Real.rpow_pos_of_pos hs α)
    (Real.rpow_le_rpow hs.le hsx hα.1.le)

end Papers.arxiv_1707_05857
