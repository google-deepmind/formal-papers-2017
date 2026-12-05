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

public import Papers.arxiv_1707_05857.Distributions
public import Papers.arxiv_1707_05857.RobustnessDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Local Robustness Properties of MLEs in the ESt / ESGT Distribution

Formalizes Section 3.2 (Theorem 3.2 and Corollary 3.4) of `arXiv:1707.05857v1`
(`MCOA3.tex`, lines 349–376) for
$\mathrm{ESt}(\theta, \sigma, \varepsilon, \nu) =
\mathrm{ESGT}(\theta, \sigma, \varepsilon, 2, \nu / 2)$ under standard Lean axioms (see
`RobustnessESGTBreakdown.lean` for Section 3.2.1 Huber–Zhang–Li loss conditions and Corollary 3.5):

1. **Score functions & derivatives** (Eq. (3.9)): `estScoreTheta`,
   `estScoreSigma`, `estScoreEps`, `estNuConst`, `estScoreNu`, `estScoreVec`, derivative
   verification against $\log f_{\mathrm{ESt}}(x; 0, 1, \varepsilon, \nu)$
   (`hasDerivAt_log_estPDFReal_*`), `counterexample_est_score_eps_nu_sign`, and
   `counterexample_est_score_theta_sigma_sign_vs_neg_log`.
2. **Tail behavior** (Theorem 3.2): $\psi_\theta \to 0$, $\psi_\sigma \to \nu$,
   $\psi_\varepsilon \to \pm(\nu + 1)/(1 \mp \varepsilon)$, and $\psi_\nu \to +\infty$.
3. **IF, GES, and ISS boundedness**: uniform coordinate bounds on `estScoreVec`, giving
   `grossErrorSensitivity M (estScoreVec ε ν) < ⊤` and `infoStandardizedSensitivity ... < ⊤`.
4. **Score product limits** (Corollary 3.4): all six limits of
   $\psi_i(x)\psi_j(x)$ as $x \to \pm\infty$, plus `counterexample_cor34_item5_sign`.

## Main declarations

* `Papers.arxiv_1707_05857.estScoreTheta`, `estScoreSigma`, `estScoreEps`, `estNuConst`,
  `estScoreNu`, `estScoreVec`, `counterexample_est_score_eps_nu_sign`,
  `counterexample_est_score_theta_sigma_sign_vs_neg_log`.
* `Papers.arxiv_1707_05857.tendsto_estScoreTheta_atTop`, `tendsto_estScoreTheta_atBot`,
  `tendsto_estScoreSigma_atTop`, `tendsto_estScoreSigma_atBot`, `tendsto_estScoreEps_atTop`,
  `tendsto_estScoreEps_atBot`, `tendsto_estScoreNu_atTop`, `tendsto_estScoreNu_atBot`.
* `Papers.arxiv_1707_05857.estScoreVec_bddAbove_coord`,
  `grossErrorSensitivity_estScoreVec_lt_top`, `infoStandardizedSensitivity_estScoreVec_lt_top`,
  `counterexample_cor34_item5_sign`.

## Formalization notes

* Line 210 vs Eq. (3.9): line 210 defines $\psi = \partial(-\log f)$, whereas
  $\psi_\theta, \psi_\sigma$ equal $+\partial \log f$
  (`counterexample_est_score_theta_sigma_sign_vs_neg_log`), $\psi_\varepsilon$ omits the minus
  sign of $\partial_\varepsilon \log f_{\mathrm{ESt}}$ (`hasDerivAt_log_estPDFReal_eps`), and
  $\psi_\nu$ flips signs on its second and third terms (`counterexample_est_score_eps_nu_sign`).
* Corollary 3.4, item 5 (line 371): omits the numerator factor $\mathrm{sign}(x)$
  (`counterexample_cor34_item5_sign`).
* `MCOA3.tex` duplicates the label `IFESEP` on both Theorem 3.1 and Theorem 3.2.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Topology Matrix

namespace Papers.arxiv_1707_05857

/-! ### 1. Standardized ESt Score Functions (Equation (3.9)) -/

/-- Standardized location score function $\psi_\theta(x)$ for $\mathrm{ESt}(\theta, \sigma,
\varepsilon, \nu)$ from Equation (3.9). -/
def estScoreTheta (ε ν x : ℝ) : ℝ :=
  (ν + 1) * x / (ν * (1 - Real.sign x * ε) ^ 2 + x ^ 2)

/-- Unfolding identity for `estScoreTheta`. -/
theorem estScoreTheta_def (ε ν x : ℝ) :
    estScoreTheta ε ν x = (ν + 1) * x / (ν * (1 - Real.sign x * ε) ^ 2 + x ^ 2) := by
  unfold estScoreTheta; rfl

/-- At $x = 0$, the location score `estScoreTheta ε ν 0` vanishes. -/
@[simp, grind =]
theorem estScoreTheta_zero (ε ν : ℝ) : estScoreTheta ε ν 0 = 0 := by simp [estScoreTheta]

/-- Closed algebraic formula for `estScoreTheta ε ν x` when $x > 0$. -/
theorem estScoreTheta_of_pos {ε ν x : ℝ} (hx : 0 < x) :
    estScoreTheta ε ν x = (ν + 1) * x / (ν * (1 - ε) ^ 2 + x ^ 2) := by
  rw [estScoreTheta, Real.sign_of_pos hx, one_mul]

/-- Closed algebraic formula for `estScoreTheta ε ν x` when $x < 0$. -/
theorem estScoreTheta_of_neg {ε ν x : ℝ} (hx : x < 0) :
    estScoreTheta ε ν x = (ν + 1) * x / (ν * (1 + ε) ^ 2 + x ^ 2) := by
  rw [estScoreTheta, Real.sign_of_neg hx]; ring

/-- Standardized scale score function $\psi_\sigma(x)$ for $\mathrm{ESt}(\theta, \sigma,
\varepsilon, \nu)$ from Equation (3.9). -/
def estScoreSigma (ε ν x : ℝ) : ℝ :=
  (ν + 1) * x ^ 2 / (ν * (1 - Real.sign x * ε) ^ 2 + x ^ 2) - 1

/-- Unfolding identity for `estScoreSigma`. -/
theorem estScoreSigma_def (ε ν x : ℝ) :
    estScoreSigma ε ν x = (ν + 1) * x ^ 2 / (ν * (1 - Real.sign x * ε) ^ 2 + x ^ 2) - 1 := by
  unfold estScoreSigma; rfl

/-- At $x = 0$, the scale score `estScoreSigma ε ν 0` equals $-1$. -/
@[simp, grind =]
theorem estScoreSigma_zero (ε ν : ℝ) : estScoreSigma ε ν 0 = -1 := by simp [estScoreSigma]

/-- Closed algebraic formula for `estScoreSigma ε ν x` when $x > 0$. -/
theorem estScoreSigma_of_pos {ε ν x : ℝ} (hx : 0 < x) :
    estScoreSigma ε ν x = (ν + 1) * x ^ 2 / (ν * (1 - ε) ^ 2 + x ^ 2) - 1 := by
  rw [estScoreSigma, Real.sign_of_pos hx, one_mul]

/-- Closed algebraic formula for `estScoreSigma ε ν x` when $x < 0$. -/
theorem estScoreSigma_of_neg {ε ν x : ℝ} (hx : x < 0) :
    estScoreSigma ε ν x = (ν + 1) * x ^ 2 / (ν * (1 + ε) ^ 2 + x ^ 2) - 1 := by
  rw [estScoreSigma, Real.sign_of_neg hx]; ring

/-- Standardized skewness score function $\psi_\varepsilon(x)$ for $\mathrm{ESt}(\theta, \sigma,
\varepsilon, \nu)$ from Equation (3.9). -/
def estScoreEps (ε ν x : ℝ) : ℝ :=
  (ν + 1) * x ^ 2 * Real.sign x /
    (ν * (1 - Real.sign x * ε) ^ 3 + (1 - Real.sign x * ε) * x ^ 2)

/-- Unfolding identity for `estScoreEps`. -/
theorem estScoreEps_def (ε ν x : ℝ) :
    estScoreEps ε ν x =
      (ν + 1) * x ^ 2 * Real.sign x /
        (ν * (1 - Real.sign x * ε) ^ 3 + (1 - Real.sign x * ε) * x ^ 2) := by
  unfold estScoreEps; rfl

/-- At $x = 0$, the skewness score `estScoreEps ε ν 0` vanishes. -/
@[simp, grind =]
theorem estScoreEps_zero (ε ν : ℝ) : estScoreEps ε ν 0 = 0 := by simp [estScoreEps]

/-- Closed algebraic formula for `estScoreEps ε ν x` when $x > 0$. -/
theorem estScoreEps_of_pos {ε ν x : ℝ} (hx : 0 < x) :
    estScoreEps ε ν x = (ν + 1) * x ^ 2 / (ν * (1 - ε) ^ 3 + (1 - ε) * x ^ 2) := by
  rw [estScoreEps, Real.sign_of_pos hx, one_mul, mul_one]

/-- Closed algebraic formula for `estScoreEps ε ν x` when $x < 0$. -/
theorem estScoreEps_of_neg {ε ν x : ℝ} (hx : x < 0) :
    estScoreEps ε ν x = -((ν + 1) * x ^ 2 / (ν * (1 + ε) ^ 3 + (1 + ε) * x ^ 2)) := by
  rw [estScoreEps, Real.sign_of_neg hx]; ring

/-- Degrees-of-freedom normalizing constant $k(\nu)$ from Equation (3.9). -/
def estNuConst (ν : ℝ) : ℝ :=
  (deriv Real.Gamma ((ν + 1) / 2) * ((1 / 2 : ℝ) * √(ν * Real.pi) * Real.Gamma (ν / 2)) -
      √Real.pi * Real.Gamma ((ν + 1) / 2) *
        ((1 / 2 : ℝ) * ν ^ (-(1 / 2 : ℝ)) * Real.Gamma (ν / 2) +
          deriv Real.Gamma (ν / 2) * ((1 / 2 : ℝ) * √ν))) /
    (√(ν * Real.pi) * Real.Gamma (ν / 2) * Real.Gamma ((ν + 1) / 2))

/-- Unfolding identity for `estNuConst`. -/
theorem estNuConst_def (ν : ℝ) :
    estNuConst ν =
      (deriv Real.Gamma ((ν + 1) / 2) * ((1 / 2 : ℝ) * √(ν * Real.pi) * Real.Gamma (ν / 2)) -
          √Real.pi * Real.Gamma ((ν + 1) / 2) *
            ((1 / 2 : ℝ) * ν ^ (-(1 / 2 : ℝ)) * Real.Gamma (ν / 2) +
              deriv Real.Gamma (ν / 2) * ((1 / 2 : ℝ) * √ν))) /
        (√(ν * Real.pi) * Real.Gamma (ν / 2) * Real.Gamma ((ν + 1) / 2)) := by
  unfold estNuConst; rfl

/-- Standardized degrees-of-freedom score function $\psi_\nu(x)$ for $\mathrm{ESt}(\theta, \sigma,
\varepsilon, \nu)$ from Equation (3.9). -/
def estScoreNu (ε ν x : ℝ) : ℝ :=
  estNuConst ν + (1 / 2 : ℝ) * Real.log (1 + x ^ 2 / (ν * (1 - Real.sign x * ε) ^ 2)) -
    x ^ 2 / (ν ^ 2 * (1 - Real.sign x * ε) ^ 2 + ν * x ^ 2) * ((ν + 1) / 2)

/-- Unfolding identity for `estScoreNu`. -/
theorem estScoreNu_def (ε ν x : ℝ) :
    estScoreNu ε ν x =
      estNuConst ν + (1 / 2 : ℝ) * Real.log (1 + x ^ 2 / (ν * (1 - Real.sign x * ε) ^ 2)) -
        x ^ 2 / (ν ^ 2 * (1 - Real.sign x * ε) ^ 2 + ν * x ^ 2) * ((ν + 1) / 2) := by
  unfold estScoreNu; rfl

/-- At $x = 0$, `estScoreNu ε ν 0` reduces to `estNuConst ν`. -/
@[simp, grind =]
theorem estScoreNu_zero (ε ν : ℝ) : estScoreNu ε ν 0 = estNuConst ν := by simp [estScoreNu]

/-- Closed algebraic formula for `estScoreNu ε ν x` when $x > 0$. -/
theorem estScoreNu_of_pos {ε ν x : ℝ} (hx : 0 < x) :
    estScoreNu ε ν x =
      estNuConst ν + (1 / 2 : ℝ) * Real.log (1 + x ^ 2 / (ν * (1 - ε) ^ 2)) -
        x ^ 2 / (ν ^ 2 * (1 - ε) ^ 2 + ν * x ^ 2) * ((ν + 1) / 2) := by
  rw [estScoreNu, Real.sign_of_pos hx, one_mul]

/-- Closed algebraic formula for `estScoreNu ε ν x` when $x < 0$. -/
theorem estScoreNu_of_neg {ε ν x : ℝ} (hx : x < 0) :
    estScoreNu ε ν x =
      estNuConst ν + (1 / 2 : ℝ) * Real.log (1 + x ^ 2 / (ν * (1 + ε) ^ 2)) -
        x ^ 2 / (ν ^ 2 * (1 + ε) ^ 2 + ν * x ^ 2) * ((ν + 1) / 2) := by
  rw [estScoreNu, Real.sign_of_neg hx, show (1 : ℝ) - -1 * ε = 1 + ε by ring]

/-- Three-component standardized score vector
$\Psi(x) = (\psi_\theta(x), \psi_\sigma(x), \psi_\varepsilon(x))^T$ in `EuclideanSpace ℝ (Fin 3)`
for fixed degrees of freedom $\nu$. -/
def estScoreVec (ε ν x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![estScoreTheta ε ν x, estScoreSigma ε ν x, estScoreEps ε ν x]

/-- Unfolding identity for `estScoreVec`. -/
theorem estScoreVec_def (ε ν x : ℝ) :
    estScoreVec ε ν x =
      WithLp.toLp 2 ![estScoreTheta ε ν x, estScoreSigma ε ν x, estScoreEps ε ν x] := by
  unfold estScoreVec; rfl

/-- Coordinate `0` of `estScoreVec` is `estScoreTheta`. -/
@[simp, grind =]
theorem estScoreVec_apply_zero (ε ν x : ℝ) : estScoreVec ε ν x 0 = estScoreTheta ε ν x := by
  unfold estScoreVec; rfl

/-- Coordinate `1` of `estScoreVec` is `estScoreSigma`. -/
@[simp, grind =]
theorem estScoreVec_apply_one (ε ν x : ℝ) : estScoreVec ε ν x 1 = estScoreSigma ε ν x := by
  unfold estScoreVec; rfl

/-- Coordinate `2` of `estScoreVec` is `estScoreEps`. -/
@[simp, grind =]
theorem estScoreVec_apply_two (ε ν x : ℝ) : estScoreVec ε ν x 2 = estScoreEps ε ν x := by
  unfold estScoreVec; rfl

/-- General coordinate evaluation of `estScoreVec`. -/
theorem estScoreVec_apply (ε ν x : ℝ) (j : Fin 3) :
    estScoreVec ε ν x j = ![estScoreTheta ε ν x, estScoreSigma ε ν x, estScoreEps ε ν x] j := by
  unfold estScoreVec; rfl

/-- Helper rewriting `1 - Real.sign x * ε` as `skewScaleFactor ε x`. -/
private theorem one_sub_sign_mul_eq_skew (ε x : ℝ) :
    1 - Real.sign x * ε = skewScaleFactor ε x := (skewScaleFactor_def ε x).symm

/-- Derivative verification of `estScoreTheta` against
$\partial_\theta \log f_{\mathrm{ESt}}(x; 0, 1, \varepsilon, \nu)$ at any $x \ne 0$. -/
theorem hasDerivAt_log_estPDFReal_theta {ε ν x : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν)
    (hx : x ≠ 0) :
    HasDerivAt (fun t ↦ Real.log (estPDFReal t 1 ε ν x)) (estScoreTheta ε ν x) 0 := by
  have hd := hasDerivAt_estSingleLogLik_theta (θ := 0) one_pos hε hν hx
  have heq : (fun t ↦ Real.log (estPDFReal t 1 ε ν x)) = fun t ↦ estSingleLogLik t 1 ε ν x :=
    funext fun _ ↦ (estSingleLogLik_eq_log_pdf one_pos hε hν x).symm
  rw [← heq] at hd
  refine hd.congr_deriv ?_
  rw [estWeight_def, estScoreTheta_def, one_sub_sign_mul_eq_skew]
  simp only [sub_zero, one_pow, div_one]; ring

/-- Derivative verification of `estScoreSigma` against
$\partial_\sigma \log f_{\mathrm{ESt}}(x; 0, 1, \varepsilon, \nu)$ at $\sigma = 1$. -/
theorem hasDerivAt_log_estPDFReal_sigma {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) (x : ℝ) :
    HasDerivAt (fun s ↦ Real.log (estPDFReal 0 s ε ν x)) (estScoreSigma ε ν x) 1 := by
  have hd := hasDerivAt_estSingleLogLik_sigma (θ := 0) one_pos hε hν x
  have heq : (fun s ↦ Real.log (estPDFReal 0 s ε ν x)) =ᶠ[nhds 1]
      fun s ↦ estSingleLogLik 0 s ε ν x := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with s (hs : 0 < s)
    exact (estSingleLogLik_eq_log_pdf hs hε hν x).symm
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [estWeight_def, estScoreSigma_def, one_sub_sign_mul_eq_skew]
  simp only [sub_zero, one_pow, div_one]; ring

/-- Derivative verification of `estScoreEps` against
$\partial_\varepsilon \log f_{\mathrm{ESt}}(x; 0, 1, \varepsilon, \nu)$ (establishing the exact
sign $-\psi_\varepsilon(x)$). -/
theorem hasDerivAt_log_estPDFReal_eps {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) (x : ℝ) :
    HasDerivAt (fun e ↦ Real.log (estPDFReal 0 1 e ν x)) (-estScoreEps ε ν x) ε := by
  have hd := hasDerivAt_estSingleLogLik_eps (θ := 0) one_pos hε hν x
  have heq : (fun e ↦ Real.log (estPDFReal 0 1 e ν x)) =ᶠ[nhds ε]
      fun e ↦ estSingleLogLik 0 1 e ν x := by
    filter_upwards [isOpen_Ioo.mem_nhds hε] with e (he : e ∈ Ioo (-1) 1)
    exact (estSingleLogLik_eq_log_pdf one_pos he hν x).symm
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [estWeight_def, estScoreEps_def, one_sub_sign_mul_eq_skew]
  simp only [sub_zero, one_pow, div_one, one_mul]
  have hs_ne : skewScaleFactor ε x ≠ 0 := skewScaleFactor_ne_zero hε x
  have hden_ne : ν * skewScaleFactor ε x ^ 2 + x ^ 2 ≠ 0 := by positivity
  field_simp

/-- Derivative verification of the degrees-of-freedom score against
$\partial_\nu \log f_{\mathrm{ESt}}(x; 0, 1, \varepsilon, \nu)$ via `Real.Gamma`
differentiability (`2 * estNuConst ν - estScoreNu ε ν x`, matching $k(\nu)$ with corrected signs on
the second and third terms of Equation (3.9)). -/
theorem hasDerivAt_log_estPDFReal_nu {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) (x : ℝ) :
    HasDerivAt (fun u ↦ Real.log (estPDFReal 0 1 ε u x))
      (2 * estNuConst ν - estScoreNu ε ν x) ν := by
  have hG1_pos : 0 < Real.Gamma ((ν + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG2_pos : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hs_pos : 0 < skewScaleFactor ε x := skewScaleFactor_pos hε x
  have hG1_deriv : HasDerivAt (fun u ↦ Real.Gamma ((u + 1) / 2))
      (deriv Real.Gamma ((ν + 1) / 2) * (1 / 2)) ν :=
    (Real.differentiableOn_Gamma_Ioi.differentiableAt (Ioi_mem_nhds (by linarith))).hasDerivAt.comp
      ν (by simpa using ((hasDerivAt_id ν).add_const (1 : ℝ)).div_const (2 : ℝ))
  have hG2_deriv : HasDerivAt (fun u ↦ Real.Gamma (u / 2))
      (deriv Real.Gamma (ν / 2) * (1 / 2)) ν :=
    (Real.differentiableOn_Gamma_Ioi.differentiableAt (Ioi_mem_nhds (by linarith))).hasDerivAt.comp
      ν (by simpa using (hasDerivAt_id ν).div_const (2 : ℝ))
  have hsqrt_deriv : HasDerivAt Real.sqrt ((1 / 2 : ℝ) * ν ^ (-(1 / 2 : ℝ))) ν := by
    refine (Real.hasDerivAt_sqrt hν.ne').congr_deriv ?_
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hν.le]; ring
  have hden_deriv : HasDerivAt (fun u ↦ √Real.pi * (√u * Real.Gamma (u / 2)))
      (√Real.pi * ((1 / 2 : ℝ) * ν ^ (-(1 / 2 : ℝ)) * Real.Gamma (ν / 2) +
        deriv Real.Gamma (ν / 2) * ((1 / 2 : ℝ) * √ν))) ν :=
    ((hsqrt_deriv.mul hG2_deriv).const_mul √Real.pi).congr_deriv (by ring)
  have hden_ne : √Real.pi * (√ν * Real.Gamma (ν / 2)) ≠ 0 := by positivity
  have hq_pos : 0 < Real.Gamma ((ν + 1) / 2) / (√Real.pi * (√ν * Real.Gamma (ν / 2))) := by
    positivity
  have hlogC : HasDerivAt
      (fun u ↦ Real.log (Real.Gamma ((u + 1) / 2) / (√Real.pi * (√u * Real.Gamma (u / 2)))))
      (estNuConst ν) ν := by
    refine ((hG1_deriv.div hden_deriv hden_ne).log hq_pos.ne').congr_deriv ?_
    simp only [Pi.div_apply]; rw [estNuConst_def, Real.sqrt_mul hν.le]
    have hpi_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsq_ne : √ν ≠ 0 := (Real.sqrt_pos.mpr hν).ne'
    have hG1_ne : Real.Gamma ((ν + 1) / 2) ≠ 0 := hG1_pos.ne'
    have hG2_ne : Real.Gamma (ν / 2) ≠ 0 := hG2_pos.ne'
    field_simp
  let A : ℝ := x ^ 2 / skewScaleFactor ε x ^ 2
  have hA_nonneg : 0 ≤ A := by dsimp [A]; positivity
  have harg_pos : 0 < 1 + A * ν⁻¹ := by positivity
  have harg_deriv : HasDerivAt (fun u ↦ 1 + A * u⁻¹) (-(A / ν ^ 2)) ν :=
    ((hasDerivAt_const ν (1 : ℝ)).add ((hasDerivAt_inv hν.ne').const_mul A)).congr_deriv (by ring)
  have hprod_deriv : HasDerivAt (fun u ↦ ((u + 1) / 2) * Real.log (1 + A * u⁻¹))
      ((1 / 2 : ℝ) * Real.log (1 + A * ν⁻¹) +
        ((ν + 1) / 2) * (-(A / ν ^ 2) / (1 + A * ν⁻¹))) ν :=
    (by simpa using ((hasDerivAt_id ν).add_const (1 : ℝ)).div_const (2 : ℝ) :
      HasDerivAt (fun u : ℝ ↦ (u + 1) / 2) (1 / 2) ν).mul (harg_deriv.log harg_pos.ne')
  have heq : (fun u ↦ Real.log (estPDFReal 0 1 ε u x)) =ᶠ[nhds ν]
      fun u ↦ Real.log (Real.Gamma ((u + 1) / 2) / (√Real.pi * (√u * Real.Gamma (u / 2)))) -
        ((u + 1) / 2) * Real.log (1 + A * u⁻¹) := by
    filter_upwards [Ioi_mem_nhds hν] with u (hu : 0 < u)
    rw [← estSingleLogLik_eq_log_pdf one_pos hε hu x, estSingleLogLik_def]
    have h1 : Real.Gamma ((u + 1) / 2) / (√(u * Real.pi) * 1 * Real.Gamma (u / 2)) =
        Real.Gamma ((u + 1) / 2) / (√Real.pi * (√u * Real.Gamma (u / 2))) := by
      rw [Real.sqrt_mul hu.le]; ring
    have h2 : 1 + (x - 0) ^ 2 / (u * skewScaleFactor ε (x - 0) ^ 2 * 1 ^ 2) = 1 + A * u⁻¹ := by
      dsimp [A]; simp only [sub_zero, one_pow, mul_one]; ring
    rw [h1, h2]
  refine ((hlogC.sub hprod_deriv).congr_of_eventuallyEq heq).congr_deriv ?_
  rw [estScoreNu_def, one_sub_sign_mul_eq_skew]
  have harg_eq : 1 + A * ν⁻¹ = 1 + x ^ 2 / (ν * skewScaleFactor ε x ^ 2) := by dsimp [A]; ring
  rw [harg_eq]; dsimp [A]
  have hs_ne : skewScaleFactor ε x ≠ 0 := hs_pos.ne'
  have hν_ne : ν ≠ 0 := hν.ne'
  have h1_ne : 1 + x ^ 2 / (ν * skewScaleFactor ε x ^ 2) ≠ 0 := by positivity
  have h2_ne : ν ^ 2 * skewScaleFactor ε x ^ 2 + ν * x ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- Concrete counterexample for the signs of $\psi_\varepsilon$ and $\psi_\nu$ in Equation (3.9)
(`MCOA3.tex`, lines 356–357): at $\varepsilon = 0$, $\nu = 1$, $x = 1$, the true partial derivative
$\partial_\varepsilon \log f_{\mathrm{ESt}}(1; 0, 1, \varepsilon, 1)\big|_{\varepsilon = 0} = -1$
disagrees with the unsigned expression $\psi_\varepsilon(1) = +1$, and
$\partial_\nu \log f_{\mathrm{ESt}}(1; 0, 1, 0, \nu)\big|_{\nu = 1} \ne \psi_\nu(1)$. -/
theorem counterexample_est_score_eps_nu_sign :
    deriv (fun e ↦ Real.log (estPDFReal 0 1 e 1 1)) 0 = -1 ∧
      estScoreEps 0 1 1 = 1 ∧
      deriv (fun e ↦ Real.log (estPDFReal 0 1 e 1 1)) 0 ≠ estScoreEps 0 1 1 ∧
      deriv (fun u ↦ Real.log (estPDFReal 0 1 0 u 1)) 1 ≠ estScoreNu 0 1 1 := by
  have hε : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  have hd_eps := (hasDerivAt_log_estPDFReal_eps hε one_pos 1).deriv
  have hd_nu := (hasDerivAt_log_estPDFReal_nu hε one_pos 1).deriv
  have hscore_eps : estScoreEps 0 1 1 = 1 := by rw [estScoreEps_of_pos one_pos]; norm_num
  have hscore_nu : estScoreNu 0 1 1 = estNuConst 1 + (1 / 2 : ℝ) * Real.log 2 - 1 / 2 := by
    rw [estScoreNu_of_pos one_pos]; norm_num
  have hlog2_lt : Real.log 2 < 1 :=
    (Real.log_lt_sub_one_of_pos two_pos (by norm_num)).trans_eq (by norm_num)
  rw [hd_eps, hd_nu, hscore_eps, hscore_nu]
  exact ⟨by norm_num, rfl, by norm_num, fun heq ↦ by linarith⟩

/-- Concrete counterexample for the signs of $\psi_\theta$ and $\psi_\sigma$ in Equation (3.9)
versus line 210 ($\psi = \partial(-\log f)$): at $\varepsilon = 0$ and $\nu = 1$,
$\partial_\theta (-\log f_{\mathrm{ESt}})(1; 0, 1, 0, 1) = -1 \ne +1 = \psi_\theta(1)$ and
$\partial_\sigma (-\log f_{\mathrm{ESt}})(0; 0, \sigma, 0, 1)\big|_{\sigma = 1} = +1 \ne -1 =
\psi_\sigma(0)$ (since Equation (3.9) takes $+\partial \log f$ for $\theta$ and $\sigma$ rather
than $\partial(-\log f)$). -/
theorem counterexample_est_score_theta_sigma_sign_vs_neg_log :
    deriv (fun t ↦ -Real.log (estPDFReal t 1 0 1 1)) 0 = -1 ∧
      estScoreTheta 0 1 1 = 1 ∧
      deriv (fun s ↦ -Real.log (estPDFReal 0 s 0 1 0)) 1 = 1 ∧
      estScoreSigma 0 1 0 = -1 := by
  have hε : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  have hd_t : deriv (fun t ↦ -Real.log (estPDFReal t 1 0 1 1)) 0 = -(estScoreTheta 0 1 1) :=
    (hasDerivAt_log_estPDFReal_theta hε one_pos one_ne_zero).neg.deriv
  have hs_t : estScoreTheta 0 1 1 = 1 := by
    rw [estScoreTheta_of_pos one_pos]; norm_num
  have hd_s : deriv (fun s ↦ -Real.log (estPDFReal 0 s 0 1 0)) 1 = -(estScoreSigma 0 1 0) :=
    (hasDerivAt_log_estPDFReal_sigma hε one_pos 0).neg.deriv
  have hs_s : estScoreSigma 0 1 0 = -1 := estScoreSigma_zero 0 1
  exact ⟨by rw [hd_t, hs_t], hs_t, by rw [hd_s, hs_s]; norm_num, hs_s⟩

/-! ### 2. Tail Limits of Score Functions (Theorem 3.2) -/

/-- Helper: $x^2 \to +\infty$ as $x \to -\infty$. -/
private theorem tendsto_sq_atBot : Tendsto (fun x : ℝ ↦ x ^ 2) atBot atTop := by
  have h : Tendsto (fun x : ℝ ↦ (-x) ^ 2) atBot atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp Filter.tendsto_neg_atBot_atTop
  simpa only [neg_sq] using h

/-- Helper rational tail limit: $(a / x) / (b / x^2 + 1) \to 0$ as $x \to +\infty$. -/
private theorem tendsto_div_id_div_div_sq_add_one_atTop (a b : ℝ) :
    Tendsto (fun x : ℝ ↦ (a / x) / (b / x ^ 2 + 1)) atTop (𝓝 0) := by
  have hden : Tendsto (fun x : ℝ ↦ b / x ^ 2 + 1) atTop (𝓝 (0 + 1)) :=
    ((tendsto_const_nhds (x := b)).div_atTop
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).add (tendsto_const_nhds (x := (1 : ℝ)))
  have hdiv := Filter.Tendsto.div ((tendsto_const_nhds (x := a)).div_atTop tendsto_id) hden
    (by norm_num : (0 : ℝ) + 1 ≠ 0)
  simpa [Pi.div_def] using hdiv

/-- Helper rational tail limit: $(a / x) / (b / x^2 + 1) \to 0$ as $x \to -\infty$. -/
private theorem tendsto_div_id_div_div_sq_add_one_atBot (a b : ℝ) :
    Tendsto (fun x : ℝ ↦ (a / x) / (b / x ^ 2 + 1)) atBot (𝓝 0) := by
  have hden : Tendsto (fun x : ℝ ↦ b / x ^ 2 + 1) atBot (𝓝 (0 + 1)) :=
    ((tendsto_const_nhds (x := b)).div_atTop tendsto_sq_atBot).add
      (tendsto_const_nhds (x := (1 : ℝ)))
  have hdiv := Filter.Tendsto.div ((tendsto_const_nhds (x := a)).div_atBot tendsto_id) hden
    (by norm_num : (0 : ℝ) + 1 ≠ 0)
  simpa [Pi.div_def] using hdiv

/-- Helper rational tail limit: $c / (b / x^2 + 1) \to c$ as $x \to +\infty$. -/
private theorem tendsto_const_div_div_sq_add_one_atTop (c b : ℝ) :
    Tendsto (fun x : ℝ ↦ c / (b / x ^ 2 + 1)) atTop (𝓝 c) := by
  have hden : Tendsto (fun x : ℝ ↦ b / x ^ 2 + 1) atTop (𝓝 (0 + 1)) :=
    ((tendsto_const_nhds (x := b)).div_atTop
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).add (tendsto_const_nhds (x := (1 : ℝ)))
  have hdiv := Filter.Tendsto.div (tendsto_const_nhds (x := c)) hden
    (by norm_num : (0 : ℝ) + 1 ≠ 0)
  simpa [Pi.div_def] using hdiv

/-- Helper rational tail limit: $c / (b / x^2 + 1) \to c$ as $x \to -\infty$. -/
private theorem tendsto_const_div_div_sq_add_one_atBot (c b : ℝ) :
    Tendsto (fun x : ℝ ↦ c / (b / x ^ 2 + 1)) atBot (𝓝 c) := by
  have hden : Tendsto (fun x : ℝ ↦ b / x ^ 2 + 1) atBot (𝓝 (0 + 1)) :=
    ((tendsto_const_nhds (x := b)).div_atTop tendsto_sq_atBot).add
      (tendsto_const_nhds (x := (1 : ℝ)))
  have hdiv := Filter.Tendsto.div (tendsto_const_nhds (x := c)) hden
    (by norm_num : (0 : ℝ) + 1 ≠ 0)
  simpa [Pi.div_def] using hdiv

/-- Theorem 3.2, location score right tail:
$\lim_{x \to +\infty} \psi_\theta(x) = 0$. -/
theorem tendsto_estScoreTheta_atTop {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    Tendsto (estScoreTheta ε ν) atTop (𝓝 0) := by
  have ha : 0 < 1 - ε := by linarith [hε.2]
  refine (tendsto_div_id_div_div_sq_add_one_atTop (ν + 1) (ν * (1 - ε) ^ 2)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
  rw [estScoreTheta_of_pos hx]; have hx_ne : x ≠ 0 := hx.ne'
  have hden_ne : ν * (1 - ε) ^ 2 + x ^ 2 ≠ 0 := by positivity
  field_simp

/-- Theorem 3.2, location score left tail: $\lim_{x \to -\infty} \psi_\theta(x) = 0$. -/
theorem tendsto_estScoreTheta_atBot {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    Tendsto (estScoreTheta ε ν) atBot (𝓝 0) := by
  have hb : 0 < 1 + ε := by linarith [hε.1]
  refine (tendsto_div_id_div_div_sq_add_one_atBot (ν + 1) (ν * (1 + ε) ^ 2)).congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x (hx : x < 0)
  rw [estScoreTheta_of_neg hx]; have hx_ne : x ≠ 0 := hx.ne
  have hden_ne : ν * (1 + ε) ^ 2 + x ^ 2 ≠ 0 := by positivity
  field_simp

/-- Theorem 3.2, scale score right tail: $\lim_{x \to +\infty} \psi_\sigma(x) = \nu$. -/
theorem tendsto_estScoreSigma_atTop {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    Tendsto (estScoreSigma ε ν) atTop (𝓝 ν) := by
  have ha : 0 < 1 - ε := by linarith [hε.2]
  have h := (tendsto_const_div_div_sq_add_one_atTop (ν + 1) (ν * (1 - ε) ^ 2)).sub_const 1
  rw [add_sub_cancel_right] at h; refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
  rw [estScoreSigma_of_pos hx]; have hx_ne : x ≠ 0 := hx.ne'
  have hden_ne : ν * (1 - ε) ^ 2 + x ^ 2 ≠ 0 := by positivity
  field_simp

/-- Theorem 3.2, scale score left tail: $\lim_{x \to -\infty} \psi_\sigma(x) = \nu$. -/
theorem tendsto_estScoreSigma_atBot {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    Tendsto (estScoreSigma ε ν) atBot (𝓝 ν) := by
  have hb : 0 < 1 + ε := by linarith [hε.1]
  have h := (tendsto_const_div_div_sq_add_one_atBot (ν + 1) (ν * (1 + ε) ^ 2)).sub_const 1
  rw [add_sub_cancel_right] at h; refine h.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x (hx : x < 0)
  rw [estScoreSigma_of_neg hx]; have hx_ne : x ≠ 0 := hx.ne
  have hden_ne : ν * (1 + ε) ^ 2 + x ^ 2 ≠ 0 := by positivity
  field_simp

/-- Theorem 3.2, skewness score right tail:
$\lim_{x \to +\infty} \psi_\varepsilon(x) = (\nu + 1)/(1 - \varepsilon)$. -/
theorem tendsto_estScoreEps_atTop {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    Tendsto (estScoreEps ε ν) atTop (𝓝 ((ν + 1) / (1 - ε))) := by
  have ha : 0 < 1 - ε := by linarith [hε.2]
  refine (tendsto_const_div_div_sq_add_one_atTop ((ν + 1) / (1 - ε)) (ν * (1 - ε) ^ 2)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
  rw [estScoreEps_of_pos hx]; have hx_ne : x ≠ 0 := hx.ne'; have ha_ne : 1 - ε ≠ 0 := ha.ne'
  have hden_ne : ν * (1 - ε) ^ 3 + (1 - ε) * x ^ 2 ≠ 0 := by positivity
  field_simp

/-- Theorem 3.2, skewness score left tail:
$\lim_{x \to -\infty} \psi_\varepsilon(x) = -(\nu + 1)/(1 + \varepsilon)$. -/
theorem tendsto_estScoreEps_atBot {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    Tendsto (estScoreEps ε ν) atBot (𝓝 (-((ν + 1) / (1 + ε)))) := by
  have hb : 0 < 1 + ε := by linarith [hε.1]
  refine (tendsto_const_div_div_sq_add_one_atBot (-((ν + 1) / (1 + ε))) (ν * (1 + ε) ^ 2)).congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x (hx : x < 0)
  rw [estScoreEps_of_neg hx]; have hx_ne : x ≠ 0 := hx.ne; have hb_ne : 1 + ε ≠ 0 := hb.ne'
  have hden_ne : ν * (1 + ε) ^ 3 + (1 + ε) * x ^ 2 ≠ 0 := by positivity
  field_simp

/-- Theorem 3.2, degrees-of-freedom score right tail:
$\lim_{x \to +\infty} \psi_\nu(x) = +\infty$. -/
theorem tendsto_estScoreNu_atTop {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    Tendsto (estScoreNu ε ν) atTop atTop := by
  have ha : 0 < 1 - ε := by linarith [hε.2]
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (1 + x ^ 2 / (ν * (1 - ε) ^ 2))) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop (1 : ℝ)
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by positivity)))
  have hsub_lim : Tendsto
      (fun x : ℝ ↦ -(x ^ 2 / (ν ^ 2 * (1 - ε) ^ 2 + ν * x ^ 2) * ((ν + 1) / 2)))
      atTop (𝓝 (-((1 / ν) * ((ν + 1) / 2)))) := by
    refine ((tendsto_const_div_div_sq_add_one_atTop (1 / ν) (ν * (1 - ε) ^ 2)).mul_const
      ((ν + 1) / 2)).neg.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
    have hx_ne : x ≠ 0 := hx.ne'; have hν_ne : ν ≠ 0 := hν.ne'
    have hden_ne : ν ^ 2 * (1 - ε) ^ 2 + ν * x ^ 2 ≠ 0 := by positivity
    field_simp
  refine ((tendsto_atTop_add_const_left atTop (estNuConst ν)
    (hlog.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))).atTop_add hsub_lim).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
  rw [estScoreNu_of_pos hx]; ring

/-- Theorem 3.2, degrees-of-freedom score left tail:
$\lim_{x \to -\infty} \psi_\nu(x) = +\infty$. -/
theorem tendsto_estScoreNu_atBot {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    Tendsto (estScoreNu ε ν) atBot atTop := by
  have hb : 0 < 1 + ε := by linarith [hε.1]
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (1 + x ^ 2 / (ν * (1 + ε) ^ 2))) atBot atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atBot (1 : ℝ)
      (tendsto_sq_atBot.atTop_div_const (by positivity)))
  have hsub_lim : Tendsto
      (fun x : ℝ ↦ -(x ^ 2 / (ν ^ 2 * (1 + ε) ^ 2 + ν * x ^ 2) * ((ν + 1) / 2)))
      atBot (𝓝 (-((1 / ν) * ((ν + 1) / 2)))) := by
    refine ((tendsto_const_div_div_sq_add_one_atBot (1 / ν) (ν * (1 + ε) ^ 2)).mul_const
      ((ν + 1) / 2)).neg.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x (hx : x < 0)
    have hx_ne : x ≠ 0 := hx.ne; have hν_ne : ν ≠ 0 := hν.ne'
    have hden_ne : ν ^ 2 * (1 + ε) ^ 2 + ν * x ^ 2 ≠ 0 := by positivity
    field_simp
  refine ((tendsto_atTop_add_const_left atBot (estNuConst ν)
    (hlog.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))).atTop_add hsub_lim).congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x (hx : x < 0)
  rw [estScoreNu_of_neg hx]; ring

/-! ### 3. Boundedness of Influence Function, GES, and ISS for Fixed $\nu$ -/

/-- Lower bound $1 - \mathrm{sign}(x)\varepsilon \ge \min(1 - \varepsilon, 1 + \varepsilon)$. -/
private theorem min_skew_le_one_sub_sign_mul (ε x : ℝ) :
    min (1 - ε) (1 + ε) ≤ 1 - Real.sign x * ε := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx]; exact (min_le_right _ _).trans_eq (by ring)
  · rw [Real.sign_zero, zero_mul, sub_zero]
    exact (le_total 0 ε).elim (fun h ↦ min_le_of_left_le (by linarith))
      (fun h ↦ min_le_of_right_le (by linarith))
  · rw [Real.sign_of_pos hx, one_mul]; exact min_le_left _ _

/-- Upper bound $1 - \mathrm{sign}(x)\varepsilon \le \max(1 - \varepsilon, 1 + \varepsilon)$. -/
private theorem one_sub_sign_mul_le_max_skew (ε x : ℝ) :
    1 - Real.sign x * ε ≤ max (1 - ε) (1 + ε) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx]; exact (by ring : 1 - -1 * ε = 1 + ε).trans_le (le_max_right _ _)
  · rw [Real.sign_zero, zero_mul, sub_zero]
    exact (le_total 0 ε).elim (fun h ↦ le_max_of_le_right (by linarith))
      (fun h ↦ le_max_of_le_left (by linarith))
  · rw [Real.sign_of_pos hx, one_mul]; exact le_max_left _ _

/-- Uniform global upper bound on $|\psi_\theta(x)|$ for fixed $\varepsilon \in (-1, 1)$ and
$\nu > 0$. -/
theorem abs_estScoreTheta_le {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) (x : ℝ) :
    |estScoreTheta ε ν x| ≤ (ν + 1) / (2 * √(ν * (min (1 - ε) (1 + ε)) ^ 2)) := by
  let s0 := min (1 - ε) (1 + ε)
  have hs0_pos : 0 < s0 := lt_min (by linarith [hε.2]) (by linarith [hε.1])
  have hs_ge : s0 ≤ 1 - Real.sign x * ε := min_skew_le_one_sub_sign_mul ε x
  let c := ν * s0 ^ 2; have hc_pos : 0 < c := by dsimp [c]; positivity
  have hden_ge : c + x ^ 2 ≤ ν * (1 - Real.sign x * ε) ^ 2 + x ^ 2 := by
    have hsq : s0 ^ 2 ≤ (1 - Real.sign x * ε) ^ 2 := pow_le_pow_left₀ hs0_pos.le hs_ge 2
    dsimp [c]; nlinarith
  have hamgm : 2 * √c * |x| ≤ c + x ^ 2 := by
    have h1 : (|x| - √c) ^ 2 = |x| ^ 2 - 2 * √c * |x| + (√c) ^ 2 := by ring
    rw [sq_abs, Real.sq_sqrt hc_pos.le] at h1; linarith [sq_nonneg (|x| - √c)]
  have hden_pos : 0 < ν * (1 - Real.sign x * ε) ^ 2 + x ^ 2 := by linarith [sq_nonneg x]
  rw [estScoreTheta_def, abs_div, abs_mul, abs_of_pos (by linarith : 0 < ν + 1),
    abs_of_pos hden_pos, div_le_div_iff₀ hden_pos (by positivity)]
  calc (ν + 1) * |x| * (2 * √c) = (ν + 1) * (2 * √c * |x|) := by ring
    _ ≤ (ν + 1) * (ν * (1 - Real.sign x * ε) ^ 2 + x ^ 2) :=
        mul_le_mul_of_nonneg_left (hamgm.trans hden_ge) (by linarith)

/-- Uniform global upper bound $|\psi_\sigma(x)| \le \nu + 1$ for fixed $\varepsilon \in (-1, 1)$
and $\nu > 0$. -/
theorem abs_estScoreSigma_le {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) (x : ℝ) :
    |estScoreSigma ε ν x| ≤ ν + 1 := by
  have hs_pos : 0 < 1 - Real.sign x * ε :=
    lt_of_lt_of_le (lt_min (by linarith [hε.2]) (by linarith [hε.1]))
      (min_skew_le_one_sub_sign_mul ε x)
  have hden_pos : 0 < ν * (1 - Real.sign x * ε) ^ 2 + x ^ 2 := by positivity
  have hfrac_nonneg : 0 ≤ (ν + 1) * x ^ 2 / (ν * (1 - Real.sign x * ε) ^ 2 + x ^ 2) := by
    positivity
  have hfrac_le : (ν + 1) * x ^ 2 / (ν * (1 - Real.sign x * ε) ^ 2 + x ^ 2) ≤ ν + 1 := by
    rw [div_le_iff₀ hden_pos]
    linarith [show 0 ≤ (ν + 1) * (ν * (1 - Real.sign x * ε) ^ 2) by positivity]
  rw [estScoreSigma_def, abs_le]; constructor <;> linarith

/-- Uniform global upper bound on $|\psi_\varepsilon(x)|$ for fixed $\varepsilon \in (-1, 1)$ and
$\nu > 0$. -/
theorem abs_estScoreEps_le {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) (x : ℝ) :
    |estScoreEps ε ν x| ≤ (ν + 1) / min (1 - ε) (1 + ε) := by
  let s0 := min (1 - ε) (1 + ε)
  have hs0_pos : 0 < s0 := lt_min (by linarith [hε.2]) (by linarith [hε.1])
  have hs_ge : s0 ≤ 1 - Real.sign x * ε := min_skew_le_one_sub_sign_mul ε x
  have hs_pos : 0 < 1 - Real.sign x * ε := lt_of_lt_of_le hs0_pos hs_ge
  have hden_eq : ν * (1 - Real.sign x * ε) ^ 3 + (1 - Real.sign x * ε) * x ^ 2 =
      (1 - Real.sign x * ε) * (ν * (1 - Real.sign x * ε) ^ 2 + x ^ 2) := by ring
  have hden_pos : 0 < (1 - Real.sign x * ε) * (ν * (1 - Real.sign x * ε) ^ 2 + x ^ 2) := by
    positivity
  have hsgn_le : |Real.sign x| ≤ 1 := by
    rcases lt_trichotomy x 0 with h | rfl | h
    · rw [Real.sign_of_neg h]; norm_num
    · rw [Real.sign_zero]; norm_num
    · rw [Real.sign_of_pos h]; norm_num
  rw [estScoreEps_def, hden_eq, abs_div, abs_mul, abs_mul,
    abs_of_pos (by linarith : 0 < ν + 1), abs_sq, abs_of_pos hden_pos,
    div_le_div_iff₀ hden_pos hs0_pos]
  calc (ν + 1) * x ^ 2 * |Real.sign x| * s0
      ≤ (ν + 1) * x ^ 2 * 1 * (1 - Real.sign x * ε) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsgn_le (by positivity)) hs_ge
          hs0_pos.le (by positivity)
    _ ≤ (ν + 1) * (ν * (1 - Real.sign x * ε) ^ 2 + x ^ 2) * (1 - Real.sign x * ε) := by
        linarith [show 0 ≤ (ν + 1) * (ν * (1 - Real.sign x * ε) ^ 2) * (1 - Real.sign x * ε) by
          positivity]
    _ = (ν + 1) * ((1 - Real.sign x * ε) * (ν * (1 - Real.sign x * ε) ^ 2 + x ^ 2)) := by ring

/-- Every coordinate $x \mapsto |\Psi_j(x)|$ of `estScoreVec ε ν` is bounded above on $\mathbb{R}$
for $\varepsilon \in (-1, 1)$ and $\nu > 0$. -/
theorem estScoreVec_bddAbove_coord {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) (j : Fin 3) :
    BddAbove (Set.range fun x ↦ |estScoreVec ε ν x j|) := by
  fin_cases j
  · refine ⟨(ν + 1) / (2 * √(ν * (min (1 - ε) (1 + ε)) ^ 2)), ?_⟩
    rintro _ ⟨x, rfl⟩; exact abs_estScoreTheta_le hε hν x
  · refine ⟨ν + 1, ?_⟩
    rintro _ ⟨x, rfl⟩; exact abs_estScoreSigma_le hε hν x
  · refine ⟨(ν + 1) / min (1 - ε) (1 + ε), ?_⟩
    rintro _ ⟨x, rfl⟩; exact abs_estScoreEps_le hε hν x

/-- For fixed $\nu > 0$ and $\varepsilon \in (-1, 1)$, the influence function of the ML estimators
of $(\theta, \sigma, \varepsilon)$ in $\mathrm{ESt}(\theta, \sigma, \varepsilon, \nu)$ has finite
unstandardized gross-error sensitivity $\gamma_u^* < \infty$ for any sensitivity matrix $M$. -/
theorem grossErrorSensitivity_estScoreVec_lt_top (M : Matrix (Fin 3) (Fin 3) ℝ) {ε ν : ℝ}
    (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    grossErrorSensitivity M (estScoreVec ε ν) < ⊤ :=
  grossErrorSensitivity_lt_top_of_bddAbove_coords M (estScoreVec_bddAbove_coord hε hν)

/-- For fixed $\nu > 0$ and $\varepsilon \in (-1, 1)$, the ML estimators of $(\theta, \sigma,
\varepsilon)$ in $\mathrm{ESt}(\theta, \sigma, \varepsilon, \nu)$ are robust in the sense of
finite information-standardized sensitivity $\gamma_i^* < \infty$ (Section 3.2). -/
theorem infoStandardizedSensitivity_estScoreVec_lt_top (M I_mat : Matrix (Fin 3) (Fin 3) ℝ)
    {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    infoStandardizedSensitivity M I_mat (estScoreVec ε ν) < ⊤ :=
  infoStandardizedSensitivity_lt_top_of_bddAbove_coords M I_mat (estScoreVec_bddAbove_coord hε hν)

/-! ### 4. Pairwise Score Product Tail Limits (Corollary 3.4) -/

/-- Corollary 3.4, item 1 (right tail):
$\lim_{x \to +\infty} \psi_\theta^2(x) = 0$. -/
theorem tendsto_estScoreTheta_sq_atTop {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    Tendsto (fun x ↦ estScoreTheta ε ν x ^ 2) atTop (𝓝 0) := by
  simpa using (tendsto_estScoreTheta_atTop hε hν).pow 2

/-- Corollary 3.4, item 1 (left tail): $\lim_{x \to -\infty} \psi_\theta^2(x) = 0$. -/
theorem tendsto_estScoreTheta_sq_atBot {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    Tendsto (fun x ↦ estScoreTheta ε ν x ^ 2) atBot (𝓝 0) := by
  simpa using (tendsto_estScoreTheta_atBot hε hν).pow 2

/-- Corollary 3.4, item 2 (right tail): $\lim_{x \to +\infty} \psi_\theta\psi_\sigma = 0$. -/
theorem tendsto_estScoreTheta_mul_sigma_atTop {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    Tendsto (fun x ↦ estScoreTheta ε ν x * estScoreSigma ε ν x) atTop (𝓝 0) := by
  simpa using (tendsto_estScoreTheta_atTop hε hν).mul (tendsto_estScoreSigma_atTop hε hν)

/-- Corollary 3.4, item 2 (left tail): $\lim_{x \to -\infty} \psi_\theta\psi_\sigma = 0$. -/
theorem tendsto_estScoreTheta_mul_sigma_atBot {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    Tendsto (fun x ↦ estScoreTheta ε ν x * estScoreSigma ε ν x) atBot (𝓝 0) := by
  simpa using (tendsto_estScoreTheta_atBot hε hν).mul (tendsto_estScoreSigma_atBot hε hν)

/-- Corollary 3.4, item 3 (right tail): $\lim_{x \to +\infty} \psi_\theta\psi_\varepsilon = 0$. -/
theorem tendsto_estScoreTheta_mul_eps_atTop {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    Tendsto (fun x ↦ estScoreTheta ε ν x * estScoreEps ε ν x) atTop (𝓝 0) := by
  simpa using (tendsto_estScoreTheta_atTop hε hν).mul (tendsto_estScoreEps_atTop hε hν)

/-- Corollary 3.4, item 3 (left tail): $\lim_{x \to -\infty} \psi_\theta\psi_\varepsilon = 0$. -/
theorem tendsto_estScoreTheta_mul_eps_atBot {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    Tendsto (fun x ↦ estScoreTheta ε ν x * estScoreEps ε ν x) atBot (𝓝 0) := by
  simpa using (tendsto_estScoreTheta_atBot hε hν).mul (tendsto_estScoreEps_atBot hε hν)

/-- Corollary 3.4, item 4 (right tail): $\lim_{x \to +\infty} \psi_\sigma^2(x) = \nu^2$. -/
theorem tendsto_estScoreSigma_sq_atTop {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    Tendsto (fun x ↦ estScoreSigma ε ν x ^ 2) atTop (𝓝 (ν ^ 2)) :=
  (tendsto_estScoreSigma_atTop hε hν).pow 2

/-- Corollary 3.4, item 4 (left tail): $\lim_{x \to -\infty} \psi_\sigma^2(x) = \nu^2$. -/
theorem tendsto_estScoreSigma_sq_atBot {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    Tendsto (fun x ↦ estScoreSigma ε ν x ^ 2) atBot (𝓝 (ν ^ 2)) :=
  (tendsto_estScoreSigma_atBot hε hν).pow 2

/-- Corollary 3.4, item 5 (right tail):
$\lim_{x \to +\infty} \psi_\sigma(x)\psi_\varepsilon(x) = \nu(\nu + 1)/(1 - \varepsilon)$. -/
theorem tendsto_estScoreSigma_mul_eps_atTop {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    Tendsto (fun x ↦ estScoreSigma ε ν x * estScoreEps ε ν x) atTop
      (𝓝 (ν * (ν + 1) / (1 - ε))) := by
  simpa [mul_div_assoc] using
    (tendsto_estScoreSigma_atTop hε hν).mul (tendsto_estScoreEps_atTop hε hν)

/-- Corollary 3.4, item 5 (left tail, corrected sign):
$\lim_{x \to -\infty} \psi_\sigma(x)\psi_\varepsilon(x) = -\nu(\nu + 1)/(1 + \varepsilon)$. -/
theorem tendsto_estScoreSigma_mul_eps_atBot {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    Tendsto (fun x ↦ estScoreSigma ε ν x * estScoreEps ε ν x) atBot
      (𝓝 (-(ν * (ν + 1) / (1 + ε)))) := by
  simpa [mul_neg, mul_div_assoc] using
    (tendsto_estScoreSigma_atBot hε hν).mul (tendsto_estScoreEps_atBot hε hν)

/-- Counterexample refuting the omitted $\mathrm{sign}(x)$ factor in Corollary 3.4, item 5
(`MCOA3.tex`, line 371): at $\varepsilon = 0$ and any $\nu > 0$, as $x \to -\infty$,
$\psi_\sigma(x)\psi_\varepsilon(x) \to -\nu(\nu + 1) < 0$, whereas the printed formula
$\nu(\nu + 1)/(1 - \mathrm{sign}(x)\varepsilon)$ equals $+\nu(\nu + 1) > 0$ for every
$x \in \mathbb{R}$. -/
theorem counterexample_cor34_item5_sign {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun x ↦ estScoreSigma 0 ν x * estScoreEps 0 ν x) atBot (𝓝 (-(ν * (ν + 1)))) ∧
      ∀ x : ℝ, -(ν * (ν + 1)) ≠ ν * (ν + 1) / (1 - Real.sign x * 0) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · have h := tendsto_estScoreSigma_mul_eps_atBot
      (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Ioo (-1) 1) hν
    simpa using h
  · simp only [mul_zero, sub_zero, div_one]; linarith [mul_pos hν (by linarith : 0 < ν + 1)]

/-- Corollary 3.4, item 6 (right tail):
$\lim_{x \to +\infty} \psi_\varepsilon^2(x) = (\nu + 1)^2 / (1 - \varepsilon)^2$. -/
theorem tendsto_estScoreEps_sq_atTop {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    Tendsto (fun x ↦ estScoreEps ε ν x ^ 2) atTop (𝓝 ((ν + 1) ^ 2 / (1 - ε) ^ 2)) := by
  simpa [div_pow] using (tendsto_estScoreEps_atTop hε hν).pow 2

/-- Corollary 3.4, item 6 (left tail):
$\lim_{x \to -\infty} \psi_\varepsilon^2(x) = (\nu + 1)^2 / (1 + \varepsilon)^2$. -/
theorem tendsto_estScoreEps_sq_atBot {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    Tendsto (fun x ↦ estScoreEps ε ν x ^ 2) atBot (𝓝 ((ν + 1) ^ 2 / (1 + ε) ^ 2)) := by
  simpa [neg_sq, div_pow] using (tendsto_estScoreEps_atBot hε hν).pow 2

end Papers.arxiv_1707_05857
