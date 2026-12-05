module

public import Papers.arxiv_1709_06517.VasicekAndBondModel
public import PaperLib.NumericalAnalysis.FiniteDifference.CentralDifference
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Finite Difference Schemes and Stability Analysis for the Two-Factor Corporate Bond PDE

Formalizes Section 3 (Equations (3.2)–(3.20) and Theorems 3.1, 3.2, and 3.3) of Hyong-chol O,
Jong-Chol Kim, and Il-Gwang Jon, *"Numerical analysis for a unified 2 factor model of structural
and reduced form types for corporate bonds with fixed discrete coupon"* (`arXiv:1709.06517v2`).

## Main declarations

* `Papers.arxiv_1709_06517.meshRatioX`, `Papers.arxiv_1709_06517.meshRatioR`: parabolic grid
  mesh ratios $\mu_x = S_x^2 \Delta t / \Delta x^2$ and $\mu_r = S_r^2 \Delta t / \Delta r^2$.
* `Papers.arxiv_1709_06517.timeBackwardDiff`,
  `Papers.arxiv_1709_06517.spaceCentralFirstDiff`,
  `Papers.arxiv_1709_06517.spaceCentralSecondDiff`,
  `Papers.arxiv_1709_06517.rateCentralFirstDiff`,
  `Papers.arxiv_1709_06517.rateCentralSecondDiff`,
  `Papers.arxiv_1709_06517.mixedCentralDiff`,
  `Papers.arxiv_1709_06517.mixedForwardDiff`,
  `Papers.arxiv_1709_06517.mixedForwardBackwardDiff`: discrete finite-difference operators on
  spatial-rate grids $U : \mathbb{Z} \to \mathbb{Z} \to \mathbb{R}$ and bridge lemmas to
  `CentralDifference.centralDiff1` and `CentralDifference.centralDiff2`.
* `Papers.arxiv_1709_06517.centralSchemeStep`, `Papers.arxiv_1709_06517.centralErrorStep`,
  `Papers.arxiv_1709_06517.CentralStabilityCond`,
  `Papers.arxiv_1709_06517.theorem_3_1_central_stability`,
  `Papers.arxiv_1709_06517.theorem_3_1_multistep_stability`: explicit central-mixed scheme
  (Equations (3.5)–(3.8)) and discrete $L^\infty$ stability for $\rho = 0$ (Theorem 3.1).
* `Papers.arxiv_1709_06517.forwardMixedSchemeStep`,
  `Papers.arxiv_1709_06517.forwardMixedErrorStep`,
  `Papers.arxiv_1709_06517.ForwardMixedStabilityCond`,
  `Papers.arxiv_1709_06517.theorem_3_2_forward_mixed_stability`,
  `Papers.arxiv_1709_06517.theorem_3_2_multistep_stability`: explicit forward-forward mixed
  scheme (Equations (3.9)–(3.14)) and discrete $L^\infty$ stability for $0 < \rho < 1/2$
  (Theorem 3.2).
* `Papers.arxiv_1709_06517.forwardBackwardMixedSchemeStep`,
  `Papers.arxiv_1709_06517.forwardBackwardMixedErrorStep`,
  `Papers.arxiv_1709_06517.ForwardBackwardStabilityCond`,
  `Papers.arxiv_1709_06517.theorem_3_3_forward_backward_mixed_stability`,
  `Papers.arxiv_1709_06517.theorem_3_3_multistep_stability`: explicit forward-backward mixed
  scheme (Equations (3.15)–(3.20)) and discrete $L^\infty$ stability for $-1/2 < \rho < 0$
  (Theorem 3.3).

## Source correspondence

* Equations (3.2)–(3.4) (Section 3, lines 231–243): `mixedCentralDiff`,
  `mixedForwardDiff`, `mixedForwardBackwardDiff`.
* Equations (3.5)–(3.8) and Theorem 3.1 (Section 3, lines 245–284):
  `centralSchemeStep`, `centralErrorStep`, `centralSchemePDE_iff_centralSchemeStep`,
  `CentralStabilityCond`, `centralErrorStep_one_step_bound`,
  `theorem_3_1_central_stability`, `theorem_3_1_multistep_stability`.
* Equations (3.9)–(3.14) and Theorem 3.2 (Section 3, lines 286–337):
  `forwardMixedSchemeStep`, `forwardMixedErrorStep`,
  `forwardMixedPDE_iff_forwardMixedSchemeStep`, `ForwardMixedStabilityCond`,
  `forwardMixed_implies_drift_bounds`, `forwardMixed_ratio_compatibility`,
  `theorem_3_2_forward_mixed_stability`, `theorem_3_2_multistep_stability`.
* Equations (3.15)–(3.20) and Theorem 3.3 (Section 3, lines 339–391):
  `forwardBackwardMixedSchemeStep`, `forwardBackwardMixedErrorStep`,
  `forwardBackwardMixedPDE_iff_step`, `ForwardBackwardStabilityCond`,
  `forwardBackward_implies_drift_bounds`, `forwardBackward_ratio_compatibility`,
  `theorem_3_3_forward_backward_mixed_stability`, `theorem_3_3_multistep_stability`.

## Formalization notes

* Equations (3.6)–(3.7) (`NA_4_unified_2_factor_fixed_discrete_coupon.TEX`, lines 260, 271) print
  $\pm\frac{\rho}{2}\sqrt{\mu_x}\sqrt{\mu_r}$ on the $(l+1, m \pm 1)$ corners instead of
  $\pm\frac{\rho}{4}\sqrt{\mu_x}\sqrt{\mu_r}$; expanding the discrete PDE (3.5) with the central
  mixed stencil (3.2) yields $\pm\frac{\rho}{4}\sqrt{\mu_x}\sqrt{\mu_r}$ on all four corners and
  recovers the paper's exact bound $(1 + |\rho|\sqrt{\mu_x}\sqrt{\mu_r})\varepsilon /
  (1 + \Delta t(r_m + \lambda_i))$ at line 280.
* Section 3, line 333 prints $1/(2\rho) > \sqrt{\mu_r/\mu_x} > 2$ instead of
  $1/(2\rho) > \sqrt{\mu_r/\mu_x} > 2\rho$ (while immediately specializing $\rho = 1/3$ to
  $2/3 < \sqrt{\mu_r/\mu_x} < 3/2$).
* Equation (3.16) (line 369) prints $B_{l,m+1}^n$ instead of $B_{l,m-1}^n$ in the coefficient of
  $\mu_r(\frac{1}{2} - \frac{\Delta r}{2S_r^2} a_r)$, and line 388 cites (3.8) in place of (3.18).
-/

@[expose] public section

noncomputable section

open Real

namespace Papers.arxiv_1709_06517

/-! ### Internal algebraic, norm, and induction helpers -/

private theorem schemePDE_iff_of_poly
    {Sx Sr dt dx dr rm lam lhs rhs Uprev : ℝ}
    (hSx : 0 < Sx) (hSr : 0 < Sr) (hdt : 0 < dt) (hdx : 0 < dx) (hdr : 0 < dr)
    (hden : 1 + dt * (rm + lam) ≠ 0)
    (hpoly :
      4 * Sx ^ 2 * Sr ^ 2 * dt * dx ^ 2 * dr ^ 2 * lhs =
        -(4 * Sx ^ 2 * Sr ^ 2 * dx ^ 2 * dr ^ 2 * (1 + dt * (rm + lam)) * Uprev -
          4 * Sx ^ 2 * Sr ^ 2 * dx ^ 2 * dr ^ 2 * (1 + dt * (rm + lam)) * rhs)) :
    lhs = 0 ↔ Uprev = rhs := by
  have hscaleL : 4 * Sx ^ 2 * Sr ^ 2 * dt * dx ^ 2 * dr ^ 2 ≠ 0 := by positivity
  have hscaleR : 4 * Sx ^ 2 * Sr ^ 2 * dx ^ 2 * dr ^ 2 * (1 + dt * (rm + lam)) ≠ 0 := by positivity
  rw [← mul_eq_zero_iff_left hscaleL, hpoly, neg_eq_zero, sub_eq_zero, mul_right_inj' hscaleR]

private theorem abs_space_peclet {Sx dx b rm : ℝ} (hSx : Sx ≠ 0) (hdx : 0 < dx) :
    |dx / (2 * Sx ^ 2) * (rm - b - Sx ^ 2 / 2)| =
      dx / (2 * Sx ^ 2) * |rm - b - Sx ^ 2 / 2| := by
  have hpos : 0 < dx / (2 * Sx ^ 2) := div_pos hdx (mul_pos two_pos (sq_pos_of_ne_zero hSx))
  rw [abs_mul, abs_of_pos hpos]

private theorem abs_rate_peclet {Sr dr a₁ a₂ rm : ℝ} (hSr : Sr ≠ 0) (hdr : 0 < dr) :
    |vasicekDrift a₁ a₂ rm / (2 * Sr ^ 2) * dr| =
      dr / (2 * Sr ^ 2) * |vasicekDrift a₁ a₂ rm| := by
  rw [abs_mul, abs_div, abs_of_pos (mul_pos two_pos (sq_pos_of_ne_zero hSr)), abs_of_pos hdr]
  ring

private theorem multistep_damped_bound
    {dt lam c ε : ℝ} (hdt : 0 < dt) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    {r : ℤ → ℝ} (hdisc : ∀ m, c ≤ r m + lam)
    {U : ℕ → ℤ → ℤ → ℝ} (hinit : ∀ l m, |U 0 l m| ≤ ε)
    (hstep : ∀ k l m δ, 0 ≤ δ → (∀ l' m', |U k l' m'| ≤ δ) →
      |U (k + 1) l m| ≤ δ / (1 + dt * (r m + lam))) :
    ∀ k l m, |U k l m| ≤ ε / (1 + c * dt) ^ k ∧ |U k l m| ≤ ε := by
  have h1c : 1 ≤ 1 + c * dt := by nlinarith
  have h1c_pos : 0 < 1 + c * dt := by linarith
  intro k
  induction k with
  | zero =>
    intro l m
    simp [hinit l m]
  | succ k ih =>
    intro l m
    have hrm_nonneg : 0 ≤ r m + lam := le_trans hc (hdisc m)
    have hstep_bd := hstep k l m (ε / (1 + c * dt) ^ k)
      (div_nonneg hε (pow_nonneg h1c_pos.le k)) (fun l' m' ↦ (ih l' m').1)
    have hden_le : 1 + c * dt ≤ 1 + dt * (r m + lam) := by
      have : c * dt ≤ (r m + lam) * dt := mul_le_mul_of_nonneg_right (hdisc m) hdt.le
      linarith
    have hpow_le : (1 + c * dt) ^ (k + 1) ≤ (1 + c * dt) ^ k * (1 + dt * (r m + lam)) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left hden_le (pow_nonneg h1c_pos.le k)
    have h1 : |U (k + 1) l m| ≤ ε / (1 + c * dt) ^ (k + 1) := by
      rw [div_div] at hstep_bd
      exact hstep_bd.trans (div_le_div_of_nonneg_left hε (pow_pos h1c_pos (k + 1)) hpow_le)
    exact ⟨h1, h1.trans (div_le_self hε (one_le_pow₀ h1c))⟩

private theorem abs_weighted_sum6_le {w1 w2 w3 w4 w5 w6 e1 e2 e3 e4 e5 e6 ε : ℝ}
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (hw4 : 0 ≤ w4) (hw5 : 0 ≤ w5) (hw6 : 0 ≤ w6)
    (he1 : |e1| ≤ ε) (he2 : |e2| ≤ ε) (he3 : |e3| ≤ ε)
    (he4 : |e4| ≤ ε) (he5 : |e5| ≤ ε) (he6 : |e6| ≤ ε) :
    |w1 * e1 + w2 * e2 + w3 * e3 + w4 * e4 + w5 * e5 + w6 * e6| ≤
      (w1 + w2 + w3 + w4 + w5 + w6) * ε := by
  have h1 : |w1 * e1| ≤ w1 * ε := by
    rw [abs_mul, abs_of_nonneg hw1]
    exact mul_le_mul_of_nonneg_left he1 hw1
  have h2 : |w2 * e2| ≤ w2 * ε := by
    rw [abs_mul, abs_of_nonneg hw2]
    exact mul_le_mul_of_nonneg_left he2 hw2
  have h3 : |w3 * e3| ≤ w3 * ε := by
    rw [abs_mul, abs_of_nonneg hw3]
    exact mul_le_mul_of_nonneg_left he3 hw3
  have h4 : |w4 * e4| ≤ w4 * ε := by
    rw [abs_mul, abs_of_nonneg hw4]
    exact mul_le_mul_of_nonneg_left he4 hw4
  have h5 : |w5 * e5| ≤ w5 * ε := by
    rw [abs_mul, abs_of_nonneg hw5]
    exact mul_le_mul_of_nonneg_left he5 hw5
  have h6 : |w6 * e6| ≤ w6 * ε := by
    rw [abs_mul, abs_of_nonneg hw6]
    exact mul_le_mul_of_nonneg_left he6 hw6
  have ht1 := abs_add_le (w1 * e1 + w2 * e2 + w3 * e3 + w4 * e4 + w5 * e5) (w6 * e6)
  have ht2 := abs_add_le (w1 * e1 + w2 * e2 + w3 * e3 + w4 * e4) (w5 * e5)
  have ht3 := abs_add_le (w1 * e1 + w2 * e2 + w3 * e3) (w4 * e4)
  have ht4 := abs_add_le (w1 * e1 + w2 * e2) (w3 * e3)
  have ht5 := abs_add_le (w1 * e1) (w2 * e2)
  linarith

private theorem abs_central_stencil_sum_le
    {w0 w1 w2 w3 w4 mix e0 e1 e2 e3 e4 epp epm emp emm ε : ℝ}
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3) (hw4 : 0 ≤ w4)
    (hε : 0 ≤ ε)
    (he0 : |e0| ≤ ε) (he1 : |e1| ≤ ε) (he2 : |e2| ≤ ε) (he3 : |e3| ≤ ε) (he4 : |e4| ≤ ε)
    (hepp : |epp| ≤ ε) (hepm : |epm| ≤ ε) (hemp : |emp| ≤ ε) (hemm : |emm| ≤ ε) :
    |w0 * e0 + w1 * e1 + w2 * e2 + mix * epp - mix * epm +
      w3 * e3 + w4 * e4 - mix * emp + mix * emm| ≤
      (w0 + w1 + w2 + w3 + w4 + 4 * |mix|) * ε := by
  have hsplit : w0 * e0 + w1 * e1 + w2 * e2 + mix * epp - mix * epm +
      w3 * e3 + w4 * e4 - mix * emp + mix * emm =
      (w0 * e0 + w1 * e1 + w2 * e2 + w3 * e3 + w4 * e4 + 0 * (0 : ℝ)) +
        (mix * epp + (-mix) * epm + (-mix) * emp + mix * emm + 0 * (0 : ℝ) + 0 * (0 : ℝ)) := by
    ring
  rw [hsplit]
  have hz : |(0 : ℝ)| ≤ ε := by simpa using hε
  have h5 := abs_weighted_sum6_le hw0 hw1 hw2 hw3 hw4 (le_refl (0 : ℝ))
    he0 he1 he2 he3 he4 hz
  have h4 : |mix * epp + (-mix) * epm + (-mix) * emp + mix * emm + 0 * (0 : ℝ) + 0 * (0 : ℝ)| ≤
      4 * |mix| * ε := by
    have ha : |mix * epp| ≤ |mix| * ε := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hepp (abs_nonneg mix)
    have hb : |(-mix) * epm| ≤ |mix| * ε := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left hepm (abs_nonneg mix)
    have hc : |(-mix) * emp| ≤ |mix| * ε := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left hemp (abs_nonneg mix)
    have hd : |mix * emm| ≤ |mix| * ε := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hemm (abs_nonneg mix)
    have ht1 := abs_add_le (mix * epp + (-mix) * epm + (-mix) * emp) (mix * emm)
    have ht2 := abs_add_le (mix * epp + (-mix) * epm) ((-mix) * emp)
    have ht3 := abs_add_le (mix * epp) ((-mix) * epm)
    simp only [zero_mul, add_zero]
    linarith
  have ht := abs_add_le (w0 * e0 + w1 * e1 + w2 * e2 + w3 * e3 + w4 * e4 + 0 * (0 : ℝ))
    (mix * epp + (-mix) * epm + (-mix) * emp + mix * emm + 0 * (0 : ℝ) + 0 * (0 : ℝ))
  linarith

/-! ### Grid mesh ratios and square-root identities -/

/-- Parabolic mesh ratio $\mu_x = S_x^2 \Delta t / \Delta x^2$ in the log-asset direction. -/
def meshRatioX (Sx dt dx : ℝ) : ℝ :=
  Sx ^ 2 * dt / dx ^ 2

/-- Unfolding lemma for `meshRatioX`. -/
theorem meshRatioX_def (Sx dt dx : ℝ) :
    meshRatioX Sx dt dx = Sx ^ 2 * dt / dx ^ 2 :=
  rfl

/-- Nonnegativity of `meshRatioX` for $\Delta t \ge 0$. -/
theorem meshRatioX_nonneg (Sx : ℝ) {dt : ℝ} (hdt : 0 ≤ dt) (dx : ℝ) :
    0 ≤ meshRatioX Sx dt dx :=
  div_nonneg (mul_nonneg (sq_nonneg Sx) hdt) (sq_nonneg dx)

/-- Strict positivity of `meshRatioX` when $S_x \ne 0$, $\Delta t > 0$, and $\Delta x \ne 0$. -/
theorem meshRatioX_pos {Sx dt dx : ℝ} (hSx : Sx ≠ 0) (hdt : 0 < dt) (hdx : dx ≠ 0) :
    0 < meshRatioX Sx dt dx :=
  div_pos (mul_pos (sq_pos_of_ne_zero hSx) hdt) (sq_pos_of_ne_zero hdx)

/-- Parabolic mesh ratio $\mu_r = S_r^2 \Delta t / \Delta r^2$ in the short-rate direction. -/
def meshRatioR (Sr dt dr : ℝ) : ℝ :=
  Sr ^ 2 * dt / dr ^ 2

/-- Unfolding lemma for `meshRatioR`. -/
theorem meshRatioR_def (Sr dt dr : ℝ) :
    meshRatioR Sr dt dr = Sr ^ 2 * dt / dr ^ 2 :=
  rfl

/-- Nonnegativity of `meshRatioR` for $\Delta t \ge 0$. -/
theorem meshRatioR_nonneg (Sr : ℝ) {dt : ℝ} (hdt : 0 ≤ dt) (dr : ℝ) :
    0 ≤ meshRatioR Sr dt dr :=
  div_nonneg (mul_nonneg (sq_nonneg Sr) hdt) (sq_nonneg dr)

/-- Strict positivity of `meshRatioR` when $S_r \ne 0$, $\Delta t > 0$, and $\Delta r \ne 0$. -/
theorem meshRatioR_pos {Sr dt dr : ℝ} (hSr : Sr ≠ 0) (hdt : 0 < dt) (hdr : dr ≠ 0) :
    0 < meshRatioR Sr dt dr :=
  div_pos (mul_pos (sq_pos_of_ne_zero hSr) hdt) (sq_pos_of_ne_zero hdr)

/-- Simplification of $\sqrt{\mu_x}$ for $S_x \ge 0$, $\Delta t \ge 0$, and $\Delta x > 0$. -/
theorem sqrt_meshRatioX {Sx dt dx : ℝ} (hSx : 0 ≤ Sx) (hdt : 0 ≤ dt) (hdx : 0 < dx) :
    Real.sqrt (meshRatioX Sx dt dx) = Sx * Real.sqrt dt / dx := by
  have hsq : meshRatioX Sx dt dx = (Sx * Real.sqrt dt / dx) ^ 2 := by
    rw [meshRatioX_def]
    calc
      Sx ^ 2 * dt / dx ^ 2 = Sx ^ 2 * (Real.sqrt dt ^ 2) / dx ^ 2 := by rw [Real.sq_sqrt hdt]
      _ = (Sx * Real.sqrt dt / dx) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (div_nonneg (mul_nonneg hSx (Real.sqrt_nonneg dt)) hdx.le)]

/-- Simplification of $\sqrt{\mu_r}$ for $S_r \ge 0$, $\Delta t \ge 0$, and $\Delta r > 0$. -/
theorem sqrt_meshRatioR {Sr dt dr : ℝ} (hSr : 0 ≤ Sr) (hdt : 0 ≤ dt) (hdr : 0 < dr) :
    Real.sqrt (meshRatioR Sr dt dr) = Sr * Real.sqrt dt / dr := by
  have hsq : meshRatioR Sr dt dr = (Sr * Real.sqrt dt / dr) ^ 2 := by
    rw [meshRatioR_def]
    calc
      Sr ^ 2 * dt / dr ^ 2 = Sr ^ 2 * (Real.sqrt dt ^ 2) / dr ^ 2 := by rw [Real.sq_sqrt hdt]
      _ = (Sr * Real.sqrt dt / dr) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (div_nonneg (mul_nonneg hSr (Real.sqrt_nonneg dt)) hdr.le)]

/-- Product identity $\sqrt{\mu_x}\sqrt{\mu_r} = S_x S_r \Delta t / (\Delta x \Delta r)$
for nonnegative volatilities and positive spatial steps. -/
theorem sqrt_meshRatioX_mul_sqrt_meshRatioR {Sx Sr dt dx dr : ℝ}
    (hSx : 0 ≤ Sx) (hSr : 0 ≤ Sr) (hdt : 0 ≤ dt) (hdx : 0 < dx) (hdr : 0 < dr) :
    Real.sqrt (meshRatioX Sx dt dx) * Real.sqrt (meshRatioR Sr dt dr) =
      Sx * Sr * dt / (dx * dr) := by
  rw [sqrt_meshRatioX hSx hdt hdx, sqrt_meshRatioR hSr hdt hdr]
  calc
    (Sx * Real.sqrt dt / dx) * (Sr * Real.sqrt dt / dr) =
        Sx * Sr * (Real.sqrt dt ^ 2) / (dx * dr) := by ring
    _ = Sx * Sr * dt / (dx * dr) := by rw [Real.sq_sqrt hdt]

/-- Ratio square-root identity $\sqrt{\mu_r / \mu_x} = S_r \Delta x / (S_x \Delta r)$. -/
theorem sqrt_meshRatioR_div_meshRatioX {Sx Sr dt dx dr : ℝ}
    (hSx : 0 < Sx) (hSr : 0 ≤ Sr) (hdt : 0 < dt) (hdx : 0 < dx) (hdr : 0 < dr) :
    Real.sqrt (meshRatioR Sr dt dr / meshRatioX Sx dt dx) = Sr * dx / (Sx * dr) := by
  have hSx_ne : Sx ≠ 0 := hSx.ne'
  have hdt_ne : dt ≠ 0 := hdt.ne'
  have hdx_ne : dx ≠ 0 := hdx.ne'
  have hdr_ne : dr ≠ 0 := hdr.ne'
  have hsq : meshRatioR Sr dt dr / meshRatioX Sx dt dx = (Sr * dx / (Sx * dr)) ^ 2 := by
    rw [meshRatioR_def, meshRatioX_def]
    field_simp [hSx_ne, hdt_ne, hdx_ne, hdr_ne]
  rw [hsq, Real.sqrt_sq (div_nonneg (mul_nonneg hSr hdx.le) (mul_nonneg hSx.le hdr.le))]

/-- Ratio square-root identity $\sqrt{\mu_x / \mu_r} = S_x \Delta r / (S_r \Delta x)$. -/
theorem sqrt_meshRatioX_div_meshRatioR {Sx Sr dt dx dr : ℝ}
    (hSx : 0 ≤ Sx) (hSr : 0 < Sr) (hdt : 0 < dt) (hdx : 0 < dx) (hdr : 0 < dr) :
    Real.sqrt (meshRatioX Sx dt dx / meshRatioR Sr dt dr) = Sx * dr / (Sr * dx) := by
  have hSr_ne : Sr ≠ 0 := hSr.ne'
  have hdt_ne : dt ≠ 0 := hdt.ne'
  have hdx_ne : dx ≠ 0 := hdx.ne'
  have hdr_ne : dr ≠ 0 := hdr.ne'
  have hsq : meshRatioX Sx dt dx / meshRatioR Sr dt dr = (Sx * dr / (Sr * dx)) ^ 2 := by
    rw [meshRatioX_def, meshRatioR_def]
    field_simp [hSr_ne, hdt_ne, hdx_ne, hdr_ne]
  rw [hsq, Real.sqrt_sq (div_nonneg (mul_nonneg hSx hdr.le) (mul_nonneg hSr.le hdx.le))]

/-- Algebraic identity $a \sqrt{b / a} = \sqrt{a}\sqrt{b}$ for $a, b \ge 0$. -/
theorem mul_sqrt_div_eq_sqrt_mul_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.sqrt (b / a) = Real.sqrt a * Real.sqrt b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · have hne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
    rw [Real.sqrt_div hb, ← mul_div_assoc, div_eq_iff hne, mul_right_comm, Real.mul_self_sqrt ha]

/-! ### Discrete finite-difference operators and bridge to `CentralDifference` -/

/-- Backward-in-time difference quotient $(U^n - U^{n-1}) / \Delta t$ for marching from $t_n$
to $t_{n-1}$. -/
def timeBackwardDiff (Uprev Unext dt : ℝ) : ℝ :=
  (Unext - Uprev) / dt

/-- Unfolding lemma for `timeBackwardDiff`. -/
theorem timeBackwardDiff_def (Uprev Unext dt : ℝ) :
    timeBackwardDiff Uprev Unext dt = (Unext - Uprev) / dt :=
  rfl

/-- Central first-order difference quotient $(U_{l+1,m} - U_{l-1,m}) / (2\Delta x)$ in the
log-asset variable $x$. -/
def spaceCentralFirstDiff (U : ℤ → ℤ → ℝ) (dx : ℝ) (l m : ℤ) : ℝ :=
  (U (l + 1) m - U (l - 1) m) / (2 * dx)

/-- Unfolding lemma for `spaceCentralFirstDiff`. -/
theorem spaceCentralFirstDiff_def (U : ℤ → ℤ → ℝ) (dx : ℝ) (l m : ℤ) :
    spaceCentralFirstDiff U dx l m = (U (l + 1) m - U (l - 1) m) / (2 * dx) :=
  rfl

/-- Central second-order difference quotient $(U_{l+1,m} - 2 U_{l,m} + U_{l-1,m}) / \Delta x^2$
in the log-asset variable $x$. -/
def spaceCentralSecondDiff (U : ℤ → ℤ → ℝ) (dx : ℝ) (l m : ℤ) : ℝ :=
  (U (l + 1) m - 2 * U l m + U (l - 1) m) / dx ^ 2

/-- Unfolding lemma for `spaceCentralSecondDiff`. -/
theorem spaceCentralSecondDiff_def (U : ℤ → ℤ → ℝ) (dx : ℝ) (l m : ℤ) :
    spaceCentralSecondDiff U dx l m = (U (l + 1) m - 2 * U l m + U (l - 1) m) / dx ^ 2 :=
  rfl

/-- Central first-order difference quotient $(U_{l,m+1} - U_{l,m-1}) / (2\Delta r)$ in the
short-rate variable $r$. -/
def rateCentralFirstDiff (U : ℤ → ℤ → ℝ) (dr : ℝ) (l m : ℤ) : ℝ :=
  (U l (m + 1) - U l (m - 1)) / (2 * dr)

/-- Unfolding lemma for `rateCentralFirstDiff`. -/
theorem rateCentralFirstDiff_def (U : ℤ → ℤ → ℝ) (dr : ℝ) (l m : ℤ) :
    rateCentralFirstDiff U dr l m = (U l (m + 1) - U l (m - 1)) / (2 * dr) :=
  rfl

/-- Central second-order difference quotient $(U_{l,m+1} - 2 U_{l,m} + U_{l,m-1}) / \Delta r^2$
in the short-rate variable $r$. -/
def rateCentralSecondDiff (U : ℤ → ℤ → ℝ) (dr : ℝ) (l m : ℤ) : ℝ :=
  (U l (m + 1) - 2 * U l m + U l (m - 1)) / dr ^ 2

/-- Unfolding lemma for `rateCentralSecondDiff`. -/
theorem rateCentralSecondDiff_def (U : ℤ → ℤ → ℝ) (dr : ℝ) (l m : ℤ) :
    rateCentralSecondDiff U dr l m = (U l (m + 1) - 2 * U l m + U l (m - 1)) / dr ^ 2 :=
  rfl

/-- Central mixed second-order difference quotient
$(U_{l+1,m+1} - U_{l+1,m-1} - U_{l-1,m+1} + U_{l-1,m-1}) / (4\Delta x\Delta r)$. -/
def mixedCentralDiff (U : ℤ → ℤ → ℝ) (dx dr : ℝ) (l m : ℤ) : ℝ :=
  (U (l + 1) (m + 1) - U (l + 1) (m - 1) - U (l - 1) (m + 1) + U (l - 1) (m - 1)) /
    (4 * dx * dr)

/-- Unfolding lemma for `mixedCentralDiff`. -/
theorem mixedCentralDiff_def (U : ℤ → ℤ → ℝ) (dx dr : ℝ) (l m : ℤ) :
    mixedCentralDiff U dx dr l m =
      (U (l + 1) (m + 1) - U (l + 1) (m - 1) - U (l - 1) (m + 1) + U (l - 1) (m - 1)) /
        (4 * dx * dr) :=
  rfl

/-- Forward-forward mixed second-order difference quotient
$(U_{l+1,m+1} - U_{l+1,m} - U_{l,m+1} + U_{l,m}) / (\Delta x\Delta r)$. -/
def mixedForwardDiff (U : ℤ → ℤ → ℝ) (dx dr : ℝ) (l m : ℤ) : ℝ :=
  (U (l + 1) (m + 1) - U (l + 1) m - U l (m + 1) + U l m) / (dx * dr)

/-- Unfolding lemma for `mixedForwardDiff`. -/
theorem mixedForwardDiff_def (U : ℤ → ℤ → ℝ) (dx dr : ℝ) (l m : ℤ) :
    mixedForwardDiff U dx dr l m =
      (U (l + 1) (m + 1) - U (l + 1) m - U l (m + 1) + U l m) / (dx * dr) :=
  rfl

/-- Forward-in-$r$, backward-in-$x$ mixed second-order difference quotient
$(U_{l,m+1} - U_{l,m} - U_{l-1,m+1} + U_{l-1,m}) / (\Delta x\Delta r)$. -/
def mixedForwardBackwardDiff (U : ℤ → ℤ → ℝ) (dx dr : ℝ) (l m : ℤ) : ℝ :=
  (U l (m + 1) - U l m - U (l - 1) (m + 1) + U (l - 1) m) / (dx * dr)

/-- Unfolding lemma for `mixedForwardBackwardDiff`. -/
theorem mixedForwardBackwardDiff_def (U : ℤ → ℤ → ℝ) (dx dr : ℝ) (l m : ℤ) :
    mixedForwardBackwardDiff U dx dr l m =
      (U l (m + 1) - U l m - U (l - 1) (m + 1) + U (l - 1) m) / (dx * dr) :=
  rfl

/-- Identification of `spaceCentralFirstDiff` on a grid-sampled function with the real part of
`CentralDifference.centralDiff1`. -/
theorem spaceCentralFirstDiff_eq_centralDiff1 (f : ℝ → ℝ → ℝ) (x0 r0 dx dr : ℝ) (l m : ℤ) :
    spaceCentralFirstDiff (fun i j ↦ f (x0 + (i : ℝ) * dx) (r0 + (j : ℝ) * dr)) dx l m =
      (CentralDifference.centralDiff1
        (fun s ↦ (f s (r0 + (m : ℝ) * dr) : ℂ)) (x0 + (l : ℝ) * dx) dx).re := by
  rw [spaceCentralFirstDiff_def, CentralDifference.centralDiff1_apply]
  have hplus : x0 + ((l + 1 : ℤ) : ℝ) * dx = x0 + (l : ℝ) * dx + dx := by push_cast; ring
  have hminus : x0 + ((l - 1 : ℤ) : ℝ) * dx = x0 + (l : ℝ) * dx - dx := by push_cast; ring
  rw [hplus, hminus, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Identification of `spaceCentralSecondDiff` on a grid-sampled function with the real part of
`CentralDifference.centralDiff2`. -/
theorem spaceCentralSecondDiff_eq_centralDiff2 (f : ℝ → ℝ → ℝ) (x0 r0 dx dr : ℝ) (l m : ℤ) :
    spaceCentralSecondDiff (fun i j ↦ f (x0 + (i : ℝ) * dx) (r0 + (j : ℝ) * dr)) dx l m =
      (CentralDifference.centralDiff2
        (fun s ↦ (f s (r0 + (m : ℝ) * dr) : ℂ)) (x0 + (l : ℝ) * dx) dx).re := by
  rw [spaceCentralSecondDiff_def, CentralDifference.centralDiff2_apply]
  have hplus : x0 + ((l + 1 : ℤ) : ℝ) * dx = x0 + (l : ℝ) * dx + dx := by push_cast; ring
  have hminus : x0 + ((l - 1 : ℤ) : ℝ) * dx = x0 + (l : ℝ) * dx - dx := by push_cast; ring
  rw [hplus, hminus]
  norm_cast

/-- Identification of `rateCentralFirstDiff` on a grid-sampled function with the real part of
`CentralDifference.centralDiff1`. -/
theorem rateCentralFirstDiff_eq_centralDiff1 (f : ℝ → ℝ → ℝ) (x0 r0 dx dr : ℝ) (l m : ℤ) :
    rateCentralFirstDiff (fun i j ↦ f (x0 + (i : ℝ) * dx) (r0 + (j : ℝ) * dr)) dr l m =
      (CentralDifference.centralDiff1
        (fun r ↦ (f (x0 + (l : ℝ) * dx) r : ℂ)) (r0 + (m : ℝ) * dr) dr).re := by
  rw [rateCentralFirstDiff_def, CentralDifference.centralDiff1_apply]
  have hplus : r0 + ((m + 1 : ℤ) : ℝ) * dr = r0 + (m : ℝ) * dr + dr := by push_cast; ring
  have hminus : r0 + ((m - 1 : ℤ) : ℝ) * dr = r0 + (m : ℝ) * dr - dr := by push_cast; ring
  rw [hplus, hminus, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Identification of `rateCentralSecondDiff` on a grid-sampled function with the real part of
`CentralDifference.centralDiff2`. -/
theorem rateCentralSecondDiff_eq_centralDiff2 (f : ℝ → ℝ → ℝ) (x0 r0 dx dr : ℝ) (l m : ℤ) :
    rateCentralSecondDiff (fun i j ↦ f (x0 + (i : ℝ) * dx) (r0 + (j : ℝ) * dr)) dr l m =
      (CentralDifference.centralDiff2
        (fun r ↦ (f (x0 + (l : ℝ) * dx) r : ℂ)) (r0 + (m : ℝ) * dr) dr).re := by
  rw [rateCentralSecondDiff_def, CentralDifference.centralDiff2_apply]
  have hplus : r0 + ((m + 1 : ℤ) : ℝ) * dr = r0 + (m : ℝ) * dr + dr := by push_cast; ring
  have hminus : r0 + ((m - 1 : ℤ) : ℝ) * dr = r0 + (m : ℝ) * dr - dr := by push_cast; ring
  rw [hplus, hminus]
  norm_cast

/-! ### Case 1: Central mixed scheme ($\rho = 0$, Theorem 3.1) -/

/-- One backward time step $B_{l,m}^{n-1}$ of the explicit finite difference scheme using the
central mixed-derivative stencil and semi-implicit discounting $-(r_m + \lambda) B_{l,m}^{n-1}$. -/
def centralSchemeStep (Sx Sr ρ b a₁ a₂ lam delta dt dx dr xl rm Phi : ℝ)
    (U : ℤ → ℤ → ℝ) (l m : ℤ) : ℝ :=
  let mux := meshRatioX Sx dt dx
  let mur := meshRatioR Sr dt dr
  let ar := vasicekDrift a₁ a₂ rm
  let mix := (ρ / 4) * Real.sqrt mux * Real.sqrt mur
  ((1 - mux - mur) * U l m +
    mur * (1 / 2 + ar / (2 * Sr ^ 2) * dr) * U l (m + 1) +
    mur * (1 / 2 - ar / (2 * Sr ^ 2) * dr) * U l (m - 1) +
    mix * U (l + 1) (m + 1) -
    mix * U (l + 1) (m - 1) +
    mux * (1 / 2 + dx / (2 * Sx ^ 2) * (rm - b - Sx ^ 2 / 2)) * U (l + 1) m +
    mux * (1 / 2 - dx / (2 * Sx ^ 2) * (rm - b - Sx ^ 2 / 2)) * U (l - 1) m -
    mix * U (l - 1) (m + 1) +
    mix * U (l - 1) (m - 1) +
    dt * lam * min (delta * Real.exp xl) Phi) /
    (1 + dt * (rm + lam))

/-- Unfolding lemma for `centralSchemeStep`. -/
theorem centralSchemeStep_def (Sx Sr ρ b a₁ a₂ lam delta dt dx dr xl rm Phi : ℝ)
    (U : ℤ → ℤ → ℝ) (l m : ℤ) :
    centralSchemeStep Sx Sr ρ b a₁ a₂ lam delta dt dx dr xl rm Phi U l m =
      let mux := meshRatioX Sx dt dx
      let mur := meshRatioR Sr dt dr
      let ar := vasicekDrift a₁ a₂ rm
      let mix := (ρ / 4) * Real.sqrt mux * Real.sqrt mur
      ((1 - mux - mur) * U l m +
        mur * (1 / 2 + ar / (2 * Sr ^ 2) * dr) * U l (m + 1) +
        mur * (1 / 2 - ar / (2 * Sr ^ 2) * dr) * U l (m - 1) +
        mix * U (l + 1) (m + 1) -
        mix * U (l + 1) (m - 1) +
        mux * (1 / 2 + dx / (2 * Sx ^ 2) * (rm - b - Sx ^ 2 / 2)) * U (l + 1) m +
        mux * (1 / 2 - dx / (2 * Sx ^ 2) * (rm - b - Sx ^ 2 / 2)) * U (l - 1) m -
        mix * U (l - 1) (m + 1) +
        mix * U (l - 1) (m - 1) +
        dt * lam * min (delta * Real.exp xl) Phi) /
        (1 + dt * (rm + lam)) :=
  rfl

/-- Homogeneous error propagation step $E_{l,m}^{n-1}$ corresponding to `centralSchemeStep`. -/
def centralErrorStep (Sx Sr ρ b a₁ a₂ lam dt dx dr rm : ℝ)
    (E : ℤ → ℤ → ℝ) (l m : ℤ) : ℝ :=
  let mux := meshRatioX Sx dt dx
  let mur := meshRatioR Sr dt dr
  let ar := vasicekDrift a₁ a₂ rm
  let mix := (ρ / 4) * Real.sqrt mux * Real.sqrt mur
  ((1 - mux - mur) * E l m +
    mur * (1 / 2 + ar / (2 * Sr ^ 2) * dr) * E l (m + 1) +
    mur * (1 / 2 - ar / (2 * Sr ^ 2) * dr) * E l (m - 1) +
    mix * E (l + 1) (m + 1) -
    mix * E (l + 1) (m - 1) +
    mux * (1 / 2 + dx / (2 * Sx ^ 2) * (rm - b - Sx ^ 2 / 2)) * E (l + 1) m +
    mux * (1 / 2 - dx / (2 * Sx ^ 2) * (rm - b - Sx ^ 2 / 2)) * E (l - 1) m -
    mix * E (l - 1) (m + 1) +
    mix * E (l - 1) (m - 1)) /
    (1 + dt * (rm + lam))

/-- Unfolding lemma for `centralErrorStep`. -/
theorem centralErrorStep_def (Sx Sr ρ b a₁ a₂ lam dt dx dr rm : ℝ)
    (E : ℤ → ℤ → ℝ) (l m : ℤ) :
    centralErrorStep Sx Sr ρ b a₁ a₂ lam dt dx dr rm E l m =
      let mux := meshRatioX Sx dt dx
      let mur := meshRatioR Sr dt dr
      let ar := vasicekDrift a₁ a₂ rm
      let mix := (ρ / 4) * Real.sqrt mux * Real.sqrt mur
      ((1 - mux - mur) * E l m +
        mur * (1 / 2 + ar / (2 * Sr ^ 2) * dr) * E l (m + 1) +
        mur * (1 / 2 - ar / (2 * Sr ^ 2) * dr) * E l (m - 1) +
        mix * E (l + 1) (m + 1) -
        mix * E (l + 1) (m - 1) +
        mux * (1 / 2 + dx / (2 * Sx ^ 2) * (rm - b - Sx ^ 2 / 2)) * E (l + 1) m +
        mux * (1 / 2 - dx / (2 * Sx ^ 2) * (rm - b - Sx ^ 2 / 2)) * E (l - 1) m -
        mix * E (l - 1) (m + 1) +
        mix * E (l - 1) (m - 1)) /
        (1 + dt * (rm + lam)) :=
  rfl

/-- Difference of two `centralSchemeStep` iterates satisfies the homogeneous `centralErrorStep`. -/
theorem centralSchemeStep_sub_eq_centralErrorStep
    (Sx Sr ρ b a₁ a₂ lam delta dt dx dr xl rm Phi : ℝ)
    (U V : ℤ → ℤ → ℝ) (l m : ℤ) :
    centralSchemeStep Sx Sr ρ b a₁ a₂ lam delta dt dx dr xl rm Phi U l m -
      centralSchemeStep Sx Sr ρ b a₁ a₂ lam delta dt dx dr xl rm Phi V l m =
      centralErrorStep Sx Sr ρ b a₁ a₂ lam dt dx dr rm (fun i j ↦ U i j - V i j) l m := by
  rw [centralSchemeStep_def, centralSchemeStep_def, centralErrorStep_def]
  dsimp only
  rw [← sub_div]
  congr 1
  ring

/-- Exact algebraic equivalence between the discrete PDE with central mixed differences and the
explicit update `centralSchemeStep`. -/
theorem centralSchemePDE_iff_centralSchemeStep
    {Sx Sr dt dx dr rm lam : ℝ} (hSx : 0 < Sx) (hSr : 0 < Sr)
    (hdt : 0 < dt) (hdx : 0 < dx) (hdr : 0 < dr) (hden : 1 + dt * (rm + lam) ≠ 0)
    (ρ b a₁ a₂ delta xl Phi Uprev : ℝ) (U : ℤ → ℤ → ℝ) (l m : ℤ) :
    timeBackwardDiff Uprev (U l m) dt +
      (1 / 2) * (Sx ^ 2 * spaceCentralSecondDiff U dx l m +
        2 * ρ * Sx * Sr * mixedCentralDiff U dx dr l m +
        Sr ^ 2 * rateCentralSecondDiff U dr l m) +
      (rm - b - Sx ^ 2 / 2) * spaceCentralFirstDiff U dx l m +
      vasicekDrift a₁ a₂ rm * rateCentralFirstDiff U dr l m -
      (rm + lam) * Uprev +
      lam * min (delta * Real.exp xl) Phi = 0 ↔
    Uprev = centralSchemeStep Sx Sr ρ b a₁ a₂ lam delta dt dx dr xl rm Phi U l m := by
  have hsqrt := sqrt_meshRatioX_mul_sqrt_meshRatioR hSx.le hSr.le hdt.le hdx hdr
  rw [timeBackwardDiff_def, spaceCentralSecondDiff_def, mixedCentralDiff_def,
    rateCentralSecondDiff_def, spaceCentralFirstDiff_def, rateCentralFirstDiff_def,
    centralSchemeStep_def]
  dsimp only
  rw [mul_assoc (ρ / 4), hsqrt, meshRatioX_def, meshRatioR_def]
  generalize U l m = u00, U (l + 1) m = up0, U (l - 1) m = um0,
    U l (m + 1) = u0p, U l (m - 1) = u0m,
    U (l + 1) (m + 1) = upp, U (l + 1) (m - 1) = upm,
    U (l - 1) (m + 1) = ump, U (l - 1) (m - 1) = umm,
    vasicekDrift a₁ a₂ rm = ar, min (delta * Real.exp xl) Phi = rec
  refine schemePDE_iff_of_poly hSx hSr hdt hdx hdr hden ?_
  field_simp [hSx.ne', hSr.ne', hdt.ne', hdx.ne', hdr.ne', hden]
  ring

/-- Stability condition for the central mixed explicit finite difference scheme. -/
def CentralStabilityCond (Sx Sr b a₁ a₂ dt dx dr rm : ℝ) : Prop :=
  meshRatioX Sx dt dx + meshRatioR Sr dt dr < 1 ∧
    dx / (2 * Sx ^ 2) * |rm - b - Sx ^ 2 / 2| < 1 / 2 ∧
    |vasicekDrift a₁ a₂ rm| / (2 * Sr ^ 2) * dr < 1 / 2

/-- Unfolding lemma for `CentralStabilityCond`. -/
theorem centralStabilityCond_def (Sx Sr b a₁ a₂ dt dx dr rm : ℝ) :
    CentralStabilityCond Sx Sr b a₁ a₂ dt dx dr rm ↔
      meshRatioX Sx dt dx + meshRatioR Sr dt dr < 1 ∧
        dx / (2 * Sx ^ 2) * |rm - b - Sx ^ 2 / 2| < 1 / 2 ∧
        |vasicekDrift a₁ a₂ rm| / (2 * Sr ^ 2) * dr < 1 / 2 :=
  Iff.rfl

/-- General one-step discrete $L^\infty$ error amplification bound for the central mixed scheme
under `CentralStabilityCond`: $|E_{l,m}^{n-1}| \le \frac{1 + |\rho|\sqrt{\mu_x}\sqrt{\mu_r}}
{1 + \Delta t(r_m + \lambda)} \varepsilon$. -/
theorem centralErrorStep_one_step_bound
    {Sx Sr dt dx dr rm lam ε : ℝ} (hSx : Sx ≠ 0) (hSr : Sr ≠ 0)
    (hdt : 0 < dt) (hdx : 0 < dx) (hdr : 0 < dr) (hdisc : 0 ≤ rm + lam)
    {ρ b a₁ a₂ : ℝ} (hstab : CentralStabilityCond Sx Sr b a₁ a₂ dt dx dr rm)
    {E : ℤ → ℤ → ℝ} (hε : 0 ≤ ε) (hE : ∀ l' m', |E l' m'| ≤ ε) (l m : ℤ) :
    |centralErrorStep Sx Sr ρ b a₁ a₂ lam dt dx dr rm E l m| ≤
      (1 + |ρ| * Real.sqrt (meshRatioX Sx dt dx) * Real.sqrt (meshRatioR Sr dt dr)) /
        (1 + dt * (rm + lam)) * ε := by
  obtain ⟨hsum_lt, hcx_lt, hcr_lt⟩ := hstab
  set mux := meshRatioX Sx dt dx
  set mur := meshRatioR Sr dt dr
  set ar := vasicekDrift a₁ a₂ rm
  set cx := dx / (2 * Sx ^ 2) * (rm - b - Sx ^ 2 / 2)
  set cr := ar / (2 * Sr ^ 2) * dr
  set mix := (ρ / 4) * Real.sqrt mux * Real.sqrt mur
  have hmux_nonneg : 0 ≤ mux := meshRatioX_nonneg Sx hdt.le dx
  have hmur_nonneg : 0 ≤ mur := meshRatioR_nonneg Sr hdt.le dr
  have habs_cx : |cx| < 1 / 2 := by
    have heq : |cx| = dx / (2 * Sx ^ 2) * |rm - b - Sx ^ 2 / 2| := abs_space_peclet hSx hdx
    linarith [hcx_lt, heq]
  have habs_cr : |cr| < 1 / 2 := by
    have heq : |cr| = dr / (2 * Sr ^ 2) * |ar| := abs_rate_peclet hSr hdr
    have hcr_lt' : dr / (2 * Sr ^ 2) * |ar| < 1 / 2 := by convert hcr_lt using 1; ring
    linarith [hcr_lt', heq]
  have hden_pos : 0 < 1 + dt * (rm + lam) := by nlinarith
  rw [centralErrorStep_def]
  dsimp only
  change |((1 - mux - mur) * E l m +
      mur * (1 / 2 + cr) * E l (m + 1) +
      mur * (1 / 2 - cr) * E l (m - 1) +
      mix * E (l + 1) (m + 1) -
      mix * E (l + 1) (m - 1) +
      mux * (1 / 2 + cx) * E (l + 1) m +
      mux * (1 / 2 - cx) * E (l - 1) m -
      mix * E (l - 1) (m + 1) +
      mix * E (l - 1) (m - 1)) / (1 + dt * (rm + lam))| ≤ _
  rw [abs_div, abs_of_pos hden_pos, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  have hcr1 : 0 ≤ 1 / 2 + cr := by linarith [(abs_lt.mp habs_cr).1]
  have hcr2 : 0 ≤ 1 / 2 - cr := by linarith [(abs_lt.mp habs_cr).2]
  have hcx1 : 0 ≤ 1 / 2 + cx := by linarith [(abs_lt.mp habs_cx).1]
  have hcx2 : 0 ≤ 1 / 2 - cx := by linarith [(abs_lt.mp habs_cx).2]
  have hsum := abs_central_stencil_sum_le
    (by linarith : 0 ≤ 1 - mux - mur)
    (mul_nonneg hmur_nonneg hcr1)
    (mul_nonneg hmur_nonneg hcr2)
    (mul_nonneg hmux_nonneg hcx1)
    (mul_nonneg hmux_nonneg hcx2)
    hε (hE l m) (hE l (m + 1)) (hE l (m - 1)) (hE (l + 1) m) (hE (l - 1) m)
    (hE (l + 1) (m + 1)) (hE (l + 1) (m - 1)) (hE (l - 1) (m + 1)) (hE (l - 1) (m - 1))
    (mix := mix)
  have habs_mix : |mix| = |ρ| / 4 * Real.sqrt mux * Real.sqrt mur := by
    dsimp only [mix]
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_nonneg (Real.sqrt_nonneg mux), abs_of_nonneg (Real.sqrt_nonneg mur)]
  have hcoeff : (1 - mux - mur + mur * (1 / 2 + cr) + mur * (1 / 2 - cr) +
      mux * (1 / 2 + cx) + mux * (1 / 2 - cx) + 4 * |mix|) * ε =
      (1 + |ρ| * Real.sqrt mux * Real.sqrt mur) * ε := by
    rw [habs_mix]
    ring
  linarith

/-- **Theorem 3.1 (One-step stability of the central mixed scheme for $\rho = 0$)**:
when $\rho = 0$, $r_m + \lambda \ge 0$, and `CentralStabilityCond` holds, the homogeneous
error satisfies $|E_{l,m}^{n-1}| \le \varepsilon / (1 + \Delta t(r_m + \lambda)) \le \varepsilon$.
-/
theorem theorem_3_1_central_stability
    {Sx Sr dt dx dr rm lam ε : ℝ} (hSx : Sx ≠ 0) (hSr : Sr ≠ 0)
    (hdt : 0 < dt) (hdx : 0 < dx) (hdr : 0 < dr) (hdisc : 0 ≤ rm + lam)
    {ρ b a₁ a₂ : ℝ} (hρ : ρ = 0) (hstab : CentralStabilityCond Sx Sr b a₁ a₂ dt dx dr rm)
    {E : ℤ → ℤ → ℝ} (hε : 0 ≤ ε) (hE : ∀ l' m', |E l' m'| ≤ ε) (l m : ℤ) :
    |centralErrorStep Sx Sr ρ b a₁ a₂ lam dt dx dr rm E l m| ≤
      ε / (1 + dt * (rm + lam)) ∧
    |centralErrorStep Sx Sr ρ b a₁ a₂ lam dt dx dr rm E l m| ≤ ε := by
  have h1 := centralErrorStep_one_step_bound (ρ := ρ) hSx hSr hdt hdx hdr hdisc hstab hε hE l m
  rw [hρ, abs_zero, zero_mul, zero_mul, add_zero, one_div, inv_mul_eq_div] at h1
  rw [hρ]
  have hden_ge : 1 ≤ 1 + dt * (rm + lam) := by nlinarith
  exact ⟨h1, h1.trans (div_le_self hε hden_ge)⟩

/-- Multi-step discrete $L^\infty$ stability for the central mixed scheme: if $\rho = 0$,
$r_m + \lambda \ge c \ge 0$, and `CentralStabilityCond` holds at every short-rate grid node
$r_m$, then after $k$ backward steps from terminal error $|U^0_{l,m}| \le \varepsilon$, the
error satisfies $|U^k_{l,m}| \le \varepsilon / (1 + c\,\Delta t)^k \le \varepsilon$. -/
theorem theorem_3_1_multistep_stability
    {Sx Sr dt dx dr lam c ε : ℝ} (hSx : Sx ≠ 0) (hSr : Sr ≠ 0)
    (hdt : 0 < dt) (hdx : 0 < dx) (hdr : 0 < dr) (hc : 0 ≤ c)
    {ρ b a₁ a₂ : ℝ} (hρ : ρ = 0) {r : ℤ → ℝ}
    (hdisc : ∀ m, c ≤ r m + lam)
    (hstab : ∀ m, CentralStabilityCond Sx Sr b a₁ a₂ dt dx dr (r m))
    {U : ℕ → ℤ → ℤ → ℝ}
    (hstep : ∀ k l m,
      U (k + 1) l m = centralErrorStep Sx Sr ρ b a₁ a₂ lam dt dx dr (r m) (U k) l m)
    (hε : 0 ≤ ε) (hinit : ∀ l m, |U 0 l m| ≤ ε) :
    ∀ k l m, |U k l m| ≤ ε / (1 + c * dt) ^ k ∧ |U k l m| ≤ ε :=
  multistep_damped_bound hdt hc hε hdisc hinit fun k l m δ hδ hUk ↦ by
    rw [hstep k l m]
    have hrm := le_trans hc (hdisc m)
    exact (theorem_3_1_central_stability
      hSx hSr hdt hdx hdr hrm hρ (hstab m) hδ hUk l m).1

/-! ### Case 2: Forward-forward mixed scheme ($0 < \rho < 1/2$, Theorem 3.2) -/

/-- One backward time step $B_{l,m}^{n-1}$ of the explicit finite difference scheme using the
forward-forward mixed-derivative stencil for positive correlation $\rho > 0$. -/
def forwardMixedSchemeStep (Sx Sr ρ b a₁ a₂ lam delta dt dx dr xl rm Phi : ℝ)
    (U : ℤ → ℤ → ℝ) (l m : ℤ) : ℝ :=
  let mux := meshRatioX Sx dt dx
  let mur := meshRatioR Sr dt dr
  let ar := vasicekDrift a₁ a₂ rm
  ((1 - mux - mur + ρ * Real.sqrt mux * Real.sqrt mur) * U l m +
    mux * (1 / 2 - ρ * Real.sqrt (mur / mux) + dx / (2 * Sx ^ 2) * (rm - b - Sx ^ 2 / 2)) *
      U (l + 1) m +
    mux * (1 / 2 - dx / (2 * Sx ^ 2) * (rm - b - Sx ^ 2 / 2)) * U (l - 1) m +
    ρ * Real.sqrt mux * Real.sqrt mur * U (l + 1) (m + 1) +
    mur * (1 / 2 - ρ * Real.sqrt (mux / mur) + ar / (2 * Sr ^ 2) * dr) * U l (m + 1) +
    mur * (1 / 2 - ar / (2 * Sr ^ 2) * dr) * U l (m - 1) +
    dt * lam * min (delta * Real.exp xl) Phi) /
    (1 + dt * (rm + lam))

/-- Unfolding lemma for `forwardMixedSchemeStep`. -/
theorem forwardMixedSchemeStep_def (Sx Sr ρ b a₁ a₂ lam delta dt dx dr xl rm Phi : ℝ)
    (U : ℤ → ℤ → ℝ) (l m : ℤ) :
    forwardMixedSchemeStep Sx Sr ρ b a₁ a₂ lam delta dt dx dr xl rm Phi U l m =
      let mux := meshRatioX Sx dt dx
      let mur := meshRatioR Sr dt dr
      let ar := vasicekDrift a₁ a₂ rm
      ((1 - mux - mur + ρ * Real.sqrt mux * Real.sqrt mur) * U l m +
        mux * (1 / 2 - ρ * Real.sqrt (mur / mux) + dx / (2 * Sx ^ 2) * (rm - b - Sx ^ 2 / 2)) *
          U (l + 1) m +
        mux * (1 / 2 - dx / (2 * Sx ^ 2) * (rm - b - Sx ^ 2 / 2)) * U (l - 1) m +
        ρ * Real.sqrt mux * Real.sqrt mur * U (l + 1) (m + 1) +
        mur * (1 / 2 - ρ * Real.sqrt (mux / mur) + ar / (2 * Sr ^ 2) * dr) * U l (m + 1) +
        mur * (1 / 2 - ar / (2 * Sr ^ 2) * dr) * U l (m - 1) +
        dt * lam * min (delta * Real.exp xl) Phi) /
        (1 + dt * (rm + lam)) :=
  rfl

/-- Homogeneous error propagation step $E_{l,m}^{n-1}$ corresponding to
`forwardMixedSchemeStep`. -/
def forwardMixedErrorStep (Sx Sr ρ b a₁ a₂ lam dt dx dr rm : ℝ)
    (E : ℤ → ℤ → ℝ) (l m : ℤ) : ℝ :=
  let mux := meshRatioX Sx dt dx
  let mur := meshRatioR Sr dt dr
  let ar := vasicekDrift a₁ a₂ rm
  ((1 - mux - mur + ρ * Real.sqrt mux * Real.sqrt mur) * E l m +
    mux * (1 / 2 - ρ * Real.sqrt (mur / mux) + dx / (2 * Sx ^ 2) * (rm - b - Sx ^ 2 / 2)) *
      E (l + 1) m +
    mux * (1 / 2 - dx / (2 * Sx ^ 2) * (rm - b - Sx ^ 2 / 2)) * E (l - 1) m +
    ρ * Real.sqrt mux * Real.sqrt mur * E (l + 1) (m + 1) +
    mur * (1 / 2 - ρ * Real.sqrt (mux / mur) + ar / (2 * Sr ^ 2) * dr) * E l (m + 1) +
    mur * (1 / 2 - ar / (2 * Sr ^ 2) * dr) * E l (m - 1)) /
    (1 + dt * (rm + lam))

/-- Unfolding lemma for `forwardMixedErrorStep`. -/
theorem forwardMixedErrorStep_def (Sx Sr ρ b a₁ a₂ lam dt dx dr rm : ℝ)
    (E : ℤ → ℤ → ℝ) (l m : ℤ) :
    forwardMixedErrorStep Sx Sr ρ b a₁ a₂ lam dt dx dr rm E l m =
      let mux := meshRatioX Sx dt dx
      let mur := meshRatioR Sr dt dr
      let ar := vasicekDrift a₁ a₂ rm
      ((1 - mux - mur + ρ * Real.sqrt mux * Real.sqrt mur) * E l m +
        mux * (1 / 2 - ρ * Real.sqrt (mur / mux) + dx / (2 * Sx ^ 2) * (rm - b - Sx ^ 2 / 2)) *
          E (l + 1) m +
        mux * (1 / 2 - dx / (2 * Sx ^ 2) * (rm - b - Sx ^ 2 / 2)) * E (l - 1) m +
        ρ * Real.sqrt mux * Real.sqrt mur * E (l + 1) (m + 1) +
        mur * (1 / 2 - ρ * Real.sqrt (mux / mur) + ar / (2 * Sr ^ 2) * dr) * E l (m + 1) +
        mur * (1 / 2 - ar / (2 * Sr ^ 2) * dr) * E l (m - 1)) /
        (1 + dt * (rm + lam)) :=
  rfl

/-- Difference of two `forwardMixedSchemeStep` iterates satisfies `forwardMixedErrorStep`. -/
theorem forwardMixedSchemeStep_sub_eq_forwardMixedErrorStep
    (Sx Sr ρ b a₁ a₂ lam delta dt dx dr xl rm Phi : ℝ)
    (U V : ℤ → ℤ → ℝ) (l m : ℤ) :
    forwardMixedSchemeStep Sx Sr ρ b a₁ a₂ lam delta dt dx dr xl rm Phi U l m -
      forwardMixedSchemeStep Sx Sr ρ b a₁ a₂ lam delta dt dx dr xl rm Phi V l m =
      forwardMixedErrorStep Sx Sr ρ b a₁ a₂ lam dt dx dr rm (fun i j ↦ U i j - V i j) l m := by
  rw [forwardMixedSchemeStep_def, forwardMixedSchemeStep_def, forwardMixedErrorStep_def]
  dsimp only
  rw [← sub_div]
  congr 1
  ring

/-- Exact algebraic equivalence between the discrete PDE with forward-forward mixed differences
and the explicit update `forwardMixedSchemeStep`. -/
theorem forwardMixedPDE_iff_forwardMixedSchemeStep
    {Sx Sr dt dx dr rm lam : ℝ} (hSx : 0 < Sx) (hSr : 0 < Sr)
    (hdt : 0 < dt) (hdx : 0 < dx) (hdr : 0 < dr) (hden : 1 + dt * (rm + lam) ≠ 0)
    (ρ b a₁ a₂ delta xl Phi Uprev : ℝ) (U : ℤ → ℤ → ℝ) (l m : ℤ) :
    timeBackwardDiff Uprev (U l m) dt +
      (1 / 2) * (Sx ^ 2 * spaceCentralSecondDiff U dx l m +
        2 * ρ * Sx * Sr * mixedForwardDiff U dx dr l m +
        Sr ^ 2 * rateCentralSecondDiff U dr l m) +
      (rm - b - Sx ^ 2 / 2) * spaceCentralFirstDiff U dx l m +
      vasicekDrift a₁ a₂ rm * rateCentralFirstDiff U dr l m -
      (rm + lam) * Uprev +
      lam * min (delta * Real.exp xl) Phi = 0 ↔
    Uprev = forwardMixedSchemeStep Sx Sr ρ b a₁ a₂ lam delta dt dx dr xl rm Phi U l m := by
  have hsqrt := sqrt_meshRatioX_mul_sqrt_meshRatioR hSx.le hSr.le hdt.le hdx hdr
  have hsqrt_rx := sqrt_meshRatioR_div_meshRatioX hSx hSr.le hdt hdx hdr
  have hsqrt_xr := sqrt_meshRatioX_div_meshRatioR hSx.le hSr hdt hdx hdr
  rw [timeBackwardDiff_def, spaceCentralSecondDiff_def, mixedForwardDiff_def,
    rateCentralSecondDiff_def, spaceCentralFirstDiff_def, rateCentralFirstDiff_def,
    forwardMixedSchemeStep_def]
  dsimp only
  rw [hsqrt_rx, hsqrt_xr, mul_assoc ρ, hsqrt, meshRatioX_def, meshRatioR_def]
  generalize U l m = u00, U (l + 1) m = up0, U (l - 1) m = um0,
    U l (m + 1) = u0p, U l (m - 1) = u0m, U (l + 1) (m + 1) = upp,
    vasicekDrift a₁ a₂ rm = ar, min (delta * Real.exp xl) Phi = rec
  refine schemePDE_iff_of_poly hSx hSr hdt hdx hdr hden ?_
  field_simp [hSx.ne', hSr.ne', hdt.ne', hdx.ne', hdr.ne', hden]
  ring

/-- Stability condition for the forward-forward mixed explicit finite difference scheme
($0 < \rho < 1/2$). -/
def ForwardMixedStabilityCond (Sx Sr ρ b a₁ a₂ dt dx dr rm : ℝ) : Prop :=
  meshRatioX Sx dt dx + meshRatioR Sr dt dr -
      ρ * Real.sqrt (meshRatioX Sx dt dx) * Real.sqrt (meshRatioR Sr dt dr) ≤ 1 ∧
    1 / 2 > ρ * Real.sqrt (meshRatioR Sr dt dr / meshRatioX Sx dt dx) ∧
    dx / (2 * Sx ^ 2) * |rm - b - Sx ^ 2 / 2| <
      1 / 2 - ρ * Real.sqrt (meshRatioR Sr dt dr / meshRatioX Sx dt dx) ∧
    1 / 2 > ρ * Real.sqrt (meshRatioX Sx dt dx / meshRatioR Sr dt dr) ∧
    dr / (2 * Sr ^ 2) * |vasicekDrift a₁ a₂ rm| <
      1 / 2 - ρ * Real.sqrt (meshRatioX Sx dt dx / meshRatioR Sr dt dr)

/-- Unfolding lemma for `ForwardMixedStabilityCond`. -/
theorem forwardMixedStabilityCond_def (Sx Sr ρ b a₁ a₂ dt dx dr rm : ℝ) :
    ForwardMixedStabilityCond Sx Sr ρ b a₁ a₂ dt dx dr rm ↔
      meshRatioX Sx dt dx + meshRatioR Sr dt dr -
          ρ * Real.sqrt (meshRatioX Sx dt dx) * Real.sqrt (meshRatioR Sr dt dr) ≤ 1 ∧
        1 / 2 > ρ * Real.sqrt (meshRatioR Sr dt dr / meshRatioX Sx dt dx) ∧
        dx / (2 * Sx ^ 2) * |rm - b - Sx ^ 2 / 2| <
          1 / 2 - ρ * Real.sqrt (meshRatioR Sr dt dr / meshRatioX Sx dt dx) ∧
        1 / 2 > ρ * Real.sqrt (meshRatioX Sx dt dx / meshRatioR Sr dt dr) ∧
        dr / (2 * Sr ^ 2) * |vasicekDrift a₁ a₂ rm| <
          1 / 2 - ρ * Real.sqrt (meshRatioX Sx dt dx / meshRatioR Sr dt dr) :=
  Iff.rfl

/-- Algebraic completion-of-squares identity $\mu_x + \mu_r - \rho\sqrt{\mu_x}\sqrt{\mu_r} =
(\sqrt{\mu_x} - \sqrt{\mu_r})^2 + (2 - \rho)\sqrt{\mu_x}\sqrt{\mu_r}$ for $\mu_x, \mu_r \ge 0$. -/
theorem forwardMixed_cfl_identity {mux mur : ℝ} (hmux : 0 ≤ mux) (hmur : 0 ≤ mur) (ρ : ℝ) :
    mux + mur - ρ * Real.sqrt mux * Real.sqrt mur =
      (Real.sqrt mux - Real.sqrt mur) ^ 2 + (2 - ρ) * Real.sqrt mux * Real.sqrt mur := by
  calc
    mux + mur - ρ * Real.sqrt mux * Real.sqrt mur =
        Real.sqrt mux ^ 2 + Real.sqrt mur ^ 2 - ρ * Real.sqrt mux * Real.sqrt mur := by
      rw [Real.sq_sqrt hmux, Real.sq_sqrt hmur]
    _ = (Real.sqrt mux - Real.sqrt mur) ^ 2 + (2 - ρ) * Real.sqrt mux * Real.sqrt mur := by
      ring

/-- Derivation of the standard drift Peclet bounds from `ForwardMixedStabilityCond` when
$\rho \ge 0$. -/
theorem forwardMixed_implies_drift_bounds {Sx Sr ρ b a₁ a₂ dt dx dr rm : ℝ}
    (hρ : 0 ≤ ρ) (hstab : ForwardMixedStabilityCond Sx Sr ρ b a₁ a₂ dt dx dr rm) :
    dx / (2 * Sx ^ 2) * |rm - b - Sx ^ 2 / 2| < 1 / 2 ∧
      dr / (2 * Sr ^ 2) * |vasicekDrift a₁ a₂ rm| < 1 / 2 := by
  obtain ⟨_, _, hdx_bd, _, hdr_bd⟩ := hstab
  have h1 : 0 ≤ ρ * Real.sqrt (meshRatioR Sr dt dr / meshRatioX Sx dt dx) :=
    mul_nonneg hρ (Real.sqrt_nonneg _)
  have h2 : 0 ≤ ρ * Real.sqrt (meshRatioX Sx dt dx / meshRatioR Sr dt dr) :=
    mul_nonneg hρ (Real.sqrt_nonneg _)
  exact ⟨by linarith, by linarith⟩

/-- Compatibility window $2\rho < \sqrt{\mu_r / \mu_x} < 1 / (2\rho)$ and correlation range
$0 < \rho < 1 / 2$ implied by `ForwardMixedStabilityCond` when $\rho > 0$. -/
theorem forwardMixed_ratio_compatibility {Sx Sr ρ b a₁ a₂ dt dx dr rm : ℝ}
    (hρ : 0 < ρ) (hSx : Sx ≠ 0) (hSr : Sr ≠ 0) (hdt : 0 < dt) (hdx : dx ≠ 0) (hdr : dr ≠ 0)
    (hstab : ForwardMixedStabilityCond Sx Sr ρ b a₁ a₂ dt dx dr rm) :
    2 * ρ < Real.sqrt (meshRatioR Sr dt dr / meshRatioX Sx dt dx) ∧
      Real.sqrt (meshRatioR Sr dt dr / meshRatioX Sx dt dx) < 1 / (2 * ρ) ∧
      0 < ρ ∧ ρ < 1 / 2 := by
  obtain ⟨_, h1, _, h2, _⟩ := hstab
  have hmux_pos : 0 < meshRatioX Sx dt dx := meshRatioX_pos hSx hdt hdx
  have hmur_pos : 0 < meshRatioR Sr dt dr := meshRatioR_pos hSr hdt hdr
  set q := Real.sqrt (meshRatioR Sr dt dr / meshRatioX Sx dt dx)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (div_pos hmur_pos hmux_pos)
  have hq_inv : Real.sqrt (meshRatioX Sx dt dx / meshRatioR Sr dt dr) = q⁻¹ := by
    dsimp only [q]
    rw [← Real.sqrt_inv, inv_div]
  rw [hq_inv] at h2
  have hq_upper : q < 1 / (2 * ρ) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hq_lower : 2 * ρ < q := by
    have hmul : ρ * q⁻¹ * q < 1 / 2 * q := mul_lt_mul_of_pos_right h2 hq_pos
    have hq_ne : q ≠ 0 := hq_pos.ne'
    have hcancel : ρ * q⁻¹ * q = ρ := by field_simp [hq_ne]
    linarith
  have h2ρ_lt : 2 * ρ < 1 / (2 * ρ) := hq_lower.trans hq_upper
  have hsq_lt : (2 * ρ) ^ 2 < 1 := by
    have := (lt_div_iff₀ (by linarith : 0 < 2 * ρ)).mp h2ρ_lt
    linarith
  exact ⟨hq_lower, hq_upper, hρ, by nlinarith⟩

/-- **Theorem 3.2 (One-step stability of the forward-forward mixed scheme)**:
when $0 \le \rho$, $r_m + \lambda \ge 0$, and `ForwardMixedStabilityCond` holds, all six stencil
weights are nonnegative and sum to $1$, yielding
$|E_{l,m}^{n-1}| \le \varepsilon / (1 + \Delta t(r_m + \lambda)) \le \varepsilon$. -/
theorem theorem_3_2_forward_mixed_stability
    {Sx Sr dt dx dr rm lam ε : ℝ} (hSx : Sx ≠ 0) (hSr : Sr ≠ 0)
    (hdt : 0 < dt) (hdx : 0 < dx) (hdr : 0 < dr) (hdisc : 0 ≤ rm + lam)
    {ρ b a₁ a₂ : ℝ} (hρ : 0 ≤ ρ) (hstab : ForwardMixedStabilityCond Sx Sr ρ b a₁ a₂ dt dx dr rm)
    {E : ℤ → ℤ → ℝ} (hε : 0 ≤ ε) (hE : ∀ l' m', |E l' m'| ≤ ε) (l m : ℤ) :
    |forwardMixedErrorStep Sx Sr ρ b a₁ a₂ lam dt dx dr rm E l m| ≤
      ε / (1 + dt * (rm + lam)) ∧
    |forwardMixedErrorStep Sx Sr ρ b a₁ a₂ lam dt dx dr rm E l m| ≤ ε := by
  obtain ⟨hcfl, _, hdx_bd, _, hdr_bd⟩ := hstab
  have hden_pos : 0 < 1 + dt * (rm + lam) := by nlinarith
  have hstep_bd : |forwardMixedErrorStep Sx Sr ρ b a₁ a₂ lam dt dx dr rm E l m| ≤
      ε / (1 + dt * (rm + lam)) := by
    rw [forwardMixedErrorStep_def]
    dsimp only
    set mux := meshRatioX Sx dt dx
    set mur := meshRatioR Sr dt dr
    set cx := dx / (2 * Sx ^ 2) * (rm - b - Sx ^ 2 / 2)
    set cr := vasicekDrift a₁ a₂ rm / (2 * Sr ^ 2) * dr
    set qrx := Real.sqrt (mur / mux)
    set qxr := Real.sqrt (mux / mur)
    have hmux_pos : 0 < mux := meshRatioX_pos hSx hdt hdx.ne'
    have hmur_pos : 0 < mur := meshRatioR_pos hSr hdt hdr.ne'
    have habs_cx : |cx| < 1 / 2 - ρ * qrx := by
      have heq : |cx| = dx / (2 * Sx ^ 2) * |rm - b - Sx ^ 2 / 2| := abs_space_peclet hSx hdx
      linarith [hdx_bd, heq]
    have habs_cr : |cr| < 1 / 2 - ρ * qxr := by
      have heq : |cr| = dr / (2 * Sr ^ 2) * |vasicekDrift a₁ a₂ rm| := abs_rate_peclet hSr hdr
      linarith [hdr_bd, heq]
    have hqrx_nonneg : 0 ≤ ρ * qrx := mul_nonneg hρ (Real.sqrt_nonneg _)
    have hqxr_nonneg : 0 ≤ ρ * qxr := mul_nonneg hρ (Real.sqrt_nonneg _)
    rw [abs_div, abs_of_pos hden_pos]
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    have hcx1 : 0 ≤ 1 / 2 - ρ * qrx + cx := by linarith [(abs_lt.mp habs_cx).1]
    have hcx2 : 0 ≤ 1 / 2 - cx := by linarith [(abs_lt.mp habs_cx).2]
    have hcr1 : 0 ≤ 1 / 2 - ρ * qxr + cr := by linarith [(abs_lt.mp habs_cr).1]
    have hcr2 : 0 ≤ 1 / 2 - cr := by linarith [(abs_lt.mp habs_cr).2]
    have hsum := abs_weighted_sum6_le
      (by linarith : 0 ≤ 1 - mux - mur + ρ * Real.sqrt mux * Real.sqrt mur)
      (mul_nonneg hmux_pos.le hcx1)
      (mul_nonneg hmux_pos.le hcx2)
      (mul_nonneg (mul_nonneg hρ (Real.sqrt_nonneg mux)) (Real.sqrt_nonneg mur))
      (mul_nonneg hmur_pos.le hcr1)
      (mul_nonneg hmur_pos.le hcr2)
      (hE l m) (hE (l + 1) m) (hE (l - 1) m)
      (hE (l + 1) (m + 1)) (hE l (m + 1)) (hE l (m - 1))
    have hq1 : mux * qrx = Real.sqrt mux * Real.sqrt mur :=
      mul_sqrt_div_eq_sqrt_mul_sqrt hmux_pos.le hmur_pos.le
    have hq2 : mur * qxr = Real.sqrt mur * Real.sqrt mux :=
      mul_sqrt_div_eq_sqrt_mul_sqrt hmur_pos.le hmux_pos.le
    have hcoeff : ((1 - mux - mur + ρ * Real.sqrt mux * Real.sqrt mur) +
        mux * (1 / 2 - ρ * qrx + cx) +
        mux * (1 / 2 - cx) +
        ρ * Real.sqrt mux * Real.sqrt mur +
        mur * (1 / 2 - ρ * qxr + cr) +
        mur * (1 / 2 - cr)) * ε = ε := by
      calc
        _ = (1 - mux - mur + ρ * Real.sqrt mux * Real.sqrt mur +
              mux * (1 / 2 + cx) - ρ * (mux * qrx) +
              mux * (1 / 2 - cx) +
              ρ * Real.sqrt mux * Real.sqrt mur +
              mur * (1 / 2 + cr) - ρ * (mur * qxr) +
              mur * (1 / 2 - cr)) * ε := by ring
        _ = (1 - mux - mur + ρ * Real.sqrt mux * Real.sqrt mur +
              mux * (1 / 2 + cx) - ρ * (Real.sqrt mux * Real.sqrt mur) +
              mux * (1 / 2 - cx) +
              ρ * Real.sqrt mux * Real.sqrt mur +
              mur * (1 / 2 + cr) - ρ * (Real.sqrt mur * Real.sqrt mux) +
              mur * (1 / 2 - cr)) * ε := by rw [hq1, hq2]
        _ = ε := by ring
    linarith
  have hden_ge : 1 ≤ 1 + dt * (rm + lam) := by nlinarith
  exact ⟨hstep_bd, hstep_bd.trans (div_le_self hε hden_ge)⟩

/-- Multi-step discrete $L^\infty$ stability for the forward-forward mixed scheme: if
$0 \le \rho$, $r_m + \lambda \ge c \ge 0$, and `ForwardMixedStabilityCond` holds at every
short-rate grid node $r_m$, then after $k$ backward steps from terminal error
$|U^0_{l,m}| \le \varepsilon$, the error satisfies
$|U^k_{l,m}| \le \varepsilon / (1 + c\,\Delta t)^k \le \varepsilon$. -/
theorem theorem_3_2_multistep_stability
    {Sx Sr dt dx dr lam c ε : ℝ} (hSx : Sx ≠ 0) (hSr : Sr ≠ 0)
    (hdt : 0 < dt) (hdx : 0 < dx) (hdr : 0 < dr) (hc : 0 ≤ c)
    {ρ b a₁ a₂ : ℝ} (hρ : 0 ≤ ρ) {r : ℤ → ℝ}
    (hdisc : ∀ m, c ≤ r m + lam)
    (hstab : ∀ m, ForwardMixedStabilityCond Sx Sr ρ b a₁ a₂ dt dx dr (r m))
    {U : ℕ → ℤ → ℤ → ℝ}
    (hstep : ∀ k l m,
      U (k + 1) l m = forwardMixedErrorStep Sx Sr ρ b a₁ a₂ lam dt dx dr (r m) (U k) l m)
    (hε : 0 ≤ ε) (hinit : ∀ l m, |U 0 l m| ≤ ε) :
    ∀ k l m, |U k l m| ≤ ε / (1 + c * dt) ^ k ∧ |U k l m| ≤ ε :=
  multistep_damped_bound hdt hc hε hdisc hinit fun k l m δ hδ hUk ↦ by
    rw [hstep k l m]
    exact (theorem_3_2_forward_mixed_stability hSx hSr hdt hdx hdr (le_trans hc (hdisc m))
      hρ (hstab m) hδ hUk l m).1

/-! ### Case 3: Forward-backward mixed scheme ($-1/2 < \rho < 0$, Theorem 3.3) -/

/-- One backward time step $B_{l,m}^{n-1}$ of the explicit finite difference scheme using the
forward-in-$r$, backward-in-$x$ mixed-derivative stencil for negative correlation $\rho < 0$. -/
def forwardBackwardMixedSchemeStep (Sx Sr ρ b a₁ a₂ lam delta dt dx dr xl rm Phi : ℝ)
    (U : ℤ → ℤ → ℝ) (l m : ℤ) : ℝ :=
  let mux := meshRatioX Sx dt dx
  let mur := meshRatioR Sr dt dr
  let ar := vasicekDrift a₁ a₂ rm
  ((1 - mux - mur - ρ * Real.sqrt mux * Real.sqrt mur) * U l m +
    mux * (1 / 2 + dx / (2 * Sx ^ 2) * (rm - b - Sx ^ 2 / 2)) * U (l + 1) m +
    mux * (1 / 2 + ρ * Real.sqrt (mur / mux) - dx / (2 * Sx ^ 2) * (rm - b - Sx ^ 2 / 2)) *
      U (l - 1) m +
    mur * (1 / 2 + ρ * Real.sqrt (mux / mur) + ar / (2 * Sr ^ 2) * dr) * U l (m + 1) +
    mur * (1 / 2 - ar / (2 * Sr ^ 2) * dr) * U l (m - 1) +
    (-ρ * Real.sqrt mux * Real.sqrt mur) * U (l - 1) (m + 1) +
    dt * lam * min (delta * Real.exp xl) Phi) /
    (1 + dt * (rm + lam))

/-- Unfolding lemma for `forwardBackwardMixedSchemeStep`. -/
theorem forwardBackwardMixedSchemeStep_def (Sx Sr ρ b a₁ a₂ lam delta dt dx dr xl rm Phi : ℝ)
    (U : ℤ → ℤ → ℝ) (l m : ℤ) :
    forwardBackwardMixedSchemeStep Sx Sr ρ b a₁ a₂ lam delta dt dx dr xl rm Phi U l m =
      let mux := meshRatioX Sx dt dx
      let mur := meshRatioR Sr dt dr
      let ar := vasicekDrift a₁ a₂ rm
      ((1 - mux - mur - ρ * Real.sqrt mux * Real.sqrt mur) * U l m +
        mux * (1 / 2 + dx / (2 * Sx ^ 2) * (rm - b - Sx ^ 2 / 2)) * U (l + 1) m +
        mux * (1 / 2 + ρ * Real.sqrt (mur / mux) - dx / (2 * Sx ^ 2) * (rm - b - Sx ^ 2 / 2)) *
          U (l - 1) m +
        mur * (1 / 2 + ρ * Real.sqrt (mux / mur) + ar / (2 * Sr ^ 2) * dr) * U l (m + 1) +
        mur * (1 / 2 - ar / (2 * Sr ^ 2) * dr) * U l (m - 1) +
        (-ρ * Real.sqrt mux * Real.sqrt mur) * U (l - 1) (m + 1) +
        dt * lam * min (delta * Real.exp xl) Phi) /
        (1 + dt * (rm + lam)) :=
  rfl

/-- Homogeneous error propagation step $E_{l,m}^{n-1}$ corresponding to
`forwardBackwardMixedSchemeStep`. -/
def forwardBackwardMixedErrorStep (Sx Sr ρ b a₁ a₂ lam dt dx dr rm : ℝ)
    (E : ℤ → ℤ → ℝ) (l m : ℤ) : ℝ :=
  let mux := meshRatioX Sx dt dx
  let mur := meshRatioR Sr dt dr
  let ar := vasicekDrift a₁ a₂ rm
  ((1 - mux - mur - ρ * Real.sqrt mux * Real.sqrt mur) * E l m +
    mux * (1 / 2 + dx / (2 * Sx ^ 2) * (rm - b - Sx ^ 2 / 2)) * E (l + 1) m +
    mux * (1 / 2 + ρ * Real.sqrt (mur / mux) - dx / (2 * Sx ^ 2) * (rm - b - Sx ^ 2 / 2)) *
      E (l - 1) m +
    mur * (1 / 2 + ρ * Real.sqrt (mux / mur) + ar / (2 * Sr ^ 2) * dr) * E l (m + 1) +
    mur * (1 / 2 - ar / (2 * Sr ^ 2) * dr) * E l (m - 1) +
    (-ρ * Real.sqrt mux * Real.sqrt mur) * E (l - 1) (m + 1)) /
    (1 + dt * (rm + lam))

/-- Unfolding lemma for `forwardBackwardMixedErrorStep`. -/
theorem forwardBackwardMixedErrorStep_def (Sx Sr ρ b a₁ a₂ lam dt dx dr rm : ℝ)
    (E : ℤ → ℤ → ℝ) (l m : ℤ) :
    forwardBackwardMixedErrorStep Sx Sr ρ b a₁ a₂ lam dt dx dr rm E l m =
      let mux := meshRatioX Sx dt dx
      let mur := meshRatioR Sr dt dr
      let ar := vasicekDrift a₁ a₂ rm
      ((1 - mux - mur - ρ * Real.sqrt mux * Real.sqrt mur) * E l m +
        mux * (1 / 2 + dx / (2 * Sx ^ 2) * (rm - b - Sx ^ 2 / 2)) * E (l + 1) m +
        mux * (1 / 2 + ρ * Real.sqrt (mur / mux) - dx / (2 * Sx ^ 2) * (rm - b - Sx ^ 2 / 2)) *
          E (l - 1) m +
        mur * (1 / 2 + ρ * Real.sqrt (mux / mur) + ar / (2 * Sr ^ 2) * dr) * E l (m + 1) +
        mur * (1 / 2 - ar / (2 * Sr ^ 2) * dr) * E l (m - 1) +
        (-ρ * Real.sqrt mux * Real.sqrt mur) * E (l - 1) (m + 1)) /
        (1 + dt * (rm + lam)) :=
  rfl

/-- Difference of two `forwardBackwardMixedSchemeStep` iterates satisfies
`forwardBackwardMixedErrorStep`. -/
theorem forwardBackwardMixedSchemeStep_sub_eq_step
    (Sx Sr ρ b a₁ a₂ lam delta dt dx dr xl rm Phi : ℝ)
    (U V : ℤ → ℤ → ℝ) (l m : ℤ) :
    forwardBackwardMixedSchemeStep Sx Sr ρ b a₁ a₂ lam delta dt dx dr xl rm Phi U l m -
      forwardBackwardMixedSchemeStep Sx Sr ρ b a₁ a₂ lam delta dt dx dr xl rm Phi V l m =
      forwardBackwardMixedErrorStep Sx Sr ρ b a₁ a₂ lam dt dx dr rm
        (fun i j ↦ U i j - V i j) l m := by
  rw [forwardBackwardMixedSchemeStep_def, forwardBackwardMixedSchemeStep_def,
    forwardBackwardMixedErrorStep_def]
  dsimp only
  rw [← sub_div]
  congr 1
  ring

/-- Exact algebraic equivalence between the discrete PDE with forward-backward mixed differences
and the explicit update `forwardBackwardMixedSchemeStep`. -/
theorem forwardBackwardMixedPDE_iff_step
    {Sx Sr dt dx dr rm lam : ℝ} (hSx : 0 < Sx) (hSr : 0 < Sr)
    (hdt : 0 < dt) (hdx : 0 < dx) (hdr : 0 < dr) (hden : 1 + dt * (rm + lam) ≠ 0)
    (ρ b a₁ a₂ delta xl Phi Uprev : ℝ) (U : ℤ → ℤ → ℝ) (l m : ℤ) :
    timeBackwardDiff Uprev (U l m) dt +
      (1 / 2) * (Sx ^ 2 * spaceCentralSecondDiff U dx l m +
        2 * ρ * Sx * Sr * mixedForwardBackwardDiff U dx dr l m +
        Sr ^ 2 * rateCentralSecondDiff U dr l m) +
      (rm - b - Sx ^ 2 / 2) * spaceCentralFirstDiff U dx l m +
      vasicekDrift a₁ a₂ rm * rateCentralFirstDiff U dr l m -
      (rm + lam) * Uprev +
      lam * min (delta * Real.exp xl) Phi = 0 ↔
    Uprev = forwardBackwardMixedSchemeStep Sx Sr ρ b a₁ a₂ lam delta dt dx dr xl rm Phi U l m := by
  have hsqrt := sqrt_meshRatioX_mul_sqrt_meshRatioR hSx.le hSr.le hdt.le hdx hdr
  have hsqrt_rx := sqrt_meshRatioR_div_meshRatioX hSx hSr.le hdt hdx hdr
  have hsqrt_xr := sqrt_meshRatioX_div_meshRatioR hSx.le hSr hdt hdx hdr
  rw [timeBackwardDiff_def, spaceCentralSecondDiff_def, mixedForwardBackwardDiff_def,
    rateCentralSecondDiff_def, spaceCentralFirstDiff_def, rateCentralFirstDiff_def,
    forwardBackwardMixedSchemeStep_def]
  dsimp only
  rw [hsqrt_rx, hsqrt_xr, mul_assoc ρ, mul_assoc (-ρ), hsqrt, meshRatioX_def, meshRatioR_def]
  generalize U l m = u00, U (l + 1) m = up0, U (l - 1) m = um0,
    U l (m + 1) = u0p, U l (m - 1) = u0m, U (l - 1) (m + 1) = ump,
    vasicekDrift a₁ a₂ rm = ar, min (delta * Real.exp xl) Phi = rec
  refine schemePDE_iff_of_poly hSx hSr hdt hdx hdr hden ?_
  field_simp [hSx.ne', hSr.ne', hdt.ne', hdx.ne', hdr.ne', hden]
  ring

/-- Stability condition for the forward-backward mixed explicit finite difference scheme
($-1/2 < \rho < 0$). -/
def ForwardBackwardStabilityCond (Sx Sr ρ b a₁ a₂ dt dx dr rm : ℝ) : Prop :=
  meshRatioX Sx dt dx + meshRatioR Sr dt dr +
      ρ * Real.sqrt (meshRatioX Sx dt dx) * Real.sqrt (meshRatioR Sr dt dr) ≤ 1 ∧
    1 / 2 > -ρ * Real.sqrt (meshRatioR Sr dt dr / meshRatioX Sx dt dx) ∧
    dx / (2 * Sx ^ 2) * |rm - b - Sx ^ 2 / 2| <
      1 / 2 + ρ * Real.sqrt (meshRatioR Sr dt dr / meshRatioX Sx dt dx) ∧
    1 / 2 > -ρ * Real.sqrt (meshRatioX Sx dt dx / meshRatioR Sr dt dr) ∧
    dr / (2 * Sr ^ 2) * |vasicekDrift a₁ a₂ rm| <
      1 / 2 + ρ * Real.sqrt (meshRatioX Sx dt dx / meshRatioR Sr dt dr)

/-- Unfolding lemma for `ForwardBackwardStabilityCond`. -/
theorem forwardBackwardStabilityCond_def (Sx Sr ρ b a₁ a₂ dt dx dr rm : ℝ) :
    ForwardBackwardStabilityCond Sx Sr ρ b a₁ a₂ dt dx dr rm ↔
      meshRatioX Sx dt dx + meshRatioR Sr dt dr +
          ρ * Real.sqrt (meshRatioX Sx dt dx) * Real.sqrt (meshRatioR Sr dt dr) ≤ 1 ∧
        1 / 2 > -ρ * Real.sqrt (meshRatioR Sr dt dr / meshRatioX Sx dt dx) ∧
        dx / (2 * Sx ^ 2) * |rm - b - Sx ^ 2 / 2| <
          1 / 2 + ρ * Real.sqrt (meshRatioR Sr dt dr / meshRatioX Sx dt dx) ∧
        1 / 2 > -ρ * Real.sqrt (meshRatioX Sx dt dx / meshRatioR Sr dt dr) ∧
        dr / (2 * Sr ^ 2) * |vasicekDrift a₁ a₂ rm| <
          1 / 2 + ρ * Real.sqrt (meshRatioX Sx dt dx / meshRatioR Sr dt dr) :=
  Iff.rfl

/-- Algebraic completion-of-squares identity $\mu_x + \mu_r + \rho\sqrt{\mu_x}\sqrt{\mu_r} =
(\sqrt{\mu_x} - \sqrt{\mu_r})^2 + (2 + \rho)\sqrt{\mu_x}\sqrt{\mu_r}$ for $\mu_x, \mu_r \ge 0$. -/
theorem forwardBackward_cfl_identity {mux mur : ℝ} (hmux : 0 ≤ mux) (hmur : 0 ≤ mur) (ρ : ℝ) :
    mux + mur + ρ * Real.sqrt mux * Real.sqrt mur =
      (Real.sqrt mux - Real.sqrt mur) ^ 2 + (2 + ρ) * Real.sqrt mux * Real.sqrt mur := by
  calc
    mux + mur + ρ * Real.sqrt mux * Real.sqrt mur =
        Real.sqrt mux ^ 2 + Real.sqrt mur ^ 2 + ρ * Real.sqrt mux * Real.sqrt mur := by
      rw [Real.sq_sqrt hmux, Real.sq_sqrt hmur]
    _ = (Real.sqrt mux - Real.sqrt mur) ^ 2 + (2 + ρ) * Real.sqrt mux * Real.sqrt mur := by
      ring

/-- Derivation of the standard drift Peclet bounds from `ForwardBackwardStabilityCond` when
$\rho \le 0$. -/
theorem forwardBackward_implies_drift_bounds {Sx Sr ρ b a₁ a₂ dt dx dr rm : ℝ}
    (hρ : ρ ≤ 0) (hstab : ForwardBackwardStabilityCond Sx Sr ρ b a₁ a₂ dt dx dr rm) :
    dx / (2 * Sx ^ 2) * |rm - b - Sx ^ 2 / 2| < 1 / 2 ∧
      dr / (2 * Sr ^ 2) * |vasicekDrift a₁ a₂ rm| < 1 / 2 := by
  obtain ⟨_, _, hdx_bd, _, hdr_bd⟩ := hstab
  have h1 : ρ * Real.sqrt (meshRatioR Sr dt dr / meshRatioX Sx dt dx) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hρ (Real.sqrt_nonneg _)
  have h2 : ρ * Real.sqrt (meshRatioX Sx dt dx / meshRatioR Sr dt dr) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hρ (Real.sqrt_nonneg _)
  exact ⟨by linarith, by linarith⟩

/-- Compatibility window $-2\rho < \sqrt{\mu_r / \mu_x} < -1 / (2\rho)$ and correlation range
$-1 / 2 < \rho < 0$ implied by `ForwardBackwardStabilityCond` when $\rho < 0$. -/
theorem forwardBackward_ratio_compatibility {Sx Sr ρ b a₁ a₂ dt dx dr rm : ℝ}
    (hρ : ρ < 0) (hSx : Sx ≠ 0) (hSr : Sr ≠ 0) (hdt : 0 < dt) (hdx : dx ≠ 0) (hdr : dr ≠ 0)
    (hstab : ForwardBackwardStabilityCond Sx Sr ρ b a₁ a₂ dt dx dr rm) :
    -2 * ρ < Real.sqrt (meshRatioR Sr dt dr / meshRatioX Sx dt dx) ∧
      Real.sqrt (meshRatioR Sr dt dr / meshRatioX Sx dt dx) < -1 / (2 * ρ) ∧
      -1 / 2 < ρ ∧ ρ < 0 := by
  obtain ⟨_, h1, _, h2, _⟩ := hstab
  have hmux_pos : 0 < meshRatioX Sx dt dx := meshRatioX_pos hSx hdt hdx
  have hmur_pos : 0 < meshRatioR Sr dt dr := meshRatioR_pos hSr hdt hdr
  set q := Real.sqrt (meshRatioR Sr dt dr / meshRatioX Sx dt dx)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (div_pos hmur_pos hmux_pos)
  have hq_inv : Real.sqrt (meshRatioX Sx dt dx / meshRatioR Sr dt dr) = q⁻¹ := by
    dsimp only [q]
    rw [← Real.sqrt_inv, inv_div]
  rw [hq_inv] at h2
  have hσ : 0 < -ρ := neg_pos.mpr hρ
  have hq_upper : q < -1 / (2 * ρ) := by
    have heq : -1 / (2 * ρ) = 1 / (2 * (-ρ)) := by ring
    rw [heq, lt_div_iff₀ (by linarith)]
    linarith
  have hq_lower : -2 * ρ < q := by
    have hmul : -ρ * q⁻¹ * q < 1 / 2 * q := mul_lt_mul_of_pos_right h2 hq_pos
    have hq_ne : q ≠ 0 := hq_pos.ne'
    have hcancel : -ρ * q⁻¹ * q = -ρ := by field_simp [hq_ne]
    linarith
  have h2σ_lt : 2 * (-ρ) < 1 / (2 * (-ρ)) := by
    have heq : -1 / (2 * ρ) = 1 / (2 * (-ρ)) := by ring
    linarith
  have hsq_lt : (2 * (-ρ)) ^ 2 < 1 := by
    have := (lt_div_iff₀ (by linarith : 0 < 2 * (-ρ))).mp h2σ_lt
    linarith
  exact ⟨hq_lower, hq_upper, by nlinarith, hρ⟩

/-- **Theorem 3.3 (One-step stability of the forward-backward mixed scheme)**:
when $\rho \le 0$, $r_m + \lambda \ge 0$, and `ForwardBackwardStabilityCond` holds, all six
stencil weights are nonnegative and sum to $1$, yielding
$|E_{l,m}^{n-1}| \le \varepsilon / (1 + \Delta t(r_m + \lambda)) \le \varepsilon$. -/
theorem theorem_3_3_forward_backward_mixed_stability
    {Sx Sr dt dx dr rm lam ε : ℝ} (hSx : Sx ≠ 0) (hSr : Sr ≠ 0)
    (hdt : 0 < dt) (hdx : 0 < dx) (hdr : 0 < dr) (hdisc : 0 ≤ rm + lam)
    {ρ b a₁ a₂ : ℝ} (hρ : ρ ≤ 0)
    (hstab : ForwardBackwardStabilityCond Sx Sr ρ b a₁ a₂ dt dx dr rm)
    {E : ℤ → ℤ → ℝ} (hε : 0 ≤ ε) (hE : ∀ l' m', |E l' m'| ≤ ε) (l m : ℤ) :
    |forwardBackwardMixedErrorStep Sx Sr ρ b a₁ a₂ lam dt dx dr rm E l m| ≤
      ε / (1 + dt * (rm + lam)) ∧
    |forwardBackwardMixedErrorStep Sx Sr ρ b a₁ a₂ lam dt dx dr rm E l m| ≤ ε := by
  obtain ⟨hcfl, _, hdx_bd, _, hdr_bd⟩ := hstab
  have hden_pos : 0 < 1 + dt * (rm + lam) := by nlinarith
  have hstep_bd : |forwardBackwardMixedErrorStep Sx Sr ρ b a₁ a₂ lam dt dx dr rm E l m| ≤
      ε / (1 + dt * (rm + lam)) := by
    rw [forwardBackwardMixedErrorStep_def]
    dsimp only
    set mux := meshRatioX Sx dt dx
    set mur := meshRatioR Sr dt dr
    set cx := dx / (2 * Sx ^ 2) * (rm - b - Sx ^ 2 / 2)
    set cr := vasicekDrift a₁ a₂ rm / (2 * Sr ^ 2) * dr
    set qrx := Real.sqrt (mur / mux)
    set qxr := Real.sqrt (mux / mur)
    have hmux_pos : 0 < mux := meshRatioX_pos hSx hdt hdx.ne'
    have hmur_pos : 0 < mur := meshRatioR_pos hSr hdt hdr.ne'
    have habs_cx : |cx| < 1 / 2 + ρ * qrx := by
      have heq : |cx| = dx / (2 * Sx ^ 2) * |rm - b - Sx ^ 2 / 2| := abs_space_peclet hSx hdx
      linarith [hdx_bd, heq]
    have habs_cr : |cr| < 1 / 2 + ρ * qxr := by
      have heq : |cr| = dr / (2 * Sr ^ 2) * |vasicekDrift a₁ a₂ rm| := abs_rate_peclet hSr hdr
      linarith [hdr_bd, heq]
    have hqrx_nonpos : ρ * qrx ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hρ (Real.sqrt_nonneg _)
    have hqxr_nonpos : ρ * qxr ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hρ (Real.sqrt_nonneg _)
    rw [abs_div, abs_of_pos hden_pos]
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    have hcx1 : 0 ≤ 1 / 2 + cx := by linarith [(abs_lt.mp habs_cx).1]
    have hcx2 : 0 ≤ 1 / 2 + ρ * qrx - cx := by linarith [(abs_lt.mp habs_cx).2]
    have hcr1 : 0 ≤ 1 / 2 + ρ * qxr + cr := by linarith [(abs_lt.mp habs_cr).1]
    have hcr2 : 0 ≤ 1 / 2 - cr := by linarith [(abs_lt.mp habs_cr).2]
    have hsum := abs_weighted_sum6_le
      (by linarith : 0 ≤ 1 - mux - mur - ρ * Real.sqrt mux * Real.sqrt mur)
      (mul_nonneg hmux_pos.le hcx1)
      (mul_nonneg hmux_pos.le hcx2)
      (mul_nonneg hmur_pos.le hcr1)
      (mul_nonneg hmur_pos.le hcr2)
      (mul_nonneg (mul_nonneg (neg_nonneg.mpr hρ) (Real.sqrt_nonneg mux)) (Real.sqrt_nonneg mur))
      (hE l m) (hE (l + 1) m) (hE (l - 1) m)
      (hE l (m + 1)) (hE l (m - 1)) (hE (l - 1) (m + 1))
    have hq1 : mux * qrx = Real.sqrt mux * Real.sqrt mur :=
      mul_sqrt_div_eq_sqrt_mul_sqrt hmux_pos.le hmur_pos.le
    have hq2 : mur * qxr = Real.sqrt mur * Real.sqrt mux :=
      mul_sqrt_div_eq_sqrt_mul_sqrt hmur_pos.le hmux_pos.le
    have hcoeff : ((1 - mux - mur - ρ * Real.sqrt mux * Real.sqrt mur) +
        mux * (1 / 2 + cx) +
        mux * (1 / 2 + ρ * qrx - cx) +
        mur * (1 / 2 + ρ * qxr + cr) +
        mur * (1 / 2 - cr) +
        (-ρ * Real.sqrt mux * Real.sqrt mur)) * ε = ε := by
      calc
        _ = (1 - mux - mur - ρ * Real.sqrt mux * Real.sqrt mur +
              mux * (1 / 2 + cx) +
              mux * (1 / 2 - cx) + ρ * (mux * qrx) +
              mur * (1 / 2 + cr) + ρ * (mur * qxr) +
              mur * (1 / 2 - cr) +
              (-ρ * Real.sqrt mux * Real.sqrt mur)) * ε := by ring
        _ = (1 - mux - mur - ρ * Real.sqrt mux * Real.sqrt mur +
              mux * (1 / 2 + cx) +
              mux * (1 / 2 - cx) + ρ * (Real.sqrt mux * Real.sqrt mur) +
              mur * (1 / 2 + cr) + ρ * (Real.sqrt mur * Real.sqrt mux) +
              mur * (1 / 2 - cr) +
              (-ρ * Real.sqrt mux * Real.sqrt mur)) * ε := by rw [hq1, hq2]
        _ = ε := by ring
    linarith
  have hden_ge : 1 ≤ 1 + dt * (rm + lam) := by nlinarith
  exact ⟨hstep_bd, hstep_bd.trans (div_le_self hε hden_ge)⟩

/-- Multi-step discrete $L^\infty$ stability for the forward-backward mixed scheme: if
$\rho \le 0$, $r_m + \lambda \ge c \ge 0$, and `ForwardBackwardStabilityCond` holds at every
short-rate grid node $r_m$, then after $k$ backward steps from terminal error
$|U^0_{l,m}| \le \varepsilon$, the error satisfies
$|U^k_{l,m}| \le \varepsilon / (1 + c\,\Delta t)^k \le \varepsilon$. -/
theorem theorem_3_3_multistep_stability
    {Sx Sr dt dx dr lam c ε : ℝ} (hSx : Sx ≠ 0) (hSr : Sr ≠ 0)
    (hdt : 0 < dt) (hdx : 0 < dx) (hdr : 0 < dr) (hc : 0 ≤ c)
    {ρ b a₁ a₂ : ℝ} (hρ : ρ ≤ 0) {r : ℤ → ℝ}
    (hdisc : ∀ m, c ≤ r m + lam)
    (hstab : ∀ m, ForwardBackwardStabilityCond Sx Sr ρ b a₁ a₂ dt dx dr (r m))
    {U : ℕ → ℤ → ℤ → ℝ}
    (hstep : ∀ k l m,
      U (k + 1) l m =
        forwardBackwardMixedErrorStep Sx Sr ρ b a₁ a₂ lam dt dx dr (r m) (U k) l m)
    (hε : 0 ≤ ε) (hinit : ∀ l m, |U 0 l m| ≤ ε) :
    ∀ k l m, |U k l m| ≤ ε / (1 + c * dt) ^ k ∧ |U k l m| ≤ ε :=
  multistep_damped_bound hdt hc hε hdisc hinit fun k l m δ hδ hUk ↦ by
    rw [hstep k l m]
    have hrm := le_trans hc (hdisc m)
    exact (theorem_3_3_forward_backward_mixed_stability
      hSx hSr hdt hdx hdr hrm hρ (hstab m) hδ hUk l m).1

end Papers.arxiv_1709_06517
