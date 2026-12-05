module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramakrishna Tipireddy, Panos Stinis,
   Alexandre Tartakovsky, "Stochastic basis adaptation and spatial domain decomposition for PDEs
   with random coefficients", arXiv:1709.02488v1, https://arxiv.org/abs/1709.02488. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticPDE.OneDimHomogenization
public import Papers.arxiv_1709_02488.ChaosExpansion

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Nonlinear Richards Equation (van Genuchten–Mualem Model)

This module formalizes under standard Lean axioms the pressure-based one-dimensional nonlinear
Richards boundary-value problem from Subsection 5.2 of Tipireddy, Stinis, and Tartakovsky,
*Stochastic basis adaptation and spatial domain decomposition for PDEs with random coefficients*
(`arXiv:1709.02488v1`):

1. **van Genuchten–Mualem constitutive model (`vanGenuchtenM`, `vanGenuchtenSe`,
   `vanGenuchtenTheta`, `vanGenuchtenRelPerm`, `vanGenuchtenK`,
   `vanGenuchtenK_logNormalKLField_pos`)**: shape exponent $m = 1 - 1/n$, effective saturation
   $S_e(\psi) = (1 + (\alpha_{vg}|\psi|)^n)^{-m}$, water content
   $\theta(\psi) = \theta_r + (\theta_s - \theta_r)S_e(\psi)$, relative permeability
   $k_r(\psi) = \sqrt{S_e(\psi)}\,[1 - (1 - S_e(\psi)^{1/m})^m]^2$, range bounds, continuity,
   strict monotonicity on $\psi \le 0$, and differentiability on $(-\infty, 0)$.
2. **Kirchhoff transform, flux conservation, and harmonic averaging
   (`IsClassicalNonlinearRichardsSol`, `vgKirchhoff`, `isClassicalNonlinearRichardsSol_flux_const`,
   `isClassicalNonlinearRichardsSol_flux_eq_harmonicAverage`)**: constant total Darcy flux equal to
   the harmonic average of $K(z, \psi(z))$ times $(\psi_t - \psi_b)/L + 1$.
3. **Comparison principle, uniqueness, and Dirichlet-to-Neumann flux monotonicity
   (`nonlinearRichards_comparison_Icc`, `eqOn_of_isClassicalNonlinearRichardsSol`,
   `nonlinearRichards_flux_mono_right`)**: maximum-principle comparison on $[0, L]$, uniqueness of
   unsaturated classical solutions, and monotonicity of conserved flux in $\psi_t$.
4. **Classical $C^1$ existence and Pan–Wierenga instantiation
   (`exists_isClassicalNonlinearRichardsSol_const`, `exists_panWierenga_nonlinearRichardsSol`)**:
   quadrature shooting and inverse-ODE existence/uniqueness on $[0, 10]$ for $K_s = 0.5458$,
   $\alpha_{vg} = 0.0104$, $n = 1.3954$, $\psi(0) = 0$, and $\psi(10) = -0.35$.

## Main declarations

* `Papers.arxiv_1709_02488.vanGenuchtenM`, `Papers.arxiv_1709_02488.vanGenuchtenSe`,
  `Papers.arxiv_1709_02488.vanGenuchtenTheta`, `Papers.arxiv_1709_02488.vanGenuchtenRelPerm`,
  `Papers.arxiv_1709_02488.vanGenuchtenK`,
  `Papers.arxiv_1709_02488.vanGenuchtenTheta_sub_div_eq_se`,
  `Papers.arxiv_1709_02488.theta_r_lt_vanGenuchtenTheta`,
  `Papers.arxiv_1709_02488.vanGenuchtenTheta_le_theta_s`,
  `Papers.arxiv_1709_02488.vanGenuchtenRelPerm_pos`,
  `Papers.arxiv_1709_02488.vanGenuchtenRelPerm_le_one`,
  `Papers.arxiv_1709_02488.continuous_vanGenuchtenRelPerm`,
  `Papers.arxiv_1709_02488.vanGenuchtenRelPerm_strictMonoOn_Iic`,
  `Papers.arxiv_1709_02488.differentiableOn_vanGenuchtenRelPerm_Iio`,
  `Papers.arxiv_1709_02488.vanGenuchtenK_logNormalKLField_pos`,
  `Papers.arxiv_1709_02488.IsClassicalNonlinearRichardsSol`,
  `Papers.arxiv_1709_02488.isClassicalNonlinearRichardsSol_iff`,
  `Papers.arxiv_1709_02488.vgKirchhoff`,
  `Papers.arxiv_1709_02488.isClassicalNonlinearRichardsSol_flux_const`,
  `Papers.arxiv_1709_02488.isClassicalNonlinearRichardsSol_flux_eq_harmonicAverage`,
  `Papers.arxiv_1709_02488.nonlinearRichards_comparison_Icc`,
  `Papers.arxiv_1709_02488.eqOn_of_isClassicalNonlinearRichardsSol`,
  `Papers.arxiv_1709_02488.nonlinearRichards_flux_mono_right`,
  `Papers.arxiv_1709_02488.exists_isClassicalNonlinearRichardsSol_const`,
  `Papers.arxiv_1709_02488.exists_panWierenga_nonlinearRichardsSol`.

## Source correspondence

Corresponds to `JUQ_StochDD_revision_final.tex` (`arXiv:1709.02488v1`), lines 517–550:
Subsection 5.2, Eqs. (48)–(51).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Real Set TopologicalSpace intervalIntegral Filter

namespace Papers.arxiv_1709_02488

private lemma eq_of_continuousOn_Icc_hasDerivAt_zero {J : ℝ → ℝ} {a b x y : ℝ}
    (hcont : ContinuousOn J (Icc a b)) (hderiv : ∀ z ∈ Ioo a b, HasDerivAt J 0 z)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : J x = J y := by
  wlog hxy : x ≤ y generalizing x y
  · exact (this hy hx (le_of_not_ge hxy)).symm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
    (hcont.mono (Icc_subset_Icc hx.1 hy.2))
    (fun z hz ↦ hderiv z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩)
    intervalIntegrable_const
  simpa [sub_eq_zero, eq_comm] using hftc

/-- van Genuchten shape exponent `m = 1 - 1 / n`. -/
def vanGenuchtenM (n : ℝ) : ℝ := 1 - 1 / n

/-- Definitional expansion of `vanGenuchtenM`. -/
theorem vanGenuchtenM_def (n : ℝ) : vanGenuchtenM n = 1 - 1 / n := by rfl

/-- Positivity `0 < m` for `1 < n`. -/
theorem vanGenuchtenM_pos {n : ℝ} (hn : 1 < n) : 0 < vanGenuchtenM n := by
  rw [vanGenuchtenM, sub_pos, div_lt_one (by linarith)]; exact hn

/-- Upper bound `m < 1` for `0 < n`. -/
theorem vanGenuchtenM_lt_one {n : ℝ} (hn : 0 < n) : vanGenuchtenM n < 1 := by
  rw [vanGenuchtenM, sub_lt_self_iff]; positivity

/-- van Genuchten effective water saturation `S_e(ψ) = (1 + (α_vg |ψ|)^n)^{-m}`. -/
def vanGenuchtenSe (alpha_vg n psi : ℝ) : ℝ :=
  (1 + (alpha_vg * |psi|) ^ n) ^ (-vanGenuchtenM n)

/-- Definitional expansion of `vanGenuchtenSe`. -/
theorem vanGenuchtenSe_def (alpha_vg n psi : ℝ) :
    vanGenuchtenSe alpha_vg n psi = (1 + (alpha_vg * |psi|) ^ n) ^ (-vanGenuchtenM n) := by rfl

/-- Volumetric water content `θ(ψ) = θ_r + (θ_s - θ_r) S_e(ψ)`. -/
def vanGenuchtenTheta (theta_r theta_s alpha_vg n psi : ℝ) : ℝ :=
  theta_r + (theta_s - theta_r) * vanGenuchtenSe alpha_vg n psi

/-- Definitional expansion of `vanGenuchtenTheta`. -/
theorem vanGenuchtenTheta_def (theta_r theta_s alpha_vg n psi : ℝ) :
    vanGenuchtenTheta theta_r theta_s alpha_vg n psi =
      theta_r + (theta_s - theta_r) * vanGenuchtenSe alpha_vg n psi := by rfl

/-- van Genuchten–Mualem relative hydraulic conductivity
`k_r(ψ) = √(S_e(ψ)) * (1 - (1 - S_e(ψ)^{1/m})^m)^2`. -/
def vanGenuchtenRelPerm (alpha_vg n psi : ℝ) : ℝ :=
  Real.sqrt (vanGenuchtenSe alpha_vg n psi) *
    (1 - (1 - (vanGenuchtenSe alpha_vg n psi) ^ (1 / vanGenuchtenM n)) ^ vanGenuchtenM n) ^ 2

/-- Unsaturated hydraulic conductivity `K(ψ) = K_s * k_r(ψ)`. -/
def vanGenuchtenK (K_s alpha_vg n psi : ℝ) : ℝ := K_s * vanGenuchtenRelPerm alpha_vg n psi

/-- At saturation (`ψ = 0`), `S_e(0) = 1` for `0 < n`. -/
theorem vanGenuchtenSe_zero (alpha_vg : ℝ) {n : ℝ} (hn : 0 < n) :
    vanGenuchtenSe alpha_vg n 0 = 1 := by
  simp [vanGenuchtenSe, abs_zero, mul_zero, Real.zero_rpow hn.ne']

/-- Strict positivity `0 < S_e(ψ)` for `0 ≤ α_vg`. -/
theorem vanGenuchtenSe_pos {alpha_vg n : ℝ} (ha : 0 ≤ alpha_vg) (psi : ℝ) :
    0 < vanGenuchtenSe alpha_vg n psi := by
  rw [vanGenuchtenSe]
  exact Real.rpow_pos_of_pos (by linarith [Real.rpow_nonneg (mul_nonneg ha (abs_nonneg psi)) n]) _

/-- Saturation bound `S_e(ψ) ≤ 1` for `0 ≤ α_vg` and `1 < n`. -/
theorem vanGenuchtenSe_le_one {alpha_vg n : ℝ} (ha : 0 ≤ alpha_vg) (hn : 1 < n) (psi : ℝ) :
    vanGenuchtenSe alpha_vg n psi ≤ 1 := by
  have hx : 0 ≤ (alpha_vg * |psi|) ^ n := Real.rpow_nonneg (mul_nonneg ha (abs_nonneg psi)) n
  rw [vanGenuchtenSe, Real.rpow_neg (by linarith)]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (vanGenuchtenM_pos hn).le)

/-- Strict unsaturated inequality `S_e(ψ) < 1` whenever `0 < α_vg`, `1 < n`, and `ψ ≠ 0`. -/
theorem vanGenuchtenSe_lt_one_of_ne_zero {alpha_vg n : ℝ} (ha : 0 < alpha_vg) (hn : 1 < n)
    {psi : ℝ} (hpsi : psi ≠ 0) : vanGenuchtenSe alpha_vg n psi < 1 := by
  have hx : 0 < (alpha_vg * |psi|) ^ n := Real.rpow_pos_of_pos (mul_pos ha (abs_pos.mpr hpsi)) n
  rw [vanGenuchtenSe, Real.rpow_neg (by linarith)]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (vanGenuchtenM_pos hn))

/-- Normalized water content `(θ(ψ) - θ_r) / (θ_s - θ_r)` equals `S_e(ψ)` when `θ_s ≠ θ_r`. -/
theorem vanGenuchtenTheta_sub_div_eq_se {theta_r theta_s alpha_vg n : ℝ}
    (htsr : theta_s ≠ theta_r) (psi : ℝ) :
    (vanGenuchtenTheta theta_r theta_s alpha_vg n psi - theta_r) / (theta_s - theta_r) =
      vanGenuchtenSe alpha_vg n psi := by
  rw [vanGenuchtenTheta_def, add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_ne_zero.mpr htsr)]

/-- At saturation (`ψ = 0`), `θ(0) = θ_s` for `0 < n`. -/
theorem vanGenuchtenTheta_zero (theta_r theta_s alpha_vg : ℝ) {n : ℝ} (hn : 0 < n) :
    vanGenuchtenTheta theta_r theta_s alpha_vg n 0 = theta_s := by
  rw [vanGenuchtenTheta_def, vanGenuchtenSe_zero alpha_vg hn, mul_one, add_sub_cancel]

/-- Strict lower water-content bound `θ_r < θ(ψ)` for `θ_r < θ_s` and `0 ≤ α_vg`. -/
theorem theta_r_lt_vanGenuchtenTheta {theta_r theta_s alpha_vg n : ℝ}
    (htr : theta_r < theta_s) (ha : 0 ≤ alpha_vg) (psi : ℝ) :
    theta_r < vanGenuchtenTheta theta_r theta_s alpha_vg n psi := by
  rw [vanGenuchtenTheta_def]
  linarith [mul_pos (sub_pos.mpr htr) (vanGenuchtenSe_pos (n := n) ha psi)]

/-- Upper water-content bound `θ(ψ) ≤ θ_s` for `θ_r ≤ θ_s`, `0 ≤ α_vg`, and `1 < n`. -/
theorem vanGenuchtenTheta_le_theta_s {theta_r theta_s alpha_vg n : ℝ}
    (htr : theta_r ≤ theta_s) (ha : 0 ≤ alpha_vg) (hn : 1 < n) (psi : ℝ) :
    vanGenuchtenTheta theta_r theta_s alpha_vg n psi ≤ theta_s := by
  rw [vanGenuchtenTheta_def]
  linarith [mul_le_of_le_one_right (sub_nonneg.mpr htr) (vanGenuchtenSe_le_one ha hn psi)]

/-- Strict unsaturated water-content bound `θ(ψ) < θ_s` for `θ_r < θ_s`, `0 < α_vg`, `1 < n`,
and `ψ ≠ 0`. -/
theorem vanGenuchtenTheta_lt_theta_s_of_ne_zero {theta_r theta_s alpha_vg n : ℝ}
    (htr : theta_r < theta_s) (ha : 0 < alpha_vg) (hn : 1 < n) {psi : ℝ} (hpsi : psi ≠ 0) :
    vanGenuchtenTheta theta_r theta_s alpha_vg n psi < theta_s := by
  rw [vanGenuchtenTheta_def]
  linarith [mul_lt_of_lt_one_right (sub_pos.mpr htr) (vanGenuchtenSe_lt_one_of_ne_zero ha hn hpsi)]

/-- Simplified rational power representation of `vanGenuchtenRelPerm`. -/
theorem vanGenuchtenRelPerm_eq {alpha_vg n : ℝ} (ha : 0 ≤ alpha_vg) (hn : 1 < n) (psi : ℝ) :
    vanGenuchtenRelPerm alpha_vg n psi =
      Real.sqrt (vanGenuchtenSe alpha_vg n psi) *
        (1 - ((alpha_vg * |psi|) ^ n / (1 + (alpha_vg * |psi|) ^ n)) ^ vanGenuchtenM n) ^ 2 := by
  have hm_pos : 0 < vanGenuchtenM n := vanGenuchtenM_pos hn
  have h1x : 0 < 1 + (alpha_vg * |psi|) ^ n := by
    linarith [Real.rpow_nonneg (mul_nonneg ha (abs_nonneg psi)) n]
  have hpow : (vanGenuchtenSe alpha_vg n psi) ^ (1 / vanGenuchtenM n) =
      (1 + (alpha_vg * |psi|) ^ n)⁻¹ := by
    rw [vanGenuchtenSe, ← Real.rpow_mul h1x.le, neg_mul, mul_one_div_cancel hm_pos.ne',
      Real.rpow_neg_one]
  rw [vanGenuchtenRelPerm, hpow]
  have hsub : 1 - (1 + (alpha_vg * |psi|) ^ n)⁻¹ =
      (alpha_vg * |psi|) ^ n / (1 + (alpha_vg * |psi|) ^ n) := by field_simp [h1x.ne']; ring
  rw [hsub]

/-- At saturation (`ψ = 0`), `k_r(0) = 1` for `0 ≤ α_vg` and `1 < n`. -/
theorem vanGenuchtenRelPerm_zero {alpha_vg n : ℝ} (ha : 0 ≤ alpha_vg) (hn : 1 < n) :
    vanGenuchtenRelPerm alpha_vg n 0 = 1 := by
  rw [vanGenuchtenRelPerm_eq ha hn, vanGenuchtenSe_zero alpha_vg (by linarith), Real.sqrt_one,
    abs_zero, mul_zero, Real.zero_rpow (by linarith : n ≠ 0), zero_div,
    Real.zero_rpow (vanGenuchtenM_pos hn).ne']
  norm_num

/-- Strict positivity `0 < k_r(ψ)` for all `ψ : ℝ` when `0 ≤ α_vg` and `1 < n`. -/
theorem vanGenuchtenRelPerm_pos {alpha_vg n : ℝ} (ha : 0 ≤ alpha_vg) (hn : 1 < n) (psi : ℝ) :
    0 < vanGenuchtenRelPerm alpha_vg n psi := by
  rw [vanGenuchtenRelPerm_eq ha hn]
  have hx : 0 ≤ (alpha_vg * |psi|) ^ n := Real.rpow_nonneg (mul_nonneg ha (abs_nonneg psi)) n
  have hlt1 : (alpha_vg * |psi|) ^ n / (1 + (alpha_vg * |psi|) ^ n) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  exact mul_pos (Real.sqrt_pos.mpr (vanGenuchtenSe_pos ha psi))
    (sq_pos_of_pos (sub_pos.mpr (Real.rpow_lt_one (by positivity) hlt1 (vanGenuchtenM_pos hn))))

/-- Upper bound `k_r(ψ) ≤ 1` for `0 ≤ α_vg` and `1 < n`. -/
theorem vanGenuchtenRelPerm_le_one {alpha_vg n : ℝ} (ha : 0 ≤ alpha_vg) (hn : 1 < n) (psi : ℝ) :
    vanGenuchtenRelPerm alpha_vg n psi ≤ 1 := by
  rw [vanGenuchtenRelPerm_eq ha hn]
  have hm_pos : 0 < vanGenuchtenM n := vanGenuchtenM_pos hn
  have hx : 0 ≤ (alpha_vg * |psi|) ^ n := Real.rpow_nonneg (mul_nonneg ha (abs_nonneg psi)) n
  have hle1 : 0 ≤ ((alpha_vg * |psi|) ^ n / (1 + (alpha_vg * |psi|) ^ n)) ^ vanGenuchtenM n := by
    positivity
  have hle2 : ((alpha_vg * |psi|) ^ n / (1 + (alpha_vg * |psi|) ^ n)) ^ vanGenuchtenM n ≤ 1 :=
    Real.rpow_le_one (by positivity) (by rw [div_le_one (by linarith)]; linarith) hm_pos.le
  have hsq : (1 - ((alpha_vg * |psi|) ^ n / (1 + (alpha_vg * |psi|) ^ n)) ^ vanGenuchtenM n) ^ 2 ≤
      1 := by nlinarith
  have hrt : Real.sqrt (vanGenuchtenSe alpha_vg n psi) ≤ 1 := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt (vanGenuchtenSe_le_one ha hn psi)
  exact (mul_le_mul_of_nonneg_right hrt (sq_nonneg _)).trans (by nlinarith)

/-- Global continuity of `vanGenuchtenRelPerm alpha_vg n` on `ℝ` for `0 ≤ α_vg` and `1 < n`. -/
theorem continuous_vanGenuchtenRelPerm {alpha_vg n : ℝ} (ha : 0 ≤ alpha_vg) (hn : 1 < n) :
    Continuous (vanGenuchtenRelPerm alpha_vg n) := by
  have heq : vanGenuchtenRelPerm alpha_vg n = fun psi ↦
      Real.sqrt ((1 + (alpha_vg * |psi|) ^ n) ^ (-vanGenuchtenM n)) *
        (1 - ((alpha_vg * |psi|) ^ n / (1 + (alpha_vg * |psi|) ^ n)) ^ vanGenuchtenM n) ^ 2 := by
    ext psi; exact vanGenuchtenRelPerm_eq ha hn psi
  rw [heq]
  have h1 : Continuous (fun psi : ℝ ↦ (alpha_vg * |psi|) ^ n) :=
    (continuous_const.mul continuous_abs).rpow_const fun _ ↦ Or.inr (by linarith)
  have h1p : ∀ psi : ℝ, 1 + (alpha_vg * |psi|) ^ n ≠ 0 := fun psi ↦ by
    have : 0 ≤ (alpha_vg * |psi|) ^ n := Real.rpow_nonneg (mul_nonneg ha (abs_nonneg psi)) n
    linarith
  have h2 : Continuous (fun psi : ℝ ↦ (1 + (alpha_vg * |psi|) ^ n) ^ (-vanGenuchtenM n)) :=
    (continuous_const.add h1).rpow_const fun psi ↦ Or.inl (h1p psi)
  have h3 : Continuous (fun psi : ℝ ↦
      ((alpha_vg * |psi|) ^ n / (1 + (alpha_vg * |psi|) ^ n)) ^ vanGenuchtenM n) :=
    (h1.div (continuous_const.add h1) h1p).rpow_const fun _ ↦ Or.inr (vanGenuchtenM_pos hn).le
  exact (Real.continuous_sqrt.comp h2).mul ((continuous_const.sub h3).pow 2)

/-- **Strict Monotonicity of `k_r` in the Unsaturated Zone (`ψ ≤ 0`)**:
for `0 < α_vg` and `1 < n`, `ψ₁ < ψ₂ ≤ 0` implies `k_r(ψ₁) < k_r(ψ₂)`. -/
theorem vanGenuchtenRelPerm_strictMonoOn_Iic {alpha_vg n : ℝ} (ha : 0 < alpha_vg) (hn : 1 < n) :
    StrictMonoOn (vanGenuchtenRelPerm alpha_vg n) (Iic 0) := by
  intro p1 hp1 p2 hp2 hlt
  have habs : |p2| < |p1| := by rw [abs_of_nonpos hp1, abs_of_nonpos hp2]; linarith
  have hx : (alpha_vg * |p2|) ^ n < (alpha_vg * |p1|) ^ n :=
    Real.rpow_lt_rpow (mul_nonneg ha.le (abs_nonneg p2)) (mul_lt_mul_of_pos_left habs ha)
      (by linarith)
  have hm : 0 < vanGenuchtenM n := vanGenuchtenM_pos hn
  have h1x2 : 0 < 1 + (alpha_vg * |p2|) ^ n := by
    linarith [Real.rpow_nonneg (mul_nonneg ha.le (abs_nonneg p2)) n]
  have h1x1 : 0 < 1 + (alpha_vg * |p1|) ^ n := by linarith
  have hse : vanGenuchtenSe alpha_vg n p1 < vanGenuchtenSe alpha_vg n p2 := by
    rw [vanGenuchtenSe, vanGenuchtenSe, Real.rpow_neg h1x1.le, Real.rpow_neg h1x2.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos h1x2 _)
      (Real.rpow_lt_rpow h1x2.le (by linarith) hm)
  have hfrac : (alpha_vg * |p2|) ^ n / (1 + (alpha_vg * |p2|) ^ n) <
      (alpha_vg * |p1|) ^ n / (1 + (alpha_vg * |p1|) ^ n) := by
    rw [div_lt_div_iff₀ h1x2 h1x1]; nlinarith
  have hf_pow : ((alpha_vg * |p2|) ^ n / (1 + (alpha_vg * |p2|) ^ n)) ^ vanGenuchtenM n <
      ((alpha_vg * |p1|) ^ n / (1 + (alpha_vg * |p1|) ^ n)) ^ vanGenuchtenM n :=
    Real.rpow_lt_rpow (by positivity) hfrac hm
  have hf1_nn :
      0 ≤ 1 - ((alpha_vg * |p1|) ^ n / (1 + (alpha_vg * |p1|) ^ n)) ^ vanGenuchtenM n := by
    refine sub_nonneg.mpr (Real.rpow_le_one (by positivity) ?_ hm.le)
    rw [div_le_one h1x1]; linarith [Real.rpow_nonneg (mul_nonneg ha.le (abs_nonneg p1)) n]
  have hsq : (1 - ((alpha_vg * |p1|) ^ n / (1 + (alpha_vg * |p1|) ^ n)) ^ vanGenuchtenM n) ^ 2 <
      (1 - ((alpha_vg * |p2|) ^ n / (1 + (alpha_vg * |p2|) ^ n)) ^ vanGenuchtenM n) ^ 2 :=
    sq_lt_sq' (by linarith) (by linarith)
  rw [vanGenuchtenRelPerm_eq ha.le hn, vanGenuchtenRelPerm_eq ha.le hn]
  exact mul_lt_mul' (Real.sqrt_lt_sqrt (vanGenuchtenSe_pos ha.le p1).le hse).le hsq
    (sq_nonneg _) (Real.sqrt_pos.mpr (vanGenuchtenSe_pos ha.le p2))

private lemma vanGenuchtenRelPerm_of_neg {alpha_vg n t : ℝ} (ha : 0 ≤ alpha_vg) (hn : 1 < n)
    (ht : t < 0) :
    vanGenuchtenRelPerm alpha_vg n t =
      (1 + (alpha_vg * (-t)) ^ n) ^ (-vanGenuchtenM n / 2) *
        (1 - ((alpha_vg * (-t)) ^ n / (1 + (alpha_vg * (-t)) ^ n)) ^ vanGenuchtenM n) ^ 2 := by
  have h1x : 0 < 1 + (alpha_vg * (-t)) ^ n := by
    linarith [Real.rpow_nonneg (mul_nonneg ha (neg_pos.mpr ht).le) n]
  have hse : vanGenuchtenSe alpha_vg n t = (1 + (alpha_vg * (-t)) ^ n) ^ (-vanGenuchtenM n) := by
    rw [vanGenuchtenSe, abs_of_neg ht]
  have hsqrt : Real.sqrt (vanGenuchtenSe alpha_vg n t) =
      (1 + (alpha_vg * (-t)) ^ n) ^ (-vanGenuchtenM n / 2) := by
    rw [hse, Real.sqrt_eq_rpow, ← Real.rpow_mul h1x.le, mul_one_div, neg_div]
  rw [vanGenuchtenRelPerm_eq ha hn t, abs_of_neg ht, hsqrt]

/-- Differentiability of `vanGenuchtenRelPerm alpha_vg n` on the strictly unsaturated half-line
`(-∞, 0)` when `0 < α_vg` and `1 < n`. -/
theorem differentiableOn_vanGenuchtenRelPerm_Iio {alpha_vg n : ℝ} (ha : 0 < alpha_vg)
    (hn : 1 < n) : DifferentiableOn ℝ (vanGenuchtenRelPerm alpha_vg n) (Iio 0) := by
  intro psi hpsi
  have hneg : psi < 0 := hpsi
  refine DifferentiableWithinAt.congr_of_eventuallyEq ?_
    (Filter.eventuallyEq_of_mem (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hneg))
      fun t ht ↦ vanGenuchtenRelPerm_of_neg ha.le hn ht)
    (vanGenuchtenRelPerm_of_neg ha.le hn hneg)
  have hbase : DifferentiableAt ℝ (fun t : ℝ ↦ alpha_vg * (-t)) psi := by fun_prop
  have hrp1 : DifferentiableAt ℝ (fun t : ℝ ↦ (alpha_vg * (-t)) ^ n) psi :=
    hbase.rpow_const (Or.inl (mul_pos ha (neg_pos.mpr hneg)).ne')
  have h1x_pos : 0 < 1 + (alpha_vg * (-psi)) ^ n := by
    linarith [Real.rpow_nonneg (mul_nonneg ha.le (neg_pos.mpr hneg).le) n]
  have hrp2 : DifferentiableAt ℝ
      (fun t : ℝ ↦ (1 + (alpha_vg * (-t)) ^ n) ^ (-vanGenuchtenM n / 2)) psi :=
    (hrp1.const_add 1).rpow_const (Or.inl h1x_pos.ne')
  have hfrac_pos : 0 < (alpha_vg * (-psi)) ^ n / (1 + (alpha_vg * (-psi)) ^ n) :=
    div_pos (Real.rpow_pos_of_pos (mul_pos ha (neg_pos.mpr hneg)) _) h1x_pos
  have hrp3 : DifferentiableAt ℝ (fun t : ℝ ↦
      ((alpha_vg * (-t)) ^ n / (1 + (alpha_vg * (-t)) ^ n)) ^ vanGenuchtenM n) psi :=
    (hrp1.div (hrp1.const_add 1) h1x_pos.ne').rpow_const (Or.inl hfrac_pos.ne')
  exact (hrp2.mul ((hrp3.const_sub 1).pow 2)).differentiableWithinAt

/-- Pointwise strict positivity of the stochastic van Genuchten hydraulic conductivity
`K(z, ψ, ξ) = vanGenuchtenK (logNormalKLField g0 lam g z ξ) alpha_vg n psi` when `0 ≤ α_vg`
and `1 < n`. -/
theorem vanGenuchtenK_logNormalKLField_pos {d : ℕ} (g0 : ℝ → ℝ) (lam : Fin d → ℝ)
    (g : Fin d → ℝ → ℝ) {alpha_vg n : ℝ} (ha : 0 ≤ alpha_vg) (hn : 1 < n)
    (z psi : ℝ) (ξ : Fin d → ℝ) :
    0 < vanGenuchtenK (logNormalKLField g0 lam g z ξ) alpha_vg n psi :=
  mul_pos (logNormalKLField_pos g0 lam g z ξ) (vanGenuchtenRelPerm_pos ha hn psi)

/-- Classical solution predicate for the 1D nonlinear pressure-based Richards BVP on `[0, L]`:
`d/dz [ K_s(z) k_r(ψ) (dψ/dz + 1) ] = 0` on `(0, L)`, with Dirichlet boundary conditions
`ψ(0) = ψ_b` and `ψ(L) = ψ_t`. -/
structure IsClassicalNonlinearRichardsSol (K_s : ℝ → ℝ) (alpha_vg n L psi_b psi_t : ℝ)
    (psi : ℝ → ℝ) : Prop where
  /-- Bottom Dirichlet boundary condition `ψ(0) = ψ_b`. -/
  bottom_eq : psi 0 = psi_b
  /-- Top Dirichlet boundary condition `ψ(L) = ψ_t`. -/
  top_eq : psi L = psi_t
  /-- Derivative `ψ'` on `[0, L]` with continuous conserved total Darcy flux `K(z, ψ)(ψ' + 1)`. -/
  exists_deriv : ∃ psi' : ℝ → ℝ,
    (∀ z ∈ Icc 0 L, HasDerivWithinAt psi (psi' z) (Icc 0 L) z) ∧
    ContinuousOn (fun z ↦ vanGenuchtenK (K_s z) alpha_vg n (psi z) * (psi' z + 1)) (Icc 0 L) ∧
    (∀ z ∈ Ioo 0 L, HasDerivAt
      (fun w ↦ vanGenuchtenK (K_s w) alpha_vg n (psi w) * (psi' w + 1)) 0 z)

/-- Characterization of `IsClassicalNonlinearRichardsSol` in terms of its boundary and differential
conditions. -/
theorem isClassicalNonlinearRichardsSol_iff {K_s : ℝ → ℝ} {alpha_vg n L psi_b psi_t : ℝ}
    {psi : ℝ → ℝ} :
    IsClassicalNonlinearRichardsSol K_s alpha_vg n L psi_b psi_t psi ↔
      psi 0 = psi_b ∧ psi L = psi_t ∧
      ∃ psi' : ℝ → ℝ,
        (∀ z ∈ Icc 0 L, HasDerivWithinAt psi (psi' z) (Icc 0 L) z) ∧
        ContinuousOn (fun z ↦ vanGenuchtenK (K_s z) alpha_vg n (psi z) * (psi' z + 1)) (Icc 0 L) ∧
        (∀ z ∈ Ioo 0 L, HasDerivAt
          (fun w ↦ vanGenuchtenK (K_s w) alpha_vg n (psi w) * (psi' w + 1)) 0 z) :=
  ⟨fun h ↦ ⟨h.bottom_eq, h.top_eq, h.exists_deriv⟩, fun ⟨hb, ht, hd⟩ ↦ ⟨hb, ht, hd⟩⟩

/-- Kirchhoff transform `Φ(ψ) = ∫ s in 0..ψ, k_r(s)` for the van Genuchten–Mualem relative
permeability. -/
def vgKirchhoff (alpha_vg n psi : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..psi, vanGenuchtenRelPerm alpha_vg n s

/-- Fundamental theorem of calculus for `vgKirchhoff`: `Φ'(ψ) = k_r(ψ)`. -/
theorem hasDerivAt_vgKirchhoff {alpha_vg n : ℝ} (ha : 0 ≤ alpha_vg) (hn : 1 < n) (psi : ℝ) :
    HasDerivAt (vgKirchhoff alpha_vg n) (vanGenuchtenRelPerm alpha_vg n psi) psi :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_vanGenuchtenRelPerm ha hn).intervalIntegrable 0 psi)
    ((continuous_vanGenuchtenRelPerm ha hn).stronglyMeasurableAtFilter _ _)
    ((continuous_vanGenuchtenRelPerm ha hn).continuousAt)

/-- Strict monotonicity of `vgKirchhoff` on `ℝ` (since `k_r > 0` everywhere). -/
theorem strictMono_vgKirchhoff {alpha_vg n : ℝ} (ha : 0 ≤ alpha_vg) (hn : 1 < n) :
    StrictMono (vgKirchhoff alpha_vg n) := by
  refine strictMono_of_deriv_pos (fun psi ↦ ?_)
  rw [(hasDerivAt_vgKirchhoff ha hn psi).deriv]
  exact vanGenuchtenRelPerm_pos ha hn psi

/-- **Total Darcy Flux Conservation**: every `IsClassicalNonlinearRichardsSol` on `[0, L]` has a
constant total Darcy flux `K(z, ψ(z)) (ψ'(z) + 1) = c` on `[0, L]`. -/
theorem isClassicalNonlinearRichardsSol_flux_const {K_s : ℝ → ℝ}
    {alpha_vg n L psi_b psi_t : ℝ} {psi : ℝ → ℝ}
    (hsol : IsClassicalNonlinearRichardsSol K_s alpha_vg n L psi_b psi_t psi) :
    ∃ (c : ℝ) (psi' : ℝ → ℝ),
      (∀ z ∈ Icc 0 L, HasDerivWithinAt psi (psi' z) (Icc 0 L) z) ∧
      (∀ z ∈ Icc 0 L, vanGenuchtenK (K_s z) alpha_vg n (psi z) * (psi' z + 1) = c) := by
  obtain ⟨psi', hderiv, hcont, hode⟩ := hsol.exists_deriv
  refine ⟨vanGenuchtenK (K_s 0) alpha_vg n (psi 0) * (psi' 0 + 1), psi', hderiv, fun z hz ↦ ?_⟩
  rcases le_or_gt 0 L with hL | hL
  · exact eq_of_continuousOn_Icc_hasDerivAt_zero hcont hode hz ⟨le_rfl, hL⟩
  · exfalso; linarith [hz.1, hz.2]

/-- Harmonic-average formula for the conserved Darcy flux of a 1D nonlinear Richards solution. -/
theorem isClassicalNonlinearRichardsSol_flux_eq_harmonicAverage {K_s : ℝ → ℝ}
    {alpha_vg n L psi_b psi_t : ℝ} (hL : 0 < L) (ha : 0 ≤ alpha_vg) (hn : 1 < n)
    (hK_cont : ContinuousOn K_s (Icc 0 L)) (hK_pos : ∀ z ∈ Icc 0 L, 0 < K_s z) {psi : ℝ → ℝ}
    (hsol : IsClassicalNonlinearRichardsSol K_s alpha_vg n L psi_b psi_t psi) :
    ∃ (c : ℝ) (psi' : ℝ → ℝ),
      (∀ z ∈ Icc 0 L, HasDerivWithinAt psi (psi' z) (Icc 0 L) z) ∧
      (∀ z ∈ Icc 0 L, vanGenuchtenK (K_s z) alpha_vg n (psi z) * (psi' z + 1) = c) ∧
      c = TauCeti.PDE.harmonicAverageInterval
          (fun z ↦ vanGenuchtenK (K_s z) alpha_vg n (psi z)) 0 L *
        ((psi_t - psi_b) / L + 1) := by
  obtain ⟨c, psi', hderiv, hfl⟩ := isClassicalNonlinearRichardsSol_flux_const hsol
  refine ⟨c, psi', hderiv, hfl, ?_⟩
  have hcont_psi : ContinuousOn psi (Icc 0 L) := fun z hz ↦ (hderiv z hz).continuousWithinAt
  have hcont_K : ContinuousOn (fun z ↦ vanGenuchtenK (K_s z) alpha_vg n (psi z)) (Icc 0 L) :=
    hK_cont.mul ((continuous_vanGenuchtenRelPerm ha hn).comp_continuousOn hcont_psi)
  have hpos_K : ∀ z ∈ Icc 0 L, 0 < vanGenuchtenK (K_s z) alpha_vg n (psi z) := fun z hz ↦
    mul_pos (hK_pos z hz) (vanGenuchtenRelPerm_pos ha hn (psi z))
  have hpsi'_eq : ∀ z ∈ Icc 0 L,
      psi' z + 1 = c * (vanGenuchtenK (K_s z) alpha_vg n (psi z))⁻¹ := fun z hz ↦ by
    have hKz := (hpos_K z hz).ne'
    calc psi' z + 1 = (vanGenuchtenK (K_s z) alpha_vg n (psi z) * (psi' z + 1)) *
          (vanGenuchtenK (K_s z) alpha_vg n (psi z))⁻¹ := by
          rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hKz, one_mul]
      _ = c * (vanGenuchtenK (K_s z) alpha_vg n (psi z))⁻¹ := by rw [hfl z hz]
  have hint_inv : IntervalIntegrable
      (fun z ↦ (vanGenuchtenK (K_s z) alpha_vg n (psi z))⁻¹) volume 0 L :=
    ((hcont_K.inv₀ fun z hz ↦ (hpos_K z hz).ne').mono (uIcc_of_le hL.le).subset).intervalIntegrable
  have hint_deriv : IntervalIntegrable (fun z ↦ psi' z + 1) volume 0 L :=
    (hint_inv.const_mul c).congr_ae <| MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc
      fun z hz ↦ by rw [uIoc_of_le hL.le] at hz; exact (hpsi'_eq z (Ioc_subset_Icc_self hz)).symm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le
    (hcont_psi.add continuousOn_id)
    (fun z hz ↦ ((hderiv z (Ioo_subset_Icc_self hz)).hasDerivAt
      (Icc_mem_nhds hz.1 hz.2)).add (hasDerivAt_id z))
    hint_deriv
  have hcongr : ∫ z in (0 : ℝ)..L, (psi' z + 1) =
      c * ∫ z in (0 : ℝ)..L, (vanGenuchtenK (K_s z) alpha_vg n (psi z))⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [uIcc_of_le hL.le] at hz; exact hpsi'_eq z hz
  change ∫ z in (0 : ℝ)..L, (psi' z + 1) = (psi L + L) - (psi 0 + 0) at hftc
  rw [hcongr, hsol.top_eq, hsol.bottom_eq] at hftc
  have hha : TauCeti.PDE.harmonicAverageInterval
      (fun z ↦ vanGenuchtenK (K_s z) alpha_vg n (psi z)) 0 L =
      L / ∫ z in (0 : ℝ)..L, (vanGenuchtenK (K_s z) alpha_vg n (psi z))⁻¹ := by
    rw [TauCeti.PDE.harmonicAverageInterval_def, TauCeti.PDE.complianceAverageInterval_def,
      sub_zero, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  have hint_ne : (∫ z in (0 : ℝ)..L, (vanGenuchtenK (K_s z) alpha_vg n (psi z))⁻¹) ≠ 0 :=
    (intervalIntegral.integral_pos hL (hcont_K.inv₀ fun z hz ↦ (hpos_K z hz).ne')
      (fun z hz ↦ inv_nonneg.mpr (hpos_K z (Ioc_subset_Icc_self hz)).le)
      ⟨0, ⟨le_rfl, hL.le⟩, inv_pos.mpr (hpos_K 0 ⟨le_rfl, hL.le⟩)⟩).ne'
  rw [hha]
  calc c = ((psi_t + L) - (psi_b + 0)) /
          ∫ z in (0 : ℝ)..L, (vanGenuchtenK (K_s z) alpha_vg n (psi z))⁻¹ := by
        rw [← hftc, mul_div_cancel_right₀ _ hint_ne]
    _ = (L / ∫ z in (0 : ℝ)..L, (vanGenuchtenK (K_s z) alpha_vg n (psi z))⁻¹) *
          ((psi_t - psi_b) / L + 1) := by
        field_simp [hL.ne', hint_ne]; ring

/-- **Monotone Comparison Principle for 1D Nonlinear Richards**:
for any positive `K_s` on `[0, L]`, `0 < α_vg`, `1 < n`, and unsaturated classical solutions
`ψ₁, ψ₂ ≤ 0`, `ψ₁(0) ≤ ψ₂(0)` and `ψ₁(L) ≤ ψ₂(L)` imply `ψ₁(z) ≤ ψ₂(z)` on `[0, L]`. -/
theorem nonlinearRichards_comparison_Icc {K_s : ℝ → ℝ}
    {alpha_vg n L psi_b1 psi_t1 psi_b2 psi_t2 : ℝ} (hL : 0 < L) (ha : 0 < alpha_vg)
    (hn : 1 < n) (hK_pos : ∀ z ∈ Icc 0 L, 0 < K_s z) {psi1 psi2 : ℝ → ℝ}
    (hsol1 : IsClassicalNonlinearRichardsSol K_s alpha_vg n L psi_b1 psi_t1 psi1)
    (hsol2 : IsClassicalNonlinearRichardsSol K_s alpha_vg n L psi_b2 psi_t2 psi2)
    (hneg1 : ∀ z ∈ Icc 0 L, psi1 z ≤ 0) (hneg2 : ∀ z ∈ Icc 0 L, psi2 z ≤ 0)
    (hb : psi_b1 ≤ psi_b2) (ht : psi_t1 ≤ psi_t2) :
    ∀ z ∈ Icc 0 L, psi1 z ≤ psi2 z := by
  obtain ⟨c1, psi1', hder1, hfl1⟩ := isClassicalNonlinearRichardsSol_flux_const hsol1
  obtain ⟨c2, psi2', hder2, hfl2⟩ := isClassicalNonlinearRichardsSol_flux_const hsol2
  let Φ := vgKirchhoff alpha_vg n
  let w : ℝ → ℝ := fun z ↦ Φ (psi1 z) - Φ (psi2 z)
  have hw_deriv : ∀ z ∈ Icc 0 L, HasDerivWithinAt w
      ((c1 - c2) / K_s z - (vanGenuchtenRelPerm alpha_vg n (psi1 z) -
        vanGenuchtenRelPerm alpha_vg n (psi2 z))) (Icc 0 L) z := fun z hz ↦ by
    refine (((hasDerivAt_vgKirchhoff ha.le hn (psi1 z)).comp_hasDerivWithinAt z (hder1 z hz)).sub
      ((hasDerivAt_vgKirchhoff ha.le hn (psi2 z)).comp_hasDerivWithinAt z
        (hder2 z hz))).congr_deriv ?_
    have hf1 := hfl1 z hz; have hf2 := hfl2 z hz; rw [vanGenuchtenK] at hf1 hf2
    have hKz := (hK_pos z hz).ne'; field_simp [hKz]; linarith [hf1, hf2]
  have hw_cont : ContinuousOn w (Icc 0 L) := fun z hz ↦ (hw_deriv z hz).continuousWithinAt
  have hw0 : w 0 ≤ 0 := by
    dsimp only [w]; rw [sub_nonpos, hsol1.bottom_eq, hsol2.bottom_eq]
    exact (strictMono_vgKirchhoff ha.le hn).monotone hb
  have hwL : w L ≤ 0 := by
    dsimp only [w]; rw [sub_nonpos, hsol1.top_eq, hsol2.top_eq]
    exact (strictMono_vgKirchhoff ha.le hn).monotone ht
  have hw_nonpos : ∀ z ∈ Icc 0 L, w z ≤ 0 := by
    by_contra hnot; push Not at hnot; rcases hnot with ⟨zstar, hzstar, hwpos⟩
    rcases le_or_gt c1 c2 with hc | hc
    · obtain ⟨zmax, hzmax, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨zstar, hzstar⟩ hw_cont
      have hmax_pos : 0 < w zmax := lt_of_lt_of_le hwpos (hmax hzstar)
      have hzmax_0 : 0 < zmax := lt_of_le_of_ne hzmax.1 fun heq ↦ by linarith [heq ▸ hw0]
      have hzmax_L : zmax < L := lt_of_le_of_ne hzmax.2 fun heq ↦ by linarith [heq ▸ hwL]
      have hzero : (c1 - c2) / K_s zmax - (vanGenuchtenRelPerm alpha_vg n (psi1 zmax) -
          vanGenuchtenRelPerm alpha_vg n (psi2 zmax)) = 0 :=
        ((hmax.of_subset Ioo_subset_Icc_self).isLocalMax
          (Ioo_mem_nhds hzmax_0 hzmax_L)).hasDerivAt_eq_zero
          ((hw_deriv zmax hzmax).hasDerivAt (Icc_mem_nhds hzmax_0 hzmax_L))
      have hkr_gt := vanGenuchtenRelPerm_strictMonoOn_Iic ha hn (hneg2 zmax hzmax)
        (hneg1 zmax hzmax) ((strictMono_vgKirchhoff ha.le hn).lt_iff_lt.mp (sub_pos.mp hmax_pos))
      have hc_nonpos := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) (hK_pos zmax hzmax).le
      linarith
    · let S : Set ℝ := {z ∈ Icc 0 L | 0 < w z}
      have hS_ne : S.Nonempty := ⟨zstar, hzstar, hwpos⟩
      have hS_bdd : BddAbove S := ⟨L, fun _ hx ↦ hx.1.2⟩
      let b : ℝ := sSup S
      have hb_mem : b ∈ Icc 0 L :=
        ⟨le_trans hzstar.1 (le_csSup hS_bdd ⟨hzstar, hwpos⟩), csSup_le hS_ne fun _ hx ↦ hx.1.2⟩
      have hb_not : b ∉ S := fun hbS ↦ by
        rcases eq_or_lt_of_le hb_mem.2 with hbL_eq | hbL
        · linarith [hbL_eq ▸ hbS.2, hwL]
        · obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
            ((hw_cont b hb_mem).preimage_mem_nhdsWithin (Ioi_mem_nhds hbS.2))
          let y := min L (b + δ / 2)
          have hy_mem : y ∈ Icc 0 L := ⟨le_min hL.le (by linarith [hb_mem.1]), min_le_left _ _⟩
          have hy_dist : dist y b < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_min hb_mem.2 (by linarith)))]
            linarith [min_le_right L (b + δ / 2)]
          exact not_le_of_gt (lt_min hbL (by linarith))
            (le_csSup hS_bdd ⟨hy_mem, hδ_sub ⟨hy_dist, hy_mem⟩⟩)
      have hb_le0 : w b ≤ 0 := by by_contra hpos; exact hb_not ⟨hb_mem, lt_of_not_ge hpos⟩
      have hb_ge0 : 0 ≤ w b := by
        by_contra hneg; push Not at hneg
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
          ((hw_cont b hb_mem).preimage_mem_nhdsWithin (Iio_mem_nhds hneg))
        obtain ⟨z, hzS, hzb⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self b hδ)
        have hz_dist : dist z b < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hS_bdd hzS))]; linarith
        linarith [hzS.2, show w z < 0 from hδ_sub ⟨hz_dist, hzS.1⟩]
      have hb_eq0 : w b = 0 := le_antisymm hb_le0 hb_ge0
      have hwb_deriv := hw_deriv b hb_mem
      rw [(strictMono_vgKirchhoff ha.le hn).injective (sub_eq_zero.mp hb_eq0),
        sub_self, sub_zero] at hwb_deriv
      have hder_nonpos : (c1 - c2) / K_s b ≤ 0 := by
        by_contra hpos_d; push Not at hpos_d
        obtain ⟨δ, hδ, hδ_pos⟩ := Metric.mem_nhdsWithin_iff.mp
          ((hasDerivWithinAt_iff_tendsto_slope.mp hwb_deriv) (Ioi_mem_nhds hpos_d))
        obtain ⟨z, hzS, hzb⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self b hδ)
        have hzne : z ≠ b := fun heq ↦ hb_not (heq ▸ hzS)
        have hzlt : z < b := lt_of_le_of_ne (le_csSup hS_bdd hzS) hzne
        have hz_dist : dist z b < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hzlt)]; linarith
        have hslope_pos : (0 : ℝ) < slope w b z := hδ_pos ⟨hz_dist, ⟨hzS.1, hzne⟩⟩
        rw [slope_def_field, hb_eq0, sub_zero] at hslope_pos
        linarith [div_neg_of_pos_of_neg hzS.2 (sub_neg.mpr hzlt)]
      linarith [div_pos (sub_pos.mpr hc) (hK_pos b hb_mem)]
  exact fun z hz ↦ (strictMono_vgKirchhoff ha.le hn).le_iff_le.mp (sub_nonpos.mp (hw_nonpos z hz))

/-- **Global Uniqueness for 1D Nonlinear Richards**: any two unsaturated classical solutions
with the same Dirichlet data coincide on `[0, L]`. -/
theorem eqOn_of_isClassicalNonlinearRichardsSol {K_s : ℝ → ℝ}
    {alpha_vg n L psi_b psi_t : ℝ} (hL : 0 < L) (ha : 0 < alpha_vg) (hn : 1 < n)
    (hK_pos : ∀ z ∈ Icc 0 L, 0 < K_s z) {psi1 psi2 : ℝ → ℝ}
    (hsol1 : IsClassicalNonlinearRichardsSol K_s alpha_vg n L psi_b psi_t psi1)
    (hsol2 : IsClassicalNonlinearRichardsSol K_s alpha_vg n L psi_b psi_t psi2)
    (hneg1 : ∀ z ∈ Icc 0 L, psi1 z ≤ 0) (hneg2 : ∀ z ∈ Icc 0 L, psi2 z ≤ 0) :
    EqOn psi1 psi2 (Icc 0 L) := fun z hz ↦
  le_antisymm
    (nonlinearRichards_comparison_Icc hL ha hn hK_pos hsol1 hsol2 hneg1 hneg2 le_rfl le_rfl z hz)
    (nonlinearRichards_comparison_Icc hL ha hn hK_pos hsol2 hsol1 hneg2 hneg1 le_rfl le_rfl z hz)

/-- **Dirichlet-to-Neumann Subdomain Flux Monotonicity**: for two unsaturated classical
solutions on `[0, L]` sharing the bottom head `ψ₁(0) = ψ₂(0)` and ordered at the top by
`ψ₁(L) ≤ ψ₂(L)`, the conserved total Darcy flux is monotone nondecreasing in the top boundary
head (`c₁ ≤ c₂`). -/
theorem nonlinearRichards_flux_mono_right {K_s : ℝ → ℝ}
    {alpha_vg n L psi_b psi_t1 psi_t2 : ℝ} (hL : 0 < L) (ha : 0 < alpha_vg) (hn : 1 < n)
    (hK_pos : ∀ z ∈ Icc 0 L, 0 < K_s z) {psi1 psi2 : ℝ → ℝ}
    (hsol1 : IsClassicalNonlinearRichardsSol K_s alpha_vg n L psi_b psi_t1 psi1)
    (hsol2 : IsClassicalNonlinearRichardsSol K_s alpha_vg n L psi_b psi_t2 psi2)
    (hneg1 : ∀ z ∈ Icc 0 L, psi1 z ≤ 0) (hneg2 : ∀ z ∈ Icc 0 L, psi2 z ≤ 0)
    (ht : psi_t1 ≤ psi_t2) :
    ∀ c1 c2 : ℝ,
      (∃ psi1' : ℝ → ℝ, (∀ z ∈ Icc 0 L, HasDerivWithinAt psi1 (psi1' z) (Icc 0 L) z) ∧
        ∀ z ∈ Icc 0 L, vanGenuchtenK (K_s z) alpha_vg n (psi1 z) * (psi1' z + 1) = c1) →
      (∃ psi2' : ℝ → ℝ, (∀ z ∈ Icc 0 L, HasDerivWithinAt psi2 (psi2' z) (Icc 0 L) z) ∧
        ∀ z ∈ Icc 0 L, vanGenuchtenK (K_s z) alpha_vg n (psi2 z) * (psi2' z + 1) = c2) →
      c1 ≤ c2 := by
  intro c1 c2 ⟨psi1', hder1, hfl1⟩ ⟨psi2', hder2, hfl2⟩
  have hle := nonlinearRichards_comparison_Icc hL ha hn hK_pos hsol1 hsol2 hneg1 hneg2 le_rfl ht
  have h0_eq : psi1 0 - psi2 0 = 0 := by rw [hsol1.bottom_eq, hsol2.bottom_eq, sub_self]
  have hslope : psi1' 0 - psi2' 0 ≤ 0 := by
    by_contra hpos; push Not at hpos
    obtain ⟨δ, hδ, hδ_pos⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hasDerivWithinAt_iff_tendsto_slope.mp
        ((hder1 0 ⟨le_rfl, hL.le⟩).sub (hder2 0 ⟨le_rfl, hL.le⟩))) (Ioi_mem_nhds hpos))
    let z := min (L / 2) (δ / 2)
    have hz_mem : z ∈ Icc 0 L := ⟨by positivity, le_trans (min_le_left _ _) (by linarith)⟩
    have hz_pos : 0 < z := lt_min (by positivity) (by positivity)
    have hz_dist : dist z 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hz_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hsp : (0 : ℝ) < slope (fun x ↦ psi1 x - psi2 x) 0 z :=
      hδ_pos ⟨hz_dist, hz_mem, hz_pos.ne'⟩
    rw [slope_def_field, sub_zero, h0_eq, sub_zero] at hsp
    linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle z hz_mem)) hz_pos.le]
  have hK0_pos : 0 < vanGenuchtenK (K_s 0) alpha_vg n (psi1 0) :=
    mul_pos (hK_pos 0 ⟨le_rfl, hL.le⟩) (vanGenuchtenRelPerm_pos ha.le hn (psi1 0))
  have hc1 := hfl1 0 ⟨le_rfl, hL.le⟩; have hc2 := hfl2 0 ⟨le_rfl, hL.le⟩
  rw [hsol1.bottom_eq] at hc1 hK0_pos; rw [hsol2.bottom_eq] at hc2
  rw [← hc1, ← hc2]; nlinarith

private lemma blowup_integral_inv_linear {M δ eps : ℝ} (hM : 0 < M) (hδ : 0 < δ) (heps : 0 < eps) :
    ∫ t in (0 : ℝ)..δ, (M * t + eps)⁻¹ = M⁻¹ * Real.log ((M * δ + eps) / eps) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (M * t + eps)⁻¹) (Icc 0 δ) :=
    ContinuousOn.inv₀ (continuousOn_const.mul continuousOn_id |>.add continuousOn_const)
      fun t ht ↦ (by nlinarith [ht.1] : 0 < M * t + eps).ne'
  have hderiv : ∀ t ∈ uIcc 0 δ,
      HasDerivAt (fun x ↦ M⁻¹ * Real.log (M * x + eps)) (M * t + eps)⁻¹ t := by
    intro t ht; rw [uIcc_of_le hδ.le] at ht
    have hpos : M * t + eps ≠ 0 := (by nlinarith [ht.1] : 0 < M * t + eps).ne'
    have hd : HasDerivAt (fun x ↦ M * x + eps) M t := by
      simpa using ((hasDerivAt_id t).const_mul M).add_const eps
    exact ((hd.log hpos).const_mul M⁻¹).congr_deriv (by field_simp [hM.ne', hpos])
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hδ.le)]
  have h1 : 0 < M * δ + eps := by positivity
  rw [mul_zero, zero_add, ← mul_sub, Real.log_div h1.ne' heps.ne']

private lemma exists_alpha_quadrature_eq {kr : ℝ → ℝ} {a b δ M L : ℝ}
    (hab : a < b) (hδ : 0 < δ) (haδ : a + δ ≤ b) (hM : 0 < M)
    (hkr_cont : ContinuousOn kr (Icc a b))
    (hkr_mono : ∀ s ∈ Icc a b, kr a ≤ kr s) (hka_pos : 0 < kr a)
    (hlip : ∀ s ∈ Icc a (a + δ), kr s - kr a ≤ M * (s - a))
    (hL : b - a < L) :
    ∃ α ∈ Ioo 0 (kr a), ∫ s in a..b, kr s / (kr s - α) = L := by
  let F : ℝ → ℝ := fun α ↦ ∫ s in a..b, kr s / (kr s - α)
  have hF0 : F 0 = b - a := by
    dsimp only [F]
    have hc := intervalIntegral.integral_congr (μ := volume) (a := a) (b := b)
      (f := fun s ↦ kr s / (kr s - 0)) (g := fun _ ↦ 1) fun s hs ↦ by
        rw [uIcc_of_le hab.le] at hs
        dsimp only; rw [sub_zero, div_self (lt_of_lt_of_le hka_pos (hkr_mono s hs)).ne']
    rw [hc, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  let K_exp : ℝ := Real.exp (M * L / kr a) + 1
  have hK_pos : 1 < K_exp := by linarith [Real.exp_pos (M * L / kr a)]
  let eps : ℝ := min (kr a / 2) (M * δ / K_exp)
  have heps_pos : 0 < eps := lt_min (by positivity) (div_pos (mul_pos hM hδ) (by linarith))
  let α_hi : ℝ := kr a - eps
  have hα_hi_mem : α_hi ∈ Ioo 0 (kr a) :=
    ⟨by linarith [min_le_left (kr a / 2) (M * δ / K_exp)], by linarith⟩
  have hF_hi : L < F α_hi := by
    have hcont_hi : ContinuousOn (fun s ↦ kr s / (kr s - α_hi)) (Icc a b) :=
      hkr_cont.div (hkr_cont.sub continuousOn_const) fun s hs ↦ by linarith [hkr_mono s hs]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := a) (b := a + δ) (c := b)
      ((hcont_hi.mono (Icc_subset_Icc_right haδ)).intervalIntegrable_of_Icc (by linarith))
      ((hcont_hi.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc haδ)
    have hnonneg2 : 0 ≤ ∫ s in (a + δ)..b, kr s / (kr s - α_hi) :=
      intervalIntegral.integral_nonneg haδ fun s hs ↦
        div_nonneg (lt_of_lt_of_le hka_pos (hkr_mono s ⟨by linarith [hs.1], hs.2⟩)).le
          (by linarith [hkr_mono s ⟨by linarith [hs.1], hs.2⟩])
    have hlow1 : kr a * ∫ s in a..(a + δ), (M * (s - a) + eps)⁻¹ ≤
        ∫ s in a..(a + δ), kr s / (kr s - α_hi) := by
      have hcont_low : ContinuousOn (fun s ↦ kr a * (M * (s - a) + eps)⁻¹) (Icc a (a + δ)) :=
        continuousOn_const.mul <| ContinuousOn.inv₀
          ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).add continuousOn_const)
          fun s hs ↦ (by nlinarith [hs.1] : 0 < M * (s - a) + eps).ne'
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith)
        (hcont_low.intervalIntegrable_of_Icc (by linarith))
        ((hcont_hi.mono (Icc_subset_Icc_right haδ)).intervalIntegrable_of_Icc (by linarith))
        fun s hs ↦ ?_
      have hs_ab : s ∈ Icc a b := ⟨hs.1, hs.2.trans haδ⟩
      have hden_pos : 0 < kr s - α_hi := by linarith [hkr_mono s hs_ab]
      have hden_le : kr s - α_hi ≤ M * (s - a) + eps := by linarith [hlip s hs]
      rw [← div_eq_mul_inv (kr a)]
      exact div_le_div₀ (hka_pos.le.trans (hkr_mono s hs_ab)) (hkr_mono s hs_ab) hden_pos hden_le
    have hcomp : ∫ s in a..(a + δ), (M * (s - a) + eps)⁻¹ =
        M⁻¹ * Real.log ((M * δ + eps) / eps) := by
      have h := intervalIntegral.integral_comp_sub_right
        (fun t ↦ (M * t + eps)⁻¹) a (a := a) (b := a + δ)
      simp only [sub_self, add_sub_cancel_left] at h
      rw [h]; exact blowup_integral_inv_linear hM hδ heps_pos
    have hlog_gt : L < kr a * (M⁻¹ * Real.log ((M * δ + eps) / eps)) := by
      have hratio : Real.exp (M * L / kr a) < (M * δ + eps) / eps := by
        have h1 : eps ≤ M * δ / K_exp := min_le_right _ _
        have h2 : K_exp ≤ M * δ / eps := (le_div_iff₀ heps_pos).mpr
          (by rw [mul_comm]; exact (le_div_iff₀ (by linarith)).mp h1)
        have h3 : K_exp < (M * δ + eps) / eps := by rw [add_div, div_self heps_pos.ne']; linarith
        linarith
      have hlog : M * L / kr a < Real.log ((M * δ + eps) / eps) := by
        rw [← Real.log_exp (M * L / kr a)]; exact Real.log_lt_log (Real.exp_pos _) hratio
      calc L = kr a * (M⁻¹ * (M * L / kr a)) := by field_simp [hka_pos.ne', hM.ne']
        _ < kr a * (M⁻¹ * Real.log ((M * δ + eps) / eps)) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlog (inv_pos.mpr hM)) hka_pos
    rw [hcomp] at hlow1; change L < F α_hi; dsimp only [F]; rw [← hsplit]
    linarith [hnonneg2, hlow1, hlog_gt]
  have hF_cont : ContinuousOn F (Icc 0 α_hi) := by
    intro α₀ hα₀
    let m : ℝ := (kr a - α_hi) / 2
    have hm_pos : 0 < m := by dsimp only [m, α_hi]; linarith
    have hden_ge : ∀ α ∈ Icc 0 α_hi, ∀ s ∈ Icc a b, m ≤ kr s - α := fun α hα s hs ↦ by
      dsimp only [m, α_hi] at *; linarith [hkr_mono s hs, hα.2]
    obtain ⟨M_kr, hM_kr⟩ := isCompact_Icc.exists_bound_of_continuousOn hkr_cont
    have hM_nn : 0 ≤ M_kr := le_trans (norm_nonneg (kr a)) (hM_kr a ⟨le_rfl, hab.le⟩)
    refine intervalIntegral.continuousWithinAt_of_dominated_interval (μ := volume)
      (bound := fun _ ↦ M_kr / m)
      (by
        filter_upwards [self_mem_nhdsWithin] with α hα
        exact (ContinuousOn.aestronglyMeasurable
          ((hkr_cont.div (hkr_cont.sub continuousOn_const) fun s hs ↦
            (by linarith [hden_ge α hα s hs] : kr s - α ≠ 0)).mono
            ((uIoc_subset_uIcc).trans (uIcc_of_le hab.le).subset)) measurableSet_uIoc))
      (by
        filter_upwards [self_mem_nhdsWithin] with α hα
        filter_upwards with s hs
        rw [uIoc_of_le hab.le] at hs; have hsm := Ioc_subset_Icc_self hs
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith [hden_ge α hα s hsm] : 0 < kr s - α)]
        exact div_le_div₀ hM_nn (hM_kr s hsm) hm_pos (hden_ge α hα s hsm))
      intervalIntegrable_const ?_
    filter_upwards with s hs
    rw [uIoc_of_le hab.le] at hs; have hsm := Ioc_subset_Icc_self hs
    exact ContinuousWithinAt.div continuousWithinAt_const
      (continuousWithinAt_const.sub continuousWithinAt_id)
      (by linarith [hden_ge α₀ hα₀ s hsm] : kr s - α₀ ≠ 0)
  obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Icc hα_hi_mem.1.le hF_cont
    ⟨by linarith [hF0, hL], hF_hi.le⟩
  refine ⟨α, ⟨?_, lt_of_le_of_lt hα_mem.2 hα_hi_mem.2⟩, hα_eq⟩
  by_contra hle
  have h0 : α = 0 := le_antisymm (not_lt.mp hle) hα_mem.1
  subst h0; linarith [hF0, hL]

private lemma exists_ode_inverse_of_strictMono_integral {g : ℝ → ℝ} {a b L : ℝ}
    (hab : a < b) (hL : 0 < L) (hg_cont : ContinuousOn g (Icc a b))
    (hg_pos : ∀ s ∈ Icc a b, 0 < g s) (hGL : ∫ s in a..b, g s = L) :
    ∃ psi : ℝ → ℝ, (∀ z ∈ Icc 0 L, psi z ∈ Icc a b) ∧ psi 0 = b ∧ psi L = a ∧
      ∀ z ∈ Icc 0 L, HasDerivWithinAt psi (-(g (psi z))⁻¹) (Icc 0 L) z := by
  let G : ℝ → ℝ := fun p ↦ ∫ s in a..p, g s
  have hG_deriv : ∀ p ∈ Icc a b, HasDerivWithinAt G (g p) (Icc a b) p := fun p hp ↦ by
    have hint : IntervalIntegrable g volume a p :=
      (hg_cont.mono (by rw [uIcc_of_le hp.1]; exact Icc_subset_Icc_right hp.2)).intervalIntegrable
    rcases hp.1.eq_or_lt with hap | hap
    · subst hap
      have hmem : Ioo a b ∈ nhdsWithin a (Ioi a) :=
        inter_mem_nhdsWithin (Ioi a) (Iio_mem_nhds hab)
      exact (intervalIntegral.integral_hasDerivWithinAt_right hint
        ⟨Ioo a b, hmem, (hg_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
        ((hg_cont a ⟨le_rfl, hab.le⟩).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset hmem Ioo_subset_Icc_self))).mono Icc_subset_Ici_self
    · rcases hp.2.eq_or_lt with hpb | hpb
      · subst hpb
        have hmem : Ioc a p ∈ nhdsWithin p (Iic p) := by
          rw [← Ioi_inter_Iic, Set.inter_comm]
          exact inter_mem_nhdsWithin (Iic p) (Ioi_mem_nhds hap)
        exact (intervalIntegral.integral_hasDerivWithinAt_right hint
          ⟨Ioc a p, hmem, (hg_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc⟩
          ((hg_cont p ⟨hap.le, le_rfl⟩).mono_of_mem_nhdsWithin
            (Filter.mem_of_superset hmem Ioc_subset_Icc_self))).mono Icc_subset_Iic_self
      · exact (intervalIntegral.integral_hasDerivAt_right hint
          ⟨Ioo a b, Ioo_mem_nhds hap hpb,
            (hg_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
          (hg_cont.continuousAt (Icc_mem_nhds hap hpb))).hasDerivWithinAt
  have hG_cont : ContinuousOn G (Icc a b) := fun p hp ↦ (hG_deriv p hp).continuousWithinAt
  have hG_strictMono : StrictMonoOn G (Icc a b) := by
    intro p1 hp1 p2 hp2 hlt
    have hdiff : ∫ s in p1..p2, g s = G p2 - G p1 := by
      have hint1 : IntervalIntegrable g volume a p1 :=
        (hg_cont.mono (by rw [uIcc_of_le hp1.1]; exact Icc_subset_Icc_right hp1.2))
          |>.intervalIntegrable
      have hint2 : IntervalIntegrable g volume p1 p2 :=
        (hg_cont.mono (by rw [uIcc_of_le hlt.le]; exact Icc_subset_Icc hp1.1 hp2.2))
          |>.intervalIntegrable
      linarith [intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hpos : 0 < ∫ s in p1..p2, g s := intervalIntegral.integral_pos hlt
      (hg_cont.mono (Icc_subset_Icc hp1.1 hp2.2))
      (fun s hs ↦ (hg_pos s ⟨hp1.1.trans hs.1.le, hs.2.trans hp2.2⟩).le)
      ⟨p1, ⟨le_rfl, hlt.le⟩, hg_pos p1 hp1⟩
    linarith
  have hG0 : G a = 0 := intervalIntegral.integral_same
  have hsurj : ∀ y ∈ Icc 0 L, ∃! p ∈ Icc a b, G p = y := fun y hy ↦ by
    have hy' : y ∈ Icc (G a) (G b) := ⟨by linarith [hG0, hy.1], by linarith [hGL, hy.2]⟩
    obtain ⟨p, hp, hGp⟩ := intermediate_value_Icc hab.le hG_cont hy'
    exact ⟨p, ⟨hp, hGp⟩, fun q ⟨hq, hGq⟩ ↦ hG_strictMono.injOn hq hp (hGq.trans hGp.symm)⟩
  let phi : ℝ → ℝ := fun y ↦ if hy : y ∈ Icc 0 L then (hsurj y hy).choose else a
  let psi : ℝ → ℝ := fun z ↦ phi (L - z)
  have hphi_mem : ∀ y ∈ Icc 0 L, phi y ∈ Icc a b := fun y hy ↦ by
    dsimp only [phi]; split_ifs; exact (hsurj y hy).choose_spec.1.1
  have hphi_G : ∀ y ∈ Icc 0 L, G (phi y) = y := fun y hy ↦ by
    dsimp only [phi]; split_ifs; exact (hsurj y hy).choose_spec.1.2
  have hphi_eq : ∀ y ∈ Icc 0 L, ∀ p ∈ Icc a b, G p = y → phi y = p := fun y hy p hp hGp ↦ by
    dsimp only [phi]; split_ifs; exact ((hsurj y hy).choose_spec.2 p ⟨hp, hGp⟩).symm
  have hphi_cont : ContinuousOn phi (Icc 0 L) := by
    have hG_mem : ∀ p ∈ Icc a b, G p ∈ Icc 0 L := fun p hp ↦
      ⟨hG0 ▸ hG_strictMono.monotoneOn ⟨le_rfl, hab.le⟩ hp hp.1,
       hGL ▸ hG_strictMono.monotoneOn hp ⟨hab.le, le_rfl⟩ hp.2⟩
    let e : (Icc a b) ≃ (Icc 0 L) :=
      { toFun := fun p ↦ ⟨G p.1, hG_mem p.1 p.2⟩
        invFun := fun y ↦ ⟨phi y.1, hphi_mem y.1 y.2⟩
        left_inv := fun p ↦ Subtype.ext (hphi_eq (G p.1) (hG_mem p.1 p.2) p.1 p.2 rfl)
        right_inv := fun y ↦ Subtype.ext (hphi_G y.1 y.2) }
    have he_cont : Continuous e :=
      (continuousOn_iff_continuous_domRestrict.mp hG_cont).subtype_mk _
    have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
    let he_homeo := he_cont.homeoOfEquivCompactToT2
    have hinv_cont : Continuous (fun y : Icc 0 L ↦ (he_homeo.symm y : ℝ)) :=
      continuous_subtype_val.comp he_homeo.symm.continuous
    rwa [continuousOn_iff_continuous_domRestrict]
  refine ⟨psi, fun z hz ↦ hphi_mem _ ⟨by linarith [hz.2], by linarith [hz.1]⟩,
    ?_, ?_, fun z hz ↦ ?_⟩
  · dsimp only [psi]; rw [sub_zero]; exact hphi_eq L ⟨hL.le, le_rfl⟩ b ⟨hab.le, le_rfl⟩ hGL
  · dsimp only [psi]; rw [sub_self]; exact hphi_eq 0 ⟨le_rfl, hL.le⟩ a ⟨le_rfl, hab.le⟩ hG0
  · rw [hasDerivWithinAt_iff_tendsto_slope]
    let y : ℝ := L - z
    have hy : y ∈ Icc 0 L := ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hp_mem : psi z ∈ Icc a b := hphi_mem y hy
    have hG_inv : Tendsto (fun p ↦ -(slope G (psi z) p)⁻¹)
        (nhdsWithin (psi z) (Icc a b \ {psi z})) (nhds (-(g (psi z))⁻¹)) :=
      ((hasDerivWithinAt_iff_tendsto_slope.mp (hG_deriv (psi z) hp_mem)).inv₀
        (hg_pos (psi z) hp_mem).ne').neg
    have hpsi_tend : Tendsto psi (nhdsWithin z (Icc 0 L \ {z}))
        (nhdsWithin (psi z) (Icc a b \ {psi z})) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcomp_cont : ContinuousWithinAt (fun w : ℝ ↦ phi (L - w)) (Icc 0 L) z :=
          ContinuousWithinAt.comp (f := fun w : ℝ ↦ L - w) (g := phi) (hphi_cont y hy)
            (continuous_const.sub continuous_id).continuousWithinAt
            fun w hw ↦ ⟨by linarith [hw.2], by linarith [hw.1]⟩
        exact hcomp_cont.mono Set.sdiff_subset
      · filter_upwards [self_mem_nhdsWithin] with w ⟨hw, hwne⟩
        refine ⟨hphi_mem _ ⟨by linarith [hw.2], by linarith [hw.1]⟩, fun heq ↦ hwne ?_⟩
        have hGe : G (psi w) = G (psi z) := congrArg G heq
        rw [hphi_G _ ⟨by linarith [hw.2], by linarith [hw.1]⟩, hphi_G y hy] at hGe
        have hwz : w = z := by dsimp only [y] at hGe; linarith
        exact hwz
    refine (hG_inv.comp hpsi_tend).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w ⟨hw, hwne⟩
    have hpsi_ne : psi w ≠ psi z := fun heq ↦ hwne <| by
      have hGe := congrArg G heq
      rw [hphi_G _ ⟨by linarith [hw.2], by linarith [hw.1]⟩, hphi_G y hy] at hGe
      have hwz : w = z := by dsimp only [y] at hGe; linarith
      exact hwz
    have hGw : G (psi w) = L - w := hphi_G _ ⟨by linarith [hw.2], by linarith [hw.1]⟩
    have hGz : G (psi z) = L - z := hphi_G y hy
    simp only [Function.comp_apply, slope_def_field, hGw, hGz]
    rw [show (L - w) - (L - z) = -(w - z) by ring]
    field_simp [hpsi_ne, sub_ne_zero.mpr hwne]

private lemma rpow_sub_le_of_bounds {c C p x y : ℝ} (hc : 0 < c) (hx1 : c ≤ x) (hx2 : x ≤ C)
    (hy1 : c ≤ y) (hy2 : y ≤ C) :
    |x ^ p - y ^ p| ≤ |p| * max (c ^ (p - 1)) (C ^ (p - 1)) * |x - y| := by
  wlog hxy : x ≤ y
  · simpa only [abs_sub_comm] using this hc hy1 hy2 hx1 hx2 (le_of_not_ge hxy)
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
    (fun t ↦ p * t ^ (p - 1)) hlt
    (fun t ht ↦ (Real.continuousAt_rpow_const t p
      (Or.inl (by linarith [ht.1] : t ≠ 0))).continuousWithinAt)
    (fun t ht ↦ by
      simpa [mul_comm] using (hasDerivAt_id t).rpow_const (Or.inl (by linarith [ht.1] : t ≠ 0)))
  have hξ_pos : 0 < ξ := by linarith [hξ.1]
  have hpow_le : ξ ^ (p - 1) ≤ max (c ^ (p - 1)) (C ^ (p - 1)) := by
    by_cases hp : 0 ≤ p - 1
    · exact (Real.rpow_le_rpow hξ_pos.le (by linarith [hξ.2]) hp).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hc (by linarith [hξ.1]) (le_of_not_ge hp)).trans
        (le_max_left _ _)
  have heq : x ^ p - y ^ p = -(p * ξ ^ (p - 1)) * (y - x) := by
    linarith [show y ^ p - x ^ p = p * ξ ^ (p - 1) * (y - x) by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]]
  rw [heq, abs_mul, abs_neg, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hξ_pos _), abs_sub_comm x y]
  gcongr

private lemma lip_mul_of_bnds {f g : ℝ → ℝ} {a b Lf Lg Mf Mg : ℝ}
    (hf : ∀ s ∈ Icc a b, |f s - f a| ≤ Lf * (s - a))
    (hg : ∀ s ∈ Icc a b, |g s - g a| ≤ Lg * (s - a))
    (hMf : |f a| ≤ Mf) (hMg : ∀ s ∈ Icc a b, |g s| ≤ Mg) (hLf : 0 ≤ Lf) :
    ∀ s ∈ Icc a b, f s * g s - f a * g a ≤ (Lf * Mg + Mf * Lg) * (s - a) := fun s hs ↦ by
  have h1 : |f s - f a| * |g s| ≤ (Lf * (s - a)) * Mg :=
    mul_le_mul (hf s hs) (hMg s hs) (abs_nonneg _) (mul_nonneg hLf (sub_nonneg.mpr hs.1))
  have h2 : |f a| * |g s - g a| ≤ Mf * (Lg * (s - a)) :=
    mul_le_mul hMf (hg s hs) (abs_nonneg _) (le_trans (abs_nonneg _) hMf)
  have htri : |f s * g s - f a * g a| ≤ |f s - f a| * |g s| + |f a| * |g s - g a| := by
    rw [show f s * g s - f a * g a = (f s - f a) * g s + f a * (g s - g a) by ring,
      ← abs_mul, ← abs_mul]; exact abs_add_le _ _
  linarith [le_abs_self (f s * g s - f a * g a)]

private lemma vgRelPerm_lip_local {alpha_vg n a δ : ℝ} (ha : 0 < alpha_vg) (hn : 1 < n)
    (hδ : 0 < δ) (hneg : a + δ < 0) :
    ∃ M > 0, ∀ s ∈ Icc a (a + δ),
      vanGenuchtenRelPerm alpha_vg n s - vanGenuchtenRelPerm alpha_vg n a ≤ M * (s - a) := by
  have hrew : ∀ s ∈ Icc a (a + δ), vanGenuchtenRelPerm alpha_vg n s =
      (1 + (alpha_vg * (-s)) ^ n) ^ (-((1 - 1 / n) / 2)) *
        (1 - ((alpha_vg * (-s)) ^ n / (1 + (alpha_vg * (-s)) ^ n)) ^ (1 - 1 / n)) ^ 2 := by
    intro s hs
    rw [vanGenuchtenRelPerm_of_neg ha.le hn (lt_of_le_of_lt hs.2 hneg), vanGenuchtenM, neg_div]
  have hm_pos : 0 < 1 - 1 / n := sub_pos.mpr ((div_lt_one (by linarith)).mpr hn)
  have hc0 : 0 < alpha_vg * (-(a + δ)) := mul_pos ha (neg_pos.mpr hneg)
  let Cu : ℝ := |n| * max ((alpha_vg * (-(a + δ))) ^ (n - 1)) ((alpha_vg * (-a)) ^ (n - 1))
  let Lu : ℝ := Cu * alpha_vg
  have hLu_nn : 0 ≤ Lu := by positivity
  have hu_lip : ∀ s ∈ Icc a (a + δ),
      |(alpha_vg * (-s)) ^ n - (alpha_vg * (-a)) ^ n| ≤ Lu * (s - a) := fun s hs ↦ by
    have hs1 : alpha_vg * (-(a + δ)) ≤ alpha_vg * (-s) :=
      mul_le_mul_of_nonneg_left (by linarith [hs.2]) ha.le
    have hs2 : alpha_vg * (-s) ≤ alpha_vg * (-a) :=
      mul_le_mul_of_nonneg_left (by linarith [hs.1]) ha.le
    have ha1 : alpha_vg * (-(a + δ)) ≤ alpha_vg * (-a) :=
      mul_le_mul_of_nonneg_left (by linarith) ha.le
    have h := rpow_sub_le_of_bounds (p := n) hc0 hs1 hs2 ha1 le_rfl
    have had : |alpha_vg * (-s) - alpha_vg * (-a)| = alpha_vg * (s - a) := by
      rw [show alpha_vg * (-s) - alpha_vg * (-a) = -(alpha_vg * (s - a)) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hs.1))]
    rw [had] at h; dsimp only [Lu, Cu]; linarith
  have hu_bnds : ∀ s ∈ Icc a (a + δ),
      (alpha_vg * (-(a + δ))) ^ n ≤ (alpha_vg * (-s)) ^ n ∧
      (alpha_vg * (-s)) ^ n ≤ (alpha_vg * (-a)) ^ n := fun s hs ↦
    ⟨Real.rpow_le_rpow hc0.le (mul_le_mul_of_nonneg_left (by linarith [hs.2]) ha.le) (by linarith),
     Real.rpow_le_rpow (mul_pos ha (neg_pos.mpr (lt_of_le_of_lt hs.2 hneg))).le
       (mul_le_mul_of_nonneg_left (by linarith [hs.1]) ha.le) (by linarith)⟩
  have hu_lo : 0 < (alpha_vg * (-(a + δ))) ^ n := Real.rpow_pos_of_pos hc0 n
  let CA : ℝ := |-((1 - 1 / n) / 2)| *
    max ((1 + (alpha_vg * (-(a + δ))) ^ n) ^ (-((1 - 1 / n) / 2) - 1))
      ((1 + (alpha_vg * (-a)) ^ n) ^ (-((1 - 1 / n) / 2) - 1))
  let LA : ℝ := CA * Lu
  have hLA_nn : 0 ≤ LA := by positivity
  have hA_lip : ∀ s ∈ Icc a (a + δ),
      |(1 + (alpha_vg * (-s)) ^ n) ^ (-((1 - 1 / n) / 2)) -
       (1 + (alpha_vg * (-a)) ^ n) ^ (-((1 - 1 / n) / 2))| ≤ LA * (s - a) := fun s hs ↦ by
    have hc1 : 0 < 1 + (alpha_vg * (-(a + δ))) ^ n := by linarith
    have hs1 : 1 + (alpha_vg * (-(a + δ))) ^ n ≤ 1 + (alpha_vg * (-s)) ^ n := by
      linarith [(hu_bnds s hs).1]
    have hs2 : 1 + (alpha_vg * (-s)) ^ n ≤ 1 + (alpha_vg * (-a)) ^ n := by
      linarith [(hu_bnds s hs).2]
    have ha1 : 1 + (alpha_vg * (-(a + δ))) ^ n ≤ 1 + (alpha_vg * (-a)) ^ n := by
      linarith [(hu_bnds a ⟨le_rfl, by linarith⟩).1]
    have h := rpow_sub_le_of_bounds (p := -((1 - 1 / n) / 2)) hc1 hs1 hs2 ha1 le_rfl
    rw [show (1 + (alpha_vg * (-s)) ^ n) - (1 + (alpha_vg * (-a)) ^ n) =
      (alpha_vg * (-s)) ^ n - (alpha_vg * (-a)) ^ n by ring] at h
    have hmul : CA * |(alpha_vg * (-s)) ^ n - (alpha_vg * (-a)) ^ n| ≤ CA * (Lu * (s - a)) :=
      mul_le_mul_of_nonneg_left (hu_lip s hs) (by positivity)
    dsimp only [LA, CA] at hmul ⊢; linarith
  have hq_lip : ∀ s ∈ Icc a (a + δ),
      |(alpha_vg * (-s)) ^ n / (1 + (alpha_vg * (-s)) ^ n) -
       (alpha_vg * (-a)) ^ n / (1 + (alpha_vg * (-a)) ^ n)| ≤ Lu * (s - a) := fun s hs ↦ by
    have h1 : 1 ≤ 1 + (alpha_vg * (-s)) ^ n := by linarith [(hu_bnds s hs).1]
    have h2 : 1 ≤ 1 + (alpha_vg * (-a)) ^ n := by linarith [(hu_bnds a ⟨le_rfl, by linarith⟩).1]
    have hne1 : 1 + (alpha_vg * (-s)) ^ n ≠ 0 := by linarith
    have hne2 : 1 + (alpha_vg * (-a)) ^ n ≠ 0 := by linarith
    have hdiff : (alpha_vg * (-s)) ^ n / (1 + (alpha_vg * (-s)) ^ n) -
        (alpha_vg * (-a)) ^ n / (1 + (alpha_vg * (-a)) ^ n) =
        ((alpha_vg * (-s)) ^ n - (alpha_vg * (-a)) ^ n) /
          ((1 + (alpha_vg * (-s)) ^ n) * (1 + (alpha_vg * (-a)) ^ n)) := by
      rw [div_sub_div _ _ hne1 hne2]; congr 1; ring
    have hden_ge : 1 ≤ (1 + (alpha_vg * (-s)) ^ n) * (1 + (alpha_vg * (-a)) ^ n) := by nlinarith
    have hden_pos : 0 < (1 + (alpha_vg * (-s)) ^ n) * (1 + (alpha_vg * (-a)) ^ n) := by linarith
    rw [hdiff, abs_div, abs_of_pos hden_pos]
    exact (div_le_self (abs_nonneg _) hden_ge).trans (hu_lip s hs)
  have h1a_pos : 0 < 1 + (alpha_vg * (-a)) ^ n := by
    linarith [(hu_bnds a ⟨le_rfl, by linarith⟩).1, hu_lo]
  have hq_lo : 0 < (alpha_vg * (-(a + δ))) ^ n / (1 + (alpha_vg * (-a)) ^ n) :=
    div_pos hu_lo h1a_pos
  have hq_bnds : ∀ s ∈ Icc a (a + δ),
      (alpha_vg * (-(a + δ))) ^ n / (1 + (alpha_vg * (-a)) ^ n) ≤
        (alpha_vg * (-s)) ^ n / (1 + (alpha_vg * (-s)) ^ n) ∧
      (alpha_vg * (-s)) ^ n / (1 + (alpha_vg * (-s)) ^ n) ≤ 1 := fun s hs ↦
    ⟨div_le_div₀ (hu_lo.le.trans (hu_bnds s hs).1) (hu_bnds s hs).1
      (by linarith [(hu_bnds s hs).1, hu_lo]) (by linarith [(hu_bnds s hs).2]),
     (div_le_one (by linarith [(hu_bnds s hs).1, hu_lo])).mpr
       (by linarith [(hu_bnds s hs).1, hu_lo])⟩
  let Cqm : ℝ := |1 - 1 / n| * max (((alpha_vg * (-(a + δ))) ^ n /
      (1 + (alpha_vg * (-a)) ^ n)) ^ ((1 - 1 / n) - 1)) ((1 : ℝ) ^ ((1 - 1 / n) - 1))
  let Lqm : ℝ := Cqm * Lu
  have hLqm_nn : 0 ≤ Lqm := by positivity
  have hqm_lip : ∀ s ∈ Icc a (a + δ),
      |((alpha_vg * (-s)) ^ n / (1 + (alpha_vg * (-s)) ^ n)) ^ (1 - 1 / n) -
       ((alpha_vg * (-a)) ^ n / (1 + (alpha_vg * (-a)) ^ n)) ^ (1 - 1 / n)| ≤ Lqm * (s - a) :=
    fun s hs ↦ by
      have h := rpow_sub_le_of_bounds (p := 1 - 1 / n)
        (c := (alpha_vg * (-(a + δ))) ^ n / (1 + (alpha_vg * (-a)) ^ n)) (C := 1) hq_lo
        (hq_bnds s hs).1 (hq_bnds s hs).2 (hq_bnds a ⟨le_rfl, by linarith⟩).1
        (hq_bnds a ⟨le_rfl, by linarith⟩).2
      have hmul : Cqm * |(alpha_vg * (-s)) ^ n / (1 + (alpha_vg * (-s)) ^ n) -
          (alpha_vg * (-a)) ^ n / (1 + (alpha_vg * (-a)) ^ n)| ≤ Cqm * (Lu * (s - a)) :=
        mul_le_mul_of_nonneg_left (hq_lip s hs) (by positivity)
      dsimp only [Lqm, Cqm] at hmul ⊢; linarith
  have hB_bnd : ∀ s ∈ Icc a (a + δ),
      |(1 - ((alpha_vg * (-s)) ^ n / (1 + (alpha_vg * (-s)) ^ n)) ^ (1 - 1 / n)) ^ 2| ≤ 1 := by
    intro s hs
    have h0 : 0 ≤ ((alpha_vg * (-s)) ^ n / (1 + (alpha_vg * (-s)) ^ n)) ^ (1 - 1 / n) :=
      Real.rpow_nonneg (hq_lo.le.trans (hq_bnds s hs).1) _
    have h1 : ((alpha_vg * (-s)) ^ n / (1 + (alpha_vg * (-s)) ^ n)) ^ (1 - 1 / n) ≤ 1 :=
      Real.rpow_le_one (hq_lo.le.trans (hq_bnds s hs).1) (hq_bnds s hs).2 hm_pos.le
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
  have hB_lip : ∀ s ∈ Icc a (a + δ),
      |(1 - ((alpha_vg * (-s)) ^ n / (1 + (alpha_vg * (-s)) ^ n)) ^ (1 - 1 / n)) ^ 2 -
       (1 - ((alpha_vg * (-a)) ^ n / (1 + (alpha_vg * (-a)) ^ n)) ^ (1 - 1 / n)) ^ 2| ≤
        (2 * Lqm) * (s - a) := fun s hs ↦ by
    set xs := ((alpha_vg * (-s)) ^ n / (1 + (alpha_vg * (-s)) ^ n)) ^ (1 - 1 / n)
    set xa := ((alpha_vg * (-a)) ^ n / (1 + (alpha_vg * (-a)) ^ n)) ^ (1 - 1 / n)
    rw [show (1 - xs) ^ 2 - (1 - xa) ^ 2 = -(xs - xa) * (2 - xs - xa) by ring, abs_mul, abs_neg]
    have h0s : 0 ≤ xs := Real.rpow_nonneg (hq_lo.le.trans (hq_bnds s hs).1) _
    have h1s : xs ≤ 1 := Real.rpow_le_one (hq_lo.le.trans (hq_bnds s hs).1) (hq_bnds s hs).2
      hm_pos.le
    have h0a : 0 ≤ xa := Real.rpow_nonneg (hq_lo.le.trans (hq_bnds a ⟨le_rfl, by linarith⟩).1) _
    have h1a : xa ≤ 1 := Real.rpow_le_one (hq_lo.le.trans (hq_bnds a ⟨le_rfl, by linarith⟩).1)
      (hq_bnds a ⟨le_rfl, by linarith⟩).2 hm_pos.le
    have h2 : |2 - xs - xa| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |xs - xa| * |2 - xs - xa| ≤ (Lqm * (s - a)) * 2 :=
          mul_le_mul (hqm_lip s hs) h2 (abs_nonneg _) (mul_nonneg hLqm_nn (sub_nonneg.mpr hs.1))
      _ = (2 * Lqm) * (s - a) := by ring
  have hA_bnd : |(1 + (alpha_vg * (-a)) ^ n) ^ (-((1 - 1 / n) / 2))| ≤ 1 := by
    have hpos : 0 < 1 + (alpha_vg * (-a)) ^ n := by
      linarith [(hu_bnds a ⟨le_rfl, by linarith⟩).1]
    have hle : (1 + (alpha_vg * (-a)) ^ n) ^ (-((1 - 1 / n) / 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [(hu_bnds a ⟨le_rfl, by linarith⟩).1]) (by linarith)
    exact abs_le.mpr ⟨by linarith [Real.rpow_nonneg hpos.le (-((1 - 1 / n) / 2))], hle⟩
  refine ⟨max (LA * 1 + 1 * (2 * Lqm)) 1, by positivity, fun s hs ↦ ?_⟩
  rw [hrew s hs, hrew a ⟨le_rfl, by linarith⟩]
  exact (lip_mul_of_bnds hA_lip hB_lip hA_bnd hB_bnd hLA_nn s hs).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hs.1))

/-- **Classical `C¹` Existence for Constant-`K_s` 1D Nonlinear Richards**:
for any constant `K_s : ℝ`, `L > 0`, `α_vg > 0`, `n > 1`, and strictly negative top head `ψ_t < 0`
with `ψ_t < ψ_b ≤ 0` and `ψ_b - ψ_t < L`, there exists an unsaturated classical solution
`ψ ∈ C¹([0, L])` satisfying `ψ(0) = ψ_b` and `ψ(L) = ψ_t`. -/
theorem exists_isClassicalNonlinearRichardsSol_const {K0 alpha_vg n L psi_b psi_t : ℝ}
    (hL : 0 < L) (ha : 0 < alpha_vg) (hn : 1 < n)
    (hpt : psi_t < 0) (hpb : psi_b ≤ 0) (hlt : psi_t < psi_b) (hdist : psi_b - psi_t < L) :
    ∃ psi : ℝ → ℝ, (∀ z ∈ Icc 0 L, psi z ≤ 0) ∧
      IsClassicalNonlinearRichardsSol (fun _ ↦ K0) alpha_vg n L psi_b psi_t psi := by
  let kr := vanGenuchtenRelPerm alpha_vg n
  have hkr_cont : Continuous kr := continuous_vanGenuchtenRelPerm ha.le hn
  have hkr_pos : ∀ s, 0 < kr s := vanGenuchtenRelPerm_pos ha.le hn
  have hkr_mono : StrictMonoOn kr (Iic 0) := vanGenuchtenRelPerm_strictMonoOn_Iic ha hn
  let δ : ℝ := min (-psi_t / 2) ((psi_b - psi_t) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have haδ_neg : psi_t + δ < 0 := by linarith [min_le_left (-psi_t / 2) ((psi_b - psi_t) / 2)]
  have haδ_le : psi_t + δ ≤ psi_b := by linarith [min_le_right (-psi_t / 2) ((psi_b - psi_t) / 2)]
  obtain ⟨M, hM, hlip⟩ := vgRelPerm_lip_local ha hn hδ_pos haδ_neg
  have hkr_Icc_mono : ∀ s ∈ Icc psi_t psi_b, kr psi_t ≤ kr s :=
    fun s hs ↦ hkr_mono.monotoneOn hpt.le (hs.2.trans hpb) hs.1
  obtain ⟨α, hα_mem, hα_eq⟩ := exists_alpha_quadrature_eq hlt hδ_pos haδ_le hM
    hkr_cont.continuousOn hkr_Icc_mono (hkr_pos psi_t) hlip hdist
  have hg_den_pos : ∀ s ∈ Icc psi_t psi_b, 0 < kr s - α := fun s hs ↦ by
    linarith [hkr_Icc_mono s hs, hα_mem.2]
  obtain ⟨psi, hpsi_ran, hpsi_0, hpsi_L, hpsi_deriv⟩ :=
    exists_ode_inverse_of_strictMono_integral hlt hL
      (hkr_cont.continuousOn.div (hkr_cont.continuousOn.sub continuousOn_const) fun s hs ↦
        (hg_den_pos s hs).ne')
      (fun s hs ↦ div_pos (hkr_pos s) (hg_den_pos s hs)) hα_eq
  refine ⟨psi, fun z hz ↦ (hpsi_ran z hz).2.trans hpb, ?_⟩
  have hode_pt : ∀ z ∈ Icc 0 L, HasDerivWithinAt psi (-(1 - α / kr (psi z))) (Icc 0 L) z ∧
      kr (psi z) * (-(1 - α / kr (psi z)) + 1) = α := by
    intro z hz
    have hkrz : kr (psi z) ≠ 0 := (hkr_pos (psi z)).ne'
    have hdz : kr (psi z) - α ≠ 0 := (hg_den_pos (psi z) (hpsi_ran z hz)).ne'
    have hval : -(kr (psi z) / (kr (psi z) - α))⁻¹ = -(1 - α / kr (psi z)) := by
      field_simp [hkrz, hdz]
    exact ⟨hval ▸ hpsi_deriv z hz, by field_simp [hkrz]; ring⟩
  have hflux_eq : ∀ z ∈ Icc 0 L,
      vanGenuchtenK K0 alpha_vg n (psi z) * (-(1 - α / kr (psi z)) + 1) = K0 * α := fun z hz ↦ by
    dsimp only [vanGenuchtenK, kr]; rw [mul_assoc]; exact congrArg (K0 * ·) (hode_pt z hz).2
  refine ⟨hpsi_0, hpsi_L, fun z ↦ -(1 - α / kr (psi z)), fun z hz ↦ (hode_pt z hz).1,
    (continuousOn_const (c := K0 * α)).congr fun z hz ↦ hflux_eq z hz,
    fun z hz ↦ (hasDerivAt_const z (K0 * α)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hz.1 hz.2) fun w hw ↦
        hflux_eq w (Ioo_subset_Icc_self hw))⟩

/-- Existence and uniqueness of the unsaturated classical solution on `[0, 10]` for the
Pan–Wierenga van Genuchten–Mualem soil parameters `K_s = 0.5458`, `α_vg = 0.0104`,
`n = 1.3954`, `ψ(0) = 0`, and `ψ(10) = -0.35`. -/
theorem exists_panWierenga_nonlinearRichardsSol :
    ∃ psi : ℝ → ℝ, (∀ z ∈ Icc (0 : ℝ) 10, psi z ≤ 0) ∧
      IsClassicalNonlinearRichardsSol (fun _ ↦ (5458 : ℝ) / 10000)
        ((104 : ℝ) / 10000) ((13954 : ℝ) / 10000) 10 0 (-35 / 100) psi ∧
      ∀ phi : ℝ → ℝ, (∀ z ∈ Icc (0 : ℝ) 10, phi z ≤ 0) →
        IsClassicalNonlinearRichardsSol (fun _ ↦ (5458 : ℝ) / 10000)
          ((104 : ℝ) / 10000) ((13954 : ℝ) / 10000) 10 0 (-35 / 100) phi →
        EqOn phi psi (Icc 0 10) := by
  obtain ⟨psi, hneg, hsol⟩ := exists_isClassicalNonlinearRichardsSol_const
    (K0 := (5458 : ℝ) / 10000) (alpha_vg := (104 : ℝ) / 10000) (n := (13954 : ℝ) / 10000)
    (L := 10) (psi_b := 0) (psi_t := -35 / 100) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨psi, hneg, hsol, fun phi hphi_neg hphi_sol ↦ eqOn_of_isClassicalNonlinearRichardsSol
    (by norm_num) (by norm_num) (by norm_num) (fun _ _ ↦ by norm_num) hphi_sol hsol hphi_neg hneg⟩

end Papers.arxiv_1709_02488
